import CypherLean.Optimize.DerivedFlatten
import CypherLean.Optimize.JoinElim
import CypherLean.Optimize.OrderContract

/-!
# Column Pruning, PK `GROUP BY` Minimization, and Eager Aggregation (#7)

Three formally verified optimizations targeting wide node projections and grouped
node-edge joins:

1. **Derived-table column pruning (`pruneDerivedCols`)**: drops output items from a
   non-`DISTINCT` derived table `[.item (.derived inner)]` that are never referenced
   by the enclosing `SELECT` (preserving `evalQuery` exactly).
2. **PK `GROUP BY` minimization (`minimizePkGroupBy`)**: when `GROUP BY` includes
   every primary-key column of a declared node table scan `nm.table` at position `pos`,
   any other unreferenced non-key column of `(lvl, pos)` is functionally determined
   by the primary key under `ValidDb` and is dropped from `GROUP BY` (preserving
   `evalQuery` exactly).
3. **Eager aggregation (`eagerAggTop`)**: when a grouped query joins a node table `nm`
   to an edge table `em` on `PK = FK` (with no non-key filters on `nm`), groups on
   `nm` columns, and aggregates edge columns, pushes `GROUP BY fk` into a derived
   subquery over `em` first and joins `nm` once per distinct group outside (preserving
   `preRows` up to `List.Perm`, hence `Observes` in `chooseTopPlan`, under
   `ValidDb` + `RefIntegrity`).
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Sub-pass 1: Derived-table column pruning -/

/-- Check whether column `(lvl, 0, c)` is referenced anywhere in `items`, `filter`, or `grp`. -/
def isDerivedColLive (lvl : Nat) (items : List (Expr × String)) (filter : List Expr)
    (grp : Option (List Expr)) (c : String) : Bool :=
  let notRef : Nat → Nat → String → Bool := fun l p col => !(l == lvl && p == 0 && col == c)
  let inItems := !itemsAllCols none notRef (lvl + 1) items
  let inFilter := !exprsAllCols none notRef (lvl + 1) filter
  let inGrp := match grp with
    | none => false
    | some ks => !exprsAllCols none notRef (lvl + 1) ks
  inItems || inFilter || inGrp

def grpColsAll (lvl : Nat) (P : Nat → Nat → String → Bool) : Option (List Expr) → Bool
  | none => true
  | some ks => exprsAllCols none P (lvl + 1) ks

/-- Prune unreferenced output columns from a non-`DISTINCT`, unordered derived table. -/
def pruneDerivedColsOnSelect (lvl : Nat) : Select → Select
  | q@(.mk d items [.item (.derived (.mk false iitems ifroms ifilt igrp [] 0 none))] filter grp ord off lim) =>
    if decide (iitems.map Prod.snd).Nodup then
      let live := iitems.filter fun it => isDerivedColLive lvl items filter grp it.2
      let pruned := if live.isEmpty then iitems.take 1 else live
      let keptPred : Nat → Nat → String → Bool := fun l p c =>
        if l == lvl && p == 0 then pruned.any (·.2 == c) else true
      if pruned.length < iitems.length &&
          itemsAllCols none keptPred (lvl + 1) items &&
          exprsAllCols none keptPred (lvl + 1) filter &&
          grpColsAll lvl keptPred grp then
        .mk d items [.item (.derived (.mk false pruned ifroms ifilt igrp [] 0 none))] filter grp ord off lim
      else q
    else q
  | q => q

/-- Bottom-up derived-table column pruning. -/
def pruneDerivedCols (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) pruneDerivedColsOnSelect 0

theorem pruneDerivedColsOnSelect_outputNames (lvl : Nat) (q : Select) :
    (pruneDerivedColsOnSelect lvl q).outputNames = q.outputNames := by
  unfold pruneDerivedColsOnSelect
  split
  · rename_i d items iitems ifroms ifilt igrp filter grp ord off lim
    split
    · dsimp only
      by_cases h : (if (iitems.filter fun it => isDerivedColLive lvl items filter grp it.2).isEmpty then iitems.take 1
          else iitems.filter fun it => isDerivedColLive lvl items filter grp it.2).length < iitems.length &&
          itemsAllCols none (fun l p c => if l == lvl && p == 0 then
            (if (iitems.filter fun it => isDerivedColLive lvl items filter grp it.2).isEmpty then iitems.take 1
             else iitems.filter fun it => isDerivedColLive lvl items filter grp it.2).any (·.2 == c) else true) (lvl + 1) items &&
          exprsAllCols none (fun l p c => if l == lvl && p == 0 then
            (if (iitems.filter fun it => isDerivedColLive lvl items filter grp it.2).isEmpty then iitems.take 1
             else iitems.filter fun it => isDerivedColLive lvl items filter grp it.2).any (·.2 == c) else true) (lvl + 1) filter &&
          grpColsAll lvl (fun l p c => if l == lvl && p == 0 then
            (if (iitems.filter fun it => isDerivedColLive lvl items filter grp it.2).isEmpty then iitems.take 1
             else iitems.filter fun it => isDerivedColLive lvl items filter grp it.2).any (·.2 == c) else true) grp
      · rw [if_pos h]; rfl
      · rw [if_neg h]
    · rfl
  · rfl

theorem pruneDerivedCols_outputNames (q : Query) :
    (pruneDerivedCols q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ pruneDerivedColsOnSelect_outputNames 0 q

/-! ## Sub-pass 2: PK `GROUP BY` minimization -/

/-- Return the table name at `pos` if all `From` entries up to and including `pos` are
plain `.item`s and the entry at `pos` is `.item (.table t)`. -/
def plainTableAt : List From → Nat → Option String
  | .item (.table t) :: _, 0 => some t
  | .item _ :: rest, pos + 1 => plainTableAt rest pos
  | _, _ => none

/-- Check whether `e` is `Expr.col lvl pos c` for some `c` NOT in `keys`. -/
def isNonKeyColAt (lvl pos : Nat) (keys : List String) : Expr → Bool
  | .col l p c => l == lvl && p == pos && !keys.contains c
  | _ => false

/-- Check whether `e` is referenced in `items`. -/
def colUsedInItems (lvl pos : Nat) (c : String) (items : List (Expr × String)) : Bool :=
  !itemsAllCols none (fun l p col => !(l == lvl && p == pos && col == c)) (lvl + 1) items

/-- Check whether `e` is an unreferenced non-key column of `(lvl, pos)`. -/
def isDropGroupKey (lvl pos : Nat) (keys : List String) (items : List (Expr × String)) : Expr → Bool
  | .col l p c => l == lvl && p == pos && !keys.contains c && !colUsedInItems lvl pos c items
  | _ => false

/-- Check whether `ks` contains `Expr.col lvl pos pk` for every `pk ∈ keys`. -/
def hasAllPkInGroupBy (lvl pos : Nat) (keys : List String) (ks : List Expr) : Bool :=
  !keys.isEmpty &&
  keys.all fun pk => ks.any fun e => exprEq e (.col lvl pos pk)

/-- Minimize `GROUP BY` at `(lvl, pos)` using declared node table primary keys in `m`. -/
def minimizePkGroupByStep (m : Mapping) (lvl : Nat) (froms : List From) (items : List (Expr × String))
    (ks : List Expr) (pos : Nat) : List Expr :=
  match plainTableAt froms pos with
  | none => ks
  | some tbl =>
    match m.nodes.find? (fun nm => nm.table == tbl && hasAllPkInGroupBy lvl pos nm.key ks) with
    | none => ks
    | some nm =>
      let ks' := ks.filter fun e => !isDropGroupKey lvl pos nm.key items e
      if ks'.isEmpty then ks else ks'

/-- Minimize `GROUP BY` across all plain table positions in `froms`. -/
def minimizePkGroupByOnSelect (m : Mapping) (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter (some (k :: ks)) ord off lim) =>
    let ks' := (List.range froms.length).foldl (minimizePkGroupByStep m lvl froms items) (k :: ks)
    if ks'.length < (k :: ks).length then
      match ks' with
      | k' :: rest' => .mk d items froms filter (some (k' :: rest')) ord off lim
      | [] => q
    else q
  | q => q

/-- Bottom-up PK `GROUP BY` minimization. -/
def minimizePkGroupBy (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (minimizePkGroupByOnSelect m) 0

theorem minimizePkGroupByOnSelect_outputNames (m : Mapping) (lvl : Nat) (q : Select) :
    (minimizePkGroupByOnSelect m lvl q).outputNames = q.outputNames := by
  unfold minimizePkGroupByOnSelect
  split
  · dsimp only
    split
    · split <;> rfl
    · rfl
  · rfl

theorem minimizePkGroupBy_outputNames (m : Mapping) (q : Query) :
    (minimizePkGroupBy m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (minimizePkGroupByOnSelect_outputNames m) 0 q

/-! ## Sub-pass 3: Eager aggregation -/

/-- Check that `(nt, nk)` and `(et, fk)` are a declared node-edge FK pair in `m`
with unique node labels (so every row of `et` matches a unique row of `nt` under
`ValidDb` + `RefIntegrity`). -/
def nodeEdgeFkDeclared (m : Mapping) (nt : String) (nk : List String)
    (et : String) (fk : List String) : Bool :=
  !nk.isEmpty &&
  decide (m.nodes.map (·.label)).Nodup &&
  m.edges.any fun em =>
    em.table == et &&
    ((em.sourceKey == fk && m.nodes.any fun nm => nm.label == em.sourceLabel && nm.table == nt && nm.key == nk) ||
     (em.targetKey == fk && m.nodes.any fun nm => nm.label == em.targetLabel && nm.table == nt && nm.key == nk))

/-- Check whether `e` is `Expr.col 0 0 k = Expr.col 0 1 f` (in either orientation). -/
def isPkFkEq (k f : String) : Expr → Bool
  | .cmp .eq (.col 0 0 c1) (.col 0 1 c2) => c1 == k && c2 == f
  | .cmp .eq (.col 0 1 c2) (.col 0 0 c1) => c1 == k && c2 == f
  | _ => false

/-- Check whether `e` is a pure edge-only filter (only references `(0, 1, c)`). -/
def isEdgeOnlyFilter (e : Expr) : Bool :=
  exprPure e && Expr.allCols none (fun l p _ => l == 0 && p == 1) 1 e

/-- Check whether `e` is an edge-only aggregate (`countStar` or `.agg fn arg` where `arg`
is pure and only references `(0, 1, c)`). -/
def isEdgeOnlyAgg : Expr → Bool
  | .countStar => true
  | .agg _ arg => exprPure arg && Expr.allCols none (fun l p _ => l == 0 && p == 1) 1 arg
  | _ => false

/-- Check whether `e` is a pure node-only expression (only references `(0, 0, c)`). -/
def isNodeOnlyExpr (e : Expr) : Bool :=
  exprPure e && Expr.allCols none (fun l p _ => l == 0 && p == 0) 1 e

/-- Check whether `e` is `Expr.col 0 0 c` for some `c`. -/
def isPos0Col : Expr → Bool
  | .col 0 0 _ => true
  | _ => false

/-- Remap `(0, 1, c)` → `(0, 0, c)` for pushing edge expressions into the eager subquery. -/
def remapPos1To0 : Nat → Nat → String → Expr :=
  fun l p c => if l == 0 && p == 1 then .col 0 0 c else .col l p c

/-- Remap `(0, 0, c)` → `(0, 1, c)` for reading node columns from position 1 in the outer join. -/
def remapPos0To1 : Nat → Nat → String → Expr :=
  fun l p c => if l == 0 && p == 0 then .col 0 1 c else .col l p c

/-- Extract `(nt, nk, fk)` from `m` matching `[.item (.table nt), .item (.table et)]`
where `filter` consists of all PK=FK join equalities plus edge-only filters. -/
def findEagerAggSpec (m : Mapping) (nt et : String) (filter : List Expr) (ks : List Expr) :
    Option (List String × List String) :=
  m.edges.findSome? fun em =>
    if em.table == et then
      let trySide (lbl : String) (fk : List String) : Option (List String × List String) :=
        match m.nodes.find? (fun nm => nm.label == lbl && nm.table == nt) with
        | none => none
        | some nm =>
          let nk := nm.key
          if nk.length == fk.length && !nk.isEmpty &&
              nodeEdgeFkDeclared m nt nk et fk &&
              (nk.zip fk).all (fun p => filter.any (isPkFkEq p.1 p.2)) &&
              filter.all (fun e => isEdgeOnlyFilter e || (nk.zip fk).any (fun p => isPkFkEq p.1 p.2 e)) &&
              hasAllPkInGroupBy 0 0 nk ks &&
              ks.all isPos0Col then
            some (nk, fk)
          else none
      match trySide em.sourceLabel em.sourceKey with
      | some res => some res
      | none => trySide em.targetLabel em.targetKey
    else none

/-- Build inner aggregate items `(fk projections ++ edge aggregate items)` and outer
projection items for eager aggregation. -/
def buildEagerItems (fk : List String) (items : List (Expr × String)) :
    List (Expr × String) × List (Expr × String) :=
  let pkItems : List (Expr × String) :=
    (List.range fk.length).filterMap fun i =>
      match fk[i]? with
      | some f => some (.col 0 0 f, "__epk" ++ toString i)
      | none => none
  let rec go (idx : Nat) : List (Expr × String) → List (Expr × String) × List (Expr × String)
    | [] => ([], [])
    | (e, name) :: rest =>
      let (aggRest, outRest) := go (idx + 1) rest
      if isEdgeOnlyAgg e then
        let alias := "__eagg" ++ toString idx
        let eInner := Expr.mapCols none remapPos1To0 1 e
        ((eInner, alias) :: aggRest, (.col 0 0 alias, name) :: outRest)
      else
        let eOuter := Expr.mapCols none remapPos0To1 1 e
        (aggRest, (eOuter, name) :: outRest)
  let (aggItems, outItems) := go 0 items
  (pkItems ++ aggItems, outItems)

/-- Build outer PK=FK join conditions `col 0 0 ("__epk" ++ i) = col 0 1 nk[i]`. -/
def eagerJoinConds (nk : List String) : List Expr :=
  (List.range nk.length).filterMap fun i =>
    match nk[i]? with
    | some k => some (.cmp .eq (.col 0 0 ("__epk" ++ toString i)) (.col 0 1 k))
    | none => none

/-- Check that `items` only contains node-only pure expressions and edge-only aggregates,
and contains at least one edge-only aggregate. -/
def eagerItemsOk (items : List (Expr × String)) : Bool :=
  items.any (fun it => isEdgeOnlyAgg it.1) &&
  items.all (fun it => isEdgeOnlyAgg it.1 || isNodeOnlyExpr it.1)

/-- **`eagerAggSelect`**: rewrite a top-level grouped `[nodeTable, edgeTable]` join
into eager aggregation over `edgeTable` followed by a PK join to `nodeTable`. -/
def eagerAggSelect (m : Mapping) : Select → Select
  | q@(.mk d items [.item (.table nt), .item (.table et)] filter (some (k :: ks)) ord off lim) =>
    match findEagerAggSpec m nt et filter (k :: ks) with
    | none => q
    | some (nk, fk) =>
      let built := buildEagerItems fk items
      if eagerItemsOk items &&
          decide (built.1.map Prod.snd).Nodup then
        let edgeFilters := (filter.filter isEdgeOnlyFilter).map (Expr.mapCols none remapPos1To0 1)
        let innerGrp := fk.map (Expr.col 0 0)
        let innerQ : Select := .mk false built.1 [.item (.table et)] edgeFilters (some innerGrp) [] 0 none
        .mk d built.2 [.item (.derived innerQ), .item (.table nt)] (eagerJoinConds nk) none ord off lim
      else q
  | q => q

/-- **`eagerAggTop`**: apply eager aggregation at the top level (directly or inside
a single derived-table projection wrapper). -/
def eagerAggTop (m : Mapping) : Query → Query
  | q@(.mk d items [.item (.derived inner)] filter none ord off lim) =>
    match inner with
    | .mk _ _ _ _ _ [] 0 none =>
      .mk d items [.item (.derived (eagerAggSelect m inner))] filter none ord off lim
    | _ => q
  | q => eagerAggSelect m q

private theorem buildEagerItems_outNames (fk : List String) (items : List (Expr × String)) :
    (buildEagerItems fk items).2.map Prod.snd = items.map Prod.snd := by
  unfold buildEagerItems
  dsimp only
  suffices ∀ idx its, (buildEagerItems.go idx its).2.map Prod.snd = its.map Prod.snd from this 0 items
  intro idx its
  induction its generalizing idx with
  | nil => rfl
  | cons it rest ih =>
    rcases it with ⟨e, name⟩
    simp only [buildEagerItems.go]
    split <;> simp [ih (idx + 1)]

theorem eagerAggSelect_outputNames (m : Mapping) (q : Select) :
    (eagerAggSelect m q).outputNames = q.outputNames := by
  unfold eagerAggSelect
  split
  · split
    · rfl
    · dsimp only
      split
      · simp [Select.outputNames, buildEagerItems_outNames]
      · rfl
  · rfl

theorem eagerAggTop_outputNames (m : Mapping) (q : Query) :
    (eagerAggTop m q).outputNames = q.outputNames := by
  unfold eagerAggTop
  split
  · split <;> rfl
  · exact eagerAggSelect_outputNames m q

/-! ## Soundness Proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-! ### Soundness of Sub-pass 1 (`pruneDerivedCols`) -/

private theorem lookupCell_filter_nodup {xs : List (String × Option α)}
    (hnd : (xs.map Prod.fst).Nodup) (P : String → Bool) (c : String) (hPc : P c = true) :
    lookupCell (xs.filter fun p => P p.1) c = lookupCell xs c := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨name, val⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons, lookupCell, List.find?_cons]
    by_cases hnc : (name == c) = true
    · have hne : name = c := beq_iff_eq.mp hnc
      subst hne
      simp [hPc, hnc]
    · have hnc' : (name == c) = false := Bool.eq_false_iff.mpr hnc
      cases hPn : P name
      · simp only [Bool.false_eq_true, ↓reduceIte, hnc']
        exact ih hnd.2
      · simp only [↓reduceIte, List.find?_cons, hnc']
        exact ih hnd.2

private def PruneRel (lvl : Nat) (livePred : String → Bool)
    (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
    ∃ r₁ r₂, lv₁ = [r₁] ∧ lv₂ = [r₂] ∧ ∀ c, livePred c = true → r₂ c = r₁ c

private theorem prune_spec (db : Tables α) (lvl : Nat) (livePred : String → Bool) :
    MapColsSpec db none (fun l p c => if l == lvl && p == 0 then livePred c else true)
      Expr.col (PruneRel lvl livePred) where
  push _ S₁ S₂ lv h _ := by
    obtain ⟨hlen, hlt, hoth, hlv⟩ := h
    refine ⟨by simp [hlen], by simp; omega, fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
    · by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hoth l hl
      · by_cases hlt2 : l < S₁.length + 1
        · have heq : l = S₁.length := by omega
          subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.getElem?_append_left hlt] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact hlv lv₁ lv₂ h1 h2
  onStop _ _ _ _ h := by cases h
  onCol _ S₁ S₂ _ _ l p c h _ hpred := by
    obtain ⟨hlen, hlt, hoth, hlv⟩ := h
    by_cases hl : l = lvl
    · subst hl
      cases h1 : S₁[l]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
      | some lv₁ =>
        cases h2 : S₂[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          obtain ⟨r₁, r₂, rfl, rfl, hlive⟩ := hlv lv₁ lv₂ h1 h2
          cases p with
          | zero =>
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hpred
            simp only [evalExpr, lookupCol, h1, h2, List.getElem?_cons_zero]
            exact hlive c hpred
          | succ p' =>
            simp only [evalExpr, lookupCol, h1, h2, List.getElem?_cons_succ, List.getElem?_nil]
    · simp only [evalExpr, lookupCol, hoth l hl]

private theorem lookupCell_evalItems_sublist (db : Tables α) (S : Stack α) (g : List (Level α))
    (iitems pruned : List (Expr × String))
    (hnd : (iitems.map Prod.snd).Nodup)
    (hsub : ∀ x ∈ pruned, x ∈ iitems)
    (c : String) (hc : pruned.any (·.2 == c) = true) :
    lookupCell (evalItems db S g pruned) c = lookupCell (evalItems db S g iitems) c := by
  obtain ⟨it, hit_mem, hit_name⟩ := List.any_eq_true.mp hc
  rcases it with ⟨e, n⟩
  simp only [beq_iff_eq] at hit_name; subst hit_name
  have hmem_orig : (e, n) ∈ iitems := hsub (e, n) hit_mem
  have hfind_of_mem : ∀ (l : List (Expr × String)),
      (∀ x ∈ l, x ∈ iitems) → (e, n) ∈ l →
      (l.find? (·.2 == n)) = some (e, n) := by
    intro l hl hm
    induction l with
    | nil => cases hm
    | cons x xs ih =>
      rcases x with ⟨ex, nx⟩
      simp only [List.find?_cons]
      by_cases hnx : (nx == n) = true
      · have hne : nx = n := beq_iff_eq.mp hnx
        subst hne
        have hmem_x : (ex, nx) ∈ iitems := hl (ex, nx) List.mem_cons_self
        have heq_ex : ex = e := by
          have haux : ∀ (ys : List (Expr × String)), (ys.map Prod.snd).Nodup →
              (ex, nx) ∈ ys → (e, nx) ∈ ys → ex = e := by
            intro ys hys h1 h2
            induction ys with
            | nil => cases h1
            | cons y rest ihy =>
              rw [List.map_cons, List.nodup_cons] at hys
              rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with h2h | h2r
              · cases h2h; rfl
              · exact absurd (List.mem_map.mpr ⟨(e, nx), h2r, rfl⟩) hys.1
              · cases h2h; exact absurd (List.mem_map.mpr ⟨(ex, nx), h1r, rfl⟩) hys.1
              · exact ihy hys.2 h1r h2r
          exact haux iitems hnd hmem_x hmem_orig
        subst heq_ex; simp
      · simp only [hnx]
        rcases List.mem_cons.mp hm with heq | hxs
        · cases heq; simp at hnx
        · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hxs
  have hlookup_eq : ∀ (l : List (Expr × String)),
      lookupCell (evalItems db S g l) n =
      match l.find? (·.2 == n) with | some (ex, _) => evalExpr db S g ex | none => none := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨ex, nx⟩
      simp only [evalItems, lookupCell, List.find?_cons]
      cases (nx == n) with
      | false => exact ih
      | true => rfl
  rw [hlookup_eq pruned, hlookup_eq iitems, hfind_of_mem pruned hsub hit_mem,
    hfind_of_mem iitems (fun _ h => h) hmem_orig]

theorem pruneDerivedColsOnSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (pruneDerivedColsOnSelect S.length q) = evalSelect db S q := by
  unfold pruneDerivedColsOnSelect
  split
  · rename_i d items iitems ifroms ifilt igrp filter grp ord off lim
    split
    · rename_i hnd
      simp only [decide_eq_true_eq] at hnd
      dsimp only
      let live := iitems.filter fun it => isDerivedColLive S.length items filter grp it.2
      let pruned := if live.isEmpty then iitems.take 1 else live
      let keptPred : Nat → Nat → String → Bool := fun l p c =>
        if l == S.length && p == 0 then pruned.any (·.2 == c) else true
      by_cases hcond : (pruned.length < iitems.length &&
          itemsAllCols none keptPred (S.length + 1) items &&
          exprsAllCols none keptPred (S.length + 1) filter &&
          grpColsAll S.length keptPred grp) = true
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨⟨_, hItems⟩, hFilter⟩, hGrp⟩ := hcond
        have hsub : ∀ x ∈ pruned, x ∈ iitems := by
          intro x hx
          dsimp only [pruned] at hx
          split at hx
          · exact List.mem_of_mem_take hx
          · exact (List.mem_filter.mp hx).1
        have hspec := prune_spec db S.length (fun c => pruned.any (·.2 == c))
        -- Both inner derived tables have the exact same groups `groups_in`, differing only in projected items!
        let kept_in := (evalFroms db S ifroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) ifilt
        let groups_in : List (Level α × List (Level α)) := match igrp with
          | none => kept_in.map fun lv => (lv, [lv])
          | some [] => [(kept_in.headD [], kept_in)]
          | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept_in).map fun g => (g.headD [], g)
        have hfroms_eq : ∀ its : List (Expr × String),
            evalFroms db S [.item (.derived (.mk false its ifroms ifilt igrp [] 0 none))] [[]] =
            groups_in.map fun p => [lookupCell (evalItems db (S ++ [p.1]) p.2 its)] := by
          intro its
          cases igrp with
          | none => simp [evalFroms, evalItem, evalSelect, orderRows_nil, window, groups_in, kept_in, List.map_map, Function.comp_def]
          | some ks =>
            cases ks with
            | nil => simp [evalFroms, evalItem, evalSelect, orderRows_nil, window, groups_in, kept_in, List.map_map, Function.comp_def]
            | cons _ _ => simp [evalFroms, evalItem, evalSelect, orderRows_nil, window, groups_in, kept_in, List.map_map, Function.comp_def]
        let mk1 : Level α × List (Level α) → Level α := fun p => [lookupCell (evalItems db (S ++ [p.1]) p.2 iitems)]
        let mk2 : Level α × List (Level α) → Level α := fun p => [lookupCell (evalItems db (S ++ [p.1]) p.2 pruned)]
        have hrel : ∀ p : Level α × List (Level α),
            PruneRel S.length (fun c => pruned.any (·.2 == c)) (S.length + 1) (S ++ [mk1 p]) (S ++ [mk2 p]) := by
          intro p
          refine ⟨by simp, by simp, fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
          · by_cases hlt : l < S.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1; subst h2
            exact ⟨_, _, rfl, rfl, fun c hc =>
              lookupCell_evalItems_sublist db (S ++ [p.1]) p.2 iitems pruned hnd hsub c hc⟩
        have hfilt_eq : ∀ p : Level α × List (Level α),
            holdsAll db (S ++ [mk2 p]) filter = holdsAll db (S ++ [mk1 p]) filter := by
          intro p
          rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
          have hv := evalValues_mapCols hspec (hrel p) .nil filter hFilter
          rw [exprsMapCols_id] at hv
          exact congrArg (·.all isTrue) hv
        have hitems_eq : ∀ (hd : Level α × List (Level α)) (g : List (Level α × List (Level α))),
            evalItems db (S ++ [mk2 hd]) (g.map mk2) items =
            evalItems db (S ++ [mk1 hd]) (g.map mk1) items := by
          intro hd g
          have hfg : Forall2 (fun l1 l2 => PruneRel S.length (fun c => pruned.any (·.2 == c)) (S.length + 1)
              ((S ++ [mk1 hd]).dropLast ++ [l1]) ((S ++ [mk2 hd]).dropLast ++ [l2])) (g.map mk1) (g.map mk2) := by
            have hdl : ∀ (x : Level α), (S ++ [x]).dropLast = S := by
              intro x; induction S with | nil => rfl | cons s ss ih => simp [List.dropLast, ih]
            rw [hdl (mk1 hd), hdl (mk2 hd)]
            induction g with
            | nil => exact .nil
            | cons p ps ih => exact .cons (hrel p) ih
          have hi := evalItems_mapCols hspec (hrel hd) hfg items hItems
          rw [itemsMapCols_id] at hi
          exact hi
        let kept_p := groups_in.filter fun p => holdsAll db (S ++ [mk1 p]) filter
        have hkept1 : (evalFroms db S [.item (.derived (.mk false iitems ifroms ifilt igrp [] 0 none))] [[]]).filter
            (fun lv => holdsAll db (S ++ [lv]) filter) = kept_p.map mk1 := by
          rw [hfroms_eq iitems, List.filter_map]; rfl
        have hkept2 : (evalFroms db S [.item (.derived (.mk false pruned ifroms ifilt igrp [] 0 none))] [[]]).filter
            (fun lv => holdsAll db (S ++ [lv]) filter) = kept_p.map mk2 := by
          rw [hfroms_eq pruned, List.filter_map]
          congr 1; apply List.filter_congr; intro p _; exact hfilt_eq p
        cases grp with
        | none =>
          simp only [evalSelect]
          have hout_eq : List.map (fun p => evalItems db (S ++ [p.1]) p.2 items)
              (List.map (fun lv => (lv, [lv]))
                ((evalFroms db S [.item (.derived (.mk false pruned ifroms ifilt igrp [] 0 none))] [[]]).filter
                  fun lv => holdsAll db (S ++ [lv]) filter)) =
              List.map (fun p => evalItems db (S ++ [p.1]) p.2 items)
              (List.map (fun lv => (lv, [lv]))
                ((evalFroms db S [.item (.derived (.mk false iitems ifroms ifilt igrp [] 0 none))] [[]]).filter
                  fun lv => holdsAll db (S ++ [lv]) filter)) := by
            rw [hkept2, hkept1]
            simp only [List.map_map, Function.comp_def]
            apply List.map_congr_left; intro p _
            exact hitems_eq p [p]
          congr 1; congr 1
          cases d with
          | false => exact hout_eq
          | true => exact congrArg (uniqueBy id) hout_eq
        | some ks =>
          cases ks with
          | nil =>
            simp only [evalSelect]
            have hout_eq :
                evalItems db (S ++ [((evalFroms db S [.item (.derived (.mk false pruned ifroms ifilt igrp [] 0 none))] [[]]).filter
                    fun lv => holdsAll db (S ++ [lv]) filter).headD []])
                  ((evalFroms db S [.item (.derived (.mk false pruned ifroms ifilt igrp [] 0 none))] [[]]).filter
                    fun lv => holdsAll db (S ++ [lv]) filter) items =
                evalItems db (S ++ [((evalFroms db S [.item (.derived (.mk false iitems ifroms ifilt igrp [] 0 none))] [[]]).filter
                    fun lv => holdsAll db (S ++ [lv]) filter).headD []])
                  ((evalFroms db S [.item (.derived (.mk false iitems ifroms ifilt igrp [] 0 none))] [[]]).filter
                    fun lv => holdsAll db (S ++ [lv]) filter) items := by
              rw [hkept2, hkept1]
              cases kept_p with
              | nil => rfl
              | cons p ps =>
                simp only [List.map_cons, List.headD_cons]
                exact hitems_eq p (p :: ps)
            exact congrArg (fun x => window off lim (orderRows ord (if d = true then uniqueBy id [x] else [x]))) hout_eq
          | cons k ks' =>
            simp only [evalSelect]
            have hkeys_eq : ∀ p : Level α × List (Level α),
                evalKeys db (S ++ [mk2 p]) (k :: ks') = evalKeys db (S ++ [mk1 p]) (k :: ks') := by
              intro p
              rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
              have hv := evalValues_mapCols hspec (hrel p) .nil (k :: ks') hGrp
              rw [exprsMapCols_id] at hv
              exact hv
            have hgb1 : groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) (kept_p.map mk1) =
                (groupBy (fun p => evalKeys db (S ++ [mk1 p]) (k :: ks')) kept_p).map (List.map mk1) := by
              have haux : ∀ (n : Nat) (xs : List (Level α × List (Level α))), xs.length ≤ n →
                  groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) (xs.map mk1) =
                  (groupBy (fun p => evalKeys db (S ++ [mk1 p]) (k :: ks')) xs).map (List.map mk1) := by
                intro n; induction n with
                | zero => intro xs hl; cases xs with | nil => simp [groupBy] | cons _ _ => simp at hl
                | succ m ih =>
                  intro xs hl; cases xs with
                  | nil => simp [groupBy]
                  | cons x rest =>
                    simp only [List.map_cons, groupBy]
                    have hf1 : (rest.map mk1).filter (fun y => decide (evalKeys db (S ++ [y]) (k :: ks') = evalKeys db (S ++ [mk1 x]) (k :: ks'))) =
                        (rest.filter (fun y => decide (evalKeys db (S ++ [mk1 y]) (k :: ks') = evalKeys db (S ++ [mk1 x]) (k :: ks')))).map mk1 := by
                      rw [List.filter_map]; rfl
                    have hf2 : (rest.map mk1).filter (fun y => !decide (evalKeys db (S ++ [y]) (k :: ks') = evalKeys db (S ++ [mk1 x]) (k :: ks'))) =
                        (rest.filter (fun y => !decide (evalKeys db (S ++ [mk1 y]) (k :: ks') = evalKeys db (S ++ [mk1 x]) (k :: ks')))).map mk1 := by
                      rw [List.filter_map]; rfl
                    rw [hf1, hf2]; congr 1
                    exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
              exact haux kept_p.length kept_p (Nat.le_refl _)
            have hgb2 : groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) (kept_p.map mk2) =
                (groupBy (fun p => evalKeys db (S ++ [mk1 p]) (k :: ks')) kept_p).map (List.map mk2) := by
              have haux : ∀ (n : Nat) (xs : List (Level α × List (Level α))), xs.length ≤ n →
                  groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) (xs.map mk2) =
                  (groupBy (fun p => evalKeys db (S ++ [mk2 p]) (k :: ks')) xs).map (List.map mk2) := by
                intro n; induction n with
                | zero => intro xs hl; cases xs with | nil => simp [groupBy] | cons _ _ => simp at hl
                | succ m ih =>
                  intro xs hl; cases xs with
                  | nil => simp [groupBy]
                  | cons x rest =>
                    simp only [List.map_cons, groupBy]
                    have hf1 : (rest.map mk2).filter (fun y => decide (evalKeys db (S ++ [y]) (k :: ks') = evalKeys db (S ++ [mk2 x]) (k :: ks'))) =
                        (rest.filter (fun y => decide (evalKeys db (S ++ [mk2 y]) (k :: ks') = evalKeys db (S ++ [mk2 x]) (k :: ks')))).map mk2 := by
                      rw [List.filter_map]; rfl
                    have hf2 : (rest.map mk2).filter (fun y => !decide (evalKeys db (S ++ [y]) (k :: ks') = evalKeys db (S ++ [mk2 x]) (k :: ks'))) =
                        (rest.filter (fun y => !decide (evalKeys db (S ++ [mk2 y]) (k :: ks') = evalKeys db (S ++ [mk2 x]) (k :: ks')))).map mk2 := by
                      rw [List.filter_map]; rfl
                    rw [hf1, hf2]; congr 1
                    exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
              rw [haux kept_p.length kept_p (Nat.le_refl _)]
              congr 1; congr 1; funext p; exact hkeys_eq p
            have hne : ∀ g ∈ groupBy (fun p => evalKeys db (S ++ [mk1 p]) (k :: ks')) kept_p, g ≠ [] := by
              have haux : ∀ (n : Nat) (xs : List (Level α × List (Level α))), xs.length ≤ n →
                  ∀ g ∈ groupBy (fun p => evalKeys db (S ++ [mk1 p]) (k :: ks')) xs, g ≠ [] := by
                intro n; induction n with
                | zero => intro xs hl g hg; cases xs with | nil => simp [groupBy] at hg | cons _ _ => simp at hl
                | succ m ih =>
                  intro xs hl g hg; cases xs with
                  | nil => simp [groupBy] at hg
                  | cons x rest =>
                    simp only [groupBy, List.mem_cons] at hg
                    rcases hg with rfl | hr
                    · exact List.cons_ne_nil _ _
                    · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)) g hr
              exact haux kept_p.length kept_p (Nat.le_refl _)
            have hout_eq :
                List.map (fun p => evalItems db (S ++ [p.1]) p.2 items)
                  (List.map (fun g => (g.headD [], g))
                    (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                      ((evalFroms db S [.item (.derived (.mk false pruned ifroms ifilt igrp [] 0 none))] [[]]).filter
                        fun lv => holdsAll db (S ++ [lv]) filter))) =
                List.map (fun p => evalItems db (S ++ [p.1]) p.2 items)
                  (List.map (fun g => (g.headD [], g))
                    (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                      ((evalFroms db S [.item (.derived (.mk false iitems ifroms ifilt igrp [] 0 none))] [[]]).filter
                        fun lv => holdsAll db (S ++ [lv]) filter))) := by
              rw [hkept2, hkept1, hgb2, hgb1]
              simp only [List.map_map, Function.comp_def]
              apply List.map_congr_left; intro g hg
              have hgne := hne g hg
              cases g with
              | nil => exact absurd rfl hgne
              | cons hd tl =>
                simp only [List.map_cons, List.headD_cons]
                exact hitems_eq hd (hd :: tl)
            congr 1; congr 1
            cases d with
            | false => exact hout_eq
            | true => exact congrArg (uniqueBy id) hout_eq
      · rw [if_neg hcond]
    · rfl
  · rfl

theorem pruneDerivedCols_sound (db : Tables α) (q : Query) :
    evalQuery db (pruneDerivedCols q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (pruneDerivedColsOnSelect_sound db) [] q

/-! ### Soundness of Sub-pass 2 (`minimizePkGroupBy`) -/

private theorem plainTableAt_mem (db : Tables α) (S : Stack α) :
    ∀ (froms : List From) (pos : Nat) (tbl : String) (acc : List (Level α)),
      plainTableAt froms pos = some tbl →
      (∀ lv ∈ acc, lv.length = 0) →
      ∀ lv ∈ evalFroms db S froms acc, ∃ r ∈ db tbl, lv[pos]? = some r := by
  have hgen : ∀ (froms : List From) (pos offset : Nat) (tbl : String) (acc : List (Level α)),
      plainTableAt froms pos = some tbl →
      (∀ lv ∈ acc, lv.length = offset) →
      ∀ lv ∈ evalFroms db S froms acc, ∃ r ∈ db tbl, lv[offset + pos]? = some r := by
    intro froms
    induction froms with
    | nil => intro _ _ _ _ h; cases h
    | cons f rest ih =>
      intro pos offset tbl acc hpt hlen lv hlv
      cases f with
      | leftJoin _ _ => cases hpt
      | item it =>
        cases pos with
        | zero =>
          cases it with
          | table t =>
            simp only [plainTableAt, Option.some.injEq] at hpt; subst hpt
            have hpreserve : ∀ (fs : List From) (a : List (Level α)),
                (∀ l ∈ a, ∃ r ∈ db t, l[offset]? = some r) →
                ∀ l ∈ evalFroms db S fs a, ∃ r ∈ db t, l[offset]? = some r := by
              intro fs
              induction fs with
              | nil => intro _ ha l hl; exact ha l hl
              | cons g gs ihg =>
                intro a ha l hl
                cases g with
                | item gi =>
                  apply ihg _ _ l hl
                  intro l' hl'
                  simp only [List.mem_flatMap, List.mem_map] at hl'
                  obtain ⟨l0, hl0, r', _, rfl⟩ := hl'
                  obtain ⟨r, hr, hget⟩ := ha l0 hl0
                  have hlt : offset < l0.length := by
                    cases h : l0[offset]? with
                    | none => rw [h] at hget; cases hget
                    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
                  exact ⟨r, hr, by rw [List.getElem?_append_left hlt]; exact hget⟩
                | leftJoin is on =>
                  apply ihg _ _ l hl
                  intro l' hl'
                  simp only [List.mem_flatMap] at hl'
                  obtain ⟨l0, hl0, hmem'⟩ := hl'
                  obtain ⟨r, hr, hget⟩ := ha l0 hl0
                  have hlt : offset < l0.length := by
                    cases h : l0[offset]? with
                    | none => rw [h] at hget; cases hget
                    | some _ => exact (List.getElem?_eq_some_iff.mp h).1
                  split at hmem'
                  · simp only [List.mem_singleton] at hmem'; subst hmem'
                    exact ⟨r, hr, by rw [List.getElem?_append_left hlt]; exact hget⟩
                  · have hms := (List.mem_filter.mp hmem').1
                    have hcross : ∀ (js : List Item) (b : List (Level α)),
                        (∀ x ∈ b, offset < x.length ∧ x[offset]? = some r) →
                        ∀ x ∈ crossItems db S js b, offset < x.length ∧ x[offset]? = some r := by
                      intro js; induction js with
                      | nil => intro _ hb x hx; exact hb x hx
                      | cons j js ihj =>
                        intro b hb x hx
                        apply ihj _ _ x hx
                        intro x' hx'
                        simp only [List.mem_flatMap, List.mem_map] at hx'
                        obtain ⟨x0, hx0, _, _, rfl⟩ := hx'
                        obtain ⟨h1, h2⟩ := hb x0 hx0
                        exact ⟨by simp; omega, by rw [List.getElem?_append_left h1]; exact h2⟩
                    have := hcross is [l0] (fun x hx => by
                      simp only [List.mem_singleton] at hx; subst hx; exact ⟨hlt, hget⟩) l' hms
                    exact ⟨r, hr, this.2⟩
            simp only [evalFroms, evalItem] at hlv
            have hstep : ∀ l ∈ acc.flatMap (fun lv => (db t).map fun row => lv ++ [row]),
                ∃ r ∈ db t, l[offset]? = some r := by
              intro l hl
              simp only [List.mem_flatMap, List.mem_map] at hl
              obtain ⟨l0, hl0, r, hr, rfl⟩ := hl
              have hl0len := hlen l0 hl0
              exact ⟨r, hr, by rw [List.getElem?_append_right (by omega), hl0len, Nat.sub_self]; rfl⟩
            simpa using hpreserve rest _ hstep lv hlv
          | _ => cases hpt
        | succ pos' =>
          simp only [plainTableAt] at hpt
          simp only [evalFroms] at hlv
          have hstep_len : ∀ l ∈ acc.flatMap (fun lv => (evalItem db S lv it).map fun row => lv ++ [row]),
              l.length = offset + 1 := by
            intro l hl
            simp only [List.mem_flatMap, List.mem_map] at hl
            obtain ⟨l0, hl0, _, _, rfl⟩ := hl
            simp [hlen l0 hl0]
          have := ih pos' (offset + 1) tbl _ hpt hstep_len lv hlv
          simpa [Nat.add_assoc, Nat.add_comm 1 pos'] using this
  intro froms pos tbl acc hpt hlen lv hlv
  simpa using hgen froms pos 0 tbl acc hpt hlen lv hlv

private theorem groupBy_congr_key_iff {β κ₁ κ₂ : Type} [DecidableEq κ₁] [DecidableEq κ₂]
    (k₁ : β → κ₁) (k₂ : β → κ₂) (xs : List β)
    (hiff : ∀ a ∈ xs, ∀ b ∈ xs, k₁ a = k₁ b ↔ k₂ a = k₂ b) :
    groupBy k₁ xs = groupBy k₂ xs := by
  have haux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      (∀ a ∈ xs, ∀ b ∈ xs, k₁ a = k₁ b ↔ k₂ a = k₂ b) →
      groupBy k₁ xs = groupBy k₂ xs := by
    intro n; induction n with
    | zero => intro xs hl _; cases xs with | nil => simp [groupBy] | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl hiff'
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy]
        have hf1 : rest.filter (fun y => decide (k₁ y = k₁ x)) =
            rest.filter (fun y => decide (k₂ y = k₂ x)) := by
          apply List.filter_congr; intro y hy
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          exact hiff' y (List.mem_cons_of_mem x hy) x List.mem_cons_self
        have hf2 : rest.filter (fun y => !decide (k₁ y = k₁ x)) =
            rest.filter (fun y => !decide (k₂ y = k₂ x)) := by
          apply List.filter_congr; intro y hy
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          exact not_congr (hiff' y (List.mem_cons_of_mem x hy) x List.mem_cons_self)
        rw [hf1, hf2]
        congr 1
        exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
          (fun a ha b hb => hiff' a (List.mem_cons_of_mem x (List.mem_filter.mp ha).1)
            b (List.mem_cons_of_mem x (List.mem_filter.mp hb).1))
  exact haux xs.length xs (Nat.le_refl _) hiff

private theorem evalKeys_sublist_eq (db : Tables α) (S : Stack α) (lv₁ lv₂ : Level α) :
    ∀ (ks : List Expr) (P : Expr → Bool),
      evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks →
      evalKeys db (S ++ [lv₁]) (ks.filter P) = evalKeys db (S ++ [lv₂]) (ks.filter P)
  | [], _, _ => rfl
  | k :: rest, P, heq => by
    simp only [evalKeys, List.cons.injEq] at heq
    simp only [List.filter_cons]
    split
    · simp only [evalKeys, heq.1, evalKeys_sublist_eq db S lv₁ lv₂ rest P heq.2]
    · exact evalKeys_sublist_eq db S lv₁ lv₂ rest P heq.2

private theorem evalKeys_mem_eq (db : Tables α) (S : Stack α) (lv₁ lv₂ : Level α) :
    ∀ (ks : List Expr) (e : Expr),
      e ∈ ks →
      evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks →
      evalExpr db (S ++ [lv₁]) [] e = evalExpr db (S ++ [lv₂]) [] e
  | [], _, hm, _ => by cases hm
  | k :: rest, e, hm, heq => by
    simp only [evalKeys, List.cons.injEq] at heq
    rcases List.mem_cons.mp hm with rfl | hr
    · exact heq.1
    · exact evalKeys_mem_eq db S lv₁ lv₂ rest e hr heq.2

private theorem evalKeys_congr_mem (db : Tables α) (S : Stack α) (lv₁ lv₂ : Level α) :
    ∀ (ks : List Expr),
      (∀ e ∈ ks, evalExpr db (S ++ [lv₁]) [] e = evalExpr db (S ++ [lv₂]) [] e) →
      evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks
  | [], _ => rfl
  | k :: rest, hall => by
    simp only [evalKeys, hall k List.mem_cons_self,
      evalKeys_congr_mem db S lv₁ lv₂ rest (fun e he => hall e (List.mem_cons_of_mem k he))]

private theorem minimizePkGroupByStep_key_iff {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) (froms : List From) (items : List (Expr × String)) (ks : List Expr) (pos : Nat) :
    ∀ lv₁ ∈ evalFroms db S froms [[]], ∀ lv₂ ∈ evalFroms db S froms [[]],
      evalKeys db (S ++ [lv₁]) (minimizePkGroupByStep m S.length froms items ks pos) =
        evalKeys db (S ++ [lv₂]) (minimizePkGroupByStep m S.length froms items ks pos) ↔
      evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks := by
  intro lv₁ hlv₁ lv₂ hlv₂
  unfold minimizePkGroupByStep
  cases hpt : plainTableAt froms pos with
  | none => simp [hpt]
  | some tbl =>
    simp only [hpt]
    cases hfind : m.nodes.find? (fun nm => nm.table == tbl && hasAllPkInGroupBy S.length pos nm.key ks) with
    | none => simp [hfind]
    | some nm =>
      simp only [hfind]
      by_cases hemp : (ks.filter fun e => !isDropGroupKey S.length pos nm.key items e).isEmpty = true
      · rw [if_pos hemp]
      · rw [if_neg hemp]
        have hnm_mem := List.mem_of_find?_eq_some hfind
        have hnm_cond := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hnm_cond
        obtain ⟨htbl_eq, hallPk⟩ := hnm_cond
        obtain ⟨r₁, hr₁, hget₁⟩ := plainTableAt_mem db S froms pos tbl [[]] hpt
          (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; rfl) lv₁ hlv₁
        obtain ⟨r₂, hr₂, hget₂⟩ := plainTableAt_mem db S froms pos tbl [[]] hpt
          (fun l hl => by simp only [List.mem_singleton] at hl; subst hl; rfl) lv₂ hlv₂
        rw [← htbl_eq] at hr₁ hr₂
        constructor
        · intro hfilt_eq
          -- Every pk ∈ nm.key is in `ks.filter (!isDropGroupKey ...)`!
          have hr_eq : r₁ = r₂ := by
            have hkeys_eq : nm.key.map r₁ = nm.key.map r₂ := by
              apply List.ext_getElem (by simp)
              intro i hi1 hi2
              have hi : i < nm.key.length := by simpa using hi1
              simp only [List.getElem_map]
              have hpk_mem : nm.key[i] ∈ nm.key := List.getElem_mem hi
              simp only [hasAllPkInGroupBy, Bool.and_eq_true] at hallPk
              have hany := List.all_eq_true.mp hallPk.2 nm.key[i] hpk_mem
              obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hany
              have he_col : e = .col S.length pos nm.key[i] := exprEq_eq e _ he_eq
              subst he_col
              have hnotdrop : (!isDropGroupKey S.length pos nm.key items (.col S.length pos nm.key[i])) = true := by
                simp [isDropGroupKey, List.contains_eq_mem, hpk_mem]
              have hmem_filt : Expr.col S.length pos nm.key[i] ∈
                  ks.filter (fun e => !isDropGroupKey S.length pos nm.key items e) :=
                List.mem_filter.mpr ⟨he_mem, hnotdrop⟩
              have hev := evalKeys_mem_eq db S lv₁ lv₂ _ _ hmem_filt hfilt_eq
              simpa [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, hget₁, hget₂] using hev
            have hvn := hv.1 nm hnm_mem
            exact pairwise_unique hvn.2 hr₁ hr₂ (fun h => h hkeys_eq) (fun h => h hkeys_eq.symm)
          subst hr_eq
          apply evalKeys_congr_mem
          intro e he
          by_cases hdrop : isDropGroupKey S.length pos nm.key items e = true
          · cases e with
            | col l p c =>
              simp only [isDropGroupKey, Bool.and_eq_true, beq_iff_eq] at hdrop
              obtain ⟨⟨⟨rfl, rfl⟩, _⟩, _⟩ := hdrop
              simp [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, hget₁, hget₂]
            | _ => cases hdrop
          · have hnd : (!isDropGroupKey S.length pos nm.key items e) = true := by
              cases h : isDropGroupKey S.length pos nm.key items e <;> simp_all
            exact evalKeys_mem_eq db S lv₁ lv₂ _ e (List.mem_filter.mpr ⟨he, hnd⟩) hfilt_eq
        · intro heq
          exact evalKeys_sublist_eq db S lv₁ lv₂ ks _ heq

theorem minimizePkGroupByOnSelect_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (minimizePkGroupByOnSelect m S.length q) = evalSelect db S q := by
  unfold minimizePkGroupByOnSelect
  split
  · rename_i d items froms filter k ks ord off lim
    dsimp only
    let ks' := (List.range froms.length).foldl (minimizePkGroupByStep m S.length froms items) (k :: ks)
    have hiff : ∀ lv₁ ∈ evalFroms db S froms [[]], ∀ lv₂ ∈ evalFroms db S froms [[]],
        evalKeys db (S ++ [lv₁]) ks' = evalKeys db (S ++ [lv₂]) ks' ↔
        evalKeys db (S ++ [lv₁]) (k :: ks) = evalKeys db (S ++ [lv₂]) (k :: ks) := by
      have hfold : ∀ (ps : List Nat) (acc : List Expr),
          (∀ lv₁ ∈ evalFroms db S froms [[]], ∀ lv₂ ∈ evalFroms db S froms [[]],
            evalKeys db (S ++ [lv₁]) acc = evalKeys db (S ++ [lv₂]) acc ↔
            evalKeys db (S ++ [lv₁]) (k :: ks) = evalKeys db (S ++ [lv₂]) (k :: ks)) →
          ∀ lv₁ ∈ evalFroms db S froms [[]], ∀ lv₂ ∈ evalFroms db S froms [[]],
            evalKeys db (S ++ [lv₁]) (ps.foldl (minimizePkGroupByStep m S.length froms items) acc) =
              evalKeys db (S ++ [lv₂]) (ps.foldl (minimizePkGroupByStep m S.length froms items) acc) ↔
            evalKeys db (S ++ [lv₁]) (k :: ks) = evalKeys db (S ++ [lv₂]) (k :: ks) := by
        intro ps
        induction ps with
        | nil => intro acc hacc; exact hacc
        | cons p rest ih =>
          intro acc hacc
          apply ih
          intro lv₁ h1 lv₂ h2
          exact (minimizePkGroupByStep_key_iff hv S froms items acc p lv₁ h1 lv₂ h2).trans (hacc lv₁ h1 lv₂ h2)
      exact hfold (List.range froms.length) (k :: ks) (fun _ _ _ _ => Iff.rfl)
    split
    · cases hks' : ks' with
      | nil => simp [ks', hks']
      | cons k' rest' =>
        simp only [evalSelect]
        have hgb : groupBy (fun lv => evalKeys db (S ++ [lv]) (k' :: rest'))
              ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) =
            groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks))
              ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
          apply groupBy_congr_key_iff
          intro a ha b hb
          have := hiff a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
          rwa [hks'] at this
        dsimp only [ks'] at hks'
        simp only [hks', evalSelect, hgb]
    · rfl
  · rfl

theorem minimizePkGroupBy_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Query) :
    evalQuery db (minimizePkGroupBy m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (minimizePkGroupByOnSelect_sound hv) [] q

/-! ### Soundness of Sub-pass 3 (`eagerAggTop`) -/

mutual
private theorem evalExpr_ext_of_pure_cp (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (e : Expr) (d : Nat),
      Expr.allCols none (fun l _ _ => decide (l < bound)) d e = true →
      exprPure e = true →
      evalExpr db S₂ g₂ e = evalExpr db S₁ g₁ e
  | .col l p c, _, hcol, _ => by
    simp only [Expr.allCols, decide_eq_true_eq] at hcol
    simp only [evalExpr, lookupCol, hpref l hcol]
  | .lit _, _, _, _ => rfl
  | .cmp _ a b, d, hcol, hp | .arith _ a b, d, hcol, hp | .and a b, d, hcol, hp
  | .or a b, d, hcol, hp | .strPred _ a b, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, evalExpr_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref a d hcol.1 hp.1,
      evalExpr_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref b d hcol.2 hp.2]
  | .not a, d, hcol, hp | .isNull a, d, hcol, hp | .isNotNull a, d, hcol, hp
  | .size a, d, hcol, hp | .abs a, d, hcol, hp => by
    simp only [evalExpr, evalExpr_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref a d hcol hp]
  | .caseWhen arms o, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, evalArms_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref arms d hcol.1 hp.1,
      evalExpr_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref o d hcol.2 hp.2]
  | .fn _ args, d, hcol, hp | .array args, d, hcol, hp => by
    simp only [evalExpr, evalValues_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref args d hcol hp]
  | .countStar, _, _, hp | .agg _ _, _, _, hp | .exists _, _, _, hp | .sub _, _, _, hp => by cases hp

private theorem evalValues_ext_of_pure_cp (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (es : List Expr) (d : Nat),
      exprsAllCols none (fun l _ _ => decide (l < bound)) d es = true →
      exprsPure es = true →
      evalValues db S₂ g₂ es = evalValues db S₁ g₁ es
  | [], _, _, _ => rfl
  | e :: es, d, hcol, hp => by
    simp only [exprsAllCols, Bool.and_eq_true] at hcol
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [evalValues, evalExpr_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref e d hcol.1 hp.1,
      evalValues_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref es d hcol.2 hp.2]

private theorem evalArms_ext_of_pure_cp (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (arms : List (Expr × Expr)) (d : Nat),
      armsAllCols none (fun l _ _ => decide (l < bound)) d arms = true →
      armsPure arms = true →
      evalArms db S₂ g₂ arms = evalArms db S₁ g₁ arms
  | [], _, _, _ => rfl
  | (c, t) :: rest, d, ha, hpa => by
    simp only [armsAllCols, Bool.and_eq_true] at ha
    simp only [armsPure, Bool.and_eq_true] at hpa
    simp only [evalArms,
      evalExpr_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref c d ha.1.1 hpa.1.1,
      evalExpr_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref t d ha.1.2 hpa.1.2,
      evalArms_ext_of_pure_cp db S₁ S₂ g₁ g₂ bound hpref rest d ha.2 hpa.2]
end

mutual
private theorem allCols_mono_pure_cp (P Q : Nat → Nat → String → Bool)
    (himp : ∀ l p c, P l p c = true → Q l p c = true) :
    ∀ (e : Expr) (d : Nat), exprPure e = true → Expr.allCols none P d e = true →
      Expr.allCols none Q d e = true
  | .col l p c, _, _, hc => himp l p c hc
  | .lit _, _, _, _ => rfl
  | .cmp _ a b, d, hp, hc | .arith _ a b, d, hp, hc | .and a b, d, hp, hc
  | .or a b, d, hp, hc | .strPred _ a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc ⊢
    exact ⟨allCols_mono_pure_cp P Q himp a d hp.1 hc.1, allCols_mono_pure_cp P Q himp b d hp.2 hc.2⟩
  | .not a, d, hp, hc | .isNull a, d, hp, hc | .isNotNull a, d, hp, hc
  | .size a, d, hp, hc | .abs a, d, hp, hc => allCols_mono_pure_cp P Q himp a d hp hc
  | .caseWhen arms o, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc ⊢
    exact ⟨armsAllCols_mono_pure_cp P Q himp arms d hp.1 hc.1, allCols_mono_pure_cp P Q himp o d hp.2 hc.2⟩
  | .fn _ args, d, hp, hc | .array args, d, hp, hc => exprsAllCols_mono_pure_cp P Q himp args d hp hc
  | .countStar, _, hp, _ | .agg _ _, _, hp, _ | .exists _, _, hp, _ | .sub _, _, hp, _ => by cases hp

private theorem exprsAllCols_mono_pure_cp (P Q : Nat → Nat → String → Bool)
    (himp : ∀ l p c, P l p c = true → Q l p c = true) :
    ∀ (es : List Expr) (d : Nat), exprsPure es = true → exprsAllCols none P d es = true →
      exprsAllCols none Q d es = true
  | [], _, _, _ => rfl
  | e :: es, d, hp, hc => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsAllCols, Bool.and_eq_true] at hc ⊢
    exact ⟨allCols_mono_pure_cp P Q himp e d hp.1 hc.1, exprsAllCols_mono_pure_cp P Q himp es d hp.2 hc.2⟩

private theorem armsAllCols_mono_pure_cp (P Q : Nat → Nat → String → Bool)
    (himp : ∀ l p c, P l p c = true → Q l p c = true) :
    ∀ (arms : List (Expr × Expr)) (d : Nat), armsPure arms = true → armsAllCols none P d arms = true →
      armsAllCols none Q d arms = true
  | [], _, _, _ => rfl
  | (c, t) :: rest, d, hp, hc => by
    simp only [armsPure, Bool.and_eq_true] at hp
    simp only [armsAllCols, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨allCols_mono_pure_cp P Q himp c d hp.1.1 hc.1.1,
      allCols_mono_pure_cp P Q himp t d hp.1.2 hc.1.2⟩,
      armsAllCols_mono_pure_cp P Q himp rest d hp.2 hc.2⟩
end

mutual
private theorem exprPure_mapCols_col (f : Nat → Nat → String → Expr)
    (hf : ∀ l p c, exprPure (f l p c) = true) :
    ∀ (e : Expr) (d : Nat), exprPure e = true → exprPure (Expr.mapCols none f d e) = true
  | .col l p c, _, _ => hf l p c
  | .lit _, _, _ => rfl
  | .cmp _ a b, d, hp | .arith _ a b, d, hp | .and a b, d, hp
  | .or a b, d, hp | .strPred _ a b, d, hp => by
    simp only [Expr.mapCols, exprPure, Bool.and_eq_true] at hp ⊢
    exact ⟨exprPure_mapCols_col f hf a d hp.1, exprPure_mapCols_col f hf b d hp.2⟩
  | .not a, d, hp | .isNull a, d, hp | .isNotNull a, d, hp
  | .size a, d, hp | .abs a, d, hp => exprPure_mapCols_col f hf a d hp
  | .caseWhen arms o, d, hp => by
    simp only [Expr.mapCols, exprPure, Bool.and_eq_true] at hp ⊢
    exact ⟨armsPure_mapCols_col f hf arms d hp.1, exprPure_mapCols_col f hf o d hp.2⟩
  | .fn _ args, d, hp | .array args, d, hp => exprsPure_mapCols_col f hf args d hp
  | .countStar, _, hp | .agg _ _, _, hp | .exists _, _, hp | .sub _, _, hp => by cases hp

private theorem exprsPure_mapCols_col (f : Nat → Nat → String → Expr)
    (hf : ∀ l p c, exprPure (f l p c) = true) :
    ∀ (es : List Expr) (d : Nat), exprsPure es = true → exprsPure (exprsMapCols none f d es) = true
  | [], _, _ => rfl
  | e :: es, d, hp => by
    simp only [exprsMapCols, exprsPure, Bool.and_eq_true] at hp ⊢
    exact ⟨exprPure_mapCols_col f hf e d hp.1, exprsPure_mapCols_col f hf es d hp.2⟩

private theorem armsPure_mapCols_col (f : Nat → Nat → String → Expr)
    (hf : ∀ l p c, exprPure (f l p c) = true) :
    ∀ (arms : List (Expr × Expr)) (d : Nat), armsPure arms = true → armsPure (armsMapCols none f d arms) = true
  | [], _, _ => rfl
  | (c, t) :: rest, d, hp => by
    simp only [armsMapCols, armsPure, Bool.and_eq_true] at hp ⊢
    exact ⟨⟨exprPure_mapCols_col f hf c d hp.1.1, exprPure_mapCols_col f hf t d hp.1.2⟩,
      armsPure_mapCols_col f hf rest d hp.2⟩
end

mutual
private theorem allCols_mapCols_lt1 (f : Nat → Nat → String → Expr)
    (hf : ∀ l p c, (l == 0 && p == 0) = true → Expr.allCols none (fun l' _ _ => decide (l' < 1)) 1 (f l p c) = true) :
    ∀ (e : Expr) (d : Nat), exprPure e = true →
      Expr.allCols none (fun l p _ => l == 0 && p == 0) d e = true →
      Expr.allCols none (fun l' _ _ => decide (l' < 1)) 1 (Expr.mapCols none f d e) = true
  | .col l p c, _, _, hc => hf l p c hc
  | .lit _, _, _, _ => rfl
  | .cmp _ a b, d, hp, hc | .arith _ a b, d, hp, hc | .and a b, d, hp, hc
  | .or a b, d, hp, hc | .strPred _ a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.mapCols, Expr.allCols, Bool.and_eq_true] at hc ⊢
    exact ⟨allCols_mapCols_lt1 f hf a d hp.1 hc.1, allCols_mapCols_lt1 f hf b d hp.2 hc.2⟩
  | .not a, d, hp, hc | .isNull a, d, hp, hc | .isNotNull a, d, hp, hc
  | .size a, d, hp, hc | .abs a, d, hp, hc => allCols_mapCols_lt1 f hf a d hp hc
  | .caseWhen arms o, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.mapCols, Expr.allCols, Bool.and_eq_true] at hc ⊢
    exact ⟨armsAllCols_mapCols_lt1 f hf arms d hp.1 hc.1, allCols_mapCols_lt1 f hf o d hp.2 hc.2⟩
  | .fn _ args, d, hp, hc | .array args, d, hp, hc => exprsAllCols_mapCols_lt1 f hf args d hp hc
  | .countStar, _, hp, _ | .agg _ _, _, hp, _ | .exists _, _, hp, _ | .sub _, _, hp, _ => by cases hp

private theorem exprsAllCols_mapCols_lt1 (f : Nat → Nat → String → Expr)
    (hf : ∀ l p c, (l == 0 && p == 0) = true → Expr.allCols none (fun l' _ _ => decide (l' < 1)) 1 (f l p c) = true) :
    ∀ (es : List Expr) (d : Nat), exprsPure es = true →
      exprsAllCols none (fun l p _ => l == 0 && p == 0) d es = true →
      exprsAllCols none (fun l' _ _ => decide (l' < 1)) 1 (exprsMapCols none f d es) = true
  | [], _, _, _ => rfl
  | e :: es, d, hp, hc => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsMapCols, exprsAllCols, Bool.and_eq_true] at hc ⊢
    exact ⟨allCols_mapCols_lt1 f hf e d hp.1 hc.1, exprsAllCols_mapCols_lt1 f hf es d hp.2 hc.2⟩

private theorem armsAllCols_mapCols_lt1 (f : Nat → Nat → String → Expr)
    (hf : ∀ l p c, (l == 0 && p == 0) = true → Expr.allCols none (fun l' _ _ => decide (l' < 1)) 1 (f l p c) = true) :
    ∀ (arms : List (Expr × Expr)) (d : Nat), armsPure arms = true →
      armsAllCols none (fun l p _ => l == 0 && p == 0) d arms = true →
      armsAllCols none (fun l' _ _ => decide (l' < 1)) 1 (armsMapCols none f d arms) = true
  | [], _, _, _ => rfl
  | (c, t) :: rest, d, hp, hc => by
    simp only [armsPure, Bool.and_eq_true] at hp
    simp only [armsMapCols, armsAllCols, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨allCols_mapCols_lt1 f hf c d hp.1.1 hc.1.1, allCols_mapCols_lt1 f hf t d hp.1.2 hc.1.2⟩,
      armsAllCols_mapCols_lt1 f hf rest d hp.2 hc.2⟩
end

private theorem nodeEdgeFk_props {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db)
    {nt : String} {nk : List String} {et : String} {fk : List String}
    (h : nodeEdgeFkDeclared m nt nk et fk = true) :
    (db nt).Nodup ∧
    (∀ r ∈ db nt, ∀ k ∈ nk, (r k).isSome) ∧
    (∀ r₁ ∈ db nt, ∀ r₂ ∈ db nt, nk.map r₁ = nk.map r₂ → r₁ = r₂) ∧
    (∀ er ∈ db et, ∃ nr ∈ db nt, keyEq (nk.map nr) (fk.map er) = true) := by
  simp only [nodeEdgeFkDeclared, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hndLbl⟩, hem⟩ := h
  obtain ⟨em, hem_mem, hcond⟩ := List.any_eq_true.mp hem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
  obtain ⟨rfl, hside⟩ := hcond
  rcases hside with ⟨rfl, hnm⟩ | ⟨rfl, hnm⟩
  · obtain ⟨nm, hnm_mem, hnm_cond⟩ := List.any_eq_true.mp hnm
    simp only [Bool.and_eq_true, beq_iff_eq] at hnm_cond
    obtain ⟨⟨hlbl, rfl⟩, rfl⟩ := hnm_cond
    have hvn := hv.1 nm hnm_mem
    refine ⟨hvn.2.imp fun hne heq => hne (by subst heq; rfl), hvn.1,
      fun r₁ h₁ r₂ h₂ heq => pairwise_unique hvn.2 h₁ h₂ (fun h' => h' heq) (fun h' => h' heq.symm),
      fun er her => ?_⟩
    obtain ⟨⟨ns, hns, hns_lbl, nr, hnr, hkeq⟩, _⟩ := href em hem_mem er her
    have heq : ns = nm := unique_node_by_label hndLbl hns hnm_mem (by rw [hns_lbl, hlbl])
    subst heq; exact ⟨nr, hnr, hkeq⟩
  · obtain ⟨nm, hnm_mem, hnm_cond⟩ := List.any_eq_true.mp hnm
    simp only [Bool.and_eq_true, beq_iff_eq] at hnm_cond
    obtain ⟨⟨hlbl, rfl⟩, rfl⟩ := hnm_cond
    have hvn := hv.1 nm hnm_mem
    refine ⟨hvn.2.imp fun hne heq => hne (by subst heq; rfl), hvn.1,
      fun r₁ h₁ r₂ h₂ heq => pairwise_unique hvn.2 h₁ h₂ (fun h' => h' heq) (fun h' => h' heq.symm),
      fun er her => ?_⟩
    obtain ⟨_, ⟨ns, hns, hns_lbl, nr, hnr, hkeq⟩⟩ := href em hem_mem er her
    have heq : ns = nm := unique_node_by_label hndLbl hns hnm_mem (by rw [hns_lbl, hlbl])
    subst heq; exact ⟨nr, hnr, hkeq⟩

private theorem isPkFkEq_eval (db : Tables α) (nr er : Row α) (k f : String) (e : Expr)
    (h : isPkFkEq k f e = true) :
    isTrue (evalExpr db [[nr, er]] [] e) = true ↔ ∃ v, nr k = some v ∧ er f = some v := by
  cases e with
  | cmp op a b =>
    cases op <;> try cases h
    cases a <;> cases b <;> try (simp [isPkFkEq] at h)
    rename_i l1 p1 c1 l2 p2 c2
    cases l1 <;> cases l2 <;> try (simp [isPkFkEq] at h)
    cases p1 with
    | zero =>
      cases p2 with
      | zero => simp [isPkFkEq] at h
      | succ p2' =>
        cases p2' with
        | zero =>
          simp only [isPkFkEq, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hc1, hc2⟩ := h; subst c1; subst c2
          simp only [evalExpr, lookupCol, List.getElem?_cons_zero, List.getElem?_cons_succ]
          exact isTrue_cmpCell_eq_iff (nr k) (er f)
        | succ _ => simp [isPkFkEq] at h
    | succ p1' =>
      cases p1' with
      | zero =>
        cases p2 with
        | zero =>
          simp only [isPkFkEq, Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨hc1, hc2⟩ := h; subst c1; subst c2
          simp only [evalExpr, lookupCol, List.getElem?_cons_zero, List.getElem?_cons_succ]
          rw [isTrue_cmpCell_eq_iff]
          exact ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2, h1⟩⟩
        | succ _ => simp [isPkFkEq] at h
      | succ _ => simp [isPkFkEq] at h
  | _ => cases h

private theorem holdsAll_eager_split (db : Tables α) (nr er : Row α)
    (nk fk : List String) (hlen : nk.length = fk.length) (filter : List Expr)
    (hallJoin : (nk.zip fk).all (fun p => filter.any (isPkFkEq p.1 p.2)) = true)
    (hallOk : filter.all (fun e => isEdgeOnlyFilter e || (nk.zip fk).any (fun p => isPkFkEq p.1 p.2 e)) = true) :
    holdsAll db [[nr, er]] filter =
      (keyEq (nk.map nr) (fk.map er) &&
       holdsAll db [[er]] ((filter.filter isEdgeOnlyFilter).map (Expr.mapCols none remapPos1To0 1))) := by
  have hedge_eval : ∀ e, isEdgeOnlyFilter e = true →
      evalExpr db [[er]] [] (Expr.mapCols none remapPos1To0 1 e) = evalExpr db [[nr, er]] [] e := by
    intro e he
    simp only [isEdgeOnlyFilter, Bool.and_eq_true] at he
    have haux : ∀ (e : Expr) (d : Nat), exprPure e = true →
        Expr.allCols none (fun l p _ => l == 0 && p == 1) d e = true →
        evalExpr db [[er]] [] (Expr.mapCols none remapPos1To0 d e) = evalExpr db [[nr, er]] [] e := by
      intro e d hp hc
      have hcol : ∀ l p c, (l == 0 && p == 1) = true →
          evalExpr db [[er]] [] (remapPos1To0 l p c) = lookupCol [[nr, er]] l p c := by
        intro l p c hlp
        simp only [Bool.and_eq_true, beq_iff_eq] at hlp
        obtain ⟨rfl, rfl⟩ := hlp
        rfl
      -- Same structural induction as `evalExpr_mapCols_pure` via `evalExpr_mapCols`
      let R : Nat → Stack α → Stack α → Prop := fun _ S₁ S₂ =>
        S₁.length = S₂.length ∧ 0 < S₁.length ∧
        (∀ l, l ≠ 0 → S₁[l]? = S₂[l]?) ∧
        (∀ lv₁ lv₂, S₁[0]? = some lv₁ → S₂[0]? = some lv₂ → lv₁ = [nr, er] ∧ lv₂ = [er])
      have hspec : MapColsSpec db none (fun l p _ => l == 0 && p == 1) remapPos1To0 R := {
        push := fun _ S₁ S₂ lv h _ => by
          obtain ⟨hl, hlt, hoth, hlv⟩ := h
          refine ⟨by simp [hl], by simp, fun l hln => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
          · by_cases h1 : l < S₁.length
            · rw [List.getElem?_append_left h1, List.getElem?_append_left (by omega)]; exact hoth l hln
            · by_cases h2 : l < S₁.length + 1
              · have : l = S₁.length := by omega
                subst this; simp [hl]
              · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · rw [List.getElem?_append_left hlt] at h1
            rw [List.getElem?_append_left (by omega)] at h2
            exact hlv lv₁ lv₂ h1 h2
        onStop := fun _ _ _ _ h => by cases h
        onCol := fun _ S₁ S₂ _ _ l p c h _ hpred => by
          obtain ⟨hl, hlt, _, hlv⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          obtain ⟨rfl, rfl⟩ := hpred
          cases h1 : S₁[0]? with
          | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
          | some lv₁ =>
            cases h2 : S₂[0]? with
            | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
            | some lv₂ =>
              obtain ⟨rfl, rfl⟩ := hlv lv₁ lv₂ h1 h2
              simp [remapPos1To0, evalExpr, lookupCol, h1, h2]
      }
      have hrel : R d [[nr, er]] [[er]] :=
        ⟨rfl, Nat.zero_lt_one, fun l hl => by cases l with | zero => exact absurd rfl hl | succ _ => rfl,
         fun lv₁ lv₂ h1 h2 => by
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2; exact ⟨rfl, rfl⟩⟩
      exact evalExpr_mapCols hspec hrel .nil e hc
    exact haux e 1 he.1 he.2
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  have hholds_iff : ∀ (S : Stack α) (fs : List Expr),
      holdsAll db S fs = true ↔ ∀ e ∈ fs, isTrue (evalExpr db S [] e) = true := by
    intro S fs
    induction fs with
    | nil => simp [holdsAll]
    | cons x xs ih => simp [holdsAll, ih]
  rw [hholds_iff, hholds_iff]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · simp only [keyEq, List.length_map, hlen, beq_self_eq_true, Bool.true_and, List.all_eq_true]
      intro pair hpair
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpair
      have hilt2 : i < fk.length := by simp [hlen] at hi; exact hi
      have hilt : i < nk.length := by omega
      have hzip_mem : (nk[i], fk[i]) ∈ nk.zip fk := by
        have hltz : i < (nk.zip fk).length := by simp [hlen, hilt2]
        have : (nk.zip fk)[i]'hltz = (nk[i], fk[i]) := by simp [List.getElem_zip]
        rw [← this]; exact List.getElem_mem hltz
      have hany := List.all_eq_true.mp hallJoin _ hzip_mem
      obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp hany
      obtain ⟨v, hv1, hv2⟩ := (isPkFkEq_eval db nr er nk[i] fk[i] e he_eq).mp (hall e he_mem)
      simp [List.getElem_zip, hv1, hv2]
    · intro e' he'
      obtain ⟨e, he_f, rfl⟩ := List.mem_map.mp he'
      obtain ⟨he_mem, he_edge⟩ := List.mem_filter.mp he_f
      rw [hedge_eval e he_edge]
      exact hall e he_mem
  · rintro ⟨hkeq, hedge⟩ e he_mem
    have hok := List.all_eq_true.mp hallOk e he_mem
    simp only [Bool.or_eq_true] at hok
    rcases hok with hed | hpk
    · rw [← hedge_eval e hed]
      exact hedge _ (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he_mem, hed⟩, rfl⟩)
    · obtain ⟨⟨k, f⟩, hkf_mem, he_eq⟩ := List.any_eq_true.mp hpk
      rw [isPkFkEq_eval db nr er k f e he_eq]
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hkf_mem
      have hilt2 : i < fk.length := by simp [hlen] at hi; exact hi
      have hilt : i < nk.length := by omega
      have hkf : (k, f) = (nk[i], fk[i]) := by rw [← hget]; simp [List.getElem_zip]
      cases hkf
      simp only [keyEq, List.length_map, hlen, beq_self_eq_true, Bool.true_and, List.all_eq_true] at hkeq
      have hpair_mem : (nr nk[i], er fk[i]) ∈ (nk.map nr).zip (fk.map er) := by
        have hltz : i < ((nk.map nr).zip (fk.map er)).length := by simp [hlen, hilt2]
        have : ((nk.map nr).zip (fk.map er))[i]'hltz = (nr nk[i], er fk[i]) := by simp [List.getElem_zip]
        rw [← this]; exact List.getElem_mem hltz
      have hmatch := hkeq _ hpair_mem
      cases h1 : nr nk[i] with
      | none => rw [h1] at hmatch; simp at hmatch
      | some v1 =>
        cases h2 : er fk[i] with
        | none => rw [h1, h2] at hmatch; simp at hmatch
        | some v2 =>
          rw [h1, h2] at hmatch
          simp only [decide_eq_true_eq] at hmatch
          exact ⟨v1, rfl, by rw [hmatch]⟩

private theorem holdsAll_eagerJoinConds (db : Tables α)
    (innerRow : OutRow α) (nr : Row α) (nk : List String)
    (_hpk : ∀ i (hi : i < nk.length), lookupCell innerRow ("__epk" ++ toString i) = nr nk[i] → True)
    (fkVal : List (Option α)) (hflen : fkVal.length = nk.length)
    (hrow : ∀ i (hi : i < nk.length), lookupCell innerRow ("__epk" ++ toString i) = fkVal[i]) :
    holdsAll db [[lookupCell innerRow, nr]] (eagerJoinConds nk) = keyEq fkVal (nk.map nr) := by
  unfold eagerJoinConds
  have haux : ∀ (l : List Nat), (∀ i ∈ l, i < nk.length) →
      holdsAll db [[lookupCell innerRow, nr]]
        (l.filterMap fun i => match nk[i]? with
          | some k => some (.cmp .eq (.col 0 0 ("__epk" ++ toString i)) (.col 0 1 k))
          | none => none) =
      l.all fun i => match (fkVal[i]?.join, nk[i]?.bind (fun k => nr k)) with
        | (some a, some b) => decide (a = b) | _ => false := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i is ih =>
      have hi : i < nk.length := hl i List.mem_cons_self
      have hget : nk[i]? = some nk[i] := List.getElem?_eq_getElem hi
      have hfget : fkVal[i]? = some fkVal[i] := List.getElem?_eq_getElem (by omega)
      simp only [List.filterMap_cons, hget, holdsAll, List.all_cons, evalExpr, lookupCol,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some_bind, hfget, Option.join,
        hrow i hi, ih (fun j hj => hl j (List.mem_cons_of_mem i hj))]
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [isTrue_cmpCell_eq_iff]
      cases fkVal[i] with
      | none => cases nr nk[i] <;> simp
      | some a =>
        cases nr nk[i] with
        | none => simp
        | some b =>
          simp only [Option.some.injEq, decide_eq_true_eq, id_eq]
          exact ⟨fun ⟨x, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨b, h, rfl⟩⟩
  rw [haux (List.range nk.length) (fun i hi => List.mem_range.mp hi)]
  simp only [keyEq, List.length_map, hflen, beq_self_eq_true, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro hall p hp
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hp
    have hilt : i < nk.length := by simp [hflen] at hi; exact hi
    have hp_eq : p = (fkVal[i], nr nk[i]) := by rw [← heq]; simp [List.getElem_zip]
    subst hp_eq
    have := hall i (List.mem_range.mpr hilt)
    simpa [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem (by omega : i < fkVal.length)] using this
  · intro hall i hi
    have hilt : i < nk.length := List.mem_range.mp hi
    have hmem : (fkVal[i], nr nk[i]) ∈ fkVal.zip (nk.map nr) := by
      have hltz : i < (fkVal.zip (nk.map nr)).length := by simp [hflen, hilt]
      have : (fkVal.zip (nk.map nr))[i]'hltz = (fkVal[i], nr nk[i]) := by simp [List.getElem_zip]
      rw [← this]; exact List.getElem_mem hltz
    have := hall _ hmem
    simpa [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem (by omega : i < fkVal.length)] using this

private theorem evalItems_eager_eq (db : Tables α)
    (nr : Row α) (es : List (Row α)) (fk : List String)
    (items : List (Expr × String))
    (hok : items.all (fun it => isEdgeOnlyAgg it.1 || isNodeOnlyExpr it.1) = true)
    (hnd : ((buildEagerItems fk items).1.map Prod.snd).Nodup) :
    let innerRow := evalItems db [[es.headD nullRow]] (es.map fun er => [er]) (buildEagerItems fk items).1
    evalItems db [[lookupCell innerRow, nr]] [[lookupCell innerRow, nr]] (buildEagerItems fk items).2 =
    evalItems db [[nr, es.headD nullRow]] (es.map fun er => [nr, er]) items := by
  intro innerRow
  -- Helper: lookupCell on `evalItems ... l` when `l.map Prod.snd` is `Nodup` and `(e, alias) ∈ l`
  have hlookup_in : ∀ (e : Expr) (alias : String), (e, alias) ∈ (buildEagerItems fk items).1 →
      lookupCell innerRow alias = evalExpr db [[es.headD nullRow]] (es.map fun er => [er]) e := by
    intro e alias hmem
    have haux : ∀ (l : List (Expr × String)), (l.map Prod.snd).Nodup → (e, alias) ∈ l →
        lookupCell (evalItems db [[es.headD nullRow]] (es.map fun er => [er]) l) alias =
        evalExpr db [[es.headD nullRow]] (es.map fun er => [er]) e := by
      intro l hl hm
      induction l with
      | nil => cases hm
      | cons x xs ih =>
        rcases x with ⟨ex, nx⟩
        rw [List.map_cons, List.nodup_cons] at hl
        simp only [evalItems, lookupCell, List.find?_cons]
        rcases List.mem_cons.mp hm with heq | hxs
        · cases heq; simp
        · have hne : (nx == alias) = false := by
            apply Bool.eq_false_iff.mpr; intro hb
            have : nx = alias := beq_iff_eq.mp hb
            subst this; exact hl.1 (List.mem_map.mpr ⟨(e, nx), hxs, rfl⟩)
          simp only [hne]; exact ih hl.2 hxs
    exact haux _ hnd hmem
  -- Evaluate edge-only aggregate under `remapPos1To0`
  have hagg_eq : ∀ e, isEdgeOnlyAgg e = true →
      evalExpr db [[es.headD nullRow]] (es.map fun er => [er]) (Expr.mapCols none remapPos1To0 1 e) =
      evalExpr db [[nr, es.headD nullRow]] (es.map fun er => [nr, er]) e := by
    intro e he
    cases e with
    | countStar => simp [Expr.mapCols, evalExpr]
    | agg fn arg =>
      simp only [isEdgeOnlyAgg, Bool.and_eq_true] at he
      simp only [Expr.mapCols, evalExpr, List.map_map, Function.comp_def]
      congr 1; apply List.map_congr_left; intro er _
      let R : Nat → Stack α → Stack α → Prop := fun _ S₁ S₂ =>
        S₁.length = S₂.length ∧ 0 < S₁.length ∧
        (∀ l, l ≠ 0 → S₁[l]? = S₂[l]?) ∧
        (∀ lv₁ lv₂, S₁[0]? = some lv₁ → S₂[0]? = some lv₂ → lv₁ = [nr, er] ∧ lv₂ = [er])
      have hspec : MapColsSpec db none (fun l p _ => l == 0 && p == 1) remapPos1To0 R := {
        push := fun _ S₁ S₂ lv h _ => by
          obtain ⟨hl, hlt, hoth, hlv⟩ := h
          refine ⟨by simp [hl], by simp, fun l hln => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
          · by_cases h1 : l < S₁.length
            · rw [List.getElem?_append_left h1, List.getElem?_append_left (by omega)]; exact hoth l hln
            · by_cases h2 : l < S₁.length + 1
              · have : l = S₁.length := by omega
                subst this; simp [hl]
              · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · rw [List.getElem?_append_left hlt] at h1
            rw [List.getElem?_append_left (by omega)] at h2
            exact hlv lv₁ lv₂ h1 h2
        onStop := fun _ _ _ _ h => by cases h
        onCol := fun _ S₁ S₂ _ _ l p c h _ hpred => by
          obtain ⟨hl, hlt, _, hlv⟩ := h
          simp only [Bool.and_eq_true, beq_iff_eq] at hpred
          obtain ⟨rfl, rfl⟩ := hpred
          cases h1 : S₁[0]? with
          | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
          | some lv₁ =>
            cases h2 : S₂[0]? with
            | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
            | some lv₂ =>
              obtain ⟨rfl, rfl⟩ := hlv lv₁ lv₂ h1 h2
              simp [remapPos1To0, evalExpr, lookupCol, h1, h2]
      }
      have hrel : R 1 [[nr, er]] [[er]] :=
        ⟨rfl, Nat.zero_lt_one, fun l hl => by cases l with | zero => exact absurd rfl hl | succ _ => rfl,
         fun lv₁ lv₂ h1 h2 => by
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
          subst h1; subst h2; exact ⟨rfl, rfl⟩⟩
      exact evalExpr_mapCols hspec hrel .nil arg he.2
    | _ => cases he
  -- Evaluate node-only pure expr under `remapPos0To1`
  have hnode_eq : ∀ e, isNodeOnlyExpr e = true →
      evalExpr db [[lookupCell innerRow, nr]] [[lookupCell innerRow, nr]] (Expr.mapCols none remapPos0To1 1 e) =
      evalExpr db [[nr, es.headD nullRow]] (es.map fun er => [nr, er]) e := by
    intro e he
    simp only [isNodeOnlyExpr, Bool.and_eq_true] at he
    have h1 : evalExpr db [[nr, es.headD nullRow]] (es.map fun er => [nr, er]) e =
        evalExpr db [[nr, es.headD nullRow]] [] e := by
      have hlt : Expr.allCols none (fun l _ _ => decide (l < 1)) 1 e = true := by
        have haux : ∀ (e : Expr) (d : Nat), exprPure e = true →
            Expr.allCols none (fun l p _ => l == 0 && p == 0) d e = true →
            Expr.allCols none (fun l _ _ => decide (l < 1)) d e = true := by
          intro e d hp hc
          -- `l == 0 && p == 0` implies `l < 1`
          exact allCols_mono_pure_cp _ _ (fun l p _ h => by
            simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1]) e d hp hc
        exact haux e 1 he.1 he.2
      exact evalExpr_ext_of_pure_cp db [[nr, es.headD nullRow]] [[nr, es.headD nullRow]]
        [] (es.map fun er => [nr, er]) 1 (fun _ _ => rfl) e 1 hlt he.1
    rw [h1]
    have h2 : evalExpr db [[lookupCell innerRow, nr]] [[lookupCell innerRow, nr]] (Expr.mapCols none remapPos0To1 1 e) =
        evalExpr db [[lookupCell innerRow, nr]] [] (Expr.mapCols none remapPos0To1 1 e) := by
      have hp' : exprPure (Expr.mapCols none remapPos0To1 1 e) = true := exprPure_mapCols_col remapPos0To1 (fun l p c => by
        simp only [remapPos0To1]; split <;> rfl) e 1 he.1
      have hlt' : Expr.allCols none (fun l _ _ => decide (l < 1)) 1 (Expr.mapCols none remapPos0To1 1 e) = true :=
        allCols_mapCols_lt1 remapPos0To1 (fun l p _ h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [remapPos0To1, h.1, h.2]) e 1 he.1 he.2
      exact evalExpr_ext_of_pure_cp db [[lookupCell innerRow, nr]] [[lookupCell innerRow, nr]]
        [] [[lookupCell innerRow, nr]] 1 (fun _ _ => rfl) _ 1 hlt' hp'
    rw [h2]
    let R : Nat → Stack α → Stack α → Prop := fun _ S₁ S₂ =>
      S₁.length = S₂.length ∧ 0 < S₁.length ∧
      (∀ l, l ≠ 0 → S₁[l]? = S₂[l]?) ∧
      (∀ lv₁ lv₂, S₁[0]? = some lv₁ → S₂[0]? = some lv₂ → lv₁ = [nr, es.headD nullRow] ∧ lv₂ = [lookupCell innerRow, nr])
    have hspec : MapColsSpec db none (fun l p _ => l == 0 && p == 0) remapPos0To1 R := {
      push := fun _ S₁ S₂ lv h _ => by
        obtain ⟨hl, hlt, hoth, hlv⟩ := h
        refine ⟨by simp [hl], by simp, fun l hln => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
        · by_cases h1 : l < S₁.length
          · rw [List.getElem?_append_left h1, List.getElem?_append_left (by omega)]; exact hoth l hln
          · by_cases h2 : l < S₁.length + 1
            · have : l = S₁.length := by omega
              subst this; simp [hl]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
        · rw [List.getElem?_append_left hlt] at h1
          rw [List.getElem?_append_left (by omega)] at h2
          exact hlv lv₁ lv₂ h1 h2
      onStop := fun _ _ _ _ h => by cases h
      onCol := fun _ S₁ S₂ _ _ l p c h _ hpred => by
        obtain ⟨hl, hlt, _, hlv⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq] at hpred
        obtain ⟨rfl, rfl⟩ := hpred
        cases h1 : S₁[0]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
        | some lv₁ =>
          cases h2 : S₂[0]? with
          | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
          | some lv₂ =>
            obtain ⟨rfl, rfl⟩ := hlv lv₁ lv₂ h1 h2
            simp [remapPos0To1, evalExpr, lookupCol, h1, h2]
    }
    have hrel : R 1 [[nr, es.headD nullRow]] [[lookupCell innerRow, nr]] :=
      ⟨rfl, Nat.zero_lt_one, fun l hl => by cases l with | zero => exact absurd rfl hl | succ _ => rfl,
       fun lv₁ lv₂ h1 h2 => by
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1; subst h2; exact ⟨rfl, rfl⟩⟩
    exact evalExpr_mapCols hspec hrel .nil e he.2
  -- Walk `buildEagerItems.go`
  suffices ∀ (idx : Nat) (its : List (Expr × String)),
      its.all (fun it => isEdgeOnlyAgg it.1 || isNodeOnlyExpr it.1) = true →
      (∀ x ∈ (buildEagerItems.go idx its).1, x ∈ (buildEagerItems fk items).1) →
      evalItems db [[lookupCell innerRow, nr]] [[lookupCell innerRow, nr]] (buildEagerItems.go idx its).2 =
      evalItems db [[nr, es.headD nullRow]] (es.map fun er => [nr, er]) its by
    exact this 0 items hok (fun x hx => by unfold buildEagerItems; exact List.mem_append_right _ hx)
  intro idx its
  induction its generalizing idx with
  | nil => intro _ _; rfl
  | cons it rest ih =>
    intro hok' hsub
    rcases it with ⟨e, name⟩
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at hok'
    simp only [buildEagerItems.go]
    by_cases hagg : isEdgeOnlyAgg e = true
    · simp only [hagg, Bool.false_eq_true, ↓reduceIte, evalItems]
      congr 1
      · congr 1
        simp only [evalExpr, lookupCol, List.getElem?_cons_zero]
        have hmem_in : (Expr.mapCols none remapPos1To0 1 e, "__eagg" ++ toString idx) ∈ (buildEagerItems fk items).1 :=
          hsub _ (by simp [buildEagerItems.go, hagg])
        rw [hlookup_in _ _ hmem_in, hagg_eq e hagg]
      · exact ih (idx + 1) hok'.2 (fun x hx => hsub x (by simp [buildEagerItems.go, hagg, hx]))
    · simp only [hagg, Bool.false_eq_true, ↓reduceIte, evalItems]
      have hnode : isNodeOnlyExpr e = true := by
        rcases hok'.1 with ha | hn
        · exact absurd ha hagg
        · exact hn
      congr 1
      · congr 1
        exact hnode_eq e hnode
      · exact ih (idx + 1) hok'.2 (fun x hx => hsub x (by simp [buildEagerItems.go, hagg, hx]))

private theorem findEagerAggSpec_props {m : Mapping} {nt et : String} {filter ks : List Expr}
    {nk fk : List String} (h : findEagerAggSpec m nt et filter ks = some (nk, fk)) :
    nk.length = fk.length ∧ !nk.isEmpty = true ∧
    nodeEdgeFkDeclared m nt nk et fk = true ∧
    (nk.zip fk).all (fun p => filter.any (isPkFkEq p.1 p.2)) = true ∧
    filter.all (fun e => isEdgeOnlyFilter e || (nk.zip fk).any (fun p => isPkFkEq p.1 p.2 e)) = true ∧
    hasAllPkInGroupBy 0 0 nk ks = true ∧
    ks.all isPos0Col = true := by
  unfold findEagerAggSpec at h
  have haux : ∀ es : List EdgeMapping,
      es.findSome? (fun em =>
        if em.table == et then
          let trySide (lbl : String) (fk : List String) : Option (List String × List String) :=
            match m.nodes.find? (fun nm => nm.label == lbl && nm.table == nt) with
            | none => none
            | some nm =>
              let nk := nm.key
              if nk.length == fk.length && !nk.isEmpty &&
                  nodeEdgeFkDeclared m nt nk et fk &&
                  (nk.zip fk).all (fun p => filter.any (isPkFkEq p.1 p.2)) &&
                  filter.all (fun e => isEdgeOnlyFilter e || (nk.zip fk).any (fun p => isPkFkEq p.1 p.2 e)) &&
                  hasAllPkInGroupBy 0 0 nk ks &&
                  ks.all isPos0Col then
                some (nk, fk)
              else none
          match trySide em.sourceLabel em.sourceKey with
          | some res => some res
          | none => trySide em.targetLabel em.targetKey
        else none) = some (nk, fk) →
      nk.length = fk.length ∧ !nk.isEmpty = true ∧
      nodeEdgeFkDeclared m nt nk et fk = true ∧
      (nk.zip fk).all (fun p => filter.any (isPkFkEq p.1 p.2)) = true ∧
      filter.all (fun e => isEdgeOnlyFilter e || (nk.zip fk).any (fun p => isPkFkEq p.1 p.2 e)) = true ∧
      hasAllPkInGroupBy 0 0 nk ks = true ∧
      ks.all isPos0Col = true := by
    intro es
    induction es with
    | nil => intro h0; cases h0
    | cons em rest ih =>
      intro h0
      simp only [List.findSome?_cons] at h0
      split at h0
      · rename_i val hval
        cases h0
        split at hval
        · have htry : ∀ lbl fk',
              (match m.nodes.find? (fun nm => nm.label == lbl && nm.table == nt) with
              | none => none
              | some nm =>
                let nk := nm.key
                if nk.length == fk'.length && !nk.isEmpty &&
                    nodeEdgeFkDeclared m nt nk et fk' &&
                    (nk.zip fk').all (fun p => filter.any (isPkFkEq p.1 p.2)) &&
                    filter.all (fun e => isEdgeOnlyFilter e || (nk.zip fk').any (fun p => isPkFkEq p.1 p.2 e)) &&
                    hasAllPkInGroupBy 0 0 nk ks &&
                    ks.all isPos0Col then
                  some (nk, fk')
                else none) = some (nk, fk) →
              nk.length = fk.length ∧ !nk.isEmpty = true ∧
              nodeEdgeFkDeclared m nt nk et fk = true ∧
              (nk.zip fk).all (fun p => filter.any (isPkFkEq p.1 p.2)) = true ∧
              filter.all (fun e => isEdgeOnlyFilter e || (nk.zip fk).any (fun p => isPkFkEq p.1 p.2 e)) = true ∧
              hasAllPkInGroupBy 0 0 nk ks = true ∧
              ks.all isPos0Col = true := by
            intro lbl fk' ht
            cases hf : m.nodes.find? (fun nm => nm.label == lbl && nm.table == nt) with
            | none => rw [hf] at ht; cases ht
            | some nm =>
              rw [hf] at ht; dsimp only at ht
              by_cases hc : (nm.key.length == fk'.length && !nm.key.isEmpty &&
                  nodeEdgeFkDeclared m nt nm.key et fk' &&
                  (nm.key.zip fk').all (fun p => filter.any (isPkFkEq p.1 p.2)) &&
                  filter.all (fun e => isEdgeOnlyFilter e || (nm.key.zip fk').any (fun p => isPkFkEq p.1 p.2 e)) &&
                  hasAllPkInGroupBy 0 0 nm.key ks &&
                  ks.all isPos0Col) = true
              · rw [if_pos hc] at ht
                cases ht
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                exact ⟨hc.1.1.1.1.1.1, by simpa using hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
              · rw [if_neg hc] at ht; cases ht
          cases hs : (match m.nodes.find? (fun nm => nm.label == em.sourceLabel && nm.table == nt) with
            | none => none
            | some nm =>
              let nk := nm.key
              if nk.length == em.sourceKey.length && !nk.isEmpty &&
                  nodeEdgeFkDeclared m nt nk et em.sourceKey &&
                  (nk.zip em.sourceKey).all (fun p => filter.any (isPkFkEq p.1 p.2)) &&
                  filter.all (fun e => isEdgeOnlyFilter e || (nk.zip em.sourceKey).any (fun p => isPkFkEq p.1 p.2 e)) &&
                  hasAllPkInGroupBy 0 0 nk ks &&
                  ks.all isPos0Col then
                some (nk, em.sourceKey)
              else none) with
          | some res =>
            rw [hs] at hval; cases hval
            exact htry em.sourceLabel em.sourceKey hs
          | none =>
            rw [hs] at hval
            exact htry em.targetLabel em.targetKey hval
        · cases hval
      · exact ih h0
  exact haux m.edges h

/-- Grouping a `flatMap` over disjoint keys `nodes` (with `nodes.Nodup`) produces one
group per node whose bucket is non-empty! -/
private theorem groupBy_flatMap_disjoint {β γ κ : Type} [DecidableEq κ]
    (nodes : List β) (bucket : β → List γ) (key : γ → κ) (nkey : β → κ)
    (hnd : (nodes.map nkey).Nodup)
    (hb : ∀ n ∈ nodes, ∀ g ∈ bucket n, key g = nkey n) :
    groupBy key (nodes.flatMap bucket) = (nodes.map bucket).filter (fun b => !b.isEmpty) := by
  induction nodes with
  | nil => simp [groupBy]
  | cons n rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.map_cons, List.filter_cons]
    have hdisj : ∀ g ∈ rest.flatMap bucket, key g ≠ nkey n := by
      intro g hg heq
      obtain ⟨n', hn', hg'⟩ := List.mem_flatMap.mp hg
      have := hb n' (List.mem_cons_of_mem n hn') g hg'
      exact hnd.1 (List.mem_map.mpr ⟨n', hn', this.symm.trans heq⟩)
    cases hbn : bucket n with
    | nil =>
      simp only [List.nil_append, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 (fun n' hn' => hb n' (List.mem_cons_of_mem n hn'))
    | cons x xs =>
      simp only [List.cons_append, List.isEmpty_cons, Bool.not_false, ↓reduceIte, groupBy]
      have hkx : key x = nkey n := hb n List.mem_cons_self x (hbn ▸ List.mem_cons_self)
      have hxs : ∀ y ∈ xs, key y = key x := fun y hy =>
        (hb n List.mem_cons_self y (hbn ▸ List.mem_cons_of_mem x hy)).trans hkx.symm
      have hf1 : (xs ++ rest.flatMap bucket).filter (fun y => decide (key y = key x)) = xs := by
        rw [List.filter_append]
        have h1 : xs.filter (fun y => decide (key y = key x)) = xs :=
          List.filter_eq_self.mpr fun y hy => decide_eq_true (hxs y hy)
        have h2 : (rest.flatMap bucket).filter (fun y => decide (key y = key x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; simp only [decide_eq_true_eq]
          exact fun h => hdisj y hy (h.trans hkx)
        rw [h1, h2, List.append_nil]
      have hf2 : (xs ++ rest.flatMap bucket).filter (fun y => !decide (key y = key x)) = rest.flatMap bucket := by
        rw [List.filter_append]
        have h1 : xs.filter (fun y => !decide (key y = key x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy; simp [hxs y hy]
        have h2 : (rest.flatMap bucket).filter (fun y => !decide (key y = key x)) = rest.flatMap bucket :=
          List.filter_eq_self.mpr fun y hy => by
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            exact fun h => hdisj y hy (h.trans hkx)
        rw [h1, h2, List.nil_append]
      rw [hf1, hf2]
      congr 1
      exact ih hnd.2 (fun n' hn' => hb n' (List.mem_cons_of_mem n hn'))

/-- Permutation between `groupBy key xs` and `(nodes.map (xs.filter matching)).filter (!isEmpty)`
whenever every `x ∈ xs` matches a unique `n ∈ nodes` with distinct `nkey`s! -/
private theorem groupBy_perm_buckets {β γ κ : Type} [DecidableEq κ]
    (nodes : List β) (xs : List γ) (key : γ → κ) (nkey : β → κ)
    (hnd : (nodes.map nkey).Nodup)
    (hcov : ∀ x ∈ xs, ∃ n ∈ nodes, key x = nkey n) :
    (groupBy key xs).Perm ((nodes.map fun n => xs.filter fun x => decide (key x = nkey n)).filter fun b => !b.isEmpty) := by
  -- Prove by strong induction on `xs.length`!
  have haux : ∀ (n : Nat) (nodes : List β) (xs : List γ),
      xs.length ≤ n → (nodes.map nkey).Nodup →
      (∀ x ∈ xs, ∃ nd ∈ nodes, key x = nkey nd) →
      (groupBy key xs).Perm ((nodes.map fun nd => xs.filter fun x => decide (key x = nkey nd)).filter fun b => !b.isEmpty) := by
    intro n; induction n with
    | zero =>
      intro nodes xs hlen _ _
      cases xs with
      | nil =>
        simp only [groupBy, List.filter_nil]
        have hemp : ((nodes.map fun _ => ([] : List γ)).filter fun b => !b.isEmpty) = [] := by
          induction nodes with | nil => rfl | cons _ _ ih => simp [ih]
        rw [hemp]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro nodes xs hlen hnd' hcov'
      cases xs with
      | nil =>
        simp only [groupBy, List.filter_nil]
        have hemp : ((nodes.map fun _ => ([] : List γ)).filter fun b => !b.isEmpty) = [] := by
          induction nodes with | nil => rfl | cons _ _ ih => simp [ih]
        rw [hemp]
      | cons x rest =>
        simp only [groupBy]
        obtain ⟨nd₀, hnd₀_mem, hkx⟩ := hcov' x List.mem_cons_self
        obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hnd₀_mem
        have hnd_split : (l1.map nkey ++ nkey nd₀ :: l2.map nkey).Nodup := by simpa using hnd'
        have hnd_not_in : nkey nd₀ ∉ (l1 ++ l2).map nkey := by
          intro hm
          rw [List.map_append, List.mem_append] at hm
          have hpair : ∀ (a b : List κ) (c : κ), (a ++ c :: b).Nodup → c ∉ a ∧ c ∉ b ∧ (a ++ b).Nodup := by
            intro a b c hab
            induction a with
            | nil =>
              rw [List.nil_append, List.nodup_cons] at hab
              exact ⟨by simp, hab.1, hab.2⟩
            | cons z zs ihz =>
              rw [List.cons_append, List.nodup_cons] at hab
              obtain ⟨h1, h2, h3⟩ := ihz hab.2
              refine ⟨fun h => ?_, h2, ?_⟩
              · rcases List.mem_cons.mp h with rfl | hzs
                · exact hab.1 (List.mem_append_right _ List.mem_cons_self)
                · exact h1 hzs
              · rw [List.cons_append, List.nodup_cons]
                refine ⟨fun h => ?_, h3⟩
                rcases List.mem_append.mp h with hz1 | hz2
                · exact hab.1 (List.mem_append_left _ hz1)
                · exact hab.1 (List.mem_append_right _ (List.mem_cons_of_mem c hz2))
          obtain ⟨h1, h2, _⟩ := hpair (l1.map nkey) (l2.map nkey) (nkey nd₀) hnd_split
          rcases hm with h | h
          · exact h1 h
          · exact h2 h
        have hnd_rem : ((l1 ++ l2).map nkey).Nodup := by
          have hpair : ∀ (a b : List κ) (c : κ), (a ++ c :: b).Nodup → (a ++ b).Nodup := by
            intro a b c hab
            induction a with
            | nil => rw [List.nil_append, List.nodup_cons] at hab; exact hab.2
            | cons z zs ihz =>
              rw [List.cons_append, List.nodup_cons] at hab
              rw [List.cons_append, List.nodup_cons]
              refine ⟨fun h => ?_, ihz hab.2⟩
              rcases List.mem_append.mp h with hz1 | hz2
              · exact hab.1 (List.mem_append_left _ hz1)
              · exact hab.1 (List.mem_append_right _ (List.mem_cons_of_mem c hz2))
          rw [List.map_append]
          exact hpair (l1.map nkey) (l2.map nkey) (nkey nd₀) hnd_split
        let rest' := rest.filter fun y => !decide (key y = key x)
        have hcov_rem : ∀ y ∈ rest', ∃ nd ∈ l1 ++ l2, key y = nkey nd := by
          intro y hy
          obtain ⟨hy_r, hy_ne⟩ := List.mem_filter.mp hy
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hy_ne
          obtain ⟨nd, hnd_m, hky⟩ := hcov' y (List.mem_cons_of_mem x hy_r)
          simp only [List.mem_append, List.mem_cons] at hnd_m
          rcases hnd_m with h1 | rfl | h2
          · exact ⟨nd, List.mem_append_left _ h1, hky⟩
          · exact absurd (hky.trans hkx.symm) hy_ne
          · exact ⟨nd, List.mem_append_right _ h2, hky⟩
        have hih := ih (l1 ++ l2) rest'
          (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)) hnd_rem hcov_rem
        -- For every `nd ∈ l1 ++ l2`, filtering `x :: rest` by `nkey nd` equals filtering `rest'` by `nkey nd`!
        have hfilt_rem : ∀ nd ∈ l1 ++ l2,
            (x :: rest).filter (fun y => decide (key y = nkey nd)) =
            rest'.filter (fun y => decide (key y = nkey nd)) := by
          intro nd hnd_m
          have hne_nd : nkey nd ≠ key x := by
            intro h
            exact hnd_not_in (List.mem_map.mpr ⟨nd, hnd_m, hkx.symm.trans h.symm |>.symm⟩)
          simp only [List.filter_cons, rest', List.filter_filter]
          have hfx : decide (key x = nkey nd) = false := decide_eq_false (Ne.symm hne_nd)
          simp only [hfx, Bool.false_eq_true, ↓reduceIte]
          apply List.filter_congr; intro y _
          by_cases hy : key y = nkey nd
          · simp [hy, hne_nd]
          · simp [hy]
        -- Bucket for `nd₀`:
        have hbuck0 : (x :: rest).filter (fun y => decide (key y = nkey nd₀)) =
            x :: rest.filter (fun y => decide (key y = key x)) := by
          simp [List.filter_cons, hkx]
        -- Assemble permutation:
        have hmap_split : ((l1 ++ nd₀ :: l2).map fun nd => (x :: rest).filter fun y => decide (key y = nkey nd)).filter (fun b => !b.isEmpty) =
            ((l1.map fun nd => rest'.filter fun y => decide (key y = nkey nd)).filter fun b => !b.isEmpty) ++
            (x :: rest.filter fun y => decide (key y = key x)) ::
            ((l2.map fun nd => rest'.filter fun y => decide (key y = nkey nd)).filter fun b => !b.isEmpty) := by
          rw [List.map_append, List.map_cons, List.filter_append, List.filter_cons, hbuck0]
          simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte]
          congr 1
          · congr 1; apply List.map_congr_left; intro nd hnd_m
            exact hfilt_rem nd (List.mem_append_left _ hnd_m)
          · congr 1; congr 1; apply List.map_congr_left; intro nd hnd_m
            exact hfilt_rem nd (List.mem_append_right _ hnd_m)
        rw [hmap_split]
        have hrem_split : (((l1 ++ l2).map fun nd => rest'.filter fun y => decide (key y = nkey nd)).filter fun b => !b.isEmpty) =
            ((l1.map fun nd => rest'.filter fun y => decide (key y = nkey nd)).filter fun b => !b.isEmpty) ++
            ((l2.map fun nd => rest'.filter fun y => decide (key y = nkey nd)).filter fun b => !b.isEmpty) := by
          rw [List.map_append, List.filter_append]
        rw [hrem_split] at hih
        exact (List.Perm.cons _ hih).trans List.perm_middle.symm
  exact haux xs.length nodes xs (Nat.le_refl _) hnd hcov

private theorem flatMap_congr_left {γ δ : Type} {l : List γ} {f g : γ → List δ}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem evalSelect_innerEager (db : Tables α) (its : List (Expr × String))
    (et : String) (flt : List Expr) (f0 : String) (fs : List String) :
    evalSelect db [] (.mk false its [.item (.table et)] flt (some ((f0 :: fs).map (Expr.col 0 0))) [] 0 none) =
      (groupBy (fun er => (f0 :: fs).map er) ((db et).filter fun er => holdsAll db [[er]] flt)).map fun g =>
        evalItems db [[g.headD nullRow]] (g.map fun er => [er]) its := by
  let edgesF := (db et).filter fun er => holdsAll db [[er]] flt
  have hfk_keys : ∀ er : Row α, evalKeys db [[er]] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0)) = (f0 :: fs).map er := by
    intro er
    simp only [evalKeys, List.map_cons, evalExpr, lookupCol, List.getElem?_cons_zero]
    congr 1
    induction fs with
    | nil => rfl
    | cons f fs' ih => simp [evalKeys, evalExpr, lookupCol, ih]
  have hne_g : ∀ g ∈ groupBy (fun er => (f0 :: fs).map er) edgesF, g ≠ [] := by
    have haux : ∀ (n : Nat) (xs : List (Row α)), xs.length ≤ n → ∀ g ∈ groupBy (fun er => (f0 :: fs).map er) xs, g ≠ [] := by
      intro n; induction n with
      | zero => intro xs hl g hg; cases xs with | nil => simp [groupBy] at hg | cons _ _ => simp at hl
      | succ m ih =>
        intro xs hl g hg; cases xs with
        | nil => simp [groupBy] at hg
        | cons x rest =>
          simp only [groupBy, List.mem_cons] at hg
          rcases hg with rfl | hr
          · exact List.cons_ne_nil _ _
          · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)) g hr
    exact haux edgesF.length edgesF (Nat.le_refl _)
  simp only [List.map_cons, evalSelect, evalFroms, evalItem, orderRows_nil, window, List.drop_zero,
    Bool.false_eq_true, ↓reduceIte, List.flatMap_singleton, List.nil_append, List.map_map, Function.comp_def]
  have hgb_e : groupBy (fun lv => evalKeys db [lv] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0)))
      (List.filter (fun lv => holdsAll db [lv] flt) (List.map (fun row => [row]) (db et))) =
      (groupBy (fun er => (f0 :: fs).map er) edgesF).map (List.map fun er => [er]) := by
    rw [List.filter_map]
    have hmap_k : groupBy (fun lv => evalKeys db [lv] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0)))
        (edgesF.map fun er => [er]) =
        (groupBy (fun er => evalKeys db [[er]] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0))) edgesF).map
          (List.map fun er => [er]) := by
      have haux : ∀ (n : Nat) (xs : List (Row α)), xs.length ≤ n →
          groupBy (fun lv => evalKeys db [lv] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0))) (xs.map fun er => [er]) =
          (groupBy (fun er => evalKeys db [[er]] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0))) xs).map
            (List.map fun er => [er]) := by
        intro n; induction n with
        | zero => intro xs hl; cases xs with | nil => simp [groupBy] | cons _ _ => simp at hl
        | succ m ih =>
          intro xs hl; cases xs with
          | nil => simp [groupBy]
          | cons x rest =>
            simp only [List.map_cons, groupBy]
            have hf1 : (rest.map fun er => [er]).filter (fun y => decide (evalKeys db [y] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0)) = evalKeys db [[x]] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0)))) =
                (rest.filter (fun y => decide (evalKeys db [[y]] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0)) = evalKeys db [[x]] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0))))).map fun er => [er] := by
              rw [List.filter_map]; rfl
            have hf2 : (rest.map fun er => [er]).filter (fun y => !decide (evalKeys db [y] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0)) = evalKeys db [[x]] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0)))) =
                (rest.filter (fun y => !decide (evalKeys db [[y]] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0)) = evalKeys db [[x]] (Expr.col 0 0 f0 :: fs.map (Expr.col 0 0))))).map fun er => [er] := by
              rw [List.filter_map]; rfl
            rw [hf1, hf2]; congr 1
            exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
      exact haux edgesF.length edgesF (Nat.le_refl _)
    change groupBy _ (edgesF.map fun er => [er]) = _
    rw [hmap_k]
    congr 1; congr 1; funext er; exact hfk_keys er
  rw [hgb_e, List.map_map]
  apply List.map_congr_left; intro g hg
  have hgne := hne_g g hg
  cases g with
  | nil => exact absurd rfl hgne
  | cons er0 ers => rfl

set_option maxHeartbeats 600000 in
/-- **`eagerAggSelect_preRows`**: eager aggregation on a grouped `[nodeTable, edgeTable]`
join preserves `preRows` up to `List.Perm` and leaves `finishRows` unchanged on every
`ValidDb m db` + `RefIntegrity m db`. -/
theorem eagerAggSelect_preRows {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) (q : Select) :
    (preRows db [] (eagerAggSelect m q)).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (eagerAggSelect m q) rows = finishRows q rows := by
  unfold eagerAggSelect
  split
  · rename_i d items nt et filter k ks ord off lim
    cases hspec : findEagerAggSpec m nt et filter (k :: ks) with
    | none => exact ⟨.refl _, fun _ => rfl⟩
    | some p =>
      rcases p with ⟨nk, fk⟩
      dsimp only
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨hItemsOk, hndInner⟩ := hcond
        simp only [eagerItemsOk, Bool.and_eq_true] at hItemsOk
        obtain ⟨_, hItemsAll⟩ := hItemsOk
        refine ⟨?_, fun _ => rfl⟩
        obtain ⟨hlen, hnkNe, hDecl, hallJoin, hallOk, hallPk, hAllPos0⟩ := findEagerAggSpec_props hspec
        obtain ⟨hNtNd, hNtNonNull, hNtUniq, hRef⟩ := nodeEdgeFk_props hv href hDecl
        let edgeFilters := (filter.filter isEdgeOnlyFilter).map (Expr.mapCols none remapPos1To0 1)
        let edgesF := (db et).filter fun er => holdsAll db [[er]] edgeFilters
        let innerQ : Select := .mk false (buildEagerItems fk items).1 [.item (.table et)]
          edgeFilters (some (fk.map (Expr.col 0 0))) [] 0 none
        -- Key equality on `db nt`
        have hkeyEq_iff : ∀ r₁ ∈ db nt, ∀ r₂ ∈ db nt, keyEq (nk.map r₁) (nk.map r₂) = true ↔ r₁ = r₂ := by
          intro r₁ h₁ r₂ h₂
          rw [keyEq_eq_iff]
          constructor
          · intro ⟨heq, _⟩; exact hNtUniq r₁ h₁ r₂ h₂ heq
          · rintro rfl
            refine ⟨rfl, fun v hv_m => ?_⟩
            obtain ⟨pk, hpk, rfl⟩ := List.mem_map.mp hv_m
            exact hNtNonNull r₁ h₁ pk hpk
        have hnd_nkey : ((db nt).map (nk.map)).Nodup := by
          have haux : ∀ (l : List (Row α)), l.Nodup → (∀ r₁ ∈ l, ∀ r₂ ∈ l, nk.map r₁ = nk.map r₂ → r₁ = r₂) →
              (l.map (nk.map)).Nodup := by
            intro l hl hu
            induction l with
            | nil => exact List.nodup_nil
            | cons x xs ih =>
              rw [List.nodup_cons] at hl
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hl.2 fun a ha b hb => hu a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)⟩
              obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hm
              exact hl.1 (hu y (List.mem_cons_of_mem x hy) x List.mem_cons_self hyeq ▸ hy)
          exact haux (db nt) hNtNd hNtUniq
        -- Every `er ∈ edgesF` has a unique matching `nr ∈ db nt` with `fk.map er = nk.map nr`!
        have hcov : ∀ er ∈ edgesF, ∃ nr ∈ db nt, fk.map er = nk.map nr := by
          intro er her
          obtain ⟨nr, hnr, hkeq⟩ := hRef er (List.mem_filter.mp her).1
          exact ⟨nr, hnr, ((keyEq_eq_iff (nk.map nr) (fk.map er)).mp hkeq).1.symm⟩
        -- 1. Evaluate original `out_orig`
        have hkept_orig :
            ((evalFroms db [] [.item (.table nt), .item (.table et)] [[]]).filter
              fun lv => holdsAll db [lv] filter) =
            (db nt).flatMap fun nr =>
              (edgesF.filter fun er => decide (fk.map er = nk.map nr)).map fun er => [nr, er] := by
          simp only [evalFroms, evalItem, List.flatMap_singleton, List.nil_append,
            List.flatMap_map, List.filter_flatMap]
          apply flatMap_congr_left; intro nr hnr
          rw [List.filter_map]
          congr 1
          simp only [edgesF, List.filter_filter]
          apply List.filter_congr; intro er her
          simp only [Function.comp_def, List.singleton_append]
          rw [holdsAll_eager_split db nr er nk fk hlen filter hallJoin hallOk]
          congr 1
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          rw [keyEq_eq_iff]
          constructor
          · intro ⟨heq, _⟩; exact heq.symm
          · intro heq
            refine ⟨heq.symm, fun v hv_m => ?_⟩
            obtain ⟨pk, hpk, rfl⟩ := List.mem_map.mp hv_m
            exact hNtNonNull nr hnr pk hpk
        -- Grouping key on `[nr, er]` is injective on `nr ∈ db nt`!
        have hnd_gkey : ((db nt).map fun nr => evalKeys db [[nr, nullRow]] (k :: ks)).Nodup := by
          have haux : ∀ (l : List (Row α)), l.Nodup →
              (∀ r₁ ∈ l, ∀ r₂ ∈ l, nk.map r₁ = nk.map r₂ → r₁ = r₂) →
              (l.map fun nr => evalKeys db [[nr, nullRow]] (k :: ks)).Nodup := by
            intro l hl hu
            induction l with
            | nil => exact List.nodup_nil
            | cons x xs ih =>
              rw [List.nodup_cons] at hl
              rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hl.2 fun a ha b hb => hu a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)⟩
              obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hm
              have hnk_eq : nk.map y = nk.map x := by
                apply List.ext_getElem (by simp)
                intro i hi1 hi2
                have hi : i < nk.length := by simpa using hi1
                simp only [List.getElem_map]
                have hpk_mem : nk[i] ∈ nk := List.getElem_mem hi
                simp only [hasAllPkInGroupBy, Bool.and_eq_true] at hallPk
                obtain ⟨e, he_mem, he_eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hallPk.2 nk[i] hpk_mem)
                have := exprEq_eq e _ he_eq; subst this
                have hev := evalKeys_mem_eq db [] [y, nullRow] [x, nullRow] (k :: ks) (.col 0 0 nk[i]) he_mem hyeq
                simpa [evalExpr, lookupCol] using hev
              exact hl.1 (hu y (List.mem_cons_of_mem x hy) x List.mem_cons_self hnk_eq ▸ hy)
          exact haux (db nt) hNtNd hNtUniq
        have hpos0_eq : ∀ (nr er : Row α),
            evalKeys db [[nr, er]] (k :: ks) = evalKeys db [[nr, nullRow]] (k :: ks) := by
          intro nr er
          exact evalKeys_congr_mem db [] [nr, er] [nr, nullRow] (k :: ks) fun e he => by
            have hp0 := List.all_eq_true.mp hAllPos0 e he
            cases e with
            | col l p c =>
              cases l <;> cases p <;> try cases hp0
              rfl
            | _ => cases hp0
        have hgb_orig :
            groupBy (fun lv => evalKeys db [lv] (k :: ks))
              ((evalFroms db [] [.item (.table nt), .item (.table et)] [[]]).filter fun lv => holdsAll db [lv] filter) =
            ((db nt).map fun nr =>
              (edgesF.filter fun er => decide (fk.map er = nk.map nr)).map fun er => [nr, er]).filter fun b => !b.isEmpty := by
          rw [hkept_orig]
          exact groupBy_flatMap_disjoint (db nt)
            (fun nr => (edgesF.filter fun er => decide (fk.map er = nk.map nr)).map fun er => [nr, er])
            (fun lv => evalKeys db [lv] (k :: ks))
            (fun nr => evalKeys db [[nr, nullRow]] (k :: ks))
            hnd_gkey
            (fun nr _ g hg => by
              obtain ⟨er, _, rfl⟩ := List.mem_map.mp hg
              exact hpos0_eq nr er)
        -- Express `out_orig` as a map over non-empty buckets `(nr, es)`!
        let bucketOf : Row α → List (Row α) := fun nr => edgesF.filter fun er => decide (fk.map er = nk.map nr)
        let evalBucket : Row α → List (Row α) → OutRow α := fun nr es =>
          evalItems db [[nr, es.headD nullRow]] (es.map fun er => [nr, er]) items
        have hout_orig :
            ((groupBy (fun lv => evalKeys db [lv] (k :: ks))
                ((evalFroms db [] [.item (.table nt), .item (.table et)] [[]]).filter
                  fun lv => holdsAll db [lv] filter)).map fun g =>
              evalItems db [g.headD []] g items) =
            ((db nt).filter fun nr => !(bucketOf nr).isEmpty).map fun nr => evalBucket nr (bucketOf nr) := by
          rw [hgb_orig, List.filter_map, List.map_map]
          have hf_eq : ((db nt).filter ((fun b => !b.isEmpty) ∘ fun nr => (bucketOf nr).map fun er => [nr, er])) =
              (db nt).filter fun nr => !(bucketOf nr).isEmpty := by
            apply List.filter_congr; intro nr _
            simp only [Function.comp_def]
            cases bucketOf nr <;> rfl
          rw [hf_eq]
          apply List.map_congr_left; intro nr hnr
          have hne : bucketOf nr ≠ [] := by
            have := (List.mem_filter.mp hnr).2
            cases h : bucketOf nr with | nil => simp [h] at this | cons _ _ => exact List.cons_ne_nil _ _
          simp only [Function.comp_def, evalBucket]
          cases h : bucketOf nr with
          | nil => exact absurd h hne
          | cons er0 ers =>
            dsimp only [bucketOf] at h
            rw [h]; simp only [List.map_cons, List.headD_cons]
        -- 2. Evaluate eager `out_eager`
        have hinner_eval : evalSelect db [] innerQ =
            (groupBy (fk.map) edgesF).map fun g =>
              evalItems db [[g.headD nullRow]] (g.map fun er => [er]) (buildEagerItems fk items).1 := by
          cases hfk : fk with
          | nil =>
            simp [hfk] at hlen
            cases hnk : nk with
            | nil => simp [hnk] at hnkNe
            | cons _ _ => simp [hnk] at hlen
          | cons f0 fs =>
            dsimp only [innerQ]
            rw [hfk]
            exact evalSelect_innerEager db (buildEagerItems (f0 :: fs) items).1 et edgeFilters f0 fs
        -- Helper: `__epk` lookup in `evalItems ... (buildEagerItems fk items).1`
        have hepk_lookup : ∀ (es : List (Row α)) (i : Nat) (hi : i < nk.length),
            lookupCell (evalItems db [[es.headD nullRow]] (es.map fun er => [er]) (buildEagerItems fk items).1)
              ("__epk" ++ toString i) = (fk.map (es.headD nullRow))[i]'(by simp [← hlen, hi]) := by
          intro es i hi
          have hmem_pk : (Expr.col 0 0 (fk[i]'(by omega)), "__epk" ++ toString i) ∈ (buildEagerItems fk items).1 := by
            unfold buildEagerItems
            apply List.mem_append_left
            apply List.mem_filterMap.mpr
            refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
            simp [List.getElem?_eq_getElem (by omega : i < fk.length)]
          have haux : ∀ (l : List (Expr × String)), (l.map Prod.snd).Nodup →
              (Expr.col 0 0 (fk[i]'(by omega)), "__epk" ++ toString i) ∈ l →
              lookupCell (evalItems db [[es.headD nullRow]] (es.map fun er => [er]) l) ("__epk" ++ toString i) =
              (es.headD nullRow) (fk[i]'(by omega)) := by
            intro l hl hm
            induction l with
            | nil => cases hm
            | cons x xs ih =>
              rcases x with ⟨ex, nx⟩
              rw [List.map_cons, List.nodup_cons] at hl
              simp only [evalItems, lookupCell, List.find?_cons]
              rcases List.mem_cons.mp hm with heq | hxs
              · cases heq; simp [evalExpr, lookupCol]
              · have hne : (nx == "__epk" ++ toString i) = false := by
                  apply Bool.eq_false_iff.mpr; intro hb
                  have hxeq := beq_iff_eq.mp hb
                  exact hl.1 (hxeq ▸ List.mem_map.mpr ⟨(_, "__epk" ++ toString i), hxs, rfl⟩)
                simp only [hne]; exact ih hl.2 hxs
          simpa [List.getElem_map] using haux _ hndInner hmem_pk
        -- Now relate `out_eager` to `((db nt).filter (!bucketOf.isEmpty)).map (evalBucket nr (bucketOf nr))` via `groupBy_perm_buckets`!
        have hperm_buckets := groupBy_perm_buckets (db nt) edgesF (fk.map) (nk.map) hnd_nkey hcov
        have hperm_out :
            (((evalFroms db [] [.item (.derived innerQ), .item (.table nt)] [[]]).filter
                fun lv => holdsAll db [lv] (eagerJoinConds nk)).map
              fun lv => evalItems db [lv] [lv] (buildEagerItems fk items).2).Perm
            (((db nt).filter fun nr => !(bucketOf nr).isEmpty).map fun nr => evalBucket nr (bucketOf nr)) := by
          simp only [evalFroms, evalItem, hinner_eval, List.flatMap_singleton, List.nil_append,
            List.singleton_append, List.flatMap_map, List.filter_flatMap, List.map_flatMap]
          have hstep_g : ∀ (es : List (Row α)), es ≠ [] →
              (∃ nr₀ ∈ db nt, fk.map (es.headD nullRow) = nk.map nr₀) →
              (((db nt).filter fun nr =>
                  holdsAll db [[lookupCell (evalItems db [[es.headD nullRow]] (es.map fun er => [er]) (buildEagerItems fk items).1), nr]]
                    (eagerJoinConds nk)).map fun nr =>
                evalItems db [[lookupCell (evalItems db [[es.headD nullRow]] (es.map fun er => [er]) (buildEagerItems fk items).1), nr]]
                  [[lookupCell (evalItems db [[es.headD nullRow]] (es.map fun er => [er]) (buildEagerItems fk items).1), nr]]
                  (buildEagerItems fk items).2) =
              match (db nt).find? (fun nr => decide (fk.map (es.headD nullRow) = nk.map nr)) with
              | some nr₀ => [evalBucket nr₀ es]
              | none => [] := by
            intro es hne ⟨nr₀, hnr₀, hkeq₀⟩
            have hfilt_nt : ((db nt).filter fun nr =>
                holdsAll db [[lookupCell (evalItems db [[es.headD nullRow]] (es.map fun er => [er]) (buildEagerItems fk items).1), nr]]
                  (eagerJoinConds nk)) = [nr₀] := by
              have hflt_eq : ((db nt).filter fun nr =>
                  holdsAll db [[lookupCell (evalItems db [[es.headD nullRow]] (es.map fun er => [er]) (buildEagerItems fk items).1), nr]]
                    (eagerJoinConds nk)) =
                  (db nt).filter fun nr => keyEq (nk.map nr₀) (nk.map nr) := by
                apply List.filter_congr; intro nr _
                rw [holdsAll_eagerJoinConds db _ nr nk (fun _ _ _ => trivial)
                  (fk.map (es.headD nullRow)) (by simp [hlen]) (hepk_lookup es), hkeq₀]
              rw [hflt_eq]
              have hall : ∀ t ∈ (db nt).filter (fun nr => keyEq (nk.map nr₀) (nk.map nr)), t = nr₀ := by
                intro t ht
                have := (List.mem_filter.mp ht)
                exact ((hkeyEq_iff nr₀ hnr₀ t this.1).mp this.2).symm
              have hmem : nr₀ ∈ (db nt).filter (fun nr => keyEq (nk.map nr₀) (nk.map nr)) :=
                List.mem_filter.mpr ⟨hnr₀, (hkeyEq_iff nr₀ hnr₀ nr₀ hnr₀).mpr rfl⟩
              have hndf := hNtNd.filter (fun nr => keyEq (nk.map nr₀) (nk.map nr))
              cases hf : (db nt).filter (fun nr => keyEq (nk.map nr₀) (nk.map nr)) with
              | nil => rw [hf] at hmem; cases hmem
              | cons a as =>
                rw [hf] at hndf hall
                have ha : a = nr₀ := hall a List.mem_cons_self; subst ha
                cases as with
                | nil => rfl
                | cons b bs =>
                  have hb : b = a := hall b (List.mem_cons_of_mem a List.mem_cons_self); subst hb
                  exact absurd List.mem_cons_self (List.nodup_cons.mp hndf).1
            have hfind_nt : (db nt).find? (fun nr => decide (fk.map (es.headD nullRow) = nk.map nr)) = some nr₀ := by
              have haux : ∀ l : List (Row α), nr₀ ∈ l → (∀ r ∈ l, nk.map r = nk.map nr₀ → r = nr₀) →
                  l.find? (fun nr => decide (fk.map (es.headD nullRow) = nk.map nr)) = some nr₀ := by
                intro l hm hu
                induction l with
                | nil => cases hm
                | cons x xs ih =>
                  simp only [List.find?_cons]
                  by_cases hx : fk.map (es.headD nullRow) = nk.map x
                  · have hxeq : x = nr₀ := hu x List.mem_cons_self (hx.symm.trans hkeq₀)
                    subst hxeq; simp only [decide_eq_true hx]
                  · simp only [decide_eq_false hx]
                    rcases List.mem_cons.mp hm with rfl | hxs
                    · exact absurd hkeq₀ hx
                    · exact ih hxs fun r hr => hu r (List.mem_cons_of_mem x hr)
              exact haux (db nt) hnr₀ fun r hr heq => hNtUniq r hr nr₀ hnr₀ heq
            rw [hfilt_nt, hfind_nt, List.map_singleton]
            congr 1
            exact evalItems_eager_eq db nr₀ es fk items hItemsAll hndInner
          -- Map `hperm_buckets` through `fun es => ...`!
          have hflat_lhs :
              ((groupBy (fk.map) edgesF).flatMap fun es =>
                (((db nt).map fun nr => [lookupCell (evalItems db [[es.headD nullRow]] (es.map fun er => [er]) (buildEagerItems fk items).1), nr]).filter
                  fun lv => holdsAll db [lv] (eagerJoinConds nk)).map
                  fun lv => evalItems db [lv] [lv] (buildEagerItems fk items).2) =
              (groupBy (fk.map) edgesF).flatMap fun es =>
                match (db nt).find? (fun nr => decide (fk.map (es.headD nullRow) = nk.map nr)) with
                | some nr₀ => [evalBucket nr₀ es]
                | none => [] := by
            apply flatMap_congr_left; intro es hes
            rw [List.filter_map, List.map_map]
            have hne_es : es ≠ [] := by
              have haux : ∀ (n : Nat) (xs : List (Row α)), xs.length ≤ n → ∀ g ∈ groupBy (fk.map) xs, g ≠ [] := by
                intro n; induction n with
                | zero => intro xs hl g hg; cases xs with | nil => simp [groupBy] at hg | cons _ _ => simp at hl
                | succ m ih =>
                  intro xs hl g hg; cases xs with
                  | nil => simp [groupBy] at hg
                  | cons x rest =>
                    simp only [groupBy, List.mem_cons] at hg
                    rcases hg with rfl | hr
                    · exact List.cons_ne_nil _ _
                    · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)) g hr
              exact haux edgesF.length edgesF (Nat.le_refl _) es hes
            have hhd_mem : es.headD nullRow ∈ edgesF := by
              have hsub : ∀ (n : Nat) (xs : List (Row α)), xs.length ≤ n → ∀ g ∈ groupBy (fk.map) xs, ∀ y ∈ g, y ∈ xs := by
                intro n; induction n with
                | zero => intro xs hl g hg; cases xs with | nil => simp [groupBy] at hg | cons _ _ => simp at hl
                | succ m ih =>
                  intro xs hl g hg y hy; cases xs with
                  | nil => simp [groupBy] at hg
                  | cons x rest =>
                    simp only [groupBy, List.mem_cons] at hg
                    rcases hg with rfl | hr
                    · rcases List.mem_cons.mp hy with rfl | hf
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem x (List.mem_filter.mp hf).1
                    · exact List.mem_cons_of_mem x
                        (List.mem_filter.mp (ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)) g hr y hy)).1
              cases hes_eq : es with
              | nil => exact absurd hes_eq hne_es
              | cons er0 _ =>
                simp only [List.headD_cons]
                exact hsub edgesF.length edgesF (Nat.le_refl _) es hes er0 (hes_eq ▸ List.mem_cons_self)
            exact hstep_g es hne_es (hcov _ hhd_mem)
          rw [hflat_lhs]
          have hperm_flat :
              ((groupBy (fk.map) edgesF).flatMap fun es =>
                match (db nt).find? (fun nr => decide (fk.map (es.headD nullRow) = nk.map nr)) with
                | some nr₀ => [evalBucket nr₀ es]
                | none => []).Perm
              ((((db nt).map bucketOf).filter fun b => !b.isEmpty).flatMap fun es =>
                match (db nt).find? (fun nr => decide (fk.map (es.headD nullRow) = nk.map nr)) with
                | some nr₀ => [evalBucket nr₀ es]
                | none => []) := by
            have hfm_perm : ∀ {γ δ : Type} {l₁ l₂ : List γ} (g : γ → List δ),
                l₁.Perm l₂ → (l₁.flatMap g).Perm (l₂.flatMap g) := by
              intro γ δ l₁ l₂ g hp
              induction hp with
              | nil => exact .nil
              | cons x _ ih => exact List.Perm.append_left (g x) ih
              | swap x y l =>
                simp only [List.flatMap_cons, ← List.append_assoc]
                exact List.Perm.append_right _ List.perm_append_comm
              | trans _ _ ih1 ih2 => exact ih1.trans ih2
            exact hfm_perm _ hperm_buckets
          refine hperm_flat.trans ?_
          rw [List.filter_map, List.flatMap_map]
          have hrhs_eq :
              (((db nt).filter fun nr => !(bucketOf nr).isEmpty).flatMap fun nr =>
                match (db nt).find? (fun nr' => decide (fk.map ((bucketOf nr).headD nullRow) = nk.map nr')) with
                | some nr₀ => [evalBucket nr₀ (bucketOf nr)]
                | none => []) =
              ((db nt).filter fun nr => !(bucketOf nr).isEmpty).map fun nr => evalBucket nr (bucketOf nr) := by
            have hstep_nr : ∀ nr ∈ (db nt).filter (fun nr => !(bucketOf nr).isEmpty),
                (match (db nt).find? (fun nr' => decide (fk.map ((bucketOf nr).headD nullRow) = nk.map nr')) with
                | some nr₀ => [evalBucket nr₀ (bucketOf nr)]
                | none => []) = [evalBucket nr (bucketOf nr)] := by
              intro nr hnr_f
              obtain ⟨hnr, hne_b⟩ := List.mem_filter.mp hnr_f
              cases hb : bucketOf nr with
              | nil => simp [hb] at hne_b
              | cons er0 ers =>
                have her0_eq : fk.map er0 = nk.map nr := by
                  have hmem0 : er0 ∈ bucketOf nr := hb ▸ List.mem_cons_self
                  have := (List.mem_filter.mp hmem0).2
                  exact of_decide_eq_true this
                have hfind_nr : (db nt).find? (fun nr' => decide (fk.map er0 = nk.map nr')) = some nr := by
                  have haux : ∀ l : List (Row α), nr ∈ l → (∀ r ∈ l, nk.map r = nk.map nr → r = nr) →
                      l.find? (fun nr' => decide (fk.map er0 = nk.map nr')) = some nr := by
                    intro l hm hu
                    induction l with
                    | nil => cases hm
                    | cons x xs ih =>
                      simp only [List.find?_cons]
                      by_cases hx : fk.map er0 = nk.map x
                      · have := hu x List.mem_cons_self (hx.symm.trans her0_eq); subst this; simp [hx]
                      · simp only [decide_eq_false hx]
                        rcases List.mem_cons.mp hm with rfl | hxs
                        · exact absurd her0_eq hx
                        · exact ih hxs fun r hr => hu r (List.mem_cons_of_mem x hr)
                  exact haux (db nt) hnr fun r hr heq => hNtUniq r hr nr hnr heq
                simp only [List.headD_cons, hfind_nr]
            have hfm_sing : ∀ {γ δ : Type} (l : List γ) (f : γ → List δ) (g : γ → δ),
                (∀ x ∈ l, f x = [g x]) → l.flatMap f = l.map g := by
              intro γ δ l f g hf
              induction l with
              | nil => rfl
              | cons x xs ih =>
                simp only [List.flatMap_cons, List.map_cons, hf x List.mem_cons_self, List.singleton_append,
                  ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
            exact hfm_sing _ _ _ hstep_nr
          simp only [Function.comp_def]
          rw [hrhs_eq]
        -- Finish `preRows`
        simp only [preRows, List.nil_append]
        have h1 : (List.map (fun p => evalItems db [p.1] p.2 (buildEagerItems fk items).2)
            (List.map (fun lv => (lv, [lv]))
              ((evalFroms db [] [.item (.derived innerQ), .item (.table nt)] [[]]).filter
                fun lv => holdsAll db [lv] (eagerJoinConds nk)))) =
            ((evalFroms db [] [.item (.derived innerQ), .item (.table nt)] [[]]).filter
              fun lv => holdsAll db [lv] (eagerJoinConds nk)).map
              fun lv => evalItems db [lv] [lv] (buildEagerItems fk items).2 := by
          simp [List.map_map, Function.comp_def]
        have h2 : (List.map (fun p => evalItems db [p.1] p.2 items)
            (List.map (fun g => (g.headD [], g))
              (groupBy (fun lv => evalKeys db [lv] (k :: ks))
                ((evalFroms db [] [.item (.table nt), .item (.table et)] [[]]).filter
                  fun lv => holdsAll db [lv] filter)))) =
            ((db nt).filter fun nr => !(bucketOf nr).isEmpty).map fun nr => evalBucket nr (bucketOf nr) := by
          rw [List.map_map]; exact hout_orig
        dsimp only [innerQ] at h1 hperm_out
        rw [h1, h2]
        cases d
        · exact hperm_out
        · exact uniqueBy_id_perm hperm_out
      · exact ⟨.refl _, fun _ => rfl⟩
  · exact ⟨.refl _, fun _ => rfl⟩

private theorem preRows_derived_perm_cp (db : Tables α)
    (d : Bool) (items : List (Expr × String)) (filter : List Expr)
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    {inner₁ inner₂ : Select}
    (hp : (evalSelect db [] inner₁).Perm (evalSelect db [] inner₂)) :
    (preRows db [] (.mk d items [.item (.derived inner₁)] filter none ord off lim)).Perm
      (preRows db [] (.mk d items [.item (.derived inner₂)] filter none ord off lim)) := by
  simp only [preRows, evalFroms, evalItem, List.flatMap_singleton, List.nil_append, List.map_map]
  have hf : ((evalSelect db [] inner₁).map fun r => [lookupCell r]).Perm
      ((evalSelect db [] inner₂).map fun r => [lookupCell r]) := hp.map _
  have hkept := hf.filter (fun lv => holdsAll db [lv] filter)
  have hout := hkept.map (fun lv => evalItems db [lv] [lv] items)
  cases d
  · exact hout
  · exact uniqueBy_id_perm hout

/-- **`eagerAggTop_preRows`**: top-level eager aggregation preserves `preRows` up to
`List.Perm` and leaves `finishRows` unchanged on every `ValidDb m db` + `RefIntegrity m db`. -/
theorem eagerAggTop_preRows {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    (preRows db [] (eagerAggTop m q)).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (eagerAggTop m q) rows = finishRows q rows := by
  unfold eagerAggTop
  split
  · rename_i d items inner filter ord off lim
    split
    · rename_i id iitems ifroms ifilter igrp _
      let inner0 : Select := .mk id iitems ifroms ifilter igrp [] 0 none
      let inner1 : Select := eagerAggSelect m inner0
      obtain ⟨hpi, hfi⟩ := eagerAggSelect_preRows hv href inner0
      have hinner : (evalSelect db [] inner1).Perm (evalSelect db [] inner0) := by
        rw [← finishRows_preRows db [] inner1, ← finishRows_preRows db [] inner0, hfi]
        simp only [inner0, finishRows, window, List.drop_zero, orderRows_nil]
        exact hpi
      exact ⟨preRows_derived_perm_cp db d items filter ord off lim hinner, fun _ => rfl⟩
    · exact ⟨.refl _, fun _ => rfl⟩
  · exact eagerAggSelect_preRows hv href q

end Soundness

end CypherLean.Sql
