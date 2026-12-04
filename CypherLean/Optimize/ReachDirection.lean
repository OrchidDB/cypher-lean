import CypherLean.Optimize.ReachExists
import CypherLean.Optimize.JoinElim

/-!
# Choosing the direction of a reachability `EXISTS`

`reachExists` answers `EXISTS { MATCH (a)-[:R*]->(b) }` with both endpoints bound
by deduplicated reachability from `a`'s key:

```sql
EXISTS (SELECT 1 FROM reach(R, src → dst, from a) AS r WHERE r.key = b.key LIMIT 1)
```

The same question can be asked backwards, from `b`'s key along reversed edges:

```sql
EXISTS (SELECT 1 FROM reach(R, dst → src, from b) AS r WHERE r.key = a.key LIMIT 1)
```

Which one is cheaper depends on the data: forward explores descendants of `a`,
backward explores ancestors of `b`. `reachDirection m choose` lets a caller
choose per relationship table, typically from statistics (`Statistics.lean`).

**The choice never affects results.** `reachDirection_sound` holds for every
`choose`. The rewrite applies only when the relationship's endpoints are both
mapped to the trail's node table and key, so referential integrity places every
relationship endpoint in that table, and the forward walk `a → … → b` reverses
to a backward walk `b → … → a` (`walk_reverse`).
-/

namespace CypherLean.Sql

open CypherLean Optimize

set_option linter.unusedSectionVars false

/-- A reachability `EXISTS` that could run backward: edge table `edgeTable`
walked `near → far` over node table `targetTable` with key `targetKey`, from
`source` to `target`. Both key lists are read at `outerLevel`, the level of the
enclosing `SELECT`, whose `FROM` and `WHERE` are `outerFroms` and `outerFilter`. -/
structure ReachSite where
  edgeTable : String
  near : List String
  far : List String
  targetTable : String
  targetKey : List String
  source : List Expr
  target : List Expr
  outerLevel : Nat
  outerFroms : List From
  outerFilter : List Expr

/-- Picks the backward direction for a reachability site. -/
abbrev ReachChooser := ReachSite → Bool

/-- The enclosing `SELECT` of an `EXISTS`: its level, `FROM` and `WHERE`. -/
abbrev ReachOuter := Nat × List From × List Expr

/-- `r."t." ++ tkᵢ = esᵢ` for each key column, read at the subquery level `lvl`. -/
def keyEqFilter (lvl : Nat) (tk : List String) (es : List Expr) : List Expr :=
  tk.zipWith (fun c e => .cmp .eq (.col lvl 0 ("t." ++ c)) e) es

/-- The right-hand side `e` when `f` is `r."t." ++ c = e` at level `lvl`. -/
def keyEqArg (lvl : Nat) (c : String) : Expr → Option Expr
  | .cmp .eq (.col l p c') e => if l == lvl && p == 0 && c' == "t." ++ c then some e else none
  | _ => none

/-- The right-hand sides when `filter` is exactly `keyEqFilter lvl tk es`. -/
def keyEqArgs (lvl : Nat) : List String → List Expr → Option (List Expr)
  | [], [] => some []
  | c :: cs, f :: fs => do pure ((← keyEqArg lvl c f) :: (← keyEqArgs lvl cs fs))
  | _, _ => none

/-- Both endpoints of a relationship table over `et` are nodes of table `tt` with key `tk`,
and `near`/`far` are its source and target key columns in some order. -/
def reversibleReach (m : Mapping) (et : String) (near far : List String) (tt : String)
    (tk : List String) : Bool :=
  m.edges.any fun em => em.table == et &&
    ((em.sourceKey == near && em.targetKey == far) || (em.sourceKey == far && em.targetKey == near)) &&
    m.nodes.all fun nm =>
      !(nm.label == em.sourceLabel || nm.label == em.targetLabel) || (nm.table == tt && nm.key == tk)

/-- Expressions that never read the subquery's own level `lvl`. -/
def outerOnly (lvl : Nat) (es : List Expr) : Bool :=
  exprsAllCols (some lvl) (fun l _ _ => l != lvl) (lvl + 1) es

/-- Ask a reachability `EXISTS` backwards when `choose` says so and the
rewrite is exact. `lvl` is the query level of the subquery's own FROM item. -/
def reachReverseSub (m : Mapping) (choose : ReachChooser) (outer : ReachOuter) (lvl : Nat)
    (q : Select) : Select :=
  match q with
  | .mk d items [.item (.reach et near far tt tk sk)] filter none ord off lim =>
    match keyEqArgs lvl tk (filter.flatMap flattenAnd) with
    | some es =>
      if choose ⟨et, near, far, tt, tk, sk, es, outer.1, outer.2.1, outer.2.2⟩ && off == 0 && lim != some 0 && reversibleReach m et near far tt tk &&
          decide tk.Nodup && sk.length == tk.length && outerOnly lvl es && outerOnly lvl sk then
        .mk d items [.item (.reach et far near tt tk es)] (keyEqFilter lvl tk sk) none ord off lim
      else q
    | none => q
  | _ => q

def reachReverseExpr (m : Mapping) (choose : ReachChooser) (outer : ReachOuter) (lvl : Nat) :
    Expr → Expr
  | .exists q => .exists (reachReverseSub m choose outer lvl q)
  | .and a b => .and (reachReverseExpr m choose outer lvl a) (reachReverseExpr m choose outer lvl b)
  | .or a b => .or (reachReverseExpr m choose outer lvl a) (reachReverseExpr m choose outer lvl b)
  | .not a => .not (reachReverseExpr m choose outer lvl a)
  | e => e

def reachReverseSelect (m : Mapping) (choose : ReachChooser) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter.map (reachReverseExpr m choose (lvl, froms, filter) (lvl + 1))) grp ord off lim
  | q => q

/-- **Reachability direction**, applied bottom-up through the whole query. -/
def reachDirection (m : Mapping) (choose : ReachChooser) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (reachReverseSelect m choose) 0

theorem reachDirection_outputNames (m : Mapping) (choose : ReachChooser) (q : Query) :
    (reachDirection m choose q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ q => by cases q <;> rfl) 0 q

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-! ## Walks reverse -/

/-- Extend a walk by one relationship at its end. -/
theorem walk_snoc {edges targets : List (Row α)} {near far tk : List String} {er tr : Row α} :
    ∀ {len : Nat} {a b : List (Option α)},
      Walk edges targets near far tk len a b →
      er ∈ edges → keyEq b (near.map er) = true →
      tr ∈ targets → keyEq (far.map er) (tk.map tr) = true →
      Walk edges targets near far tk (len + 1) a (tk.map tr) := by
  intro len a b hw
  induction hw with
  | one her1 hke1 htr1 htk1 hmid =>
    intro her2 hke2 htr2 htk2
    exact .step her1 hke1 htr1 htk1 hmid (.one her2 hke2 htr2 htk2 rfl)
  | step her1 hke1 htr1 htk1 hmid _ ih =>
    intro her2 hke2 htr2 htk2
    exact .step her1 hke1 htr1 htk1 hmid (ih her2 hke2 htr2 htk2)

/-- **A walk read backwards** is a walk over the reversed relationships, when every
relationship's `near` end is a node of the target table. -/
theorem walk_reverse {edges targets : List (Row α)} {near far tk : List String}
    (hNear : ∀ er ∈ edges, ∃ tr ∈ targets, keyEq (tk.map tr) (near.map er) = true) :
    ∀ {k : Nat} {a b : List (Option α)},
      Walk edges targets near far tk k a b → Walk edges targets far near tk k b a := by
  intro k a b hw
  induction hw with
  | @one cur dst er tr her hke htr htk hdst =>
    obtain ⟨tr', htr', hk'⟩ := hNear er her
    have hcur : cur = near.map er := ((keyEq_eq_iff _ _).mp hke).1
    have htr'eq : tk.map tr' = near.map er := ((keyEq_eq_iff _ _).mp hk').1
    refine .one her ?_ htr' ?_ (htr'eq.trans hcur.symm)
    · rw [← hdst, keyEq_symm]; exact htk
    · rw [keyEq_symm]; exact hk'
  | @step _ cur mid dst er tr her hke htr htk hmid _ ih =>
    obtain ⟨tr', htr', hk'⟩ := hNear er her
    have hcur : cur = near.map er := ((keyEq_eq_iff _ _).mp hke).1
    have htr'eq : tk.map tr' = near.map er := ((keyEq_eq_iff _ _).mp hk').1
    have hw := walk_snoc ih her (by rw [← hmid, keyEq_symm]; exact htk) htr'
      (by rw [keyEq_symm]; exact hk')
    rw [htr'eq, ← hcur] at hw
    exact hw

/-- Every key a walk reaches is the key of a target row. -/
theorem walk_dst {edges targets : List (Row α)} {near far tk : List String} :
    ∀ {k : Nat} {a b : List (Option α)},
      Walk edges targets near far tk k a b → ∃ tr ∈ targets, tk.map tr = b := by
  intro k a b hw
  induction hw with
  | one _ _ htr _ hdst => exact ⟨_, htr, hdst⟩
  | step _ _ _ _ _ _ ih => exact ih

/-- **Reachability reverses**: `dst` is reachable from `src` iff `src` is
reachable from `dst` over the reversed relationships. -/
theorem mem_reachFromN_reverse (edges targets : List (Row α)) (near far eid tk : List String)
    (hNear : ∀ er ∈ edges, ∃ tr ∈ targets, keyEq (tk.map tr) (near.map er) = true)
    (hIdFar : ∀ er₁ ∈ edges, ∀ er₂ ∈ edges, eid.map er₁ = eid.map er₂ → far.map er₁ = far.map er₂)
    (src dst : List (Option α))
    (h : dst ∈ reachFromN edges targets near far tk src edges.length) :
    src ∈ reachFromN edges targets far near tk dst edges.length := by
  obtain ⟨k, _, hw⟩ := walk_of_mem_reachFromN edges targets near far tk src edges.length dst h
  obtain ⟨k', r, hk1, _, hr, hdst⟩ :=
    recTrailStep_of_walk edges targets far near eid tk hIdFar k dst src (walk_reverse hNear hw)
  exact (exists_trail_iff_reachable edges targets far near eid tk hIdFar dst src).mp
    ⟨k', r, hk1, hr, hdst⟩

/-! ## Reading a reached key -/

private theorem reachRow_cons (c : String) (cs : List String) (k : Option α) (ks : List (Option α))
    (col : String) :
    reachRow (c :: cs) (k :: ks) col = if "t." ++ c == col then k else reachRow cs ks col := by
  simp only [reachRow, List.zip_cons_cons, List.find?_cons]
  cases ("t." ++ c == col) <;> rfl

private theorem tAppend_ne {x c : String} (h : x ≠ c) : ("t." ++ x == "t." ++ c) = false := by
  cases hx : ("t." ++ x == "t." ++ c) with
  | false => rfl
  | true =>
    exfalso; apply h
    have h' : "t." ++ x = "t." ++ c := by simpa using hx
    have hd := congrArg String.data h'
    simp only [String.data_append, List.append_cancel_left_eq] at hd
    exact String.ext hd

theorem taggedKey_reachRow :
    ∀ (tk : List String) (key : List (Option α)), tk.Nodup → key.length = tk.length →
      taggedKey tk (reachRow tk key) = key
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c :: cs, k :: ks, hnd, hlen => by
    simp only [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hrest : cs.map (fun c' => reachRow (c :: cs) (k :: ks) ("t." ++ c')) =
        cs.map (fun c' => reachRow cs ks ("t." ++ c')) := by
      apply List.map_congr_left
      intro c' hc'
      rw [reachRow_cons, tAppend_ne (fun h => hnd.1 (by rw [h]; exact hc'))]
      rfl
    have ih := taggedKey_reachRow cs ks hnd.2 hlen
    simp only [taggedKey, List.map_cons] at ih ⊢
    rw [hrest, ih, reachRow_cons]
    simp

private theorem isTrue_cmpCell_eq' (a b : Option α) :
    isTrue (cmpCell .eq a b) = (match a, b with
      | some x, some y => decide (x = y)
      | _, _ => false) := by
  cases a <;> cases b <;> simp [cmpCell, cmpVal, isTrue, truthOf, Scalar.truth_ofBool]

/-- The key-equality filter on a reached row is `keyEq` of its key and the right-hand sides. -/
theorem holdsAll_keyEqFilter (db : Tables α) (S : Stack α) (r : Row α) :
    ∀ (tk : List String) (es : List Expr), es.length = tk.length →
      holdsAll db (S ++ [[r]]) (keyEqFilter S.length tk es) =
        keyEq (taggedKey tk r) (evalValues db (S ++ [[r]]) [] es)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: cs, e :: es, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := holdsAll_keyEqFilter db S r cs es h
    simp only [keyEqFilter, List.zipWith_cons_cons, holdsAll, evalExpr, taggedKey, List.map_cons,
      evalValues] at ih ⊢
    have hcol : lookupCol (S ++ [[r]]) S.length 0 ("t." ++ c) = r ("t." ++ c) := by
      simp [lookupCol]
    rw [ih, keyEq_cons, hcol]
    cases r ("t." ++ c) <;> cases evalExpr db (S ++ [[r]]) [] e <;>
      simp [cmpCell, cmpVal, isTrue, truthOf, Scalar.truth_ofBool]

theorem keyEqArg_spec {lvl : Nat} {c : String} {f e : Expr} (h : keyEqArg lvl c f = some e) :
    f = .cmp .eq (.col lvl 0 ("t." ++ c)) e := by
  unfold keyEqArg at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      cases h
      rfl
    · cases h
  · cases h

theorem keyEqArgs_spec {lvl : Nat} (tk : List String) :
    ∀ {filter es : List Expr}, keyEqArgs lvl tk filter = some es →
      filter = keyEqFilter lvl tk es ∧ es.length = tk.length := by
  induction tk with
  | nil =>
    intro filter es h
    cases filter with
    | nil => simp only [keyEqArgs, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
    | cons _ _ => simp [keyEqArgs] at h
  | cons c cs ih =>
    intro filter es h
    cases filter with
    | nil => simp [keyEqArgs] at h
    | cons f fs =>
      cases h1 : keyEqArg lvl c f with
      | none => simp [keyEqArgs, h1] at h
      | some e =>
        cases h2 : keyEqArgs lvl cs fs with
        | none => simp [keyEqArgs, h1, h2] at h
        | some es' =>
          simp only [keyEqArgs, h1, h2] at h
          cases h
          obtain ⟨rfl, hlen⟩ := ih h2
          rw [keyEqArg_spec h1]
          exact ⟨rfl, by simp [hlen]⟩

theorem holdsAll_flattenAnd (db : Tables α) (S : Stack α) :
    ∀ e : Expr, holdsAll db S (flattenAnd e) = isTrue (evalExpr db S [] e)
  | .and a b => by
    rw [flattenAnd, holdsAll_append, holdsAll_flattenAnd db S a, holdsAll_flattenAnd db S b]
    simp only [evalExpr, isTrue_andCell]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .or _ _ | .not _ | .isNull _ | .isNotNull _
  | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _ | .fn _ _ | .countStar
  | .agg _ _ | .sub _ | .array _ | .exists _ => by simp [flattenAnd, holdsAll]

theorem holdsAll_flatMap_flattenAnd (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (fs.flatMap flattenAnd) = holdsAll db S fs
  | [] => rfl
  | f :: fs => by
    rw [List.flatMap_cons, holdsAll_append, holdsAll_flattenAnd, holdsAll_flatMap_flattenAnd db S fs]
    rfl

/-! ## Values that do not read the subquery's own level -/

private def OuterAgree (lvl d : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = d ∧ S₂.length = d ∧ lvl < d ∧ ∀ l, l ≠ lvl → S₁[l]? = S₂[l]?

theorem evalValues_outerOnly (db : Tables α) (S : Stack α) (lv₁ lv₂ : Level α) (es : List Expr)
    (h : outerOnly S.length es = true) :
    evalValues db (S ++ [lv₁]) [] es = evalValues db (S ++ [lv₂]) [] es := by
  have hspec : MapColsSpec db (some S.length) (fun l _ _ => l != S.length) Expr.col
      (OuterAgree S.length) :=
    MapColsSpec.of_col
      (fun d S₁ S₂ lv ⟨h1, h2, hlt', hne⟩ _ => by
        dsimp only [nextDepth]
        refine ⟨by simp [h1], by simp [h2], by omega, fun l hl => ?_⟩
        by_cases hlt : l < d
        · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
          exact hne l hl
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), h1, h2])
      (fun d _ _ ⟨_, _, hlt', _⟩ hst => by
        have : S.length = d := by simpa using hst
        omega)
      (fun d S₁ S₂ l p c ⟨_, _, _, hne⟩ hp => by
        unfold lookupCol
        rw [hne l (by simpa using hp)])
  have hR : OuterAgree S.length (S.length + 1) (S ++ [lv₂]) (S ++ [lv₁]) := by
    refine ⟨by simp, by simp, by omega, fun l hl => ?_⟩
    by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have := evalValues_mapCols hspec hR .nil es h
  rwa [exprsMapCols_id] at this

theorem evalValues_length (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ es : List Expr, (evalValues db S grp es).length = es.length
  | [] => rfl
  | _ :: es => by simp [evalValues, evalValues_length db S grp es]

/-! ## The rewrite is exact -/

/-- A reached row has a given key iff the key is reachable and has no `NULL`. -/
theorem any_evalReach_keyEq (edges targets : List (Row α)) (near far tk : List String)
    (hnd : tk.Nodup) (src key : List (Option α)) :
    (evalReach edges targets near far tk src).any (fun r => keyEq (taggedKey tk r) key) = true ↔
      ((∀ x ∈ src, x.isSome) ∧ src ≠ [] ∧
        key ∈ reachFromN edges targets near far tk src edges.length ∧ ∀ x ∈ key, x.isSome) := by
  unfold evalReach
  split
  · rename_i hbad
    simp only [List.any_nil, Bool.false_eq_true, false_iff]
    rintro ⟨hall, hne, _⟩
    simp only [Bool.or_eq_true, List.any_eq_true, List.isEmpty_iff] at hbad
    rcases hbad with ⟨x, hx, hnone⟩ | hnil
    · have := hall x hx; simp_all
    · exact hne hnil
  · rename_i hok
    simp only [Bool.or_eq_true, List.any_eq_true, List.isEmpty_iff, not_or, not_exists, not_and] at hok
    simp only [List.any_map, List.any_eq_true, Function.comp_apply]
    constructor
    · rintro ⟨k, hk, heq⟩
      obtain ⟨n, _, hw⟩ := walk_of_mem_reachFromN edges targets near far tk src edges.length k hk
      obtain ⟨tr, _, rfl⟩ := walk_dst hw
      rw [taggedKey_reachRow tk _ hnd (by simp)] at heq
      obtain ⟨rfl, hs⟩ := (keyEq_eq_iff _ _).mp heq
      exact ⟨fun x hx => by have := hok.1 x hx; cases x <;> simp_all, hok.2, hk, hs⟩
    · rintro ⟨_, _, hk, hs⟩
      obtain ⟨n, _, hw⟩ := walk_of_mem_reachFromN edges targets near far tk src edges.length key hk
      obtain ⟨tr, _, htr⟩ := walk_dst hw
      refine ⟨key, hk, ?_⟩
      rw [taggedKey_reachRow tk _ hnd (by rw [← htr]; simp)]
      exact (keyEq_eq_iff _ _).mpr ⟨rfl, hs⟩

private theorem isEmpty_single (db : Tables α) (S : Stack α) (items : List (Expr × String))
    (it : Item) (filter : List Expr) :
    (evalSelect db S (.mk false items [.item it] filter none [] 0 (some 1))).isEmpty =
      !(evalItem db S [] it).any fun r => holdsAll db (S ++ [[r]]) filter := by
  simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
    List.map_map]
  generalize evalItem db S [] it = rows
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons, Function.comp_apply, List.any_cons]
    cases holdsAll db (S ++ [[r]]) filter
    · simpa using ih
    · simp

private theorem simplify_exists_shape (d : Bool) (items : List (Expr × String)) (froms : List From)
    (filter : List Expr) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (lim : Option Nat) (hlim : lim ≠ some 0) (hrec : froms.any From.isRecursive = true) :
    simplifyExistsSub (.mk d items froms filter none ord 0 lim) =
      .mk false items froms filter none [] 0 (some 1) := by
  cases lim with
  | none => simp [simplifyExistsSub, hrec]
  | some n => cases n with
    | zero => exact absurd rfl hlim
    | succ _ => simp [simplifyExistsSub, hrec]

/-- On a valid database with referential integrity, both endpoints of a
reversible relationship table are keys of the node table. -/
theorem reversible_ends {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db)
    {et : String} {near far : List String} {tt : String} {tk : List String}
    (h : reversibleReach m et near far tt tk = true) :
    ∃ eid : List String,
      (∀ er ∈ db et, ∃ tr ∈ db tt, keyEq (tk.map tr) (near.map er) = true) ∧
      (∀ er ∈ db et, ∃ tr ∈ db tt, keyEq (tk.map tr) (far.map er) = true) ∧
      (∀ er₁ ∈ db et, ∀ er₂ ∈ db et, eid.map er₁ = eid.map er₂ → near.map er₁ = near.map er₂) ∧
      (∀ er₁ ∈ db et, ∀ er₂ ∈ db et, eid.map er₁ = eid.map er₂ → far.map er₁ = far.map er₂) := by
  obtain ⟨em, hem, hd⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hd
  obtain ⟨⟨rfl, hends⟩, hnodes⟩ := hd
  have hdecl : edgeIdDeclared m em.table em.id = true :=
    List.any_eq_true.mpr ⟨em, hem, by simp⟩
  have hnode : ∀ nm ∈ m.nodes, (nm.label = em.sourceLabel ∨ nm.label = em.targetLabel) →
      nm.table = tt ∧ nm.key = tk := by
    intro nm hnm hl
    have := hnodes nm hnm
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      Bool.and_eq_true] at this
    rcases this with hno | hyes
    · exfalso; rcases hl with hl | hl <;> simp_all
    · exact hyes
  have hsrc : ∀ er ∈ db em.table, ∃ tr ∈ db tt, keyEq (tk.map tr) (em.sourceKey.map er) = true := by
    intro er her
    obtain ⟨⟨ns, hns, hlab, nr, hnr, hk⟩, _⟩ := href em hem er her
    obtain ⟨rfl, rfl⟩ := hnode ns hns (.inl hlab)
    exact ⟨nr, hnr, hk⟩
  have hdst : ∀ er ∈ db em.table, ∃ tr ∈ db tt, keyEq (tk.map tr) (em.targetKey.map er) = true := by
    intro er her
    obtain ⟨_, ⟨nt, hnt, hlab, tr, htr, hk⟩⟩ := href em hem er her
    obtain ⟨rfl, rfl⟩ := hnode nt hnt (.inr hlab)
    exact ⟨tr, htr, hk⟩
  refine ⟨em.id, ?_, ?_, hIdNear_of_validDb hv hdecl near, hIdNear_of_validDb hv hdecl far⟩ <;>
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

/-- **Core rewrite:** the reversed subquery has a witness iff the original does. -/
theorem evalSelect_reachReverseSub_isEmpty {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db) (choose : ReachChooser) (outer : ReachOuter)
    (S : Stack α) (q : Select) :
    (evalSelect db S (reachReverseSub m choose outer S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  unfold reachReverseSub
  split
  · rename_i d items et near far tt tk sk filter ord off lim
    split
    · rename_i es hargs
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨⟨⟨⟨⟨_, rfl⟩, hlim⟩, hrev⟩, hnd⟩, hsklen⟩, hes⟩, hsk⟩ := hcond
        obtain ⟨hflat, heslen⟩ := keyEqArgs_spec tk hargs
        obtain ⟨eid, hNear, hFar, hIdNear', hIdFar⟩ := reversible_ends hv href hrev
        rw [← evalSelect_isEmpty_simplifyExistsSub db S
            (.mk d items [.item (.reach et far near tt tk es)] _ none ord 0 lim),
          ← evalSelect_isEmpty_simplifyExistsSub db S
            (.mk d items [.item (.reach et near far tt tk sk)] _ none ord 0 lim),
          simplify_exists_shape _ _ _ _ _ _ hlim rfl, simplify_exists_shape _ _ _ _ _ _ hlim rfl,
          isEmpty_single, isEmpty_single]
        congr 1
        simp only [evalItem]
        simp only [← holdsAll_flatMap_flattenAnd db _ filter, hflat]
        have hrow : ∀ (keys : List String) (xs ys : List Expr), xs.length = keys.length →
            outerOnly S.length xs = true → ∀ r : Row α,
            holdsAll db (S ++ [[r]]) (keyEqFilter S.length keys xs) =
              keyEq (taggedKey keys r) (evalValues db (S ++ [[]]) [] xs) := by
          intro keys xs _ hlen hxs r
          rw [holdsAll_keyEqFilter db S r keys xs hlen, evalValues_outerOnly db S [r] [] xs hxs]
        simp only [hrow tk sk es hsklen hsk, hrow tk es sk heslen hes]
        generalize hsv : evalValues db (S ++ [[]]) [] sk = sv
        generalize hev : evalValues db (S ++ [[]]) [] es = ev
        have hsvl : sv.length = tk.length := by rw [← hsv, evalValues_length]; exact hsklen
        have hevl : ev.length = tk.length := by rw [← hev, evalValues_length]; exact heslen
        apply Bool.eq_iff_iff.mpr
        rw [any_evalReach_keyEq _ _ _ _ _ hnd, any_evalReach_keyEq _ _ _ _ _ hnd]
        have hne : sv ≠ [] ↔ ev ≠ [] := by
          constructor <;> intro h hnil <;> apply h <;> apply List.eq_nil_of_length_eq_zero <;>
            simp_all
        constructor
        · rintro ⟨he, hene, hk, hs⟩
          exact ⟨hs, hne.mpr hene,
            mem_reachFromN_reverse (db et) (db tt) far near eid tk hFar hIdNear' ev sv hk, he⟩
        · rintro ⟨hs, hsne, hk, he⟩
          exact ⟨he, hne.mp hsne,
            mem_reachFromN_reverse (db et) (db tt) near far eid tk hNear hIdFar sv ev hk, hs⟩
      · rfl
    · rfl
  · rfl

theorem evalExpr_reachReverseExpr {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (href : RefIntegrity m db) (choose : ReachChooser) (outer : ReachOuter) (S : Stack α) :
    ∀ e : Expr, evalExpr db S [] (reachReverseExpr m choose outer S.length e) = evalExpr db S [] e
  | .exists q => by
    simp only [reachReverseExpr, evalExpr, evalSelect_reachReverseSub_isEmpty hv href]
  | .and a b => by
    simp only [reachReverseExpr, evalExpr, evalExpr_reachReverseExpr hv href choose outer S a,
      evalExpr_reachReverseExpr hv href choose outer S b]
  | .or a b => by
    simp only [reachReverseExpr, evalExpr, evalExpr_reachReverseExpr hv href choose outer S a,
      evalExpr_reachReverseExpr hv href choose outer S b]
  | .not a => by
    simp only [reachReverseExpr, evalExpr, evalExpr_reachReverseExpr hv href choose outer S a]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .isNull _ | .isNotNull _
  | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _ | .fn _ _ | .countStar
  | .agg _ _ | .sub _ | .array _ => rfl

private theorem holdsAll_reachReverse {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (href : RefIntegrity m db) (choose : ReachChooser) (outer : ReachOuter) (S : Stack α) :
    ∀ fs : List Expr,
      holdsAll db S (fs.map (reachReverseExpr m choose outer S.length)) = holdsAll db S fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll, evalExpr_reachReverseExpr hv href,
      holdsAll_reachReverse hv href choose outer S rest]

theorem evalSelect_reachReverseSelect {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (href : RefIntegrity m db) (choose : ReachChooser) (S : Stack α) :
    ∀ q : Select, evalSelect db S (reachReverseSelect m choose S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [reachReverseSelect]
    unfold evalSelect
    have hfilt : (evalFroms db S froms [[]]).filter
          (fun lv => holdsAll db (S ++ [lv])
            (filter.map (reachReverseExpr m choose (S.length, froms, filter) (S.length + 1)))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv _
      have hlen : S.length + 1 = (S ++ [lv]).length := by simp
      rw [hlen]
      exact holdsAll_reachReverse hv href choose _ (S ++ [lv]) filter
    rw [hfilt]
  | .unionAll _ _ _ => rfl

/-- **`reachDirection_sound`**: for every direction chooser, the rewrite
preserves `evalQuery db` (rows, multiplicities and order) on every valid
database with referential integrity. -/
theorem reachDirection_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (href : RefIntegrity m db) (choose : ReachChooser) (q : Query) :
    evalQuery db (reachDirection m choose q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => evalSelect_reachReverseSelect hv href choose S q) [] q

end Soundness

/-- Reachability direction, kept only when it passes `checkOutput m`. -/
def reachDirectionChecked (m : Mapping) (choose : ReachChooser) (q : Query) : Query :=
  checkedQuery m q (reachDirection m choose q)

theorem reachDirectionChecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db)
    (choose : ReachChooser) (q : Query) :
    evalQuery db (reachDirectionChecked m choose q) = evalQuery db q :=
  checkedQuery_preserves (evalQuery db) (reachDirection_sound hv href choose q)

theorem reachDirectionChecked_outputNames (m : Mapping) (choose : ReachChooser) (q : Query) :
    (reachDirectionChecked m choose q).outputNames = q.outputNames :=
  checkedQuery_preserves Select.outputNames (reachDirection_outputNames m choose q)

theorem ResultContract_reachDirectionChecked {m : Mapping} {choose : ReachChooser} {q : Query}
    (h : ResultContract m q) : ResultContract m (reachDirectionChecked m choose q) :=
  ResultContract_checkedQuery h

end CypherLean.Sql
