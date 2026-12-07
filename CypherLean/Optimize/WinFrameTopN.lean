import CypherLean.Sql.Traverse

/-!
# Certified Top-N Window Optimization (`win.topn`) and Window Frame Optimization (`win.frame-optimize`)

Two formally verified SQL window optimization modules with zero `sorry`:

1. **`win.topn` (`TopNWindowSpec`, `DistinctOnSpec`, `distinctOnToTopNWindow`,
   `topNWindowToDistinctOn`, `winTopNOptimize`)**:
   - Connects `ROW_NUMBER() OVER (PARTITION BY k ORDER BY o) <= 1` and PostgreSQL
     `SELECT DISTINCT ON (k) ... ORDER BY k, o` (`distinctOnEqTop1Window`).
   - Pushes outer predicates referencing only `PARTITION BY` keys below a `windowAgg`
     derived table (`winTopNFilterPush`, `winTopNFilterPush_sound`) and proves exact
     commutation with `evalWindowAgg` (`evalWindowAgg_partFilter_comm`).
   - Prunes unused extra columns from `windowAgg` derived tables and drops redundant
     `ORDER BY` clauses when `LIMIT 0`, combined in `winTopNOptimize` with
     `winTopNOptimize_sound` and `winTopNOptimize_outputNames`.

2. **`win.frame-optimize` (`FrameMode`, `FrameBound`, `WindowFrame`, `WindowFramePlan`,
   `evalFramedWindow`, `simplifyWindowFrame`, `renderWindowFrame`, `simplifyWindowFrame_sound`)**:
   - Models SQL window frames (`ROWS` vs `RANGE`, `UNBOUNDED PRECEDING`, `PRECEDING n`,
     `CURRENT ROW`, `FOLLOWING n`, `UNBOUNDED FOLLOWING`).
   - Implements and verifies all four frame simplifications:
     (a) `ROWS`/`RANGE BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING` →
         partition-wide unframed aggregate (`evalWindowAgg`).
     (b) `RANGE` with unique order key per partition → `ROWS`.
     (c) `ROWS BETWEEN CURRENT ROW AND CURRENT ROW` → direct scalar evaluation.
     (d) Drop `ORDER BY` when frame is `UNBOUNDED PRECEDING .. UNBOUNDED FOLLOWING`
         and aggregate is order-insensitive (`COUNT`, `SUM`, `MIN`, `MAX`).
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Shared private utilities -/

private def wftAllDistinct : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && wftAllDistinct xs

private theorem wftAllDistinct_nodup : ∀ xs : List String, wftAllDistinct xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [wftAllDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, wftAllDistinct_nodup xs h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at h
    exact Bool.noConfusion h.1

private def wftEvalWinFn {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) (winFn : Option (AggFn × String)) : Option α :=
  match winFn with
  | none => some (Scalar.ofNat rows.length)
  | some (fn, argCol) => aggCells fn (rows.map fun r' => r' argCol)

private def wftOrderKey {α : Type} (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (r : Row α) : List (Option α) :=
  orderCols.map fun o => r o.1

private def wftRowCmp {α : Type} [Scalar α] [DecidableEq α]
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (x y : Row α) : Bool :=
  cmpKeys (orderCols.map fun o => (o.2.1, o.2.2))
    (wftOrderKey orderCols x) (wftOrderKey orderCols y) == .lt

private def wftQuoteIdent (s : String) : String :=
  "\"" ++ s ++ "\""

private def wftRenderSortDir : GraphIR.SortDir → String
  | .asc => "ASC"
  | .desc => "DESC"

private def wftRenderNullsOrder : GraphIR.NullsOrder → String
  | .first => " NULLS FIRST"
  | .last => " NULLS LAST"
  | .providerDefined => ""

private def wftRenderOrderItem (o : String × GraphIR.SortDir × GraphIR.NullsOrder) : String :=
  wftQuoteIdent o.1 ++ " " ++ wftRenderSortDir o.2.1 ++ wftRenderNullsOrder o.2.2

/-! ## Part 1: `win.topn` — Top-N Window & `DISTINCT ON` Specifications and SQL IR Optimization -/

/-- Specification of a partitioned Top-N window query:
`SELECT <projCols> FROM (SELECT *, ROW_NUMBER() OVER (PARTITION BY <partCols> ORDER BY <orderCols>) AS __rn FROM <tableName>) WHERE __rn <= <limitN>`. -/
structure TopNWindowSpec where
  tableName : String
  partCols : List String
  orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder)
  limitN : Nat
  projCols : List String := []
  deriving Repr, DecidableEq

/-- Specification of a PostgreSQL `DISTINCT ON` query:
`SELECT DISTINCT ON (<distinctCols>) <projCols> FROM <tableName> ORDER BY <distinctCols>, <orderCols>`. -/
structure DistinctOnSpec where
  tableName : String
  distinctCols : List String
  orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder)
  projCols : List String := []
  deriving Repr, DecidableEq

/-- Convert a `DISTINCT ON (k) ... ORDER BY k, o` specification into an equivalent
`ROW_NUMBER() OVER (PARTITION BY k ORDER BY o) <= 1` specification. -/
def distinctOnToTopNWindow (spec : DistinctOnSpec) : TopNWindowSpec where
  tableName := spec.tableName
  partCols := spec.distinctCols
  orderCols := spec.orderCols
  limitN := 1
  projCols := spec.projCols

/-- Convert a `ROW_NUMBER() OVER (PARTITION BY k ORDER BY o) <= 1` specification into an
equivalent PostgreSQL `DISTINCT ON (k) ... ORDER BY k, o` specification (returns `none` when `limitN ≠ 1`). -/
def topNWindowToDistinctOn (spec : TopNWindowSpec) : Option DistinctOnSpec :=
  if spec.limitN == 1 then
    some {
      tableName := spec.tableName
      distinctCols := spec.partCols
      orderCols := spec.orderCols
      projCols := spec.projCols
    }
  else none

theorem topNWindowToDistinctOn_distinctOnToTopNWindow (spec : DistinctOnSpec) :
    topNWindowToDistinctOn (distinctOnToTopNWindow spec) = some spec := by
  simp [distinctOnToTopNWindow, topNWindowToDistinctOn]

theorem distinctOnToTopNWindow_topNWindowToDistinctOn (spec : TopNWindowSpec) (d : DistinctOnSpec)
    (h : topNWindowToDistinctOn spec = some d) :
    distinctOnToTopNWindow d = spec := by
  unfold topNWindowToDistinctOn at h
  split at h
  · rename_i hlim
    have h1 : spec.limitN = 1 := eq_of_beq hlim
    cases h
    cases spec
    simp only [distinctOnToTopNWindow] at *
    subst h1
    rfl
  · cases h

/-- Render a `TopNWindowSpec` as standard SQL. -/
def renderTopNWindowSpec (spec : TopNWindowSpec) : String :=
  let proj :=
    if spec.projCols.isEmpty then "*"
    else String.intercalate ", " (spec.projCols.map wftQuoteIdent)
  let partClause :=
    if spec.partCols.isEmpty then ""
    else "PARTITION BY " ++ String.intercalate ", " (spec.partCols.map wftQuoteIdent) ++ " "
  let orderClause :=
    if spec.orderCols.isEmpty then ""
    else "ORDER BY " ++ String.intercalate ", " (spec.orderCols.map wftRenderOrderItem)
  s!"SELECT {proj} FROM (SELECT *, ROW_NUMBER() OVER ({partClause}{orderClause}) AS \"__rn\" FROM {wftQuoteIdent spec.tableName}) AS \"_w\" WHERE \"__rn\" <= {spec.limitN}"

/-- Render a `DistinctOnSpec` as PostgreSQL `SELECT DISTINCT ON (...)`. -/
def renderDistinctOnSpec (spec : DistinctOnSpec) : String :=
  let proj :=
    if spec.projCols.isEmpty then "*"
    else String.intercalate ", " (spec.projCols.map wftQuoteIdent)
  let distClause := String.intercalate ", " (spec.distinctCols.map wftQuoteIdent)
  let ordParts := spec.distinctCols.map wftQuoteIdent ++ spec.orderCols.map wftRenderOrderItem
  let orderClause :=
    if ordParts.isEmpty then ""
    else " ORDER BY " ++ String.intercalate ", " ordParts
  s!"SELECT DISTINCT ON ({distClause}) {proj} FROM {wftQuoteIdent spec.tableName}{orderClause}"

/-! ### Semantics & Equivalence of `DISTINCT ON` and `ROW_NUMBER() <= 1` -/

/-- 1-based `ROW_NUMBER()` of `r` within its `partKey` partition ordered by `ordCmp`. -/
def wftRowNumber {β κ : Type} [DecidableEq β] [DecidableEq κ]
    (rows : List β) (partKey : β → κ) (ordCmp : β → β → Bool) (r : β) : Nat :=
  let part := sortBy ordCmp (rows.filter fun r' => partKey r' == partKey r)
  match part.findIdx? (· == r) with
  | some idx => idx + 1
  | none => part.length + 1

/-- Semantic evaluation of `DISTINCT ON (partKey) ... ORDER BY partKey, ordCmp`:
for each partition group (in order of first appearance), sort by `ordCmp` and take the first row. -/
def evalDistinctOn {β κ : Type} [DecidableEq κ]
    (rows : List β) (partKey : β → κ) (ordCmp : β → β → Bool) : List β :=
  (groupBy partKey rows).flatMap fun g => (sortBy ordCmp g).take 1

/-- Semantic evaluation of `ROW_NUMBER() OVER (PARTITION BY partKey ORDER BY ordCmp) <= n`:
for each partition group, sort by `ordCmp` and keep rows with `wftRowNumber ≤ n`. -/
def evalTopNWindow {β κ : Type} [DecidableEq β] [DecidableEq κ]
    (rows : List β) (partKey : β → κ) (ordCmp : β → β → Bool) (n : Nat) : List β :=
  (groupBy partKey rows).flatMap fun g =>
    (sortBy ordCmp g).filter fun r => decide (wftRowNumber rows partKey ordCmp r ≤ n)

private theorem wftNodup_insertBy {β : Type} (lt : β → β → Bool) {x : β} :
    ∀ {l : List β}, l.Nodup → x ∉ l → (insertBy lt x l).Nodup
  | [], _, _ => List.nodup_cons.mpr ⟨by simp, .nil⟩
  | y :: ys, hnd, hx => by
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons, not_or] at hx
    simp only [insertBy]
    split
    · exact List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hx.1 rfl
        · exact hx.2 h, List.nodup_cons.mpr hnd⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_, wftNodup_insertBy lt hnd.2 hx.2⟩
      rw [mem_insertBy] at h
      rcases h with rfl | h
      · exact hx.1 rfl
      · exact hnd.1 h

private theorem wftNodup_foldl_insertBy {β : Type} (lt : β → β → Bool) :
    ∀ {l acc : List β}, l.Nodup → acc.Nodup → (∀ x ∈ l, x ∉ acc) →
      (l.foldl (fun acc x => insertBy lt x acc) acc).Nodup
  | [], _, _, hacc, _ => hacc
  | x :: xs, acc, hl, hacc, hdisj => by
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons]
    refine wftNodup_foldl_insertBy lt hl.2
      (wftNodup_insertBy lt hacc (hdisj x (List.mem_cons_self ..))) ?_
    intro y hy hmem
    rw [mem_insertBy] at hmem
    rcases hmem with rfl | hmem
    · exact hl.1 hy
    · exact hdisj y (List.mem_cons_of_mem _ hy) hmem

private theorem wftNodup_sortBy {β : Type} (lt : β → β → Bool) {l : List β} (h : l.Nodup) :
    (sortBy lt l).Nodup :=
  wftNodup_foldl_insertBy lt h .nil (fun _ _ hm => by simp at hm)

private theorem wftFindIdx?_go_eq {β : Type} (p : β → Bool) :
    ∀ (xs : List β) (n : Nat), List.findIdx?.go p xs n = (xs.findIdx? p).map (· + n)
  | [], _ => rfl
  | z :: zs, n => by
    unfold List.findIdx? List.findIdx?.go
    cases hp : p z with
    | true => simp
    | false =>
      rw [wftFindIdx?_go_eq p zs (n + 1), wftFindIdx?_go_eq p zs 1]
      cases zs.findIdx? p with
      | none => rfl
      | some k => simp; omega

private theorem wftFindIdx?_cons_eq {β : Type} [DecidableEq β] (y : β) (ys : List β) (x : β)
    (hne : y ≠ x) :
    (y :: ys).findIdx? (· == x) = (ys.findIdx? (· == x)).map (· + 1) := by
  have hbf : (y == x) = false := beq_false_of_ne hne
  change List.findIdx?.go (· == x) (y :: ys) 0 = _
  simp only [List.findIdx?.go, hbf, Bool.false_eq_true, ↓reduceIte]
  exact wftFindIdx?_go_eq (· == x) ys 1

private theorem wftFindIdx?_eq_some_of_nodup {β : Type} [DecidableEq β] :
    ∀ {l : List β} {x : β}, l.Nodup → x ∈ l →
      ∃ i, l.findIdx? (· == x) = some i ∧ i < l.length ∧ l[i]? = some x
  | [], _, _, hx => by simp at hx
  | y :: ys, x, hnd, hx => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · refine ⟨0, ?_, by simp, by simp⟩
      unfold List.findIdx? List.findIdx?.go
      simp
    · have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hx')
      obtain ⟨i, hi, hlt, hget⟩ := wftFindIdx?_eq_some_of_nodup hnd.2 hx'
      refine ⟨i + 1, ?_, by simp; omega, by simpa using hget⟩
      rw [wftFindIdx?_cons_eq y ys x hne, hi]
      rfl

private theorem wftTake_eq_filter_findIdx?_of_nodup {β : Type} [DecidableEq β] :
    ∀ (l : List β) (K : Nat), l.Nodup →
      l.take K = l.filter (fun x =>
        match l.findIdx? (· == x) with
        | some idx => decide (idx + 1 ≤ K)
        | none => false)
  | [], _, _ => by simp
  | x :: xs, 0, _ => by
    simp only [List.take_zero]
    symm
    apply List.filter_eq_nil_iff.mpr
    intro y _
    cases (x :: xs).findIdx? (· == y) <;> simp
  | x :: xs, K + 1, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.take_succ_cons, List.filter_cons]
    have hhead : (x :: xs).findIdx? (· == x) = some 0 := by
      unfold List.findIdx? List.findIdx?.go; simp
    rw [hhead]
    simp only [Nat.zero_add, Nat.succ_le_succ_iff, Nat.zero_le, decide_true, ↓reduceIte]
    congr 1
    rw [wftTake_eq_filter_findIdx?_of_nodup xs K hnd.2]
    apply List.filter_congr
    intro y hy
    have hne : x ≠ y := fun heq => hnd.1 (heq ▸ hy)
    rw [wftFindIdx?_cons_eq x xs y hne]
    cases xs.findIdx? (· == y) with
    | none => rfl
    | some idx => simp

private theorem wftGroupBy_eq_filter {β κ : Type} [DecidableEq κ] (partKey : β → κ) :
    ∀ (n : Nat) (rows : List β), rows.length ≤ n →
      ∀ g ∈ groupBy partKey rows, ∀ r ∈ g,
        rows.filter (fun r' => partKey r' == partKey r) = g := by
  intro n
  induction n with
  | zero =>
    intro rows hl g hg
    cases rows with
    | nil => simp [groupBy] at hg
    | cons _ _ => simp at hl
  | succ m ih =>
    intro rows hl g hg r hr
    cases rows with
    | nil => simp [groupBy] at hg
    | cons x xs =>
      simp only [groupBy, List.mem_cons] at hg
      rcases hg with rfl | hrest
      · have hkr : partKey r = partKey x := by
          rcases List.mem_cons.mp hr with rfl | hmem
          · rfl
          · exact of_decide_eq_true (List.mem_filter.mp hmem).2
        rw [hkr]
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte]
        congr 1
      · have hlen : (xs.filter fun y => !decide (partKey y = partKey x)).length ≤ m := by
          simp at hl
          exact Nat.le_trans (List.length_filter_le _ _) (by omega)
        have hsub := groupBy_mem_subset partKey (xs.filter fun y => !decide (partKey y = partKey x)) g hrest r hr
        have hne : partKey r ≠ partKey x := by
          have hcond := (List.mem_filter.mp hsub).2
          simpa using hcond
        have hih := ih _ hlen g hrest r hr
        have hbx : (partKey x == partKey r) = false := beq_false_of_ne (Ne.symm hne)
        simp only [List.filter_cons, hbx, Bool.false_eq_true, ↓reduceIte]
        rw [← hih, List.filter_filter]
        apply List.filter_congr
        intro y _
        by_cases hy : partKey y = partKey r
        · simp [hy, hne]
        · simp [hy]

/-- **`distinctOnEqTop1Window`**: for any duplicate-free input table `rows`, taking the first row
per partition key under order `ordCmp` (`DISTINCT ON (partKey) ... ORDER BY partKey, ordCmp`)
produces the exact same rows as `ROW_NUMBER() OVER (PARTITION BY partKey ORDER BY ordCmp) <= 1`. -/
theorem distinctOnEqTop1Window {β κ : Type} [DecidableEq β] [DecidableEq κ]
    (rows : List β) (partKey : β → κ) (ordCmp : β → β → Bool) (hnd : rows.Nodup) :
    evalDistinctOn rows partKey ordCmp = evalTopNWindow rows partKey ordCmp 1 := by
  unfold evalDistinctOn evalTopNWindow
  apply flatMap_congr_left
  intro g hg
  have hne : g ≠ [] := groupBy_nonempty partKey rows g hg
  cases hg' : g with
  | nil => exact absurd hg' hne
  | cons r0 rs =>
    have hfilt : rows.filter (fun r' => partKey r' == partKey r0) = r0 :: rs :=
      wftGroupBy_eq_filter partKey rows.length rows (Nat.le_refl _) (r0 :: rs) (hg' ▸ hg) r0 (List.mem_cons_self ..)
    have hgnd : (r0 :: rs).Nodup := hfilt ▸ hnd.filter _
    have hsnd : (sortBy ordCmp (r0 :: rs)).Nodup := wftNodup_sortBy ordCmp hgnd
    rw [wftTake_eq_filter_findIdx?_of_nodup _ 1 hsnd]
    apply List.filter_congr
    intro r hr
    have hrg : r ∈ r0 :: rs := mem_sortBy.mp hr
    have hfr : rows.filter (fun r' => partKey r' == partKey r) = r0 :: rs :=
      wftGroupBy_eq_filter partKey rows.length rows (Nat.le_refl _) (r0 :: rs) (hg' ▸ hg) r hrg
    unfold wftRowNumber
    rw [hfr]
    obtain ⟨idx, hidx, _, _⟩ := wftFindIdx?_eq_some_of_nodup hsnd hr
    dsimp only
    rw [hidx]

/-! ### SQL IR Optimization: Partition-Key Filter Pushdown & Column/Order Pruning (`winTopNOptimize`) -/

/-- Table-level commutation: filtering by any predicate `P` depending only on `partCols`
commutes with `evalWindowAgg`, provided `winAlias ∉ partCols`. -/
theorem evalWindowAgg_partFilter_comm {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) (partCols : List String)
    (winFn : Option (AggFn × String)) (winAlias : String)
    (hFresh : ∀ c ∈ partCols, c ≠ winAlias)
    (P : List (Option α) → Bool) :
    (evalWindowAgg rows partCols winFn winAlias).filter (fun r => P (partCols.map r)) =
      evalWindowAgg (rows.filter fun r => P (partCols.map r)) partCols winFn winAlias := by
  unfold evalWindowAgg
  rw [List.filter_map]
  have hKeyPres : ∀ (r : Row α) (wval : Option α),
      partCols.map (fun c => if c == winAlias then wval else r c) = partCols.map r := by
    intro r wval
    apply List.map_congr_left
    intro c hc
    have hne : (c == winAlias) = false := beq_false_of_ne (hFresh c hc)
    simp [hne]
  let f : Row α → Row α := fun r =>
    let key := partCols.map r
    let part := rows.filter fun r' => partCols.map r' == key
    let wval : Option α :=
      match winFn with
      | none => some (Scalar.ofNat part.length)
      | some (fn, argCol) => aggCells fn (part.map fun r' => r' argCol)
    fun c => if c == winAlias then wval else r c
  change (rows.filter ((fun r => P (partCols.map r)) ∘ f)).map f = _
  have hFilt : rows.filter ((fun r => P (partCols.map r)) ∘ f) = rows.filter (fun r => P (partCols.map r)) := by
    apply List.filter_congr
    intro r _
    simp only [Function.comp, f]
    rw [hKeyPres]
  rw [hFilt]
  apply List.map_congr_left
  intro r hr
  have hPr : P (partCols.map r) = true := (List.mem_filter.mp hr).2
  have hPartEq :
      (rows.filter fun r' => partCols.map r' == partCols.map r) =
      ((rows.filter fun r' => P (partCols.map r')).filter fun r' => partCols.map r' == partCols.map r) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r' _
    cases hEq : (partCols.map r' == partCols.map r) with
    | false => simp
    | true =>
      have hEq' : partCols.map r' = partCols.map r := eq_of_beq hEq
      simp [hEq', hPr]
  dsimp only [f]
  rw [hPartEq]
  rfl

/-- Look up the base partition-key column `k ∈ partCols` mapped to output alias `a` in `innerItems`. -/
private def wftLookupPartCol (lvl : Nat) (partCols : List String) (winAlias : String) :
    List (Expr × String) → String → Option String
  | [], _ => none
  | (.col l 0 k, a) :: rest, target =>
    if a == target then
      if l == lvl && partCols.contains k && k != winAlias then some k else none
    else wftLookupPartCol lvl partCols winAlias rest target
  | (_, a) :: rest, target =>
    if a == target then none else wftLookupPartCol lvl partCols winAlias rest target

/-- Predicate on column references inside an outer filter conjunct: every reference to level `lvl`
is at position `0` and maps to a partition-key column in `partCols`. -/
private def wftPartFilterColOk (lvl : Nat) (partCols : List String) (winAlias : String)
    (innerItems : List (Expr × String)) (l pos : Nat) (c : String) : Bool :=
  l != lvl || (pos == 0 && (wftLookupPartCol lvl partCols winAlias innerItems c).isSome)

/-- Remap `(lvl, 0, alias)` to `(lvl, 0, k)` for partition-key filters pushed into a `windowAgg` derived table. -/
private def wftPartFilterRemap (lvl : Nat) (partCols : List String) (winAlias : String)
    (innerItems : List (Expr × String)) (l pos : Nat) (c : String) : Expr :=
  if l == lvl && pos == 0 then
    match wftLookupPartCol lvl partCols winAlias innerItems c with
    | some k => .col lvl 0 k
    | none => .col l pos c
  else .col l pos c

/-- Push outer `WHERE` conjuncts that depend only on `PARTITION BY` keys into a `windowAgg`
derived table's `WHERE` clause. -/
def winTopNFilterPush (lvl : Nat) : Select → Select
  | q@(.mk d items
      [.item (.derived (.mk false innerItems
        [.item (.windowAgg tbl partCols winFn winAlias)] innerFilter none [] 0 none))]
      filter grp ord off lim) =>
    if wftAllDistinct (innerItems.map Prod.snd) then
      let colOk := wftPartFilterColOk lvl partCols winAlias innerItems
      let pushable := filter.filter (fun e => e.allCols none colOk 0)
      let kept := filter.filter (fun e => !e.allCols none colOk 0)
      if pushable.isEmpty then q
      else
        let pushed := exprsMapCols none (wftPartFilterRemap lvl partCols winAlias innerItems) 0 pushable
        .mk d items
          [.item (.derived (.mk false innerItems
            [.item (.windowAgg tbl partCols winFn winAlias)] (innerFilter ++ pushed) none [] 0 none))]
          kept grp ord off lim
    else q
  | q => q

/-- Check whether alias `a` is unreferenced at `(lvl, 0, a)` in `items`, `filter`, and `grp`. -/
private def wftAliasUnusedInOuter (lvl : Nat) (a : String)
    (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr)) : Bool :=
  let p := fun l pos c => !(l == lvl && pos == 0 && c == a)
  itemsAllCols none p 0 items && exprsAllCols none p 0 filter && optExprsAllCols none p 0 grp

/-- Column guard certifying that no dropped alias from `innerItems` is referenced at `(lvl, 0, _)`. -/
private def wftPruneColOk (lvl : Nat) (innerItems : List (Expr × String))
    (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr))
    (l pos : Nat) (c : String) : Bool :=
  !(l == lvl && pos == 0) ||
    !(innerItems.any fun p => p.2 == c && wftAliasUnusedInOuter lvl p.2 items filter grp)

/-- Prune unused projection columns from a `windowAgg` derived table, and drop redundant
`ORDER BY` when `limit = some 0`. -/
private def wftPruneColsAndOrder (lvl : Nat) : Select → Select
  | .mk d items
      [.item (.derived (.mk false innerItems
        [.item (.windowAgg tbl partCols winFn winAlias)] innerFilter none [] 0 none))]
      filter grp ord off lim =>
    let ord' := if lim == some 0 then [] else ord
    let ok := wftPruneColOk lvl innerItems items filter grp
    if wftAllDistinct (innerItems.map Prod.snd) &&
       itemsAllCols none ok 0 items &&
       exprsAllCols none ok 0 filter &&
       optExprsAllCols none ok 0 grp then
      let innerItems' := innerItems.filter (fun p => !wftAliasUnusedInOuter lvl p.2 items filter grp)
      .mk d items
        [.item (.derived (.mk false innerItems'
          [.item (.windowAgg tbl partCols winFn winAlias)] innerFilter none [] 0 none))]
        filter grp ord' off lim
    else
      .mk d items
        [.item (.derived (.mk false innerItems
          [.item (.windowAgg tbl partCols winFn winAlias)] innerFilter none [] 0 none))]
        filter grp ord' off lim
  | .mk d items froms filter grp _ off (some 0) =>
    .mk d items froms filter grp [] off (some 0)
  | q => q

/-- Single-node `win.topn` optimization: push partition-key filters into `windowAgg` derived tables,
prune unused derived-table columns, and drop redundant `ORDER BY` when `LIMIT 0`. -/
private def wftOptimizeSelect (lvl : Nat) (q : Select) : Select :=
  wftPruneColsAndOrder lvl (winTopNFilterPush lvl q)

/-- Certified `win.topn` query optimization pass (bottom-up over the full query). -/
def winTopNOptimize (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) wftOptimizeSelect 0

/-! ### Output-Name Preservation for `win.topn` -/

private theorem wftFilterPush_outputNames (lvl : Nat) (q : Select) :
    (winTopNFilterPush lvl q).outputNames = q.outputNames := by
  unfold winTopNFilterPush
  split
  · split
    · dsimp only
      split <;> rfl
    · rfl
  · rfl

private theorem wftPruneColsAndOrder_outputNames (lvl : Nat) (q : Select) :
    (wftPruneColsAndOrder lvl q).outputNames = q.outputNames := by
  unfold wftPruneColsAndOrder
  split
  · dsimp only
    split <;> rfl
  · rfl
  · rfl

private theorem wftOptimizeSelect_outputNames (lvl : Nat) (q : Select) :
    (wftOptimizeSelect lvl q).outputNames = q.outputNames := by
  unfold wftOptimizeSelect
  rw [wftPruneColsAndOrder_outputNames, wftFilterPush_outputNames]

theorem winTopNOptimize_outputNames (q : Query) :
    (winTopNOptimize q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ wftOptimizeSelect_outputNames 0 q

/-! ### Soundness Proofs for `win.topn` -/

section WinTopNSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem wftHoldsAll_partition (db : Tables α) (T : Stack α) (p : Expr → Bool) :
    ∀ fs : List Expr,
      holdsAll db T fs = (holdsAll db T (fs.filter p) && holdsAll db T (fs.filter fun e => !p e))
  | [] => rfl
  | e :: rest => by
    simp only [holdsAll, List.filter_cons]
    cases hp : p e with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, holdsAll,
        wftHoldsAll_partition db T p rest, Bool.and_assoc]
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, holdsAll,
        wftHoldsAll_partition db T p rest]
      cases isTrue (evalExpr db T [] e) <;>
        cases holdsAll db T (rest.filter p) <;>
        cases holdsAll db T (rest.filter fun e => !p e) <;> rfl

private theorem wftLookupPartCol_mem {lvl : Nat} {partCols : List String} {winAlias : String} :
    ∀ {innerItems : List (Expr × String)} {a k : String},
      wftLookupPartCol lvl partCols winAlias innerItems a = some k →
      (.col lvl 0 k, a) ∈ innerItems ∧ partCols.contains k = true ∧ k ≠ winAlias
  | [], _, _, h => by simp [wftLookupPartCol] at h
  | (.col l 0 k', a') :: rest, a, k, h => by
    simp only [wftLookupPartCol] at h
    by_cases ha : a' = a
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
        cases h
        rcases hc with ⟨⟨rfl, hmem⟩, hne⟩
        exact ⟨List.mem_cons_self .., hmem, hne⟩
      · simp at h
    · have hbf : (a' == a) = false := beq_false_of_ne ha
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hm, hc, hne⟩ := wftLookupPartCol_mem h
      exact ⟨List.mem_cons_of_mem _ hm, hc, hne⟩
  | (e, a') :: rest, a, k, h => by
    cases e with
    | col l p k' =>
      cases p with
      | zero =>
        simp only [wftLookupPartCol] at h
        by_cases ha : a' = a
        · subst ha
          simp only [beq_self_eq_true, ↓reduceIte] at h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
            cases h
            rcases hc with ⟨⟨rfl, hmem⟩, hne⟩
            exact ⟨List.mem_cons_self .., hmem, hne⟩
          · simp at h
        · have hbf : (a' == a) = false := beq_false_of_ne ha
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hm, hc, hne⟩ := wftLookupPartCol_mem h
          exact ⟨List.mem_cons_of_mem _ hm, hc, hne⟩
      | succ _ =>
        simp only [wftLookupPartCol] at h
        by_cases ha : a' = a
        · subst ha; simp at h
        · have hbf : (a' == a) = false := beq_false_of_ne ha
          simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hm, hc, hne⟩ := wftLookupPartCol_mem h
          exact ⟨List.mem_cons_of_mem _ hm, hc, hne⟩
    | lit _ | cmp _ _ _ | arith _ _ _ | and _ _ | or _ _ | not _ | isNull _ | isNotNull _
    | caseWhen _ _ | size _ | abs _ | strPred _ _ _ | fn _ _ | countStar | agg _ _
    | «exists» _ | sub _ | array _ =>
      simp only [wftLookupPartCol] at h
      by_cases ha : a' = a
      · subst ha; simp at h
      · have hbf : (a' == a) = false := beq_false_of_ne ha
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hm, hc, hne⟩ := wftLookupPartCol_mem h
        exact ⟨List.mem_cons_of_mem _ hm, hc, hne⟩

private theorem wftLookupCell_evalItems_mem (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (items : List (Expr × String)), (items.map Prod.snd).Nodup →
      ∀ {e : Expr} {a : String}, (e, a) ∈ items →
      lookupCell (evalItems db S grp items) a = evalExpr db S grp e
  | [], _, _, _, hm => by cases hm
  | (e', a') :: rest, hnd, e, a, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq
      simp [evalItems, lookupCell]
    · have hne : a' ≠ a := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(e, a), hrest, rfl⟩)
      have hbeq : (a' == a) = false := beq_false_of_ne hne
      simp only [evalItems, lookupCell, List.find?_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact wftLookupCell_evalItems_mem db S grp rest hnd.2 hrest

private theorem wftPartFilterRemapSpec (db : Tables α) (S : Stack α)
    (partCols : List String) (winAlias : String) (innerItems : List (Expr × String))
    (hnd : (innerItems.map Prod.snd).Nodup) (r : Row α) :
    MapColsSpec db none
      (wftPartFilterColOk S.length partCols winAlias innerItems)
      (wftPartFilterRemap S.length partCols winAlias innerItems)
      (fun _ S1 S2 => ∃ ext : Stack α,
        S1 = S ++ ([lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)] :: ext) ∧
        S2 = S ++ ([r] :: ext)) where
  push _ _ _ lv hR _ := by
    rcases hR with ⟨ext, h1, h2⟩
    exact ⟨ext ++ [lv], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩
  onStop _ _ _ _ h := by simp at h
  onCol _ S1 S2 _ _ l pos c hR _ hp := by
    rcases hR with ⟨ext, h1, h2⟩
    subst h1; subst h2
    simp only [wftPartFilterColOk, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true,
      beq_iff_eq] at hp
    simp only [wftPartFilterRemap]
    by_cases hl : l = S.length
    · subst hl
      have hpos : pos = 0 ∧ (wftLookupPartCol S.length partCols winAlias innerItems c).isSome = true := by
        rcases hp with h | h
        · exact absurd rfl h
        · exact h
      rcases hpos with ⟨rfl, hsome⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      cases hlk : wftLookupPartCol S.length partCols winAlias innerItems c with
      | none => rw [hlk] at hsome; simp at hsome
      | some k =>
        obtain ⟨hmem, _, _⟩ := wftLookupPartCol_mem hlk
        simp only [evalExpr, lookupCol]
        rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
        have hlc := wftLookupCell_evalItems_mem db (S ++ [[r]]) [[r]] innerItems hnd hmem
        rw [hlc]
        simp [evalExpr, lookupCol]
    · have hlf : (l == S.length) = false := beq_false_of_ne hl
      simp only [hlf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol]
      by_cases hlt : l < S.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · have hle : S.length ≤ l := by omega
        rw [List.getElem?_append_right hle, List.getElem?_append_right hle]
        have hsub : l - S.length = (l - S.length - 1) + 1 := by omega
        rw [hsub]
        simp

private theorem wftEvalExprs_partFilterRemap (db : Tables α) (S : Stack α)
    (partCols : List String) (winAlias : String) (innerItems : List (Expr × String))
    (hnd : (innerItems.map Prod.snd).Nodup) (r : Row α) (es : List Expr)
    (hes : exprsAllCols none (wftPartFilterColOk S.length partCols winAlias innerItems) 0 es = true) :
    holdsAll db (S ++ [[r]])
      (exprsMapCols none (wftPartFilterRemap S.length partCols winAlias innerItems) 0 es) =
    holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)]]) es := by
  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
  congr 1
  exact evalValues_mapCols
    (wftPartFilterRemapSpec db S partCols winAlias innerItems hnd r)
    ⟨[], rfl, rfl⟩ .nil es hes

private theorem wftExprsAllCols_filter (p : Nat → Nat → String → Bool) (fs : List Expr) :
    exprsAllCols none p 0 (fs.filter fun e => e.allCols none p 0) = true := by
  induction fs with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.filter_cons]
    cases he : e.allCols none p 0 with
    | false => exact ih
    | true => simp [exprsAllCols, he, ih]

/-- **`winTopNFilterPush_sound`**: pushing outer `WHERE` predicates that reference only
`PARTITION BY` keys into a `windowAgg` derived table preserves `evalSelect` row-for-row. -/
theorem winTopNFilterPush_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (winTopNFilterPush S.length q) = evalSelect db S q := by
  unfold winTopNFilterPush
  split
  · rename_i d items innerItems tbl partCols winFn winAlias innerFilter filter grp ord off lim
    cases hdist : wftAllDistinct (innerItems.map Prod.snd) with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      split
      · rfl
      · have hnd : (innerItems.map Prod.snd).Nodup := wftAllDistinct_nodup _ hdist
        let colOk := wftPartFilterColOk S.length partCols winAlias innerItems
        let pushable := filter.filter (fun e => e.allCols none colOk 0)
        let kept := filter.filter (fun e => !e.allCols none colOk 0)
        let pushed := exprsMapCols none (wftPartFilterRemap S.length partCols winAlias innerItems) 0 pushable
        refine evalSelect_mk_congr db S S d items items _ _ kept filter grp grp ord off lim ?_ (fun _ => rfl) (fun _ => rfl)
        simp only [evalFroms, evalItem, evalSelect, orderRows_nil, window, List.drop_zero,
          Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.nil_append, List.map_map, List.filter_map]
        rw [List.filter_filter, List.filter_filter]
        congr 1
        apply List.filter_congr
        intro r _
        simp only [Function.comp, holdsAll_append]
        rw [wftHoldsAll_partition db (S ++ [[lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)]])
          (fun e => e.allCols none colOk 0) filter]
        have hpush := wftEvalExprs_partFilterRemap db S partCols winAlias innerItems hnd r pushable
          (wftExprsAllCols_filter colOk filter)
        change (holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)]]) kept &&
            (holdsAll db (S ++ [[r]]) innerFilter && holdsAll db (S ++ [[r]]) pushed)) =
          ((holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)]]) pushable &&
            holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)]]) kept) &&
           holdsAll db (S ++ [[r]]) innerFilter)
        rw [hpush]
        cases holdsAll db (S ++ [[r]]) innerFilter <;>
          cases holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)]]) pushable <;>
          cases holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)]]) kept <;> rfl
  · rfl

private theorem wftLookupCell_filter_eq (db : Tables α) (S : Stack α) (grp : List (Level α))
    (p : (Expr × String) → Bool) (c : String) :
    ∀ (innerItems : List (Expr × String)),
      (innerItems.map Prod.snd).Nodup →
      (∀ pair ∈ innerItems, pair.2 = c → p pair = true) →
      lookupCell (evalItems db S grp (innerItems.filter p)) c =
        lookupCell (evalItems db S grp innerItems) c
  | [], _, _ => rfl
  | (e, a) :: rest, hnd, hp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases ha : a = c
    · subst ha
      have hpa : p (e, a) = true := hp (e, a) (List.mem_cons_self ..) rfl
      simp [hpa, evalItems, lookupCell]
    · have hbf : (a == c) = false := beq_false_of_ne ha
      have hrest := wftLookupCell_filter_eq db S grp p c rest hnd.2
        (fun pair hpair => hp pair (List.mem_cons_of_mem _ hpair))
      cases hp' : p (e, a) with
      | true =>
        simp only [↓reduceIte, evalItems, lookupCell, List.find?_cons, hbf, Bool.false_eq_true]
        exact hrest
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalItems, lookupCell, List.find?_cons, hbf]
        exact hrest

private theorem wftPruneColSpec (db : Tables α) (S : Stack α)
    (innerItems : List (Expr × String))
    (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr))
    (hnd : (innerItems.map Prod.snd).Nodup)
    (lv1 lv2 : Level α)
    (hlv : ∃ r : Row α,
      lv1 = [lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)] ∧
      lv2 = [lookupCell (evalItems db (S ++ [[r]]) [[r]]
        (innerItems.filter fun p => !wftAliasUnusedInOuter S.length p.2 items filter grp))]) :
    MapColsSpec db none
      (wftPruneColOk S.length innerItems items filter grp)
      Expr.col
      (fun _ S1 S2 => ∃ ext : Stack α,
        S1 = S ++ (lv1 :: ext) ∧ S2 = S ++ (lv2 :: ext)) :=
  MapColsSpec.of_col
    (fun _ _ _ lv' ⟨ext, h1, h2⟩ _ =>
      ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
    (fun _ _ _ _ h => by simp at h)
    (fun _ S1 S2 l pos c ⟨ext, h1, h2⟩ hp => by
      subst h1; subst h2
      rcases hlv with ⟨r, rfl, rfl⟩
      simp only [lookupCol]
      by_cases hl : l = S.length
      · subst hl
        rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
        cases pos with
        | zero =>
          simp only [List.getElem?_cons_zero]
          simp only [wftPruneColOk, beq_self_eq_true, Bool.and_self, Bool.not_true,
            Bool.false_or, Bool.not_eq_true'] at hp
          exact wftLookupCell_filter_eq db (S ++ [[r]]) [[r]]
            (fun p => !wftAliasUnusedInOuter S.length p.2 items filter grp) c innerItems hnd
            fun pair hpair hname => by
              rw [Bool.not_eq_true']
              cases hun : wftAliasUnusedInOuter S.length pair.2 items filter grp with
              | false => rfl
              | true =>
                have hany : innerItems.any (fun p => p.2 == c && wftAliasUnusedInOuter S.length p.2 items filter grp) = true :=
                  List.any_eq_true.mpr ⟨pair, hpair, by simp [hname, hname ▸ hun]⟩
                rw [hany] at hp
                exact Bool.noConfusion hp
        | succ _ => simp
      · by_cases hlt : l < S.length
        · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
        · have hle : S.length ≤ l := by omega
          rw [List.getElem?_append_right hle, List.getElem?_append_right hle]
          have hsub : l - S.length = (l - S.length - 1) + 1 := by omega
          rw [hsub]
          simp)

private theorem wftWindow_limit_zero {β : Type} (off : Nat) (rows : List β) :
    window off (some 0) rows = [] := by
  simp [window]

private theorem wftPruneColsAndOrder_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (wftPruneColsAndOrder S.length q) = evalSelect db S q := by
  unfold wftPruneColsAndOrder
  split
  · rename_i d items innerItems tbl partCols winFn winAlias innerFilter filter grp ord off lim
    dsimp only
    let ord' := if lim == some 0 then [] else ord
    have hOrd : ∀ rows : List (OutRow α), window off lim (orderRows ord' rows) = window off lim (orderRows ord rows) := by
      intro rows
      dsimp only [ord']
      cases lim with
      | none => rfl
      | some n =>
        cases n with
        | zero => simp [wftWindow_limit_zero]
        | succ _ => rfl
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨hdist, hitems⟩, hfilter⟩, hgrp⟩
      have hnd : (innerItems.map Prod.snd).Nodup := wftAllDistinct_nodup _ hdist
      let p := fun pair : Expr × String => !wftAliasUnusedInOuter S.length pair.2 items filter grp
      let innerItems' := innerItems.filter p
      let R : Level α → Level α → Prop := fun lv1 lv2 =>
        (lv1 = [] ∧ lv2 = []) ∨
        ∃ r : Row α,
          lv1 = [lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)] ∧
          lv2 = [lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems')]
      have hRowAgree : ∀ lv1 lv2,
          (∃ r : Row α,
            lv1 = [lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems)] ∧
            lv2 = [lookupCell (evalItems db (S ++ [[r]]) [[r]] innerItems')]) →
          holdsAll db (S ++ [lv2]) filter = holdsAll db (S ++ [lv1]) filter := by
        intro lv1 lv2 hrel
        rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
        congr 1
        have hsp := wftPruneColSpec db S innerItems items filter grp hnd lv1 lv2 hrel
        exact evalValues_allCols_congr
          (fun d S1 S2 lv hR => hsp.push d S1 S2 lv hR (by simp))
          hsp.onStop
          (fun d S1 S2 l pos c hR hp => by
            have := hsp.onCol d S1 S2 [] [] l pos c hR .nil hp
            simpa [evalExpr] using this)
          ⟨[], rfl, rfl⟩ .nil filter hfilter
      have hEvalItemsAgree : ∀ lv1 lv2 g1 g2,
          R lv1 lv2 → Forall2 R g1 g2 →
          evalItems db (S ++ [lv2]) g2 items = evalItems db (S ++ [lv1]) g1 items := by
        intro lv1 lv2 g1 g2 hrel hg
        have hspec : MapColsSpec db none
            (wftPruneColOk S.length innerItems items filter grp)
            Expr.col
            (fun _ S1 S2 => ∃ a b ext, R a b ∧ S1 = S ++ (a :: ext) ∧ S2 = S ++ (b :: ext)) :=
          MapColsSpec.of_col
            (fun _ _ _ lv' ⟨a, b, ext, hab, h1, h2⟩ _ =>
              ⟨a, b, ext ++ [lv'], hab, by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
            (fun _ _ _ _ h => by simp at h)
            (fun _ S1 S2 l pos c ⟨a, b, ext, hab, h1, h2⟩ hp => by
              subst h1; subst h2
              rcases hab with ⟨rfl, rfl⟩ | hpair
              · rfl
              · have := (wftPruneColSpec db S innerItems items filter grp hnd a b hpair).onCol
                  0 (S ++ (a :: ext)) (S ++ (b :: ext)) [] [] l pos c ⟨ext, rfl, rfl⟩ .nil hp
                simpa [evalExpr] using this)
        have hfor : Forall2 (fun x y => ∃ a b ext, R a b ∧ S ++ [x] = S ++ (a :: ext) ∧ S ++ [y] = S ++ (b :: ext)) g1 g2 := by
          clear hrel
          induction hg with
          | nil => exact .nil
          | cons hr _ ih => exact .cons ⟨_, _, [], hr, rfl, rfl⟩ ih
        have hfg : Forall2 (fun x y => ∃ a b ext, R a b ∧ (S ++ [lv1]).dropLast ++ [x] = S ++ (a :: ext) ∧
            (S ++ [lv2]).dropLast ++ [y] = S ++ (b :: ext)) g1 g2 := by
          simpa [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] using hfor
        exact evalItems_allCols_congr
          (fun d S1 S2 lv hR => hspec.push d S1 S2 lv hR (by simp))
          hspec.onStop
          (fun d S1 S2 l pos c hR hp => by
            have := hspec.onCol d S1 S2 [] [] l pos c hR .nil hp
            simpa [evalExpr] using this)
          ⟨lv1, lv2, [], hrel, rfl, rfl⟩ hfg items hitems
      let kept1 := (evalFroms db S [.item (.derived (.mk false innerItems [.item (.windowAgg tbl partCols winFn winAlias)] innerFilter none [] 0 none))] [[]]).filter
        fun lv => holdsAll db (S ++ [lv]) filter
      let kept2 := (evalFroms db S [.item (.derived (.mk false innerItems' [.item (.windowAgg tbl partCols winFn winAlias)] innerFilter none [] 0 none))] [[]]).filter
        fun lv => holdsAll db (S ++ [lv]) filter
      have hFroms : Forall2 R kept1 kept2 := by
        dsimp only [kept1, kept2]
        simp only [evalFroms, evalItem, evalSelect, orderRows_nil, window, List.drop_zero,
          Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.nil_append, List.map_map, List.filter_map]
        rw [List.filter_filter, List.filter_filter]
        have hFiltEq' :
            (evalWindowAgg (db tbl) partCols winFn winAlias).filter
              (fun x => holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [[x]]) [[x]] innerItems)]]) filter &&
                holdsAll db (S ++ [[x]]) innerFilter) =
            (evalWindowAgg (db tbl) partCols winFn winAlias).filter
              (fun x => holdsAll db (S ++ [[lookupCell (evalItems db (S ++ [[x]]) [[x]] innerItems')]]) filter &&
                holdsAll db (S ++ [[x]]) innerFilter) := by
          apply List.filter_congr
          intro r _
          rw [hRowAgree _ _ ⟨r, rfl, rfl⟩]
        simp only [Function.comp]
        rw [hFiltEq']
        exact Forall2.of_map (R := R) fun r _ => Or.inr ⟨r, rfl, rfl⟩
      have hOut :
          (match grp with
            | none => kept2.map fun lv => (lv, [lv])
            | some [] => [(kept2.headD [], kept2)]
            | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept2).map fun (g : List (Level α)) => (g.headD [], g)).map
            (fun (pair : Level α × List (Level α)) => evalItems db (S ++ [pair.1]) pair.2 items) =
          (match grp with
            | none => kept1.map fun lv => (lv, [lv])
            | some [] => [(kept1.headD [], kept1)]
            | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept1).map fun (g : List (Level α)) => (g.headD [], g)).map
            (fun (pair : Level α × List (Level α)) => evalItems db (S ++ [pair.1]) pair.2 items) := by
        cases grp with
        | none =>
          have hmap : ∀ (xs ys : List (Level α)), Forall2 R xs ys →
              (ys.map fun lv => (lv, [lv])).map (fun pair => evalItems db (S ++ [pair.1]) pair.2 items) =
              (xs.map fun lv => (lv, [lv])).map (fun pair => evalItems db (S ++ [pair.1]) pair.2 items) := by
            intro xs ys hxy
            induction hxy with
            | nil => rfl
            | cons hr _ ih =>
              simp only [List.map_cons]
              rw [ih]
              exact congrArg (· :: _) (hEvalItemsAgree _ _ _ _ hr (.cons hr .nil))
          exact hmap _ _ hFroms
        | some ks =>
          cases ks with
          | nil =>
            have hhead : ∀ {xs ys}, Forall2 R xs ys → R (xs.headD []) (ys.headD []) := by
              intro xs ys hxy
              cases hxy with
              | nil => exact Or.inl ⟨rfl, rfl⟩
              | cons hr _ => exact hr
            simp only [List.map_cons, List.map_nil]
            exact congrArg (fun x => [x]) (hEvalItemsAgree _ _ _ _ (hhead hFroms) hFroms)
          | cons k0 krest =>
            simp only [optExprsAllCols] at hgrp
            have hKeys : ∀ lv1 lv2, R lv1 lv2 →
                evalKeys db (S ++ [lv1]) (k0 :: krest) = evalKeys db (S ++ [lv2]) (k0 :: krest) := by
              intro lv1 lv2 hr
              rcases hr with ⟨rfl, rfl⟩ | hpair
              · rfl
              · rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
                symm
                have hsp := wftPruneColSpec db S innerItems items filter (some (k0 :: krest)) hnd lv1 lv2 hpair
                exact evalValues_allCols_congr
                  (fun d S1 S2 lv hR => hsp.push d S1 S2 lv hR (by simp))
                  hsp.onStop
                  (fun d S1 S2 l pos c hR hp => by
                    have := hsp.onCol d S1 S2 [] [] l pos c hR .nil hp
                    simpa [evalExpr] using this)
                  ⟨[], rfl, rfl⟩ .nil (k0 :: krest) hgrp
            have hGrps := Forall2.groupBy_eq hFroms hKeys
            have hmap : ∀ (gs1 gs2 : List (List (Level α))), Forall2 (Forall2 R) gs1 gs2 →
                (gs2.map fun g => (g.headD [], g)).map (fun pair => evalItems db (S ++ [pair.1]) pair.2 items) =
                (gs1.map fun g => (g.headD [], g)).map (fun pair => evalItems db (S ++ [pair.1]) pair.2 items) := by
              intro gs1 gs2 hgs
              induction hgs with
              | nil => rfl
              | @cons gx gy _ _ hg _ ih =>
                simp only [List.map_cons]
                rw [ih]
                have hhd : R (gx.headD []) (gy.headD []) := by
                  cases hg with
                  | nil => exact Or.inl ⟨rfl, rfl⟩
                  | cons hr _ => exact hr
                exact congrArg (· :: _) (hEvalItemsAgree _ _ _ _ hhd hg)
            exact hmap _ _ hGrps
      unfold evalSelect
      rw [hOrd]
      exact congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out))) hOut
    · unfold evalSelect
      rw [hOrd]
  · unfold evalSelect
    simp [wftWindow_limit_zero]
  · rfl

private theorem wftOptimizeSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (wftOptimizeSelect S.length q) = evalSelect db S q := by
  unfold wftOptimizeSelect
  rw [wftPruneColsAndOrder_sound, winTopNFilterPush_sound]

/-- **`winTopNOptimize_sound`**: the full bottom-up `win.topn` optimization pass preserves
`evalQuery db` row-for-row. -/
theorem winTopNOptimize_sound (db : Tables α) (q : Query) :
    evalQuery db (winTopNOptimize q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (wftOptimizeSelect_sound db) [] q

end WinTopNSound

/-! ## Part 2: `win.frame-optimize` — Window Frame Model, Simplification, Rendering & Soundness -/

/-- SQL window frame mode: physical `ROWS` or logical peer-group `RANGE`. -/
inductive FrameMode where
  | rows
  | range
  deriving Repr, DecidableEq

/-- SQL window frame boundary specification. -/
inductive FrameBound where
  | unboundedPreceding
  | preceding (n : Nat)
  | currentRow
  | following (n : Nat)
  | unboundedFollowing
  deriving Repr, DecidableEq

/-- SQL window frame clause: `<mode> BETWEEN <startBound> AND <endBound>`. -/
structure WindowFrame where
  mode : FrameMode
  startBound : FrameBound
  endBound : FrameBound
  deriving Repr, DecidableEq

/-- Render a `FrameMode` as SQL (`ROWS` or `RANGE`). -/
def renderFrameMode : FrameMode → String
  | .rows => "ROWS"
  | .range => "RANGE"

/-- Render a `FrameBound` as SQL. -/
def renderFrameBound : FrameBound → String
  | .unboundedPreceding => "UNBOUNDED PRECEDING"
  | .preceding n => s!"{n} PRECEDING"
  | .currentRow => "CURRENT ROW"
  | .following n => s!"{n} FOLLOWING"
  | .unboundedFollowing => "UNBOUNDED FOLLOWING"

/-- Render a `WindowFrame` as a standard SQL frame clause. -/
def renderWindowFrame (frame : WindowFrame) : String :=
  s!"{renderFrameMode frame.mode} BETWEEN {renderFrameBound frame.startBound} AND {renderFrameBound frame.endBound}"

/-- First index in `part` whose `orderCols` key matches `r` (defaults to `idx`). -/
private def wftPeerFirst {α : Type} [DecidableEq α]
    (part : List (Row α)) (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (r : Row α) (idx : Nat) : Nat :=
  let key := wftOrderKey orderCols r
  match part.findIdx? (fun r' => wftOrderKey orderCols r' == key) with
  | some i => i
  | none => idx

/-- Last index in `part` whose `orderCols` key matches `r` (defaults to `idx`). -/
private def wftPeerLast {α : Type} [DecidableEq α]
    (part : List (Row α)) (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (r : Row α) (idx : Nat) : Nat :=
  let key := wftOrderKey orderCols r
  (part.zipIdx.foldl (fun acc p =>
    if wftOrderKey orderCols p.1 == key then some p.2 else acc) none).getD idx

/-- Compute the `[lo, hi)` slice of `part` selected by `frame` for row `r` at 0-based index `idx`. -/
private def wftFrameSlice {α : Type} [DecidableEq α]
    (part : List (Row α)) (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (frame : WindowFrame) (r : Row α) (idx : Nat) : List (Row α) :=
  let (refLo, refHi) :=
    match frame.mode with
    | .rows => (idx, idx)
    | .range => (wftPeerFirst part orderCols r idx, wftPeerLast part orderCols r idx)
  let lo : Nat :=
    match frame.startBound with
    | .unboundedPreceding => 0
    | .preceding n => refLo - n
    | .currentRow => refLo
    | .following n => refLo + n
    | .unboundedFollowing => part.length
  let hi : Nat :=
    match frame.endBound with
    | .unboundedPreceding => 0
    | .preceding n => if n ≤ refHi then refHi - n + 1 else 0
    | .currentRow => refHi + 1
    | .following n => refHi + n + 1
    | .unboundedFollowing => part.length
  (part.drop lo).take (hi - lo)

/-- Evaluate a framed window aggregate over `rows`:
for each row `r` at original position `pos`, form its `partCols` partition, optionally sort by
`orderCols`, locate `r`'s unique index in the sorted partition, slice the frame via `wftFrameSlice`,
and compute `winFn` over the frame slice, attaching the result as `winAlias`. -/
def evalFramedWindow {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) (partCols : List String)
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (winFn : Option (AggFn × String)) (frame : WindowFrame) (winAlias : String) : List (Row α) :=
  let indexed := rows.zipIdx
  indexed.map fun (r, pos) =>
    let key := partCols.map r
    let rawPart := indexed.filter fun p => partCols.map p.1 == key
    let sortedPart :=
      if orderCols.isEmpty then rawPart
      else sortBy (fun a b => wftRowCmp orderCols a.1 b.1) rawPart
    let part := sortedPart.map Prod.fst
    let idx := (sortedPart.findIdx? fun p => p.2 == pos).getD 0
    let slice := wftFrameSlice part orderCols frame r idx
    let wval := wftEvalWinFn slice winFn
    fun c => if c == winAlias then wval else r c

/-- True when `winFn` is order-insensitive (`COUNT(*)`, `COUNT`, `SUM`, `MIN`, `MAX`). -/
def isOrderInsensitiveWinFn : Option (AggFn × String) → Bool
  | none => true
  | some (.countStar, _) => true
  | some (.count, _) => true
  | some (.sum, _) => true
  | some (.min, _) => true
  | some (.max, _) => true
  | _ => false

/-- Simplified physical execution plan returned by `simplifyWindowFrame`. -/
inductive WindowFramePlan where
  /-- Direct single-row scalar evaluation (no window buffer needed): `ROWS BETWEEN CURRENT ROW AND CURRENT ROW`. -/
  | directScalar (winFn : Option (AggFn × String)) (winAlias : String)
  /-- Partition-wide unframed aggregate (`evalWindowAgg` when `orderCols = []`), avoiding frame slicing. -/
  | unframedAgg (partCols : List String)
      (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
      (winFn : Option (AggFn × String)) (winAlias : String)
  /-- Framed window execution (e.g., after `RANGE` → `ROWS` downgrade, or unchanged). -/
  | framed (partCols : List String)
      (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
      (winFn : Option (AggFn × String)) (frame : WindowFrame) (winAlias : String)
  deriving Repr, DecidableEq

/-- Simplify a window frame specification into an optimal `WindowFramePlan`:
- (c) `ROWS BETWEEN CURRENT ROW AND CURRENT ROW` (or `RANGE` with unique order key) → `.directScalar`
- (a) & (d) `UNBOUNDED PRECEDING .. UNBOUNDED FOLLOWING` → `.unframedAgg` (dropping `ORDER BY` when `winFn` is order-insensitive)
- (b) `RANGE` with unique order key → `.framed` with `FrameMode.rows`
- Otherwise → `.framed` unchanged. -/
def simplifyWindowFrame (partCols : List String)
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (winFn : Option (AggFn × String)) (frame : WindowFrame) (winAlias : String)
    (orderKeyUnique : Bool := false) : WindowFramePlan :=
  match frame with
  | ⟨.rows, .currentRow, .currentRow⟩ =>
    .directScalar winFn winAlias
  | ⟨.range, .currentRow, .currentRow⟩ =>
    if orderKeyUnique then .directScalar winFn winAlias
    else .framed partCols orderCols winFn frame winAlias
  | ⟨_, .unboundedPreceding, .unboundedFollowing⟩ =>
    if isOrderInsensitiveWinFn winFn then
      .unframedAgg partCols [] winFn winAlias
    else
      .unframedAgg partCols orderCols winFn winAlias
  | ⟨.range, s, e⟩ =>
    if orderKeyUnique then
      .framed partCols orderCols winFn ⟨.rows, s, e⟩ winAlias
    else
      .framed partCols orderCols winFn frame winAlias
  | _ =>
    .framed partCols orderCols winFn frame winAlias

/-- Semantic evaluation of a `WindowFramePlan`. -/
def evalWindowFramePlan {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) : WindowFramePlan → List (Row α)
  | .directScalar winFn winAlias =>
    rows.map fun r =>
      let wval := wftEvalWinFn [r] winFn
      fun c => if c == winAlias then wval else r c
  | .unframedAgg partCols orderCols winFn winAlias =>
    if orderCols.isEmpty then
      evalWindowAgg rows partCols winFn winAlias
    else
      rows.map fun r =>
        let key := partCols.map r
        let part := sortBy (wftRowCmp orderCols) (rows.filter fun r' => partCols.map r' == key)
        let wval := wftEvalWinFn part winFn
        fun c => if c == winAlias then wval else r c
  | .framed partCols orderCols winFn frame winAlias =>
    evalFramedWindow rows partCols orderCols winFn frame winAlias

/-- Permutation-invariance laws for order-insensitive SQL aggregates (`SUM`, `MIN`, `MAX`).
`COUNT(*)` and `COUNT(col)` are unconditionally permutation-invariant. -/
structure AggPermLaws (α : Type) [Scalar α] : Prop where
  sum_perm : ∀ {xs ys : List α}, xs.Perm ys → Scalar.sum xs = Scalar.sum ys
  min_perm : ∀ {xs ys : List α}, xs.Perm ys → Scalar.min xs = Scalar.min ys
  max_perm : ∀ {xs ys : List α}, xs.Perm ys → Scalar.max xs = Scalar.max ys

/-- Uniqueness of `orderCols` within every `partCols` partition of `rows`:
two rows in the same partition at distinct positions have distinct `orderCols` keys. -/
def PartitionOrderKeyUnique {α : Type}
    (rows : List (Row α)) (partCols : List String)
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder)) : Prop :=
  ∀ (i j : Nat) (r1 r2 : Row α),
    rows[i]? = some r1 → rows[j]? = some r2 →
    partCols.map r1 = partCols.map r2 →
    wftOrderKey orderCols r1 = wftOrderKey orderCols r2 →
    i = j

/-! ### Soundness Proofs for `win.frame-optimize` -/

section WinFrameSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem wftPerm_insertBy {β : Type} (lt : β → β → Bool) (x : β) :
    ∀ l : List β, (insertBy lt x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    simp only [insertBy]
    split
    · exact .refl _
    · exact ((wftPerm_insertBy lt x ys).cons y).trans (.swap x y ys)

private theorem wftPerm_foldl_insertBy {β : Type} (lt : β → β → Bool) :
    ∀ (l acc : List β), (l.foldl (fun a x => insertBy lt x a) acc).Perm (l ++ acc)
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.cons_append]
    exact (wftPerm_foldl_insertBy lt xs (insertBy lt x acc)).trans
      ((List.Perm.append_left xs (wftPerm_insertBy lt x acc)).trans
        (List.perm_middle))

private theorem wftPerm_sortBy {β : Type} (lt : β → β → Bool) (l : List β) :
    (sortBy lt l).Perm l := by
  simpa [sortBy] using wftPerm_foldl_insertBy lt l []

private theorem wftEvalWinFn_perm (hlaws : AggPermLaws α)
    {xs ys : List (Row α)} (hperm : xs.Perm ys)
    (winFn : Option (AggFn × String)) (hins : isOrderInsensitiveWinFn winFn = true) :
    wftEvalWinFn xs winFn = wftEvalWinFn ys winFn := by
  cases winFn with
  | none =>
    simp [wftEvalWinFn, hperm.length_eq]
  | some p =>
    rcases p with ⟨fn, argCol⟩
    have hmap : (xs.map fun r => r argCol).Perm (ys.map fun r => r argCol) := hperm.map _
    have hfm : ((xs.map fun r => r argCol).filterMap id).Perm
        ((ys.map fun r => r argCol).filterMap id) := hmap.filterMap id
    cases fn with
    | countStar =>
      unfold wftEvalWinFn aggCells
      exact congrArg some (congrArg Scalar.ofNat hmap.length_eq)
    | count =>
      unfold wftEvalWinFn aggCells
      exact congrArg some (congrArg Scalar.ofNat hfm.length_eq)
    | sum =>
      unfold wftEvalWinFn aggCells
      exact congrArg some (hlaws.sum_perm hfm)
    | min =>
      unfold wftEvalWinFn aggCells
      exact hlaws.min_perm hfm
    | max =>
      unfold wftEvalWinFn aggCells
      exact hlaws.max_perm hfm
    | countDistinct | avg | collect | collectDistinct | collectList =>
      simp [isOrderInsensitiveWinFn] at hins

private theorem wftMap_fst_zipIdx {β : Type} (xs : List β) :
    xs.zipIdx.map Prod.fst = xs := by
  simp

private theorem wftMap_fst_filter_zipIdx {β : Type} (xs : List β) (p : β → Bool) :
    (xs.zipIdx.filter fun q => p q.1).map Prod.fst = xs.filter p := by
  have h : (xs.zipIdx.filter fun q => p q.1).map Prod.fst =
      (xs.zipIdx.map Prod.fst).filter p := by
    rw [List.filter_map]
    rfl
  rw [h, wftMap_fst_zipIdx]

private theorem wftSortBy_map_fst {β γ : Type} (lt : β → β → Bool) (xs : List (β × γ)) :
    (sortBy (fun a b => lt a.1 b.1) xs).map Prod.fst = sortBy lt (xs.map Prod.fst) := by
  have hF2 : Forall2 (fun (a : β × γ) (b : β) => a.1 = b) xs (xs.map Prod.fst) := by
    induction xs with
    | nil => exact .nil
    | cons p rest ih => exact .cons rfl ih
  have hS := Forall2.sortBy_eq (lt₁ := fun a b => lt a.1 b.1) (lt₂ := lt)
    (fun _ _ _ _ h1 h2 => by simp [h1, h2]) hF2
  have hmap := hS.map_eq (f := Prod.fst) (g := id) (fun _ _ h => h)
  simpa using hmap

private theorem wftNodup_snd_zipIdx_aux {β : Type} :
    ∀ (xs : List β) (n : Nat), ((xs.zipIdx n).map Prod.snd).Nodup ∧ ∀ k ∈ (xs.zipIdx n).map Prod.snd, n ≤ k
  | [], _ => ⟨.nil, fun _ h => by simp at h⟩
  | _ :: xs, n => by
    obtain ⟨hnd, hge⟩ := wftNodup_snd_zipIdx_aux xs (n + 1)
    simp only [List.zipIdx_cons, List.map_cons]
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩, fun k hk => ?_⟩
    · have := hge n hm; omega
    · rcases List.mem_cons.mp hk with rfl | hk'
      · exact Nat.le_refl _
      · have := hge k hk'; omega

private theorem wftNodup_snd_zipIdx {β : Type} (xs : List β) :
    (xs.zipIdx.map Prod.snd).Nodup :=
  (wftNodup_snd_zipIdx_aux xs 0).1

private theorem wftNodup_getElem_inj {γ : Type} :
    ∀ {l : List γ}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length),
      l[i] = l[j] → i = j
  | [], _, i, _, hi, _, _ => by simp at hi
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hj' : j < xs.length := by simp at hj; omega
    have hmem : xs[j]'hj' ∈ xs := List.getElem_mem hj'
    exact absurd (heq ▸ hmem) hnd.1
  | x :: xs, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    have hi' : i < xs.length := by simp at hi; omega
    have hmem : xs[i]'hi' ∈ xs := List.getElem_mem hi'
    exact absurd (heq.symm ▸ hmem) hnd.1
  | x :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_succ] at heq
    exact congrArg (· + 1) (wftNodup_getElem_inj hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

private theorem wftNodup_snd_perm {β γ : Type} {xs ys : List (β × γ)}
    (hp : xs.Perm ys) (hnd : (ys.map Prod.snd).Nodup) : (xs.map Prod.snd).Nodup :=
  (hp.map Prod.snd).nodup_iff.mpr hnd

private theorem wftFindIdx?_snd_eq_some {β : Type} :
    ∀ {l : List (β × Nat)} {r : β} {pos : Nat},
      (l.map Prod.snd).Nodup → (r, pos) ∈ l →
      ∃ idx, l.findIdx? (fun p => p.2 == pos) = some idx ∧ idx < l.length ∧ l[idx]? = some (r, pos)
  | [], _, _, _, hm => by simp at hm
  | (r', pos') :: rest, r, pos, hnd, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq
      refine ⟨0, ?_, by simp, by simp⟩
      unfold List.findIdx? List.findIdx?.go
      simp
    · have hne : pos' ≠ pos := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(r, pos), hrest, rfl⟩)
      have hbf : (pos' == pos) = false := beq_false_of_ne hne
      obtain ⟨idx, hidx, hlt, hget⟩ := wftFindIdx?_snd_eq_some hnd.2 hrest
      refine ⟨idx + 1, ?_, by simp; omega, by simpa using hget⟩
      change List.findIdx?.go (fun p => p.2 == pos) ((r', pos') :: rest) 0 = _
      simp only [List.findIdx?.go, hbf, Bool.false_eq_true, ↓reduceIte]
      rw [wftFindIdx?_go_eq (fun p => p.2 == pos) rest 1, hidx]
      rfl

private theorem wftFindIdx?_unique_eq {β : Type} (p : β → Bool) :
    ∀ (l : List β) (idx : Nat),
      idx < l.length →
      (∀ j (hj : j < l.length), p l[j] = decide (j = idx)) →
      l.findIdx? p = some idx
  | [], idx, hlt, _ => by simp at hlt
  | x :: xs, 0, _, huniq => by
    have h0 := huniq 0 (by simp)
    simp only [List.getElem_cons_zero, decide_true] at h0
    unfold List.findIdx? List.findIdx?.go
    simp [h0]
  | x :: xs, idx + 1, hlt, huniq => by
    have h0 := huniq 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.zero_ne_add_one, decide_false] at h0
    have hrest : xs.findIdx? p = some idx :=
      wftFindIdx?_unique_eq p xs idx (by simp at hlt; omega) fun j hj => by
        have := huniq (j + 1) (by simp; omega)
        simpa using this
    change List.findIdx?.go p (x :: xs) 0 = _
    simp only [List.findIdx?.go, h0, Bool.false_eq_true, ↓reduceIte]
    rw [wftFindIdx?_go_eq p xs 1, hrest]
    rfl

private theorem wftFoldl_zipIdx_unique_eq {β : Type} (p : β → Bool) :
    ∀ (l : List β) (start idx : Nat) (acc : Option Nat),
      (∀ j (hj : j < l.length), p l[j] = decide (j + start = idx)) →
      (l.zipIdx start).foldl (fun a q => if p q.1 then some q.2 else a) acc =
        if start ≤ idx ∧ idx < start + l.length then some idx else acc
  | [], start, idx, acc, _ => by
    simp only [List.zipIdx_nil, List.foldl_nil, List.length_nil, Nat.add_zero]
    have h : ¬(start ≤ idx ∧ idx < start) := by omega
    simp [h]
  | x :: xs, start, idx, acc, huniq => by
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
    have h0 := huniq 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.zero_add] at h0
    have hih := wftFoldl_zipIdx_unique_eq p xs (start + 1) idx
      (if p x then some start else acc) (fun j hj => by
        have := huniq (j + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [this]
        have : (j + 1 + start = idx) ↔ (j + (start + 1) = idx) := by omega
        exact decide_eq_decide.mpr this)
    rw [hih, h0]
    by_cases hse : start = idx
    · subst hse
      have h1 : ¬(start + 1 ≤ start ∧ start < start + 1 + xs.length) := by omega
      have h2 : start ≤ start ∧ start < start + (xs.length + 1) := by omega
      simp [h1, h2]
    · have hbf : decide (start = idx) = false := decide_eq_false hse
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hiff : (start + 1 ≤ idx ∧ idx < start + 1 + xs.length) ↔
          (start ≤ idx ∧ idx < start + (xs.length + 1)) := by omega
      by_cases h : start + 1 ≤ idx ∧ idx < start + 1 + xs.length
      · simp [h, hiff.mp h]
      · have h' : ¬(start ≤ idx ∧ idx < start + (xs.length + 1)) := fun h1 => h (hiff.mpr h1)
        simp [h, h']

private theorem wftSlice_unbounded (part : List (Row α))
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (mode : FrameMode) (r : Row α) (idx : Nat) :
    wftFrameSlice part orderCols ⟨mode, .unboundedPreceding, .unboundedFollowing⟩ r idx = part := by
  cases mode <;> simp [wftFrameSlice]

private theorem wftSlice_currentRow (part : List (Row α))
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (r : Row α) (idx : Nat) (hget : part[idx]? = some r) :
    wftFrameSlice part orderCols ⟨.rows, .currentRow, .currentRow⟩ r idx = [r] := by
  simp only [wftFrameSlice, Nat.add_sub_cancel_left]
  have hlt : idx < part.length := by
    cases h : part[idx]? with
    | none => rw [h] at hget; cases hget
    | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
  have heq : part[idx] = r := (List.getElem?_eq_some_iff.mp hget).2
  rw [List.drop_eq_getElem_cons hlt, heq]
  simp

private theorem wftMem_zipIdx_iff {β : Type} {xs : List β} {x : β} {i : Nat} :
    (x, i) ∈ xs.zipIdx ↔ xs[i]? = some x := by
  constructor
  · intro h
    obtain ⟨_, hlt, heq⟩ := List.mem_zipIdx h
    simp only [Nat.zero_add, Nat.sub_zero] at hlt heq
    exact List.getElem?_eq_some_iff.mpr ⟨hlt, heq.symm⟩
  · intro h
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp h
    have hlen : i < xs.zipIdx.length := by simpa using hlt
    have hmem : xs.zipIdx[i] ∈ xs.zipIdx := List.getElem_mem hlen
    simpa [List.getElem_zipIdx, heq] using hmem

private theorem wftMap_zipIdx_eq_map {β γ : Type} (xs : List β) (f : β → γ) :
    xs.zipIdx.map (fun p => f p.1) = xs.map f := by
  have : xs.zipIdx.map (fun p => f p.1) = (xs.zipIdx.map Prod.fst).map f := by
    rw [List.map_map]; rfl
  rw [this, wftMap_fst_zipIdx]

/-- **Case (a)**: `ROWS`/`RANGE BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING` with no
`ORDER BY` equals `evalWindowAgg` unconditionally (no aggregate axioms required). -/
theorem evalFramedWindow_unbounded_eq_windowAgg
    (rows : List (Row α)) (partCols : List String)
    (winFn : Option (AggFn × String)) (mode : FrameMode) (winAlias : String) :
    evalFramedWindow rows partCols [] winFn ⟨mode, .unboundedPreceding, .unboundedFollowing⟩ winAlias =
      evalWindowAgg rows partCols winFn winAlias := by
  unfold evalFramedWindow evalWindowAgg
  simp only [List.isEmpty_nil, ↓reduceIte]
  rw [← wftMap_zipIdx_eq_map rows]
  apply List.map_congr_left
  intro p _
  rcases p with ⟨r, pos⟩
  dsimp only
  rw [wftSlice_unbounded, wftMap_fst_filter_zipIdx rows (fun r' => partCols.map r' == partCols.map r)]
  rfl

/-- **Case (d)**: `ROWS`/`RANGE BETWEEN UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING` with any
`ORDER BY` and an order-insensitive aggregate (`COUNT`, `SUM`, `MIN`, `MAX`) drops `ORDER BY`
and equals `evalWindowAgg` under `AggPermLaws α`. -/
theorem evalFramedWindow_unbounded_dropOrder_eq_windowAgg (hlaws : AggPermLaws α)
    (rows : List (Row α)) (partCols : List String)
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (winFn : Option (AggFn × String)) (hins : isOrderInsensitiveWinFn winFn = true)
    (mode : FrameMode) (winAlias : String) :
    evalFramedWindow rows partCols orderCols winFn ⟨mode, .unboundedPreceding, .unboundedFollowing⟩ winAlias =
      evalWindowAgg rows partCols winFn winAlias := by
  unfold evalFramedWindow evalWindowAgg
  rw [← wftMap_zipIdx_eq_map rows]
  apply List.map_congr_left
  intro p _
  rcases p with ⟨r, pos⟩
  dsimp only
  rw [wftSlice_unbounded]
  have hperm :
      ((if orderCols.isEmpty then rows.zipIdx.filter fun q => partCols.map q.1 == partCols.map r
        else sortBy (fun a b => wftRowCmp orderCols a.1 b.1)
          (rows.zipIdx.filter fun q => partCols.map q.1 == partCols.map r)).map Prod.fst).Perm
      (rows.filter fun r' => partCols.map r' == partCols.map r) := by
    split
    · rw [wftMap_fst_filter_zipIdx rows (fun r' => partCols.map r' == partCols.map r)]
    · rw [← wftMap_fst_filter_zipIdx rows (fun r' => partCols.map r' == partCols.map r)]
      exact (wftPerm_sortBy _ _).map Prod.fst
  have hw := wftEvalWinFn_perm hlaws hperm winFn hins
  funext c
  split
  · exact hw
  · rfl

/-- **Case (c)**: `ROWS BETWEEN CURRENT ROW AND CURRENT ROW` equals direct single-row scalar
evaluation (no window buffer or partition scan needed). -/
theorem evalFramedWindow_currentRow_eq_directScalar
    (rows : List (Row α)) (partCols : List String)
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (winFn : Option (AggFn × String)) (winAlias : String) :
    evalFramedWindow rows partCols orderCols winFn ⟨.rows, .currentRow, .currentRow⟩ winAlias =
      evalWindowFramePlan rows (.directScalar winFn winAlias) := by
  unfold evalFramedWindow
  simp only [evalWindowFramePlan]
  rw [← wftMap_zipIdx_eq_map rows]
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨r, pos⟩
  dsimp only
  let rawPart := rows.zipIdx.filter fun q => partCols.map q.1 == partCols.map r
  let sortedPart :=
    if orderCols.isEmpty then rawPart
    else sortBy (fun a b => wftRowCmp orderCols a.1 b.1) rawPart
  have hmemRaw : (r, pos) ∈ rawPart :=
    List.mem_filter.mpr ⟨hp, by simp⟩
  have hmemSorted : (r, pos) ∈ sortedPart := by
    dsimp only [sortedPart]
    split
    · exact hmemRaw
    · exact mem_sortBy.mpr hmemRaw
  have hndRaw : (rawPart.map Prod.snd).Nodup := by
    have hsub : rawPart.Sublist rows.zipIdx := List.filter_sublist
    exact (wftNodup_snd_zipIdx rows).sublist (hsub.map Prod.snd)
  have hndSorted : (sortedPart.map Prod.snd).Nodup := by
    dsimp only [sortedPart]
    split
    · exact hndRaw
    · exact wftNodup_snd_perm (wftPerm_sortBy _ rawPart) hndRaw
  obtain ⟨idx, hidx, hlt, hget⟩ := wftFindIdx?_snd_eq_some hndSorted hmemSorted
  have hgetPart : (sortedPart.map Prod.fst)[idx]? = some r := by
    rw [List.getElem?_map, hget]
    rfl
  change (fun c => if c == winAlias then
      wftEvalWinFn (wftFrameSlice (sortedPart.map Prod.fst) orderCols ⟨.rows, .currentRow, .currentRow⟩ r
        ((sortedPart.findIdx? fun q => q.2 == pos).getD 0)) winFn
    else r c) = _
  rw [hidx]
  simp only [Option.getD_some]
  rw [wftSlice_currentRow _ orderCols r idx hgetPart]

/-- **Case (b)**: `RANGE` with a partition-unique `ORDER BY` key produces the exact same result as
`ROWS` with the same frame bounds (every peer group has size 1). -/
theorem evalFramedWindow_range_eq_rows_of_unique
    (rows : List (Row α)) (partCols : List String)
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (winFn : Option (AggFn × String)) (s e : FrameBound) (winAlias : String)
    (hUniq : PartitionOrderKeyUnique rows partCols orderCols) :
    evalFramedWindow rows partCols orderCols winFn ⟨.range, s, e⟩ winAlias =
      evalFramedWindow rows partCols orderCols winFn ⟨.rows, s, e⟩ winAlias := by
  unfold evalFramedWindow
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨r, pos⟩
  dsimp only
  let rawPart := rows.zipIdx.filter fun q => partCols.map q.1 == partCols.map r
  let sortedPart :=
    if orderCols.isEmpty then rawPart
    else sortBy (fun a b => wftRowCmp orderCols a.1 b.1) rawPart
  let part := sortedPart.map Prod.fst
  have hmemRaw : (r, pos) ∈ rawPart :=
    List.mem_filter.mpr ⟨hp, by simp⟩
  have hmemSorted : (r, pos) ∈ sortedPart := by
    dsimp only [sortedPart]
    split
    · exact hmemRaw
    · exact mem_sortBy.mpr hmemRaw
  have hndRaw : (rawPart.map Prod.snd).Nodup :=
    (wftNodup_snd_zipIdx rows).sublist (List.filter_sublist.map Prod.snd)
  have hndSorted : (sortedPart.map Prod.snd).Nodup := by
    dsimp only [sortedPart]
    split
    · exact hndRaw
    · exact wftNodup_snd_perm (wftPerm_sortBy _ rawPart) hndRaw
  obtain ⟨idx, hidx, hlt, hget⟩ := wftFindIdx?_snd_eq_some hndSorted hmemSorted
  have hltPart : idx < part.length := by simpa [part] using hlt
  have hSortedToRaw : ∀ q ∈ sortedPart, q ∈ rawPart := by
    intro q hq
    dsimp only [sortedPart] at hq
    split at hq
    · exact hq
    · exact mem_sortBy.mp hq
  have hkeyUniq : ∀ j (hj : j < part.length),
      (wftOrderKey orderCols part[j] == wftOrderKey orderCols r) = decide (j = idx) := by
    intro j hj
    have hjS : j < sortedPart.length := by simpa [part] using hj
    have hmemJRaw : sortedPart[j] ∈ rawPart := hSortedToRaw _ (List.getElem_mem hjS)
    have hmemJZip : sortedPart[j] ∈ rows.zipIdx := (List.mem_filter.mp hmemJRaw).1
    have hpartJ : partCols.map sortedPart[j].1 = partCols.map r :=
      eq_of_beq (List.mem_filter.mp hmemJRaw).2
    have hrowJ : rows[sortedPart[j].2]? = some sortedPart[j].1 :=
      wftMem_zipIdx_iff.mp hmemJZip
    have hrowR : rows[pos]? = some r := wftMem_zipIdx_iff.mp hp
    have hpartElem : part[j] = sortedPart[j].1 := by simp [part]
    rw [hpartElem]
    by_cases hje : j = idx
    · subst hje
      have hget' : sortedPart[j] = (r, pos) := (List.getElem?_eq_some_iff.mp hget).2
      simp [hget']
    · have hnePos : sortedPart[j].2 ≠ pos := by
        intro hposEq
        have hgetIdx : sortedPart[idx] = (r, pos) := (List.getElem?_eq_some_iff.mp hget).2
        have heqIdx : j = idx :=
          wftNodup_getElem_inj hndSorted (by simpa using hjS) (by simpa using hlt)
            (by simp [hposEq, hgetIdx])
        exact hje heqIdx
      have hneKey : wftOrderKey orderCols sortedPart[j].1 ≠ wftOrderKey orderCols r := by
        intro hkeq
        exact hnePos (hUniq sortedPart[j].2 pos sortedPart[j].1 r hrowJ hrowR hpartJ hkeq)
      simp [beq_false_of_ne hneKey, hje]
  have hPeerFirst : wftPeerFirst part orderCols r idx = idx := by
    unfold wftPeerFirst
    dsimp only
    rw [wftFindIdx?_unique_eq (fun r' => wftOrderKey orderCols r' == wftOrderKey orderCols r) part idx hltPart hkeyUniq]
  have hPeerLast : wftPeerLast part orderCols r idx = idx := by
    unfold wftPeerLast
    have hfold := wftFoldl_zipIdx_unique_eq (fun r' => wftOrderKey orderCols r' == wftOrderKey orderCols r)
      part 0 idx none (fun j hj => by simpa using hkeyUniq j hj)
    have hbound : 0 ≤ idx ∧ idx < 0 + part.length := ⟨Nat.zero_le _, by simpa using hltPart⟩
    simp only [hfold, hbound, and_self, ↓reduceIte, Option.getD_some]
  change (fun c => if c == winAlias then
      wftEvalWinFn (wftFrameSlice part orderCols ⟨.range, s, e⟩ r
        ((sortedPart.findIdx? fun q => q.2 == pos).getD 0)) winFn
    else r c) =
    (fun c => if c == winAlias then
      wftEvalWinFn (wftFrameSlice part orderCols ⟨.rows, s, e⟩ r
        ((sortedPart.findIdx? fun q => q.2 == pos).getD 0)) winFn
    else r c)
  rw [hidx]
  simp only [Option.getD_some]
  have hSlice : wftFrameSlice part orderCols ⟨.range, s, e⟩ r idx =
      wftFrameSlice part orderCols ⟨.rows, s, e⟩ r idx := by
    simp only [wftFrameSlice, hPeerFirst, hPeerLast]
  rw [hSlice]

/-- **`simplifyWindowFrame_sound`**: `simplifyWindowFrame` preserves `evalFramedWindow` across
all four optimization cases (a: unbounded frame → `evalWindowAgg`, b: `RANGE` with unique order
key → `ROWS`, c: `CURRENT ROW .. CURRENT ROW` → direct scalar, d: drop `ORDER BY` on unbounded
order-insensitive aggregates). -/
theorem simplifyWindowFrame_sound (hlaws : AggPermLaws α)
    (rows : List (Row α)) (partCols : List String)
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (winFn : Option (AggFn × String)) (frame : WindowFrame) (winAlias : String)
    (orderKeyUnique : Bool := false)
    (hUniq : orderKeyUnique = true → PartitionOrderKeyUnique rows partCols orderCols) :
    evalWindowFramePlan rows (simplifyWindowFrame partCols orderCols winFn frame winAlias orderKeyUnique) =
      evalFramedWindow rows partCols orderCols winFn frame winAlias := by
  cases frame with
  | mk mode s e =>
    cases mode with
    | rows =>
      cases s <;> cases e <;> simp only [simplifyWindowFrame]
      case currentRow.currentRow =>
        exact (evalFramedWindow_currentRow_eq_directScalar rows partCols orderCols winFn winAlias).symm
      case unboundedPreceding.unboundedFollowing =>
        cases hins : isOrderInsensitiveWinFn winFn with
        | true =>
          simp only [↓reduceIte, evalWindowFramePlan, List.isEmpty_nil]
          exact (evalFramedWindow_unbounded_dropOrder_eq_windowAgg hlaws rows partCols orderCols winFn hins .rows winAlias).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalWindowFramePlan]
          cases hord : orderCols.isEmpty with
          | true =>
            have hnil : orderCols = [] := List.isEmpty_iff.mp hord
            subst hnil
            simp only [↓reduceIte]
            exact (evalFramedWindow_unbounded_eq_windowAgg rows partCols winFn .rows winAlias).symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold evalFramedWindow
            simp only [hord, Bool.false_eq_true, ↓reduceIte]
            rw [← wftMap_zipIdx_eq_map rows]
            apply List.map_congr_left
            intro p _
            rcases p with ⟨r, pos⟩
            dsimp only
            rw [wftSlice_unbounded, wftSortBy_map_fst,
              wftMap_fst_filter_zipIdx rows (fun r' => partCols.map r' == partCols.map r)]
      all_goals rfl
    | range =>
      cases s <;> cases e <;> simp only [simplifyWindowFrame]
      case currentRow.currentRow =>
        cases hu : orderKeyUnique with
        | false => simp [evalWindowFramePlan]
        | true =>
          simp only [↓reduceIte]
          rw [← evalFramedWindow_currentRow_eq_directScalar rows partCols orderCols winFn winAlias]
          exact (evalFramedWindow_range_eq_rows_of_unique rows partCols orderCols winFn .currentRow .currentRow winAlias (hUniq hu)).symm
      case unboundedPreceding.unboundedFollowing =>
        cases hins : isOrderInsensitiveWinFn winFn with
        | true =>
          simp only [↓reduceIte, evalWindowFramePlan, List.isEmpty_nil]
          exact (evalFramedWindow_unbounded_dropOrder_eq_windowAgg hlaws rows partCols orderCols winFn hins .range winAlias).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalWindowFramePlan]
          cases hord : orderCols.isEmpty with
          | true =>
            have hnil : orderCols = [] := List.isEmpty_iff.mp hord
            subst hnil
            simp only [↓reduceIte]
            exact (evalFramedWindow_unbounded_eq_windowAgg rows partCols winFn .range winAlias).symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            unfold evalFramedWindow
            simp only [hord, Bool.false_eq_true, ↓reduceIte]
            rw [← wftMap_zipIdx_eq_map rows]
            apply List.map_congr_left
            intro p _
            rcases p with ⟨r, pos⟩
            dsimp only
            rw [wftSlice_unbounded, wftSortBy_map_fst,
              wftMap_fst_filter_zipIdx rows (fun r' => partCols.map r' == partCols.map r)]
      all_goals
        cases hu : orderKeyUnique with
        | false => simp [evalWindowFramePlan]
        | true =>
          simp only [↓reduceIte, evalWindowFramePlan]
          exact (evalFramedWindow_range_eq_rows_of_unique rows partCols orderCols winFn _ _ winAlias (hUniq hu)).symm

end WinFrameSound

end CypherLean.Sql
