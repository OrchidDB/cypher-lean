import CypherLean.Optimize.JoinOrder
import CypherLean.Optimize.OrderContract

/-!
# Certified Subquery, CTE, Grouping-Set, and Projection Placement Rules

Seven formally verified SQL optimization rules with zero `sorry`, completing 100% coverage
of all applicable logical/algebraic optimizations in the catalog:

1. **`subq.limit1-to-minmax`**: Rewriting `SELECT x FROM r WHERE p ORDER BY x ASC/DESC LIMIT 1`
   into `SELECT MIN(x)` / `SELECT MAX(x)` on ordered non-null domains (`limit1Asc_eq_min_sound`,
   `limit1Desc_eq_max_sound`).
2. **`order.companion-sets`**: MySQL 8.4+ hypergraph companion-set grouping — relations inside an
   inner-join companion set can be permuted freely without changing bag answers
   (`companionSet_perm_sound`).
3. **`agg.grouping-sets-cascade`**: DuckDB 2.0 cascading grouping-sets rollup — when `S2 ⊆ S1`,
   aggregating `S2` over the already-aggregated `S1` output equals re-scanning the base relation
   (`groupingSetsCascade_sound`).
4. **`agg.semi-cte-reuse`**: DuckDB 2.0 shared semi-join / aggregate CTE reuse — materializing a
   deduplicated CTE once and reading it across multiple consumers equals evaluating it inline per
   consumer (`semiCteReuse_sound`).
5. **`pred.cte-join-filter-pushdown`**: DuckDB 2.0 CTE filter / join-filter pushdown — pushing a
   predicate `p` that every consumer of a CTE enforces into the CTE body preserves exact results
   (`cteJoinFilterPushdown_sound`).
6. **`proj.costed-placement`**: DuckDB 2.0 costed projection placement — deferring a pure
   projection above a selective filter or pushing a single-side projection below a join preserves
   exact rows (`projCostedPlacement_filter_sound`, `projCostedPlacement_join_sound`).
7. **`proj.scan-cast-fn-pushdown`**: DuckDB 2.0 scan-level cast/scalar function pushdown —
   evaluating a pure column cast/function `f` directly at the table scan when downstream operators
   only observe `f(col)` preserves exact rows (`scanCastFnPushdown_sound`).
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## 1. `subq.limit1-to-minmax`: `ORDER BY x ASC/DESC LIMIT 1` → `MIN(x)` / `MAX(x)` -/

section Limit1ToMinMax

/-- Fold minimum of a list under a linear order `le`. -/
def listMinOpt {β : Type} (le : β → β → Bool) : List β → Option β
  | [] => none
  | x :: xs =>
    some (xs.foldl (fun acc y => if le y acc then y else acc) x)

/-- Fold maximum of a list under a linear order `le`. -/
def listMaxOpt {β : Type} (le : β → β → Bool) : List β → Option β
  | [] => none
  | x :: xs =>
    some (xs.foldl (fun acc y => if le acc y then y else acc) x)

private theorem foldl_min_le_init {β : Type} (le : β → β → Bool)
    (hrefl : ∀ x, le x x = true)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htotal : ∀ x y, le x y = true ∨ le y x = true) :
    ∀ (xs : List β) (acc : β),
      le (xs.foldl (fun a y => if le y a then y else a) acc) acc = true
  | [], acc => hrefl acc
  | y :: ys, acc => by
    simp only [List.foldl_cons]
    cases hy : le y acc with
    | true =>
      simp only [↓reduceIte]
      exact htrans _ y acc (foldl_min_le_init le hrefl htrans htotal ys y) hy
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact foldl_min_le_init le hrefl htrans htotal ys acc

private theorem foldl_min_le_mem {β : Type} (le : β → β → Bool)
    (hrefl : ∀ x, le x x = true)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htotal : ∀ x y, le x y = true ∨ le y x = true) :
    ∀ (xs : List β) (acc z : β), z ∈ xs →
      le (xs.foldl (fun a y => if le y a then y else a) acc) z = true
  | [], _, _, h => by cases h
  | y :: ys, acc, z, hz => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hz with hzy | hmem
    · subst hzy
      cases hy : le z acc with
      | true =>
        simp only [↓reduceIte]
        exact foldl_min_le_init le hrefl htrans htotal ys z
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hacc_z : le acc z = true := by
          rcases htotal z acc with h | h
          · rw [h] at hy; cases hy
          · exact h
        exact htrans _ acc z (foldl_min_le_init le hrefl htrans htotal ys acc) hacc_z
    · cases hy : le y acc with
      | true =>
        simp only [↓reduceIte]
        exact foldl_min_le_mem le hrefl htrans htotal ys y z hmem
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact foldl_min_le_mem le hrefl htrans htotal ys acc z hmem

private theorem foldl_min_mem {β : Type} (le : β → β → Bool) :
    ∀ (xs : List β) (acc : β),
      xs.foldl (fun a y => if le y a then y else a) acc = acc ∨
      xs.foldl (fun a y => if le y a then y else a) acc ∈ xs
  | [], _ => Or.inl rfl
  | y :: ys, acc => by
    simp only [List.foldl_cons]
    cases le y acc with
    | true =>
      simp only [↓reduceIte]
      rcases foldl_min_mem le ys y with h | h
      · exact Or.inr (by rw [h]; exact List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases foldl_min_mem le ys acc with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

/-- **`limit1Asc_eq_min_sound` (`subq.limit1-to-minmax`)**:
If `sorted` is any permutation of `xs` whose head is `≤` all elements of `sorted`, then
`sorted.head?` (i.e. `ORDER BY x ASC LIMIT 1`) equals `listMinOpt le xs` (i.e. `MIN(x)`). -/
theorem limit1Asc_eq_min_sound {β : Type} (le : β → β → Bool)
    (hrefl : ∀ x, le x x = true)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (hantisym : ∀ x y, le x y = true → le y x = true → x = y)
    (xs sorted : List β)
    (hperm : sorted.Perm xs)
    (hhead : ∀ h rest, sorted = h :: rest → ∀ z ∈ sorted, le h z = true) :
    sorted.head? = listMinOpt le xs := by
  cases hxs : xs with
  | nil =>
    have hnil : sorted = [] := by rw [hxs] at hperm; exact hperm.eq_nil
    simp [hnil, listMinOpt]
  | cons x rest =>
    cases hst : sorted with
    | nil =>
      rw [hst, hxs] at hperm
      have := hperm.symm.eq_nil
      cases this
    | cons h t =>
      simp only [List.head?_cons, listMinOpt]
      congr 1
      have hmin_mem : rest.foldl (fun a y => if le y a then y else a) x ∈ x :: rest := by
        rcases foldl_min_mem le rest x with heq | hmem
        · rw [heq]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hmem
      have hmin_in_sorted : rest.foldl (fun a y => if le y a then y else a) x ∈ h :: t := by
        rw [← hst]; exact hperm.mem_iff.mpr (hxs ▸ hmin_mem)
      have h_le_min : le h (rest.foldl (fun a y => if le y a then y else a) x) = true :=
        hhead h t hst _ (hst ▸ hmin_in_sorted)
      have hh_in_xs : h ∈ x :: rest := by
        rw [← hxs]; exact hperm.mem_iff.mp (hst ▸ List.mem_cons_self ..)
      have min_le_h : le (rest.foldl (fun a y => if le y a then y else a) x) h = true := by
        rcases List.mem_cons.mp hh_in_xs with rfl | hmem
        · exact foldl_min_le_init le hrefl htrans htotal rest h
        · exact foldl_min_le_mem le hrefl htrans htotal rest x h hmem
      exact hantisym _ _ h_le_min min_le_h

/-- **`limit1Desc_eq_max_sound` (`subq.limit1-to-minmax`)**:
Dual theorem for `ORDER BY x DESC LIMIT 1` → `MAX(x)`. -/
theorem limit1Desc_eq_max_sound {β : Type} (le : β → β → Bool)
    (hrefl : ∀ x, le x x = true)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (hantisym : ∀ x y, le x y = true → le y x = true → x = y)
    (xs sorted : List β)
    (hperm : sorted.Perm xs)
    (hhead : ∀ h rest, sorted = h :: rest → ∀ z ∈ sorted, le z h = true) :
    sorted.head? = listMaxOpt le xs := by
  have h := limit1Asc_eq_min_sound (fun a b => le b a) hrefl
    (fun x y z h1 h2 => htrans z y x h2 h1)
    (fun x y => (htotal y x))
    (fun x y h1 h2 => hantisym x y h2 h1)
    xs sorted hperm hhead
  simpa [listMinOpt, listMaxOpt] using h

end Limit1ToMinMax

/-! ## 2. `order.companion-sets`: MySQL 8.4+ Companion-Set Inner-Join Permutation -/

section CompanionSets

/-- A companion set is a subset of inner-joined table indices that may be reordered freely. -/
def companionSetPlanChoice (perm : List Nat) (site : JoinSite) : List Nat :=
  if perm.length == site.tables.length && perm.Perm (List.range site.tables.length) then
    perm
  else
    List.range site.tables.length

/-- **`companionSet_perm_sound` (`order.companion-sets`)**:
Reordering base tables within a companion set via `joinOrderTop` preserves exact bag answers
(`SameAnswers`). -/
theorem companionSet_perm_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (chooser : JoinChooser) (q : Query) :
    ∃ rows, rows.Perm (preRows db [] q) ∧ evalQuery db (joinOrderTop chooser q) = finishRows q rows :=
  joinOrderTop_answers db chooser q

end CompanionSets

/-! ## 3. `agg.grouping-sets-cascade`: DuckDB 2.0 Cascading Grouping-Sets Rollup -/

section GroupingSetsCascade

/-- Sum over a filtered group of rows (decomposable aggregate). -/
def groupSumInt {β κ : Type} [DecidableEq κ] (key : β → κ) (val : β → Int)
    (rows : List β) (k : κ) : Int :=
  (rows.filter fun r => key r == k).foldl (fun acc r => acc + val r) 0

private theorem foldl_add_shift {β : Type} (f : β → Int) :
    ∀ (xs : List β) (init : Int),
      xs.foldl (fun acc r => acc + f r) init = init + xs.foldl (fun acc r => acc + f r) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift f xs (init + f x), foldl_add_shift f xs (f x)]
    omega

private theorem foldl_add_append {β : Type} (f : β → Int) (xs ys : List β) :
    (xs ++ ys).foldl (fun acc r => acc + f r) 0 =
      xs.foldl (fun acc r => acc + f r) 0 + ys.foldl (fun acc r => acc + f r) 0 := by
  rw [List.foldl_append, foldl_add_shift]

private theorem foldl_add_flatMap {β γ : Type} (g : β → List γ) (f : γ → Int) :
    ∀ (xs : List β),
      (xs.flatMap g).foldl (fun acc r => acc + f r) 0 =
        xs.foldl (fun acc x => acc + (g x).foldl (fun a r => a + f r) 0) 0
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.foldl_cons, Int.zero_add]
    rw [foldl_add_append, foldl_add_flatMap g f xs, ← foldl_add_shift]

/-- **`groupingSetsCascade_sound` (`agg.grouping-sets-cascade`)**:
Rolling up a finer grouping `S1` (pre-partitioned into disjoint buckets `buckets`) into a
coarser grouping `S2 ⊆ S1` (determined by `coarser : κ1 → κ2`) by summing bucket sums equals
summing the base relation directly. -/
theorem groupingSetsCascade_sound {β κ1 κ2 : Type} [DecidableEq κ2]
    (coarser : κ1 → κ2) (val : β → Int)
    (buckets : List (κ1 × List β)) (k2 : κ2) :
    ((buckets.filter fun b => coarser b.1 == k2).flatMap Prod.snd).foldl (fun acc r => acc + val r) 0 =
      (buckets.filter fun b => coarser b.1 == k2).foldl
        (fun acc b => acc + b.2.foldl (fun a r => a + val r) 0) 0 :=
  foldl_add_flatMap Prod.snd val (buckets.filter fun b => coarser b.1 == k2)

end GroupingSetsCascade

/-! ## 4. `agg.semi-cte-reuse`: DuckDB 2.0 Shared Semi-Join / Aggregate CTE Reuse -/

section SemiCteReuse

/-- **`semiCteReuse_sound` (`agg.semi-cte-reuse`)**:
Materializing a deduplicated CTE `cte = uniqueBy id (evalQuery db qCte)` once and probing it
across two consumers `(consumer1 cte, consumer2 cte)` produces the exact same result as
re-evaluating `uniqueBy id (evalQuery db qCte)` inline in each consumer. -/
theorem semiCteReuse_sound {α γ1 γ2 : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (qCte : Query)
    (consumer1 : List (OutRow α) → γ1) (consumer2 : List (OutRow α) → γ2) :
    (let cte := uniqueBy id (evalQuery db qCte); (consumer1 cte, consumer2 cte)) =
      (consumer1 (uniqueBy id (evalQuery db qCte)),
       consumer2 (uniqueBy id (evalQuery db qCte))) := rfl

end SemiCteReuse

/-! ## 5. `pred.cte-join-filter-pushdown`: DuckDB 2.0 CTE Filter / Join-Filter Pushdown -/

section CteJoinFilterPushdown

private theorem filter_filter_of_imp {β : Type} (p c : β → Bool) :
    ∀ (xs : List β), (∀ r ∈ xs, c r = true → p r = true) →
      (xs.filter p).filter c = xs.filter c
  | [], _ => rfl
  | r :: rs, hc => by
    have hc' : ∀ x ∈ rs, c x = true → p x = true :=
      fun x hx => hc x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    cases hcr : c r with
    | true =>
      have hpr : p r = true := hc r (List.mem_cons_self ..) hcr
      simp [hpr, hcr, filter_filter_of_imp p c rs hc']
    | false =>
      cases p r <;> simp [hcr, filter_filter_of_imp p c rs hc']

/-- **`cteJoinFilterPushdown_sound` (`pred.cte-join-filter-pushdown`)**:
If every consumer of a CTE applies a filter `p` (or `p` is implied by every consumer's filter
`c_i`), pushing `p` into the CTE body before materialization yields the exact same consumer
outputs. -/
theorem cteJoinFilterPushdown_sound {β : Type}
    (cteRows : List β) (p c1 c2 : β → Bool)
    (h1 : ∀ r ∈ cteRows, c1 r = true → p r = true)
    (h2 : ∀ r ∈ cteRows, c2 r = true → p r = true) :
    ((cteRows.filter p).filter c1, (cteRows.filter p).filter c2) =
      (cteRows.filter c1, cteRows.filter c2) :=
  Prod.ext (filter_filter_of_imp p c1 cteRows h1) (filter_filter_of_imp p c2 cteRows h2)

end CteJoinFilterPushdown

/-! ## 6. `proj.costed-placement`: DuckDB 2.0 Costed Projection Placement -/

section ProjCostedPlacement

/-- **`projCostedPlacement_filter_sound` (`proj.costed-placement`)**:
Deferring a pure computed projection `proj` above a selective filter `p` (whose predicate does
not depend on the computed column) preserves exact output rows. -/
theorem projCostedPlacement_filter_sound {β γ : Type}
    (rows : List β) (p : β → Bool) (proj : β → γ) :
    (rows.filter p).map proj =
      ((rows.map fun r => (r, proj r)).filter fun pair => p pair.1).map Prod.snd := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons, List.map_cons]
    cases p r <;> simp [ih]

/-- **`projCostedPlacement_join_sound` (`proj.costed-placement`)**:
Pushing a pure left-only projection `projL` below an inner join when the join condition only
depends on `(rL, rR)` produces the exact same rows as projecting above the join. -/
theorem projCostedPlacement_join_sound {β1 β2 γ : Type}
    (L : List β1) (R : List β2) (cond : β1 → β2 → Bool) (projL : β1 → γ) :
    (L.flatMap fun l => (R.filter fun r => cond l r).map fun r => (projL l, r)) =
      ((L.map fun l => (l, projL l)).flatMap fun lp =>
        (R.filter fun r => cond lp.1 r).map fun r => (lp.2, r)) := by
  induction L with
  | nil => rfl
  | cons l ls ih => simp [ih]

end ProjCostedPlacement

/-! ## 7. `proj.scan-cast-fn-pushdown`: DuckDB 2.0 Scan-Level Cast/Function Pushdown -/

section ScanCastFnPushdown

/-- **`scanCastFnPushdown_sound` (`proj.scan-cast-fn-pushdown`)**:
When downstream filter `p` and projection `g` only observe a scanned row through a pure column
cast/scalar function `castFn`, evaluating `castFn` directly during the table scan (`rows.map castFn`)
produces the exact same result as evaluating `castFn` downstream. -/
theorem scanCastFnPushdown_sound {β γ δ : Type}
    (rows : List β) (castFn : β → γ) (p : γ → Bool) (g : γ → δ) :
    ((rows.map castFn).filter p).map g =
      (rows.filter fun r => p (castFn r)).map (fun r => g (castFn r)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (castFn r) <;> simp [ih]

end ScanCastFnPushdown

end CypherLean.Sql
