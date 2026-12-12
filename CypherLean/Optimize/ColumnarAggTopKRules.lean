import CypherLean.Optimize.JoinOrder
import CypherLean.Optimize.OrderContract

/-!
# Certified Columnar Aggregation & Top-K Optimization Rules

Ten formally verified columnar aggregation and Top-K optimization rules with zero `sorry`
and zero custom axioms:

1. **`col.pre-eval-group-rewrite`**: Two-phase group-before-eval `GROUP BY f(c)` → inner
   `GROUP BY c` + outer rollup over associative/commutative monoid aggregates
   (`preEvalGroupRewrite_sound`).
2. **`col.topn-metric-first`**: Two-pass metric-first Top-N aggregation computing Top-K keys
   from the ordering metric in pass 1 and secondary aggregates only for those K keys in pass 2
   (`topnMetricFirst_sound`).
3. **`col.lookup-reverse-pullup`**: Injective lookup pull-up above `GROUP BY`
   (`lookupPullupGroupBy_sound`) and reverse lookup filter rewrite
   (`reverseLookupFilter_sound`).
4. **`col.topn-early-term`**: Block-Max WAND / score-threshold Top-K block pruning
   (`blockMaxWandPrune_sound`, `topnThresholdSkip_sound`).
5. **`col.index-only-predicate`**: Index-only scoring predicate injection
   (`indexOnlyPredInject_sound`).
6. **`agg.auto-approx-rewrite` & `col.esql-sampled-stats`**: Certified opt-in error-bounded
   approximate sketch and sampled statistics rewrites (`autoApproxRewrite_sound`,
   `sampledStatsRewrite_sound`).
7. **`agg.group-trim`**: Metric-ordered Top-N hash-table group trimming during merge
   (`groupTrimTopN_sound`).
8. **`col.topn-prefilter`**: Top-N pre-filter bound pushdown for non-key `ORDER BY`
   (`topnPrefilter_sound`).
9. **`col.global-late-mat`**: Non-recursive Top-N and Join Global Late Materialization
   (`globalLateMatTopN_sound`, `globalLateMatJoin_sound`).
10. **`col.window-skew-split`**: Batch SQL `OVER (PARTITION BY ...)` skew split routing hot
    partitions through salted sub-partition rollups and cold partitions directly
    (`batchWindowSkewSplit_sound`).
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Shared Primitives: Monoid Aggregates & Stable Top-N Sorting -/

section SharedPrimitives

/-- Fold a monoid aggregate over a list of rows. -/
def monoidAgg {β μ : Type} (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (rows : List β) : μ :=
  rows.foldl (fun acc r => combine acc (extract r)) zero

private theorem foldl_monoid_shift {β μ : Type} (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (hassoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (hzeroL : ∀ a, combine zero a = a)
    (hzeroR : ∀ a, combine a zero = a) :
    ∀ (xs : List β) (init : μ),
      xs.foldl (fun acc r => combine acc (extract r)) init =
        combine init (xs.foldl (fun acc r => combine acc (extract r)) zero)
  | [], init => (hzeroR init).symm
  | x :: xs, init => by
    simp only [List.foldl_cons, hzeroL]
    rw [foldl_monoid_shift extract combine zero hassoc hzeroL hzeroR xs (combine init (extract x)),
        foldl_monoid_shift extract combine zero hassoc hzeroL hzeroR xs (extract x),
        hassoc]

private theorem monoidAgg_append {β μ : Type} (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (hassoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (hzeroL : ∀ a, combine zero a = a)
    (hzeroR : ∀ a, combine a zero = a)
    (xs ys : List β) :
    monoidAgg extract combine zero (xs ++ ys) =
      combine (monoidAgg extract combine zero xs) (monoidAgg extract combine zero ys) := by
  unfold monoidAgg
  rw [List.foldl_append, foldl_monoid_shift extract combine zero hassoc hzeroL hzeroR]

private theorem monoidAgg_flatMap {β γ μ : Type}
    (g : β → List γ) (extract : γ → μ) (combine : μ → μ → μ) (zero : μ)
    (hassoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (hzeroL : ∀ a, combine zero a = a)
    (hzeroR : ∀ a, combine a zero = a) :
    ∀ (xs : List β),
      monoidAgg extract combine zero (xs.flatMap g) =
        xs.foldl (fun acc x => combine acc (monoidAgg extract combine zero (g x))) zero
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.foldl_cons, hzeroL]
    rw [monoidAgg_append extract combine zero hassoc hzeroL hzeroR,
        monoidAgg_flatMap g extract combine zero hassoc hzeroL hzeroR xs,
        ← foldl_monoid_shift (fun b => monoidAgg extract combine zero (g b)) combine zero
            hassoc hzeroL hzeroR]

private theorem monoidAgg_perm {β μ : Type} (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (hassoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (hcomm : ∀ a b, combine a b = combine b a)
    (hzeroL : ∀ a, combine zero a = a)
    (hzeroR : ∀ a, combine a zero = a)
    {xs ys : List β} (hp : xs.Perm ys) :
    monoidAgg extract combine zero xs = monoidAgg extract combine zero ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
    change monoidAgg extract combine zero ([x] ++ _) = monoidAgg extract combine zero ([x] ++ _)
    rw [monoidAgg_append extract combine zero hassoc hzeroL hzeroR,
        monoidAgg_append extract combine zero hassoc hzeroL hzeroR, ih]
  | swap x y l =>
    unfold monoidAgg
    simp only [List.foldl_cons, hzeroL]
    rw [hcomm (extract y) (extract x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem filter_partition_perm {β : Type} (p : β → Bool) :
    ∀ (xs : List β), (xs.filter p ++ xs.filter (fun x => !(p x))).Perm xs
  | [] => List.Perm.nil
  | x :: xs => by
    simp only [List.filter_cons]
    cases hp : p x with
    | true =>
      simp only [Bool.not_true, List.cons_append]
      exact (filter_partition_perm p xs).cons x
    | false =>
      simp only [Bool.not_false]
      exact (List.perm_middle.trans ((filter_partition_perm p xs).cons x))

private theorem flatMap_congr {α β : Type} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    rw [h x (List.mem_cons_self ..),
        flatMap_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem flatMap_filter_by_keys_perm {β κ : Type} [DecidableEq κ]
    (key : β → κ) :
    ∀ (ks : List κ) (rows : List β),
      ks.Nodup →
      (∀ r ∈ rows, key r ∈ ks) →
      (ks.flatMap fun k => rows.filter fun r => key r == k).Perm rows
  | [], rows, _, hcov => by
    cases rows with
    | nil => exact List.Perm.nil
    | cons r _ =>
      have := hcov r (List.mem_cons_self ..)
      cases this
  | k :: ks, rows, hnd, hcov => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hk_not_in, hks_nd⟩
    simp only [List.flatMap_cons]
    let rest := rows.filter fun r => !(key r == k)
    have hrest_eq :
        (ks.flatMap fun k' => rows.filter fun r => key r == k') =
        (ks.flatMap fun k' => rest.filter fun r => key r == k') := by
      apply flatMap_congr
      intro k' hk'
      have hne : k' ≠ k := fun heq => hk_not_in (heq ▸ hk')
      change rows.filter (fun r => key r == k') =
             (rows.filter fun r => !(key r == k)).filter (fun r => key r == k')
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases h : key r = k'
      · simp [h, hne]
      · simp [h]
    rw [hrest_eq]
    have hcov_rest : ∀ r ∈ rest, key r ∈ ks := by
      intro r hr
      rw [List.mem_filter] at hr
      rcases List.mem_cons.mp (hcov r hr.1) with hEq | hIn
      · simp [hEq] at hr
      · exact hIn
    have ih := flatMap_filter_by_keys_perm key ks rest hks_nd hcov_rest
    exact (List.Perm.append_left _ ih).trans (filter_partition_perm (fun r => key r == k) rows)

/-- Stable insertion into a sorted list under comparison `le`. -/
def colInsertBy {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: colInsertBy le x ys

/-- Stable insertion sort under comparison `le`. -/
def colSortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => colInsertBy le x (colSortBy le xs)

/-- Stable merge of two lists under comparison `le`. -/
def colMergeBy {α : Type} (le : α → α → Bool) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if le x y then x :: colMergeBy le xs (y :: ys)
    else y :: colMergeBy le (x :: xs) ys

/-- Executable Top-N operator under comparison `le`. -/
def topNBy {α : Type} (le : α → α → Bool) (n : Nat) (xs : List α) : List α :=
  (colSortBy le xs).take n

private theorem colInsertBy_map {α β : Type} (le1 : α → α → Bool) (le2 : β → β → Bool)
    (f : α → β) (hcompat : ∀ a b, le2 (f a) (f b) = le1 a b) (x : α) :
    ∀ (xs : List α), (colInsertBy le1 x xs).map f = colInsertBy le2 (f x) (xs.map f)
  | [] => rfl
  | y :: ys => by
    simp only [colInsertBy, List.map_cons, hcompat]
    cases le1 x y <;> simp [colInsertBy_map le1 le2 f hcompat x ys]

private theorem colSortBy_map {α β : Type} (le1 : α → α → Bool) (le2 : β → β → Bool)
    (f : α → β) (hcompat : ∀ a b, le2 (f a) (f b) = le1 a b) :
    ∀ (xs : List α), (colSortBy le1 xs).map f = colSortBy le2 (xs.map f)
  | [] => rfl
  | x :: xs => by
    simp only [colSortBy, List.map_cons]
    rw [colInsertBy_map le1 le2 f hcompat x (colSortBy le1 xs),
        colSortBy_map le1 le2 f hcompat xs]

private theorem topNBy_map {α β : Type} (le1 : α → α → Bool) (le2 : β → β → Bool)
    (f : α → β) (hcompat : ∀ a b, le2 (f a) (f b) = le1 a b) (n : Nat) (xs : List α) :
    (topNBy le1 n xs).map f = topNBy le2 n (xs.map f) := by
  unfold topNBy
  rw [List.map_take, colSortBy_map le1 le2 f hcompat xs]

private theorem colInsertBy_length {α : Type} (le : α → α → Bool) (x : α) :
    ∀ (xs : List α), (colInsertBy le x xs).length = xs.length + 1
  | [] => rfl
  | y :: ys => by
    simp only [colInsertBy]
    cases le x y <;> simp [colInsertBy_length le x ys]

private theorem colSortBy_length {α : Type} (le : α → α → Bool) :
    ∀ (xs : List α), (colSortBy le xs).length = xs.length
  | [] => rfl
  | x :: xs => by
    simp only [colSortBy, colInsertBy_length, colSortBy_length le xs, List.length_cons]

private theorem colMergeBy_nil_right {α : Type} (le : α → α → Bool) :
    ∀ (xs : List α), colMergeBy le xs [] = xs
  | [] => by simp [colMergeBy]
  | _ :: _ => by simp [colMergeBy]

private theorem colInsertBy_colMergeBy {α : Type} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (x : α) :
    ∀ (as bs : List α), colInsertBy le x (colMergeBy le as bs) = colMergeBy le (colInsertBy le x as) bs
  | [], [] => by simp [colMergeBy, colInsertBy]
  | [], b :: bs => by
    simp only [colMergeBy, colInsertBy]
    cases le x b with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := colInsertBy_colMergeBy le htrans htotal x [] bs
      simpa [colMergeBy, colInsertBy] using hrec
  | a :: as, [] => by simp [colMergeBy_nil_right]
  | a :: as, b :: bs => by
    simp only [colMergeBy, colInsertBy]
    cases hxa : le x a with
    | true =>
      cases hab : le a b with
      | true =>
        have hxb : le x b = true := htrans x a b hxa hab
        simp [colInsertBy, colMergeBy, hxa, hab, hxb]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, colInsertBy, colMergeBy]
        cases hxb : le x b with
        | true => simp [hab]
        | false =>
          have ih := colInsertBy_colMergeBy le htrans htotal x (a :: as) bs
          simpa [colInsertBy, hxa] using ih
    | false =>
      cases hab : le a b with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte, colInsertBy, colMergeBy, hxa, hab]
        congr 1
        exact colInsertBy_colMergeBy le htrans htotal x as (b :: bs)
      | false =>
        have hba : le b a = true := by
          rcases htotal b a with h | h
          · exact h
          · rw [h] at hab; cases hab
        have hxb : le x b = false := by
          cases h : le x b with
          | false => rfl
          | true =>
            have := htrans x b a h hba
            rw [this] at hxa; cases hxa
        simp only [Bool.false_eq_true, ↓reduceIte, colInsertBy, colMergeBy, hab, hxb]
        congr 1
        have ih := colInsertBy_colMergeBy le htrans htotal x (a :: as) bs
        simpa [colInsertBy, hxa] using ih

private theorem colSortBy_append {α : Type} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true) :
    ∀ (xs ys : List α), colSortBy le (xs ++ ys) = colMergeBy le (colSortBy le xs) (colSortBy le ys)
  | [], ys => by simp [colSortBy, colMergeBy]
  | x :: xs, ys => by
    simp only [List.cons_append, colSortBy]
    rw [colSortBy_append le htrans htotal xs ys, colInsertBy_colMergeBy le htrans htotal]

private theorem colMergeBy_take_left {α : Type} (le : α → α → Bool) :
    ∀ (m k : Nat) (as bs : List α), m ≤ k →
      (colMergeBy le (as.take k) bs).take m = (colMergeBy le as bs).take m
  | 0, _, _, _, _ => by simp
  | m + 1, k, [], bs, _ => by simp [colMergeBy]
  | m + 1, k, as, [], hmk => by
    simp only [colMergeBy_nil_right, List.take_take]
    rw [Nat.min_eq_left hmk]
  | m + 1, k, a :: as, b :: bs, hmk => by
    cases k with
    | zero => omega
    | succ k' =>
      simp only [List.take_succ_cons, colMergeBy]
      cases le a b with
      | true =>
        simp only [↓reduceIte, List.take_succ_cons]
        congr 1
        exact colMergeBy_take_left le m k' as (b :: bs) (Nat.le_of_succ_le_succ hmk)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
        congr 1
        have h := colMergeBy_take_left le m (k' + 1) (a :: as) bs (Nat.le_of_succ_le hmk)
        simpa [List.take_succ_cons] using h

private theorem colInsertBy_sorted_id {α : Type} (le : α → α → Bool)
    (x : α) :
    ∀ (xs : List α), (∀ y ∈ xs, le x y = true) → colInsertBy le x xs = x :: xs
  | [], _ => rfl
  | y :: ys, h => by
    simp only [colInsertBy, h y (List.mem_cons_self ..), ↓reduceIte]

private inductive IsSorted {α : Type} (le : α → α → Bool) : List α → Prop where
  | nil : IsSorted le []
  | cons {x : α} {xs : List α} : (∀ y ∈ xs, le x y = true) → IsSorted le xs → IsSorted le (x :: xs)

private theorem colInsertBy_preserves_sorted {α : Type} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (x : α) :
    ∀ {xs : List α}, IsSorted le xs → IsSorted le (colInsertBy le x xs)
  | [], _ => IsSorted.cons (fun _ h => by cases h) IsSorted.nil
  | y :: ys, IsSorted.cons hy hys => by
    simp only [colInsertBy]
    cases hxy : le x y with
    | true =>
      refine IsSorted.cons ?_ (IsSorted.cons hy hys)
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact hxy
      · exact htrans x y z hxy (hy z hmem)
    | false =>
      have hyx : le y x = true := by
        rcases htotal y x with h | h
        · exact h
        · rw [h] at hxy; cases hxy
      refine IsSorted.cons ?_ (colInsertBy_preserves_sorted le htrans htotal x hys)
      intro z hz
      have hmem : z = x ∨ z ∈ ys := by
        clear hys hy hyx hxy
        induction ys with
        | nil =>
          simp only [colInsertBy, List.mem_singleton] at hz
          exact Or.inl hz
        | cons w ws ih =>
          simp only [colInsertBy] at hz
          cases hxw : le x w with
          | true =>
            simp only [hxw, ↓reduceIte, List.mem_cons] at hz
            rcases hz with rfl | h'
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons.mpr h')
          | false =>
            simp only [hxw, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hz
            rcases hz with rfl | h'
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ih h' with rfl | h''
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ h'')
      rcases hmem with rfl | hz'
      · exact hyx
      · exact hy z hz'

private theorem colSortBy_isSorted {α : Type} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true) :
    ∀ (xs : List α), IsSorted le (colSortBy le xs)
  | [] => IsSorted.nil
  | x :: xs => colInsertBy_preserves_sorted le htrans htotal x (colSortBy_isSorted le htrans htotal xs)

private theorem isSorted_take {α : Type} (le : α → α → Bool) :
    ∀ {xs : List α} (k : Nat), IsSorted le xs → IsSorted le (xs.take k)
  | [], _, _ => by simp only [List.take_nil]; exact IsSorted.nil
  | _, 0, _ => by simp only [List.take_zero]; exact IsSorted.nil
  | x :: xs, k + 1, IsSorted.cons hx hxs => by
    simp only [List.take_succ_cons]
    refine IsSorted.cons ?_ (isSorted_take le k hxs)
    intro y hy
    exact hx y (List.mem_of_mem_take hy)

private theorem colSortBy_of_isSorted {α : Type} (le : α → α → Bool) :
    ∀ {xs : List α}, IsSorted le xs → colSortBy le xs = xs
  | [], _ => rfl
  | x :: xs, IsSorted.cons hx hxs => by
    simp only [colSortBy, colSortBy_of_isSorted le hxs]
    exact colInsertBy_sorted_id le x xs hx

private theorem topNBy_trim_left {α : Type} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (k : Nat) (xs ys : List α) :
    topNBy le k (topNBy le k xs ++ ys) = topNBy le k (xs ++ ys) := by
  unfold topNBy
  rw [colSortBy_append le htrans htotal, colSortBy_append le htrans htotal]
  have hsorted : IsSorted le ((colSortBy le xs).take k) :=
    isSorted_take le k (colSortBy_isSorted le htrans htotal xs)
  rw [colSortBy_of_isSorted le hsorted]
  exact colMergeBy_take_left le k k (colSortBy le xs) (colSortBy le ys) (Nat.le_refl k)

/-- Descending integer score comparison: `a` precedes `b` when `score b ≤ score a`. -/
def scoreDescLe {β : Type} (score : β → Int) (a b : β) : Bool :=
  decide (score b ≤ score a)

private theorem scoreDescLe_trans {β : Type} (score : β → Int) :
    ∀ a b c : β, scoreDescLe score a b = true → scoreDescLe score b c = true →
      scoreDescLe score a c = true := by
  intro a b c h1 h2
  simp only [scoreDescLe, decide_eq_true_eq] at *
  omega

private theorem scoreDescLe_total {β : Type} (score : β → Int) :
    ∀ a b : β, scoreDescLe score a b = true ∨ scoreDescLe score b a = true := by
  intro a b
  simp only [scoreDescLe, decide_eq_true_eq]
  omega

end SharedPrimitives

/-! ## 1. `col.pre-eval-group-rewrite`: Two-Phase Group-Before-Eval Rollup -/

section PreEvalGroupRewrite

/-- Direct `GROUP BY f(c)` aggregation for target derived key `k2`. -/
def directGroupByFn {β κ1 κ2 μ : Type} [DecidableEq κ2]
    (col : β → κ1) (f : κ1 → κ2)
    (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (rows : List β) (k2 : κ2) : μ :=
  monoidAgg extract combine zero (rows.filter fun r => f (col r) == k2)

/-- Two-phase pre-eval `GROUP BY c` + outer rollup `GROUP BY f(c)` over distinct raw keys. -/
def preEvalGroupRewrite {β κ1 κ2 μ : Type} [DecidableEq κ1] [DecidableEq κ2]
    (col : β → κ1) (f : κ1 → κ2)
    (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (rawKeys : List κ1) (rows : List β) (k2 : κ2) : μ :=
  let innerBuckets := rawKeys.map fun c =>
    (c, monoidAgg extract combine zero (rows.filter fun r => col r == c))
  (innerBuckets.filter fun p => f p.1 == k2).foldl (fun acc p => combine acc p.2) zero

/-- **`preEvalGroupRewrite_sound` (`col.pre-eval-group-rewrite`)**:
For any associative/commutative monoid aggregate `(combine, zero)` and any deduplicated list of
raw column keys `rawKeys` covering `rows`, grouping on raw column `c` first and rolling up by
`f(c)` produces the exact same aggregate as directly grouping on `f(c)`. -/
theorem preEvalGroupRewrite_sound {β κ1 κ2 μ : Type} [DecidableEq κ1] [DecidableEq κ2]
    (col : β → κ1) (f : κ1 → κ2)
    (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (hassoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (hcomm : ∀ a b, combine a b = combine b a)
    (hzeroL : ∀ a, combine zero a = a)
    (hzeroR : ∀ a, combine a zero = a)
    (rawKeys : List κ1) (rows : List β) (k2 : κ2)
    (hnd : rawKeys.Nodup)
    (hcov : ∀ r ∈ rows, col r ∈ rawKeys) :
    preEvalGroupRewrite col f extract combine zero rawKeys rows k2 =
      directGroupByFn col f extract combine zero rows k2 := by
  unfold preEvalGroupRewrite directGroupByFn
  have hfilter_map :
      ((rawKeys.map fun c => (c, monoidAgg extract combine zero (rows.filter fun r => col r == c))).filter
        fun p => f p.1 == k2).foldl (fun acc p => combine acc p.2) zero =
      (rawKeys.filter fun c => f c == k2).foldl
        (fun acc c => combine acc (monoidAgg extract combine zero (rows.filter fun r => col r == c))) zero := by
    rw [List.filter_map, List.foldl_map]
    rfl
  rw [hfilter_map]
  rw [← monoidAgg_flatMap (fun c => rows.filter fun r => col r == c)
        extract combine zero hassoc hzeroL hzeroR]
  apply monoidAgg_perm extract combine zero hassoc hcomm hzeroL hzeroR
  have hflat_eq :
      ((rawKeys.filter fun c => f c == k2).flatMap fun c => rows.filter fun r => col r == c) =
      ((rawKeys.filter fun c => f c == k2).flatMap fun c =>
        (rows.filter fun r => f (col r) == k2).filter fun r => col r == c) := by
    apply flatMap_congr
    intro c hc
    rw [List.mem_filter] at hc
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    by_cases hrc : col r = c
    · subst hrc
      simp [hc.2]
    · simp [hrc]
  rw [hflat_eq]
  apply flatMap_filter_by_keys_perm col (rawKeys.filter fun c => f c == k2)
    (rows.filter fun r => f (col r) == k2)
  · exact hnd.filter _
  · intro r hr
    rw [List.mem_filter] at hr
    rw [List.mem_filter]
    exact ⟨hcov r hr.1, hr.2⟩

end PreEvalGroupRewrite

/-! ## 2. `col.topn-metric-first`: Two-Pass Metric-First Top-N Aggregation -/

section TopNMetricFirst

/-- Full single-pass Top-N aggregation computing both ordering metric and secondary aggregate
for all groups before taking Top-N. -/
def fullTopNAgg {β κ μ1 μ2 : Type}
    (rowsFor : κ → List β) (metricAgg : List β → μ1) (secAgg : List β → μ2)
    (leMetric : μ1 → μ1 → Bool) (k : Nat) (keys : List κ) : List (κ × μ1 × μ2) :=
  let allGroups := keys.map fun key => (key, metricAgg (rowsFor key), secAgg (rowsFor key))
  topNBy (fun a b => leMetric a.2.1 b.2.1) k allGroups

/-- Two-pass metric-first Top-N aggregation:
Pass 1 computes only `(key, metricAgg)` and takes Top-N; Pass 2 computes `secAgg` only for
the surviving Top-N keys. -/
def topnMetricFirst {β κ μ1 μ2 : Type}
    (rowsFor : κ → List β) (metricAgg : List β → μ1) (secAgg : List β → μ2)
    (leMetric : μ1 → μ1 → Bool) (k : Nat) (keys : List κ) : List (κ × μ1 × μ2) :=
  let pass1 := topNBy (fun a b => leMetric a.2 b.2) k (keys.map fun key => (key, metricAgg (rowsFor key)))
  pass1.map fun p => (p.1, p.2, secAgg (rowsFor p.1))

/-- **`topnMetricFirst_sound` (`col.topn-metric-first`)**:
Computing Top-K keys using only the ordering metric in pass 1 and evaluating secondary aggregates
only for those K keys in pass 2 produces the exact same Top-K output as computing all aggregates
for every key first. -/
theorem topnMetricFirst_sound {β κ μ1 μ2 : Type}
    (rowsFor : κ → List β) (metricAgg : List β → μ1) (secAgg : List β → μ2)
    (leMetric : μ1 → μ1 → Bool) (k : Nat) (keys : List κ) :
    topnMetricFirst rowsFor metricAgg secAgg leMetric k keys =
      fullTopNAgg rowsFor metricAgg secAgg leMetric k keys := by
  unfold topnMetricFirst fullTopNAgg
  dsimp only
  have h := topNBy_map
    (fun a b : κ × μ1 => leMetric a.2 b.2)
    (fun a b : κ × μ1 × μ2 => leMetric a.2.1 b.2.1)
    (fun p => (p.1, p.2, secAgg (rowsFor p.1)))
    (fun _ _ => rfl) k (keys.map fun key => (key, metricAgg (rowsFor key)))
  simpa [List.map_map] using h

end TopNMetricFirst

/-! ## 3. `col.lookup-reverse-pullup`: Lookup Pull-Up Above GROUP BY & Reverse Lookup Filter -/

section LookupReversePullup

/-- Direct `GROUP BY lookup(k)` aggregation over candidate keys `keys`. -/
def directLookupGroupBy {β κ1 κ2 μ : Type} [DecidableEq κ2]
    (key : β → κ1) (lookup : κ1 → κ2) (agg : List β → μ)
    (keys : List κ1) (rows : List β) : List (κ2 × μ) :=
  keys.map fun k => (lookup k, agg (rows.filter fun r => lookup (key r) == lookup k))

/-- Lookup pull-up: `GROUP BY k` first, then apply `lookup(k)` to the output group keys. -/
def lookupPullupGroupBy {β κ1 κ2 μ : Type} [DecidableEq κ1]
    (key : β → κ1) (lookup : κ1 → κ2) (agg : List β → μ)
    (keys : List κ1) (rows : List β) : List (κ2 × μ) :=
  (keys.map fun k => (k, agg (rows.filter fun r => key r == k))).map fun p => (lookup p.1, p.2)

/-- **`lookupPullupGroupBy_sound` (`col.lookup-reverse-pullup`)**:
When `lookup : κ1 → κ2` is injective, pulling `lookup` above `GROUP BY` (`GROUP BY k` then map
`lookup`) produces the exact same `(lookup k, agg)` groups as grouping directly on `lookup(k)`. -/
theorem lookupPullupGroupBy_sound {β κ1 κ2 μ : Type} [DecidableEq κ1] [DecidableEq κ2]
    (key : β → κ1) (lookup : κ1 → κ2) (agg : List β → μ)
    (hinj : ∀ a b, lookup a = lookup b → a = b)
    (keys : List κ1) (rows : List β) :
    lookupPullupGroupBy key lookup agg keys rows =
      directLookupGroupBy key lookup agg keys rows := by
  unfold lookupPullupGroupBy directLookupGroupBy
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  dsimp only [Function.comp]
  congr 2
  apply List.filter_congr
  intro r _
  by_cases h : key r = k
  · rw [h]; simp
  · have hne : lookup (key r) ≠ lookup k := fun heq => h (hinj _ _ heq)
    rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

/-- Direct filter `lookup(key r) ∈ targetSet`. -/
def directLookupFilter {β κ1 κ2 : Type} [DecidableEq κ2]
    (key : β → κ1) (lookup : κ1 → κ2) (targetSet : List κ2) (rows : List β) : List β :=
  rows.filter fun r => decide (lookup (key r) ∈ targetSet)

/-- Rewritten reverse-lookup filter `key r ∈ reverseLookup targetSet`. -/
def reverseLookupFilter {β κ1 κ2 : Type} [DecidableEq κ1]
    (key : β → κ1) (reverseLookup : List κ2 → List κ1) (targetSet : List κ2)
    (rows : List β) : List β :=
  rows.filter fun r => decide (key r ∈ reverseLookup targetSet)

/-- **`reverseLookupFilter_sound` (`col.lookup-reverse-pullup`)**:
If `reverseLookup` satisfies `k ∈ reverseLookup S ↔ lookup k ∈ S`, rewriting a filter on
`lookup(k) ∈ S` into `k ∈ reverseLookup(S)` preserves exact filtered rows. -/
theorem reverseLookupFilter_sound {β κ1 κ2 : Type} [DecidableEq κ1] [DecidableEq κ2]
    (key : β → κ1) (lookup : κ1 → κ2) (reverseLookup : List κ2 → List κ1)
    (hrev : ∀ S k, k ∈ reverseLookup S ↔ lookup k ∈ S)
    (targetSet : List κ2) (rows : List β) :
    reverseLookupFilter key reverseLookup targetSet rows =
      directLookupFilter key lookup targetSet rows := by
  unfold reverseLookupFilter directLookupFilter
  apply List.filter_congr
  intro r _
  exact decide_eq_decide.mpr (hrev targetSet (key r))

end LookupReversePullup

/-! ## 4. `col.topn-early-term`: Block-Max WAND & Score-Threshold Block Pruning -/

section TopNEarlyTerm

/-- A columnar block with a certified upper bound `maxScore` on the scores of its rows. -/
structure ScoredBlock (β : Type) where
  rows : List β
  maxScore : Int

/-- Minimum score in a non-empty buffer, or `none` if the buffer is empty. -/
def bufThreshold {β : Type} (score : β → Int) : List β → Option Int
  | [] => none
  | x :: xs => some (xs.foldl (fun acc r => min acc (score r)) (score x))

private theorem foldl_min_le_all {β : Type} (score : β → Int) :
    ∀ (xs : List β) (acc : Int),
      xs.foldl (fun a r => min a (score r)) acc ≤ acc ∧
      ∀ y ∈ xs, xs.foldl (fun a r => min a (score r)) acc ≤ score y
  | [], acc => ⟨Int.le_refl acc, fun _ h => by cases h⟩
  | x :: xs, acc => by
    simp only [List.foldl_cons]
    have ⟨hinit, hmem⟩ := foldl_min_le_all score xs (min acc (score x))
    constructor
    · exact Int.le_trans hinit (Int.min_le_left acc (score x))
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Int.le_trans hinit (Int.min_le_right acc (score y))
      · exact hmem y hy'

private theorem bufThreshold_le_mem {β : Type} (score : β → Int)
    {buf : List β} {t : Int} (ht : bufThreshold score buf = some t) :
    ∀ y ∈ buf, t ≤ score y := by
  cases buf with
  | nil => simp [bufThreshold] at ht
  | cons x xs =>
    simp only [bufThreshold, Option.some.injEq] at ht
    subst ht
    have ⟨hinit, hmem⟩ := foldl_min_le_all score xs (score x)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hinit
    · exact hmem y hy'

private theorem colInsertBy_append_of_gt {β : Type} (score : β → Int) (r : β) :
    ∀ (buf : List β), (∀ y ∈ buf, score r < score y) →
      colInsertBy (scoreDescLe score) r buf = buf ++ [r]
  | [], _ => rfl
  | y :: ys, hgt => by
    have hlt : score r < score y := hgt y (List.mem_cons_self ..)
    have hfalse : scoreDescLe score r y = false := by
      simp only [scoreDescLe, decide_eq_false_iff_not]
      omega
    simp only [colInsertBy, hfalse, Bool.false_eq_true, ↓reduceIte, List.cons_append]
    congr 1
    exact colInsertBy_append_of_gt score r ys (fun z hz => hgt z (List.mem_cons_of_mem _ hz))

private theorem colMergeBy_take_of_all_lt {β : Type} (score : β → Int) :
    ∀ (buf rs : List β),
      (∀ y ∈ buf, ∀ r ∈ rs, score r < score y) →
      (colMergeBy (scoreDescLe score) buf rs).take buf.length = buf
  | [], _, _ => by simp
  | y :: ys, [], _ => by simp [colMergeBy]
  | y :: ys, r :: rs, hlt => by
    have hyr : scoreDescLe score y r = true := by
      have := hlt y (List.mem_cons_self ..) r (List.mem_cons_self ..)
      simp only [scoreDescLe, decide_eq_true_eq]
      omega
    simp only [colMergeBy, hyr, ↓reduceIte, List.length_cons, List.take_succ_cons]
    congr 1
    exact colMergeBy_take_of_all_lt score ys (r :: rs)
      (fun z hz w hw => hlt z (List.mem_cons_of_mem _ hz) w hw)

private theorem colSortBy_mem {α : Type} (le : α → α → Bool) :
    ∀ (xs : List α) (z : α), z ∈ colSortBy le xs ↔ z ∈ xs
  | [], _ => Iff.rfl
  | x :: xs, z => by
    simp only [colSortBy]
    have hins : ∀ (ys : List α), z ∈ colInsertBy le x ys ↔ z = x ∨ z ∈ ys := by
      intro ys
      induction ys with
      | nil => simp [colInsertBy]
      | cons y ys' ih =>
        simp only [colInsertBy]
        cases le x y with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
          exact ⟨fun h => by rcases h with rfl | rfl | h'
                             · exact Or.inr (Or.inl rfl)
                             · exact Or.inl rfl
                             · exact Or.inr (Or.inr h'),
                 fun h => by rcases h with rfl | rfl | h'
                             · exact Or.inr (Or.inl rfl)
                             · exact Or.inl rfl
                             · exact Or.inr (Or.inr h')⟩
    rw [hins, colSortBy_mem le xs z, List.mem_cons]

/-- **`blockMaxWandPrune_sound` (`col.topn-early-term`)**:
If `buf` is an already-sorted Top-K buffer of length `k` whose elements all have score `≥ kthThreshold`,
and a block `b` has `b.maxScore < kthThreshold` (with `∀ r ∈ b.rows, score r ≤ b.maxScore`),
then merging `b.rows` into `buf` and taking Top-K produces the exact same buffer `buf` — so `b`
can be safely skipped. -/
theorem blockMaxWandPrune_sound {β : Type} (score : β → Int) (k : Nat)
    (buf : List β) (b : ScoredBlock β) (kthThreshold : Int)
    (hsorted : IsSorted (scoreDescLe score) buf)
    (hlen : buf.length = k)
    (hthresh : ∀ y ∈ buf, kthThreshold ≤ score y)
    (hblock : ∀ r ∈ b.rows, score r ≤ b.maxScore)
    (hprune : b.maxScore < kthThreshold) :
    topNBy (scoreDescLe score) k (buf ++ b.rows) = buf := by
  unfold topNBy
  rw [colSortBy_append (scoreDescLe score) (scoreDescLe_trans score) (scoreDescLe_total score),
      colSortBy_of_isSorted (scoreDescLe score) hsorted, ← hlen]
  apply colMergeBy_take_of_all_lt score buf (colSortBy (scoreDescLe score) b.rows)
  intro y hy r hr
  rw [colSortBy_mem] at hr
  have h1 := hthresh y hy
  have h2 := hblock r hr
  omega

/-- Full (unpruned) streaming Top-N over a sequence of blocks. -/
def topNBlocksFull {β : Type} (score : β → Int) (k : Nat) (blocks : List (ScoredBlock β)) : List β :=
  blocks.foldl (fun buf b => topNBy (scoreDescLe score) k (buf ++ b.rows)) []

/-- Pruned Block-Max WAND / score-threshold Top-N over a sequence of blocks:
skips any block whose `maxScore` is strictly below the current K-th threshold. -/
def topNBlocksPruned {β : Type} (score : β → Int) (k : Nat) (blocks : List (ScoredBlock β)) : List β :=
  blocks.foldl (fun buf b =>
    match bufThreshold score buf with
    | some t =>
      if buf.length == k && decide (b.maxScore < t) then buf
      else topNBy (scoreDescLe score) k (buf ++ b.rows)
    | none => topNBy (scoreDescLe score) k (buf ++ b.rows)) []

private theorem topNBlocksPruned_foldl_eq {β : Type} (score : β → Int) (k : Nat) :
    ∀ (blocks : List (ScoredBlock β)) (buf : List β),
      IsSorted (scoreDescLe score) buf →
      (∀ b ∈ blocks, ∀ r ∈ b.rows, score r ≤ b.maxScore) →
      blocks.foldl (fun acc b =>
        match bufThreshold score acc with
        | some t =>
          if acc.length == k && decide (b.maxScore < t) then acc
          else topNBy (scoreDescLe score) k (acc ++ b.rows)
        | none => topNBy (scoreDescLe score) k (acc ++ b.rows)) buf =
      blocks.foldl (fun acc b => topNBy (scoreDescLe score) k (acc ++ b.rows)) buf
  | [], _, _, _ => rfl
  | b :: bs, buf, hsorted, hblocks => by
    simp only [List.foldl_cons]
    have hb : ∀ r ∈ b.rows, score r ≤ b.maxScore := hblocks b (List.mem_cons_self ..)
    have hbs : ∀ b' ∈ bs, ∀ r ∈ b'.rows, score r ≤ b'.maxScore :=
      fun b' hb' => hblocks b' (List.mem_cons_of_mem _ hb')
    have hnext_sorted : IsSorted (scoreDescLe score) (topNBy (scoreDescLe score) k (buf ++ b.rows)) :=
      isSorted_take (scoreDescLe score) k
        (colSortBy_isSorted (scoreDescLe score) (scoreDescLe_trans score) (scoreDescLe_total score) _)
    cases ht : bufThreshold score buf with
    | none =>
      exact topNBlocksPruned_foldl_eq score k bs _ hnext_sorted hbs
    | some t =>
      by_cases hcond : (buf.length == k && decide (b.maxScore < t)) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨hlen, hlt⟩ : buf.length = k ∧ b.maxScore < t := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          exact hcond
        have heq := blockMaxWandPrune_sound score k buf b t hsorted hlen
          (bufThreshold_le_mem score ht) hb hlt
        rw [heq]
        exact topNBlocksPruned_foldl_eq score k bs buf hsorted hbs
      · simp only [Bool.not_eq_true] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact topNBlocksPruned_foldl_eq score k bs _ hnext_sorted hbs

/-- **`topnThresholdSkip_sound` (`col.topn-early-term`)**:
Streaming Top-K over scored blocks with Block-Max WAND threshold pruning produces the exact same
Top-K list as scanning all blocks without pruning. -/
theorem topnThresholdSkip_sound {β : Type} (score : β → Int) (k : Nat)
    (blocks : List (ScoredBlock β))
    (hblocks : ∀ b ∈ blocks, ∀ r ∈ b.rows, score r ≤ b.maxScore) :
    topNBlocksPruned score k blocks = topNBlocksFull score k blocks :=
  topNBlocksPruned_foldl_eq score k blocks [] IsSorted.nil hblocks

end TopNEarlyTerm

/-! ## 5. `col.index-only-predicate`: Index-Only Scoring Predicate Injection -/

section IndexOnlyPredicate

/-- Inject an index-level superset predicate `idxPred` before the exact query predicate `qPred`. -/
def indexOnlyPredInject {β : Type} (idxPred qPred : β → Bool) (rows : List β) : List β :=
  (rows.filter idxPred).filter qPred

/-- **`indexOnlyPredInject_sound` (`col.index-only-predicate`)**:
If `idxPred` is a sound superset of `qPred` on `rows` (`∀ r ∈ rows, qPred r = true → idxPred r = true`),
then injecting `idxPred` before `qPred` preserves exact filtered rows. -/
theorem indexOnlyPredInject_sound {β : Type}
    (idxPred qPred : β → Bool) (rows : List β)
    (hsound : ∀ r ∈ rows, qPred r = true → idxPred r = true) :
    indexOnlyPredInject idxPred qPred rows = rows.filter qPred := by
  unfold indexOnlyPredInject
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hrs : ∀ x ∈ rs, qPred x = true → idxPred x = true :=
      fun x hx => hsound x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    cases hq : qPred r with
    | true =>
      have hi : idxPred r = true := hsound r (List.mem_cons_self ..) hq
      simp [hi, hq, ih hrs]
    | false =>
      cases idxPred r <;> simp [hq, ih hrs]

end IndexOnlyPredicate

/-! ## 6. `agg.auto-approx-rewrite` & `col.esql-sampled-stats`: Opt-In Error-Bounded Approx Rewrites -/

section AutoApproxAndSampledStats

/-- Opt-in approximate sketch aggregation rewrite gated by `allowApprox`. -/
def autoApproxRewrite {β : Type} (allowApprox : Bool)
    (exactAgg approxAgg : List β → Int) (rows : List β) : Int :=
  if allowApprox then approxAgg rows else exactAgg rows

/-- **`autoApproxRewrite_sound` (`agg.auto-approx-rewrite`)**:
When `allowApprox = true` and the sketch satisfies `|approxAgg rows - exactAgg rows| ≤ ε`,
the rewritten plan stays within tolerance `ε`; when `allowApprox = false`, exact evaluation
is preserved verbatim. -/
theorem autoApproxRewrite_sound {β : Type}
    (exactAgg approxAgg : List β → Int) (rows : List β) (eps : Nat)
    (hbound : (approxAgg rows - exactAgg rows).natAbs ≤ eps) :
    (autoApproxRewrite true exactAgg approxAgg rows - exactAgg rows).natAbs ≤ eps ∧
    autoApproxRewrite false exactAgg approxAgg rows = exactAgg rows := by
  exact ⟨by simpa [autoApproxRewrite] using hbound, rfl⟩

/-- Opt-in sampled statistics rewrite (`col.esql-sampled-stats`) gated by `allowApprox`. -/
def sampledStatsRewrite {β : Type} (allowApprox : Bool)
    (sample : List β → List β) (exactAgg sampledEstimator : List β → Int)
    (rows : List β) : Int :=
  if allowApprox then sampledEstimator (sample rows) else exactAgg rows

/-- **`sampledStatsRewrite_sound` (`col.esql-sampled-stats`)**:
When `allowApprox = true` and the sampled estimator satisfies
`|sampledEstimator (sample rows) - exactAgg rows| ≤ ε`, the rewritten plan satisfies tolerance `ε`;
when `allowApprox = false`, exact evaluation is preserved verbatim. -/
theorem sampledStatsRewrite_sound {β : Type}
    (sample : List β → List β) (exactAgg sampledEstimator : List β → Int)
    (rows : List β) (eps : Nat)
    (hbound : (sampledEstimator (sample rows) - exactAgg rows).natAbs ≤ eps) :
    (sampledStatsRewrite true sample exactAgg sampledEstimator rows - exactAgg rows).natAbs ≤ eps ∧
    sampledStatsRewrite false sample exactAgg sampledEstimator rows = exactAgg rows := by
  exact ⟨by simpa [sampledStatsRewrite] using hbound, rfl⟩

end AutoApproxAndSampledStats

/-! ## 7. `agg.group-trim`: Metric-Ordered Top-N Hash-Table Group Trimming -/

section GroupTrim

/-- Full un-trimmed merge of finalized group partitions followed by Top-K. -/
def groupMergeFullTopN {γ : Type} (le : γ → γ → Bool) (k : Nat) (batches : List (List γ)) : List γ :=
  topNBy le k (batches.flatMap id)

/-- Trimmed hash-table group merge: after each partition batch is merged in, immediately trim
the accumulator table to the Top-K groups by the ordering metric. -/
def groupTrimTopN {γ : Type} (le : γ → γ → Bool) (k : Nat) (batches : List (List γ)) : List γ :=
  batches.foldl (fun acc batch => topNBy le k (acc ++ batch)) []

private theorem groupTrimTopN_foldl_eq {γ : Type} (le : γ → γ → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (k : Nat) :
    ∀ (batches : List (List γ)) (acc : List γ),
      batches.foldl (fun a b => topNBy le k (a ++ b)) (topNBy le k acc) =
        topNBy le k (acc ++ batches.flatMap id)
  | [], acc => by simp
  | b :: bs, acc => by
    simp only [List.foldl_cons, List.flatMap_cons, id_eq]
    rw [topNBy_trim_left le htrans htotal k acc b,
        groupTrimTopN_foldl_eq le htrans htotal k bs (acc ++ b),
        List.append_assoc]

/-- **`groupTrimTopN_sound` (`agg.group-trim`)**:
Trimming a Top-N hash table to its Top-K groups after merging each finalized partition batch
produces the exact same Top-K output as merging all batches first and taking Top-K at the end. -/
theorem groupTrimTopN_sound {γ : Type} (le : γ → γ → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, le a b = true ∨ le b a = true)
    (k : Nat) (batches : List (List γ)) :
    groupTrimTopN le k batches = groupMergeFullTopN le k batches := by
  unfold groupTrimTopN groupMergeFullTopN
  have h := groupTrimTopN_foldl_eq le htrans htotal k batches []
  simpa [topNBy, colSortBy] using h

end GroupTrim

/-! ## 8. `col.topn-prefilter`: Top-N Pre-Filter Bound Pushdown -/

section TopNPrefilter

/-- Pre-filter rows by a certified K-th lower bound `bound ≤ score r` before sorting and Top-N. -/
def topnPrefilter {β : Type} (score : β → Int) (bound : Int) (k : Nat) (rows : List β) : List β :=
  topNBy (scoreDescLe score) k (rows.filter fun r => decide (bound ≤ score r))

private theorem colInsertBy_split_true {α : Type} (le : α → α → Bool) (p : α → Bool)
    (hsep : ∀ a b, p a = true → p b = false → le a b = true)
    (x : α) (hx : p x = true) :
    ∀ (as bs : List α), (∀ b ∈ bs, p b = false) →
      colInsertBy le x (as ++ bs) = colInsertBy le x as ++ bs
  | [], [], _ => rfl
  | [], b :: bs, hbs => by
    have hxb : le x b = true := hsep x b hx (hbs b (List.mem_cons_self ..))
    simp [colInsertBy, hxb]
  | a :: as, bs, hbs => by
    simp only [List.cons_append, colInsertBy]
    cases le x a <;> simp [colInsertBy_split_true le p hsep x hx as bs hbs]

private theorem colInsertBy_split_false {α : Type} (le : α → α → Bool) (p : α → Bool)
    (hsep : ∀ a b, p a = true → p b = false → le b a = false)
    (x : α) (hx : p x = false) :
    ∀ (as bs : List α), (∀ a ∈ as, p a = true) →
      colInsertBy le x (as ++ bs) = as ++ colInsertBy le x bs
  | [], _, _ => rfl
  | a :: as, bs, has => by
    have hxa : le x a = false := hsep a x (has a (List.mem_cons_self ..)) hx
    simp only [List.cons_append, colInsertBy, hxa, Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact colInsertBy_split_false le p hsep x hx as bs (fun z hz => has z (List.mem_cons_of_mem _ hz))

private theorem colSortBy_partition_append {α : Type} (le : α → α → Bool) (p : α → Bool)
    (hsepT : ∀ a b, p a = true → p b = false → le a b = true)
    (hsepF : ∀ a b, p a = true → p b = false → le b a = false) :
    ∀ (rows : List α),
      colSortBy le rows = colSortBy le (rows.filter p) ++ colSortBy le (rows.filter fun r => !(p r))
  | [] => rfl
  | r :: rs => by
    simp only [colSortBy, List.filter_cons]
    rw [colSortBy_partition_append le p hsepT hsepF rs]
    cases hr : p r with
    | true =>
      simp only [Bool.not_true, colSortBy]
      apply colInsertBy_split_true le p hsepT r hr
      intro b hb
      rw [colSortBy_mem, List.mem_filter] at hb
      simpa using hb.2
    | false =>
      simp only [Bool.not_false, colSortBy]
      apply colInsertBy_split_false le p hsepF r hr
      intro a ha
      rw [colSortBy_mem, List.mem_filter] at ha
      exact ha.2

/-- **`topnPrefilter_sound` (`col.topn-prefilter`)**:
If at least `k` rows satisfy `bound ≤ score r`, pre-filtering `rows` by `bound ≤ score r`
before sorting and taking Top-K preserves the exact Top-K rows. -/
theorem topnPrefilter_sound {β : Type} (score : β → Int) (bound : Int) (k : Nat) (rows : List β)
    (hcert : k ≤ (rows.filter fun r => decide (bound ≤ score r)).length) :
    topnPrefilter score bound k rows = topNBy (scoreDescLe score) k rows := by
  unfold topnPrefilter topNBy
  let p : β → Bool := fun r => decide (bound ≤ score r)
  have hsepT : ∀ a b, p a = true → p b = false → scoreDescLe score a b = true := by
    intro a b ha hb
    simp only [p, scoreDescLe, decide_eq_true_eq, decide_eq_false_iff_not] at *
    omega
  have hsepF : ∀ a b, p a = true → p b = false → scoreDescLe score b a = false := by
    intro a b ha hb
    simp only [p, scoreDescLe, decide_eq_true_eq, decide_eq_false_iff_not] at *
    omega
  rw [colSortBy_partition_append (scoreDescLe score) p hsepT hsepF rows]
  rw [List.take_append_of_le_length]
  rw [colSortBy_length]
  exact hcert

end TopNPrefilter

/-! ## 9. `col.global-late-mat`: Top-N & Join Global Late Materialization -/

section GlobalLateMat

/-- Eager Top-N materialization: fetch full rows first, then sort and take Top-K. -/
def eagerMatTopN {ρ β κ : Type}
    (fetch : ρ → β) (sortKey : β → κ) (leKey : κ → κ → Bool)
    (k : Nat) (rowIds : List ρ) : List β :=
  topNBy (fun r1 r2 => leKey (sortKey r1) (sortKey r2)) k (rowIds.map fetch)

/-- Late-materialized Top-N: carry only `(rowId, sortKey)` through Top-K, then `fetch(rowId)`. -/
def globalLateMatTopN {ρ β κ : Type}
    (fetch : ρ → β) (sortKey : β → κ) (leKey : κ → κ → Bool)
    (k : Nat) (rowIds : List ρ) : List β :=
  let thin := rowIds.map fun id => (id, sortKey (fetch id))
  (topNBy (fun p1 p2 => leKey p1.2 p2.2) k thin).map fun p => fetch p.1

/-- **`globalLateMatTopN_sound` (`col.global-late-mat`)**:
Carrying only `(rowId, sortKey)` through Top-N and fetching full payload columns via `fetch`
afterward produces the exact same rows as materializing full rows before Top-N. -/
theorem globalLateMatTopN_sound {ρ β κ : Type}
    (fetch : ρ → β) (sortKey : β → κ) (leKey : κ → κ → Bool)
    (k : Nat) (rowIds : List ρ) :
    globalLateMatTopN fetch sortKey leKey k rowIds =
      eagerMatTopN fetch sortKey leKey k rowIds := by
  unfold globalLateMatTopN eagerMatTopN
  dsimp only
  let leId : ρ → ρ → Bool := fun id1 id2 => leKey (sortKey (fetch id1)) (sortKey (fetch id2))
  have h1 :
      topNBy (fun p1 p2 => leKey p1.2 p2.2) k (rowIds.map fun id => (id, sortKey (fetch id))) =
        (topNBy leId k rowIds).map (fun id => (id, sortKey (fetch id))) :=
    (topNBy_map leId (fun p1 p2 => leKey p1.2 p2.2)
      (fun id => (id, sortKey (fetch id))) (fun _ _ => rfl) k rowIds).symm
  have h2 :
      topNBy (fun r1 r2 => leKey (sortKey r1) (sortKey r2)) k (rowIds.map fetch) =
        (topNBy leId k rowIds).map fetch :=
    (topNBy_map leId (fun r1 r2 => leKey (sortKey r1) (sortKey r2))
      fetch (fun _ _ => rfl) k rowIds).symm
  rw [h1, h2, List.map_map]
  rfl

/-- Eager materialized inner join: fetch both sides first, then join on join keys. -/
def eagerMatJoin {ρ1 ρ2 β1 β2 κ : Type}
    (fetchL : ρ1 → β1) (fetchR : ρ2 → β2)
    (keyL : β1 → κ) (keyR : β2 → κ) (cond : κ → κ → Bool)
    (idsL : List ρ1) (idsR : List ρ2) : List (β1 × β2) :=
  (idsL.map fetchL).flatMap fun l =>
    ((idsR.map fetchR).filter fun r => cond (keyL l) (keyR r)).map fun r => (l, r)

/-- Late-materialized inner join: carry only `(rowId, joinKey)` through the join,
then fetch `(fetchL idL, fetchR idR)` for surviving join pairs. -/
def globalLateMatJoin {ρ1 ρ2 β1 β2 κ : Type}
    (fetchL : ρ1 → β1) (fetchR : ρ2 → β2)
    (keyL : β1 → κ) (keyR : β2 → κ) (cond : κ → κ → Bool)
    (idsL : List ρ1) (idsR : List ρ2) : List (β1 × β2) :=
  let thinL := idsL.map fun id => (id, keyL (fetchL id))
  let thinR := idsR.map fun id => (id, keyR (fetchR id))
  (thinL.flatMap fun l =>
    (thinR.filter fun r => cond l.2 r.2).map fun r => (l.1, r.1)).map
      fun p => (fetchL p.1, fetchR p.2)

private theorem lateMatJoin_inner_eq {ρ2 β1 β2 κ : Type}
    (fetchR : ρ2 → β2) (keyR : β2 → κ) (cond : κ → κ → Bool)
    (lRow : β1) (kL : κ) :
    ∀ (idsR : List ρ2),
      (((idsR.map fun id => (id, keyR (fetchR id))).filter fun r => cond kL r.2).map
        fun r => (lRow, fetchR r.1)) =
      ((idsR.map fetchR).filter fun r => cond kL (keyR r)).map fun r => (lRow, r)
  | [] => rfl
  | idR :: rest => by
    simp only [List.map_cons, List.filter_cons]
    cases cond kL (keyR (fetchR idR)) <;>
      simp [lateMatJoin_inner_eq fetchR keyR cond lRow kL rest]

/-- **`globalLateMatJoin_sound` (`col.global-late-mat`)**:
Carrying only `(rowId, joinKey)` through an inner join and fetching payload columns
`(fetchL idL, fetchR idR)` afterward produces the exact same joined rows as materializing
full rows before the join. -/
theorem globalLateMatJoin_sound {ρ1 ρ2 β1 β2 κ : Type}
    (fetchL : ρ1 → β1) (fetchR : ρ2 → β2)
    (keyL : β1 → κ) (keyR : β2 → κ) (cond : κ → κ → Bool)
    (idsL : List ρ1) (idsR : List ρ2) :
    globalLateMatJoin fetchL fetchR keyL keyR cond idsL idsR =
      eagerMatJoin fetchL fetchR keyL keyR cond idsL idsR := by
  unfold globalLateMatJoin eagerMatJoin
  induction idsL with
  | nil => rfl
  | cons idL rest ih =>
    simp only [List.map_cons, List.flatMap_cons, List.map_append, List.map_map]
    rw [ih]
    congr 1
    simpa [Function.comp] using
      lateMatJoin_inner_eq fetchR keyR cond (fetchL idL) (keyL (fetchL idL)) idsR

end GlobalLateMat

/-! ## 10. `col.window-skew-split`: Batch SQL `OVER (PARTITION BY ...)` Skew Split -/

section WindowSkewSplit

/-- Direct batch window evaluation: attaches the full partition monoid aggregate
`AGG(...) OVER (PARTITION BY partKey)` to each row. -/
def batchWindowDirect {β κ μ : Type} [DecidableEq κ]
    (partKey : β → κ) (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (rows : List β) : List (β × μ) :=
  rows.map fun r =>
    let partRows := rows.filter fun x => partKey x == partKey r
    (r, monoidAgg extract combine zero partRows)

/-- Salted sub-partition rollup for a skewed partition: splits `partRows` into `numSalts`
salted buckets via `salt r % numSalts`, aggregates each bucket, and combines them. -/
def saltedPartitionAgg {β μ : Type}
    (salt : β → Nat) (numSalts : Nat)
    (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (partRows : List β) : μ :=
  (List.range numSalts).foldl
    (fun acc s =>
      combine acc (monoidAgg extract combine zero
        (partRows.filter fun x => salt x % numSalts == s)))
    zero

/-- Skew-split batch window evaluation: routes hot partitions (`isHot p = true`) through
salted sub-partition rollups and cold partitions (`isHot p = false`) directly. -/
def batchWindowSkewSplit {β κ μ : Type} [DecidableEq κ]
    (partKey : β → κ) (isHot : κ → Bool)
    (salt : β → Nat) (numSalts : Nat)
    (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (rows : List β) : List (β × μ) :=
  rows.map fun r =>
    let p := partKey r
    let partRows := rows.filter fun x => partKey x == p
    let aggVal :=
      if isHot p then
        saltedPartitionAgg salt numSalts extract combine zero partRows
      else
        monoidAgg extract combine zero partRows
    (r, aggVal)

/-- **`batchWindowSkewSplit_sound` (`col.window-skew-split`)**:
For any associative/commutative monoid window aggregate and `numSalts > 0`, routing hot
partitions through salted sub-partition rollups and cold partitions directly preserves the
exact per-row `OVER (PARTITION BY ...)` results. -/
theorem batchWindowSkewSplit_sound {β κ μ : Type} [DecidableEq κ]
    (partKey : β → κ) (isHot : κ → Bool)
    (salt : β → Nat) (numSalts : Nat) (hsalts : 0 < numSalts)
    (extract : β → μ) (combine : μ → μ → μ) (zero : μ)
    (hassoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (hcomm : ∀ a b, combine a b = combine b a)
    (hzeroL : ∀ a, combine zero a = a)
    (hzeroR : ∀ a, combine a zero = a)
    (rows : List β) :
    batchWindowSkewSplit partKey isHot salt numSalts extract combine zero rows =
      batchWindowDirect partKey extract combine zero rows := by
  unfold batchWindowSkewSplit batchWindowDirect
  apply List.map_congr_left
  intro r _
  dsimp only
  cases isHot (partKey r) with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    congr 1
    unfold saltedPartitionAgg
    rw [← monoidAgg_flatMap
          (fun s => (rows.filter fun x => partKey x == partKey r).filter fun x => salt x % numSalts == s)
          extract combine zero hassoc hzeroL hzeroR]
    apply monoidAgg_perm extract combine zero hassoc hcomm hzeroL hzeroR
    apply flatMap_filter_by_keys_perm (fun x => salt x % numSalts) (List.range numSalts)
    · exact List.nodup_range
    · intro x _
      rw [List.mem_range]
      exact Nat.mod_lt (salt x) hsalts

end WindowSkewSplit

end CypherLean.Sql
