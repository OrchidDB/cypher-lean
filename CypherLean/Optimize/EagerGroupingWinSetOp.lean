import CypherLean.Optimize.AggTwoPhase

/-!
# True 100% Certified Aggregate, Window, and Set-Operation Optimizations

Four verified, semantics-preserving relational optimizations in `namespace CypherLean.Sql`:

1. **`agg.eager` (Yan & Larson 1995 Eager Partial Pre-Aggregation Below Joins):**
   Models `evalGroupAgg` over an equi-join `equiJoin lk rk L R` where the `GROUP BY` key
   reads `L` (e.g. containing `L`'s join key `lk`) and the decomposable aggregate
   (`COUNT(*)`, `COUNT`, `SUM`, `MIN`, `MAX`) reads `R`. Proves `eagerPreAggInnerJoin_sound`:
   pre-aggregating `R` by `rk` before joining with `L` and rolling up per `GROUP BY` key
   produces the exact same result list as joining first and aggregating second.

2. **`agg.grouping-sets` (`GROUPING SETS` / `ROLLUP` / `CUBE` Shared Rollup-Tree):**
   Models `GroupingSet := List Nat`, `evalSingleGroupingSet`, `evalGroupingSets`,
   `rollupSets`, and `cubeSets`. Proves `groupingSetRollup_sound` (rolling up a finer
   grouping set `g2` to any coarser `g1 ⊆ g2` equals scanning raw input),
   `evalGroupingSets_sharedParent_sound` (shared finest-grain parent scan for `ROLLUP`/`CUBE`),
   and `dedupGroupingSets_sound` (pruning duplicate grouping sets under `DISTINCT`).

3. **`win.merge` (Compatible Window Merging & Partition-Key Pruning):**
   Defines `WindowSpec` and `windowsShareSort` (true when one window's `(partKeys ++ ordKeys)`
   is a prefix of the other's). Proves `winMerge_prefixOrder_sound` (a single sort by the
   longer key list satisfies both windows' partition and order requirements) and
   `winPruneConstPartKey_sound` (dropping a constant column from `PARTITION BY` leaves
   `evalWindowAgg` identical).

4. **`setop.intersect-except-join` (`INTERSECT ALL` & `EXCEPT ALL` via `ROW_NUMBER()`):**
   Defines exact SQL bag semantics `bagIntersectAll` (multiplicity `min (count x xs) (count x ys)`)
   and `bagExceptAll` (multiplicity `count x xs - count x ys`), and `tagWithRowNum`
   (assigning `1, 2, ..., count x xs` per element). Proves `intersectAll_eq_rowNumSemiJoin`
   and `exceptAll_eq_rowNumAntiJoin` (plus `List.Perm` corollaries).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared Decomposable Aggregate & `groupBy` Helpers -/

/-- Decomposable aggregates supported by two-phase / eager / rollup aggregation. -/
inductive DecompAgg where
  | countStar
  | count
  | sum
  | min
  | max
  deriving DecidableEq, Repr

/-- Underlying `AggFn` for local/direct evaluation of a `DecompAgg`. -/
def DecompAgg.toAggFn : DecompAgg → AggFn
  | .countStar => .countStar
  | .count => .count
  | .sum => .sum
  | .min => .min
  | .max => .max

/-- Rollup `AggFn` that combines partial results of `DecompAgg.toAggFn`. -/
def DecompAgg.rollupFn : DecompAgg → AggFn
  | .countStar => .sum
  | .count => .sum
  | .sum => .sum
  | .min => .min
  | .max => .max

section DecompAggLemmas
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem t1a_filterMap_flatten {β γ : Type} (f : β → Option γ) :
    ∀ gss : List (List β), gss.flatten.filterMap f = (gss.map (List.filterMap f)).flatten
  | [] => rfl
  | gs :: rest => by
    simp only [List.flatten_cons, List.map_cons, List.filterMap_append]
    rw [t1a_filterMap_flatten f rest]

private theorem t1a_length_flatten {β : Type} :
    ∀ gss : List (List β), gss.flatten.length = (gss.map List.length).sum
  | [] => rfl
  | gs :: rest => by
    simp only [List.flatten_cons, List.map_cons, List.length_append, List.sum_cons]
    rw [t1a_length_flatten rest]

/-- Rolling up partial aggregates of a `DecompAgg` across partitions equals aggregating the
flattened list directly. -/
theorem decompAgg_rollup_flatten (laws : TwoPhaseAggLaws α) (fn : DecompAgg)
    (gss : List (List (Option α))) :
    aggCells fn.rollupFn (gss.map (aggCells fn.toAggFn)) = aggCells fn.toAggFn gss.flatten := by
  cases fn with
  | countStar =>
    have hmap : gss.map (aggCells (α := α) .countStar) =
        (gss.map List.length).map (fun n => some (Scalar.ofNat (α := α) n)) := by
      simp [aggCells, List.map_map]
    simp only [DecompAgg.rollupFn, DecompAgg.toAggFn]
    rw [hmap, laws.sum_ofNat]
    simp [aggCells, t1a_length_flatten]
  | count =>
    have hmap : gss.map (aggCells (α := α) .count) =
        (gss.map (fun cells => (cells.filterMap id).length)).map
          (fun n => some (Scalar.ofNat (α := α) n)) := by
      simp [aggCells, List.map_map]
    simp only [DecompAgg.rollupFn, DecompAgg.toAggFn]
    rw [hmap, laws.sum_ofNat]
    simp [aggCells, t1a_filterMap_flatten, t1a_length_flatten, List.map_map]
    rfl
  | sum =>
    exact laws.sum_flatten gss
  | min =>
    exact laws.min_flatten gss
  | max =>
    exact laws.max_flatten gss

/-- Every `DecompAgg` is permutation-invariant under `TwoPhaseAggLaws α`. -/
theorem decompAgg_perm (laws : TwoPhaseAggLaws α) (fn : DecompAgg)
    {xs ys : List (Option α)} (hperm : xs.Perm ys) :
    aggCells fn.toAggFn xs = aggCells fn.toAggFn ys := by
  cases fn with
  | countStar =>
    simp only [DecompAgg.toAggFn, aggCells, hperm.length_eq]
  | count =>
    simp only [DecompAgg.toAggFn, aggCells, (hperm.filterMap id).length_eq]
  | sum => exact laws.sum_perm hperm
  | min => exact laws.min_perm hperm
  | max => exact laws.max_perm hperm

end DecompAggLemmas

section GroupByHelpers

private theorem t1a_filterMap_congr {β γ : Type} {f g : β → Option γ} {xs : List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filterMap_cons, h x List.mem_cons_self]
    cases g x with
    | none => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    | some v => exact congrArg (v :: ·) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem t1a_groupBy_ne_nil {β κ : Type} [DecidableEq κ] (key : β → κ) :
    ∀ (xs : List β) (g : List β), g ∈ groupBy key xs → g ≠ [] := by
  intro xs
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ∀ g ∈ groupBy key xs, g ≠ [] := by
    intro n
    induction n with
    | zero =>
      intro xs hlen g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x xs' =>
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | htail
        · simp
        · have hsub : (xs'.filter (fun y => !decide (key y = key x))).length ≤ m := by
            have := List.length_filter_le (fun y => !decide (key y = key x)) xs'
            simp only [List.length_cons] at hlen
            omega
          exact ih _ hsub g htail
  exact aux xs.length xs (Nat.le_refl _)

private theorem t1a_groupBy_mem_key_eq {β κ : Type} [DecidableEq κ] (key : β → κ) :
    ∀ (xs : List β) (g : List β) (r : β) (rest : List β),
      g ∈ groupBy key xs → g = r :: rest → ∀ y ∈ g, key y = key r := by
  intro xs
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ∀ g r rest, g ∈ groupBy key xs → g = r :: rest → ∀ y ∈ g, key y = key r := by
    intro n
    induction n with
    | zero =>
      intro xs hlen g _ _ hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen g r rest hg hgr y hy
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x xs' =>
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | htail
        · cases hgr
          rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact of_decide_eq_true (List.mem_filter.mp hy').2
        · have hsub : (xs'.filter (fun y => !decide (key y = key x))).length ≤ m := by
            have := List.length_filter_le (fun y => !decide (key y = key x)) xs'
            simp only [List.length_cons] at hlen
            omega
          exact ih _ hsub g r rest htail hgr y hy
  exact aux xs.length xs (Nat.le_refl _)

private theorem t1a_groupBy_eq_filter {β κ : Type} [DecidableEq κ] (key : β → κ) :
    ∀ (xs : List β) (g : List β) (r : β) (rest : List β),
      g ∈ groupBy key xs → g = r :: rest →
      g = xs.filter (fun y => decide (key y = key r)) := by
  intro xs
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ∀ g r rest, g ∈ groupBy key xs → g = r :: rest →
      g = xs.filter (fun y => decide (key y = key r)) := by
    intro n
    induction n with
    | zero =>
      intro xs hlen g _ _ hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen g r rest hg hgr
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x xs' =>
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | htail
        · cases hgr
          simp [List.filter_cons]
        · have hsub : (xs'.filter (fun y => !decide (key y = key x))).length ≤ m := by
            have := List.length_filter_le (fun y => !decide (key y = key x)) xs'
            simp only [List.length_cons] at hlen
            omega
          have hrec := ih _ hsub g r rest htail hgr
          have hr_mem : r ∈ (xs'.filter (fun y => !decide (key y = key x))).filter
              (fun y => decide (key y = key r)) := by
            rw [← hrec, hgr]; exact List.mem_cons_self
          have hr_ne : key r ≠ key x := by
            have h1 := (List.mem_filter.mp (List.mem_filter.mp hr_mem).1).2
            simpa using h1
          rw [hrec, List.filter_cons]
          have hxr : decide (key x = key r) = false := decide_eq_false (Ne.symm hr_ne)
          rw [hxr, List.filter_filter]
          congr 1
          funext y
          by_cases hyr : key y = key r
          · simp [hyr, hr_ne]
          · simp [hyr]
  exact aux xs.length xs (Nat.le_refl _)

private theorem t1a_groupBy_head_mem {β κ : Type} [DecidableEq κ] (key : β → κ)
    {xs : List β} {g : List β} {r : β} {rest : List β}
    (hg : g ∈ groupBy key xs) (hgr : g = r :: rest) : r ∈ xs := by
  have hf := t1a_groupBy_eq_filter key xs g r rest hg hgr
  have hmem : r ∈ xs.filter (fun y => decide (key y = key r)) := by
    rw [← hf, hgr]; exact List.mem_cons_self
  exact (List.mem_filter.mp hmem).1

private theorem t1a_groupBy_flatMap {β γ κ : Type} [DecidableEq κ]
    (keyB : β → κ) (keyG : γ → κ) (f : β → List γ) :
    ∀ (xs : List β),
      (∀ x ∈ xs, f x ≠ []) →
      (∀ x ∈ xs, ∀ y ∈ f x, keyG y = keyB x) →
      groupBy keyG (xs.flatMap f) = (groupBy keyB xs).map (fun g => g.flatMap f) := by
  intro xs
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      (∀ x ∈ xs, f x ≠ []) →
      (∀ x ∈ xs, ∀ y ∈ f x, keyG y = keyB x) →
      groupBy keyG (xs.flatMap f) = (groupBy keyB xs).map (fun g => g.flatMap f) := by
    intro n
    induction n with
    | zero =>
      intro xs hlen _ _
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen hne hkey
      cases xs with
      | nil => simp [groupBy]
      | cons x xs' =>
        have hfx_ne : f x ≠ [] := hne x List.mem_cons_self
        obtain ⟨y0, ys0, hfx⟩ : ∃ y0 ys0, f x = y0 :: ys0 := by
          cases h : f x with
          | nil => exact absurd h hfx_ne
          | cons a as => exact ⟨a, as, rfl⟩
        have hy0_key : keyG y0 = keyB x :=
          hkey x List.mem_cons_self y0 (by rw [hfx]; exact List.mem_cons_self)
        simp only [List.flatMap_cons, hfx, List.cons_append, groupBy, List.map_cons]
        have hys0_keep : ys0.filter (fun y => decide (keyG y = keyG y0)) = ys0 := by
          apply List.filter_eq_self.mpr
          intro y hy
          have hk := hkey x List.mem_cons_self y (by rw [hfx]; exact List.mem_cons_of_mem _ hy)
          simp [hk, hy0_key]
        have hys0_drop : ys0.filter (fun y => !decide (keyG y = keyG y0)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          have hk := hkey x List.mem_cons_self y (by rw [hfx]; exact List.mem_cons_of_mem _ hy)
          simp [hk, hy0_key]
        have hflat_filter : ∀ (p : κ → Bool) (ys : List β),
            (∀ a ∈ ys, ∀ y ∈ f a, keyG y = keyB a) →
            (ys.flatMap f).filter (fun y => p (keyG y)) =
              (ys.filter (fun a => p (keyB a))).flatMap f := by
          intro p ys hys_key
          rw [List.filter_flatMap]
          induction ys with
          | nil => rfl
          | cons a as ihas =>
            have ha_key : ∀ y ∈ f a, keyG y = keyB a := fun y hy =>
              hys_key a List.mem_cons_self y hy
            have has_key : ∀ b ∈ as, ∀ y ∈ f b, keyG y = keyB b := fun b hb y hy =>
              hys_key b (List.mem_cons_of_mem _ hb) y hy
            simp only [List.flatMap_cons, List.filter_cons]
            cases hp : p (keyB a) with
            | true =>
              have hfa : (f a).filter (fun y => p (keyG y)) = f a :=
                List.filter_eq_self.mpr fun y hy => by rw [ha_key y hy, hp]
              simp only [↓reduceIte, List.flatMap_cons, hfa]
              congr 1
              exact ihas has_key
            | false =>
              have hfa : (f a).filter (fun y => p (keyG y)) = [] :=
                List.filter_eq_nil_iff.mpr fun y hy => by simp [ha_key y hy, hp]
              simp only [Bool.false_eq_true, ↓reduceIte, hfa, List.nil_append]
              exact ihas has_key
        have hxs'_key : ∀ a ∈ xs', ∀ y ∈ f a, keyG y = keyB a := fun a ha =>
          hkey a (List.mem_cons_of_mem _ ha)
        have hkeep : (xs'.flatMap f).filter (fun y => decide (keyG y = keyG y0)) =
            (xs'.filter (fun a => decide (keyB a = keyB x))).flatMap f := by
          have := hflat_filter (fun k => decide (k = keyB x)) xs' hxs'_key
          simpa [hy0_key] using this
        have hdrop : (xs'.flatMap f).filter (fun y => !decide (keyG y = keyG y0)) =
            (xs'.filter (fun a => !decide (keyB a = keyB x))).flatMap f := by
          have := hflat_filter (fun k => !decide (k = keyB x)) xs' hxs'_key
          simpa [hy0_key] using this
        rw [List.filter_append, hys0_keep, hkeep, List.filter_append, hys0_drop, List.nil_append,
          hdrop]
        congr 1
        have hsub : (xs'.filter (fun a => !decide (keyB a = keyB x))).length ≤ m := by
          have := List.length_filter_le (fun a => !decide (keyB a = keyB x)) xs'
          simp only [List.length_cons] at hlen
          omega
        exact ih _ hsub
          (fun a ha => hne a (List.mem_cons_of_mem _ (List.mem_filter.mp ha).1))
          (fun a ha => hkey a (List.mem_cons_of_mem _ (List.mem_filter.mp ha).1))
  exact aux xs.length xs (Nat.le_refl _)

private theorem t1a_groupBy_filter_fiber {β κ : Type} [DecidableEq κ]
    (key : β → κ) (P : β → Bool) (hconst : ∀ a b, key a = key b → P a = P b) :
    ∀ xs : List β,
      (groupBy key xs).filter (fun g => match g with | [] => false | x :: _ => P x) =
        groupBy key (xs.filter P) := by
  intro xs
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      (groupBy key xs).filter (fun g => match g with | [] => false | x :: _ => P x) =
        groupBy key (xs.filter P) := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x xs' =>
        have hsub : (xs'.filter (fun y => !decide (key y = key x))).length ≤ m := by
          have := List.length_filter_le (fun y => !decide (key y = key x)) xs'
          simp only [List.length_cons] at hlen
          omega
        have hrec := ih _ hsub
        simp only [groupBy, List.filter_cons]
        by_cases hPx : P x = true
        · simp only [hPx, ↓reduceIte, groupBy, hrec]
          congr 1
          · congr 1
            rw [List.filter_filter]
            congr 1
            funext y
            by_cases hy : key y = key x
            · have hPy : P y = true := by rw [hconst y x hy, hPx]
              simp [hy, hPy]
            · simp [hy]
          · congr 1
            rw [List.filter_filter, List.filter_filter]
            congr 1
            funext y
            simp [Bool.and_comm]
        · have hPxf : P x = false := Bool.eq_false_iff.mpr hPx
          simp only [hPxf, Bool.false_eq_true, ↓reduceIte, hrec]
          congr 1
          rw [List.filter_filter]
          congr 1
          funext y
          by_cases hy : key y = key x
          · have hPy : P y = false := by rw [hconst y x hy, hPxf]
            simp [hy, hPy]
          · simp [hy]
  exact aux xs.length xs (Nat.le_refl _)

private theorem t1a_groupBy_flatten_perm {β κ : Type} [DecidableEq κ] (key : β → κ) :
    ∀ xs : List β, (groupBy key xs).flatten.Perm xs := by
  intro xs
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n → (groupBy key xs).flatten.Perm xs := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x xs' =>
        have hsub : (xs'.filter (fun y => !decide (key y = key x))).length ≤ m := by
          have := List.length_filter_le (fun y => !decide (key y = key x)) xs'
          simp only [List.length_cons] at hlen
          omega
        simp only [groupBy, List.flatten_cons, List.cons_append]
        apply List.Perm.cons x
        have htail := ih _ hsub
        have hsplit : (xs'.filter (fun y => decide (key y = key x)) ++
            xs'.filter (fun y => !decide (key y = key x))).Perm xs' := by
          clear htail hsub hlen ih
          induction xs' with
          | nil => exact .nil
          | cons y ys ihy =>
            simp only [List.filter_cons]
            cases decide (key y = key x) with
            | true =>
              simp only [Bool.not_true, List.cons_append]
              exact ihy.cons y
            | false =>
              simp only [Bool.not_false]
              exact List.perm_middle.trans (ihy.cons y)
        exact (List.Perm.append_left _ htail).trans hsplit
  exact aux xs.length xs (Nat.le_refl _)

private theorem t1a_groupBy_keys_nodup {β κ : Type} [DecidableEq κ] (key : β → κ) :
    ∀ xs : List β, ((groupBy key xs).filterMap fun g =>
      match g with | [] => none | r :: _ => some (key r)).Nodup := by
  intro xs
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ((groupBy key xs).filterMap fun g =>
        match g with | [] => none | r :: _ => some (key r)).Nodup := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x xs' =>
        have hsub : (xs'.filter (fun y => !decide (key y = key x))).length ≤ m := by
          have := List.length_filter_le (fun y => !decide (key y = key x)) xs'
          simp only [List.length_cons] at hlen
          omega
        simp only [groupBy, List.filterMap_cons, List.nodup_cons]
        refine ⟨?_, ih _ hsub⟩
        intro hmem
        rw [List.mem_filterMap] at hmem
        obtain ⟨g, hg, hsome⟩ := hmem
        cases g with
        | nil => cases hsome
        | cons r rest =>
          simp only [Option.some.injEq] at hsome
          have hr := t1a_groupBy_head_mem key hg rfl
          have hne := (List.mem_filter.mp hr).2
          simp [hsome] at hne
  exact aux xs.length xs (Nat.le_refl _)

private theorem t1a_groupBy_refine {β κ1 κ2 : Type} [DecidableEq κ1] [DecidableEq κ2]
    (k1 : β → κ1) (k2 : β → κ2) (proj : κ2 → κ1) (hproj : ∀ r, proj (k2 r) = k1 r) :
    ∀ xs : List β,
      groupBy (fun g : List β => match g with | [] => none | r :: _ => some (proj (k2 r)))
        (groupBy k2 xs) =
      (groupBy k1 xs).map (groupBy k2) := by
  intro xs
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      groupBy (fun g : List β => match g with | [] => none | r :: _ => some (proj (k2 r)))
        (groupBy k2 xs) =
      (groupBy k1 xs).map (groupBy k2) := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x xs' =>
        have hconst_eq : ∀ a b, k2 a = k2 b →
            decide (k1 a = k1 x) = decide (k1 b = k1 x) := by
          intro a b hab
          have : k1 a = k1 b := by rw [← hproj a, ← hproj b, hab]
          rw [this]
        have hconst_ne : ∀ a b, k2 a = k2 b →
            (!decide (k1 a = k1 x)) = (!decide (k1 b = k1 x)) := by
          intro a b hab
          rw [hconst_eq a b hab]
        simp only [groupBy, List.map_cons]
        have hfilt_eq :
            (groupBy k2 (xs'.filter (fun y => !decide (k2 y = k2 x)))).filter
              (fun g => decide ((match g with | [] => none | r :: _ => some (proj (k2 r))) =
                some (proj (k2 x)))) =
            groupBy k2 ((xs'.filter (fun y => !decide (k2 y = k2 x))).filter
              (fun y => decide (k1 y = k1 x))) := by
          have hf := t1a_groupBy_filter_fiber k2 (fun y => decide (k1 y = k1 x)) hconst_eq
            (xs'.filter (fun y => !decide (k2 y = k2 x)))
          rw [← hf]
          congr 1
          funext g
          cases g with
          | nil => rfl
          | cons r rest => simp [hproj]
        have hfilt_ne :
            (groupBy k2 (xs'.filter (fun y => !decide (k2 y = k2 x)))).filter
              (fun g => !decide ((match g with | [] => none | r :: _ => some (proj (k2 r))) =
                some (proj (k2 x)))) =
            groupBy k2 ((xs'.filter (fun y => !decide (k2 y = k2 x))).filter
              (fun y => !decide (k1 y = k1 x))) := by
          have hf := t1a_groupBy_filter_fiber k2 (fun y => !decide (k1 y = k1 x)) hconst_ne
            (xs'.filter (fun y => !decide (k2 y = k2 x)))
          rw [← hf]
          apply List.filter_congr
          intro g hg
          cases g with
          | nil => exact absurd rfl (t1a_groupBy_ne_nil k2 _ _ hg)
          | cons r rest => simp [hproj]
        rw [hfilt_eq, hfilt_ne]
        congr 1
        · -- Head group: `groupBy k2 (x :: xs'.filter (k1 · = k1 x))`
          congr 1
          · congr 1
            rw [List.filter_filter]
            congr 1
            funext y
            by_cases hy : k2 y = k2 x
            · have hy1 : k1 y = k1 x := by rw [← hproj y, ← hproj x, hy]
              simp [hy, hy1]
            · simp [hy]
          · congr 1
            rw [List.filter_filter, List.filter_filter]
            congr 1
            funext y
            simp [Bool.and_comm]
        · -- Tail groups
          have hdrop : (xs'.filter (fun y => !decide (k2 y = k2 x))).filter
              (fun y => !decide (k1 y = k1 x)) =
              xs'.filter (fun y => !decide (k1 y = k1 x)) := by
            rw [List.filter_filter]
            congr 1
            funext y
            by_cases hy1 : k1 y = k1 x
            · simp [hy1]
            · have hy2 : k2 y ≠ k2 x := fun h => hy1 (by rw [← hproj y, ← hproj x, h])
              simp [decide_eq_false hy1, decide_eq_false hy2]
          rw [hdrop]
          have hsub : (xs'.filter (fun y => !decide (k1 y = k1 x))).length ≤ m := by
            have := List.length_filter_le (fun y => !decide (k1 y = k1 x)) xs'
            simp only [List.length_cons] at hlen
            omega
          exact ih _ hsub
  exact aux xs.length xs (Nat.le_refl _)

end GroupByHelpers

/-! ## 1. `agg.eager`: Yan & Larson 1995 Eager Partial Pre-Aggregation Below Joins -/

section EagerPreAgg
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Bag-semantics grouped aggregation: groups rows by `key` in order of first appearance and
evaluates `fn` over `arg` for each group. -/
def evalGroupAgg {β κ : Type} [DecidableEq κ] (key : β → κ) (fn : DecompAgg)
    (arg : β → Option α) (rows : List β) : List (κ × Option α) :=
  (groupBy key rows).filterMap fun g =>
    match g with
    | [] => none
    | r :: _ => some (key r, aggCells fn.toAggFn (g.map arg))

/-- Bag-semantics inner equi-join `L ⋈_{lk = rk} R`. -/
def equiJoin {β γ κJ : Type} [DecidableEq κJ] (lk : β → κJ) (rk : γ → κJ)
    (L : List β) (R : List γ) : List (β × γ) :=
  L.flatMap fun l => (R.filter fun r => decide (rk r = lk l)).map fun r => (l, r)

/-- Eager partial pre-aggregation below an inner join (Yan & Larson 1995):
1. Pre-aggregate `R` by its join key `rk` using `fn`.
2. Equi-join `L` with the pre-aggregated `R` on `lk = rk`.
3. Group by `gbKey` (on `L`) and roll up the partial aggregates using `fn.rollupFn`. -/
def evalEagerPreAggJoin {β γ κG κJ : Type} [DecidableEq κG] [DecidableEq κJ]
    (gbKey : β → κG) (lk : β → κJ) (rk : γ → κJ)
    (fn : DecompAgg) (argR : γ → Option α)
    (L : List β) (R : List γ) : List (κG × Option α) :=
  let preR := evalGroupAgg rk fn argR R
  let joined := equiJoin lk Prod.fst L preR
  (groupBy (fun p => gbKey p.1) joined).filterMap fun g =>
    match g with
    | [] => none
    | p :: _ => some (gbKey p.1, aggCells fn.rollupFn (g.map fun q => q.2.2))

private theorem t1a_filter_nodup_singleton {β κ : Type} [DecidableEq κ]
    (f : β → κ) (k : κ) :
    ∀ {xs : List β}, (xs.map f).Nodup → ∀ x ∈ xs, f x = k →
      xs.filter (fun y => decide (f y = k)) = [x]
  | [], _, _, h, _ => by cases h
  | a :: as, hnd, x, hx, hfx => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [hfx, decide_true, ↓reduceIte]
      congr 1
      apply List.filter_eq_nil_iff.mpr
      intro y hy hfy
      have hEq : f y = f x := by rw [of_decide_eq_true hfy, hfx]
      exact hnd.1 (List.mem_map.mpr ⟨y, hy, hEq⟩)
    · have hne : f a ≠ k := fun h => hnd.1 (h ▸ hfx ▸ List.mem_map.mpr ⟨x, hmem, rfl⟩)
      simp only [decide_eq_false hne]
      exact t1a_filter_nodup_singleton f k hnd.2 x hmem hfx

private theorem t1a_evalGroupAgg_map_fst {β κ : Type} [DecidableEq κ]
    (key : β → κ) (fn : DecompAgg) (arg : β → Option α) (rows : List β) :
    (evalGroupAgg key fn arg rows).map Prod.fst =
      (groupBy key rows).filterMap fun g =>
        match g with | [] => none | r :: _ => some (key r) := by
  unfold evalGroupAgg
  induction groupBy key rows with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | nil => simp [ih]
    | cons r rest => simp [ih]

private theorem t1a_evalGroupAgg_filter_key {γ κJ : Type} [DecidableEq κJ]
    (rk : γ → κJ) (fn : DecompAgg) (argR : γ → Option α) (R : List γ) (k : κJ) :
    (evalGroupAgg rk fn argR R).filter (fun p => decide (p.1 = k)) =
      if (R.filter (fun r => decide (rk r = k))).isEmpty then []
      else [(k, aggCells fn.toAggFn ((R.filter (fun r => decide (rk r = k))).map argR))] := by
  split
  · rename_i hemp
    apply List.filter_eq_nil_iff.mpr
    intro p hp hpk
    have hk : p.1 = k := of_decide_eq_true hpk
    unfold evalGroupAgg at hp
    rw [List.mem_filterMap] at hp
    obtain ⟨g, hg, hsome⟩ := hp
    cases g with
    | nil => cases hsome
    | cons r rest =>
      simp only [Option.some.injEq] at hsome
      have hr : r ∈ R := t1a_groupBy_head_mem rk hg rfl
      have hrk : rk r = k := by rw [← hk, ← hsome]
      have hrm : r ∈ R.filter (fun y => decide (rk y = k)) :=
        List.mem_filter.mpr ⟨hr, decide_eq_true hrk⟩
      have hne := List.isEmpty_iff.mp hemp
      rw [hne] at hrm
      cases hrm
  · rename_i hne
    have hnonempty : R.filter (fun r => decide (rk r = k)) ≠ [] := by
      intro h; exact hne (by simp [h])
    obtain ⟨r0, hr0⟩ : ∃ r0, r0 ∈ R.filter (fun r => decide (rk r = k)) := by
      cases h : R.filter (fun r => decide (rk r = k)) with
      | nil => exact absurd h hnonempty
      | cons a _ => exact ⟨a, by simp⟩
    have hr0_R : r0 ∈ R := (List.mem_filter.mp hr0).1
    have hr0_k : rk r0 = k := of_decide_eq_true (List.mem_filter.mp hr0).2
    have hperm := t1a_groupBy_flatten_perm rk R
    have hr0_flat : r0 ∈ (groupBy rk R).flatten := hperm.symm.subset hr0_R
    obtain ⟨g, hg, hr0_g⟩ := List.mem_flatten.mp hr0_flat
    cases hg_eq : g with
    | nil => rw [hg_eq] at hr0_g; cases hr0_g
    | cons r1 rest =>
      have hr1_k : rk r1 = k := by
        have := t1a_groupBy_mem_key_eq rk R g r1 rest hg hg_eq r0 hr0_g
        rw [← this, hr0_k]
      have hg_filt : g = R.filter (fun y => decide (rk y = k)) := by
        rw [← hr1_k]
        exact t1a_groupBy_eq_filter rk R g r1 rest hg hg_eq
      have hmem_agg : (k, aggCells fn.toAggFn ((R.filter (fun y => decide (rk y = k))).map argR)) ∈
          evalGroupAgg rk fn argR R := by
        unfold evalGroupAgg
        rw [List.mem_filterMap]
        refine ⟨g, hg, ?_⟩
        rw [hg_eq]
        simp only [hr1_k, Option.some.injEq, Prod.mk.injEq, true_and]
        rw [← hg_eq, hg_filt]
      have hnd : ((evalGroupAgg rk fn argR R).map Prod.fst).Nodup := by
        rw [t1a_evalGroupAgg_map_fst]
        exact t1a_groupBy_keys_nodup rk R
      exact t1a_filter_nodup_singleton Prod.fst k hnd _ hmem_agg rfl

/-- **Soundness of Eager Partial Pre-Aggregation (`agg.eager`, Yan & Larson 1995):**
Pre-aggregating `R` by its join key `rk` before joining with `L` and then rolling up per
`GROUP BY` key produces the exact same aggregate list as joining first and aggregating second. -/
theorem eagerPreAggInnerJoin_sound {β γ κG κJ : Type} [DecidableEq κG] [DecidableEq κJ]
    (laws : TwoPhaseAggLaws α)
    (gbKey : β → κG) (lk : β → κJ) (rk : γ → κJ)
    (fn : DecompAgg) (argR : γ → Option α)
    (L : List β) (R : List γ) :
    evalEagerPreAggJoin gbKey lk rk fn argR L R =
      evalGroupAgg (fun p => gbKey p.1) fn (fun p => argR p.2) (equiJoin lk rk L R) := by
  let matchesR (l : β) := R.filter (fun r => decide (rk r = lk l))
  let L' := L.filter (fun l => !(matchesR l).isEmpty)
  let f1 (l : β) : List (β × (κJ × Option α)) :=
    [(l, (lk l, aggCells fn.toAggFn ((matchesR l).map argR)))]
  let f2 (l : β) : List (β × γ) := (matchesR l).map (fun r => (l, r))
  have hjoin1 : equiJoin lk Prod.fst L (evalGroupAgg rk fn argR R) = L'.flatMap f1 := by
    unfold equiJoin
    have aux : ∀ xs : List β,
        xs.flatMap (fun l => ((evalGroupAgg rk fn argR R).filter
          (fun p => decide (p.1 = lk l))).map (fun p => (l, p))) =
        (xs.filter (fun l => !(matchesR l).isEmpty)).flatMap f1 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons l ls ih =>
        rw [List.flatMap_cons, List.filter_cons, t1a_evalGroupAgg_filter_key]
        cases hemp : (matchesR l).isEmpty with
        | true =>
          have h1 : (R.filter (fun r => decide (rk r = lk l))).isEmpty = true := hemp
          simp only [h1, ↓reduceIte, List.map_nil, List.nil_append, Bool.not_true,
            Bool.false_eq_true]
          exact ih
        | false =>
          have h1 : (R.filter (fun r => decide (rk r = lk l))).isEmpty = false := hemp
          simp only [h1, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append, Bool.not_false, List.flatMap_cons, f1, ih]
          rfl
    exact aux L
  have hjoin2 : equiJoin lk rk L R = L'.flatMap f2 := by
    unfold equiJoin
    have aux : ∀ xs : List β,
        xs.flatMap (fun l => (matchesR l).map (fun r => (l, r))) =
        (xs.filter (fun l => !(matchesR l).isEmpty)).flatMap f2 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons l ls ih =>
        simp only [List.flatMap_cons, List.filter_cons]
        cases hemp : (matchesR l).isEmpty with
        | true =>
          have hnil : matchesR l = [] := List.isEmpty_iff.mp hemp
          simp [hnil, ih]
        | false =>
          simp [f2, ih]
    exact aux L
  have hg1 : groupBy (fun p : β × (κJ × Option α) => gbKey p.1) (L'.flatMap f1) =
      (groupBy gbKey L').map (fun g => g.flatMap f1) := by
    apply t1a_groupBy_flatMap gbKey (fun p => gbKey p.1) f1 L'
    · intro l _; simp [f1]
    · intro l _ y hy; simp [f1] at hy; rw [hy]
  have hg2 : groupBy (fun p : β × γ => gbKey p.1) (L'.flatMap f2) =
      (groupBy gbKey L').map (fun g => g.flatMap f2) := by
    apply t1a_groupBy_flatMap gbKey (fun p => gbKey p.1) f2 L'
    · intro l hl
      have hne : (matchesR l).isEmpty = false := by
        simpa [L'] using (List.mem_filter.mp hl).2
      intro hnil
      have hm : matchesR l = [] := by
        simpa [f2] using hnil
      simp [hm] at hne
    · intro l _ y hy
      simp only [f2, List.mem_map] at hy
      obtain ⟨r, _, rfl⟩ := hy
      rfl
  unfold evalEagerPreAggJoin
  dsimp only
  rw [hjoin1, hjoin2, hg1]
  unfold evalGroupAgg
  rw [hg2, List.filterMap_map, List.filterMap_map]
  apply t1a_filterMap_congr
  intro gL hgL
  have hgL_ne : gL ≠ [] := t1a_groupBy_ne_nil gbKey L' gL hgL
  cases hgL_eq : gL with
  | nil => exact absurd hgL_eq hgL_ne
  | cons l0 rest =>
    have hl0_mem : l0 ∈ L' := t1a_groupBy_head_mem gbKey hgL hgL_eq
    have hl0_ne : matchesR l0 ≠ [] := by
      have hne : (matchesR l0).isEmpty = false := by
        simpa [L'] using (List.mem_filter.mp hl0_mem).2
      intro h; simp [h] at hne
    obtain ⟨r0, rs0, hr0⟩ : ∃ r0 rs0, matchesR l0 = r0 :: rs0 := by
      cases h : matchesR l0 with
      | nil => exact absurd h hl0_ne
      | cons a as => exact ⟨a, as, rfl⟩
    simp only [Function.comp_apply, List.flatMap_cons, f1, f2, hr0, List.map_cons,
      List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq, true_and]
    have hmap1 : (rest.flatMap f1).map (fun q => q.2.2) =
        (rest.map (fun l => (matchesR l).map argR)).map (aggCells fn.toAggFn) := by
      clear hgL hgL_ne hgL_eq hl0_mem hl0_ne hr0
      induction rest with
      | nil => rfl
      | cons l ls ih => simp [f1, ih]
    have hmap2 : (rest.flatMap f2).map (fun p => argR p.2) =
        (rest.map (fun l => (matchesR l).map argR)).flatten := by
      clear hmap1 hgL hgL_ne hgL_eq hl0_mem hl0_ne hr0
      induction rest with
      | nil => rfl
      | cons l ls ih =>
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.flatten_cons, f2,
          List.map_map]
        rw [ih]
        rfl
    have hL : aggCells fn.toAggFn (argR r0 :: rs0.map argR) ::
        (rest.flatMap (fun l => [(l, lk l, aggCells fn.toAggFn ((matchesR l).map argR))])).map
          (fun q => q.2.2) =
        ((l0 :: rest).map (fun l => (matchesR l).map argR)).map (aggCells fn.toAggFn) := by
      simp only [List.map_cons, hr0]
      exact congrArg (_ :: ·) hmap1
    have hR : argR r0 :: (rs0.map (fun r => (l0, r)) ++
        rest.flatMap (fun l => (matchesR l).map (fun r => (l, r)))).map (fun p => argR p.2) =
        ((l0 :: rest).map (fun l => (matchesR l).map argR)).flatten := by
      simp only [List.map_cons, List.map_append, List.map_map, List.flatten_cons, hr0]
      congr 1
      exact congrArg (_ ++ ·) hmap2
    rw [hL, hR]
    exact decompAgg_rollup_flatten laws fn _

/-- Corollary when the `GROUP BY` key explicitly includes `L`'s join key `(extraKey l, lk l)`. -/
theorem eagerPreAggInnerJoin_withJoinKey_sound {β γ κE κJ : Type} [DecidableEq κE] [DecidableEq κJ]
    (laws : TwoPhaseAggLaws α)
    (extraKey : β → κE) (lk : β → κJ) (rk : γ → κJ)
    (fn : DecompAgg) (argR : γ → Option α)
    (L : List β) (R : List γ) :
    evalEagerPreAggJoin (fun l => (extraKey l, lk l)) lk rk fn argR L R =
      evalGroupAgg (fun p => (extraKey p.1, lk p.1)) fn (fun p => argR p.2) (equiJoin lk rk L R) :=
  eagerPreAggInnerJoin_sound laws (fun l => (extraKey l, lk l)) lk rk fn argR L R

end EagerPreAgg

/-! ## 2. `agg.grouping-sets`: `GROUPING SETS` / `ROLLUP` / `CUBE` Shared Rollup-Tree -/

/-- A grouping set represented as a list of positional column indices. -/
abbrev GroupingSet := List Nat

/-- A positional row mapping column index to nullable scalar cell. -/
abbrev PosRow (α : Type) := Nat → Option α

/-- `ROLLUP(c_1, ..., c_k)` generates the `k + 1` prefix grouping sets:
`[c_1, ..., c_k], [c_1, ..., c_{k-1}], ..., [c_1], []`. -/
def rollupSets : List Nat → List GroupingSet
  | [] => [[]]
  | c :: cs => (c :: cs) :: rollupSets (c :: cs).dropLast
termination_by cols => cols.length
decreasing_by
  simp_wf

/-- `CUBE(c_1, ..., c_k)` generates all `2^k` subsequences of `cols`. -/
def cubeSets : List Nat → List GroupingSet
  | [] => [[]]
  | c :: rest =>
    let sub := cubeSets rest
    sub.map (c :: ·) ++ sub

theorem rollupSets_subset (cols : List Nat) :
    ∀ g ∈ rollupSets cols, ∀ c ∈ g, c ∈ cols := by
  have aux : ∀ (n : Nat) (cols : List Nat), cols.length ≤ n →
      ∀ g ∈ rollupSets cols, ∀ c ∈ g, c ∈ cols := by
    intro n
    induction n with
    | zero =>
      intro cols hlen g hg c hc
      cases cols with
      | nil =>
        rw [rollupSets] at hg
        simp only [List.mem_singleton] at hg
        subst hg; cases hc
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro cols hlen g hg c hc
      cases hcols : cols with
      | nil =>
        subst hcols
        rw [rollupSets] at hg
        simp only [List.mem_singleton] at hg
        subst hg; cases hc
      | cons a as =>
        rw [hcols] at hg hlen
        rw [rollupSets] at hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | htail
        · exact hc
        · have hsub : (a :: as).dropLast.length ≤ m := by
            simp only [List.length_dropLast, List.length_cons] at hlen ⊢
            omega
          have hc' := ih _ hsub g htail c hc
          have hpre : (a :: as).dropLast <+: (a :: as) := List.dropLast_prefix (a :: as)
          exact hpre.subset hc'
  exact aux cols.length cols (Nat.le_refl _)

theorem cubeSets_subset : ∀ (cols : List Nat) (g : GroupingSet),
    g ∈ cubeSets cols → ∀ c ∈ g, c ∈ cols
  | [], g, hg, c, hc => by
    simp only [cubeSets, List.mem_singleton] at hg
    subst hg; cases hc
  | a :: as, g, hg, c, hc => by
    simp only [cubeSets, List.mem_append, List.mem_map] at hg
    rcases hg with ⟨g', hg', rfl⟩ | hg'
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (cubeSets_subset as g' hg' c hc')
    · exact List.mem_cons_of_mem _ (cubeSets_subset as g hg' c hc)

section GroupingSetsEval
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Evaluate a single grouping set `g` over raw positional rows. -/
def evalSingleGroupingSet (g : GroupingSet) (fn : DecompAgg)
    (arg : PosRow α → Option α) (rows : List (PosRow α)) :
    List (List (Option α) × Option α) :=
  evalGroupAgg (fun r => g.map r) fn arg rows

/-- Evaluate a list of `GROUPING SETS`, tagging each output row with its grouping set. -/
def evalGroupingSets (gs : List GroupingSet) (fn : DecompAgg)
    (arg : PosRow α → Option α) (rows : List (PosRow α)) :
    List (GroupingSet × List (Option α) × Option α) :=
  gs.flatMap fun g => (evalSingleGroupingSet g fn arg rows).map fun p => (g, p.1, p.2)

/-- Project a key tuple computed for parent grouping set `g2` down to child grouping set `g1`. -/
def projectGroupingKey (g1 g2 : GroupingSet) (k2 : List (Option α)) : List (Option α) :=
  g1.map fun c =>
    match (g2.zip k2).find? (fun p => p.1 == c) with
    | some p => p.2
    | none => none

/-- Compute grouping set `g1` by rolling up the already-aggregated result of parent `g2`,
avoiding a second base-table scan. -/
def rollupFromParent (g1 g2 : GroupingSet) (fn : DecompAgg)
    (parentAgg : List (List (Option α) × Option α)) :
    List (List (Option α) × Option α) :=
  (groupBy (fun p => projectGroupingKey g1 g2 p.1) parentAgg).filterMap fun g =>
    match g with
    | [] => none
    | p :: _ => some (projectGroupingKey g1 g2 p.1, aggCells fn.rollupFn (g.map Prod.snd))

/-- Shared rollup-tree evaluation of `GROUPING SETS`: computes `parent` once from raw input
and rolls up every `g ∈ gs` from `parentAgg`. -/
def evalGroupingSetsFromParent (parent : GroupingSet) (gs : List GroupingSet)
    (fn : DecompAgg) (arg : PosRow α → Option α) (rows : List (PosRow α)) :
    List (GroupingSet × List (Option α) × Option α) :=
  let parentAgg := evalSingleGroupingSet parent fn arg rows
  gs.flatMap fun g => (rollupFromParent g parent fn parentAgg).map fun p => (g, p.1, p.2)

private theorem t1a_zip_map_find? (r : PosRow α) :
    ∀ (g2 : GroupingSet) (c : Nat), c ∈ g2 →
      (g2.zip (g2.map r)).find? (fun p => p.1 == c) = some (c, r c)
  | [], _, hc => by cases hc
  | a :: as, c, hc => by
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases hac : a = c
    · subst hac; simp
    · have hbeq : (a == c) = false := beq_false_of_ne hac
      rw [hbeq]
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd rfl hac
      · exact t1a_zip_map_find? r as c hc'

private theorem t1a_projectGroupingKey_map (g1 g2 : GroupingSet)
    (hsub : ∀ c ∈ g1, c ∈ g2) (r : PosRow α) :
    projectGroupingKey g1 g2 (g2.map r) = g1.map r := by
  unfold projectGroupingKey
  apply List.map_congr_left
  intro c hc
  rw [t1a_zip_map_find? r g2 c (hsub c hc)]

private theorem t1a_groupBy_map_comm {β γ κ : Type} [DecidableEq κ]
    (f : β → γ) (key : γ → κ) :
    ∀ xs : List β,
      groupBy key (xs.map f) = (groupBy (fun x => key (f x)) xs).map (List.map f) := by
  intro xs
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      groupBy key (xs.map f) = (groupBy (fun x => key (f x)) xs).map (List.map f) := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x xs' =>
        simp only [List.map_cons, groupBy, List.filter_map]
        congr 1
        have hsub : (xs'.filter (fun y => !decide (key (f y) = key (f x)))).length ≤ m := by
          have := List.length_filter_le (fun y => !decide (key (f y) = key (f x))) xs'
          simp only [List.length_cons] at hlen
          omega
        exact ih _ hsub
  exact aux xs.length xs (Nat.le_refl _)

/-- **Soundness of Shared Rollup-Tree (`agg.grouping-sets`):**
If `g1 ⊆ g2`, computing grouping set `g1` by rolling up the already-aggregated result of `g2`
produces the exact same result list as computing `g1` from raw input `rows`. -/
theorem groupingSetRollup_sound (laws : TwoPhaseAggLaws α)
    (g1 g2 : GroupingSet) (hsub : ∀ c ∈ g1, c ∈ g2)
    (fn : DecompAgg) (arg : PosRow α → Option α) (rows : List (PosRow α)) :
    rollupFromParent g1 g2 fn (evalSingleGroupingSet g2 fn arg rows) =
      evalSingleGroupingSet g1 fn arg rows := by
  let mkEntry (g : List (PosRow α)) : List (Option α) × Option α :=
    match g with
    | [] => ([], aggCells fn.toAggFn [])
    | r :: _ => (g2.map r, aggCells fn.toAggFn (g.map arg))
  have hagg2 : evalSingleGroupingSet g2 fn arg rows =
      (groupBy (fun r : PosRow α => g2.map r) rows).map mkEntry := by
    unfold evalSingleGroupingSet evalGroupAgg
    have aux : ∀ (f : List (PosRow α) → Option (List (Option α) × Option α))
        (gs : List (List (PosRow α))),
        (∀ g ∈ gs, f g = some (mkEntry g)) → gs.filterMap f = gs.map mkEntry := by
      intro f gs hfg
      induction gs with
      | nil => rfl
      | cons g rest ih =>
        simp only [List.filterMap_cons, hfg g List.mem_cons_self, List.map_cons]
        congr 1
        exact ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))
    apply aux
    intro g hg
    have hgne := t1a_groupBy_ne_nil (fun r : PosRow α => g2.map r) rows g hg
    cases g with
    | nil => exact absurd rfl hgne
    | cons r rs => rfl
  have hkey_eq :
      groupBy (fun g : List (PosRow α) => projectGroupingKey g1 g2 (mkEntry g).1)
        (groupBy (fun r : PosRow α => g2.map r) rows) =
      (groupBy (fun r : PosRow α => g1.map r) rows).map (groupBy (fun r => g2.map r)) := by
    have href := t1a_groupBy_refine (fun r : PosRow α => g1.map r) (fun r => g2.map r)
      (projectGroupingKey g1 g2) (t1a_projectGroupingKey_map g1 g2 hsub) rows
    rw [← href]
    have hcongr : ∀ (kB : List (PosRow α) → Option (List (Option α)))
        (gs : List (List (PosRow α))),
        (∀ g ∈ gs, kB g = some (projectGroupingKey g1 g2 (mkEntry g).1)) →
        groupBy (fun g => projectGroupingKey g1 g2 (mkEntry g).1) gs = groupBy kB gs := by
      intro kB gs
      have aux : ∀ (n : Nat) (gs : List (List (PosRow α))), gs.length ≤ n →
          (∀ g ∈ gs, kB g = some (projectGroupingKey g1 g2 (mkEntry g).1)) →
          groupBy (fun g => projectGroupingKey g1 g2 (mkEntry g).1) gs = groupBy kB gs := by
        intro n
        induction n with
        | zero =>
          intro gs hlen _
          cases gs with
          | nil => simp [groupBy]
          | cons _ _ => simp at hlen
        | succ m ih =>
          intro gs hlen hkb
          cases gs with
          | nil => simp [groupBy]
          | cons g rest =>
            simp only [groupBy]
            have hpred : ∀ g' ∈ rest,
                decide (projectGroupingKey g1 g2 (mkEntry g').1 =
                  projectGroupingKey g1 g2 (mkEntry g).1) =
                decide (kB g' = kB g) := by
              intro g' hg'
              rw [hkb g' (List.mem_cons_of_mem _ hg'), hkb g List.mem_cons_self]
              simp
            have hf1 : rest.filter (fun g' => decide (projectGroupingKey g1 g2 (mkEntry g').1 =
                  projectGroupingKey g1 g2 (mkEntry g).1)) =
                rest.filter (fun g' => decide (kB g' = kB g)) :=
              List.filter_congr hpred
            have hf2 : rest.filter (fun g' => !decide (projectGroupingKey g1 g2 (mkEntry g').1 =
                  projectGroupingKey g1 g2 (mkEntry g).1)) =
                rest.filter (fun g' => !decide (kB g' = kB g)) :=
              List.filter_congr (fun g' hg' => by rw [hpred g' hg'])
            rw [hf1, hf2]
            congr 1
            have hsubLen : (rest.filter (fun g' => !decide (kB g' = kB g))).length ≤ m := by
              have := List.length_filter_le (fun g' => !decide (kB g' = kB g)) rest
              simp only [List.length_cons] at hlen
              omega
            exact ih _ hsubLen (fun g' hg' => hkb g' (List.mem_cons_of_mem _
              (List.mem_filter.mp hg').1))
      exact aux gs.length gs (Nat.le_refl _)
    apply hcongr
    intro g hg
    have hgne := t1a_groupBy_ne_nil (fun r : PosRow α => g2.map r) rows g hg
    cases g with
    | nil => exact absurd rfl hgne
    | cons r rs => rfl
  unfold rollupFromParent
  rw [hagg2, t1a_groupBy_map_comm, hkey_eq, List.map_map, List.filterMap_map]
  unfold evalSingleGroupingSet evalGroupAgg
  apply t1a_filterMap_congr
  intro g1Grp hg1Grp
  have hg1_ne : g1Grp ≠ [] := t1a_groupBy_ne_nil (fun r => g1.map r) rows g1Grp hg1Grp
  cases hg1_eq : g1Grp with
  | nil => exact absurd hg1_eq hg1_ne
  | cons r0 rest0 =>
    have hEq1 : ((groupBy (fun r => g2.map r) (r0 :: rest0)).map mkEntry).map Prod.snd =
        ((groupBy (fun r => g2.map r) (r0 :: rest0)).map (List.map arg)).map
          (aggCells fn.toAggFn) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro g hg
      have hgne := t1a_groupBy_ne_nil (fun r => g2.map r) (r0 :: rest0) g hg
      cases g with
      | nil => exact absurd rfl hgne
      | cons r rs => rfl
    have hhead : (groupBy (fun r => g2.map r) (r0 :: rest0)).map mkEntry =
        mkEntry (r0 :: rest0.filter (fun y => decide (g2.map y = g2.map r0))) ::
        (groupBy (fun r => g2.map r) (rest0.filter (fun y => !decide (g2.map y = g2.map r0)))).map
          mkEntry := by
      simp [groupBy]
    simp only [Function.comp_apply]
    rw [hhead]
    dsimp only
    rw [← hhead, hEq1, decompAgg_rollup_flatten laws fn]
    simp only [mkEntry, t1a_projectGroupingKey_map g1 g2 hsub, Option.some.injEq, Prod.mk.injEq,
      true_and]
    have hperm : ((groupBy (fun r => g2.map r) (r0 :: rest0)).map (List.map arg)).flatten.Perm
        ((r0 :: rest0).map arg) := by
      rw [← List.map_flatten]
      exact (t1a_groupBy_flatten_perm (fun r => g2.map r) (r0 :: rest0)).map arg
    exact decompAgg_perm laws fn hperm

/-- **Soundness of Shared Finest-Grain Parent Rollup (`ROLLUP`/`CUBE`):**
Evaluating all grouping sets `gs` by scanning raw input once for `parent` and rolling up each
`g ∈ gs` equals `evalGroupingSets gs`. -/
theorem evalGroupingSets_sharedParent_sound (laws : TwoPhaseAggLaws α)
    (parent : GroupingSet) (gs : List GroupingSet)
    (hsub : ∀ g ∈ gs, ∀ c ∈ g, c ∈ parent)
    (fn : DecompAgg) (arg : PosRow α → Option α) (rows : List (PosRow α)) :
    evalGroupingSetsFromParent parent gs fn arg rows =
      evalGroupingSets gs fn arg rows := by
  unfold evalGroupingSetsFromParent evalGroupingSets
  dsimp only
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.flatMap_cons]
    rw [groupingSetRollup_sound laws g parent (hsub g List.mem_cons_self) fn arg rows]
    congr 1
    exact ih (fun g' hg' => hsub g' (List.mem_cons_of_mem _ hg'))

/-- Corollary: `ROLLUP(cols)` can be evaluated from a single base-table scan grouped by `cols`. -/
theorem rollupSets_sharedParent_sound (laws : TwoPhaseAggLaws α) (cols : List Nat)
    (fn : DecompAgg) (arg : PosRow α → Option α) (rows : List (PosRow α)) :
    evalGroupingSetsFromParent cols (rollupSets cols) fn arg rows =
      evalGroupingSets (rollupSets cols) fn arg rows :=
  evalGroupingSets_sharedParent_sound laws cols (rollupSets cols) (rollupSets_subset cols) fn arg rows

/-- Corollary: `CUBE(cols)` can be evaluated from a single base-table scan grouped by `cols`. -/
theorem cubeSets_sharedParent_sound (laws : TwoPhaseAggLaws α) (cols : List Nat)
    (fn : DecompAgg) (arg : PosRow α → Option α) (rows : List (PosRow α)) :
    evalGroupingSetsFromParent cols (cubeSets cols) fn arg rows =
      evalGroupingSets (cubeSets cols) fn arg rows :=
  evalGroupingSets_sharedParent_sound laws cols (cubeSets cols) (cubeSets_subset cols) fn arg rows

private theorem t1a_uniqueBy_id_mem {β : Type} [DecidableEq β] (xs : List β) (x : β) :
    x ∈ uniqueBy id xs ↔ x ∈ xs :=
  mem_uniqueBy_id

/-- **Soundness of Duplicate Grouping-Set Pruning under `DISTINCT` (`agg.grouping-sets`):**
Removing duplicate grouping sets before evaluation preserves the deduplicated result set. -/
theorem dedupGroupingSets_sound (gs : List GroupingSet) (fn : DecompAgg)
    (arg : PosRow α → Option α) (rows : List (PosRow α)) :
    ∀ x, x ∈ uniqueBy id (evalGroupingSets (uniqueBy id gs) fn arg rows) ↔
         x ∈ uniqueBy id (evalGroupingSets gs fn arg rows) := by
  intro x
  simp only [t1a_uniqueBy_id_mem, evalGroupingSets, List.mem_flatMap, List.mem_map]

end GroupingSetsEval

/-! ## 3. `win.merge`: Compatible Window Merging & Partition-Key Pruning -/

/-- A single sort key specification `(column, direction, nullsOrder)`. -/
abbrev WinSortKey := String × SortDir × NullsOrder

/-- Specification of a window function `fn(arg) OVER (PARTITION BY partKeys ORDER BY ordKeys)`. -/
structure WindowSpec where
  partKeys : List String
  ordKeys  : List WinSortKey
  fn       : Option (AggFn × String)
  arg      : String
  deriving DecidableEq, Repr

/-- Required sort order for a window: partition keys (in canonical `ASC NULLS FIRST` order)
followed by the window's `ORDER BY` keys. -/
def WindowSpec.sortKeys (w : WindowSpec) : List WinSortKey :=
  w.partKeys.map (fun c => (c, .asc, .first)) ++ w.ordKeys

/-- Decidable list prefix test. -/
def winIsPrefixOf {β : Type} [BEq β] : List β → List β → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (x == y) && winIsPrefixOf xs ys

/-- Two windows can share a single sort pass when one's `(partKeys ++ ordKeys)` is a prefix
of the other's. -/
def windowsShareSort (w1 w2 : WindowSpec) : Bool :=
  winIsPrefixOf w1.sortKeys w2.sortKeys || winIsPrefixOf w2.sortKeys w1.sortKeys

/-- The merged sort key list for two compatible windows (the longer of the two). -/
def mergedWindowSortKeys (w1 w2 : WindowSpec) : List WinSortKey :=
  if winIsPrefixOf w1.sortKeys w2.sortKeys then w2.sortKeys else w1.sortKeys

section WindowMerge
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Compare two rows under a list of `WinSortKey`s. -/
def rowCmpKeys (keys : List WinSortKey) (r1 r2 : Row α) : Ordering :=
  cmpKeys (keys.map fun k => (k.2.1, k.2.2))
    (keys.map fun k => r1 k.1)
    (keys.map fun k => r2 k.1)

/-- `rows` is sorted according to `keys` (no pair is strictly out of order). -/
def rowsSortedBy (keys : List WinSortKey) (rows : List (Row α)) : Prop :=
  rows.Pairwise fun r1 r2 => rowCmpKeys keys r1 r2 ≠ .gt

private theorem t1a_winIsPrefixOf_exists {β : Type} [BEq β] [LawfulBEq β] :
    ∀ {xs ys : List β}, winIsPrefixOf xs ys = true → ∃ rest, ys = xs ++ rest
  | [], ys, _ => ⟨ys, rfl⟩
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [winIsPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, htail⟩
    obtain ⟨rest, rfl⟩ := t1a_winIsPrefixOf_exists htail
    exact ⟨rest, rfl⟩

private theorem t1a_rowCmpKeys_append (ks1 ks2 : List WinSortKey) (r1 r2 : Row α) :
    rowCmpKeys (ks1 ++ ks2) r1 r2 =
      match rowCmpKeys ks1 r1 r2 with
      | .eq => rowCmpKeys ks2 r1 r2
      | o => o := by
  induction ks1 with
  | nil => simp [rowCmpKeys, cmpKeys]
  | cons k ks ih =>
    simp only [List.cons_append, rowCmpKeys, List.map_cons, cmpKeys]
    cases cmpKey k.2.1 k.2.2 (r1 k.1) (r2 k.1) with
    | lt => rfl
    | gt => rfl
    | eq => exact ih

private theorem t1a_rowsSortedBy_prefix (ks1 ks2 : List WinSortKey) (rows : List (Row α))
    (h : rowsSortedBy (ks1 ++ ks2) rows) :
    rowsSortedBy ks1 rows := by
  unfold rowsSortedBy at h ⊢
  apply h.imp
  intro r1 r2 hne hgt
  apply hne
  rw [t1a_rowCmpKeys_append, hgt]

/-- **Soundness of Compatible Window Merging (`win.merge`):**
When `windowsShareSort w1 w2 = true`, sorting `rows` once by `mergedWindowSortKeys w1 w2`
simultaneously satisfies the partition & order requirements of both `w1` and `w2`. -/
theorem winMerge_prefixOrder_sound
    (w1 w2 : WindowSpec) (rows : List (Row α))
    (hshare : windowsShareSort w1 w2 = true)
    (hsorted : rowsSortedBy (mergedWindowSortKeys w1 w2) rows) :
    rowsSortedBy w1.sortKeys rows ∧ rowsSortedBy w2.sortKeys rows := by
  unfold windowsShareSort at hshare
  unfold mergedWindowSortKeys at hsorted
  cases h12 : winIsPrefixOf w1.sortKeys w2.sortKeys with
  | true =>
    simp only [h12, ↓reduceIte] at hsorted
    obtain ⟨rest, hEq⟩ := t1a_winIsPrefixOf_exists h12
    rw [hEq] at hsorted
    exact ⟨t1a_rowsSortedBy_prefix w1.sortKeys rest rows hsorted, by rw [hEq]; exact hsorted⟩
  | false =>
    simp only [h12, Bool.false_or] at hshare
    simp only [h12, Bool.false_eq_true, ↓reduceIte] at hsorted
    obtain ⟨rest, hEq⟩ := t1a_winIsPrefixOf_exists hshare
    rw [hEq] at hsorted
    exact ⟨by rw [hEq]; exact hsorted, t1a_rowsSortedBy_prefix w2.sortKeys rest rows hsorted⟩

/-- Within any partition of `rowsSortedBy w.sortKeys rows`, rows are ordered by `w.ordKeys`
(assuming reflexivity of `Scalar.order`). -/
theorem rowsSortedBy_partition_ord
    (hrefl : ∀ x : α, Scalar.order x x = .eq)
    (w : WindowSpec) (rows : List (Row α))
    (hsorted : rowsSortedBy w.sortKeys rows) :
    rows.Pairwise fun r1 r2 =>
      w.partKeys.map r1 = w.partKeys.map r2 → rowCmpKeys w.ordKeys r1 r2 ≠ .gt := by
  have hpart_eq : ∀ (pks : List String) (r1 r2 : Row α),
      pks.map r1 = pks.map r2 →
      rowCmpKeys (pks.map fun c => (c, .asc, .first)) r1 r2 = .eq := by
    intro pks
    induction pks with
    | nil => intros; simp [rowCmpKeys, cmpKeys]
    | cons c cs ih =>
      intro r1 r2 hEq
      simp only [List.map_cons, List.cons.injEq] at hEq
      simp only [List.map_cons, rowCmpKeys, cmpKeys, hEq.1]
      have hcell : cmpKey .asc .first (r2 c) (r2 c) = .eq := by
        cases r2 c with
        | none => rfl
        | some v => simp [cmpKey, hrefl v]
      rw [hcell]
      exact ih r1 r2 hEq.2
  unfold rowsSortedBy WindowSpec.sortKeys at hsorted
  apply hsorted.imp
  intro r1 r2 hne hpart
  rw [t1a_rowCmpKeys_append, hpart_eq w.partKeys r1 r2 hpart] at hne
  exact hne

/-- **Soundness of Constant Partition-Key Pruning (`win.merge`):**
Dropping a column that is constant across `rows` from `PARTITION BY` leaves `evalWindowAgg`
identical. -/
theorem winPruneConstPartKey_sound
    (rows : List (Row α)) (partCols : List String) (constCol : String)
    (winFn : Option (AggFn × String)) (winAlias : String)
    (hconst : ∀ r1 ∈ rows, ∀ r2 ∈ rows, r1 constCol = r2 constCol) :
    evalWindowAgg rows (partCols.filter (· != constCol)) winFn winAlias =
      evalWindowAgg rows partCols winFn winAlias := by
  unfold evalWindowAgg
  apply List.map_congr_left
  intro r hr
  have hfilt : rows.filter (fun r' => (partCols.filter (· != constCol)).map r' ==
      (partCols.filter (· != constCol)).map r) =
      rows.filter (fun r' => partCols.map r' == partCols.map r) := by
    apply List.filter_congr
    intro r' hr'
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    have hiff : (partCols.filter (· != constCol)).map r' =
        (partCols.filter (· != constCol)).map r ↔
        partCols.map r' = partCols.map r := by
      have aux : ∀ cs : List String,
          (cs.filter (· != constCol)).map r' = (cs.filter (· != constCol)).map r ↔
          cs.map r' = cs.map r := by
        intro cs
        induction cs with
        | nil => simp
        | cons c rest ih =>
          simp only [List.filter_cons, List.map_cons]
          by_cases hc : c = constCol
          · subst hc
            simp only [bne_self_eq_false, List.cons.injEq, hconst r' hr' r hr, true_and]
            exact ih
          · have hbne : (c != constCol) = true := bne_iff_ne.mpr hc
            simp only [hbne, ↓reduceIte, List.map_cons, List.cons.injEq]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩
      exact aux partCols
    exact hiff
  dsimp only
  rw [hfilt]

end WindowMerge

/-! ## 4. `setop.intersect-except-join`: `INTERSECT ALL` & `EXCEPT ALL` via `ROW_NUMBER()` -/

section SetOpRowNum
variable {β : Type} [DecidableEq β]

/-- Exact SQL `INTERSECT ALL` bag semantics: multiplicity of `x` is
`min (xs.count x) (ys.count x)`. -/
def bagIntersectAll : List β → List β → List β
  | [], _ => []
  | x :: xs, ys =>
    if ys.contains x then
      x :: bagIntersectAll xs (ys.erase x)
    else
      bagIntersectAll xs ys

/-- Exact SQL `EXCEPT ALL` bag semantics: multiplicity of `x` is
`xs.count x - ys.count x`. -/
def bagExceptAll : List β → List β → List β
  | [], _ => []
  | x :: xs, ys =>
    if ys.contains x then
      bagExceptAll xs (ys.erase x)
    else
      x :: bagExceptAll xs ys

private def t1aTagWithRowNumAux (seen : List β) : List β → List (β × Nat)
  | [] => []
  | x :: xs => (x, seen.count x + 1) :: t1aTagWithRowNumAux (x :: seen) xs

/-- Tag each occurrence of `x` in `xs` with its 1-based `ROW_NUMBER() OVER (PARTITION BY x)`:
`1, 2, ..., xs.count x`. -/
def tagWithRowNum (xs : List β) : List (β × Nat) :=
  t1aTagWithRowNumAux [] xs

theorem count_bagIntersectAll (xs ys : List β) (z : β) :
    (bagIntersectAll xs ys).count z = min (xs.count z) (ys.count z) := by
  induction xs generalizing ys with
  | nil => simp [bagIntersectAll]
  | cons x xs ih =>
    simp only [bagIntersectAll]
    split
    · rename_i hmem
      have hIn : x ∈ ys := List.contains_iff_mem.mp hmem
      rw [List.count_cons, ih (ys.erase x), List.count_cons]
      by_cases hzx : x = z
      · subst hzx
        have hpos : 0 < ys.count x := List.count_pos_iff.mpr hIn
        rw [List.count_erase_self]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hne : (x == z) = false := beq_false_of_ne hzx
        rw [List.count_erase_of_ne (Ne.symm hzx)]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · rename_i hnot
      have hNotIn : x ∉ ys := fun h => hnot (List.contains_iff_mem.mpr h)
      rw [ih ys, List.count_cons]
      by_cases hzx : x = z
      · subst hzx
        have hzero : ys.count x = 0 := List.count_eq_zero.mpr hNotIn
        simp [hzero]
      · have hne : (x == z) = false := beq_false_of_ne hzx
        simp [hne]

theorem count_bagExceptAll (xs ys : List β) (z : β) :
    (bagExceptAll xs ys).count z = xs.count z - ys.count z := by
  induction xs generalizing ys with
  | nil => simp [bagExceptAll]
  | cons x xs ih =>
    simp only [bagExceptAll]
    split
    · rename_i hmem
      have hIn : x ∈ ys := List.contains_iff_mem.mp hmem
      rw [ih (ys.erase x), List.count_cons]
      by_cases hzx : x = z
      · subst hzx
        have hpos : 0 < ys.count x := List.count_pos_iff.mpr hIn
        rw [List.count_erase_self]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hne : (x == z) = false := beq_false_of_ne hzx
        rw [List.count_erase_of_ne (Ne.symm hzx)]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · rename_i hnot
      have hNotIn : x ∉ ys := fun h => hnot (List.contains_iff_mem.mpr h)
      rw [List.count_cons, ih ys, List.count_cons]
      by_cases hzx : x = z
      · subst hzx
        have hzero : ys.count x = 0 := List.count_eq_zero.mpr hNotIn
        simp [hzero]
      · have hne : (x == z) = false := beq_false_of_ne hzx
        simp [hne]

private theorem t1a_mem_tagWithRowNumAux (seen xs : List β) (z : β) (k : Nat) :
    (z, k) ∈ t1aTagWithRowNumAux seen xs ↔
      seen.count z < k ∧ k ≤ seen.count z + xs.count z := by
  induction xs generalizing seen with
  | nil =>
    simp only [t1aTagWithRowNumAux, List.not_mem_nil, List.count_nil, Nat.add_zero, false_iff]
    omega
  | cons x xs ih =>
    simp only [t1aTagWithRowNumAux, List.mem_cons, Prod.mk.injEq, ih (x :: seen), List.count_cons]
    by_cases hzx : z = x
    · subst hzx
      simp only [beq_self_eq_true, ↓reduceIte, true_and]
      omega
    · have hne : (x == z) = false := beq_false_of_ne (Ne.symm hzx)
      simp [hzx, hne]

theorem mem_tagWithRowNum (xs : List β) (z : β) (k : Nat) :
    (z, k) ∈ tagWithRowNum xs ↔ 1 ≤ k ∧ k ≤ xs.count z := by
  unfold tagWithRowNum
  rw [t1a_mem_tagWithRowNumAux]
  simp only [List.count_nil, Nat.zero_add]
  omega

private theorem t1a_map_fst_tagWithRowNumAux (seen xs : List β) :
    (t1aTagWithRowNumAux seen xs).map Prod.fst = xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih => simp [t1aTagWithRowNumAux, ih]

theorem map_fst_tagWithRowNum (xs : List β) :
    (tagWithRowNum xs).map Prod.fst = xs :=
  t1a_map_fst_tagWithRowNumAux [] xs

private theorem t1a_count_semiJoinAux (ys seen xs : List β) (z : β) :
    (((t1aTagWithRowNumAux seen xs).filter (fun p => decide (p ∈ tagWithRowNum ys))).map
        Prod.fst).count z =
      min (seen.count z + xs.count z) (ys.count z) - min (seen.count z) (ys.count z) := by
  induction xs generalizing seen with
  | nil =>
    simp [t1aTagWithRowNumAux]
  | cons x xs ih =>
    simp only [t1aTagWithRowNumAux, List.filter_cons]
    by_cases hmem : (x, seen.count x + 1) ∈ tagWithRowNum ys
    · simp only [decide_eq_true hmem, ↓reduceIte, List.map_cons, List.count_cons, ih (x :: seen)]
      rw [mem_tagWithRowNum] at hmem
      by_cases hxz : x = z
      · subst hxz
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hne : (x == z) = false := beq_false_of_ne hxz
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte, ih (x :: seen),
        List.count_cons]
      rw [mem_tagWithRowNum] at hmem
      by_cases hxz : x = z
      · subst hxz
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hne : (x == z) = false := beq_false_of_ne hxz
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem t1a_count_filter_partition {γ : Type} (f : γ → β) (P : γ → Bool)
    (l : List γ) (z : β) :
    ((l.filter P).map f).count z + ((l.filter (fun p => !P p)).map f).count z =
      (l.map f).count z := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons, List.map_cons]
    cases hPa : P a with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.count_cons]
      omega
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.count_cons]
      omega

/-- **Soundness of `INTERSECT ALL` via `ROW_NUMBER()` Semi-Join (`setop.intersect-except-join`):**
Tagging `xs` and `ys` with `ROW_NUMBER()` and semi-joining produces exact multiplicity
`min (xs.count x) (ys.count x)`. -/
theorem intersectAll_eq_rowNumSemiJoin (xs ys : List β) (x : β) :
    (((tagWithRowNum xs).filter (fun p => decide (p ∈ tagWithRowNum ys))).map Prod.fst).count x =
      min (xs.count x) (ys.count x) := by
  change (((t1aTagWithRowNumAux [] xs).filter (fun p => decide (p ∈ tagWithRowNum ys))).map
      Prod.fst).count x = _
  rw [t1a_count_semiJoinAux]
  simp

/-- Equivalence with `bagIntersectAll` (bag/permutation equality). -/
theorem intersectAll_perm_rowNumSemiJoin (xs ys : List β) :
    (((tagWithRowNum xs).filter (fun p => decide (p ∈ tagWithRowNum ys))).map Prod.fst).Perm
      (bagIntersectAll xs ys) := by
  rw [List.perm_iff_count]
  intro x
  rw [intersectAll_eq_rowNumSemiJoin, count_bagIntersectAll]

/-- **Soundness of `EXCEPT ALL` via `ROW_NUMBER()` Anti-Join (`setop.intersect-except-join`):**
Tagging `xs` and `ys` with `ROW_NUMBER()` and anti-joining produces exact multiplicity
`xs.count x - ys.count x`. -/
theorem exceptAll_eq_rowNumAntiJoin (xs ys : List β) (x : β) :
    (((tagWithRowNum xs).filter (fun p => !decide (p ∈ tagWithRowNum ys))).map Prod.fst).count x =
      xs.count x - ys.count x := by
  have hpart := t1a_count_filter_partition Prod.fst (fun p => decide (p ∈ tagWithRowNum ys))
    (tagWithRowNum xs) x
  rw [map_fst_tagWithRowNum, intersectAll_eq_rowNumSemiJoin] at hpart
  omega

/-- Equivalence with `bagExceptAll` (bag/permutation equality). -/
theorem exceptAll_perm_rowNumAntiJoin (xs ys : List β) :
    (((tagWithRowNum xs).filter (fun p => !decide (p ∈ tagWithRowNum ys))).map Prod.fst).Perm
      (bagExceptAll xs ys) := by
  rw [List.perm_iff_count]
  intro x
  rw [exceptAll_eq_rowNumAntiJoin, count_bagExceptAll]

end SetOpRowNum

end CypherLean.Sql
