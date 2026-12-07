import CypherLean.Materialize.FlinkIR

/-!
# Formal Soundness Proofs for Materialization Optimizations (`mat.*`)

All theorems in this file are proved with zero `sorry` and zero warnings:

1. **`mat.stream-semijoin`**:
   - `upsertAggCount`: Flink `upsertAgg` producing one `(key, count)` row per distinct key
     with `count > 0`.
   - `streamSemijoin_exists_sound`: inner-joining `left` with `upsertAggCount child key`
     (discarding right columns) produces the exact same rows (with identical multiplicities
     and order) as filtering `left` by `∃ r ∈ child, key r = leftKey l`.
   - `streamAntijoin_notExists_sound`: left-joining `left` with `upsertAggCount child key`
     and filtering `right = none` produces the exact same rows as filtering `left` by
     `¬ ∃ r ∈ child, key r = leftKey l`.

2. **`mat.param-sink`**:
   - `paramSink_eq_sound`: equality parameter (`col = $p`) — grouping the sink by
     `(groupKey, col)` and filtering the residual by `col = $p` equals filtering the
     source by `col = $p` before grouping by `groupKey`.
   - `paramSink_optEq_sound`: optional equality parameter (`$p IS NULL OR col = $p`) —
     grouping by `(groupKey, col)` and rolling up in the residual when `$p IS NULL`
     equals filtering by `$p IS NULL OR col = $p` before grouping (for decomposable aggs).
   - `isTimeBucketRollupSafe`: explicit safety guard returning `true` for decomposable
     aggregates (`countStar`, `sum`, `min`, `max`) and `false` for `countDistinct`.
   - `paramSink_timeBucket_sound`: time-bucketed parameter (`ts >= $bound`) — grouping by
     `(groupKey, winStart ts sz)` and rolling up buckets `b ≥ winStart bound sz` equals
     filtering by `ts ≥ bound` before grouping whenever `bound` is bucket-aligned and
     `isTimeBucketRollupSafe agg = true`.
   - `paramSink_timeBucket_distinct_counterexample`: concrete counterexample proving
     `COUNT(DISTINCT)` double-counts across time buckets, formally justifying the guard.

3. **`mat.residual-agg-factor`**:
   - `residualLeftJoinCount_sound` & `residualLeftJoinSum_sound`: computing
     `SELECT l.pk, COUNT(r.id) / SUM(r.v) FROM left l LEFT JOIN right r ON l.pk = r.fk GROUP BY l.pk`
     (when `left` has unique `pk`) equals `left` left-joined with `upsertAgg(right, r.fk, COUNT/SUM)`
     and `COALESCE(agg, 0)`.

4. **`mat.batch-rollup`**:
   - `batchJsonbRollup_sound`: pre-aggregating `child` rows per `key` into a list/JSONB array
     `jsonbRollup child key k` and unrolling over any duplicate-free batch `ids : List κ`
     yields the exact same multiset of rows (`List.Perm`) as filtering `child` by `key r ∈ ids`.
   - `batchJsonbRollup_parentJoin_sound`: joining `parent` with `upsertAggRollup child childKey`
     and unrolling each matched array produces the exact same rows (equal lists) as joining
     `parent` directly with `child` on `childKey c = parentKey p`.
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-! ## Private `groupBy` & Aggregate Helpers -/

private theorem mp_filter_append_filter_not_perm {β : Type _} (p : β → Bool) :
    ∀ xs : List β, (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs
  | [] => .nil
  | x :: xs => by
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle (l₁ := xs.filter p) (a := x) (l₂ := xs.filter (fun y => !p y))).trans
        (List.Perm.cons x (mp_filter_append_filter_not_perm p xs))
    · simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact List.Perm.cons x (mp_filter_append_filter_not_perm p xs)

private theorem mp_groupBy_flatten_perm {β κ : Type} [DecidableEq κ] (key : β → κ) (xs : List β) :
    (groupBy key xs).flatten.Perm xs := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n → (groupBy key xs).flatten.Perm xs := by
    intro n; induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy, List.flatten_cons, List.cons_append]
        have hlt : (rest.filter (fun y => !decide (key y = key x))).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
        have hih := ih _ hlt
        have hpart : (rest.filter (fun y => decide (key y = key x)) ++
            rest.filter (fun y => !decide (key y = key x))).Perm rest :=
          mp_filter_append_filter_not_perm (fun y => decide (key y = key x)) rest
        exact List.Perm.cons x ((List.Perm.append_left _ hih).trans hpart)
  exact aux xs.length xs (Nat.le_refl _)

private theorem mp_groupBy_filter_of_key_inv {β κ : Type} [DecidableEq κ]
    (key : β → κ) (p : β → Bool) (hinv : ∀ x y, key x = key y → p x = p y) (xs : List β) :
    groupBy key (xs.filter p) =
      (groupBy key xs).filter (fun g => match g with | [] => false | x :: _ => p x) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      groupBy key (xs.filter p) =
        (groupBy key xs).filter (fun g => match g with | [] => false | x :: _ => p x) := by
    intro n
    induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        have hlt : (rest.filter (fun y => !decide (key y = key x))).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
        cases hpx : p x with
        | true =>
          simp only [List.filter_cons, hpx, ↓reduceIte, groupBy]
          have hsame : (rest.filter p).filter (fun y => decide (key y = key x)) =
              rest.filter (fun y => decide (key y = key x)) := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro y _
            cases hky : decide (key y = key x)
            · simp
            · have heq : key y = key x := of_decide_eq_true hky
              simp [hinv y x heq, hpx]
          have hdiff : (rest.filter p).filter (fun y => !decide (key y = key x)) =
              (rest.filter (fun y => !decide (key y = key x))).filter p := by
            rw [List.filter_filter, List.filter_filter]
            apply List.filter_congr
            intro y _; exact Bool.and_comm _ _
          rw [hsame, hdiff, ih _ hlt]
        | false =>
          simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, groupBy]
          rw [← ih _ hlt]
          congr 1
          rw [List.filter_filter]
          apply List.filter_congr
          intro y _
          cases hpy : p y
          · simp
          · have hne : key y ≠ key x := by
              intro heq
              have := hinv y x heq
              rw [hpy, hpx] at this
              cases this
            simp [hne]
  exact aux xs.length xs (Nat.le_refl _)

private theorem mp_groupBy_single_key {β κ : Type} [DecidableEq κ]
    (key : β → κ) (xs : List β) (k : κ) :
    (groupBy key xs).filter (fun g => match g with | [] => false | x :: _ => decide (key x = k)) =
      match xs.filter (fun x => decide (key x = k)) with
      | [] => []
      | y :: ys => [y :: ys] := by
  rw [← mp_groupBy_filter_of_key_inv key (fun x => decide (key x = k))
    (fun x y h => by simp [h]) xs]
  cases hflt : xs.filter (fun x => decide (key x = k)) with
  | nil => simp [groupBy]
  | cons y ys =>
    have hy : key y = k := by
      have hmem : y ∈ xs.filter (fun x => decide (key x = k)) := by rw [hflt]; simp
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    have hys : ∀ z ∈ ys, key z = k := by
      intro z hz
      have hmem : z ∈ xs.filter (fun x => decide (key x = k)) := by rw [hflt]; simp [hz]
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    simp only [groupBy]
    have h1 : ys.filter (fun z => decide (key z = key y)) = ys :=
      List.filter_eq_self.mpr fun z hz => decide_eq_true ((hys z hz).trans hy.symm)
    have h2 : ys.filter (fun z => !decide (key z = key y)) = [] :=
      List.filter_eq_nil_iff.mpr fun z hz => by
        simp [(hys z hz).trans hy.symm]
    rw [h1, h2]
    simp [groupBy]

private def mp_mapGroups {β κ γ : Type} [DecidableEq κ]
    (key : β → κ) (f : List β → γ) (xs : List β) : List (κ × γ) :=
  (groupBy key xs).filterMap fun grp =>
    match grp with
    | [] => none
    | x :: _ => some (key x, f grp)

private theorem mp_mapGroups_filter_key {β κ γ : Type} [DecidableEq κ]
    (key : β → κ) (f : List β → γ) (xs : List β) (k : κ) :
    (mp_mapGroups key f xs).filter (fun p => decide (p.1 = k)) =
      match xs.filter (fun x => decide (key x = k)) with
      | [] => []
      | y :: ys => [(k, f (y :: ys))] := by
  unfold mp_mapGroups
  have hcomm : ∀ (gs : List (List β)),
      (gs.filterMap (fun g => match g with | [] => none | x :: _ => some (key x, f g))).filter
          (fun p => decide (p.1 = k)) =
      (gs.filter (fun g => match g with | [] => false | x :: _ => decide (key x = k))).filterMap
          (fun g => match g with | [] => none | x :: _ => some (key x, f g)) := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g rest ih =>
      cases g with
      | nil => simp [ih]
      | cons x xs' =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases hkx : key x = k
        · simp [hkx, ih]
        · simp [hkx, ih]
  rw [hcomm, mp_groupBy_single_key]
  cases hflt : xs.filter (fun x => decide (key x = k)) with
  | nil => rfl
  | cons y ys =>
    have hy : key y = k := by
      have hmem : y ∈ xs.filter (fun x => decide (key x = k)) := by rw [hflt]; simp
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    simp [hy]

private theorem mp_int_list_sum_append (a b : List Int) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih]; omega

private theorem mp_int_list_sum_perm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem mp_flatMap_single_eq_filter {β γ : Type} (xs : List β) (p : β → Bool)
    (f : β → List γ) (g : β → γ)
    (h : ∀ x ∈ xs, f x = if p x then [g x] else []) :
    xs.flatMap f = (xs.filter p).map g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.filter_cons, h x (by simp)]
    cases hpx : p x <;> simp [ih (fun y hy => h y (by simp [hy]))]

/-! ## 1. `mat.stream-semijoin`: Upsert Count Semi-Join & Anti-Join -/

/-- Flink `upsertAgg` producing one `(key, count)` row per distinct key present in `child`
(with `count > 0`). -/
def upsertAggCount {α κ : Type} [DecidableEq κ]
    (child : List (Row α)) (key : Row α → κ) : List (κ × Nat) :=
  mp_mapGroups key List.length child

/-- Every row emitted by `upsertAggCount` has strictly positive count (`count > 0`). -/
theorem upsertAggCount_pos {α κ : Type} [DecidableEq κ]
    (child : List (Row α)) (key : Row α → κ) {k : κ} {c : Nat}
    (hmem : (k, c) ∈ upsertAggCount child key) : 0 < c := by
  unfold upsertAggCount mp_mapGroups at hmem
  rw [List.mem_filterMap] at hmem
  obtain ⟨grp, _, hEq⟩ := hmem
  cases grp with
  | nil => simp at hEq
  | cons r rs =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    rw [← hEq.2]
    exact Nat.succ_pos _

/-- Inner-joining `left` with `right : List (κ × Nat)` on `leftKey l = p.1`, discarding
the right-hand columns. -/
def semijoinInner {α κ : Type} [DecidableEq κ]
    (left : List (Row α)) (leftKey : Row α → κ) (right : List (κ × Nat)) : List (Row α) :=
  left.flatMap fun l =>
    (right.filter (fun p => decide (p.1 = leftKey l))).map (fun _ => l)

/-- Left-joining `left` with `right : List (κ × Nat)` on `leftKey l = p.1`. -/
def antijoinLeft {α κ : Type} [DecidableEq κ]
    (left : List (Row α)) (leftKey : Row α → κ)
    (right : List (κ × Nat)) : List (Row α × Option (κ × Nat)) :=
  left.flatMap fun l =>
    let ms := right.filter (fun p => decide (p.1 = leftKey l))
    if ms.isEmpty then [(l, none)]
    else ms.map (fun p => (l, some p))

/-- **`mat.stream-semijoin` (`EXISTS` Soundness)**:
Inner-joining `left` with `upsertAggCount child key` on `leftKey l = k` (discarding right
columns) produces the exact same rows — with identical multiplicities and order — as
filtering `left` by `∃ r ∈ child, key r = leftKey l`. -/
theorem streamSemijoin_exists_sound {α κ : Type} [DecidableEq κ]
    (left child : List (Row α)) (leftKey key : Row α → κ) :
    semijoinInner left leftKey (upsertAggCount child key) =
    left.filter (fun l => decide (∃ r ∈ child, key r = leftKey l)) := by
  unfold semijoinInner upsertAggCount
  have h := mp_flatMap_single_eq_filter left
    (fun l => decide (∃ r ∈ child, key r = leftKey l))
    (fun l => ((mp_mapGroups key List.length child).filter
      (fun p => decide (p.1 = leftKey l))).map (fun _ => l))
    id
  rw [h, List.map_id]
  intro l _
  rw [mp_mapGroups_filter_key]
  cases hflt : child.filter (fun r => decide (key r = leftKey l)) with
  | nil =>
    have hno : ¬ ∃ r ∈ child, key r = leftKey l := by
      rintro ⟨r, hr, hkr⟩
      have hmem : r ∈ child.filter (fun r => decide (key r = leftKey l)) :=
        List.mem_filter.mpr ⟨hr, decide_eq_true hkr⟩
      rw [hflt] at hmem
      cases hmem
    simp [hno]
  | cons y ys =>
    have hyes : ∃ r ∈ child, key r = leftKey l := by
      have hmem : y ∈ child.filter (fun r => decide (key r = leftKey l)) := by rw [hflt]; simp
      obtain ⟨hyIn, hyEq⟩ := List.mem_filter.mp hmem
      exact ⟨y, hyIn, of_decide_eq_true hyEq⟩
    simp [hyes]

/-- **`mat.stream-semijoin` (`NOT EXISTS` Anti-Join Soundness)**:
Left-joining `left` with `upsertAggCount child key` and filtering `right = none` produces
the exact same rows as filtering `left` by `¬ ∃ r ∈ child, key r = leftKey l`. -/
theorem streamAntijoin_notExists_sound {α κ : Type} [DecidableEq κ]
    (left child : List (Row α)) (leftKey key : Row α → κ) :
    ((antijoinLeft left leftKey (upsertAggCount child key)).filter
      (fun p => p.2.isNone)).map Prod.fst =
    left.filter (fun l => decide (¬ ∃ r ∈ child, key r = leftKey l)) := by
  unfold antijoinLeft upsertAggCount
  rw [List.filter_flatMap, List.map_flatMap]
  have h := mp_flatMap_single_eq_filter left
    (fun l => decide (¬ ∃ r ∈ child, key r = leftKey l))
    (fun l =>
      ((let ms := (mp_mapGroups key List.length child).filter (fun p => decide (p.1 = leftKey l))
        if ms.isEmpty then [(l, none)] else ms.map (fun p => (l, some p))).filter
        (fun p => p.2.isNone)).map Prod.fst)
    id
  rw [h, List.map_id]
  intro l _
  simp only [mp_mapGroups_filter_key]
  cases hflt : child.filter (fun r => decide (key r = leftKey l)) with
  | nil =>
    have hno : ¬ ∃ r ∈ child, key r = leftKey l := by
      rintro ⟨r, hr, hkr⟩
      have hmem : r ∈ child.filter (fun r => decide (key r = leftKey l)) :=
        List.mem_filter.mpr ⟨hr, decide_eq_true hkr⟩
      rw [hflt] at hmem
      cases hmem
    simp [hno]
  | cons y ys =>
    have hyes : ∃ r ∈ child, key r = leftKey l := by
      have hmem : y ∈ child.filter (fun r => decide (key r = leftKey l)) := by rw [hflt]; simp
      obtain ⟨hyIn, hyEq⟩ := List.mem_filter.mp hmem
      exact ⟨y, hyIn, of_decide_eq_true hyEq⟩
    simp [hyes]

/-! ## 2. `mat.param-sink`: Parameterized Sink Splits & Time-Bucket Rollup Guard -/

/-- Aggregate functions modeled for parameterized sink pre-aggregation and residual rollups. -/
inductive AggKind where
  | countStar
  | sum
  | min
  | max
  | countDistinct
  deriving Repr, DecidableEq

/-- Explicit safety guard for residual rollups across time buckets (and optional-param
partitions): returns `true` for decomposable aggregates (`COUNT(*)`, `SUM`, `MIN`, `MAX`)
and `false` for `COUNT(DISTINCT)` (which double-counts across buckets). -/
def isTimeBucketRollupSafe : AggKind → Bool
  | .countStar     => true
  | .sum           => true
  | .min           => true
  | .max           => true
  | .countDistinct => false

/-- Minimum of a list of integers (`none` if empty). -/
def mp_listMin? : List Int → Option Int
  | [] => none
  | x :: xs =>
    match mp_listMin? xs with
    | none => some x
    | some m => some (min x m)

/-- Maximum of a list of integers (`none` if empty). -/
def mp_listMax? : List Int → Option Int
  | [] => none
  | x :: xs =>
    match mp_listMax? xs with
    | none => some x
    | some m => some (max x m)

/-- Evaluate an aggregate function on a group of rows using value extractor `val`. -/
def evalAgg {β : Type} (agg : AggKind) (val : β → Int) (grp : List β) : Option Int :=
  match agg with
  | .countStar     => some (Int.ofNat grp.length)
  | .sum           => some (grp.map val).sum
  | .min           => mp_listMin? (grp.map val)
  | .max           => mp_listMax? (grp.map val)
  | .countDistinct => some (Int.ofNat (grp.map val).eraseDups.length)

/-- Roll up partial aggregate results from sub-groups / time buckets in PostgreSQL. -/
def rollupAgg (agg : AggKind) (partials : List (Option Int)) : Option Int :=
  match agg with
  | .countStar     => some (partials.filterMap id).sum
  | .sum           => some (partials.filterMap id).sum
  | .min           => mp_listMin? (partials.filterMap id)
  | .max           => mp_listMax? (partials.filterMap id)
  | .countDistinct => some (partials.filterMap id).sum

private theorem mp_listMin?_append (a b : List Int) :
    mp_listMin? (a ++ b) =
      match mp_listMin? a, mp_listMin? b with
      | none, y => y
      | x, none => x
      | some x, some y => some (min x y) := by
  induction a with
  | nil => simp [mp_listMin?]
  | cons x xs ih =>
    simp only [List.cons_append, mp_listMin?, ih]
    cases mp_listMin? xs with
    | none =>
      cases mp_listMin? b <;> simp
    | some m =>
      cases mp_listMin? b with
      | none => simp
      | some n =>
        simp only [Option.some.injEq]
        omega

private theorem mp_listMin?_perm {a b : List Int} (h : a.Perm b) :
    mp_listMin? a = mp_listMin? b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [mp_listMin?, ih]
  | swap x y l =>
    simp only [mp_listMin?]
    cases mp_listMin? l with
    | none => simp only [Option.some.injEq]; omega
    | some m => simp only [Option.some.injEq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem mp_listMax?_append (a b : List Int) :
    mp_listMax? (a ++ b) =
      match mp_listMax? a, mp_listMax? b with
      | none, y => y
      | x, none => x
      | some x, some y => some (max x y) := by
  induction a with
  | nil => simp [mp_listMax?]
  | cons x xs ih =>
    simp only [List.cons_append, mp_listMax?, ih]
    cases mp_listMax? xs with
    | none =>
      cases mp_listMax? b <;> simp
    | some m =>
      cases mp_listMax? b with
      | none => simp
      | some n =>
        simp only [Option.some.injEq]
        omega

private theorem mp_listMax?_perm {a b : List Int} (h : a.Perm b) :
    mp_listMax? a = mp_listMax? b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [mp_listMax?, ih]
  | swap x y l =>
    simp only [mp_listMax?]
    cases mp_listMax? l with
    | none => simp only [Option.some.injEq]; omega
    | some m => simp only [Option.some.injEq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem mp_evalAgg_perm {β : Type} {agg : AggKind}
    (hsafe : isTimeBucketRollupSafe agg = true) (val : β → Int) {xs ys : List β}
    (hperm : xs.Perm ys) :
    evalAgg agg val xs = evalAgg agg val ys := by
  cases agg with
  | countStar => simp [evalAgg, hperm.length_eq]
  | sum => simp [evalAgg, mp_int_list_sum_perm (hperm.map val)]
  | min => exact mp_listMin?_perm (hperm.map val)
  | max => exact mp_listMax?_perm (hperm.map val)
  | countDistinct => simp [isTimeBucketRollupSafe] at hsafe

private theorem mp_rollupAgg_flatten {β : Type} {agg : AggKind}
    (hsafe : isTimeBucketRollupSafe agg = true) (val : β → Int) (buckets : List (List β)) :
    rollupAgg agg (buckets.map (evalAgg agg val)) = evalAgg agg val buckets.flatten := by
  cases agg with
  | countStar =>
    induction buckets with
    | nil => rfl
    | cons b bs ih =>
      simp only [rollupAgg, evalAgg, List.map_cons, List.filterMap_cons, id,
        List.sum_cons, List.flatten_cons, List.length_append] at ih ⊢
      injection ih with ih'
      rw [ih']
      congr 1
  | sum =>
    induction buckets with
    | nil => rfl
    | cons b bs ih =>
      simp only [rollupAgg, evalAgg, List.map_cons, List.filterMap_cons, id,
        List.sum_cons, List.flatten_cons, List.map_append, mp_int_list_sum_append] at ih ⊢
      injection ih with ih'
      rw [ih']
  | min =>
    induction buckets with
    | nil => rfl
    | cons b bs ih =>
      simp only [rollupAgg, evalAgg, List.map_cons, List.filterMap_cons, id,
        List.flatten_cons, List.map_append, mp_listMin?_append] at ih ⊢
      cases hb : mp_listMin? (b.map val) with
      | none => simpa [hb] using ih
      | some m =>
        simp only [mp_listMin?, ih]
        cases mp_listMin? (bs.flatten.map val) <;> rfl
  | max =>
    induction buckets with
    | nil => rfl
    | cons b bs ih =>
      simp only [rollupAgg, evalAgg, List.map_cons, List.filterMap_cons, id,
        List.flatten_cons, List.map_append, mp_listMax?_append] at ih ⊢
      cases hb : mp_listMax? (b.map val) with
      | none => simpa [hb] using ih
      | some m =>
        simp only [mp_listMax?, ih]
        cases mp_listMax? (bs.flatten.map val) <;> rfl
  | countDistinct => simp [isTimeBucketRollupSafe] at hsafe

/-- Direct batch `GROUP BY gKey` with aggregate `agg`. -/
def directGroupAgg {β γ : Type} [DecidableEq γ]
    (rows : List β) (gKey : β → γ) (agg : AggKind) (val : β → Int) : List (γ × Option Int) :=
  (groupBy gKey rows).filterMap fun grp =>
    match grp with
    | [] => none
    | r :: _ => some (gKey r, evalAgg agg val grp)

/-- Parameterized sink: pre-aggregate by compound key `(gKey, pCol)`. -/
def paramSinkAgg {β γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (rows : List β) (gKey : β → γ) (pCol : β → δ) (agg : AggKind) (val : β → Int) :
    List (γ × δ × Option Int) :=
  (groupBy (fun r => (gKey r, pCol r)) rows).filterMap fun grp =>
    match grp with
    | [] => none
    | r :: _ => some (gKey r, pCol r, evalAgg agg val grp)

/-- Residual rollup over a parameterized sink (grouping by `gKey` and rolling up partial aggs). -/
def residualRollup {γ δ : Type} [DecidableEq γ]
    (sinkRows : List (γ × δ × Option Int)) (agg : AggKind) : List (γ × Option Int) :=
  (groupBy Prod.fst sinkRows).filterMap fun grp =>
    match grp with
    | [] => none
    | t :: _ => some (t.1, rollupAgg agg (grp.map (fun x => x.2.2)))

/-- **`mat.param-sink` (Equality Parameter `col = $p`)**:
Grouping the sink by `(groupKey, col)` and filtering the residual by `col = $p` produces
the exact same `(groupKey, agg)` rows as filtering the source by `col = $p` before
grouping by `groupKey` (valid for ALL aggregates, including `COUNT(DISTINCT)`!). -/
theorem paramSink_eq_sound {β γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (rows : List β) (gKey : β → γ) (pCol : β → δ) (agg : AggKind) (val : β → Int) (p : δ) :
    ((paramSinkAgg rows gKey pCol agg val).filter (fun t => decide (t.2.1 = p))).map
      (fun t => (t.1, t.2.2)) =
    directGroupAgg (rows.filter (fun r => decide (pCol r = p))) gKey agg val := by
  unfold paramSinkAgg directGroupAgg
  have hcomm : ∀ (gs : List (List β)),
      ((gs.filterMap (fun grp => match grp with
          | [] => none | r :: _ => some (gKey r, pCol r, evalAgg agg val grp))).filter
          (fun t => decide (t.2.1 = p))).map (fun t => (t.1, t.2.2)) =
      (gs.filter (fun grp => match grp with | [] => false | r :: _ => decide (pCol r = p))).filterMap
          (fun grp => match grp with | [] => none | r :: _ => some (gKey r, evalAgg agg val grp)) := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g rest ih =>
      cases g with
      | nil => simp [ih]
      | cons r rs =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases hp : pCol r = p
        · simp [hp, ih]
        · simp [hp, ih]
  rw [hcomm]
  rw [← mp_groupBy_filter_of_key_inv (fun r => (gKey r, pCol r)) (fun r => decide (pCol r = p))
    (fun x y h => by dsimp only at h ⊢; rw [(Prod.mk.inj h).2]) rows]
  congr 1
  apply groupBy_congr_key_iff
  intro x hx y hy
  have hpx : pCol x = p := of_decide_eq_true (List.mem_filter.mp hx).2
  have hpy : pCol y = p := of_decide_eq_true (List.mem_filter.mp hy).2
  simp [hpx, hpy]

private theorem mp_residualRollup_paramSinkAgg {β γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (rows : List β) (gKey : β → γ) (pCol : β → δ) {agg : AggKind}
    (hsafe : isTimeBucketRollupSafe agg = true) (val : β → Int) :
    residualRollup (paramSinkAgg rows gKey pCol agg val) agg =
    directGroupAgg rows gKey agg val := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      residualRollup (paramSinkAgg xs gKey pCol agg val) agg =
      directGroupAgg xs gKey agg val := by
    intro n
    induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [residualRollup, paramSinkAgg, directGroupAgg, groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [residualRollup, paramSinkAgg, directGroupAgg, groupBy]
      | cons r rest =>
        have hlt : (rest.filter (fun y => !decide (gKey y = gKey r))).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
        -- Split `paramSinkAgg (r :: rest)` by `t.1 = gKey r` vs `t.1 ≠ gKey r`.
        let sink := paramSinkAgg (r :: rest) gKey pCol agg val
        let sinkTail := (groupBy (fun y => (gKey y, pCol y))
          (rest.filter (fun y => !decide ((gKey y, pCol y) = (gKey r, pCol r))))).filterMap fun grp =>
            match grp with | [] => none | x :: _ => some (gKey x, pCol x, evalAgg agg val grp)
        have hsinkEq :
            sink = (gKey r, pCol r, evalAgg agg val (r :: rest.filter (fun y => decide ((gKey y, pCol y) = (gKey r, pCol r))))) :: sinkTail := by
          simp [sink, sinkTail, paramSinkAgg, groupBy]
        -- Filter `sink` by `t.1 = gKey r` equals `paramSinkAgg` of `((r :: rest).filter (gKey · = gKey r))`.
        have hfilterSink : ∀ (P : γ → Bool),
            sink.filter (fun t => P t.1) =
            paramSinkAgg ((r :: rest).filter (fun y => P (gKey y))) gKey pCol agg val := by
          intro P
          unfold sink paramSinkAgg
          have hcomm : ∀ (gs : List (List β)),
              (gs.filterMap (fun grp => match grp with
                  | [] => none | x :: _ => some (gKey x, pCol x, evalAgg agg val grp))).filter
                  (fun t => P t.1) =
              (gs.filter (fun grp => match grp with | [] => false | x :: _ => P (gKey x))).filterMap
                  (fun grp => match grp with
                    | [] => none | x :: _ => some (gKey x, pCol x, evalAgg agg val grp)) := by
            intro gs
            induction gs with
            | nil => rfl
            | cons g gs' ihg =>
              cases g with
              | nil => simp [ihg]
              | cons x xs' =>
                simp only [List.filterMap_cons, List.filter_cons]
                by_cases hpx : P (gKey x) = true
                · simp [hpx, ihg]
                · simp [hpx, ihg]
          rw [hcomm, ← mp_groupBy_filter_of_key_inv (fun y => (gKey y, pCol y))
            (fun y => P (gKey y)) (fun x y h => by dsimp only at h ⊢; rw [(Prod.mk.inj h).1]) (r :: rest)]
        -- Compute the head and tail of `groupBy Prod.fst sink`.
        have hsame : sink.filter (fun t => decide (t.1 = gKey r)) =
            (gKey r, pCol r, evalAgg agg val (r :: rest.filter (fun y => decide ((gKey y, pCol y) = (gKey r, pCol r))))) ::
              sinkTail.filter (fun t => decide (t.1 = gKey r)) := by
          rw [hsinkEq]; simp
        have hdiff : sink.filter (fun t => !decide (t.1 = gKey r)) =
            sinkTail.filter (fun t => !decide (t.1 = gKey r)) := by
          rw [hsinkEq]; simp
        have hdiffEq : sinkTail.filter (fun t => !decide (t.1 = gKey r)) =
            paramSinkAgg (rest.filter (fun y => !decide (gKey y = gKey r))) gKey pCol agg val := by
          rw [← hdiff, hfilterSink (fun k => !decide (k = gKey r))]
          simp
        -- Compute the rolled-up value for the `gKey r` group.
        have hrollupHead :
            rollupAgg agg
              ((sink.filter (fun t => decide (t.1 = gKey r))).map (fun x => x.2.2)) =
            evalAgg agg val (r :: rest.filter (fun y => decide (gKey y = gKey r))) := by
          rw [hfilterSink (fun k => decide (k = gKey r))]
          have hfltEq : (r :: rest).filter (fun y => decide (gKey y = gKey r)) =
              r :: rest.filter (fun y => decide (gKey y = gKey r)) := by simp
          rw [hfltEq]
          generalize (r :: rest.filter (fun y => decide (gKey y = gKey r))) = grpR
          unfold paramSinkAgg
          have hmap : ∀ (gs : List (List β)), (∀ g ∈ gs, g ≠ []) →
              (gs.filterMap (fun grp => match grp with
                | [] => none | x :: _ => some (gKey x, pCol x, evalAgg agg val grp))).map
                (fun x => x.2.2) =
              gs.map (evalAgg agg val) := by
            intro gs hne
            induction gs with
            | nil => rfl
            | cons g gs' ihg =>
              cases g with
              | nil => exact absurd rfl (hne [] (by simp))
              | cons x xs' =>
                simp [ihg (fun g' hg' => hne g' (by simp [hg']))]
          rw [hmap (groupBy (fun y => (gKey y, pCol y)) grpR)
            (fun g hg => groupBy_nonempty _ _ g hg)]
          rw [mp_rollupAgg_flatten hsafe val]
          exact mp_evalAgg_perm hsafe val (mp_groupBy_flatten_perm _ grpR)
        -- Assemble LHS and RHS.
        change residualRollup sink agg = directGroupAgg (r :: rest) gKey agg val
        unfold residualRollup directGroupAgg
        rw [hsinkEq]
        simp only [groupBy, List.filterMap_cons, hdiffEq]
        congr 1
        · congr 1
          rw [← hsame]
          exact hrollupHead
        · exact ih _ hlt
  exact aux rows.length rows (Nat.le_refl _)

/-- Residual query for an optional equality parameter (`$p IS NULL OR col = $p`):
- `some p`: filters the parameterized sink by `col = p` (no rollup needed).
- `none`: rolls up all `col` slices per `gKey` using `rollupAgg`. -/
def residualOptEq {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (sinkRows : List (γ × δ × Option Int)) (agg : AggKind) (p? : Option δ) :
    List (γ × Option Int) :=
  match p? with
  | some p =>
    (sinkRows.filter (fun t => decide (t.2.1 = p))).map (fun t => (t.1, t.2.2))
  | none =>
    residualRollup sinkRows agg

/-- **`mat.param-sink` (Optional Equality Parameter `$p IS NULL OR col = $p`)**:
Grouping the sink by `(groupKey, col)` and either filtering by `col = $p` (when `$p` is
non-null) or rolling up across `col` in the residual (when `$p IS NULL`) produces the exact
same `(groupKey, agg)` rows as filtering the source by `$p IS NULL OR col = $p` before
grouping by `groupKey`. -/
theorem paramSink_optEq_sound {β γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    (rows : List β) (gKey : β → γ) (pCol : β → δ) {agg : AggKind}
    (hsafe : isTimeBucketRollupSafe agg = true) (val : β → Int) (p? : Option δ) :
    residualOptEq (paramSinkAgg rows gKey pCol agg val) agg p? =
    directGroupAgg
      (rows.filter (fun r => match p? with | none => true | some p => decide (pCol r = p)))
      gKey agg val := by
  cases p? with
  | some p =>
    exact paramSink_eq_sound rows gKey pCol agg val p
  | none =>
    simp only [residualOptEq]
    rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
    exact mp_residualRollup_paramSinkAgg rows gKey pCol hsafe val

private theorem mp_winStart_ge_iff_of_aligned {sz : Nat} (hsz : 0 < sz)
    {bound : Int} (hAligned : winStart bound sz = bound) (t : Int) :
    bound ≤ winStart t sz ↔ bound ≤ t := by
  have hne : (sz == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hpos : (0 : Int) < Int.ofNat sz := Int.ofNat_pos.mpr hsz
  have hle_t : winStart t sz ≤ t := by
    have hmod_nonneg : 0 ≤ t.emod (Int.ofNat sz) := Int.emod_nonneg t (by omega)
    have hdiv : t.ediv (Int.ofNat sz) * Int.ofNat sz + t.emod (Int.ofNat sz) = t := by
      rw [Int.mul_comm]; exact Int.ediv_add_emod t (Int.ofNat sz)
    simp only [winStart, hne, ↓reduceIte]
    omega
  constructor
  · intro h; omega
  · intro hbt
    have hq : bound.ediv (Int.ofNat sz) ≤ t.ediv (Int.ofNat sz) :=
      Int.ediv_le_ediv hpos hbt
    have hmul : bound.ediv (Int.ofNat sz) * Int.ofNat sz ≤ t.ediv (Int.ofNat sz) * Int.ofNat sz :=
      Int.mul_le_mul_of_nonneg_right hq (by omega)
    have hba : bound.ediv (Int.ofNat sz) * Int.ofNat sz = bound := by
      simpa [winStart, hne] using hAligned
    have hwt : winStart t sz = t.ediv (Int.ofNat sz) * Int.ofNat sz := by
      simp [winStart, hne]
    omega

/-- **`mat.param-sink` (Time-Bucketed Parameter `ts >= $bound`)**:
Grouping the sink by `(groupKey, winStart ts sz)` and rolling up buckets `b ≥ winStart bound sz`
in PostgreSQL produces the exact same `(groupKey, agg)` rows as filtering by `ts ≥ bound`
before grouping by `groupKey`, whenever `sz > 0`, `bound` is bucket-aligned
(`winStart bound sz = bound`), and `isTimeBucketRollupSafe agg = true`. -/
theorem paramSink_timeBucket_sound {β γ : Type} [DecidableEq γ]
    (rows : List β) (gKey : β → γ) (ts : β → Int) (sz : Nat) (hsz : 0 < sz)
    (bound : Int) (hAligned : winStart bound sz = bound)
    {agg : AggKind} (hsafe : isTimeBucketRollupSafe agg = true) (val : β → Int) :
    residualRollup
      ((paramSinkAgg rows gKey (fun r => winStart (ts r) sz) agg val).filter
        (fun t => decide (winStart bound sz ≤ t.2.1))) agg =
    directGroupAgg (rows.filter (fun r => decide (bound ≤ ts r))) gKey agg val := by
  have hfltSink :
      (paramSinkAgg rows gKey (fun r => winStart (ts r) sz) agg val).filter
        (fun t => decide (winStart bound sz ≤ t.2.1)) =
      paramSinkAgg (rows.filter (fun r => decide (bound ≤ ts r)))
        gKey (fun r => winStart (ts r) sz) agg val := by
    unfold paramSinkAgg
    have hcomm : ∀ (gs : List (List β)),
        (gs.filterMap (fun grp => match grp with
            | [] => none | r :: _ => some (gKey r, winStart (ts r) sz, evalAgg agg val grp))).filter
            (fun t => decide (winStart bound sz ≤ t.2.1)) =
        (gs.filter (fun grp => match grp with
            | [] => false | r :: _ => decide (winStart bound sz ≤ winStart (ts r) sz))).filterMap
            (fun grp => match grp with
              | [] => none | r :: _ => some (gKey r, winStart (ts r) sz, evalAgg agg val grp)) := by
      intro gs
      induction gs with
      | nil => rfl
      | cons g rest ih =>
        cases g with
        | nil => simp [ih]
        | cons r rs =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases hle : winStart bound sz ≤ winStart (ts r) sz
          · simp [hle, ih]
          · simp [hle, ih]
    rw [hcomm]
    rw [← mp_groupBy_filter_of_key_inv (fun r => (gKey r, winStart (ts r) sz))
      (fun r => decide (winStart bound sz ≤ winStart (ts r) sz))
      (fun x y h => by dsimp only at h ⊢; rw [(Prod.mk.inj h).2]) rows]
    congr 2
    apply List.filter_congr
    intro r _
    rw [hAligned]
    exact decide_eq_decide.mpr (mp_winStart_ge_iff_of_aligned hsz hAligned (ts r))
  rw [hfltSink]
  exact mp_residualRollup_paramSinkAgg _ gKey (fun r => winStart (ts r) sz) hsafe val

/-- **`mat.param-sink` (`COUNT(DISTINCT)` Counterexample)**:
Formally justifies `isTimeBucketRollupSafe .countDistinct = false`:
Two rows in the same group with the *same* value (`42`) falling in different time buckets
(`ts = 0` and `ts = 10` with bucket size `10`, `bound = 0`) yield `COUNT(DISTINCT) = 1`
per bucket, so rolling up across buckets produces `2 ≠ 1`. -/
theorem paramSink_timeBucket_distinct_counterexample :
    isTimeBucketRollupSafe .countDistinct = false ∧
    let rows : List (Int × Int) := [(0, 42), (10, 42)]
    let gKey : Int × Int → Nat := fun _ => 0
    let ts : Int × Int → Int := Prod.fst
    let val : Int × Int → Int := Prod.snd
    let sz : Nat := 10
    let bound : Int := 0
    residualRollup
      ((paramSinkAgg rows gKey (fun r => winStart (ts r) sz) .countDistinct val).filter
        (fun t => decide (winStart bound sz ≤ t.2.1))) .countDistinct ≠
    directGroupAgg (rows.filter (fun r => decide (bound ≤ ts r))) gKey .countDistinct val := by
  refine ⟨rfl, ?_⟩
  have hWin0 : winStart 0 10 = 0 := rfl
  have hWin10 : winStart 10 10 = 10 := rfl
  have hL :
      residualRollup
        ((paramSinkAgg ([(0, 42), (10, 42)] : List (Int × Int)) (fun _ => (0 : Nat))
            (fun r => winStart r.1 10) .countDistinct Prod.snd).filter
          (fun t => decide (winStart 0 10 ≤ t.2.1))) .countDistinct =
      [(0, some 2)] := by
    have hE1 : ([42] : List Int).eraseDups = [42] := rfl
    unfold paramSinkAgg residualRollup
    simp [groupBy, hWin0, hWin10, evalAgg, rollupAgg, hE1]
  have hR :
      directGroupAgg
        (([(0, 42), (10, 42)] : List (Int × Int)).filter (fun r => decide (0 ≤ r.1)))
        (fun _ => (0 : Nat)) .countDistinct Prod.snd =
      [(0, some 1)] := by
    have hE2 : ([42, 42] : List Int).eraseDups = [42] := rfl
    unfold directGroupAgg
    simp [groupBy, evalAgg, hE2]
  dsimp only
  rw [hL, hR]
  decide

/-! ## 3. `mat.residual-agg-factor`: Factoring `LEFT JOIN` + `GROUP BY l.pk` Aggregates -/

/-- Standard SQL `LEFT JOIN` between `left` and `right` on `rKey r = lKey l`. -/
def leftJoinRows {α β κ : Type} [DecidableEq κ]
    (left : List α) (right : List β) (lKey : α → κ) (rKey : β → κ) : List (α × Option β) :=
  left.flatMap fun l =>
    let ms := right.filter (fun r => decide (rKey r = lKey l))
    if ms.isEmpty then [(l, none)]
    else ms.map (fun r => (l, some r))

/-- Flink `upsertAgg` computing `SUM(val r)` per distinct key `rKey r`. -/
def upsertAggSum {α κ : Type} [DecidableEq κ]
    (right : List (Row α)) (rKey : Row α → κ) (val : Row α → Int) : List (κ × Int) :=
  mp_mapGroups rKey (fun grp => (grp.map val).sum) right

/-- Unfactored SQL:
`SELECT l.pk, COUNT(r.id) FROM left l LEFT JOIN right r ON l.pk = r.fk GROUP BY l.pk`. -/
def unfactoredLeftJoinCount {α κ : Type} [DecidableEq κ]
    (left right : List (Row α)) (lKey rKey : Row α → κ) : List (κ × Nat) :=
  (groupBy (fun p : Row α × Option (Row α) => lKey p.1)
    (leftJoinRows left right lKey rKey)).filterMap fun grp =>
      match grp with
      | [] => none
      | p :: _ => some (lKey p.1, (grp.filterMap Prod.snd).length)

/-- Unfactored SQL:
`SELECT l.pk, COALESCE(SUM(r.val), 0) FROM left l LEFT JOIN right r ON l.pk = r.fk GROUP BY l.pk`. -/
def unfactoredLeftJoinSum {α κ : Type} [DecidableEq κ]
    (left right : List (Row α)) (lKey rKey : Row α → κ) (val : Row α → Int) : List (κ × Int) :=
  (groupBy (fun p : Row α × Option (Row α) => lKey p.1)
    (leftJoinRows left right lKey rKey)).filterMap fun grp =>
      match grp with
      | [] => none
      | p :: _ => some (lKey p.1, ((grp.filterMap Prod.snd).map val).sum)

/-- Factored SQL:
`SELECT l.pk, COALESCE(a.agg, defaultVal) FROM left l LEFT JOIN upsertAgg a ON l.pk = a.k`. -/
def factoredLeftJoinAgg {α κ γ : Type} [DecidableEq κ]
    (left : List (Row α)) (lKey : Row α → κ)
    (aggTable : List (κ × γ)) (defaultVal : γ) : List (κ × γ) :=
  (leftJoinRows left aggTable lKey Prod.fst).map fun (l, optP) =>
    (lKey l, match optP with | some (_, v) => v | none => defaultVal)

private theorem mp_leftJoinRows_mem_fst {α β κ : Type} [DecidableEq κ]
    {left : List α} {right : List β} {lKey : α → κ} {rKey : β → κ}
    {p : α × Option β} (hmem : p ∈ leftJoinRows left right lKey rKey) :
    p.1 ∈ left := by
  unfold leftJoinRows at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨l, hl, hp⟩ := hmem
  dsimp only at hp
  split at hp
  · simp only [List.mem_singleton] at hp; subst hp; exact hl
  · rw [List.mem_map] at hp
    obtain ⟨_, _, rfl⟩ := hp
    exact hl

private theorem mp_groupBy_leftJoinRows_cons {α β κ : Type} [DecidableEq κ]
    (l : α) (ls : List α) (right : List β) (lKey : α → κ) (rKey : β → κ)
    (hNotMem : lKey l ∉ ls.map lKey) :
    groupBy (fun p : α × Option β => lKey p.1) (leftJoinRows (l :: ls) right lKey rKey) =
      (let ms := right.filter (fun r => decide (rKey r = lKey l))
       if ms.isEmpty then [(l, none)] else ms.map (fun r => (l, some r))) ::
      groupBy (fun p : α × Option β => lKey p.1) (leftJoinRows ls right lKey rKey) := by
  have hTailNe : ∀ p ∈ leftJoinRows ls right lKey rKey, lKey p.1 ≠ lKey l := by
    intro p hp heq
    apply hNotMem
    exact List.mem_map.mpr ⟨p.1, mp_leftJoinRows_mem_fst hp, heq⟩
  have hTailEqNil :
      (leftJoinRows ls right lKey rKey).filter (fun p => decide (lKey p.1 = lKey l)) = [] :=
    List.filter_eq_nil_iff.mpr fun p hp => by simp [hTailNe p hp]
  have hTailNeSelf :
      (leftJoinRows ls right lKey rKey).filter (fun p => !decide (lKey p.1 = lKey l)) =
      leftJoinRows ls right lKey rKey :=
    List.filter_eq_self.mpr fun p hp => by simp [hTailNe p hp]
  unfold leftJoinRows
  simp only [List.flatMap_cons]
  cases hms : right.filter (fun r => decide (rKey r = lKey l)) with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.singleton_append, groupBy]
    change ((l, none) :: (leftJoinRows ls right lKey rKey).filter (fun p => decide (lKey p.1 = lKey l))) ::
      groupBy (fun p => lKey p.1)
        ((leftJoinRows ls right lKey rKey).filter (fun p => !decide (lKey p.1 = lKey l))) = _
    rw [hTailEqNil, hTailNeSelf]
    rfl
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.cons_append,
      groupBy, List.filter_append]
    have hMapEq : (rs.map (fun r' => (l, some r'))).filter (fun p => decide (lKey p.1 = lKey l)) =
        rs.map (fun r' => (l, some r')) :=
      List.filter_eq_self.mpr fun p hp => by
        rw [List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; simp
    have hMapNe : (rs.map (fun r' => (l, some r'))).filter (fun p => !decide (lKey p.1 = lKey l)) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by
        rw [List.mem_map] at hp; obtain ⟨_, _, rfl⟩ := hp; simp
    change ((l, some r) ::
        ((rs.map (fun r' => (l, some r'))).filter (fun p => decide (lKey p.1 = lKey l)) ++
         (leftJoinRows ls right lKey rKey).filter (fun p => decide (lKey p.1 = lKey l)))) ::
      groupBy (fun p => lKey p.1)
        ((rs.map (fun r' => (l, some r'))).filter (fun p => !decide (lKey p.1 = lKey l)) ++
         (leftJoinRows ls right lKey rKey).filter (fun p => !decide (lKey p.1 = lKey l))) = _
    rw [hMapEq, hMapNe, hTailEqNil, hTailNeSelf, List.append_nil, List.nil_append]
    rfl

private theorem mp_factoredLeftJoinAgg_cons {α κ γ : Type} [DecidableEq κ]
    (l : Row α) (ls : List (Row α)) (lKey : Row α → κ)
    (aggTable : List (κ × γ)) (defaultVal : γ) :
    factoredLeftJoinAgg (l :: ls) lKey aggTable defaultVal =
      ((let ms := aggTable.filter (fun p => decide (p.1 = lKey l))
        if ms.isEmpty then [(l, none)] else ms.map (fun p => (l, some p))).map
        (fun (x, optP) => (lKey x, match optP with | some (_, v) => v | none => defaultVal))) ++
      factoredLeftJoinAgg ls lKey aggTable defaultVal := by
  unfold factoredLeftJoinAgg leftJoinRows
  simp only [List.flatMap_cons, List.map_append]

private theorem mp_filterMap_snd_map_some {α β : Type} (l : α) (rs : List β) :
    (rs.map (fun r => (l, some r))).filterMap Prod.snd = rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- **`mat.residual-agg-factor` (`COUNT` Soundness)**:
Computing `SELECT l.pk, COUNT(r.id) FROM left l LEFT JOIN right r ON l.pk = r.fk GROUP BY l.pk`
(where `left` has unique `pk`) produces the exact same rows as left-joining `left` with
`upsertAggCount right rKey` and applying `COALESCE(cnt, 0)`. -/
theorem residualLeftJoinCount_sound {α κ : Type} [DecidableEq κ]
    (left right : List (Row α)) (lKey rKey : Row α → κ)
    (hUnique : (left.map lKey).Nodup) :
    unfactoredLeftJoinCount left right lKey rKey =
    factoredLeftJoinAgg left lKey (upsertAggCount right rKey) 0 := by
  induction left with
  | nil => simp [unfactoredLeftJoinCount, factoredLeftJoinAgg, leftJoinRows, groupBy]
  | cons l ls ih =>
    simp only [List.map_cons, List.nodup_cons] at hUnique
    obtain ⟨hNotMem, hNodup⟩ := hUnique
    rw [mp_factoredLeftJoinAgg_cons, ← ih hNodup]
    unfold unfactoredLeftJoinCount
    rw [mp_groupBy_leftJoinRows_cons l ls right lKey rKey hNotMem]
    unfold upsertAggCount
    simp only [mp_mapGroups_filter_key]
    cases hms : right.filter (fun r => decide (rKey r = lKey l)) with
    | nil =>
      simp
    | cons r rs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.filterMap_cons, List.singleton_append, mp_filterMap_snd_map_some]
      rfl

/-- **`mat.residual-agg-factor` (`SUM` Soundness)**:
Computing `SELECT l.pk, COALESCE(SUM(r.val), 0) FROM left l LEFT JOIN right r ON l.pk = r.fk GROUP BY l.pk`
(where `left` has unique `pk`) produces the exact same rows as left-joining `left` with
`upsertAggSum right rKey val` and applying `COALESCE(s, 0)`. -/
theorem residualLeftJoinSum_sound {α κ : Type} [DecidableEq κ]
    (left right : List (Row α)) (lKey rKey : Row α → κ) (val : Row α → Int)
    (hUnique : (left.map lKey).Nodup) :
    unfactoredLeftJoinSum left right lKey rKey val =
    factoredLeftJoinAgg left lKey (upsertAggSum right rKey val) 0 := by
  induction left with
  | nil => simp [unfactoredLeftJoinSum, factoredLeftJoinAgg, leftJoinRows, groupBy]
  | cons l ls ih =>
    simp only [List.map_cons, List.nodup_cons] at hUnique
    obtain ⟨hNotMem, hNodup⟩ := hUnique
    rw [mp_factoredLeftJoinAgg_cons, ← ih hNodup]
    unfold unfactoredLeftJoinSum
    rw [mp_groupBy_leftJoinRows_cons l ls right lKey rKey hNotMem]
    unfold upsertAggSum
    simp only [mp_mapGroups_filter_key]
    cases hms : right.filter (fun r => decide (rKey r = lKey l)) with
    | nil =>
      simp
    | cons r rs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.filterMap_cons, List.singleton_append, mp_filterMap_snd_map_some]
      rfl

/-! ## 4. `mat.batch-rollup`: Pre-Aggregated JSONB Array Rollup & Unrolling -/

/-- Pre-aggregated JSONB array rollup for a single key `k`: collects all `child` rows
matching `key r = k`. -/
def jsonbRollup {α κ : Type} [DecidableEq κ]
    (child : List (Row α)) (key : Row α → κ) (k : κ) : List (Row α) :=
  child.filter (fun r => decide (key r = k))

/-- Materialized Flink `upsertAgg` table storing one `(key, jsonbArray)` row per distinct
key present in `child`. -/
def upsertAggRollup {α κ : Type} [DecidableEq κ]
    (child : List (Row α)) (key : Row α → κ) : List (κ × List (Row α)) :=
  mp_mapGroups key id child

/-- Joining `parent` with the pre-aggregated `upsertAggRollup` table on `parentKey p = k`
and unrolling (`jsonb_array_elements`) each matched array. -/
def unrollParentJoin {α κ : Type} [DecidableEq κ]
    (parent : List (Row α)) (parentKey : Row α → κ)
    (rollupTbl : List (κ × List (Row α))) : List (Row α × Row α) :=
  parent.flatMap fun p =>
    (rollupTbl.filter (fun entry => decide (entry.1 = parentKey p))).flatMap fun entry =>
      entry.2.map (fun c => (p, c))

/-- **`mat.batch-rollup` (Batch Key Lookup Soundness)**:
Pre-aggregating `child` rows per `key` via `jsonbRollup child key k` and unrolling over
any duplicate-free batch of keys `ids : List κ` yields the exact same multiset of rows
(`List.Perm`, identical rows and multiplicities) as filtering `child` directly on
`key r ∈ ids`. -/
theorem batchJsonbRollup_sound {α κ : Type} [DecidableEq κ]
    (child : List (Row α)) (key : Row α → κ) (ids : List κ) (hNodup : ids.Nodup) :
    (ids.flatMap (fun k => jsonbRollup child key k)).Perm
      (child.filter (fun r => decide (key r ∈ ids))) := by
  induction ids with
  | nil => simp [jsonbRollup]
  | cons k ks ih =>
    simp only [List.nodup_cons] at hNodup
    obtain ⟨hkNotMem, hksNodup⟩ := hNodup
    simp only [List.flatMap_cons]
    have hih := ih hksNodup
    have hsplit :
        ((child.filter (fun r => decide (key r ∈ k :: ks))).filter (fun r => decide (key r = k)) ++
         (child.filter (fun r => decide (key r ∈ k :: ks))).filter (fun r => !decide (key r = k))).Perm
        (child.filter (fun r => decide (key r ∈ k :: ks))) :=
      mp_filter_append_filter_not_perm (fun r => decide (key r = k)) _
    have hleft :
        (child.filter (fun r => decide (key r ∈ k :: ks))).filter (fun r => decide (key r = k)) =
        jsonbRollup child key k := by
      unfold jsonbRollup
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases hkr : key r = k
      · simp [hkr]
      · simp [hkr]
    have hright :
        (child.filter (fun r => decide (key r ∈ k :: ks))).filter (fun r => !decide (key r = k)) =
        child.filter (fun r => decide (key r ∈ ks)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro r _
      by_cases hkr : key r = k
      · simp [hkr, hkNotMem]
      · simp [hkr]
    rw [hleft, hright] at hsplit
    exact (List.Perm.append_left (jsonbRollup child key k) hih).trans hsplit

/-- **`mat.batch-rollup` (Parent-Join Unrolling Soundness)**:
Joining `parent` with the materialized `upsertAggRollup child childKey` table and unrolling
each matched JSONB array produces the exact same rows (identical order and multiplicities)
as joining `parent` directly with `child` on `childKey c = parentKey p`. -/
theorem batchJsonbRollup_parentJoin_sound {α κ : Type} [DecidableEq κ]
    (parent child : List (Row α)) (parentKey childKey : Row α → κ) :
    unrollParentJoin parent parentKey (upsertAggRollup child childKey) =
    parent.flatMap (fun p => (child.filter (fun c => decide (childKey c = parentKey p))).map (fun c => (p, c))) := by
  unfold unrollParentJoin upsertAggRollup
  congr 1
  funext p
  rw [mp_mapGroups_filter_key]
  cases hflt : child.filter (fun c => decide (childKey c = parentKey p)) with
  | nil => rfl
  | cons c cs => simp

end CypherLean.Materialize
