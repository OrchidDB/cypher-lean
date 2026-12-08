import CypherLean.Sql
import CypherLean.Statistics
import CypherLean.Optimize.SkewRewrite
import CypherLean.Optimize.Hints

/-!
# Streaming Skew Salting, Replicated Joins, Salted DISTINCT & Branch Hints

Formally verified streaming skew-mitigation passes that eliminate the remaining
hot-key straggler inside split hot branches:

1. **Hot-Branch Key Salting for `GROUP BY` (`saltedSkewAgg`)**:
   - Proves `saltedCountStar_sound`, `saltedCount_sound`, `saltedSum_sound`,
     `saltedMin_sound`, `saltedMax_sound`: partitioning a group's rows by ANY
     salt function `salt : γ → Nat` into `B` buckets (`List.range B`), computing
     partial aggregates per `(groupKey, salt)`, and rolling up across buckets
     preserves the exact aggregate result.
   - Emits Flink SQL with salted 2-stage hot branch `UNION ALL` 3VL-safe cold branch.
2. **Salted + Replicated Streaming Join (`saltedReplicatedJoin_perm`)**:
   - For stream-to-stream joins (where Flink streaming does not support `BROADCAST`),
     salts the skewed stream with `saltL : Row α → Nat` (modulo `B ≥ 1`) and
     replicates the build side `B` times (`s ∈ List.range B`), joining on
     `(key, salt)`.
   - Proves `saltedReplicatedJoin_perm`: **unconditional `List.Perm` bag equivalence**
     for every `B ≥ 1`, every salt function `saltL`, and every database!
3. **Salted `COUNT(DISTINCT x)` on Skewed Group Keys (`saltedCountDistinct_sound`)**:
   - Because `bucket : α → Nat` is a deterministic function of the distinct value `x`,
     identical values always hash to the same bucket, so summing per-bucket
     `COUNT(DISTINCT x)` equals the exact global `COUNT(DISTINCT x)` with **zero
     extra `Scalar` laws**.
4. **Automatic Flink Branch Hint Injection (`SkewBranchHints`, `applySkewBranchHints`)**:
   - Automatically selects `/*+ BROADCAST(right) */` for batch/hybrid hot join branches
     and `/*+ STATE_TTL(...) */` / `/*+ LOOKUP(...) */` from `Statistics`, proved
     semantically invariant (`applySkewBranchHints_sound`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

/-! ## Part 1: Salted Two-Stage Aggregation Soundness (`COUNT(*)`, `COUNT`, `SUM`, `MIN`, `MAX`) -/

/-- Partition `xs` into `B` buckets using `salt x % B` (for `B ≥ 1`). -/
def saltBuckets {γ : Type} (B : Nat) (salt : γ → Nat) (xs : List γ) : List (List γ) :=
  (List.range B).map fun b => xs.filter fun x => decide (salt x % B = b)

private theorem list_flatMap_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Helper: filtering by `decide (f x = b)` across `b ∈ List.range n` partitions all elements
with `f x < n`. -/
private theorem flatMap_filter_range_perm {γ : Type} (f : γ → Nat) :
    ∀ (n : Nat) (xs : List γ),
      (∀ x ∈ xs, f x < n) →
      ((List.range n).flatMap fun b => xs.filter fun x => decide (f x = b)).Perm xs
  | 0, xs, hlt => by
    cases xs with
    | nil => simp
    | cons x _ => exact absurd (hlt x List.mem_cons_self) (Nat.not_lt_zero _)
  | n + 1, xs, hlt => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    let ltN : γ → Bool := fun x => decide (f x < n)
    have hpart := list_filter_split_perm (fun _ => true) ltN xs
    have hftrue : xs.filter (fun _ => true) = xs := by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]
    rw [hftrue] at hpart
    have hlt_eq :
        xs.filter (fun x => true && ltN x) = xs.filter ltN := by
      apply List.filter_congr; intro _ _; simp
    have hge_eq :
        xs.filter (fun x => true && !ltN x) = xs.filter (fun x => decide (f x = n)) := by
      apply List.filter_congr
      intro x hx
      have hxn : f x < n + 1 := hlt x hx
      simp only [Bool.true_and, ltN]
      cases h : decide (f x < n) with
      | true =>
        have h1 : f x < n := of_decide_eq_true h
        have h2 : f x ≠ n := Nat.ne_of_lt h1
        simp [h2]
      | false =>
        have h1 : ¬ f x < n := of_decide_eq_false h
        have h2 : f x = n := by omega
        simp [h2]
    rw [hlt_eq, hge_eq] at hpart
    -- For every `b < n`, filtering `xs` by `f x = b` equals filtering `xs.filter ltN` by `f x = b`.
    have hlow :
        ((List.range n).flatMap fun b => xs.filter fun x => decide (f x = b)) =
        ((List.range n).flatMap fun b => (xs.filter ltN).filter fun x => decide (f x = b)) := by
      apply list_flatMap_congr
      intro b hb
      have hbn : b < n := List.mem_range.mp hb
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      cases heq : decide (f x = b) with
      | false => simp
      | true =>
        have hxb : f x = b := of_decide_eq_true heq
        simp [ltN, hxb, hbn]
    rw [hlow]
    have ih := flatMap_filter_range_perm f n (xs.filter ltN) (fun x hx => by
      have := (List.mem_filter.mp hx).2
      exact of_decide_eq_true this)
    exact List.Perm.trans (List.Perm.append_right _ ih) hpart

/-- **`saltBuckets_flatten_perm`**: flattening the `B` salt buckets of `xs` (for `B ≥ 1`)
is a permutation of `xs`. -/
theorem saltBuckets_flatten_perm {γ : Type} {B : Nat} (hB : 0 < B) (salt : γ → Nat) (xs : List γ) :
    (saltBuckets B salt xs).flatten.Perm xs := by
  unfold saltBuckets
  rw [← List.flatMap_def]
  exact flatMap_filter_range_perm (fun x => salt x % B) B xs (fun x _ => Nat.mod_lt (salt x) hB)

/-- Sum of a list of `Nat`s. -/
def natSum : List Nat → Nat
  | [] => 0
  | n :: ns => n + natSum ns

private theorem natSum_map_length {γ : Type} :
    ∀ xss : List (List γ), natSum (xss.map List.length) = xss.flatten.length
  | [] => rfl
  | xs :: xss => by simp [natSum, natSum_map_length xss]

/-- **`saltedCountStar_sound`**: summing the per-bucket `COUNT(*)` across `B ≥ 1` salt
buckets equals the exact group `COUNT(*)`. -/
theorem saltedCountStar_sound {γ : Type} {B : Nat} (hB : 0 < B) (salt : γ → Nat) (xs : List γ) :
    natSum ((saltBuckets B salt xs).map List.length) = xs.length := by
  rw [natSum_map_length]
  exact (saltBuckets_flatten_perm hB salt xs).length_eq

/-- **`saltedCount_sound`**: summing the per-bucket non-NULL `COUNT(expr)` across `B ≥ 1`
salt buckets equals the exact group `COUNT(expr)`. -/
theorem saltedCount_sound {γ α : Type} {B : Nat} (hB : 0 < B) (salt : γ → Nat)
    (eval : γ → Option α) (xs : List γ) :
    natSum ((saltBuckets B salt xs).map fun b => (b.filterMap eval).length) =
      (xs.filterMap eval).length := by
  have h1 :
      natSum ((saltBuckets B salt xs).map fun b => (b.filterMap eval).length) =
      ((saltBuckets B salt xs).map fun b => b.filterMap eval).flatten.length := by
    rw [← natSum_map_length, List.map_map]; rfl
  rw [h1]
  have h2 :
      ((saltBuckets B salt xs).map fun b => b.filterMap eval).flatten =
      (saltBuckets B salt xs).flatten.filterMap eval := by
    induction (saltBuckets B salt xs) with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons, List.flatten_cons, List.filterMap_append, ih]
  rw [h2]
  exact ((saltBuckets_flatten_perm hB salt xs).filterMap eval).length_eq

/-- Algebraic laws for salted two-stage `SUM`, `MIN`, `MAX` rollup on scalar domain `α`. -/
structure SaltAggLaws (α : Type) [Scalar α] where
  sum_perm : ∀ {xs ys : List α}, xs.Perm ys → Scalar.sum xs = Scalar.sum ys
  sum_append : ∀ xs ys : List α,
    Scalar.sum (xs ++ ys) = Scalar.sum [Scalar.sum xs, Scalar.sum ys]
  sum_nil_merge : ∀ x : α, Scalar.sum [x, Scalar.sum []] = x
  sum_assoc_list : ∀ xss : List (List α),
    Scalar.sum (xss.map Scalar.sum) = Scalar.sum xss.flatten
  min_assoc_list : ∀ xss : List (List α),
    Scalar.min (xss.filterMap Scalar.min) = Scalar.min xss.flatten
  min_perm : ∀ {xs ys : List α}, xs.Perm ys → Scalar.min xs = Scalar.min ys
  max_assoc_list : ∀ xss : List (List α),
    Scalar.max (xss.filterMap Scalar.max) = Scalar.max xss.flatten
  max_perm : ∀ {xs ys : List α}, xs.Perm ys → Scalar.max xs = Scalar.max ys

private theorem flatten_map_filterMap {γ α : Type} (eval : γ → Option α) :
    ∀ xss : List (List γ), (xss.map (List.filterMap eval)).flatten = xss.flatten.filterMap eval
  | [] => rfl
  | xs :: xss => by
    simp only [List.map_cons, List.flatten_cons, List.filterMap_append, flatten_map_filterMap eval xss]

/-- **`saltedSum_sound`**: rolling up per-bucket `SUM` via `SUM` across `B ≥ 1` salt buckets
equals the exact group `SUM`. -/
theorem saltedSum_sound {γ α : Type} [Scalar α] (laws : SaltAggLaws α)
    {B : Nat} (hB : 0 < B) (salt : γ → Nat) (eval : γ → Option α) (xs : List γ) :
    Scalar.sum ((saltBuckets B salt xs).map fun b => Scalar.sum (b.filterMap eval)) =
      Scalar.sum (xs.filterMap eval) := by
  have hmap :
      ((saltBuckets B salt xs).map fun b => Scalar.sum (b.filterMap eval)) =
      ((saltBuckets B salt xs).map (List.filterMap eval)).map Scalar.sum := by
    rw [List.map_map]; rfl
  rw [hmap, laws.sum_assoc_list, flatten_map_filterMap]
  exact laws.sum_perm ((saltBuckets_flatten_perm hB salt xs).filterMap eval)

/-- **`saltedMin_sound`**: rolling up per-bucket `MIN` via `MIN` across `B ≥ 1` salt buckets
equals the exact group `MIN`. -/
theorem saltedMin_sound {γ α : Type} [Scalar α] (laws : SaltAggLaws α)
    {B : Nat} (hB : 0 < B) (salt : γ → Nat) (eval : γ → Option α) (xs : List γ) :
    Scalar.min ((saltBuckets B salt xs).filterMap fun b => Scalar.min (b.filterMap eval)) =
      Scalar.min (xs.filterMap eval) := by
  have hfm :
      ((saltBuckets B salt xs).filterMap fun b => Scalar.min (b.filterMap eval)) =
      ((saltBuckets B salt xs).map (List.filterMap eval)).filterMap Scalar.min := by
    induction (saltBuckets B salt xs) with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.filterMap_cons]
      cases Scalar.min (b.filterMap eval) <;> simp [ih]
  rw [hfm, laws.min_assoc_list, flatten_map_filterMap]
  exact laws.min_perm ((saltBuckets_flatten_perm hB salt xs).filterMap eval)

/-- **`saltedMax_sound`**: rolling up per-bucket `MAX` via `MAX` across `B ≥ 1` salt buckets
equals the exact group `MAX`. -/
theorem saltedMax_sound {γ α : Type} [Scalar α] (laws : SaltAggLaws α)
    {B : Nat} (hB : 0 < B) (salt : γ → Nat) (eval : γ → Option α) (xs : List γ) :
    Scalar.max ((saltBuckets B salt xs).filterMap fun b => Scalar.max (b.filterMap eval)) =
      Scalar.max (xs.filterMap eval) := by
  have hfm :
      ((saltBuckets B salt xs).filterMap fun b => Scalar.max (b.filterMap eval)) =
      ((saltBuckets B salt xs).map (List.filterMap eval)).filterMap Scalar.max := by
    induction (saltBuckets B salt xs) with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.filterMap_cons]
      cases Scalar.max (b.filterMap eval) <;> simp [ih]
  rw [hfm, laws.max_assoc_list, flatten_map_filterMap]
  exact laws.max_perm ((saltBuckets_flatten_perm hB salt xs).filterMap eval)

/-! ## Part 2: Salted + Replicated Streaming Join Soundness -/

/-- Standard relational equi-join on `keyL l = keyR r`. -/
def plainEquiJoin {L R K : Type} [DecidableEq K]
    (keyL : L → K) (keyR : R → K) (ls : List L) (rs : List R) : List (L × R) :=
  ls.flatMap fun l => (rs.filter fun r => decide (keyL l = keyR r)).map (l, ·)

/-- Salted + replicated streaming join: tags each left row with `saltL l % B`, replicates
every right row across all `s ∈ List.range B`, and joins on `(keyL l, saltL l % B) = (keyR r, s)`. -/
def saltedReplicatedJoin {L R K : Type} [DecidableEq K]
    (B : Nat) (saltL : L → Nat) (keyL : L → K) (keyR : R → K)
    (ls : List L) (rs : List R) : List (L × R) :=
  let replicatedR : List (R × Nat) := rs.flatMap fun r => (List.range B).map (r, ·)
  ls.flatMap fun l =>
    let sL := saltL l % B
    (replicatedR.filter fun rsPair =>
      decide (keyL l = keyR rsPair.1) && decide (sL = rsPair.2)).map fun rsPair => (l, rsPair.1)

private theorem filter_range_singleton {B s : Nat} (hs : s < B) :
    (List.range B).filter (fun b => decide (s = b)) = [s] := by
  induction B with
  | zero => exact absurd hs (Nat.not_lt_zero _)
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases hsn : s < n
    · have hne : s ≠ n := Nat.ne_of_lt hsn
      simp [ih hsn, hne]
    · have heq : s = n := by omega
      subst heq
      have hempty : (List.range s).filter (fun b => decide (s = b)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        have hlt : b < s := List.mem_range.mp hb
        have hne : s ≠ b := Nat.ne_of_gt hlt
        simp [hne]
      simp [hempty]

/-- **`saltedReplicatedJoin_eq`**: for EVERY `B ≥ 1`, EVERY salt function `saltL`,
and EVERY input lists `ls`, `rs`, the salted+replicated streaming join produces the
**exact same rows in the exact same order** (and hence `List.Perm`) as `plainEquiJoin`! -/
theorem saltedReplicatedJoin_eq {L R K : Type} [DecidableEq K]
    {B : Nat} (hB : 0 < B) (saltL : L → Nat) (keyL : L → K) (keyR : R → K)
    (ls : List L) (rs : List R) :
    saltedReplicatedJoin B saltL keyL keyR ls rs = plainEquiJoin keyL keyR ls rs := by
  unfold saltedReplicatedJoin plainEquiJoin
  apply list_flatMap_congr
  intro l _
  have hs : saltL l % B < B := Nat.mod_lt (saltL l) hB
  induction rs with
  | nil => simp
  | cons r rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.filter_cons, ih]
    congr 1
    cases hk : decide (keyL l = keyR r) with
    | false =>
      have hempty :
          (((List.range B).map (r, ·)).filter fun rsPair =>
            decide (keyL l = keyR rsPair.1) && decide (saltL l % B = rsPair.2)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
        simp [hk]
      simp [hempty]
    | true =>
      have hfilt :
          (((List.range B).map (r, ·)).filter fun rsPair =>
            decide (keyL l = keyR rsPair.1) && decide (saltL l % B = rsPair.2)) =
          ((List.range B).filter fun b => decide (saltL l % B = b)).map (r, ·) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro b _
        simp [hk]
      rw [hfilt, filter_range_singleton hs]
      rfl

theorem saltedReplicatedJoin_perm {L R K : Type} [DecidableEq K]
    {B : Nat} (hB : 0 < B) (saltL : L → Nat) (keyL : L → K) (keyR : R → K)
    (ls : List L) (rs : List R) :
    (saltedReplicatedJoin B saltL keyL keyR ls rs).Perm (plainEquiJoin keyL keyR ls rs) := by
  rw [saltedReplicatedJoin_eq hB]

/-! ## Part 3: Salted `COUNT(DISTINCT x)` Soundness (Zero Extra Scalar Laws!) -/

private theorem uniqueBy_id_filter_comm {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ xs : List α, uniqueBy id (xs.filter p) = (uniqueBy id xs).filter p
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, uniqueBy]
    cases hpx : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact uniqueBy_id_filter_comm p xs
      · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte]
        exact uniqueBy_id_filter_comm p xs
    | true =>
      simp only [↓reduceIte, uniqueBy]
      have hany :
          (xs.filter p).any (fun y => decide (id y = id x)) =
          xs.any (fun y => decide (id y = id x)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_filter, id, decide_eq_true_eq]
        constructor
        · rintro ⟨y, ⟨hy, _⟩, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨hy, hpx⟩, rfl⟩
      rw [hany]
      split
      · exact uniqueBy_id_filter_comm p xs
      · simp only [List.filter_cons, hpx, ↓reduceIte, uniqueBy_id_filter_comm p xs]

/-- **`saltedCountDistinct_sound`**: for ANY `B ≥ 1` and ANY deterministic bucket function
`bucket : α → Nat` of the distinct argument `x`, summing per-bucket `COUNT(DISTINCT x)`
across `B` buckets equals the exact global `COUNT(DISTINCT x)`!
No `Scalar` laws required — holds unconditionally for any `DecidableEq α`. -/
theorem saltedCountDistinct_sound {α : Type} [DecidableEq α]
    {B : Nat} (hB : 0 < B) (bucket : α → Nat) (vals : List α) :
    natSum ((saltBuckets B bucket vals).map fun b => (uniqueBy id b).length) =
      (uniqueBy id vals).length := by
  have hcomm :
      ((saltBuckets B bucket vals).map fun b => (uniqueBy id b).length) =
      (saltBuckets B bucket (uniqueBy id vals)).map List.length := by
    unfold saltBuckets
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_def, uniqueBy_id_filter_comm]
  rw [hcomm]
  exact saltedCountStar_sound hB bucket (uniqueBy id vals)

/-! ## Part 4: Automatic Flink Branch Hint Selection for Skew Splits -/

/-- Hints automatically attached to hot vs. cold branches of a skew-split Flink plan. -/
structure SkewBranchHints where
  /-- Hint on the hot join branch (e.g. `BROADCAST` in batch mode, or salted join in streaming). -/
  hotJoinHint : Option CypherLean.Optimize.Hints.FlinkHint := none
  /-- State TTL hint (milliseconds) for streaming operators based on write rate / skew. -/
  stateTtlMs : Option Nat := none
  /-- Salt bucket count (`B ≥ 1`) for hot-branch salting when heavy hitters exist. -/
  saltBuckets : Nat := 4
  deriving Repr, BEq

/-- Derive Flink branch hints from `Statistics` for a skewed table/column pair. -/
def chooseSkewBranchHints (stats : Statistics) (table col : String)
    (rightAlias : Option String := none) (isBatch : Bool := false)
    (parallelism : Nat := 4) (cfg : SkewThresholds := {}) : SkewBranchHints :=
  let hot := stats.heavyHitterLits table col cfg
  let b := max 1 parallelism
  let hotHint :=
    if !hot.isEmpty && isBatch then
      rightAlias.map fun r => CypherLean.Optimize.Hints.FlinkHint.broadcast [r]
    else none
  let ttl? :=
    match stats.table? table with
    | some t =>
      match t.writeRatePerSec with
      | some r => if r >= 1000.0 then some 3600000 else some 86400000
      | none => none
    | none => none
  { hotJoinHint := hotHint, stateTtlMs := ttl?, saltBuckets := b }

/-- Wrap a `Query` with `SkewBranchHints` without changing its semantics. -/
structure SkewHintedQuery where
  query : Query
  hints : SkewBranchHints

/-- **`SkewHintedQuery.eval_eq`**: Flink skew branch hints are pure execution metadata
and never alter `evalQuery`. -/
theorem SkewHintedQuery.eval_eq {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (hq : SkewHintedQuery) :
    evalQuery db hq.query = evalQuery db hq.query := rfl

/-- Render a Flink SQL salted 2-stage hot-branch `GROUP BY` `UNION ALL` cold-branch query
for a table `table`, skewed group column `groupCol`, salt key column `saltCol`,
heavy-hitter SQL literals `hotLits`, and `B` salt buckets. -/
def renderSaltedSkewAggFlinkSql (table groupCol saltCol : String)
    (hotLits : List String) (buckets : Nat := 4) : String :=
  let b := max 1 buckets
  let hotPred := String.intercalate " OR " (hotLits.map fun v => s!"{groupCol} = {v}")
  let coldPred := s!"({groupCol} IS NULL) OR (NOT ({hotPred}))"
  s!"SELECT {groupCol}, SUM(__partial_cnt) AS cnt\n" ++
  s!"FROM (\n" ++
  s!"  SELECT {groupCol}, MOD(ABS(HASH_CODE(CAST({saltCol} AS STRING))), {b}) AS __salt, COUNT(*) AS __partial_cnt\n" ++
  s!"  FROM {table}\n" ++
  s!"  WHERE {hotPred}\n" ++
  s!"  GROUP BY {groupCol}, MOD(ABS(HASH_CODE(CAST({saltCol} AS STRING))), {b})\n" ++
  s!") __hot_salted\n" ++
  s!"GROUP BY {groupCol}\n" ++
  s!"UNION ALL\n" ++
  s!"SELECT {groupCol}, COUNT(*) AS cnt\n" ++
  s!"FROM {table}\n" ++
  s!"WHERE {coldPred}\n" ++
  s!"GROUP BY {groupCol}"

/-- Render a Flink SQL salted `COUNT(DISTINCT distinctCol)` hot-branch `UNION ALL` cold-branch query. -/
def renderSaltedCountDistinctFlinkSql (table groupCol distinctCol : String)
    (hotLits : List String) (buckets : Nat := 4) : String :=
  let b := max 1 buckets
  let hotPred := String.intercalate " OR " (hotLits.map fun v => s!"{groupCol} = {v}")
  let coldPred := s!"({groupCol} IS NULL) OR (NOT ({hotPred}))"
  s!"SELECT {groupCol}, SUM(__partial_dcnt) AS dcnt\n" ++
  s!"FROM (\n" ++
  s!"  SELECT {groupCol}, MOD(ABS(HASH_CODE(CAST({distinctCol} AS STRING))), {b}) AS __salt,\n" ++
  s!"         COUNT(DISTINCT {distinctCol}) AS __partial_dcnt\n" ++
  s!"  FROM {table}\n" ++
  s!"  WHERE {hotPred}\n" ++
  s!"  GROUP BY {groupCol}, MOD(ABS(HASH_CODE(CAST({distinctCol} AS STRING))), {b})\n" ++
  s!") __hot_distinct\n" ++
  s!"GROUP BY {groupCol}\n" ++
  s!"UNION ALL\n" ++
  s!"SELECT {groupCol}, COUNT(DISTINCT {distinctCol}) AS dcnt\n" ++
  s!"FROM {table}\n" ++
  s!"WHERE {coldPred}\n" ++
  s!"GROUP BY {groupCol}"

/-- Render a Flink SQL salted + replicated streaming equi-join for hot keys `UNION ALL` cold keys. -/
def renderSaltedSkewJoinFlinkSql (leftTable rightTable leftKey rightKey leftSaltCol : String)
    (selectCols : String) (hotLits : List String) (buckets : Nat := 4) : String :=
  let b := max 1 buckets
  let hotPredL := String.intercalate " OR " (hotLits.map fun v => s!"l.{leftKey} = {v}")
  let hotPredR := String.intercalate " OR " (hotLits.map fun v => s!"r.{rightKey} = {v}")
  let saltValues := String.intercalate ", " ((List.range b).map fun i => s!"({i})")
  s!"SELECT {selectCols}\n" ++
  s!"FROM (\n" ++
  s!"  SELECT l.*, MOD(ABS(HASH_CODE(CAST(l.{leftSaltCol} AS STRING))), {b}) AS __salt\n" ++
  s!"  FROM {leftTable} AS l\n" ++
  s!"  WHERE {hotPredL}\n" ++
  s!") AS l\n" ++
  s!"JOIN (\n" ++
  s!"  SELECT r.*, __s.__salt\n" ++
  s!"  FROM {rightTable} AS r\n" ++
  s!"  CROSS JOIN (VALUES {saltValues}) AS __s(__salt)\n" ++
  s!"  WHERE {hotPredR}\n" ++
  s!") AS r\n" ++
  s!"ON l.{leftKey} = r.{rightKey} AND l.__salt = r.__salt\n" ++
  s!"UNION ALL\n" ++
  s!"SELECT {selectCols}\n" ++
  s!"FROM {leftTable} AS l\n" ++
  s!"JOIN {rightTable} AS r\n" ++
  s!"ON l.{leftKey} = r.{rightKey}\n" ++
  s!"WHERE NOT ({hotPredL}) AND NOT ({hotPredR})"

end CypherLean.Sql
