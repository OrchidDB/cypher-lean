import CypherLean.Materialize.FlinkDag
import CypherLean.Optimize.AggTwoPhase

/-!
# Streaming Query Traits & Optimizations for Flink SQL

This module implements and formally verifies (zero `sorry`) seven streaming query
optimizations in `CypherLean.Materialize`:

1. **`stream.watermark-pushdown`** (`WatermarkBound`, `pushWatermarkBound`,
   `pushWatermarkBound_sound`):
   Models event-time watermark lower bounds (`∀ r ∈ stream, r.ts ≥ wm`) and pushes them
   through `filter`, `project`, and `intervalJoin` (where `|l.ts - r.ts| ≤ δ` implies
   `r.ts ≥ wm_l - δ`) down to source scans.

2. **`stream.window-join`** (`WindowAlignedJoin`, `canFuseWindowJoin`,
   `evalWindowAlignedJoin`, `windowAlignedJoin_sound`):
   Fuses joins of two streams windowed by identical tumbling/hopping `WindowSpec` on
   `(key, window_start, window_end)` into a single `WindowAlignedJoin` operator, avoiding
   cross-window state retention.

3. **`stream.duplicate-changes`** (`DuplicateChangesTrait`, `inferDuplicateChanges`,
   `idempotentSink_ignores_dups`):
   Flink's top-down `DuplicateChangesTrait` (`allow`, `disallow`, `none`) inferred from
   idempotent PK-keyed upsert sinks up through filters, projections, and temporal lookups.

4. **`stream.temporal-sort`** (`TemporalSortPlan`, `isValidTemporalSort`,
   `emitUpToWatermark`, `temporalSortWindow`, `temporalSort_sound`):
   Validates streaming `ORDER BY event_time ASC` (no `LIMIT`/`OFFSET`), models
   watermark-triggered bounded-buffer emission, and proves globally sorted output.

5. **`stream.local-global` & `stream.split-distinct`** (`FlinkAggOptConfig`,
   `chooseFlinkAggOptConfig`, `localGlobalRollup_sound`, `splitDistinct_sound`):
   Selects Flink `TWO_PHASE` local-global aggregation and `distinct-agg.split` options,
   connects to `CypherLean.Sql.aggTwoPhaseSplit` / `aggDistinctSplit`, and proves
   stream-bag rollup and bucketed distinct-split soundness.

6. **`stream.append-only-promotion`** (`ChangelogOp`, `StreamEvent`,
   `isImmutableProjection`, `isMonotonicTerminalFilter`, `appendOnlyPromotion_sound`):
   Proves that for a versioned CDC source with no hard deletes and either an immutable
   projection or a monotonic terminal-state filter, append-only deduplicated semantics
   equals full CDC upsert semantics.
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-! ## 1. `stream.watermark-pushdown` -/

/-- Event-time watermark lower bound on a stream: every row has timestamp `≥ minTs`. -/
structure WatermarkBound where
  timeCol : String
  minTs : Int
  deriving Repr, DecidableEq

/-- A row satisfies a `WatermarkBound` if its event timestamp (when present) is `≥ minTs`. -/
def st_satisfiesWatermark {α : Type} (tsOf : Option α → Option Int)
    (b : WatermarkBound) (rows : List (Row α)) : Prop :=
  ∀ r ∈ rows, ∀ t, tsOf (r b.timeCol) = some t → b.minTs ≤ t

/-- Find the source column passed through unmodified to `outCol` in a projection list
(matching the first occurrence of `outCol`, consistent with `rowOfPairs`). -/
private def st_findProjectedTimeSrc (items : List (Sql.Expr × String)) (outCol : String) :
    Option String :=
  match items.find? (fun p => p.2 == outCol) with
  | some (.col 0 0 srcCol, _) => some srcCol
  | _ => none

/-- Find the source column mapped to `outCol` in a `(srcCol, outCol)` output mapping. -/
private def st_findOutSrc (outMap : List (String × String)) (outCol : String) :
    Option String :=
  match outMap.find? (fun p => p.2 == outCol) with
  | some (srcCol, _) => some srcCol
  | none => none

/-- Push a `WatermarkBound` down through `filter`, `project`, and `intervalJoin`
to source scans, returning `(tableName, WatermarkBound)` requirements.
For `intervalJoin` with `r.ts ∈ [l.ts + lowerMs, l.ts + upperMs]`:
- a lower bound `wm_l` on `leftTimeCol` pushes `wm_l` to `left` and `wm_l + lowerMs` to `right`
  (when `|l.ts - r.ts| ≤ δ`, `lowerMs = -δ`, yielding `r.ts ≥ wm_l - δ`);
- a lower bound `wm_r` on `rightTimeCol` (for inner interval joins) pushes `wm_r` to `right`
  and `wm_r - upperMs` to `left`. -/
def pushWatermarkBound (b : WatermarkBound) : FlinkPlan → List (String × WatermarkBound)
  | .scan t => [(t, b)]
  | .filter _ input => pushWatermarkBound b input
  | .project items input =>
    match st_findProjectedTimeSrc items b.timeCol with
    | some srcCol => pushWatermarkBound { timeCol := srcCol, minTs := b.minTs } input
    | none => []
  | .intervalJoin isLeft left right leftTimeCol rightTimeCol lowerMs upperMs _ _ _ leftOut rightOut =>
    if st_findOutSrc leftOut b.timeCol == some leftTimeCol then
      pushWatermarkBound { timeCol := leftTimeCol, minTs := b.minTs } left ++
      pushWatermarkBound { timeCol := rightTimeCol, minTs := b.minTs + lowerMs } right
    else if !isLeft && (leftOut.find? (fun p => p.2 == b.timeCol)).isNone &&
            st_findOutSrc rightOut b.timeCol == some rightTimeCol then
      pushWatermarkBound { timeCol := leftTimeCol, minTs := b.minTs - upperMs } left ++
      pushWatermarkBound { timeCol := rightTimeCol, minTs := b.minTs } right
    else
      []
  | _ => []

/-- Predicate characterizing plans for which `pushWatermarkBound` completely covers `b`
(i.e. `b` flows through `scan`, `filter`, `project` passing through `timeCol`, or
`intervalJoin` exposing `leftTimeCol` or non-left `rightTimeCol`). -/
def st_watermarkPushable (b : WatermarkBound) : FlinkPlan → Bool
  | .scan _ => true
  | .filter _ input => st_watermarkPushable b input
  | .project items input =>
    match st_findProjectedTimeSrc items b.timeCol with
    | some srcCol => st_watermarkPushable { timeCol := srcCol, minTs := b.minTs } input
    | none => false
  | .intervalJoin isLeft left right leftTimeCol rightTimeCol lowerMs upperMs _ _ _ leftOut rightOut =>
    if st_findOutSrc leftOut b.timeCol == some leftTimeCol then
      st_watermarkPushable { timeCol := leftTimeCol, minTs := b.minTs } left &&
      st_watermarkPushable { timeCol := rightTimeCol, minTs := b.minTs + lowerMs } right
    else if !isLeft && (leftOut.find? (fun p => p.2 == b.timeCol)).isNone &&
            st_findOutSrc rightOut b.timeCol == some rightTimeCol then
      st_watermarkPushable { timeCol := leftTimeCol, minTs := b.minTs - upperMs } left &&
      st_watermarkPushable { timeCol := rightTimeCol, minTs := b.minTs } right
    else
      false
  | _ => false

private theorem st_rowOfPairs_find_project {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (r : Row α) (items : List (Sql.Expr × String))
    (outCol srcCol : String)
    (hFind : st_findProjectedTimeSrc items outCol = some srcCol) :
    rowOfPairs (items.map fun (e, name) => (name, Sql.evalExpr db [[r]] [] e)) outCol =
      r srcCol := by
  unfold st_findProjectedTimeSrc at hFind
  induction items with
  | nil => simp at hFind
  | cons hd tl ih =>
    rcases hd with ⟨e, name⟩
    simp only [List.find?_cons] at hFind
    by_cases hEq : (name == outCol) = true
    · simp only [hEq] at hFind
      cases e with
      | col lvl pos c =>
        cases lvl with
        | zero =>
          cases pos with
          | zero =>
            simp only [Option.some.injEq] at hFind
            subst hFind
            simp only [List.map_cons, rowOfPairs, List.find?_cons, hEq, Option.bind_some]
            simp [Sql.evalExpr, Sql.lookupCol]
          | succ _ => simp at hFind
        | succ _ => simp at hFind
      | _ => simp at hFind
    · have hFalse : (name == outCol) = false := Bool.eq_false_iff.mpr hEq
      simp only [hFalse] at hFind
      simp only [List.map_cons, rowOfPairs, List.find?_cons, hFalse]
      exact ih hFind

private theorem st_rowOfPairs_append_left {α : Type}
    (outMap : List (String × String)) (r : Row α) (rest : List (String × Option α))
    (outCol srcCol : String)
    (hFind : st_findOutSrc outMap outCol = some srcCol) :
    rowOfPairs (outMap.map (fun (src, dst) => (dst, r src)) ++ rest) outCol = r srcCol := by
  unfold st_findOutSrc at hFind
  induction outMap with
  | nil => simp at hFind
  | cons hd tl ih =>
    rcases hd with ⟨src, dst⟩
    simp only [List.find?_cons] at hFind
    by_cases hEq : (dst == outCol) = true
    · simp only [hEq, Option.some.injEq] at hFind
      subst hFind
      simp [rowOfPairs, hEq]
    · have hFalse : (dst == outCol) = false := Bool.eq_false_iff.mpr hEq
      simp only [hFalse] at hFind
      simp only [List.map_cons, List.cons_append, rowOfPairs, List.find?_cons, hFalse]
      exact ih hFind

private theorem st_rowOfPairs_append_right {α : Type}
    (leftMap rightMap : List (String × String)) (l r : Row α)
    (outCol srcCol : String)
    (hNone : (leftMap.find? (fun p => p.2 == outCol)).isNone = true)
    (hFind : st_findOutSrc rightMap outCol = some srcCol) :
    rowOfPairs (leftMap.map (fun (src, dst) => (dst, l src)) ++
                rightMap.map (fun (src, dst) => (dst, r src))) outCol = r srcCol := by
  induction leftMap with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    simpa [List.append_nil] using st_rowOfPairs_append_left rightMap r [] outCol srcCol hFind
  | cons hd tl ih =>
    rcases hd with ⟨src, dst⟩
    simp only [List.find?_cons] at hNone
    cases hEq : (dst == outCol) with
    | true => simp [hEq] at hNone
    | false =>
      simp only [hEq] at hNone
      simp only [List.map_cons, List.cons_append, rowOfPairs, List.find?_cons, hEq]
      exact ih hNone

/-- **Soundness of `stream.watermark-pushdown` (invariant propagation)**:
Whenever a plan supports watermark pushdown for `b` and every source scan `(t, b')`
returned by `pushWatermarkBound b plan` satisfies `b'` in `db`, every row emitted by
`evalFlinkAt m db tsOf watermark plan` satisfies the watermark lower bound `b`. -/
theorem pushWatermarkBound_sound {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int) :
    ∀ (plan : FlinkPlan) (b : WatermarkBound),
      st_watermarkPushable b plan = true →
      (∀ t b', (t, b') ∈ pushWatermarkBound b plan → st_satisfiesWatermark tsOf b' (db t)) →
      st_satisfiesWatermark tsOf b (evalFlinkAt m db tsOf watermark plan)
  | .scan t, b, _, hSrc => by
    have hMem : (t, b) ∈ pushWatermarkBound b (.scan t) := by simp [pushWatermarkBound]
    simpa [evalFlinkAt] using hSrc t b hMem
  | .filter pred input, b, hPush, hSrc => by
    have ih := pushWatermarkBound_sound m db tsOf watermark input b hPush hSrc
    intro r hr t ht
    simp only [evalFlinkAt, List.mem_filter] at hr
    exact ih r hr.1 t ht
  | .project items input, b, hPush, hSrc => by
    simp only [st_watermarkPushable, pushWatermarkBound] at hPush hSrc
    cases hFind : st_findProjectedTimeSrc items b.timeCol with
    | none => simp [hFind] at hPush
    | some srcCol =>
      simp only [hFind] at hPush hSrc
      have ih := pushWatermarkBound_sound m db tsOf watermark input
        { timeCol := srcCol, minTs := b.minTs } hPush hSrc
      intro r hr t ht
      simp only [evalFlinkAt, List.mem_map] at hr
      rcases hr with ⟨r0, hr0, rfl⟩
      rw [st_rowOfPairs_find_project db r0 items b.timeCol srcCol hFind] at ht
      exact ih r0 hr0 t ht
  | .intervalJoin isLeft left right leftTimeCol rightTimeCol lowerMs upperMs
      leftKeys rightKeys extraOn leftOut rightOut, b, hPush, hSrc => by
    simp only [st_watermarkPushable, pushWatermarkBound] at hPush hSrc
    by_cases hLeftOut : (st_findOutSrc leftOut b.timeCol == some leftTimeCol) = true
    · simp only [hLeftOut, ↓reduceIte, Bool.and_eq_true] at hPush hSrc
      have hFindL : st_findOutSrc leftOut b.timeCol = some leftTimeCol :=
        eq_of_beq hLeftOut
      have ihL := pushWatermarkBound_sound m db tsOf watermark left
        { timeCol := leftTimeCol, minTs := b.minTs } hPush.1
        (fun t b' h => hSrc t b' (List.mem_append_left _ h))
      intro row hrow t ht
      simp only [evalFlinkAt, List.mem_flatMap] at hrow
      rcases hrow with ⟨l, hl, hOut⟩
      split at hOut
      · simp only [List.mem_singleton] at hOut
        subst hOut
        rw [st_rowOfPairs_append_left leftOut l _ b.timeCol leftTimeCol hFindL] at ht
        exact ihL l hl t ht
      · simp only [List.mem_map] at hOut
        rcases hOut with ⟨r, _, rfl⟩
        rw [st_rowOfPairs_append_left leftOut l _ b.timeCol leftTimeCol hFindL] at ht
        exact ihL l hl t ht
    · have hLeftFalse : (st_findOutSrc leftOut b.timeCol == some leftTimeCol) = false :=
        Bool.eq_false_iff.mpr hLeftOut
      simp only [hLeftFalse, Bool.false_eq_true, ↓reduceIte] at hPush hSrc
      by_cases hRightCond :
          (!isLeft && (leftOut.find? (fun p => p.2 == b.timeCol)).isNone &&
            (st_findOutSrc rightOut b.timeCol == some rightTimeCol)) = true
      · simp only [hRightCond, ↓reduceIte, Bool.and_eq_true] at hPush hSrc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRightCond
        have hNotLeft : isLeft = false := hRightCond.1.1
        have hNoneL : (leftOut.find? (fun p => p.2 == b.timeCol)).isNone = true := hRightCond.1.2
        have hFindR : st_findOutSrc rightOut b.timeCol = some rightTimeCol :=
          eq_of_beq hRightCond.2
        have ihR := pushWatermarkBound_sound m db tsOf watermark right
          { timeCol := rightTimeCol, minTs := b.minTs } hPush.2
          (fun t b' h => hSrc t b' (List.mem_append_right _ h))
        intro row hrow t ht
        simp only [evalFlinkAt, List.mem_flatMap] at hrow
        rcases hrow with ⟨l, _, hOut⟩
        simp only [hNotLeft, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          List.mem_map, List.mem_filter] at hOut
        rcases hOut with ⟨r, ⟨hr, _⟩, rfl⟩
        rw [st_rowOfPairs_append_right leftOut rightOut l r b.timeCol rightTimeCol hNoneL hFindR] at ht
        exact ihR r hr t ht
      · have hRightFalse :
            (!isLeft && (leftOut.find? (fun p => p.2 == b.timeCol)).isNone &&
              (st_findOutSrc rightOut b.timeCol == some rightTimeCol)) = false :=
          Bool.eq_false_iff.mpr hRightCond
        simp [hRightFalse] at hPush
  | .dedup _ _ _ _, _, hPush, _ => by simp [st_watermarkPushable] at hPush
  | .temporalJoin _ _ _ _ _ _ _ _ _, _, hPush, _ => by simp [st_watermarkPushable] at hPush
  | .temporalJoinView _ _ _ _ _ _ _ _ _, _, hPush, _ => by simp [st_watermarkPushable] at hPush
  | .streamJoin _ _ _ _ _ _, _, hPush, _ => by simp [st_watermarkPushable] at hPush
  | .tumbleAgg _ _ _ _ _, _, hPush, _ => by simp [st_watermarkPushable] at hPush
  | .windowAgg _ _ _ _ _, _, hPush, _ => by simp [st_watermarkPushable] at hPush
  | .upsertAgg _ _ _, _, hPush, _ => by simp [st_watermarkPushable] at hPush
  | .topN _ _ _ _, _, hPush, _ => by simp [st_watermarkPushable] at hPush

/-- **Interval-join watermark pruning soundness**:
When every left row satisfies `l.ts ≥ wm_l` and the interval join enforces
`l.ts + lowerMs ≤ r.ts ≤ l.ts + upperMs` (in particular, `|l.ts - r.ts| ≤ δ` with
`lowerMs = -δ, upperMs = δ`), pruning right rows with `r.ts < wm_l + lowerMs`
before the join yields the exact same interval-join output. -/
theorem intervalJoin_watermark_prune_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (tsOf : Option α → Option Int)
    (leftTimeCol rightTimeCol : String) (lowerMs upperMs wm_l : Int)
    (leftKeys rightKeys extraOn : List Sql.Expr)
    (lRows rRows : List (Row α))
    (hLeftWm : st_satisfiesWatermark tsOf { timeCol := leftTimeCol, minTs := wm_l } lRows) :
    let matchPred (l r : Row α) : Bool :=
      let keyOk := keyEq (leftKeys.map fun e => Sql.evalExpr db [[l]] [] e)
                         (rightKeys.map fun e => Sql.evalExpr db [[r]] [] e)
      let timeOk :=
        match tsOf (l leftTimeCol), tsOf (r rightTimeCol) with
        | some lt, some rt => decide (lt + lowerMs ≤ rt && rt ≤ lt + upperMs)
        | _, _ => false
      keyOk && timeOk && Sql.holdsAll db [[l, r]] extraOn
    let prunedR := rRows.filter fun r =>
      match tsOf (r rightTimeCol) with
      | some rt => decide (wm_l + lowerMs ≤ rt)
      | none => false
    lRows.map (fun l => rRows.filter (matchPred l)) =
    lRows.map (fun l => prunedR.filter (matchPred l)) := by
  intro matchPred prunedR
  apply List.map_congr_left
  intro l hl
  dsimp only [prunedR]
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  dsimp only [matchPred]
  cases hlt : tsOf (l leftTimeCol) with
  | none => simp
  | some lt =>
    have hGe : wm_l ≤ lt := hLeftWm l hl lt hlt
    cases hrt : tsOf (r rightTimeCol) with
    | none => simp
    | some rt =>
      by_cases hRange : lt + lowerMs ≤ rt ∧ rt ≤ lt + upperMs
      · have hBound : wm_l + lowerMs ≤ rt := by omega
        simp [hRange.1, hRange.2, hBound]
      · have hDec : decide (lt + lowerMs ≤ rt ∧ rt ≤ lt + upperMs) = false :=
          decide_eq_false hRange
        simp [hDec]

/-! ## 2. `stream.window-join` -/

/-- A stream annotated with a windowing TVF (`tumble` or `hop`) and join key column. -/
structure WindowedStreamSpec where
  table : String
  timeCol : String
  spec : WindowSpec
  keyCol : String
  deriving Repr, DecidableEq

/-- Fused window-aligned join operator: assigns both inputs to windows under a shared
`WindowSpec` and joins only rows in the same `(window_start, window_end)` and matching
join key, avoiding cross-window state retention. -/
structure WindowAlignedJoin where
  leftTable : String
  rightTable : String
  leftTimeCol : String
  rightTimeCol : String
  leftKeyCol : String
  rightKeyCol : String
  spec : WindowSpec
  deriving Repr, DecidableEq

private def st_isTumbleOrHop : WindowSpec → Bool
  | .tumble _ | .hop _ _ => true
  | .cumulate _ _ => false

/-- Decide whether two windowed streams can be fused into a single `WindowAlignedJoin`:
both must use the exact same valid tumbling or hopping `WindowSpec`. -/
def canFuseWindowJoin (l r : WindowedStreamSpec) : Option WindowAlignedJoin :=
  if l.spec == r.spec && l.spec.isValid && st_isTumbleOrHop l.spec then
    some {
      leftTable := l.table
      rightTable := r.table
      leftTimeCol := l.timeCol
      rightTimeCol := r.timeCol
      leftKeyCol := l.keyCol
      rightKeyCol := r.keyCol
      spec := l.spec
    }
  else
    none

/-- Unfused window-join semantics: independently window `lRows` and `rRows` and join on
`(window_start, window_end, key)`. -/
def st_evalUnfusedWindowJoin {α : Type} [DecidableEq α]
    (tsOf : Option α → Option Int)
    (l r : WindowedStreamSpec) (lRows rRows : List (Row α)) :
    List (Int × Int × Row α × Row α) :=
  let winL := lRows.flatMap fun lr =>
    match tsOf (lr l.timeCol) with
    | some lt => (l.spec.windowsFor lt).map fun (ws, we) => (ws, we, lr)
    | none => []
  let winR := rRows.flatMap fun rr =>
    match tsOf (rr r.timeCol) with
    | some rt => (r.spec.windowsFor rt).map fun (ws, we) => (ws, we, rr)
    | none => []
  winL.flatMap fun (lws, lwe, lr) =>
    (winR.filter fun (rws, rwe, rr) =>
      lws == rws && lwe == rwe && keyEq [lr l.keyCol] [rr r.keyCol]).map fun (_, _, rr) =>
      (lws, lwe, lr, rr)

/-- Fused `WindowAlignedJoin` semantics: for each left row and each of its assigned windows
`(ws, we)`, probe only right rows belonging to that exact window `(ws, we)` with matching key. -/
def evalWindowAlignedJoin {α : Type} [DecidableEq α]
    (tsOf : Option α → Option Int)
    (j : WindowAlignedJoin) (lRows rRows : List (Row α)) :
    List (Int × Int × Row α × Row α) :=
  lRows.flatMap fun lr =>
    match tsOf (lr j.leftTimeCol) with
    | none => []
    | some lt =>
      (j.spec.windowsFor lt).flatMap fun (ws, we) =>
        (rRows.filter fun rr =>
          match tsOf (rr j.rightTimeCol) with
          | some rt =>
            (j.spec.windowsFor rt).contains (ws, we) &&
            keyEq [lr j.leftKeyCol] [rr j.rightKeyCol]
          | none => false).map fun rr =>
          (ws, we, lr, rr)

private theorem st_nodup_map_inj {α β : Type} (f : α → β)
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ xs : List α, xs.Nodup → (xs.map f).Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, st_nodup_map_inj f hinj xs h.2⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    exact h.1 (hinj y x hfy ▸ hy)

private theorem st_windowsFor_nodup_tumble_hop (spec : WindowSpec) (t : Int)
    (hValid : spec.isValid = true)
    (hKind : st_isTumbleOrHop spec = true) :
    (spec.windowsFor t).Nodup := by
  cases spec with
  | tumble sz =>
    simp only [WindowSpec.isValid, decide_eq_true_eq] at hValid
    have hNe : (sz == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [WindowSpec.windowsFor, hNe]
  | hop slide sz =>
    simp only [WindowSpec.isValid, Bool.and_eq_true, decide_eq_true_eq] at hValid
    have hSlideNe : (slide == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hSzNe : (sz == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [WindowSpec.windowsFor, hSlideNe, hSzNe, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    apply st_nodup_map_inj
    · intro i j hij
      simp only [Prod.mk.injEq] at hij
      have hMul : Int.ofNat (i * slide) = Int.ofNat (j * slide) := by omega
      have hNat : i * slide = j * slide := Int.ofNat.inj hMul
      exact Nat.eq_of_mul_eq_mul_right hValid.1.1 hNat
    · exact List.nodup_range
  | cumulate _ _ => simp [st_isTumbleOrHop] at hKind

private theorem st_filter_eq_of_nodup {β : Type} [BEq β] [LawfulBEq β]
    (xs : List β) (x : β) (hNodup : xs.Nodup) :
    xs.filter (fun y => x == y) = if xs.contains x then [x] else [] := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    rw [List.nodup_cons] at hNodup
    by_cases hEq : x = hd
    · subst hEq
      have hRest : tl.filter (fun y => x == y) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have hNe : x ≠ y := fun h => hNodup.1 (h ▸ hy)
        simp [beq_eq_false_iff_ne.mpr hNe]
      simp [hRest]
    · have hNe : (x == hd) = false := beq_eq_false_iff_ne.mpr hEq
      have hNe' : (hd == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
      simp only [List.filter_cons, hNe, Bool.false_eq_true, ↓reduceIte,
        List.contains_cons, hNe', Bool.false_or]
      exact ih hNodup.2

private theorem st_windowAligned_right_bucket {α : Type} [DecidableEq α]
    (tsOf : Option α → Option Int) (spec : WindowSpec)
    (rightTimeCol : String) (ws we : Int) (keyMatch : Row α → Bool)
    (hValid : spec.isValid = true)
    (hKind : st_isTumbleOrHop spec = true)
    (rRows : List (Row α)) :
    ((rRows.flatMap fun rr =>
        match tsOf (rr rightTimeCol) with
        | some rt => (spec.windowsFor rt).map fun (rws, rwe) => (rws, rwe, rr)
        | none => []).filter fun (rws, rwe, rr) =>
          ws == rws && we == rwe && keyMatch rr).map (fun (_, _, rr) => (ws, we, rr)) =
    (rRows.filter fun rr =>
      match tsOf (rr rightTimeCol) with
      | some rt => (spec.windowsFor rt).contains (ws, we) && keyMatch rr
      | none => false).map (fun rr => (ws, we, rr)) := by
  induction rRows with
  | nil => rfl
  | cons rr rest ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.filter_cons]
    rw [ih]
    cases hrt : tsOf (rr rightTimeCol) with
    | none => simp
    | some rt =>
      have hNodup := st_windowsFor_nodup_tumble_hop spec rt hValid hKind
      cases hk : keyMatch rr with
      | false =>
        have hHead :
            (((spec.windowsFor rt).map fun (rws, rwe) => (rws, rwe, rr)).filter
              fun (rws, rwe, rr') => ws == rws && we == rwe && keyMatch rr') = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨⟨rws, rwe⟩, _, rfl⟩
          simp [hk]
        simp [hHead]
      | true =>
        have hHead :
            ((((spec.windowsFor rt).map fun (rws, rwe) => (rws, rwe, rr)).filter
              fun (rws, rwe, rr') => ws == rws && we == rwe && keyMatch rr').map
              fun (_, _, rr') => (ws, we, rr')) =
            if (spec.windowsFor rt).contains (ws, we) then [(ws, we, rr)] else [] := by
          rw [List.filter_map, List.map_map]
          have hFiltEq :
              (spec.windowsFor rt).filter
                ((fun (rws, rwe, rr') => ws == rws && we == rwe && keyMatch rr') ∘
                 (fun (rws, rwe) => (rws, rwe, rr))) =
              (spec.windowsFor rt).filter (fun p => (ws, we) == p) := by
            apply List.filter_congr
            intro p _
            rcases p with ⟨rws, rwe⟩
            simp [hk, BEq.beq]
          rw [hFiltEq, st_filter_eq_of_nodup (spec.windowsFor rt) (ws, we) hNodup]
          cases (spec.windowsFor rt).contains (ws, we) <;> simp
        rw [hHead]
        cases hC : (spec.windowsFor rt).contains (ws, we) <;>
          simp only [hC, hk, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
            List.nil_append, List.cons_append, List.map_cons]

private theorem st_flatMap_flatMap {α β γ : Type} (xs : List α) (f : α → List β) (g : β → List γ) :
    (xs.flatMap f).flatMap g = xs.flatMap (fun a => (f a).flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private theorem st_flatMap_congr {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **Soundness of `stream.window-join`**:
When `canFuseWindowJoin l r = some j`, evaluating the fused `WindowAlignedJoin`
produces the exact same output rows as independently windowing both streams and
joining on `(window_start, window_end, key)`. -/
theorem windowAlignedJoin_sound {α : Type} [DecidableEq α]
    (tsOf : Option α → Option Int)
    (l r : WindowedStreamSpec) (j : WindowAlignedJoin)
    (hFuse : canFuseWindowJoin l r = some j)
    (lRows rRows : List (Row α)) :
    evalWindowAlignedJoin tsOf j lRows rRows =
    st_evalUnfusedWindowJoin tsOf l r lRows rRows := by
  unfold canFuseWindowJoin at hFuse
  split at hFuse
  · rename_i hCond
    simp only [Option.some.injEq] at hFuse
    rw [← hFuse]
    simp only [Bool.and_eq_true] at hCond
    have hSpecEq : l.spec = r.spec := eq_of_beq hCond.1.1
    have hValid : l.spec.isValid = true := hCond.1.2
    have hKind : st_isTumbleOrHop l.spec = true := hCond.2
    unfold evalWindowAlignedJoin st_evalUnfusedWindowJoin
    rw [st_flatMap_flatMap]
    apply st_flatMap_congr
    intro lr _
    cases hlt : tsOf (lr l.timeCol) with
    | none => rfl
    | some lt =>
      simp only [List.flatMap_map]
      apply st_flatMap_congr
      intro w _
      rcases w with ⟨ws, we⟩
      rw [← hSpecEq]
      have hBucket := st_windowAligned_right_bucket tsOf l.spec r.timeCol ws we
        (fun rr => keyEq [lr l.keyCol] [rr r.keyCol]) hValid hKind rRows
      have hMap := congrArg (List.map fun (_, _, rr) => (ws, we, lr, rr)) hBucket
      simpa [List.map_map, Function.comp_def] using hMap.symm
  · cases hFuse

/-! ## 3. `stream.duplicate-changes` -/

/-- Flink's top-down `DuplicateChangesTrait` (`allow`, `disallow`, `none`). -/
inductive DuplicateChangesTrait where
  /-- Downstream consumer is idempotent w.r.t. duplicate changelog updates (e.g. PK upsert sink). -/
  | allow
  /-- Downstream consumer requires deduplicated changes (e.g. non-idempotent agg / append sink). -/
  | disallow
  /-- No duplicate-change requirement propagated. -/
  | none
  deriving Repr, DecidableEq

/-- Derive the root `DuplicateChangesTrait` from a sink specification:
a PK-keyed upsert sink is idempotent and yields `.allow`; append-only and retract sinks
yield `.disallow`. -/
def sinkDuplicateChangesTrait (sink : SinkSpec) : DuplicateChangesTrait :=
  match sink.changelog with
  | .upsert pk => if !pk.isEmpty then .allow else .disallow
  | .appendOnly | .retract => .disallow

/-- Top-down propagation of Flink's `DuplicateChangesTrait` through a `FlinkPlan`:
- `filter`, `project`, and temporal lookups preserve `.allow` from the sink;
- `dedup` absorbs duplicates (allowing duplicates on its input);
- stateful aggregations and stream/interval joins require deduplicated inputs (`.disallow`). -/
def inferDuplicateChanges (downstream : DuplicateChangesTrait) :
    FlinkPlan → DuplicateChangesTrait
  | .scan _ => downstream
  | .filter _ input => inferDuplicateChanges downstream input
  | .project _ input => inferDuplicateChanges downstream input
  | .temporalJoin _ probe _ _ _ _ _ _ _ => inferDuplicateChanges downstream probe
  | .temporalJoinView _ probe _ _ _ _ _ _ _ => inferDuplicateChanges downstream probe
  | .dedup input _ _ _ => inferDuplicateChanges .allow input
  | .tumbleAgg _ _ _ _ _ | .windowAgg _ _ _ _ _ | .upsertAgg _ _ _
  | .topN _ _ _ _ | .streamJoin _ _ _ _ _ _ | .intervalJoin _ _ _ _ _ _ _ _ _ _ _ _ =>
    .disallow

/-- Apply a single `(k, v)` upsert to a PK-keyed sink state. -/
def st_applyUpsert {κ ν : Type} [DecidableEq κ]
    (st : κ → Option ν) (k : κ) (v : ν) : κ → Option ν :=
  fun k' => if k' = k then some v else st k'

/-- Apply a changelog stream of `(k, v)` upserts to a PK-keyed sink state. -/
def st_applyUpserts {κ ν : Type} [DecidableEq κ]
    (st : κ → Option ν) (evs : List (κ × ν)) : κ → Option ν :=
  evs.foldl (fun s p => st_applyUpsert s p.1 p.2) st

private theorem st_applyUpsert_idempotent {κ ν : Type} [DecidableEq κ]
    (st : κ → Option ν) (k : κ) (v : ν) :
    st_applyUpsert (st_applyUpsert st k v) k v = st_applyUpsert st k v := by
  funext k'
  unfold st_applyUpsert
  by_cases h : k' = k <;> simp [h]

/-- **Soundness of `stream.duplicate-changes`**:
Applying a duplicate `(k, v)` upsert anywhere in a changelog stream leaves the
final PK-keyed sink state completely unchanged. -/
theorem idempotentSink_ignores_dups {κ ν : Type} [DecidableEq κ]
    (st : κ → Option ν) (pre post : List (κ × ν)) (k : κ) (v : ν) :
    st_applyUpserts st (pre ++ [(k, v), (k, v)] ++ post) =
    st_applyUpserts st (pre ++ [(k, v)] ++ post) := by
  simp only [st_applyUpserts, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [st_applyUpsert_idempotent]

/-! ## 4. `stream.temporal-sort` -/

/-- Streaming `ORDER BY` plan over an event-time stream. -/
structure TemporalSortPlan where
  timeCol : String
  orderBy : List (String × GraphIR.SortDir)
  limit : Option Nat := none
  offset : Option Nat := none
  deriving Repr, DecidableEq

/-- Validate that a streaming `ORDER BY` qualifies for watermark-driven temporal sort:
first sort key is `timeCol ASC`, with no `LIMIT` and no `OFFSET`. -/
def isValidTemporalSort (plan : TemporalSortPlan) : Bool :=
  plan.limit.isNone && plan.offset.isNone &&
  match plan.orderBy with
  | (col, .asc) :: _ => col == plan.timeCol
  | _ => false

/-- Insert `x` into a list already sorted ascending by `tsOf`. -/
private def st_insertByTs {β : Type} (tsOf : β → Int) (x : β) : List β → List β
  | [] => [x]
  | y :: ys => if tsOf x ≤ tsOf y then x :: y :: ys else y :: st_insertByTs tsOf x ys

/-- Insertion sort ascending by event timestamp `tsOf`. -/
private def st_sortByTs {β : Type} (tsOf : β → Int) : List β → List β
  | [] => []
  | x :: xs => st_insertByTs tsOf x (st_sortByTs tsOf xs)

/-- Watermark-triggered bounded-buffer emission:
emits all buffered rows with `tsOf r ≤ wm` sorted ascending by `tsOf`,
and retains rows with `tsOf r > wm` in the buffer. -/
def emitUpToWatermark {β : Type} (tsOf : β → Int) (wm : Int) (buf : List β) :
    List β × List β :=
  let ready := buf.filter fun r => decide (tsOf r ≤ wm)
  let remaining := buf.filter fun r => decide (wm < tsOf r)
  (st_sortByTs tsOf ready, remaining)

/-- The sorted batch emitted by a temporal sort operator at watermark `wm`. -/
def temporalSortWindow {β : Type} (tsOf : β → Int) (wm : Int) (buf : List β) : List β :=
  (emitUpToWatermark tsOf wm buf).1

/-- Pairwise ascending event-time sortedness predicate. -/
def st_sortedByTs {β : Type} (tsOf : β → Int) (xs : List β) : Prop :=
  xs.Pairwise (fun a b => tsOf a ≤ tsOf b)

private theorem st_insertByTs_mem {β : Type} (tsOf : β → Int) (x y : β) (ys : List β) :
    y ∈ st_insertByTs tsOf x ys ↔ y = x ∨ y ∈ ys := by
  induction ys with
  | nil => simp [st_insertByTs]
  | cons z zs ih =>
    unfold st_insertByTs
    split
    · simp [or_assoc]
    · simp only [List.mem_cons, ih]
      constructor
      · intro h
        rcases h with rfl | h'
        · exact Or.inr (Or.inl rfl)
        · rcases h' with rfl | h''
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h'')
      · intro h
        rcases h with rfl | h'
        · exact Or.inr (Or.inl rfl)
        · rcases h' with rfl | h''
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h'')

private theorem st_sortByTs_mem {β : Type} (tsOf : β → Int) (x : β) (xs : List β) :
    x ∈ st_sortByTs tsOf xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [st_sortByTs]
  | cons hd tl ih =>
    simp [st_sortByTs, st_insertByTs_mem, ih]

private theorem st_insertByTs_sorted {β : Type} (tsOf : β → Int) (x : β) :
    ∀ (ys : List β), st_sortedByTs tsOf ys → st_sortedByTs tsOf (st_insertByTs tsOf x ys)
  | [], _ => by simp [st_insertByTs, st_sortedByTs]
  | y :: ys, hSorted => by
    rw [st_sortedByTs, List.pairwise_cons] at hSorted
    unfold st_insertByTs
    split
    · rename_i hLe
      rw [st_sortedByTs, List.pairwise_cons]
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr hSorted⟩
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hLe
      · exact Int.le_trans hLe (hSorted.1 z hzs)
    · rename_i hNotLe
      have hLt : tsOf y ≤ tsOf x := by omega
      rw [st_sortedByTs, List.pairwise_cons]
      refine ⟨fun z hz => ?_, st_insertByTs_sorted tsOf x ys hSorted.2⟩
      rw [st_insertByTs_mem] at hz
      rcases hz with rfl | hzs
      · exact hLt
      · exact hSorted.1 z hzs

private theorem st_sortByTs_sorted {β : Type} (tsOf : β → Int) (xs : List β) :
    st_sortedByTs tsOf (st_sortByTs tsOf xs) := by
  induction xs with
  | nil => simp [st_sortByTs, st_sortedByTs]
  | cons hd tl ih => exact st_insertByTs_sorted tsOf hd (st_sortByTs tsOf tl) ih

/-- **Soundness of `stream.temporal-sort`**:
Emitting all buffered rows with `ts ≤ wm` sorted by `ts` (`temporalSortWindow`) followed
by any sorted future rows whose timestamps satisfy `ts > wm` produces globally sorted output. -/
theorem temporalSort_sound {β : Type} (tsOf : β → Int) (wm : Int)
    (buf future : List β)
    (hFutureSorted : st_sortedByTs tsOf future)
    (hFutureAfter : ∀ r ∈ future, wm < tsOf r) :
    st_sortedByTs tsOf (temporalSortWindow tsOf wm buf ++ future) := by
  unfold temporalSortWindow emitUpToWatermark
  rw [st_sortedByTs, List.pairwise_append]
  refine ⟨st_sortByTs_sorted tsOf _, hFutureSorted, ?_⟩
  intro a ha b hb
  rw [st_sortByTs_mem, List.mem_filter] at ha
  have hLe : tsOf a ≤ wm := of_decide_eq_true ha.2
  have hGt : wm < tsOf b := hFutureAfter b hb
  omega

/-! ## 5. `stream.local-global` & `stream.split-distinct` -/

/-- Flink SQL optimizer configuration for Local-Global (`TWO_PHASE`) and
Split-Distinct (`distinct-agg.split`) streaming aggregation optimizations. -/
structure FlinkAggOptConfig where
  aggPhaseStrategy : String := "AUTO"
  distinctAggSplitEnabled : Bool := false
  distinctAggSplitBucketNum : Nat := 1024
  deriving Repr, DecidableEq

/-- Render Flink SQL `SET` options for a `FlinkAggOptConfig`. -/
def FlinkAggOptConfig.renderFlinkOptions (cfg : FlinkAggOptConfig) : List String :=
  let phase :=
    if cfg.aggPhaseStrategy == "TWO_PHASE" then
      ["SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';"]
    else []
  let split :=
    if cfg.distinctAggSplitEnabled then
      ["SET 'table.optimizer.distinct-agg.split.enabled' = 'true';",
       s!"SET 'table.optimizer.distinct-agg.split.bucket-num' = '{cfg.distinctAggSplitBucketNum}';"]
    else []
  phase ++ split

/-- Check whether a `FlinkPlan` contains any grouped aggregation operator. -/
private def st_planHasGroupedAgg : FlinkPlan → Bool
  | .tumbleAgg _ _ _ gk _ | .windowAgg _ _ _ gk _ | .upsertAgg _ gk _ => !gk.isEmpty
  | .filter _ i | .project _ i | .dedup i _ _ _ | .topN i _ _ _
  | .temporalJoin _ i _ _ _ _ _ _ _ => st_planHasGroupedAgg i
  | .temporalJoinView _ a b _ _ _ _ _ _ | .intervalJoin _ a b _ _ _ _ _ _ _ _ _
  | .streamJoin _ a b _ _ _ => st_planHasGroupedAgg a || st_planHasGroupedAgg b
  | .scan _ => false

private def st_aggsHaveCountDistinct (aggs : List (PartialAgg × String)) : Bool :=
  aggs.any fun (a, _) => match a with | .countDistinct _ => true | _ => false

/-- Check whether a `FlinkPlan` contains any `COUNT(DISTINCT ...)` aggregate. -/
private def st_planHasCountDistinct : FlinkPlan → Bool
  | .tumbleAgg i _ _ _ aggs | .windowAgg i _ _ _ aggs | .upsertAgg i _ aggs =>
    st_aggsHaveCountDistinct aggs || st_planHasCountDistinct i
  | .filter _ i | .project _ i | .dedup i _ _ _ | .topN i _ _ _
  | .temporalJoin _ i _ _ _ _ _ _ _ => st_planHasCountDistinct i
  | .temporalJoinView _ a b _ _ _ _ _ _ | .intervalJoin _ a b _ _ _ _ _ _ _ _ _
  | .streamJoin _ a b _ _ _ => st_planHasCountDistinct a || st_planHasCountDistinct b
  | .scan _ => false

/-- Choose Flink's `TWO_PHASE` local-global aggregation and `distinct-agg.split`
configuration by inspecting a `FlinkPlan` for grouped aggregates and `COUNT(DISTINCT)`. -/
def chooseFlinkAggOptConfig (plan : FlinkPlan) : FlinkAggOptConfig :=
  { aggPhaseStrategy := if st_planHasGroupedAgg plan then "TWO_PHASE" else "AUTO"
    distinctAggSplitEnabled := st_planHasCountDistinct plan }

/-- Apply the SQL-IR counterparts from `CypherLean.Optimize.AggTwoPhase`
(`aggDistinctSplit` and `aggTwoPhaseSplit`) according to a `FlinkAggOptConfig`. -/
def applyFlinkAggOptToQuery (cfg : FlinkAggOptConfig) (q : Sql.Query) : Sql.Query :=
  let q1 := if cfg.distinctAggSplitEnabled then Sql.aggDistinctSplit q else q
  if cfg.aggPhaseStrategy == "TWO_PHASE" then Sql.aggTwoPhaseSplit q1 else q1

/-- Soundness of `applyFlinkAggOptToQuery` via `AggTwoPhase`'s verified passes. -/
theorem applyFlinkAggOptToQuery_sound {α : Type} [Scalar α] [DecidableEq α]
    (hl : Sql.TwoPhaseAggLaws α) (cfg : FlinkAggOptConfig) (db : Tables α) (q : Sql.Query) :
    Sql.evalQuery db (applyFlinkAggOptToQuery cfg q) = Sql.evalQuery db q := by
  unfold applyFlinkAggOptToQuery
  dsimp only
  cases hSplit : cfg.distinctAggSplitEnabled with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hTwo : (cfg.aggPhaseStrategy == "TWO_PHASE") with
    | false => simp
    | true => simp [Sql.aggTwoPhaseSplit_sound hl]
  | true =>
    simp only [↓reduceIte]
    cases hTwo : (cfg.aggPhaseStrategy == "TWO_PHASE") with
    | false => simp [Sql.aggDistinctSplit_sound]
    | true => simp [Sql.aggTwoPhaseSplit_sound hl, Sql.aggDistinctSplit_sound]

private theorem st_filterMap_id_flatten {α : Type} (shards : List (List (Option α))) :
    (shards.map fun s => (s.filterMap id).length).sum =
      (shards.flatten.filterMap id).length := by
  induction shards with
  | nil => simp
  | cons s rest ih =>
    simp [List.filterMap_append, ih]

/-- **Soundness of `stream.local-global` on stream bags**:
Partitioning a stream bag into arbitrary parallel local shards and rolling up local
partial aggregates (`COUNT`, `SUM`, `MIN`, `MAX`) globally yields the exact same result
as aggregating the flattened stream bag directly. -/
theorem localGlobalRollup_sound {α : Type} [Scalar α] [DecidableEq α]
    (hl : Sql.TwoPhaseAggLaws α) (shards : List (List (Option α))) :
    (shards.map fun s => (s.filterMap id).length).sum = (shards.flatten.filterMap id).length ∧
    aggCells .sum (shards.map (aggCells .sum)) = aggCells .sum shards.flatten ∧
    aggCells .min (shards.map (aggCells .min)) = aggCells .min shards.flatten ∧
    aggCells .max (shards.map (aggCells .max)) = aggCells .max shards.flatten :=
  ⟨st_filterMap_id_flatten shards, hl.sum_flatten shards, hl.min_flatten shards, hl.max_flatten shards⟩

/-- Bucketed two-stage `COUNT(DISTINCT)` (Flink `distinct-agg.split`):
hash elements into `numBuckets` buckets, deduplicate and count locally per bucket,
then sum bucket counts globally. -/
def st_splitDistinctCount {β : Type} [DecidableEq β]
    (numBuckets : Nat) (bucket : β → Nat) (xs : List β) : Nat :=
  ((List.range numBuckets).map fun b =>
    ((xs.filter fun x => bucket x % numBuckets == b).eraseDups).length).sum

private theorem st_elem_filter {β : Type} [DecidableEq β]
    (p : β → Bool) (x : β) (hpx : p x = true) :
    ∀ acc : List β, (acc.filter p).elem x = acc.elem x
  | [] => rfl
  | a :: rest => by
    simp only [List.filter_cons, List.elem_cons]
    by_cases hxa : x = a
    · subst hxa
      simp [hpx]
    · have hNe : (x == a) = false := beq_eq_false_iff_ne.mpr hxa
      cases p a <;> simp [hNe, hxa, hpx, st_elem_filter p x hpx rest]

private theorem st_eraseDups_filter {β : Type} [DecidableEq β]
    (p : β → Bool) (xs : List β) :
    (xs.filter p).eraseDups = xs.eraseDups.filter p := by
  have aux : ∀ (l acc : List β),
      List.eraseDups.loop (l.filter p) (acc.filter p) =
      (List.eraseDups.loop l acc).filter p := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp [List.eraseDups.loop, List.filter_reverse]
    | cons x rest ih =>
      intro acc
      simp only [List.filter_cons]
      cases hpx : p x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.eraseDups.loop]
        cases acc.elem x with
        | true =>
          exact ih acc
        | false =>
          have hAcc : (x :: acc).filter p = acc.filter p := by simp [hpx]
          rw [← hAcc]
          exact ih (x :: acc)
      | true =>
        simp only [↓reduceIte, List.eraseDups.loop]
        rw [st_elem_filter p x hpx acc]
        cases acc.elem x with
        | true =>
          exact ih acc
        | false =>
          have hAcc : (x :: acc).filter p = x :: acc.filter p := by simp [hpx]
          rw [← hAcc]
          exact ih (x :: acc)
  simpa [List.eraseDups] using aux xs []

private theorem st_sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem st_sum_eq_zero (xs : List Nat) (h : ∀ x ∈ xs, x = 0) : xs.sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem st_sum_bucket_indicator (n k : Nat) (hk : k < n) :
    ((List.range n).map fun b => if k == b then 1 else 0).sum = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, st_sum_append, List.map_singleton]
    by_cases hkm : k = m
    · subst hkm
      have hZero : ((List.range k).map fun b => if k == b then 1 else 0).sum = 0 := by
        apply st_sum_eq_zero
        intro v hv
        rw [List.mem_map] at hv
        rcases hv with ⟨b, hb, rfl⟩
        rw [List.mem_range] at hb
        have hNe : (k == b) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp [hNe]
      rw [hZero]
      simp
    · have hLt : k < m := by omega
      have hNe : (k == m) = false := beq_eq_false_iff_ne.mpr hkm
      rw [ih hLt]
      simp [hNe]

private theorem st_sum_bucket_lengths {β : Type}
    (numBuckets : Nat) (hPos : 0 < numBuckets) (bucket : β → Nat) (ys : List β) :
    ((List.range numBuckets).map fun b =>
      (ys.filter fun x => bucket x % numBuckets == b).length).sum = ys.length := by
  induction ys with
  | nil =>
    simp only [List.filter_nil, List.length_nil]
    apply st_sum_eq_zero
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨_, _, rfl⟩
    rfl
  | cons y rest ih =>
    have hStep :
        ((List.range numBuckets).map fun b =>
          ((y :: rest).filter fun x => bucket x % numBuckets == b).length).sum =
        ((List.range numBuckets).map fun b =>
          if bucket y % numBuckets == b then 1 else 0).sum +
        ((List.range numBuckets).map fun b =>
          (rest.filter fun x => bucket x % numBuckets == b).length).sum := by
      have hZip : ∀ (bs : List Nat),
          (bs.map fun b => ((y :: rest).filter fun x => bucket x % numBuckets == b).length).sum =
          (bs.map fun b => if bucket y % numBuckets == b then 1 else 0).sum +
          (bs.map fun b => (rest.filter fun x => bucket x % numBuckets == b).length).sum := by
        intro bs
        induction bs with
        | nil => simp
        | cons b bs' ihb =>
          simp only [List.map_cons, List.sum_cons]
          rw [ihb]
          simp only [List.filter_cons]
          cases (bucket y % numBuckets == b) <;> simp <;> omega
      exact hZip (List.range numBuckets)
    rw [hStep, st_sum_bucket_indicator numBuckets (bucket y % numBuckets) (Nat.mod_lt _ hPos), ih]
    simp [Nat.add_comm]

/-- **Soundness of `stream.split-distinct` on stream bags**:
Splitting a stream bag into `numBuckets > 0` hash buckets by distinct key, deduplicating
and counting per bucket, and summing globally equals `xs.eraseDups.length`. -/
theorem splitDistinct_sound {β : Type} [DecidableEq β]
    (numBuckets : Nat) (hPos : 0 < numBuckets) (bucket : β → Nat) (xs : List β) :
    st_splitDistinctCount numBuckets bucket xs = xs.eraseDups.length := by
  unfold st_splitDistinctCount
  have hMap :
      ((List.range numBuckets).map fun b =>
        ((xs.filter fun x => bucket x % numBuckets == b).eraseDups).length) =
      ((List.range numBuckets).map fun b =>
        (xs.eraseDups.filter fun x => bucket x % numBuckets == b).length) := by
    apply List.map_congr_left
    intro b _
    rw [st_eraseDups_filter]
  rw [hMap]
  exact st_sum_bucket_lengths numBuckets hPos bucket xs.eraseDups

/-! ## 6. `stream.append-only-promotion` -/

/-- CDC changelog operation kind (`+I`, `-U`, `+U`, `-D`). -/
inductive ChangelogOp where
  | insert
  | updateBefore
  | updateAfter
  | delete
  deriving Repr, DecidableEq

/-- A versioned CDC stream event keyed by primary key `key` carrying row payload `row`. -/
structure StreamEvent (κ ρ : Type) where
  op : ChangelogOp
  key : κ
  row : ρ
  deriving Repr, DecidableEq

/-- Full CDC upsert semantics for a single event with filter `pred` and projection `proj`. -/
def st_applyCdcEvent {κ ρ ν : Type} [DecidableEq κ]
    (pred : ρ → Bool) (proj : ρ → ν) (st : κ → Option ν) (ev : StreamEvent κ ρ) :
    κ → Option ν :=
  match ev.op with
  | .insert | .updateAfter =>
    fun k => if k = ev.key then (if pred ev.row then some (proj ev.row) else none) else st k
  | .updateBefore | .delete =>
    fun k => if k = ev.key then none else st k

/-- Append-only deduplicated (keep-first) semantics for a single event:
once a key has been emitted, subsequent updates to that key are ignored. -/
def st_applyAppendOnlyEvent {κ ρ ν : Type} [DecidableEq κ]
    (pred : ρ → Bool) (proj : ρ → ν) (st : κ → Option ν) (ev : StreamEvent κ ρ) :
    κ → Option ν :=
  match ev.op with
  | .insert | .updateAfter =>
    fun k =>
      if k = ev.key then
        match st k with
        | some v => some v
        | none => if pred ev.row then some (proj ev.row) else none
      else st k
  | .updateBefore | .delete => st

/-- Evaluate a CDC event stream under full CDC upsert semantics from an empty view state. -/
def st_evalCdc {κ ρ ν : Type} [DecidableEq κ]
    (pred : ρ → Bool) (proj : ρ → ν) (evs : List (StreamEvent κ ρ)) : κ → Option ν :=
  evs.foldl (st_applyCdcEvent pred proj) (fun _ => none)

/-- Evaluate a CDC event stream under append-only deduplicated semantics from an empty view state. -/
def st_evalAppendOnly {κ ρ ν : Type} [DecidableEq κ]
    (pred : ρ → Bool) (proj : ρ → ν) (evs : List (StreamEvent κ ρ)) : κ → Option ν :=
  evs.foldl (st_applyAppendOnlyEvent pred proj) (fun _ => none)

/-- Condition (a): projected columns (and filter outcome) are immutable across all updates
to the same key in `evs`. -/
def isImmutableProjection {κ ρ ν : Type} (pred : ρ → Bool) (proj : ρ → ν)
    (evs : List (StreamEvent κ ρ)) : Prop :=
  ∀ e₁ ∈ evs, ∀ e₂ ∈ evs, e₁.key = e₂.key →
    pred e₁.row = pred e₂.row ∧ proj e₁.row = proj e₂.row

/-- Condition (b): `pred` selects a monotonic terminal state — once a key satisfies `pred`,
every later event for that key remains terminal (`pred = true`) with immutable projected columns. -/
def isMonotonicTerminalFilter {κ ρ ν : Type} (pred : ρ → Bool) (proj : ρ → ν)
    (evs : List (StreamEvent κ ρ)) : Prop :=
  ∀ (i j : Nat) (hi : i < evs.length) (hj : j < evs.length), i ≤ j →
    evs[i].key = evs[j].key →
    pred evs[i].row = true →
    pred evs[j].row = true ∧ proj evs[j].row = proj evs[i].row

private theorem st_immutable_implies_monotonic {κ ρ ν : Type}
    (pred : ρ → Bool) (proj : ρ → ν) (evs : List (StreamEvent κ ρ))
    (hImm : isImmutableProjection pred proj evs) :
    isMonotonicTerminalFilter pred proj evs := by
  intro i j hi hj _ hKey hPred
  have hPair := hImm evs[i] (List.getElem_mem hi) evs[j] (List.getElem_mem hj) hKey
  exact ⟨hPair.1.symm.trans hPred, hPair.2.symm⟩

private theorem st_promotion_aux {κ ρ ν : Type} [DecidableEq κ]
    (pred : ρ → Bool) (proj : ρ → ν)
    (evs : List (StreamEvent κ ρ))
    (hNoDel : ∀ ev ∈ evs, ev.op = .insert ∨ ev.op = .updateAfter)
    (hMono : isMonotonicTerminalFilter pred proj evs) :
    ∀ (n : Nat) (hn : n ≤ evs.length),
      let pref := evs.take n
      let stCdc := pref.foldl (st_applyCdcEvent pred proj) (fun _ => none)
      let stApp := pref.foldl (st_applyAppendOnlyEvent pred proj) (fun _ => none)
      stCdc = stApp ∧
      (∀ k v, stCdc k = some v →
        ∃ (i : Nat) (hi : i < n),
          have hi' : i < evs.length := Nat.lt_of_lt_of_le hi hn
          evs[i].key = k ∧ pred evs[i].row = true ∧ proj evs[i].row = v) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨rfl, fun k v hv => ?_⟩
    simp at hv
  | succ m ih =>
    intro hm
    have hmLe : m ≤ evs.length := Nat.le_of_succ_le hm
    obtain ⟨hEq, hWit⟩ := ih hmLe
    have hTake : evs.take (m + 1) = evs.take m ++ [evs[m]] :=
      List.take_succ_eq_append_getElem hm
    simp only [hTake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    let stCdc := (evs.take m).foldl (st_applyCdcEvent pred proj) (fun _ => none)
    let stApp := (evs.take m).foldl (st_applyAppendOnlyEvent pred proj) (fun _ => none)
    have hOp := hNoDel evs[m] (List.getElem_mem hm)
    have hStepEq : st_applyCdcEvent pred proj stCdc evs[m] =
        st_applyAppendOnlyEvent pred proj stApp evs[m] := by
      have hEq' : stCdc = stApp := hEq
      rw [← hEq']
      funext k
      rcases hOp with hIns | hUpd
      · simp only [st_applyCdcEvent, st_applyAppendOnlyEvent, hIns]
        by_cases hk : k = evs[m].key
        · subst hk
          simp only [↓reduceIte]
          cases hCur : stCdc evs[m].key with
          | none => rfl
          | some v =>
            obtain ⟨i, hi, hKeyI, hPredI, hProjI⟩ := hWit evs[m].key v hCur
            have hi' : i < evs.length := Nat.lt_of_lt_of_le hi hmLe
            have hTerm := hMono i m hi' hm (Nat.le_of_lt hi) hKeyI hPredI
            simp [hTerm.1, hTerm.2, hProjI]
        · simp [hk]
      · simp only [st_applyCdcEvent, st_applyAppendOnlyEvent, hUpd]
        by_cases hk : k = evs[m].key
        · subst hk
          simp only [↓reduceIte]
          cases hCur : stCdc evs[m].key with
          | none => rfl
          | some v =>
            obtain ⟨i, hi, hKeyI, hPredI, hProjI⟩ := hWit evs[m].key v hCur
            have hi' : i < evs.length := Nat.lt_of_lt_of_le hi hmLe
            have hTerm := hMono i m hi' hm (Nat.le_of_lt hi) hKeyI hPredI
            simp [hTerm.1, hTerm.2, hProjI]
        · simp [hk]
    refine ⟨hStepEq, ?_⟩
    intro k v hv
    rcases hOp with hIns | hUpd
    · simp only [st_applyCdcEvent, hIns] at hv
      by_cases hk : k = evs[m].key
      · subst hk
        simp only [↓reduceIte] at hv
        cases hp : pred evs[m].row with
        | false => simp [hp] at hv
        | true =>
          simp only [hp, ↓reduceIte, Option.some.injEq] at hv
          exact ⟨m, Nat.lt_succ_self m, rfl, hp, hv⟩
      · simp only [hk, ↓reduceIte] at hv
        obtain ⟨i, hi, hKeyI, hPredI, hProjI⟩ := hWit k v hv
        exact ⟨i, Nat.lt_succ_of_lt hi, hKeyI, hPredI, hProjI⟩
    · simp only [st_applyCdcEvent, hUpd] at hv
      by_cases hk : k = evs[m].key
      · subst hk
        simp only [↓reduceIte] at hv
        cases hp : pred evs[m].row with
        | false => simp [hp] at hv
        | true =>
          simp only [hp, ↓reduceIte, Option.some.injEq] at hv
          exact ⟨m, Nat.lt_succ_self m, rfl, hp, hv⟩
      · simp only [hk, ↓reduceIte] at hv
        obtain ⟨i, hi, hKeyI, hPredI, hProjI⟩ := hWit k v hv
        exact ⟨i, Nat.lt_succ_of_lt hi, hKeyI, hPredI, hProjI⟩

/-- **Soundness of `stream.append-only-promotion`**:
When a versioned CDC source has no hard deletes (`insert` / `updateAfter` only) and either
(a) the projected columns are immutable across updates (`isImmutableProjection`), or
(b) the filter selects a monotonic terminal state (`isMonotonicTerminalFilter`),
the materialized view state under append-only deduplicated semantics equals full CDC
upsert semantics. -/
theorem appendOnlyPromotion_sound {κ ρ ν : Type} [DecidableEq κ]
    (pred : ρ → Bool) (proj : ρ → ν) (evs : List (StreamEvent κ ρ))
    (hNoDel : ∀ ev ∈ evs, ev.op = .insert ∨ ev.op = .updateAfter)
    (hCond : isImmutableProjection pred proj evs ∨ isMonotonicTerminalFilter pred proj evs) :
    st_evalAppendOnly pred proj evs = st_evalCdc pred proj evs := by
  have hMono : isMonotonicTerminalFilter pred proj evs :=
    match hCond with
    | .inl hImm => st_immutable_implies_monotonic pred proj evs hImm
    | .inr hM => hM
  have hAll := (st_promotion_aux pred proj evs hNoDel hMono evs.length (Nat.le_refl _)).1
  simpa [st_evalAppendOnly, st_evalCdc, List.take_length] using hAll.symm

end CypherLean.Materialize
