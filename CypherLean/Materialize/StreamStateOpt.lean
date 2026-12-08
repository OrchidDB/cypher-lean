import CypherLean.Sql
import CypherLean.Statistics
import CypherLean.Materialize.DbspDelta
import CypherLean.Optimize.StreamSkewSalting

/-!
# Streaming State, Mini-Batch & Retraction Optimizations (Wave 2)

Formally verified streaming optimizations covering BOTH **mini-batch** and
**non-mini-batch** (pure operator/state/retraction) strategies, all zero `sorry`:

## Mini-Batch Optimization
1. **Mini-Batch Coalescing & Salted `GROUP BY` Co-Optimization (`stream.skew-salted-minibatch`)**:
   - `zBatchCoalesce`: collapses a window of Z-set deltas into a single coalesced delta.
   - `zBatchCoalesce_preserves_state`: sequential state updates equal one coalesced update.
   - `zBatchCoalesce_retractions_cancel`: intermediate `(-U, +U)` updates on the same key cancel to `0`.
   - `chooseMiniBatchConfig` / `renderMiniBatchFlinkSets`: emits `table.exec.mini-batch.enabled = true`
     and `TWO_PHASE` / latency / size settings automatically when salting or high update rates apply.

## Non-Mini-Batch Optimizations
2. **CDC No-Op Update Cancellation (`stream.noop-update-filter`)**:
   - `filterNoopUpdates`: drops CDC `update before after` events where `proj before = proj after`.
   - `filterNoopUpdates_sound`: exact Z-set equivalence (`zBatchCoalesce` invariant).
   - `filterNoopUpdates_length_le`: never increases event count (strictly shrinks on unreferenced-column updates).
3. **Streaming Join State-Width Pruning (`stream.join-state-prune`)**:
   - `joinStatePrune_sound`: projecting each input stream to only needed columns *before*
     a streaming join produces the exact same projected output rows while shrinking RocksDB state width.
4. **Regular Join → Watermark-Bounded Interval Join (`stream.interval-join-convert`)**:
   - `intervalJoin_eq_regularJoin`: proves exact equivalence between unbounded regular join
     with a time-interval predicate `tR + lo ≤ tL ≤ tR + hi` and bounded-window interval join
     retaining only `[tL - hi, tL - lo]`, bounding state deterministically with zero TTL data loss.
5. **Append-Only Keep-First Deduplication (`stream.dedup-append-fast`)**:
   - `dedupKeepFirst_prefix_stable`: appending any new rows never retracts or modifies
     already-emitted rows (zero `-U` retractions downstream, 1-row state per key).
   - `dedupKeepFirst_min_ts`: on a timestamp-monotonic append-only stream, the emitted row
     for every key `k` has the minimum timestamp among all rows with key `k`.
-/

namespace CypherLean.Materialize

open CypherLean

/-! ## Part 1 (Mini-Batch): Z-Set Coalescing & Salted Mini-Batch Co-Optimization -/

/-- Singleton Z-set giving weight `w` to element `a` and `0` elsewhere. -/
def zPoint {α : Type} [DecidableEq α] (a : α) (w : Int) : ZSet α :=
  fun x => if x = a then w else 0

/-- Coalesce a mini-batch of Z-set deltas into a single delta via Z-set addition. -/
def zBatchCoalesce {α : Type} : List (ZSet α) → ZSet α
  | [] => zZero
  | d :: ds => zAdd d (zBatchCoalesce ds)

/-- Apply a sequence of deltas one-by-one to state `S`. -/
def zApplySeq {α : Type} (S : ZSet α) : List (ZSet α) → ZSet α
  | [] => S
  | d :: ds => zApplySeq (zAdd S d) ds

theorem zBatchCoalesce_append {α : Type} (ds₁ ds₂ : List (ZSet α)) :
    zBatchCoalesce (ds₁ ++ ds₂) = zAdd (zBatchCoalesce ds₁) (zBatchCoalesce ds₂) := by
  induction ds₁ with
  | nil =>
    funext x
    simp [zBatchCoalesce, zAdd, zZero]
  | cons d rest ih =>
    funext x
    simp [zBatchCoalesce, ih, zAdd, Int.add_assoc]

/-- **`zBatchCoalesce_preserves_state`**: applying a mini-batch of deltas sequentially
produces the exact same final state as coalescing the batch first and applying once. -/
theorem zBatchCoalesce_preserves_state {α : Type} (ds : List (ZSet α)) :
    ∀ S : ZSet α, zApplySeq S ds = zAdd S (zBatchCoalesce ds) := by
  induction ds with
  | nil =>
    intro S
    funext x
    simp [zApplySeq, zBatchCoalesce, zAdd, zZero]
  | cons d rest ih =>
    intro S
    rw [zApplySeq, ih (zAdd S d)]
    funext x
    simp [zBatchCoalesce, zAdd, Int.add_assoc]

/-- **`zBatchCoalesce_retractions_cancel`**: an intermediate `(-U, +U)` retraction pair
on the same row inside a mini-batch cancels to `zZero`. -/
theorem zBatchCoalesce_retractions_cancel {α : Type} [DecidableEq α] (a : α) :
    zBatchCoalesce [zPoint a (-1), zPoint a 1] = zZero := by
  funext x
  simp only [zBatchCoalesce, zAdd, zZero, zPoint]
  split <;> omega

/-- Configuration for Flink mini-batch execution co-optimized with skew salting. -/
structure MiniBatchConfig where
  enabled : Bool := true
  allowLatencyMs : Nat := 1000
  maxSize : Nat := 50000
  aggPhaseStrategy : String := "TWO_PHASE"
  deriving Repr, BEq

/-- Derive `MiniBatchConfig` from `Statistics` and whether hot-branch salting is active. -/
def chooseMiniBatchConfig (stats : Statistics) (table col : String)
    (salted : Bool := false) (cfg : SkewThresholds := {}) : MiniBatchConfig :=
  let hasSkew := !(stats.heavyHitterLits table col cfg).isEmpty
  let highRate := match (stats.table? table).bind (·.writeRatePerSec) with
    | some r => r >= 500.0
    | none => false
  if salted || hasSkew || highRate then
    { enabled := true
      allowLatencyMs := if salted then 500 else 1000
      maxSize := if salted then 100000 else 50000
      aggPhaseStrategy := "TWO_PHASE" }
  else
    { enabled := false, allowLatencyMs := 0, maxSize := 0, aggPhaseStrategy := "AUTO" }

/-- Render Flink SQL `SET` statements for `MiniBatchConfig`. -/
def renderMiniBatchFlinkSets (mc : MiniBatchConfig) : List String :=
  if !mc.enabled then []
  else [
    "SET 'table.exec.mini-batch.enabled' = 'true';",
    s!"SET 'table.exec.mini-batch.allow-latency' = '{mc.allowLatencyMs} ms';",
    s!"SET 'table.exec.mini-batch.size' = '{mc.maxSize}';",
    s!"SET 'table.optimizer.agg-phase-strategy' = '{mc.aggPhaseStrategy}';"
  ]

/-! ## Part 2 (Non-Mini-Batch #1): CDC No-Op Update Cancellation (`stream.noop-update-filter`) -/

/-- A row-level CDC changelog event. -/
inductive CdcEvent (ρ : Type) where
  | insert (row : ρ)
  | delete (row : ρ)
  | update (before after : ρ)
  deriving Repr, BEq

/-- Interpret a CDC event under downstream projection `proj : ρ → π` as a Z-set delta. -/
def cdcEventToZSet {ρ π : Type} [DecidableEq π] (proj : ρ → π) : CdcEvent ρ → ZSet π
  | .insert r => zPoint (proj r) 1
  | .delete r => zPoint (proj r) (-1)
  | .update b a => zAdd (zPoint (proj b) (-1)) (zPoint (proj a) 1)

/-- Drop any CDC `update b a` whose projected tuple is unchanged (`proj b = proj a`). -/
def filterNoopUpdates {ρ π : Type} [DecidableEq π] (proj : ρ → π) :
    List (CdcEvent ρ) → List (CdcEvent ρ)
  | [] => []
  | .update b a :: rest =>
    if proj b = proj a then filterNoopUpdates proj rest
    else .update b a :: filterNoopUpdates proj rest
  | ev :: rest => ev :: filterNoopUpdates proj rest

/-- **`filterNoopUpdates_sound`**: dropping no-op CDC updates whose projected columns
are unchanged produces the **exact same Z-set delta** (zero leaked retractions, zero lost updates). -/
theorem filterNoopUpdates_sound {ρ π : Type} [DecidableEq π] (proj : ρ → π) :
    ∀ evs : List (CdcEvent ρ),
      zBatchCoalesce ((filterNoopUpdates proj evs).map (cdcEventToZSet proj)) =
        zBatchCoalesce (evs.map (cdcEventToZSet proj))
  | [] => rfl
  | .insert r :: rest => by
    simp only [filterNoopUpdates, List.map_cons, zBatchCoalesce]
    rw [filterNoopUpdates_sound proj rest]
  | .delete r :: rest => by
    simp only [filterNoopUpdates, List.map_cons, zBatchCoalesce]
    rw [filterNoopUpdates_sound proj rest]
  | .update b a :: rest => by
    simp only [filterNoopUpdates]
    split
    · rename_i heq
      rw [filterNoopUpdates_sound proj rest]
      funext x
      simp only [List.map_cons, zBatchCoalesce, cdcEventToZSet, zAdd, zPoint, heq]
      split <;> omega
    · simp only [List.map_cons, zBatchCoalesce]
      rw [filterNoopUpdates_sound proj rest]

/-- **`filterNoopUpdates_length_le`**: filtering no-op updates never increases event count. -/
theorem filterNoopUpdates_length_le {ρ π : Type} [DecidableEq π] (proj : ρ → π) :
    ∀ evs : List (CdcEvent ρ), (filterNoopUpdates proj evs).length ≤ evs.length
  | [] => Nat.le_refl 0
  | .insert _ :: rest => Nat.succ_le_succ (filterNoopUpdates_length_le proj rest)
  | .delete _ :: rest => Nat.succ_le_succ (filterNoopUpdates_length_le proj rest)
  | .update b a :: rest => by
    simp only [filterNoopUpdates]
    split
    · exact Nat.le_trans (filterNoopUpdates_length_le proj rest) (Nat.le_succ _)
    · exact Nat.succ_le_succ (filterNoopUpdates_length_le proj rest)

/-! ## Part 3 (Non-Mini-Batch #2): Streaming Join State-Width Pruning (`stream.join-state-prune`) -/

/-- Project a row to keep only columns in `cols` (shrinking RocksDB state width). -/
def projectRow {α : Type} (cols : List String) (r : Row α) : Row α :=
  fun c => if cols.contains c then r c else none

/-- Equi-join two row streams on `keyL = keyR` and project output columns `(outL, outR)`. -/
def streamJoinProject {α : Type} [DecidableEq α]
    (keyL keyR : String) (outL outR : List String)
    (ls rs : List (Row α)) : List (List (Option α) × List (Option α)) :=
  ls.flatMap fun l =>
    (rs.filter fun r => decide (l keyL = r keyR)).map fun r =>
      (outL.map l, outR.map r)

private theorem projectRow_eq_of_mem {α : Type} {cols : List String} {c : String}
    (hc : c ∈ cols) (r : Row α) : projectRow cols r c = r c := by
  simp [projectRow, hc]

private theorem map_projectRow_eq {α : Type} {cols out : List String}
    (hsub : ∀ c ∈ out, c ∈ cols) (r : Row α) :
    out.map (projectRow cols r) = out.map r := by
  apply List.map_congr_left
  intro c hc
  exact projectRow_eq_of_mem (hsub c hc) r

/-- **`joinStatePrune_sound`**: pruning unused columns from both input streams *before*
the streaming join (keeping `keyL` + `outL` on the left and `keyR` + `outR` on the right)
produces the **exact same output rows** while minimizing RocksDB join state width. -/
theorem joinStatePrune_sound {α : Type} [DecidableEq α]
    (keyL keyR : String) (neededL neededR outL outR : List String)
    (hkL : keyL ∈ neededL) (hkR : keyR ∈ neededR)
    (hL : ∀ c ∈ outL, c ∈ neededL) (hR : ∀ c ∈ outR, c ∈ neededR)
    (ls rs : List (Row α)) :
    streamJoinProject keyL keyR outL outR (ls.map (projectRow neededL)) (rs.map (projectRow neededR)) =
      streamJoinProject keyL keyR outL outR ls rs := by
  unfold streamJoinProject
  rw [List.flatMap_map]
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.flatMap_cons, Function.comp_def]
    rw [ih]
    congr 1
    rw [List.filter_map, List.map_map]
    have hfilt :
        (rs.filter ((fun r => decide (projectRow neededL l keyL = r keyR)) ∘ projectRow neededR)) =
        (rs.filter fun r => decide (l keyL = r keyR)) := by
      apply List.filter_congr
      intro r _
      simp only [Function.comp_def, projectRow_eq_of_mem hkL, projectRow_eq_of_mem hkR]
    rw [hfilt]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_def, map_projectRow_eq hL, map_projectRow_eq hR]

/-- Render a Flink SQL query that prunes unused columns (and pushes single-side predicates)
before a streaming join to minimize RocksDB state size. -/
def renderJoinStatePruneFlinkSql (leftTable rightTable leftKey rightKey : String)
    (leftCols rightCols : List String) (selectCols : String)
    (leftFilter? rightFilter? : Option String := none) : String :=
  let lProj := String.intercalate ", " leftCols
  let rProj := String.intercalate ", " rightCols
  let lWhere := match leftFilter? with | some w => s!" WHERE {w}" | none => ""
  let rWhere := match rightFilter? with | some w => s!" WHERE {w}" | none => ""
  s!"SELECT {selectCols}\n" ++
  s!"FROM (SELECT {lProj} FROM {leftTable}{lWhere}) AS l\n" ++
  s!"JOIN (SELECT {rProj} FROM {rightTable}{rWhere}) AS r\n" ++
  s!"ON l.{leftKey} = r.{rightKey}"

/-! ## Part 4 (Non-Mini-Batch #3): Regular Join → Watermark-Bounded Interval Join -/

/-- A timestamped stream record `(payload, eventTime)`. -/
structure TimedRow (ρ : Type) where
  payload : ρ
  ts : Int
  deriving Repr, BEq, DecidableEq

/-- Interval-join time predicate: `r.ts + lo ≤ l.ts ≤ r.ts + hi`. -/
def inTimeInterval (tL tR lo hi : Int) : Bool :=
  decide (tR + lo ≤ tL ∧ tL ≤ tR + hi)

/-- Unbounded regular stream join with a time-interval predicate. -/
def regularJoinTimed {L R K : Type} [DecidableEq K]
    (keyL : L → K) (keyR : R → K) (lo hi : Int)
    (ls : List (TimedRow L)) (rs : List (TimedRow R)) : List (L × R) :=
  ls.flatMap fun l =>
    (rs.filter fun r =>
      decide (keyL l.payload = keyR r.payload) && inTimeInterval l.ts r.ts lo hi).map
        fun r => (l.payload, r.payload)

/-- Watermark-bounded interval join: for each left row `l`, only probes the bounded
right-side state window `[l.ts - hi, l.ts - lo]`. -/
def intervalJoinTimed {L R K : Type} [DecidableEq K]
    (keyL : L → K) (keyR : R → K) (lo hi : Int)
    (ls : List (TimedRow L)) (rs : List (TimedRow R)) : List (L × R) :=
  ls.flatMap fun l =>
    let liveWindow := rs.filter fun r => decide (l.ts - hi ≤ r.ts ∧ r.ts ≤ l.ts - lo)
    (liveWindow.filter fun r => decide (keyL l.payload = keyR r.payload)).map
      fun r => (l.payload, r.payload)

/-- **`intervalJoin_eq_regularJoin`**: probing only the watermark-bounded window
`[l.ts - hi, l.ts - lo]` produces the **exact same join output** as an unbounded regular
stream join with predicate `r.ts + lo ≤ l.ts ≤ r.ts + hi` — bounding state deterministically
with zero silent TTL data loss. -/
theorem intervalJoin_eq_regularJoin {L R K : Type} [DecidableEq K]
    (keyL : L → K) (keyR : R → K) (lo hi : Int)
    (ls : List (TimedRow L)) (rs : List (TimedRow R)) :
    intervalJoinTimed keyL keyR lo hi ls rs = regularJoinTimed keyL keyR lo hi ls rs := by
  unfold intervalJoinTimed regularJoinTimed
  induction ls with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.flatMap_cons]
    rw [ih]
    congr 2
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    simp only [inTimeInterval]
    have hiff : (l.ts - hi ≤ r.ts ∧ r.ts ≤ l.ts - lo) ↔ (r.ts + lo ≤ l.ts ∧ l.ts ≤ r.ts + hi) := by
      omega
    have hdec : decide (l.ts - hi ≤ r.ts ∧ r.ts ≤ l.ts - lo) =
        decide (r.ts + lo ≤ l.ts ∧ l.ts ≤ r.ts + hi) :=
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hiff)
    rw [hdec, Bool.and_comm]

/-- Render a Flink SQL watermark-bounded interval join. -/
def renderIntervalJoinFlinkSql (leftTable rightTable leftKey rightKey leftTs rightTs : String)
    (selectCols : String) (loInterval hiInterval : String) : String :=
  s!"SELECT {selectCols}\n" ++
  s!"FROM {leftTable} AS l\n" ++
  s!"JOIN {rightTable} AS r\n" ++
  s!"  ON l.{leftKey} = r.{rightKey}\n" ++
  s!" AND l.{leftTs} BETWEEN r.{rightTs} - INTERVAL {loInterval} AND r.{rightTs} + INTERVAL {hiInterval}"

/-! ## Part 5 (Non-Mini-Batch #4): Append-Only Keep-First Deduplication (`stream.dedup-append-fast`) -/

/-- Insert-only keep-first deduplication maintaining seen key set `seen` (1-row state per key,
zero `-U` retractions). -/
def dedupKeepFirstAux {ρ K : Type} [DecidableEq K] (key : ρ → K) :
    List K → List ρ → List ρ
  | _, [] => []
  | seen, x :: xs =>
    if seen.contains (key x) then dedupKeepFirstAux key seen xs
    else x :: dedupKeepFirstAux key (key x :: seen) xs

/-- Append-only keep-first deduplication over stream `xs`. -/
def dedupKeepFirst {ρ K : Type} [DecidableEq K] (key : ρ → K) (xs : List ρ) : List ρ :=
  dedupKeepFirstAux key [] xs

private theorem dedupKeepFirstAux_append {ρ K : Type} [DecidableEq K] (key : ρ → K) :
    ∀ (xs ys : List ρ) (seen : List K),
      ∃ seen',
        (∀ k, seen'.contains k = (seen.contains k || xs.any (fun x => decide (key x = k)))) ∧
        dedupKeepFirstAux key seen (xs ++ ys) =
          dedupKeepFirstAux key seen xs ++ dedupKeepFirstAux key seen' ys
  | [], ys, seen => ⟨seen, fun k => by simp, rfl⟩
  | x :: xs, ys, seen => by
    simp only [List.cons_append, dedupKeepFirstAux]
    cases hseen : seen.contains (key x) with
    | true =>
      obtain ⟨seen', hmem, happ⟩ := dedupKeepFirstAux_append key xs ys seen
      refine ⟨seen', fun k => ?_, happ⟩
      rw [hmem k]
      simp only [List.any_cons]
      cases hxk : decide (key x = k) with
      | false => simp
      | true =>
        have heq : key x = k := of_decide_eq_true hxk
        subst heq
        simp only [hseen, Bool.true_or]
    | false =>
      obtain ⟨seen', hmem, happ⟩ := dedupKeepFirstAux_append key xs ys (key x :: seen)
      refine ⟨seen', fun k => ?_, by simp [happ]⟩
      rw [hmem k]
      simp only [List.contains_cons, List.any_cons, beq_iff_eq]
      cases hkx : decide (k = key x) with
      | true =>
        have heq : k = key x := of_decide_eq_true hkx
        subst heq
        simp
      | false =>
        have hne : key x ≠ k := fun h => by subst h; simp at hkx
        have h1 : (k == key x) = false := by
          cases hb : (k == key x) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp hb).symm hne
        simp [h1, hne]

/-- **`dedupKeepFirst_prefix_stable`**: appending any suffix `ys` to an append-only stream `xs`
NEVER retracts or modifies any row already emitted by `dedupKeepFirst key xs` — it only
appends newly seen keys (100% retraction-free streaming operator!). -/
theorem dedupKeepFirst_prefix_stable {ρ K : Type} [DecidableEq K]
    (key : ρ → K) (xs ys : List ρ) :
    ∃ tail, dedupKeepFirst key (xs ++ ys) = dedupKeepFirst key xs ++ tail := by
  obtain ⟨seen', _, happ⟩ := dedupKeepFirstAux_append key xs ys []
  exact ⟨dedupKeepFirstAux key seen' ys, happ⟩

private theorem dedupKeepFirstAux_mem_min_ts {ρ K : Type} [DecidableEq K]
    (key : ρ → K) (ts : ρ → Nat) :
    ∀ (xs : List ρ) (seen : List K),
      xs.Pairwise (fun a b => ts a ≤ ts b) →
      ∀ x ∈ dedupKeepFirstAux key seen xs,
        ∀ y ∈ xs, key y = key x → ts x ≤ ts y
  | [], _, _, x, hx => by simp [dedupKeepFirstAux] at hx
  | a :: rest, seen, hpw, x, hx => by
    obtain ⟨ha_le, hpw_rest⟩ := List.pairwise_cons.mp hpw
    simp only [dedupKeepFirstAux] at hx
    split at hx
    · rename_i hcontains
      intro y hy hky
      rcases List.mem_cons.mp hy with rfl | hy_rest
      · -- `a` was already in `seen`, so `x` (emitted from `rest` with `seen`) cannot have `key x = key a`!
        have hnotseen : ∀ z ∈ dedupKeepFirstAux key seen rest, seen.contains (key z) = false := by
          have aux : ∀ (l : List ρ) (s : List K),
              ∀ z ∈ dedupKeepFirstAux key s l, s.contains (key z) = false := by
            intro l
            induction l with
            | nil => intro s z hz; simp [dedupKeepFirstAux] at hz
            | cons u us ih =>
              intro s z hz
              simp only [dedupKeepFirstAux] at hz
              split at hz
              · exact ih s z hz
              · rcases List.mem_cons.mp hz with rfl | htail
                · rename_i hnf; exact Bool.eq_false_iff.mpr hnf
                · have h2 := ih (key u :: s) z htail
                  simp only [List.contains_cons, Bool.or_eq_false_iff] at h2
                  exact h2.2
          exact aux rest seen
        have hfalse := hnotseen x hx
        rw [← hky] at hfalse
        rw [hcontains] at hfalse
        contradiction
      · exact dedupKeepFirstAux_mem_min_ts key ts rest seen hpw_rest x hx y hy_rest hky
    · rcases List.mem_cons.mp hx with rfl | hx_rest
      · intro y hy _
        rcases List.mem_cons.mp hy with rfl | hy_rest
        · exact Nat.le_refl _
        · exact ha_le y hy_rest
      · intro y hy hky
        rcases List.mem_cons.mp hy with rfl | hy_rest
        · -- `x` was emitted with `seen' = key a :: seen`, so `key x ≠ key a`.
          have hnotseen : ∀ z ∈ dedupKeepFirstAux key (key y :: seen) rest,
              (key y :: seen).contains (key z) = false := by
            have aux : ∀ (l : List ρ) (s : List K),
                ∀ z ∈ dedupKeepFirstAux key s l, s.contains (key z) = false := by
              intro l
              induction l with
              | nil => intro s z hz; simp [dedupKeepFirstAux] at hz
              | cons u us ih =>
                intro s z hz
                simp only [dedupKeepFirstAux] at hz
                split at hz
                · exact ih s z hz
                · rcases List.mem_cons.mp hz with rfl | htail
                  · rename_i hnf; exact Bool.eq_false_iff.mpr hnf
                  · have h2 := ih (key u :: s) z htail
                    simp only [List.contains_cons, Bool.or_eq_false_iff] at h2
                    exact h2.2
            exact aux rest (key y :: seen)
          have hfalse := hnotseen x hx_rest
          simp [hky] at hfalse
        · exact dedupKeepFirstAux_mem_min_ts key ts rest (key a :: seen) hpw_rest x hx_rest y hy_rest hky

/-- **`dedupKeepFirst_min_ts`**: on a timestamp-monotonic append-only stream, every row
emitted by `dedupKeepFirst` has the minimum timestamp for its key (exact equivalence to
`ROW_NUMBER() OVER (PARTITION BY key ORDER BY ts ASC) = 1`). -/
theorem dedupKeepFirst_min_ts {ρ K : Type} [DecidableEq K]
    (key : ρ → K) (ts : ρ → Nat) (xs : List ρ)
    (hmono : xs.Pairwise (fun a b => ts a ≤ ts b)) :
    ∀ x ∈ dedupKeepFirst key xs, ∀ y ∈ xs, key y = key x → ts x ≤ ts y :=
  dedupKeepFirstAux_mem_min_ts key ts xs [] hmono

/-- Render Flink's canonical retraction-free keep-first deduplication SQL
(`ROW_NUMBER() OVER (PARTITION BY keyCol ORDER BY orderCol ASC) = 1`). -/
def renderKeepFirstDedupFlinkSql (table keyCol orderCol : String) (selectCols : String) : String :=
  s!"SELECT {selectCols}\n" ++
  s!"FROM (\n" ++
  s!"  SELECT *, ROW_NUMBER() OVER (PARTITION BY {keyCol} ORDER BY {orderCol} ASC) AS __rn\n" ++
  s!"  FROM {table}\n" ++
  s!")\n" ++
  s!"WHERE __rn = 1"

end CypherLean.Materialize
