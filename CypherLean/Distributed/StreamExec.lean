import CypherLean.Materialize.DbspDelta

/-!
# Verified Flink Streaming Execution: Watermarks & ABS Checkpoints

Formalizes in-band Flink stream elements, provably sound watermark propagation
and window closure, aligned multi-input barrier buffering, and Asynchronous
Barrier Snapshotting (ABS / Chandy-Lamport) fault-tolerant checkpointing and
recovery in pure Lean 4 (zero `sorry`).

1. **In-band Flink Stream Elements (`StreamMsg`)**:
   - `delta (weight : Int) (row : R) (ts : Int)`
   - `watermark (wm : Int)`
   - `barrier (epoch : Nat)`
2. **Provably Correct Watermarks**:
   - `WatermarkSound`: structural invariant that no `delta` after `watermark t` has `ts ≤ t`.
   - `filterStream`, `mapStream`, and `WmMerger` (multi-input minimum watermark tracker).
   - Theorems: `watermarkSound_filter`, `watermarkSound_map`,
     `wmMerger_advance_le`, `wmMerger_advance_monotone`,
     `watermarkSound_interleave_min`, `window_complete_after_watermark`.
3. **Aligned Multi-Input Barrier Buffering (`AlignedJoinState`, `stepAlign`)**:
   - Models 2-input barrier alignment with per-channel alignment buffers.
   - Theorem: `aligned_cut_exact` — under any interleaving schedule, the aligned
     snapshot captures the exact pre-barrier Z-set cut on both inputs.
4. **Flink ABS Checkpoints & Exactly-Once Recovery (`ExecState`, `ExecStep`, `ExecInv`)**:
   - Models an immutable source log, FIFO in-flight channel, stateful operator /
     materialized view shard, pending barriers, atomic checkpoint commits, and
     arbitrary crash-and-recover transitions.
   - Theorems: `execInv_init`, `execInv_step`, `execInv_star`,
     `checkpoint_consistent_cut`, `recovery_exact_equiv`.
-/

namespace CypherLean.Distributed

open CypherLean.Materialize

/-! ## 1. In-band Flink Stream Elements -/

/-- In-band elements flowing through a Flink streaming channel. -/
inductive StreamMsg (R : Type) where
  | delta (weight : Int) (row : R) (ts : Int)
  | watermark (wm : Int)
  | barrier (epoch : Nat)
  deriving Repr, DecidableEq

/-! ## 2. Provably Correct Watermarks -/

/-- A channel is watermark-sound when every `watermark t` is strictly earlier
than the event timestamp `ts` of every subsequent `delta` in the channel. -/
def WatermarkSound {R : Type} : List (StreamMsg R) → Prop
  | [] => True
  | .watermark t :: rest =>
      (∀ w r ts, StreamMsg.delta w r ts ∈ rest → t < ts) ∧ WatermarkSound rest
  | _ :: rest => WatermarkSound rest

/-- Stateless filter operator on a stream: filters `delta` records and passes
`watermark` and `barrier` control messages through unchanged. -/
def filterStream {R : Type} (pred : R → Bool) : List (StreamMsg R) → List (StreamMsg R)
  | [] => []
  | .delta w r ts :: rest =>
      if pred r then .delta w r ts :: filterStream pred rest else filterStream pred rest
  | .watermark t :: rest => .watermark t :: filterStream pred rest
  | .barrier e :: rest => .barrier e :: filterStream pred rest

/-- Stateless map operator on a stream: transforms `delta` payloads while
preserving weights, timestamps, watermarks, and checkpoint barriers. -/
def mapStream {R R' : Type} (f : R → R') : List (StreamMsg R) → List (StreamMsg R')
  | [] => []
  | .delta w r ts :: rest => .delta w (f r) ts :: mapStream f rest
  | .watermark t :: rest => .watermark t :: mapStream f rest
  | .barrier e :: rest => .barrier e :: mapStream f rest

private theorem mem_filterStream_delta {R : Type} {pred : R → Bool}
    {ch : List (StreamMsg R)} {w : Int} {r : R} {ts : Int}
    (h : StreamMsg.delta w r ts ∈ filterStream pred ch) :
    StreamMsg.delta w r ts ∈ ch := by
  induction ch with
  | nil => simp [filterStream] at h
  | cons msg rest ih =>
    cases msg with
    | delta w' r' ts' =>
      simp only [filterStream] at h
      split at h
      · simp only [List.mem_cons] at h ⊢
        rcases h with hEq | hRest
        · exact Or.inl hEq
        · exact Or.inr (ih hRest)
      · exact List.mem_cons_of_mem _ (ih h)
    | watermark t =>
      simp only [filterStream, List.mem_cons] at h
      rcases h with hEq | hRest
      · cases hEq
      · exact List.mem_cons_of_mem _ (ih hRest)
    | barrier e =>
      simp only [filterStream, List.mem_cons] at h
      rcases h with hEq | hRest
      · cases hEq
      · exact List.mem_cons_of_mem _ (ih hRest)

private theorem mem_mapStream_delta {R R' : Type} {f : R → R'}
    {ch : List (StreamMsg R)} {w : Int} {r' : R'} {ts : Int}
    (h : StreamMsg.delta w r' ts ∈ mapStream f ch) :
    ∃ r, StreamMsg.delta w r ts ∈ ch ∧ f r = r' := by
  induction ch with
  | nil => simp [mapStream] at h
  | cons msg rest ih =>
    cases msg with
    | delta w0 r0 ts0 =>
      simp only [mapStream, List.mem_cons] at h
      rcases h with hEq | hRest
      · cases hEq
        exact ⟨r0, List.mem_cons_self, rfl⟩
      · rcases ih hRest with ⟨r, hr, hfr⟩
        exact ⟨r, List.mem_cons_of_mem _ hr, hfr⟩
    | watermark t =>
      simp only [mapStream, List.mem_cons] at h
      rcases h with hEq | hRest
      · cases hEq
      · rcases ih hRest with ⟨r, hr, hfr⟩
        exact ⟨r, List.mem_cons_of_mem _ hr, hfr⟩
    | barrier e =>
      simp only [mapStream, List.mem_cons] at h
      rcases h with hEq | hRest
      · cases hEq
      · rcases ih hRest with ⟨r, hr, hfr⟩
        exact ⟨r, List.mem_cons_of_mem _ hr, hfr⟩

/-- Filtering a watermark-sound stream preserves watermark soundness. -/
theorem watermarkSound_filter {R : Type} (pred : R → Bool) (ch : List (StreamMsg R))
    (hs : WatermarkSound ch) :
    WatermarkSound (filterStream pred ch) := by
  induction ch with
  | nil => trivial
  | cons msg rest ih =>
    cases msg with
    | delta w r ts =>
      simp only [filterStream]
      split
      · exact ih hs
      · exact ih hs
    | watermark t =>
      rcases hs with ⟨hAll, hRest⟩
      refine ⟨?_, ih hRest⟩
      intro w r ts hMem
      exact hAll w r ts (mem_filterStream_delta hMem)
    | barrier e =>
      exact ih hs

/-- Mapping payloads in a watermark-sound stream preserves watermark soundness. -/
theorem watermarkSound_map {R R' : Type} (f : R → R') (ch : List (StreamMsg R))
    (hs : WatermarkSound ch) :
    WatermarkSound (mapStream f ch) := by
  induction ch with
  | nil => trivial
  | cons msg rest ih =>
    cases msg with
    | delta w r ts =>
      exact ih hs
    | watermark t =>
      rcases hs with ⟨hAll, hRest⟩
      refine ⟨?_, ih hRest⟩
      intro w r' ts hMem
      rcases mem_mapStream_delta hMem with ⟨r, hr, _⟩
      exact hAll w r ts hr
    | barrier e =>
      exact ih hs

/-- Helper: splitting a watermark-sound channel at a watermark yields strict
event-time ordering for all subsequent deltas. -/
theorem watermarkSound_split {R : Type} {pre post : List (StreamMsg R)} {w : Int}
    (hs : WatermarkSound (pre ++ [.watermark w] ++ post)) :
    (∀ wgt r ts, StreamMsg.delta wgt r ts ∈ post → w < ts) ∧ WatermarkSound post := by
  induction pre with
  | nil =>
    simpa [WatermarkSound] using hs
  | cons msg rest ih =>
    cases msg with
    | delta w0 r0 ts0 =>
      exact ih hs
    | watermark t =>
      exact ih hs.2
    | barrier e =>
      exact ih hs

/-- Multi-input watermark tracker: tracks the latest watermark received on each
of `k` input channels and emits the minimum watermark across all channels only
once all channels have reported and the minimum strictly advances. -/
structure WmMerger (k : Nat) where
  inWm : Fin k → Option Int
  emitted : Option Int

/-- Initial watermark merger with no watermarks seen yet. -/
def WmMerger.init (k : Nat) : WmMerger k where
  inWm := fun _ => none
  emitted := none

private def combineMinWm (acc : Option Int) (x : Option Int) : Option Int :=
  match acc, x with
  | some a, some b => some (min a b)
  | _, _ => none

/-- Compute the minimum watermark across all `k` input channels, returning
`none` if `k = 0` or any channel has not yet reported a watermark. -/
def minAllWm {k : Nat} (inWm : Fin k → Option Int) : Option Int :=
  match k with
  | 0 => none
  | k' + 1 =>
      (List.finRange (k' + 1)).foldl
        (fun acc i => combineMinWm acc (inWm i))
        (inWm ⟨0, Nat.zero_lt_succ k'⟩)

private theorem foldl_combineMinWm_some {k : Nat} (inWm : Fin k → Option Int)
    (xs : List (Fin k)) (acc : Option Int) (m : Int)
    (h : xs.foldl (fun a i => combineMinWm a (inWm i)) acc = some m) :
    (∃ a, acc = some a ∧ m ≤ a) ∧
    (∀ i ∈ xs, ∃ w, inWm i = some w ∧ m ≤ w) := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    exact ⟨⟨m, h, Int.le_refl m⟩, fun _ hi => by cases hi⟩
  | cons x rest ih =>
    simp only [List.foldl_cons] at h
    rcases ih (combineMinWm acc (inWm x)) h with ⟨⟨a, hComb, hma⟩, hRest⟩
    cases hAcc : acc with
    | none =>
      simp [combineMinWm, hAcc] at hComb
    | some v0 =>
      cases hx : inWm x with
      | none =>
        simp [combineMinWm, hAcc, hx] at hComb
      | some vx =>
        simp only [combineMinWm, hAcc, hx, Option.some.injEq] at hComb
        have hm0 : m ≤ v0 := by
          have : min v0 vx ≤ v0 := Int.min_le_left v0 vx
          omega
        have hmx : m ≤ vx := by
          have : min v0 vx ≤ vx := Int.min_le_right v0 vx
          omega
        refine ⟨⟨v0, rfl, hm0⟩, ?_⟩
        intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hiRest
        · exact ⟨vx, hx, hmx⟩
        · exact hRest i hiRest

private theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n' ih =>
    cases i using Fin.cases with
    | zero => simp [List.finRange]
    | succ j =>
      simp only [List.finRange_succ, List.mem_cons, List.mem_map]
      exact Or.inr ⟨j, ih j, rfl⟩

/-- If `minAllWm` returns `some m`, then every input channel has reported a
watermark `w ≥ m`. -/
theorem minAllWm_le {k : Nat} {inWm : Fin k → Option Int} {m : Int}
    (h : minAllWm inWm = some m) :
    ∀ i : Fin k, ∃ w, inWm i = some w ∧ m ≤ w := by
  cases k with
  | zero =>
    simp [minAllWm] at h
  | succ k' =>
    simp only [minAllWm] at h
    have hRes := (foldl_combineMinWm_some inWm (List.finRange (k' + 1)) _ m h).2
    intro i
    exact hRes i (mem_finRange i)

/-- Process an incoming `watermark wm` on channel `ch`, returning the updated
`WmMerger` state and an optional newly emitted downstream watermark. -/
def WmMerger.advance {k : Nat} (st : WmMerger k) (ch : Fin k) (wm : Int) :
    WmMerger k × Option Int :=
  let newIn : Fin k → Option Int := fun i =>
    if i = ch then
      match st.inWm i with
      | none => some wm
      | some prev => some (max prev wm)
    else st.inWm i
  match minAllWm newIn with
  | none => ({ inWm := newIn, emitted := st.emitted }, none)
  | some m =>
      let shouldEmit :=
        match st.emitted with
        | none => true
        | some prev => decide (prev < m)
      if shouldEmit then
        ({ inWm := newIn, emitted := some m }, some m)
      else
        ({ inWm := newIn, emitted := st.emitted }, none)

/-- Whenever `WmMerger.advance` emits `some m`, every input channel has reported
a watermark at least `m`. -/
theorem wmMerger_advance_le {k : Nat} {st st' : WmMerger k} {ch : Fin k} {wm m : Int}
    (h : st.advance ch wm = (st', some m)) :
    ∀ i : Fin k, ∃ w, st'.inWm i = some w ∧ m ≤ w := by
  unfold WmMerger.advance at h
  cases hMin : minAllWm (fun i =>
      if i = ch then
        match st.inWm i with
        | none => some wm
        | some prev => some (max prev wm)
      else st.inWm i) with
  | none =>
    simp [hMin] at h
  | some m0 =>
    simp only [hMin] at h
    cases hEmit : st.emitted with
    | none =>
      simp only [hEmit, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact minAllWm_le hMin
    | some prev =>
      simp only [hEmit] at h
      by_cases hlt : prev < m0
      · simp only [hlt, decide_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact minAllWm_le hMin
      · simp [hlt] at h

/-- Emitted watermarks from `WmMerger.advance` are strictly increasing. -/
theorem wmMerger_advance_monotone {k : Nat} {st st' : WmMerger k} {ch : Fin k}
    {wm prev m : Int}
    (hPrev : st.emitted = some prev)
    (h : st.advance ch wm = (st', some m)) :
    prev < m := by
  unfold WmMerger.advance at h
  cases hMin : minAllWm (fun i =>
      if i = ch then
        match st.inWm i with
        | none => some wm
        | some prev => some (max prev wm)
      else st.inWm i) with
  | none =>
    simp [hMin] at h
  | some m0 =>
    simp only [hMin, hPrev] at h
    by_cases hlt : prev < m0
    · simp only [hlt, decide_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨_, rfl⟩
      exact hlt
    · simp [hlt] at h

/-- Two-input watermark alignment soundness: if both input channels are
`WatermarkSound` and have seen `watermark w1` and `watermark w2` respectively,
then emitting `watermark (min w1 w2)` guarantees that no subsequent `delta` from
either channel can have `ts ≤ min w1 w2`. -/
theorem watermarkSound_interleave_min {R : Type}
    {pre1 post1 pre2 post2 : List (StreamMsg R)} {w1 w2 : Int}
    (h1 : WatermarkSound (pre1 ++ [.watermark w1] ++ post1))
    (h2 : WatermarkSound (pre2 ++ [.watermark w2] ++ post2)) :
    (∀ w r ts, StreamMsg.delta w r ts ∈ post1 → min w1 w2 < ts) ∧
    (∀ w r ts, StreamMsg.delta w r ts ∈ post2 → min w1 w2 < ts) := by
  have hs1 := (watermarkSound_split h1).1
  have hs2 := (watermarkSound_split h2).1
  constructor
  · intro w r ts hMem
    have hlt := hs1 w r ts hMem
    have hle : min w1 w2 ≤ w1 := Int.min_le_left w1 w2
    omega
  · intro w r ts hMem
    have hlt := hs2 w r ts hMem
    have hle : min w1 w2 ≤ w2 := Int.min_le_right w1 w2
    omega

/-- Window closure exactness: in a watermark-sound stream, once `watermark w`
arrives with `winEnd ≤ w`, no subsequent `delta` can have `ts < winEnd`, so
closing and emitting window `[winStart, winEnd)` upon seeing `watermark w` is
exact. -/
theorem window_complete_after_watermark {R : Type}
    {pre post : List (StreamMsg R)} {w winEnd : Int}
    (hs : WatermarkSound (pre ++ [.watermark w] ++ post))
    (hle : winEnd ≤ w) :
    ∀ wgt r ts, StreamMsg.delta wgt r ts ∈ post → ¬ (ts < winEnd) := by
  have hPost := (watermarkSound_split hs).1
  intro wgt r ts hMem
  have hlt := hPost wgt r ts hMem
  omega

/-! ## 3. Z-Set Helpers for Source Logs and Channels -/

/-- Singleton Z-set assigning weight `w` to row `r` and `0` elsewhere. -/
def zSingle {R : Type} [DecidableEq R] (w : Int) (r : R) : ZSet R :=
  fun x => if x = r then w else 0

/-- Unfiltered Z-set sum of a list of `(row, timestamp)` source events. -/
def zsetOfLog {R : Type} [DecidableEq R] : List (R × Int) → ZSet R
  | [] => zZero
  | (r, _) :: rest => zAdd (zSingle 1 r) (zsetOfLog rest)

/-- Z-set sum of the first `n` events in `log`. -/
def zsetOfPrefix {R : Type} [DecidableEq R] (log : List (R × Int)) (n : Nat) : ZSet R :=
  zsetOfLog (log.take n)

/-- Z-set sum of all `delta` messages in a channel (unfiltered). -/
def zsetOfMsgs {R : Type} [DecidableEq R] : List (StreamMsg R) → ZSet R
  | [] => zZero
  | .delta w r _ :: rest => zAdd (zSingle w r) (zsetOfMsgs rest)
  | .watermark _ :: rest => zsetOfMsgs rest
  | .barrier _ :: rest => zsetOfMsgs rest

/-- Filtered Z-set sum of a list of `(row, timestamp)` source events. -/
def filteredZSet {R : Type} [DecidableEq R] (f : R → Bool) : List (R × Int) → ZSet R
  | [] => zZero
  | (r, _) :: rest =>
      if f r then zAdd (zSingle 1 r) (filteredZSet f rest) else filteredZSet f rest

/-- Filtered Z-set sum of all `delta` messages in a channel. -/
def zsetOfChannel {R : Type} [DecidableEq R] (f : R → Bool) : List (StreamMsg R) → ZSet R
  | [] => zZero
  | .delta w r _ :: rest =>
      if f r then zAdd (zSingle w r) (zsetOfChannel f rest) else zsetOfChannel f rest
  | .watermark _ :: rest => zsetOfChannel f rest
  | .barrier _ :: rest => zsetOfChannel f rest

theorem zsetOfMsgs_append {R : Type} [DecidableEq R] (xs ys : List (StreamMsg R)) :
    zsetOfMsgs (xs ++ ys) = zAdd (zsetOfMsgs xs) (zsetOfMsgs ys) := by
  induction xs with
  | nil =>
    simp [zsetOfMsgs, zZero_zAdd]
  | cons msg rest ih =>
    cases msg with
    | delta w r ts =>
      simp [zsetOfMsgs, ih, zAdd_assoc]
    | watermark t =>
      simp [zsetOfMsgs, ih]
    | barrier e =>
      simp [zsetOfMsgs, ih]

theorem filteredZSet_append {R : Type} [DecidableEq R] (f : R → Bool)
    (xs ys : List (R × Int)) :
    filteredZSet f (xs ++ ys) = zAdd (filteredZSet f xs) (filteredZSet f ys) := by
  induction xs with
  | nil =>
    simp [filteredZSet, zZero_zAdd]
  | cons hd rest ih =>
    rcases hd with ⟨r, ts⟩
    simp only [List.cons_append, filteredZSet]
    split
    · simp [ih, zAdd_assoc]
    · exact ih

theorem zsetOfChannel_append {R : Type} [DecidableEq R] (f : R → Bool)
    (xs ys : List (StreamMsg R)) :
    zsetOfChannel f (xs ++ ys) = zAdd (zsetOfChannel f xs) (zsetOfChannel f ys) := by
  induction xs with
  | nil =>
    simp [zsetOfChannel, zZero_zAdd]
  | cons msg rest ih =>
    cases msg with
    | delta w r ts =>
      simp only [List.cons_append, zsetOfChannel]
      split
      · simp [ih, zAdd_assoc]
      · exact ih
    | watermark t =>
      simp [zsetOfChannel, ih]
    | barrier e =>
      simp [zsetOfChannel, ih]

private theorem take_succ_eq_append {α : Type} (xs : List α) (n : Nat) (h : n < xs.length) :
    xs.take (n + 1) = xs.take n ++ [xs[n]] := by
  induction xs generalizing n with
  | nil =>
    simp at h
  | cons hd tl ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at h
      simp only [List.take, ih n' h, List.cons_append, List.getElem_cons_succ]

/-! ## 4. Aligned Multi-Input Barrier Buffering -/

/-- Alignment phase for a two-input Flink operator (e.g., stream join). -/
inductive AlignStatus where
  | normal
  | waitingRight (epoch : Nat)
  | waitingLeft (epoch : Nat)
  deriving Repr, DecidableEq

/-- State of a two-input operator performing Flink aligned barrier buffering. -/
structure AlignedJoinState (L R : Type) where
  inL : List (StreamMsg L)
  inR : List (StreamMsg R)
  bufL : List (StreamMsg L)
  bufR : List (StreamMsg R)
  stateL : ZSet L
  stateR : ZSet R
  status : AlignStatus
  snapshot : Option (Nat × ZSet L × ZSet R)

/-- Initial state of an aligned two-input operator with two input channels. -/
def AlignedJoinState.init {L R : Type}
    (inL : List (StreamMsg L)) (inR : List (StreamMsg R)) : AlignedJoinState L R where
  inL := inL
  inR := inR
  bufL := []
  bufR := []
  stateL := zZero
  stateR := zZero
  status := .normal
  snapshot := none

/-- Single alignment step consuming one message from the left (`fromLeft = true`)
or right (`fromLeft = false`) input channel. Messages arriving after a barrier on
one side are buffered in `bufL`/`bufR` until the matching barrier arrives on the
other side, at which point both operator states are snapshotted atomically and
buffered messages are replayed. -/
def stepAlign {L R : Type} [DecidableEq L] [DecidableEq R]
    (fromLeft : Bool) (st : AlignedJoinState L R) : AlignedJoinState L R :=
  if fromLeft then
    match st.inL with
    | [] => st
    | msg :: restL =>
      match st.status with
      | .normal =>
        match msg with
        | .delta w r _ => { st with inL := restL, stateL := zAdd st.stateL (zSingle w r) }
        | .watermark _ => { st with inL := restL }
        | .barrier e => { st with inL := restL, status := .waitingRight e }
      | .waitingRight _ =>
        { st with inL := restL, bufL := st.bufL ++ [msg] }
      | .waitingLeft e =>
        match msg with
        | .delta w r _ => { st with inL := restL, stateL := zAdd st.stateL (zSingle w r) }
        | .watermark _ => { st with inL := restL }
        | .barrier e' =>
          if e' = e then
            { st with
              inL := restL
              inR := st.bufR ++ st.inR
              bufR := []
              status := .normal
              snapshot := some (e, st.stateL, st.stateR) }
          else
            { st with inL := restL }
  else
    match st.inR with
    | [] => st
    | msg :: restR =>
      match st.status with
      | .normal =>
        match msg with
        | .delta w r _ => { st with inR := restR, stateR := zAdd st.stateR (zSingle w r) }
        | .watermark _ => { st with inR := restR }
        | .barrier e => { st with inR := restR, status := .waitingLeft e }
      | .waitingLeft _ =>
        { st with inR := restR, bufR := st.bufR ++ [msg] }
      | .waitingRight e =>
        match msg with
        | .delta w r _ => { st with inR := restR, stateR := zAdd st.stateR (zSingle w r) }
        | .watermark _ => { st with inR := restR }
        | .barrier e' =>
          if e' = e then
            { st with
              inR := restR
              inL := st.bufL ++ st.inL
              bufL := []
              status := .normal
              snapshot := some (e, st.stateL, st.stateR) }
          else
            { st with inR := restR }

/-- Execute a finite interleaving schedule of left/right channel reads. -/
def runAlign {L R : Type} [DecidableEq L] [DecidableEq R]
    (sched : List Bool) (st : AlignedJoinState L R) : AlignedJoinState L R :=
  sched.foldl (fun s b => stepAlign b s) st

/-- Predicate asserting that a channel segment contains no checkpoint barriers. -/
def NoBarrier {R : Type} : List (StreamMsg R) → Prop
  | [] => True
  | .barrier _ :: _ => False
  | _ :: rest => NoBarrier rest

private theorem noBarrier_append {R : Type} {xs ys : List (StreamMsg R)}
    (hx : NoBarrier xs) (hy : NoBarrier ys) : NoBarrier (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons msg rest ih =>
    cases msg with
    | delta _ _ _ => exact ih hx
    | watermark _ => exact ih hx
    | barrier _ => exact False.elim hx

private theorem noBarrier_split_left {R : Type} {xs ys : List (StreamMsg R)}
    (h : NoBarrier (xs ++ ys)) : NoBarrier xs ∧ NoBarrier ys := by
  induction xs with
  | nil => exact ⟨trivial, h⟩
  | cons msg rest ih =>
    cases msg with
    | delta _ _ _ => exact ih h
    | watermark _ => exact ih h
    | barrier _ => exact False.elim h

/-- Invariant for single-epoch barrier alignment across two input channels. -/
private def AlignInv {L R : Type} [DecidableEq L] [DecidableEq R]
    (e : Nat) (preL postL : List (StreamMsg L)) (preR postR : List (StreamMsg R))
    (st : AlignedJoinState L R) : Prop :=
  match st.snapshot with
  | some (e', snapL, snapR) =>
      e' = e ∧
      snapL = zsetOfMsgs preL ∧
      snapR = zsetOfMsgs preR ∧
      st.status = .normal ∧
      st.bufL = [] ∧
      st.bufR = [] ∧
      NoBarrier st.inL ∧
      NoBarrier st.inR
  | none =>
      match st.status with
      | .normal =>
          st.bufL = [] ∧
          st.bufR = [] ∧
          (∃ remL, NoBarrier remL ∧ st.inL = remL ++ [.barrier e] ++ postL ∧
            zAdd st.stateL (zsetOfMsgs remL) = zsetOfMsgs preL) ∧
          (∃ remR, NoBarrier remR ∧ st.inR = remR ++ [.barrier e] ++ postR ∧
            zAdd st.stateR (zsetOfMsgs remR) = zsetOfMsgs preR)
      | .waitingRight e' =>
          e' = e ∧
          st.bufR = [] ∧
          st.stateL = zsetOfMsgs preL ∧
          st.bufL ++ st.inL = postL ∧
          (∃ remR, NoBarrier remR ∧ st.inR = remR ++ [.barrier e] ++ postR ∧
            zAdd st.stateR (zsetOfMsgs remR) = zsetOfMsgs preR)
      | .waitingLeft e' =>
          e' = e ∧
          st.bufL = [] ∧
          st.stateR = zsetOfMsgs preR ∧
          st.bufR ++ st.inR = postR ∧
          (∃ remL, NoBarrier remL ∧ st.inL = remL ++ [.barrier e] ++ postL ∧
            zAdd st.stateL (zsetOfMsgs remL) = zsetOfMsgs preL)

private theorem alignInv_step {L R : Type} [DecidableEq L] [DecidableEq R]
    {e : Nat} {preL postL : List (StreamMsg L)} {preR postR : List (StreamMsg R)}
    (hPostL : NoBarrier postL) (hPostR : NoBarrier postR)
    {st : AlignedJoinState L R} (hInv : AlignInv e preL postL preR postR st) (fromLeft : Bool) :
    AlignInv e preL postL preR postR (stepAlign fromLeft st) := by
  unfold AlignInv at hInv ⊢
  cases hSnap : st.snapshot with
  | some val =>
    rcases val with ⟨e', snapL, snapR⟩
    simp only [hSnap] at hInv
    rcases hInv with ⟨rfl, rfl, rfl, hStat, hBL, hBR, hNBL, hNBR⟩
    cases fromLeft
    · -- fromLeft = false
      unfold stepAlign
      simp only [Bool.false_eq_true, ↓reduceIte, hStat]
      cases hR : st.inR with
      | nil =>
        simp [hSnap, hStat, hBL, hBR, hR, hNBL, NoBarrier]
      | cons msg restR =>
        rw [hR] at hNBR
        cases msg with
        | delta w r ts =>
          simp only [NoBarrier] at hNBR
          simp [hSnap, hStat, hBL, hBR, hNBL, hNBR]
        | watermark t =>
          simp only [NoBarrier] at hNBR
          simp [hSnap, hStat, hBL, hBR, hNBL, hNBR]
        | barrier eb =>
          exact False.elim hNBR
    · -- fromLeft = true
      unfold stepAlign
      simp only [↓reduceIte, hStat]
      cases hL : st.inL with
      | nil =>
        simp [hSnap, hStat, hBL, hBR, hL, hNBR, NoBarrier]
      | cons msg restL =>
        rw [hL] at hNBL
        cases msg with
        | delta w r ts =>
          simp only [NoBarrier] at hNBL
          simp [hSnap, hStat, hBL, hBR, hNBL, hNBR]
        | watermark t =>
          simp only [NoBarrier] at hNBL
          simp [hSnap, hStat, hBL, hBR, hNBL, hNBR]
        | barrier eb =>
          exact False.elim hNBL
  | none =>
    simp only [hSnap] at hInv
    cases hStat : st.status with
    | normal =>
      simp only [hStat] at hInv
      rcases hInv with ⟨hBL, hBR, ⟨remL, hNBRemL, hInL, hSumL⟩, ⟨remR, hNBRemR, hInR, hSumR⟩⟩
      cases fromLeft
      · -- fromLeft = false
        unfold stepAlign
        simp only [Bool.false_eq_true, ↓reduceIte, hStat]
        cases remR with
        | nil =>
          simp only [List.nil_append, List.singleton_append] at hInR
          rw [hInR]
          simp only [hSnap, hBL, zsetOfMsgs, zAdd_zZero] at hSumR ⊢
          exact ⟨trivial, trivial, hSumR, by simp [hBR], ⟨remL, hNBRemL, hInL, hSumL⟩⟩
        | cons msg restRemR =>
          simp only [List.cons_append] at hInR
          rw [hInR]
          cases msg with
          | delta w r ts =>
            simp only [hSnap, hBL, hBR]
            refine ⟨trivial, trivial, ⟨remL, hNBRemL, hInL, hSumL⟩, ⟨restRemR, hNBRemR, rfl, ?_⟩⟩
            simpa [zsetOfMsgs, zAdd_assoc] using hSumR
          | watermark t =>
            simp only [hSnap, hBL, hBR]
            exact ⟨trivial, trivial, ⟨remL, hNBRemL, hInL, hSumL⟩, ⟨restRemR, hNBRemR, rfl, hSumR⟩⟩
          | barrier eb =>
            exact False.elim hNBRemR
      · -- fromLeft = true
        unfold stepAlign
        simp only [↓reduceIte, hStat]
        cases remL with
        | nil =>
          simp only [List.nil_append, List.singleton_append] at hInL
          rw [hInL]
          simp only [hSnap, hBR, zsetOfMsgs, zAdd_zZero] at hSumL ⊢
          exact ⟨trivial, trivial, hSumL, by simp [hBL], ⟨remR, hNBRemR, hInR, hSumR⟩⟩
        | cons msg restRemL =>
          simp only [List.cons_append] at hInL
          rw [hInL]
          cases msg with
          | delta w r ts =>
            simp only [hSnap, hBL, hBR]
            refine ⟨trivial, trivial, ⟨restRemL, hNBRemL, rfl, ?_⟩, ⟨remR, hNBRemR, hInR, hSumR⟩⟩
            simpa [zsetOfMsgs, zAdd_assoc] using hSumL
          | watermark t =>
            simp only [hSnap, hBL, hBR]
            exact ⟨trivial, trivial, ⟨restRemL, hNBRemL, rfl, hSumL⟩, ⟨remR, hNBRemR, hInR, hSumR⟩⟩
          | barrier eb =>
            exact False.elim hNBRemL
    | waitingRight e' =>
      simp only [hStat] at hInv
      rcases hInv with ⟨rfl, hBR, hStL, hBufL, ⟨remR, hNBRemR, hInR, hSumR⟩⟩
      cases fromLeft
      · -- fromLeft = false
        unfold stepAlign
        simp only [Bool.false_eq_true, ↓reduceIte, hStat]
        cases remR with
        | nil =>
          simp only [List.nil_append, List.singleton_append] at hInR
          rw [hInR]
          simp only [↓reduceIte, zsetOfMsgs, zAdd_zZero] at hSumR ⊢
          exact ⟨trivial, hStL, hSumR, trivial, trivial, hBR, by rw [hBufL]; exact hPostL, hPostR⟩
        | cons msg restRemR =>
          simp only [List.cons_append] at hInR
          rw [hInR]
          cases msg with
          | delta w r ts =>
            simp only [hSnap]
            refine ⟨trivial, hBR, hStL, hBufL, ⟨restRemR, hNBRemR, rfl, ?_⟩⟩
            simpa [zsetOfMsgs, zAdd_assoc] using hSumR
          | watermark t =>
            simp only [hSnap]
            exact ⟨trivial, hBR, hStL, hBufL, ⟨restRemR, hNBRemR, rfl, hSumR⟩⟩
          | barrier eb =>
            exact False.elim hNBRemR
      · -- fromLeft = true
        unfold stepAlign
        simp only [↓reduceIte, hStat]
        cases hL : st.inL with
        | nil =>
          simp only [hSnap, hStat, hL]
          exact ⟨trivial, hBR, hStL, by simpa [hL] using hBufL, ⟨remR, hNBRemR, hInR, hSumR⟩⟩
        | cons msg restL =>
          simp only [hSnap]
          refine ⟨trivial, hBR, hStL, ?_, ⟨remR, hNBRemR, hInR, hSumR⟩⟩
          simpa [hL, List.append_assoc] using hBufL
    | waitingLeft e' =>
      simp only [hStat] at hInv
      rcases hInv with ⟨rfl, hBL, hStR, hBufR, ⟨remL, hNBRemL, hInL, hSumL⟩⟩
      cases fromLeft
      · -- fromLeft = false
        unfold stepAlign
        simp only [Bool.false_eq_true, ↓reduceIte, hStat]
        cases hR : st.inR with
        | nil =>
          simp only [hSnap, hStat, hR]
          exact ⟨trivial, hBL, hStR, by simpa [hR] using hBufR, ⟨remL, hNBRemL, hInL, hSumL⟩⟩
        | cons msg restR =>
          simp only [hSnap]
          refine ⟨trivial, hBL, hStR, ?_, ⟨remL, hNBRemL, hInL, hSumL⟩⟩
          simpa [hR, List.append_assoc] using hBufR
      · -- fromLeft = true
        unfold stepAlign
        simp only [↓reduceIte, hStat]
        cases remL with
        | nil =>
          simp only [List.nil_append, List.singleton_append] at hInL
          rw [hInL]
          simp only [↓reduceIte, zsetOfMsgs, zAdd_zZero] at hSumL ⊢
          exact ⟨trivial, hSumL, hStR, trivial, hBL, trivial, hPostL, by rw [hBufR]; exact hPostR⟩
        | cons msg restRemL =>
          simp only [List.cons_append] at hInL
          rw [hInL]
          cases msg with
          | delta w r ts =>
            simp only [hSnap]
            refine ⟨trivial, hBL, hStR, hBufR, ⟨restRemL, hNBRemL, rfl, ?_⟩⟩
            simpa [zsetOfMsgs, zAdd_assoc] using hSumL
          | watermark t =>
            simp only [hSnap]
            exact ⟨trivial, hBL, hStR, hBufR, ⟨restRemL, hNBRemL, rfl, hSumL⟩⟩
          | barrier eb =>
            exact False.elim hNBRemL

/-- Exactness of Flink aligned barrier buffering: under any interleaving schedule
`sched` of left and right channel reads, once the operator aligns on barrier `e`
and takes a snapshot, the snapshotted left and right Z-sets equal the exact
pre-barrier cuts `zsetOfMsgs preL` and `zsetOfMsgs preR`. -/
theorem aligned_cut_exact {L R : Type} [DecidableEq L] [DecidableEq R]
    {e : Nat} {preL postL : List (StreamMsg L)} {preR postR : List (StreamMsg R)}
    (hPreL : NoBarrier preL) (hPostL : NoBarrier postL)
    (hPreR : NoBarrier preR) (hPostR : NoBarrier postR)
    (sched : List Bool) {e' : Nat} {snapL : ZSet L} {snapR : ZSet R}
    (hSnap : (runAlign sched (AlignedJoinState.init
        (preL ++ [.barrier e] ++ postL)
        (preR ++ [.barrier e] ++ postR))).snapshot = some (e', snapL, snapR)) :
    e' = e ∧ snapL = zsetOfMsgs preL ∧ snapR = zsetOfMsgs preR := by
  have hInit : AlignInv e preL postL preR postR
      (AlignedJoinState.init (preL ++ [.barrier e] ++ postL) (preR ++ [.barrier e] ++ postR)) := by
    simp only [AlignInv, AlignedJoinState.init]
    exact ⟨trivial, trivial,
      ⟨preL, hPreL, rfl, zZero_zAdd _⟩,
      ⟨preR, hPreR, rfl, zZero_zAdd _⟩⟩
  have hRun : ∀ (xs : List Bool) (st : AlignedJoinState L R),
      AlignInv e preL postL preR postR st →
      AlignInv e preL postL preR postR (runAlign xs st) := by
    intro xs
    induction xs with
    | nil => intro st h; exact h
    | cons b rest ih =>
      intro st h
      exact ih (stepAlign b st) (alignInv_step hPostL hPostR h b)
  have hFinal := hRun sched _ hInit
  unfold AlignInv at hFinal
  rw [hSnap] at hFinal
  exact ⟨hFinal.1, hFinal.2.1, hFinal.2.2.1⟩

/-! ## 5. Flink ABS Checkpoints (Asynchronous Barrier Snapshotting) -/

/-- Atomically committed checkpoint manifest recording the checkpoint epoch,
the exact source log offset of the cut, and the snapshotted operator and MV
Z-set states. -/
structure CkptManifest (R : Type) where
  epoch : Nat
  sourceOffset : Nat
  opState : ZSet R
  mvState : ZSet R

/-- Full distributed execution state of a streaming pipeline with an immutable
source log, FIFO in-flight channel, stateful operator + MV shard, pending
in-flight checkpoint barriers, and the last atomically committed checkpoint. -/
structure ExecState (R : Type) where
  sourceLog : List (R × Int)
  nextOffset : Nat
  inFlight : List (StreamMsg R)
  opState : ZSet R
  mvState : ZSet R
  pendingBarriers : List (Nat × Nat)
  committed : Option (CkptManifest R)

/-- Initial execution state for a given immutable source log. -/
def ExecState.init {R : Type} (log : List (R × Int)) : ExecState R where
  sourceLog := log
  nextOffset := 0
  inFlight := []
  opState := zZero
  mvState := zZero
  pendingBarriers := []
  committed := none

/-- Small-step operational semantics of Flink ABS streaming execution, including
source emission, barrier injection, delta/watermark processing, atomic barrier
commit, and arbitrary crash-and-recovery from the last committed checkpoint. -/
inductive ExecStep {R : Type} [DecidableEq R] (f : R → Bool) :
    ExecState R → ExecState R → Prop where
  | emitSource (s : ExecState R) (hLt : s.nextOffset < s.sourceLog.length) :
      ExecStep f s
        { s with
          nextOffset := s.nextOffset + 1
          inFlight := s.inFlight ++
            [.delta 1 s.sourceLog[s.nextOffset].1 s.sourceLog[s.nextOffset].2] }
  | injectBarrier (s : ExecState R) (epoch : Nat) :
      ExecStep f s
        { s with
          inFlight := s.inFlight ++ [.barrier epoch]
          pendingBarriers := s.pendingBarriers ++ [(epoch, s.nextOffset)] }
  | processDelta (s : ExecState R) (w : Int) (r : R) (ts : Int)
      (rest : List (StreamMsg R))
      (hHead : s.inFlight = .delta w r ts :: rest) :
      ExecStep f s
        { s with
          inFlight := rest
          opState := zAdd s.opState (if f r then zSingle w r else zZero)
          mvState := zAdd s.mvState (if f r then zSingle w r else zZero) }
  | processWatermark (s : ExecState R) (t : Int) (rest : List (StreamMsg R))
      (hHead : s.inFlight = .watermark t :: rest) :
      ExecStep f s { s with inFlight := rest }
  | processBarrierCommit (s : ExecState R) (epoch off : Nat)
      (rest : List (StreamMsg R)) (pbRest : List (Nat × Nat))
      (hHead : s.inFlight = .barrier epoch :: rest)
      (hPb : s.pendingBarriers = (epoch, off) :: pbRest) :
      ExecStep f s
        { s with
          inFlight := rest
          pendingBarriers := pbRest
          committed := some ⟨epoch, off, s.opState, s.mvState⟩ }
  | crashAndRecover (s : ExecState R) :
      ExecStep f s
        { s with
          nextOffset := match s.committed with | some m => m.sourceOffset | none => 0
          inFlight := []
          opState := match s.committed with | some m => m.opState | none => zZero
          mvState := match s.committed with | some m => m.mvState | none => zZero
          pendingBarriers := [] }

/-- Multi-step execution relation (reflexive-transitive closure of `ExecStep`). -/
inductive ExecStar {R : Type} [DecidableEq R] (f : R → Bool) :
    ExecState R → ExecState R → Prop where
  | refl (s : ExecState R) : ExecStar f s s
  | step {s1 s2 s3 : ExecState R} :
      ExecStep f s1 s2 → ExecStar f s2 s3 → ExecStar f s1 s3

/-- FIFO barrier-cut invariant: walking `inFlight` in order, every `.barrier e`
matches the head `(e, off)` of `pendingBarriers` and splits the channel so that
the accumulated Z-set before that barrier equals `filteredZSet f (log.take off)`. -/
def BarrierInv {R : Type} [DecidableEq R] (f : R → Bool) (log : List (R × Int)) :
    ZSet R → List (StreamMsg R) → List (Nat × Nat) → Prop
  | _, [], [] => True
  | acc, .delta w r _ :: rest, pbs =>
      let acc' := zAdd acc (if f r then zSingle w r else zZero)
      BarrierInv f log acc' rest pbs
  | acc, .watermark _ :: rest, pbs =>
      BarrierInv f log acc rest pbs
  | acc, .barrier e :: rest, (e', off) :: pbRest =>
      e = e' ∧
      off ≤ log.length ∧
      acc = filteredZSet f (log.take off) ∧
      BarrierInv f log acc rest pbRest
  | _, _, _ => False

private theorem barrierInv_append_delta {R : Type} [DecidableEq R]
    (f : R → Bool) (log : List (R × Int))
    (xs : List (StreamMsg R)) (acc : ZSet R) (pbs : List (Nat × Nat))
    (w : Int) (r : R) (ts : Int)
    (h : BarrierInv f log acc xs pbs) :
    BarrierInv f log acc (xs ++ [.delta w r ts]) pbs := by
  induction xs generalizing acc pbs with
  | nil =>
    cases pbs with
    | nil => simp [BarrierInv]
    | cons _ _ => exact False.elim h
  | cons msg rest ih =>
    cases msg with
    | delta w0 r0 ts0 =>
      exact ih _ pbs h
    | watermark t =>
      exact ih acc pbs h
    | barrier e =>
      cases pbs with
      | nil => exact False.elim h
      | cons pb pbRest =>
        rcases pb with ⟨e', off⟩
        rcases h with ⟨he, hoff, hacc, hRest⟩
        exact ⟨he, hoff, hacc, ih acc pbRest hRest⟩

private theorem barrierInv_append_barrier {R : Type} [DecidableEq R]
    (f : R → Bool) (log : List (R × Int))
    (xs : List (StreamMsg R)) (acc : ZSet R) (pbs : List (Nat × Nat))
    (epoch off : Nat)
    (h : BarrierInv f log acc xs pbs)
    (hOff : off ≤ log.length)
    (hCons : zAdd acc (zsetOfChannel f xs) = filteredZSet f (log.take off)) :
    BarrierInv f log acc (xs ++ [.barrier epoch]) (pbs ++ [(epoch, off)]) := by
  induction xs generalizing acc pbs with
  | nil =>
    cases pbs with
    | nil =>
      simp only [List.nil_append, BarrierInv]
      simp only [zsetOfChannel, zAdd_zZero] at hCons
      exact ⟨trivial, hOff, hCons, trivial⟩
    | cons _ _ =>
      exact False.elim h
  | cons msg rest ih =>
    cases msg with
    | delta w0 r0 ts0 =>
      apply ih _ pbs h
      simp only [zsetOfChannel] at hCons
      by_cases hfr : f r0 = true
      · simp only [hfr, ↓reduceIte] at hCons ⊢
        simpa [zAdd_assoc] using hCons
      · simp only [hfr, Bool.false_eq_true, ↓reduceIte, zAdd_zZero] at hCons ⊢
        exact hCons
    | watermark t =>
      exact ih acc pbs h hCons
    | barrier e =>
      cases pbs with
      | nil => exact False.elim h
      | cons pb pbRest =>
        rcases pb with ⟨e', off'⟩
        rcases h with ⟨he, hoff', hacc, hRest⟩
        exact ⟨he, hoff', hacc, ih acc pbRest hRest hCons⟩

/-- Global ABS checkpointing invariant for `ExecState`:
1. `nextOffset ≤ sourceLog.length`
2. `opState = mvState`
3. Conservation: `opState + zsetOfChannel(inFlight) = filteredZSet f (sourceLog.take nextOffset)`
4. Every in-flight barrier splits `inFlight` at its exact `sourceOffset`
5. Any committed checkpoint manifest is an exact consistent cut of `sourceLog`. -/
structure ExecInv {R : Type} [DecidableEq R] (f : R → Bool) (s : ExecState R) : Prop where
  offsetLe : s.nextOffset ≤ s.sourceLog.length
  opEqMv : s.opState = s.mvState
  conservation :
    zAdd s.opState (zsetOfChannel f s.inFlight) =
      filteredZSet f (s.sourceLog.take s.nextOffset)
  barriers : BarrierInv f s.sourceLog s.opState s.inFlight s.pendingBarriers
  committedValid : ∀ m, s.committed = some m →
    m.sourceOffset ≤ s.sourceLog.length ∧
    m.opState = m.mvState ∧
    m.opState = filteredZSet f (s.sourceLog.take m.sourceOffset)

/-- The initial execution state satisfies `ExecInv`. -/
theorem execInv_init {R : Type} [DecidableEq R] (f : R → Bool) (log : List (R × Int)) :
    ExecInv f (ExecState.init log) where
  offsetLe := Nat.zero_le _
  opEqMv := rfl
  conservation := by simp [ExecState.init, zsetOfChannel, filteredZSet, zAdd_zZero]
  barriers := trivial
  committedValid := by intro m hm; simp [ExecState.init] at hm

/-- Every `ExecStep` transition — including `crashAndRecover` — preserves `ExecInv`. -/
theorem execInv_step {R : Type} [DecidableEq R] {f : R → Bool} {s1 s2 : ExecState R}
    (hInv : ExecInv f s1) (hStep : ExecStep f s1 s2) :
    ExecInv f s2 := by
  cases hStep with
  | emitSource hLt =>
    refine
      { offsetLe := Nat.succ_le_of_lt hLt
        opEqMv := hInv.opEqMv
        conservation := ?_
        barriers := barrierInv_append_delta f s1.sourceLog s1.inFlight s1.opState
          s1.pendingBarriers 1 s1.sourceLog[s1.nextOffset].1 s1.sourceLog[s1.nextOffset].2
          hInv.barriers
        committedValid := hInv.committedValid }
    rw [zsetOfChannel_append, ← zAdd_assoc, hInv.conservation,
        take_succ_eq_append s1.sourceLog s1.nextOffset hLt, filteredZSet_append]
    simp only [zsetOfChannel, filteredZSet]
    by_cases hfr : f s1.sourceLog[s1.nextOffset].1 = true
    · simp [hfr, zAdd_zZero]
    · simp [hfr, zAdd_zZero]
  | injectBarrier epoch =>
    refine
      { offsetLe := hInv.offsetLe
        opEqMv := hInv.opEqMv
        conservation := ?_
        barriers := barrierInv_append_barrier f s1.sourceLog s1.inFlight s1.opState
          s1.pendingBarriers epoch s1.nextOffset hInv.barriers hInv.offsetLe hInv.conservation
        committedValid := hInv.committedValid }
    rw [zsetOfChannel_append]
    simp [zsetOfChannel, zAdd_zZero, hInv.conservation]
  | processDelta w r ts rest hHead =>
    have hCons := hInv.conservation
    have hBar := hInv.barriers
    rw [hHead] at hCons hBar
    refine
      { offsetLe := hInv.offsetLe
        opEqMv := by simp [hInv.opEqMv]
        conservation := ?_
        barriers := hBar
        committedValid := hInv.committedValid }
    simp only [zsetOfChannel] at hCons
    by_cases hfr : f r = true
    · simp only [hfr, ↓reduceIte] at hCons ⊢
      simpa [zAdd_assoc] using hCons
    · simp only [hfr, Bool.false_eq_true, ↓reduceIte, zAdd_zZero] at hCons ⊢
      exact hCons
  | processWatermark t rest hHead =>
    have hCons := hInv.conservation
    have hBar := hInv.barriers
    rw [hHead] at hCons hBar
    exact
      { offsetLe := hInv.offsetLe
        opEqMv := hInv.opEqMv
        conservation := hCons
        barriers := hBar
        committedValid := hInv.committedValid }
  | processBarrierCommit epoch off rest pbRest hHead hPb =>
    have hCons := hInv.conservation
    have hBar := hInv.barriers
    rw [hHead] at hCons hBar
    rw [hPb] at hBar
    rcases hBar with ⟨_, hOff, hOpEq, hBarRest⟩
    refine
      { offsetLe := hInv.offsetLe
        opEqMv := hInv.opEqMv
        conservation := hCons
        barriers := hBarRest
        committedValid := ?_ }
    intro m hm
    cases hm
    exact ⟨hOff, hInv.opEqMv, hOpEq⟩
  | crashAndRecover =>
    cases hComm : s1.committed with
    | none =>
      refine
        { offsetLe := Nat.zero_le _
          opEqMv := rfl
          conservation := by simp [zsetOfChannel, filteredZSet, zAdd_zZero]
          barriers := trivial
          committedValid := by intro m hm; cases hm }
    | some m =>
      rcases hInv.committedValid m hComm with ⟨hOff, hEq, hCut⟩
      refine
        { offsetLe := hOff
          opEqMv := hEq
          conservation := by simp [zsetOfChannel, zAdd_zZero, hCut]
          barriers := trivial
          committedValid := by intro m' hm'; cases hm'; exact ⟨hOff, hEq, hCut⟩ }

/-- `ExecInv` holds for every reachable state after any sequence of steps
(including arbitrary crashes and recoveries). -/
theorem execInv_star {R : Type} [DecidableEq R] {f : R → Bool} {s1 s2 : ExecState R}
    (hInv : ExecInv f s1) (hStar : ExecStar f s1 s2) :
    ExecInv f s2 := by
  induction hStar with
  | refl _ => exact hInv
  | step hStep _ ih => exact ih (execInv_step hInv hStep)

private theorem execStep_sourceLog {R : Type} [DecidableEq R] {f : R → Bool}
    {s1 s2 : ExecState R} (hStep : ExecStep f s1 s2) :
    s2.sourceLog = s1.sourceLog := by
  cases hStep <;> rfl

private theorem execStar_sourceLog {R : Type} [DecidableEq R] {f : R → Bool}
    {s1 s2 : ExecState R} (hStar : ExecStar f s1 s2) :
    s2.sourceLog = s1.sourceLog := by
  induction hStar with
  | refl _ => rfl
  | step hStep _ ih => rw [ih, execStep_sourceLog hStep]

/-- Consistent-cut theorem for Flink ABS checkpoints: whenever a checkpoint
manifest `m` is committed in any reachable state, `m.mvState` equals the exact
filtered Z-set of the first `m.sourceOffset` events of the source log. -/
theorem checkpoint_consistent_cut {R : Type} [DecidableEq R] {f : R → Bool}
    {log : List (R × Int)} {s : ExecState R} {m : CkptManifest R}
    (hReach : ExecStar f (ExecState.init log) s)
    (hComm : s.committed = some m) :
    m.mvState = filteredZSet f (log.take m.sourceOffset) := by
  have hInv := execInv_star (execInv_init f log) hReach
  have hLog := execStar_sourceLog hReach
  rcases hInv.committedValid m hComm with ⟨_, hOpMv, hCut⟩
  rw [← hOpMv, hCut, hLog]
  rfl

/-- Exactly-once recovery equivalence: in any reachable state (even after
arbitrary crashes and recoveries) where all in-flight messages have drained
(`inFlight = []`) and the entire source log has been consumed
(`nextOffset = sourceLog.length`), `s.mvState` equals `filteredZSet f log` —
bit-for-bit identical to a crash-free execution. -/
theorem recovery_exact_equiv {R : Type} [DecidableEq R] {f : R → Bool}
    {log : List (R × Int)} {s : ExecState R}
    (hReach : ExecStar f (ExecState.init log) s)
    (hDrained : s.inFlight = [])
    (hEnd : s.nextOffset = s.sourceLog.length) :
    s.mvState = filteredZSet f log := by
  have hInv := execInv_star (execInv_init f log) hReach
  have hLog := execStar_sourceLog hReach
  have hCons := hInv.conservation
  rw [hDrained, hEnd, zsetOfChannel, zAdd_zZero, List.take_length] at hCons
  rw [← hInv.opEqMv, hCons, hLog]
  rfl

end CypherLean.Distributed
