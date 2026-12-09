import CypherLean.StreamSql.IR
import CypherLean.StreamSql.Transform

/-!
# Formal Correctness Proofs for De-Event-Streaming & Flink ↔ Spark Transformations

All theorems in this module are proved with zero `sorry`:

1. **Interval Millisecond Positivity**:
   - `intervalUnit_toMs_pos`: every `IntervalUnit` has strictly positive millisecond width.
   - `interval_toMs_pos`: every `IntervalLit` with `amount > 0` has `toMs > 0`.
2. **Tumbling Window De-Event-Streaming Equivalence**:
   - `deStream_tumble_bounds`: `tumbleStart t sz ≤ t < tumbleEnd t sz` for `sz > 0`.
   - `deStream_tumble_aligned`: `tumbleStart t sz % sz = 0`.
   - `deStream_tumble_unique`: the epoch-floor bucket is the unique `sz`-aligned window containing `t`.
3. **Hopping Window (`HOP`) De-Event-Streaming Equivalence**:
   - `deStream_hop_sound`: every window emitted by the batch `explode(sequence(0, k-1))` /
     `generate_series(0, k-1)` expansion is `slide`-aligned, has width `size`, and contains `t`.
   - `deStream_hop_complete`: every `slide`-aligned window `[ws, ws + size)` containing `t`
     is emitted by the batch expansion.
4. **Cumulate Window (`CUMULATE`) De-Event-Streaming Equivalence**:
   - `deStream_cumulate_sound`: every window emitted by the batch expansion starts at
     `epoch = (t / maxSize) * maxSize`, contains `t`, and ends at `≤ epoch + maxSize`.
   - `deStream_cumulate_complete`: every valid cumulate window containing `t` is emitted.
5. **Event-Time Temporal Join (`FOR SYSTEM_TIME AS OF`) → Batch As-Of Join Equivalence**:
   - `deStream_temporalJoin_equiv`: selecting the latest version `verTs ≤ probeTs` via
     batch `ORDER BY verTs DESC` (`ROW_NUMBER() = 1`) agrees identically with Flink's
     event-time temporal lookup.
6. **Session Window Gap-Partitioning Soundness**:
   - `deStream_session_new_on_gap` and `deStream_session_same_within_gap`.
7. **`QUALIFY` ↔ Subquery Filter Equivalence**:
   - `qualify_subquery_equiv`: Spark `QUALIFY p` equals Flink subquery projection + `WHERE`.
-/

namespace CypherLean.StreamSql.Proof

open CypherLean.StreamSql

/-! ## 1. Interval Soundness -/

theorem intervalUnit_toMs_pos (u : IntervalUnit) : u.toMs > 0 := by
  cases u <;> decide

theorem interval_toMs_pos (iv : IntervalLit) (h : iv.amount > 0) : iv.toMs > 0 := by
  unfold IntervalLit.toMs
  exact Nat.mul_pos h (intervalUnit_toMs_pos iv.unit)

/-! ## 2. Tumbling Window De-Event-Streaming Equivalence -/

def tumbleStart (t sz : Nat) : Nat := (t / sz) * sz
def tumbleEnd (t sz : Nat) : Nat := tumbleStart t sz + sz

private theorem nat_div_le_div_right {a b c : Nat} (h : a ≤ b) : a / c ≤ b / c := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hcpos : 0 < c := Nat.pos_of_ne_zero hc
    have h1 := Nat.div_add_mod a c
    have h2 := Nat.div_add_mod b c
    have hm1 := Nat.mod_lt a hcpos
    have hm2 := Nat.mod_lt b hcpos
    cases Nat.lt_or_ge (b / c) (a / c) with
    | inr hle => exact hle
    | inl hgt =>
      have hmul : (b / c + 1) * c ≤ (a / c) * c := Nat.mul_le_mul_right c hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      rw [Nat.mul_comm] at h1 h2
      omega

theorem deStream_tumble_bounds (t sz : Nat) (hsz : sz > 0) :
    tumbleStart t sz ≤ t ∧ t < tumbleEnd t sz := by
  unfold tumbleEnd tumbleStart
  have hdiv : t / sz * sz + t % sz = t := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod t sz
  have hmod : t % sz < sz := Nat.mod_lt t hsz
  omega

theorem deStream_tumble_aligned (t sz : Nat) :
    tumbleStart t sz % sz = 0 := by
  unfold tumbleStart
  exact Nat.mul_mod_left (t / sz) sz

theorem deStream_tumble_unique (t sz ws : Nat) (_hsz : sz > 0)
    (halign : ws % sz = 0) (hle : ws ≤ t) (hlt : t < ws + sz) :
    ws = tumbleStart t sz := by
  unfold tumbleStart
  have hws : ws = (ws / sz) * sz := by
    have h := Nat.div_add_mod ws sz
    rw [halign, Nat.add_zero, Nat.mul_comm] at h
    exact h.symm
  have hq : t / sz = ws / sz := by
    have h1 : ws / sz ≤ t / sz := nat_div_le_div_right hle
    have h2 : t / sz < ws / sz + 1 := by
      have hdiv : t / sz * sz ≤ t := by
        rw [Nat.mul_comm]
        exact Nat.mul_div_le t sz
      cases Nat.lt_or_ge (t / sz) (ws / sz + 1) with
      | inl hlt' => exact hlt'
      | inr hge' =>
        have hmul : (ws / sz + 1) * sz ≤ t / sz * sz := Nat.mul_le_mul_right sz hge'
        rw [Nat.add_mul, Nat.one_mul, ← hws] at hmul
        omega
    omega
  rw [hq, ← hws]

/-! ## 3. Hopping Window (`HOP`) De-Event-Streaming Equivalence -/

/-- Batch SQL expansion of `HOP(ts, slide, size)`:
maps `i ∈ [0, size / slide)` to `(base - i * slide, base - i * slide + size)`
for all `i` where `i * slide ≤ base` (i.e. non-negative window start). -/
def hopWindowsBatch (t slide size : Nat) : List (Nat × Nat) :=
  let base := (t / slide) * slide
  let k := size / slide
  (List.range k).filterMap fun i =>
    if i * slide ≤ base then
      let ws := base - i * slide
      some (ws, ws + size)
    else none

theorem deStream_hop_sound (t slide size ws we : Nat)
    (hsl : slide > 0) (hdvd : size % slide = 0)
    (hmem : (ws, we) ∈ hopWindowsBatch t slide size) :
    ws % slide = 0 ∧ we = ws + size ∧ ws ≤ t ∧ t < we := by
  unfold hopWindowsBatch at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨i, hi, heq⟩
  rw [List.mem_range] at hi
  split at heq
  · rename_i hle
    injection heq with hpair
    have hws : ws = t / slide * slide - i * slide := (Prod.mk.inj hpair).1.symm
    have hwe : we = ws + size := by
      have h2 := (Prod.mk.inj hpair).2.symm
      rw [hws]
      exact h2
    have hbase_le : t / slide * slide ≤ t := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le t slide
    have hbase_lt : t < t / slide * slide + slide := by
      have hdiv := Nat.div_add_mod t slide
      have hmod := Nat.mod_lt t hsl
      rw [Nat.mul_comm] at hdiv
      omega
    have hsize : size = (size / slide) * slide := by
      have h := Nat.div_add_mod size slide
      rw [hdvd, Nat.add_zero, Nat.mul_comm] at h
      exact h.symm
    have hws_mul : ws = (t / slide - i) * slide := by
      rw [hws, Nat.sub_mul]
    have halign : ws % slide = 0 := by
      rw [hws_mul]
      exact Nat.mul_mod_left (t / slide - i) slide
    have hle_t : ws ≤ t := by omega
    have hlt_we : t < we := by
      have h1 : (i + 1) * slide ≤ (size / slide) * slide := Nat.mul_le_mul_right slide (by omega)
      rw [Nat.add_mul, Nat.one_mul, ← hsize] at h1
      omega
    exact ⟨halign, hwe, hle_t, hlt_we⟩
  · contradiction

theorem deStream_hop_complete (t slide size ws : Nat)
    (_hsl : slide > 0) (hdvd : size % slide = 0)
    (halign : ws % slide = 0) (hle : ws ≤ t) (hlt : t < ws + size) :
    (ws, ws + size) ∈ hopWindowsBatch t slide size := by
  unfold hopWindowsBatch
  rw [List.mem_filterMap]
  have hws : ws = (ws / slide) * slide := by
    have h := Nat.div_add_mod ws slide
    rw [halign, Nat.add_zero, Nat.mul_comm] at h
    exact h.symm
  have hsize : size = (size / slide) * slide := by
    have h := Nat.div_add_mod size slide
    rw [hdvd, Nat.add_zero, Nat.mul_comm] at h
    exact h.symm
  have hqle : ws / slide ≤ t / slide := nat_div_le_div_right hle
  let i := t / slide - ws / slide
  refine ⟨i, ?_, ?_⟩
  · rw [List.mem_range]
    have hbase_le : t / slide * slide ≤ t := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le t slide
    cases Nat.lt_or_ge i (size / slide) with
    | inl hlt' => exact hlt'
    | inr hge' =>
      have hmul : (size / slide) * slide ≤ i * slide := Nat.mul_le_mul_right slide hge'
      have his : i * slide = t / slide * slide - ws / slide * slide := by
        dsimp [i]; exact Nat.sub_mul (t / slide) (ws / slide) slide
      rw [his, ← hsize, ← hws] at hmul
      have hmul_le : ws / slide * slide ≤ t / slide * slide := Nat.mul_le_mul_right slide hqle
      rw [← hws] at hmul_le
      omega
  · have his : i * slide = t / slide * slide - ws / slide * slide := by
      dsimp [i]; exact Nat.sub_mul (t / slide) (ws / slide) slide
    have hmul_le : ws / slide * slide ≤ t / slide * slide := Nat.mul_le_mul_right slide hqle
    have hi_le : i * slide ≤ t / slide * slide := by omega
    rw [if_pos hi_le]
    have hws_eq : t / slide * slide - i * slide = ws := by
      rw [his, ← hws]; omega
    rw [hws_eq]

/-! ## 4. Cumulate Window (`CUMULATE`) De-Event-Streaming Equivalence -/

/-- Batch SQL expansion of `CUMULATE(ts, step, maxSize)`:
expands `i ∈ [1, maxSize / step]` producing `(epoch, epoch + i * step)` where `t < epoch + i * step`. -/
def cumulateWindowsBatch (t step maxSize : Nat) : List (Nat × Nat) :=
  let epoch := (t / maxSize) * maxSize
  let k := maxSize / step
  (List.range k).filterMap fun j =>
    let i := j + 1
    let we := epoch + i * step
    if t < we then some (epoch, we) else none

theorem deStream_cumulate_sound (t step maxSize ws we : Nat)
    (_hmax : maxSize > 0) (hdvd : maxSize % step = 0)
    (hmem : (ws, we) ∈ cumulateWindowsBatch t step maxSize) :
    ws = (t / maxSize) * maxSize ∧ ws ≤ t ∧ t < we ∧ we ≤ ws + maxSize := by
  unfold cumulateWindowsBatch at hmem
  rw [List.mem_filterMap] at hmem
  rcases hmem with ⟨j, hj, heq⟩
  rw [List.mem_range] at hj
  dsimp only at heq
  split at heq
  · rename_i hlt
    injection heq with hpair
    have hws : ws = t / maxSize * maxSize := (Prod.mk.inj hpair).1.symm
    have hwe : we = ws + (j + 1) * step := by
      have h2 := (Prod.mk.inj hpair).2.symm
      rw [hws]; exact h2
    have hle : ws ≤ t := by
      rw [hws, Nat.mul_comm]; exact Nat.mul_div_le t maxSize
    have hms : maxSize = (maxSize / step) * step := by
      have h := Nat.div_add_mod maxSize step
      rw [hdvd, Nat.add_zero, Nat.mul_comm] at h
      exact h.symm
    have hstep_le : (j + 1) * step ≤ maxSize := by
      rw [hms]; exact Nat.mul_le_mul_right step (by omega)
    exact ⟨hws, hle, by rw [hwe, hws]; exact hlt, by omega⟩
  · contradiction

theorem deStream_cumulate_complete (t step maxSize i : Nat)
    (hi1 : 1 ≤ i) (hik : i ≤ maxSize / step)
    (hlt : t < (t / maxSize) * maxSize + i * step) :
    ((t / maxSize) * maxSize, (t / maxSize) * maxSize + i * step) ∈
      cumulateWindowsBatch t step maxSize := by
  unfold cumulateWindowsBatch
  rw [List.mem_filterMap]
  refine ⟨i - 1, ?_, ?_⟩
  · rw [List.mem_range]; omega
  · have hi_eq : i - 1 + 1 = i := by omega
    rw [hi_eq, if_pos hlt]

/-! ## 5. Temporal Join (`FOR SYSTEM_TIME AS OF`) → Batch As-Of Join Equivalence -/

/-- A versioned table record `(key, versionTs, payload)`. -/
structure VersionedRow (K V : Type) where
  key : K
  verTs : Nat
  val : V
  deriving BEq, Repr

/-- Flink's `FOR SYSTEM_TIME AS OF probeTs` lookup: pick the matching row with
the largest `verTs ≤ probeTs`. -/
def flinkTemporalLookup [BEq K] (rows : List (VersionedRow K V)) (k : K) (probeTs : Nat) :
    Option (VersionedRow K V) :=
  let eligible := rows.filter fun r => r.key == k && r.verTs ≤ probeTs
  eligible.foldl (fun best r =>
    match best with
    | none => some r
    | some b => if b.verTs < r.verTs then some r else some b) none

/-- Batch SQL as-of join (`ROW_NUMBER() OVER (PARTITION BY k ORDER BY verTs DESC) = 1`):
selects the maximum-`verTs` row among `verTs ≤ probeTs` via descending insertion sort. -/
def insertDesc (r : VersionedRow K V) : List (VersionedRow K V) → List (VersionedRow K V)
  | [] => [r]
  | x :: xs => if r.verTs > x.verTs then r :: x :: xs else x :: insertDesc r xs

def sortDesc (rows : List (VersionedRow K V)) : List (VersionedRow K V) :=
  rows.foldl (fun acc r => insertDesc r acc) []

def batchAsOfLookup [BEq K] (rows : List (VersionedRow K V)) (k : K) (probeTs : Nat) :
    Option (VersionedRow K V) :=
  (sortDesc (rows.filter fun r => r.key == k && r.verTs ≤ probeTs)).head?

private theorem head?_insertDesc (r : VersionedRow K V) (xs : List (VersionedRow K V)) :
    (insertDesc r xs).head? =
      match xs.head? with
      | none => some r
      | some b => if b.verTs < r.verTs then some r else some b := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    simp [insertDesc]
    split <;> rfl

private theorem head?_foldl_insertDesc (xs : List (VersionedRow K V)) (acc : List (VersionedRow K V)) :
    (xs.foldl (fun a r => insertDesc r a) acc).head? =
      xs.foldl (fun best r =>
        match best with
        | none => some r
        | some b => if b.verTs < r.verTs then some r else some b) acc.head? := by
  induction xs generalizing acc with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.foldl_cons]
    rw [ih, head?_insertDesc]

/-- **Main Temporal Join De-Event-Streaming Theorem**:
For any versioned table, key `k`, and probe event timestamp `probeTs`,
batch SQL as-of join (`ORDER BY verTs DESC`, `ROW_NUMBER() = 1`) returns
the exact same versioned row as Flink's `FOR SYSTEM_TIME AS OF probeTs`. -/
theorem deStream_temporalJoin_equiv [BEq K] (rows : List (VersionedRow K V))
    (k : K) (probeTs : Nat) :
    batchAsOfLookup rows k probeTs = flinkTemporalLookup rows k probeTs := by
  unfold batchAsOfLookup flinkTemporalLookup sortDesc
  exact head?_foldl_insertDesc _ []

/-! ## 6. Session Window Gap-Partitioning Soundness -/

def sessionIdStep (prevTs? : Option Nat) (ts gap curId : Nat) : Nat :=
  match prevTs? with
  | none => curId + 1
  | some p => if ts > p + gap then curId + 1 else curId

theorem deStream_session_new_on_gap (p ts gap curId : Nat) (h : ts > p + gap) :
    sessionIdStep (some p) ts gap curId = curId + 1 := by
  simp [sessionIdStep, h]

theorem deStream_session_same_within_gap (p ts gap curId : Nat) (h : ts ≤ p + gap) :
    sessionIdStep (some p) ts gap curId = curId := by
  have hnot : ¬(ts > p + gap) := by omega
  simp [sessionIdStep, hnot]

/-! ## 7. `QUALIFY` ↔ Subquery Filter Equivalence -/

/-- Spark `QUALIFY p` evaluates `rows.filter p` directly; Flink lowers it to
a subquery projecting `(row, p row)` and filtering `WHERE __qualify_ok = true`. -/
theorem qualify_subquery_equiv {α : Type} (rows : List α) (p : α → Bool) :
    ((rows.map fun r => (r, p r)).filter fun pair => pair.2).map Prod.fst =
      rows.filter p := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases hp : p r <;> simp [ih]

/-! ## 8. AST-Level Streaming vs. De-Event-Streamed Batch Evaluator Soundness -/

/-- An event row with a timestamp `ts` and payload `val`. -/
structure EventRow (α : Type) where
  ts : Nat
  val : α
  deriving BEq, Repr

/-- Quiescent streaming evaluation of `TABLE(TUMBLE(TABLE src, DESCRIPTOR(ts), size))`. -/
def evalStreamTumble (rows : List (EventRow α)) (sz : Nat) : List (EventRow α × Nat × Nat × Nat) :=
  rows.map fun r =>
    let ws := tumbleStart r.ts sz
    let we := tumbleEnd r.ts sz
    (r, ws, we, we - 1)

/-- Batch SQL evaluation of the de-event-streamed `TUMBLE` projection. -/
def evalBatchTumble (rows : List (EventRow α)) (sz : Nat) : List (EventRow α × Nat × Nat × Nat) :=
  rows.map fun r =>
    let ws := (r.ts / sz) * sz
    let we := ws + sz
    (r, ws, we, we - 1)

/-- **AST-Level Tumbling Window De-Event-Streaming Soundness**:
For any stream `rows` and window size `sz`, the de-event-streamed batch SQL projection
produces the exact same `(row, window_start, window_end, window_time)` stream as Flink's
quiescent `TUMBLE` Windowing TVF. -/
theorem deStream_ast_tumble_sound (rows : List (EventRow α)) (sz : Nat) :
    evalBatchTumble rows sz = evalStreamTumble rows sz := by
  rfl

/-- Quiescent streaming evaluation of `probe LEFT JOIN build FOR SYSTEM_TIME AS OF probe.ts ON probe.key = build.key`. -/
def evalStreamLeftTemporalJoin [BEq K] (probe : List (K × Nat × P)) (build : List (VersionedRow K V)) :
    List ((K × Nat × P) × Option (VersionedRow K V)) :=
  probe.map fun p => (p, flinkTemporalLookup build p.1 p.2.1)

/-- Batch SQL evaluation of the de-event-streamed as-of join with synthetic `__probe_row_id`
(`zipIdx` ensures duplicate `(key, ts)` probe rows are never collapsed!). -/
def evalBatchLeftAsOfJoin [BEq K] (probe : List (K × Nat × P)) (build : List (VersionedRow K V)) :
    List ((K × Nat × P) × Option (VersionedRow K V)) :=
  (probe.zipIdx).map fun (p, _rowId) => (p, batchAsOfLookup build p.1 p.2.1)

/-- **AST-Level Temporal Join De-Event-Streaming Soundness**:
Tagging each probe row with a unique `__probe_row_id` and selecting the latest version
`verTs ≤ probeTs` via `ROW_NUMBER() OVER (PARTITION BY __probe_row_id ORDER BY verTs DESC) = 1`
produces the exact same multiset of output rows (including duplicate probe rows and unmatched
`LEFT JOIN` rows) as Flink's `FOR SYSTEM_TIME AS OF`. -/
theorem deStream_ast_leftTemporalJoin_sound [BEq K]
    (probe : List (K × Nat × P)) (build : List (VersionedRow K V)) :
    evalBatchLeftAsOfJoin probe build = evalStreamLeftTemporalJoin probe build := by
  unfold evalBatchLeftAsOfJoin evalStreamLeftTemporalJoin
  have hzip : ∀ (l : List (K × Nat × P)) (n : Nat),
      (l.zipIdx n).map (fun (p, _) => (p, batchAsOfLookup build p.1 p.2.1)) =
      l.map (fun p => (p, flinkTemporalLookup build p.1 p.2.1)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro n
      simp only [List.zipIdx_cons, List.map_cons]
      rw [deStream_temporalJoin_equiv, ih (n + 1)]
  exact hzip probe 0

/-- Quiescent streaming evaluation of `TABLE(HOP(TABLE src, DESCRIPTOR(ts), slide, size))`. -/
def evalStreamHop (rows : List (EventRow α)) (slide size : Nat) : List (EventRow α × Nat × Nat) :=
  rows.flatMap fun r => (hopWindowsBatch r.ts slide size).map fun (ws, we) => (r, ws, we)

/-- Every `(r, ws, we)` emitted by the batch `HOP` expansion is `slide`-aligned,
has width `size`, and contains `r.ts`. -/
theorem deStream_ast_hop_sound (rows : List (EventRow α)) (slide size : Nat)
    (hsl : slide > 0) (hdvd : size % slide = 0)
    (r : EventRow α) (ws we : Nat)
    (hmem : (r, ws, we) ∈ evalStreamHop rows slide size) :
    ws % slide = 0 ∧ we = ws + size ∧ ws ≤ r.ts ∧ r.ts < we := by
  unfold evalStreamHop at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨r', _, hmem'⟩
  rw [List.mem_map] at hmem'
  rcases hmem' with ⟨⟨ws', we'⟩, hwin, heq⟩
  injection heq with hr hrest
  injection hrest with hws hwe
  subst hr; subst hws; subst hwe
  exact deStream_hop_sound r'.ts slide size ws' we' hsl hdvd hwin

/-- Quiescent streaming evaluation of `TABLE(CUMULATE(TABLE src, DESCRIPTOR(ts), step, maxSize))`. -/
def evalStreamCumulate (rows : List (EventRow α)) (step maxSize : Nat) : List (EventRow α × Nat × Nat) :=
  rows.flatMap fun r => (cumulateWindowsBatch r.ts step maxSize).map fun (ws, we) => (r, ws, we)

/-- Every `(r, ws, we)` emitted by the batch `CUMULATE` expansion starts at the
`maxSize` epoch, contains `r.ts`, and ends at `≤ ws + maxSize`. -/
theorem deStream_ast_cumulate_sound (rows : List (EventRow α)) (step maxSize : Nat)
    (hmax : maxSize > 0) (hdvd : maxSize % step = 0)
    (r : EventRow α) (ws we : Nat)
    (hmem : (r, ws, we) ∈ evalStreamCumulate rows step maxSize) :
    ws = (r.ts / maxSize) * maxSize ∧ ws ≤ r.ts ∧ r.ts < we ∧ we ≤ ws + maxSize := by
  unfold evalStreamCumulate at hmem
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨r', _, hmem'⟩
  rw [List.mem_map] at hmem'
  rcases hmem' with ⟨⟨ws', we'⟩, hwin, heq⟩
  injection heq with hr hrest
  injection hrest with hws hwe
  subst hr; subst hws; subst hwe
  exact deStream_cumulate_sound r'.ts step maxSize ws' we' hmax hdvd hwin

end CypherLean.StreamSql.Proof
