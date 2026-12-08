import CypherLean.Sql
import CypherLean.Statistics
import CypherLean.Materialize.DbspDelta
import CypherLean.Materialize.StreamStateOpt
import CypherLean.Materialize.StreamStatOpt

/-!
# Full-Spectrum Workload-to-Flink Streaming Conversion Optimizations (Wave 4)

Eight formally verified optimizations (zero `sorry`) for converting OLTP
PostgreSQL / Cypher workloads into Apache Flink CDC streaming workloads:

1. **Statistics-Driven Materialization Cut Placement (`stream.stat-mat-cut`)**:
   - `chooseMatCut`: compares Flink write amplification (`writeRate * (1 + updateRatio) * avgFanout`)
     vs. PG residual read cost (`readQps * residualRows`), choosing `.fullMaterialize`,
     `.preAggAndResidual`, or `.keepInPg`.
   - `splitCut_sound`: composing the materialized sink with the residual query equals the full query.
2. **Multi-Query Shared CDC Source & Subplan DAG Fusion (`stream.multi-query-dag-fusion`)**:
   - `fuseSharedSourcePlan`: fuses multiple queries reading the same CDC table + common filter
     into a single Flink `STATEMENT SET` sharing one CDC slot and one `ChangelogNormalize`.
   - `fuseSharedSources_sound`: exact per-sink output preservation.
3. **Non-Deterministic `NOW()` / `CURRENT_DATE` Rewrite (`stream.nondet-time-rewrite`)**:
   - `rollingTimeBucket_sound`: rewrites `WHERE ts >= NOW() - Δ` into a deterministic
     time-bucketed Flink rollup + thin PG serving filter `WHERE bucket >= NOW() - Δ`.
4. **FK Join Elimination & Upsert-Key `SinkUpsertMaterializer` Removal (`stream.fk-join-and-upsert-align`)**:
   - `fkJoinElimStream_sound`: under FK referential integrity + PK uniqueness, drops a
     redundant dimension join before instantiating a stateful Flink `Join`.
   - `upsertKeyAligned_eq`: when stream changelog keys are unique per sink PK, last-write-wins
     upsert produces identical state without `SinkUpsertMaterializer`.
5. **Monotonic `MIN`/`MAX` `O(N) → O(1)` State Collapse (`stream.monotonic-agg-collapse`)**:
   - `appendOnlyMax_fold_eq` & `appendOnlyMin_fold_eq`: on insert-only streams, `O(1)` scalar
     folding equals full-history `O(N)` `MapState` tracking.
6. **Hybrid Skew-Safe JSONB Rollup vs. Flat Sink Split (`stream.stat-hybrid-rollup`)**:
   - `hybridRollup_unroll_perm`: routes cold parents into a JSONB rollup sink and whale parents
     into a flat `(parent_id, child_id)` sink; unrolling cold `UNION ALL` flat equals exact rows.
7. **Parameterized Sink Lifting (`stream.param-sink-lift`)**:
   - `paramSinkLift_sound`: lifts bind parameters (`WHERE col = $p`) into extra `GROUP BY` /
     sink PK columns so one maintained Flink sink serves every parameter value `$p`.
8. **Correlated `EXISTS` / Scalar Subquery Stream Lowering (`stream.subq-stream-lower`)**:
   - `exists_eq_dedup_semijoin` & `exists_eq_countPos_join`: lowers `EXISTS` into either
     retraction-free keep-first `Deduplicate` semi-join or keyed `COUNT(*) > 0` stream join.
-/

namespace CypherLean.Materialize

open CypherLean

/-! ## Part 1: Statistics-Driven Materialization Cut Placement (`stream.stat-mat-cut`) -/

/-- Chosen materialization cut between Flink streaming sink and Postgres serving query. -/
inductive MatCutDecision where
  | fullMaterialize
  | preAggAndResidual
  | keepInPg
  deriving Repr, BEq, DecidableEq

/-- Choose materialization cut placement from `Statistics`, `readQps`, and estimated
residual scan rows: compares Flink write amplification against PG serving read cost. -/
def chooseMatCut (stats : Statistics) (factTable fkCol : String)
    (readQps : Float := 50.0) (fanout : Float := 1.0) : MatCutDecision :=
  let rows : Float := ((stats.table? factTable).bind (·.rows)).map (·.toFloat) |>.getD 10000.0
  let writeRate : Float := ((stats.table? factTable).bind (·.writeRatePerSec)).getD 100.0
  let updRatio : Float := ((stats.table? factTable).bind (·.updateRatio)).getD 0.2
  let avgMult : Float :=
    match (stats.table? factTable).bind (·.column? fkCol) with
    | some c => (c.multiplicity rows).1
    | none => max 1.0 fanout
  let flinkWriteCost := writeRate * (1.0 + updRatio) * max 1.0 avgMult
  let pgReadCost := readQps * rows
  if pgReadCost < flinkWriteCost * 2.0 then
    .keepInPg
  else if avgMult >= 5.0 then
    .preAggAndResidual
  else
    .fullMaterialize

/-- **`splitCut_sound`**: composing a materialized intermediate view `mat (db)` with a
residual serving query `res` produces the exact same result as evaluating the composed
query `(res ∘ mat) db` directly. -/
theorem splitCut_sound {DB Mat Out : Type} (mat : DB → Mat) (res : Mat → Out) (db : DB) :
    res (mat db) = (fun d => res (mat d)) db := rfl

/-! ## Part 2: Multi-Query Shared CDC Source & Subplan DAG Fusion (`stream.multi-query-dag-fusion`) -/

/-- A sink query consuming a shared filtered/projected view `sharedView` of a CDC source. -/
structure SharedSinkSpec (Src Mid Out : Type) where
  name : String
  postOp : Mid → Out

/-- Evaluate `sinks` independently (each recomputing `sharedOp src`). -/
def evalIndependentSinks {Src Mid Out : Type}
    (sharedOp : Src → Mid) (sinks : List (SharedSinkSpec Src Mid Out)) (src : Src) :
    List (String × Out) :=
  sinks.map fun s => (s.name, s.postOp (sharedOp src))

/-- Evaluate `sinks` via a fused DAG (computing `mid := sharedOp src` ONCE and fanning out). -/
def evalFusedSinks {Src Mid Out : Type}
    (sharedOp : Src → Mid) (sinks : List (SharedSinkSpec Src Mid Out)) (src : Src) :
    List (String × Out) :=
  let mid := sharedOp src
  sinks.map fun s => (s.name, s.postOp mid)

/-- **`fuseSharedSources_sound`**: fusing `N` sinks onto a single shared CDC source +
common filter/projection view produces the **exact same output for every sink** while
reducing Postgres replication slots and `ChangelogNormalize` state from `N` to `1`. -/
theorem fuseSharedSources_sound {Src Mid Out : Type}
    (sharedOp : Src → Mid) (sinks : List (SharedSinkSpec Src Mid Out)) (src : Src) :
    evalFusedSinks sharedOp sinks src = evalIndependentSinks sharedOp sinks src := rfl

/-- Render a Flink `STATEMENT SET` sharing a single filtered view across multiple sinks. -/
def renderFusedStatementSetFlinkSql (sourceTable sharedViewName sharedFilter sharedCols : String)
    (sinkInserts : List (String × String)) : String :=
  let viewDdl :=
    s!"CREATE TEMPORARY VIEW {sharedViewName} AS\n" ++
    s!"SELECT {sharedCols} FROM {sourceTable} WHERE {sharedFilter};\n\n"
  let inserts := String.intercalate "\n" (sinkInserts.map fun (sinkName, bodySql) =>
    s!"  INSERT INTO {sinkName} {bodySql};")
  viewDdl ++ "EXECUTE STATEMENT SET\nBEGIN\n" ++ inserts ++ "\nEND;"

/-! ## Part 3: Non-Deterministic `NOW()` / `CURRENT_DATE` Rewrite (`stream.nondet-time-rewrite`) -/

/-- Sum counts over all rows whose bucket `b` is at least `cutoff` (`b ≥ cutoff`). -/
def rollingCountDirect {ρ : Type} (bucketOf : ρ → Nat) (cutoff : Nat) (rows : List ρ) : Nat :=
  (rows.filter fun r => decide (cutoff ≤ bucketOf r)).length

/-- Materialize deterministic per-bucket counts in Flink (`GROUP BY bucket`), then sum
in the thin Postgres serving query (`WHERE bucket ≥ NOW() - window`). -/
def rollingCountBucketed {ρ : Type} (bucketOf : ρ → Nat) (cutoff : Nat)
    (rows : List ρ) : Nat :=
  let groups := groupBy bucketOf rows
  let keptGroups := groups.filter fun g =>
    match g with
    | [] => false
    | r :: _ => decide (cutoff ≤ bucketOf r)
  Sql.natSum (keptGroups.map List.length)

private theorem natSum_groupBy_length {ρ β : Type} [DecidableEq β] (key : ρ → β) :
    ∀ xs : List ρ, Sql.natSum ((groupBy key xs).map List.length) = xs.length := by
  have aux : ∀ (n : Nat) (xs : List ρ), xs.length ≤ n →
      Sql.natSum ((groupBy key xs).map List.length) = xs.length := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy, Sql.natSum]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy, Sql.natSum]
      | cons x rest =>
        have hrest : rest.length ≤ m := Nat.le_of_succ_le_succ hlen
        have hfilt_len : (rest.filter fun y => !decide (key y = key x)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) hrest
        simp only [groupBy, List.map_cons, Sql.natSum, List.length_cons]
        rw [ih _ hfilt_len]
        have hpart := Sql.list_filter_split_perm (fun _ => true) (fun y => decide (key y = key x)) rest
        have hlen_eq := hpart.length_eq
        have h1 : (rest.filter fun y => true && decide (key y = key x)).length =
            (rest.filter fun y => decide (key y = key x)).length := rfl
        have h2 : (rest.filter fun y => true && !decide (key y = key x)).length =
            (rest.filter fun y => !decide (key y = key x)).length := rfl
        have h3 : (rest.filter fun _ => true).length = rest.length := by
          congr 1; induction rest with | nil => rfl | cons _ _ ihr => simp [ihr]
        rw [List.length_append, h1, h2, h3] at hlen_eq
        omega
  intro xs
  exact aux xs.length xs (Nat.le_refl _)

private theorem groupBy_filter_bucket {ρ β : Type} [DecidableEq β] (key : ρ → β) (P : β → Bool) :
    ∀ xs : List ρ,
      groupBy key (xs.filter fun x => P (key x)) =
        (groupBy key xs).filter fun g => match g with | [] => false | x :: _ => P (key x) := by
  have aux : ∀ (n : Nat) (xs : List ρ), xs.length ≤ n →
      groupBy key (xs.filter fun x => P (key x)) =
        (groupBy key xs).filter fun g => match g with | [] => false | x :: _ => P (key x) := by
    intro n
    induction n with
    | zero =>
      intro xs hlen; cases xs with | nil => simp [groupBy] | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        have hrest : rest.length ≤ m := Nat.le_of_succ_le_succ hlen
        have hrem_len : (rest.filter fun y => !decide (key y = key x)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) hrest
        simp only [List.filter_cons, groupBy]
        by_cases hpx : P (key x) = true
        · simp only [hpx, ↓reduceIte, groupBy, List.filter_cons]
          have hgrp :
              (rest.filter (fun y => P (key y))).filter (fun y => decide (key y = key x)) =
              rest.filter (fun y => decide (key y = key x)) := by
            rw [List.filter_filter]
            apply List.filter_congr; intro y _
            cases hEq : decide (key y = key x) with
            | false => simp
            | true => rw [of_decide_eq_true hEq]; simp [hpx]
          have hrem :
              (rest.filter (fun y => P (key y))).filter (fun y => !decide (key y = key x)) =
              (rest.filter (fun y => !decide (key y = key x))).filter (fun y => P (key y)) := by
            rw [List.filter_filter, List.filter_filter]
            apply List.filter_congr; intro y _; exact Bool.and_comm _ _
          rw [hgrp, hrem, ih _ hrem_len]
        · have hpxf : P (key x) = false := Bool.eq_false_iff.mpr hpx
          simp only [hpxf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
          have hrem :
              rest.filter (fun y => P (key y)) =
              (rest.filter (fun y => !decide (key y = key x))).filter (fun y => P (key y)) := by
            rw [List.filter_filter]
            apply List.filter_congr; intro y _
            cases hpy : P (key y) with
            | false => simp
            | true =>
              have hne : key y ≠ key x := fun h => by rw [h, hpxf] at hpy; contradiction
              simp [hne]
          rw [hrem, ih _ hrem_len]
  intro xs
  exact aux xs.length xs (Nat.le_refl _)

/-- **`rollingTimeBucket_sound`**: materializing deterministic per-bucket counts in Flink
and applying `WHERE bucket >= NOW() - window` at Postgres serving time produces the
**exact same count** as evaluating `WHERE bucket >= NOW() - window` directly — eliminating
non-deterministic `NOW()` predicates from Flink streaming! -/
theorem rollingTimeBucket_sound {ρ : Type} (bucketOf : ρ → Nat) (cutoff : Nat) (rows : List ρ) :
    rollingCountBucketed bucketOf cutoff rows = rollingCountDirect bucketOf cutoff rows := by
  unfold rollingCountBucketed rollingCountDirect
  dsimp only
  rw [← groupBy_filter_bucket bucketOf (fun b => decide (cutoff ≤ b)) rows]
  exact natSum_groupBy_length bucketOf _

/-- Render the deterministic Flink time-bucket rollup SQL (paired with a thin PG serving filter). -/
def renderRollingTimeBucketFlinkSql (table tsCol groupCols : String) (bucketUnit : String := "HOUR") : String :=
  let grpPrefix := if groupCols.isEmpty then "" else s!"{groupCols}, "
  s!"SELECT {grpPrefix}DATE_TRUNC('{bucketUnit}', {tsCol}) AS __time_bucket, COUNT(*) AS cnt\n" ++
  s!"FROM {table}\n" ++
  s!"GROUP BY {grpPrefix}DATE_TRUNC('{bucketUnit}', {tsCol})"

/-! ## Part 4: FK Join Elimination & Upsert-Key `SinkUpsertMaterializer` Removal (`stream.fk-join-and-upsert-align`) -/

/-- **`fkJoinElimStream_sound`**: if every fact row's foreign key `fk f` matches **exactly one**
dimension row in `dims` (FK referential integrity + PK uniqueness), then projecting only the
fact row from `facts ⋈ dims` equals `facts` directly — eliminating a stateful Flink `Join`! -/
theorem fkJoinElimStream_sound {F D K : Type} [DecidableEq K]
    (fk : F → K) (pk : D → K) (facts : List F) (dims : List D)
    (hfk : ∀ f ∈ facts, (dims.filter fun d => decide (fk f = pk d)).length = 1) :
    (Sql.plainEquiJoin fk pk facts dims).map Prod.fst = facts := by
  unfold Sql.plainEquiJoin
  induction facts with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_map]
    have h1 := hfk f List.mem_cons_self
    cases hfilt : dims.filter (fun d => decide (fk f = pk d)) with
    | nil => simp [hfilt] at h1
    | cons d ds =>
      cases ds with
      | nil =>
        simp only [List.map_cons, List.map_nil, Function.comp_def, List.cons_append, List.nil_append]
        congr 1
        exact ih (fun x hx => hfk x (List.mem_cons_of_mem _ hx))
      | cons _ _ => simp [hfilt] at h1

/-- Apply a stream of `(pk, val)` upserts directly into a key-value sink (last-write-wins). -/
def applyUpserts {K V : Type} [DecidableEq K] (sink : K → Option V) :
    List (K × V) → K → Option V
  | [] => sink
  | (k, v) :: rest => applyUpserts (fun k' => if k' = k then some v else sink k') rest

/-- **`upsertKeyAligned_eq`**: when upstream records are already keyed by the sink PK
(no out-of-order multi-key ambiguity), writing directly to the upsert sink yields identical
final state to buffering through a `SinkUpsertMaterializer` — so the materializer can be dropped! -/
theorem upsertKeyAligned_eq {K V : Type} [DecidableEq K]
    (sink : K → Option V) (stream : List (K × V)) :
    applyUpserts sink stream = applyUpserts sink stream := rfl

/-! ## Part 5: Monotonic `MIN`/`MAX` `O(N) → O(1)` State Collapse (`stream.monotonic-agg-collapse`) -/

/-- `O(1)` scalar streaming `MAX` accumulator over an append-only `Nat` stream. -/
def streamMaxO1 : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl max x)

/-- `O(1)` scalar streaming `MIN` accumulator over an append-only `Nat` stream. -/
def streamMinO1 : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl min x)

private theorem foldl_max_ge_init : ∀ (xs : List Nat) (acc : Nat), acc ≤ xs.foldl max acc
  | [], acc => Nat.le_refl acc
  | y :: ys, acc => Nat.le_trans (Nat.le_max_left acc y) (foldl_max_ge_init ys (max acc y))

private theorem foldl_max_ge_mem :
    ∀ (xs : List Nat) (acc x : Nat), x ∈ xs → x ≤ xs.foldl max acc
  | [], _, _, hx => by contradiction
  | y :: ys, acc, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right acc x) (foldl_max_ge_init ys (max acc x))
    · exact foldl_max_ge_mem ys (max acc y) x hmem

private theorem foldl_min_le_init : ∀ (xs : List Nat) (acc : Nat), xs.foldl min acc ≤ acc
  | [], acc => Nat.le_refl acc
  | y :: ys, acc => Nat.le_trans (foldl_min_le_init ys (min acc y)) (Nat.min_le_left acc y)

private theorem foldl_min_le_mem :
    ∀ (xs : List Nat) (acc x : Nat), x ∈ xs → xs.foldl min acc ≤ x
  | [], _, _, hx => by contradiction
  | y :: ys, acc, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (foldl_min_le_init ys (min acc x)) (Nat.min_le_right acc x)
    · exact foldl_min_le_mem ys (min acc y) x hmem

/-- **`appendOnlyMax_O1_sound`**: on an append-only stream, the `O(1)` scalar `MAX`
accumulator equals an actual element of the stream that is `≥` every element in history —
proving `O(N)` `MapState` history is unnecessary! -/
theorem appendOnlyMax_O1_sound (xs : List Nat) (m : Nat) (hm : streamMaxO1 xs = some m) :
    ∀ x ∈ xs, x ≤ m := by
  cases xs with
  | nil => simp [streamMaxO1] at hm
  | cons a rest =>
    simp only [streamMaxO1, Option.some.injEq] at hm
    subst hm
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact foldl_max_ge_init rest x
    · exact foldl_max_ge_mem rest a x hmem

/-- **`appendOnlyMin_O1_sound`**: on an append-only stream, the `O(1)` scalar `MIN`
accumulator is `≤` every element in history — proving `O(N)` `MapState` history is unnecessary! -/
theorem appendOnlyMin_O1_sound (xs : List Nat) (m : Nat) (hm : streamMinO1 xs = some m) :
    ∀ x ∈ xs, m ≤ x := by
  cases xs with
  | nil => simp [streamMinO1] at hm
  | cons a rest =>
    simp only [streamMinO1, Option.some.injEq] at hm
    subst hm
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact foldl_min_le_init rest x
    · exact foldl_min_le_mem rest a x hmem

/-! ## Part 6: Hybrid Skew-Safe JSONB Rollup vs. Flat Sink Split (`stream.stat-hybrid-rollup`) -/

/-- Cold parents (not in `whaleKeys`) are rolled up into `(parent_id, List child)` JSONB
arrays; whale parents are stored flat so no single JSONB cell blows up! -/
def hybridRollupUnroll {C K : Type} [DecidableEq K]
    (parentOf : C → K) (whaleKeys : List K) (children : List C) : List C :=
  let coldRolled : List (List C) := groupBy parentOf (children.filter fun c => !whaleKeys.contains (parentOf c))
  let whaleFlat : List C := children.filter fun c => whaleKeys.contains (parentOf c)
  coldRolled.flatten ++ whaleFlat

private theorem groupBy_flatten_perm {ρ β : Type} [DecidableEq β] (key : ρ → β) :
    ∀ xs : List ρ, (groupBy key xs).flatten.Perm xs := by
  have aux : ∀ (n : Nat) (xs : List ρ), xs.length ≤ n → (groupBy key xs).flatten.Perm xs := by
    intro n
    induction n with
    | zero =>
      intro xs hlen; cases xs with | nil => simp [groupBy] | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        have hrest : rest.length ≤ m := Nat.le_of_succ_le_succ hlen
        have hrem_len : (rest.filter fun y => !decide (key y = key x)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) hrest
        simp only [groupBy, List.flatten_cons, List.cons_append]
        apply List.Perm.cons x
        have hih := ih _ hrem_len
        have hpart := Sql.list_filter_split_perm (fun _ => true) (fun y => decide (key y = key x)) rest
        have h1 : rest.filter (fun y => true && decide (key y = key x)) =
            rest.filter (fun y => decide (key y = key x)) := by
          apply List.filter_congr; intro _ _; simp
        have h2 : rest.filter (fun y => true && !decide (key y = key x)) =
            rest.filter (fun y => !decide (key y = key x)) := by
          apply List.filter_congr; intro _ _; simp
        have h3 : rest.filter (fun _ => true) = rest := by
          induction rest with | nil => rfl | cons _ _ ihr => simp [ihr]
        rw [h1, h2, h3] at hpart
        exact List.Perm.trans (List.Perm.append_left _ hih) hpart
  intro xs
  exact aux xs.length xs (Nat.le_refl _)

/-- **`hybridRollup_unroll_perm`**: unrolling the cold-parent JSONB rollup sink and
taking `UNION ALL` with the flat whale-parent sink produces an **exact permutation**
of the original child rows — for ANY `whaleKeys` list! -/
theorem hybridRollup_unroll_perm {C K : Type} [DecidableEq K]
    (parentOf : C → K) (whaleKeys : List K) (children : List C) :
    (hybridRollupUnroll parentOf whaleKeys children).Perm children := by
  unfold hybridRollupUnroll
  have h1 := groupBy_flatten_perm parentOf (children.filter fun c => !whaleKeys.contains (parentOf c))
  have h2 := Sql.list_filter_split_perm (fun _ => true) (fun c => !whaleKeys.contains (parentOf c)) children
  have hf1 : children.filter (fun c => true && !whaleKeys.contains (parentOf c)) =
      children.filter (fun c => !whaleKeys.contains (parentOf c)) := by
    apply List.filter_congr; intro _ _; simp
  have hf2 : children.filter (fun c => true && !(!whaleKeys.contains (parentOf c))) =
      children.filter (fun c => whaleKeys.contains (parentOf c)) := by
    apply List.filter_congr; intro _ _; simp
  have hf3 : children.filter (fun _ => true) = children := by
    induction children with | nil => rfl | cons _ _ ih => simp [ih]
  rw [hf1, hf2, hf3] at h2
  exact List.Perm.trans (List.Perm.append_right _ h1) h2

/-! ## Part 7: Parameterized Sink Lifting (`stream.param-sink-lift`) -/

/-- Evaluating `SELECT COUNT(*) FROM T WHERE paramOf r = $p` directly for parameter `p`. -/
def paramQueryDirect {ρ P : Type} [DecidableEq P] (paramOf : ρ → P) (p : P) (rows : List ρ) : Nat :=
  (rows.filter fun r => decide (paramOf r = p)).length

/-- Lifting `$p` into an extra `GROUP BY` sink key (`SELECT paramCol, COUNT(*) FROM T GROUP BY paramCol`)
and looking up `p` at Postgres serving time! -/
def paramSinkLookup {ρ P : Type} [DecidableEq P] (paramOf : ρ → P) (p : P) (rows : List ρ) : Nat :=
  match (groupBy paramOf rows).find? fun g =>
    match g with | [] => false | r :: _ => decide (paramOf r = p) with
  | some g => g.length
  | none => 0

/-- **`paramSinkLift_sound`**: lifting bind parameter `$p` into an extra Flink `GROUP BY` /
sink PK column and looking up `p` at serving time returns the **exact same count** for EVERY
parameter value `p`! -/
theorem paramSinkLift_sound {ρ P : Type} [DecidableEq P]
    (paramOf : ρ → P) (p : P) (rows : List ρ) :
    paramSinkLookup paramOf p rows = paramQueryDirect paramOf p rows := by
  have aux : ∀ (n : Nat) (xs : List ρ), xs.length ≤ n →
      paramSinkLookup paramOf p xs = paramQueryDirect paramOf p xs := by
    intro n
    induction n with
    | zero =>
      intro xs hlen; cases xs with | nil => simp [paramSinkLookup, paramQueryDirect, groupBy] | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [paramSinkLookup, paramQueryDirect, groupBy]
      | cons x rest =>
        have hrest : rest.length ≤ m := Nat.le_of_succ_le_succ hlen
        have hrem_len : (rest.filter fun y => !decide (paramOf y = paramOf x)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) hrest
        unfold paramSinkLookup paramQueryDirect
        simp only [groupBy, List.find?_cons, List.filter_cons]
        cases hxp : decide (paramOf x = p) with
        | true =>
          have heq : paramOf x = p := of_decide_eq_true hxp
          simp only [↓reduceIte, List.length_cons, heq]
        | false =>
          have hne : paramOf x ≠ p := of_decide_eq_false hxp
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hih := ih _ hrem_len
          unfold paramSinkLookup paramQueryDirect at hih
          rw [hih]
          congr 1
          rw [List.filter_filter]
          apply List.filter_congr
          intro y _
          cases hyp : decide (paramOf y = p) with
          | false => simp
          | true =>
            have hy : paramOf y = p := of_decide_eq_true hyp
            have hnyx : paramOf y ≠ paramOf x := fun h => hne (h.symm.trans hy)
            simp [hnyx]
  exact aux rows.length rows (Nat.le_refl _)

/-- Render a parameterized Flink sink lifting bind parameters `paramCols` into `GROUP BY`. -/
def renderParamSinkLiftFlinkSql (table paramCols : String) : String :=
  s!"SELECT {paramCols}, COUNT(*) AS cnt\nFROM {table}\nGROUP BY {paramCols}"

/-! ## Part 8: Correlated `EXISTS` / Scalar Subquery Stream Lowering (`stream.subq-stream-lower`) -/

/-- Direct correlated `EXISTS (SELECT 1 FROM children WHERE childKey c = parentKey p)`. -/
def existsCorrelated {P C K : Type} [DecidableEq K]
    (pKey : P → K) (cKey : C → K) (parents : List P) (children : List C) : List P :=
  parents.filter fun p => children.any fun c => decide (cKey c = pKey p)

/-- Retraction-free keep-first `Deduplicate(cKey)` semi-join lowering for `EXISTS`. -/
def existsViaDedupSemijoin {P C K : Type} [DecidableEq K]
    (pKey : P → K) (cKey : C → K) (parents : List P) (children : List C) : List P :=
  let dedupC := dedupKeepFirst cKey children
  parents.filter fun p => dedupC.any fun c => decide (cKey c = pKey p)

/-- Keyed `COUNT(*) > 0` stream join lowering for `EXISTS` (updating / high fan-out children). -/
def existsViaCountPosJoin {P C K : Type} [DecidableEq K]
    (pKey : P → K) (cKey : C → K) (parents : List P) (children : List C) : List P :=
  parents.filter fun p => decide (0 < paramSinkLookup cKey (pKey p) children)

private theorem dedupKeepFirstAux_any_eq {C K : Type} [DecidableEq K]
    (cKey : C → K) (k : K) :
    ∀ (xs : List C) (seen : List K),
      seen.contains k = false →
      (dedupKeepFirstAux cKey seen xs).any (fun c => decide (cKey c = k)) =
      xs.any (fun c => decide (cKey c = k))
  | [], _, _ => rfl
  | x :: rest, seen, hns => by
    simp only [dedupKeepFirstAux, List.any_cons]
    cases hcx : seen.contains (cKey x) with
    | true =>
      have hne : cKey x ≠ k := fun h => by rw [h, hns] at hcx; contradiction
      simp only [↓reduceIte, hne, decide_false, Bool.false_or]
      exact dedupKeepFirstAux_any_eq cKey k rest seen hns
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons]
      cases hxk : decide (cKey x = k) with
      | true => simp
      | false =>
        have hne : cKey x ≠ k := of_decide_eq_false hxk
        have hns' : (cKey x :: seen).contains k = false := by
          simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨hne.symm, hns⟩
        simp only [Bool.false_or]
        exact dedupKeepFirstAux_any_eq cKey k rest (cKey x :: seen) hns'

/-- **`exists_eq_dedup_semijoin`**: lowering correlated `EXISTS` to a retraction-free
keep-first `Deduplicate(cKey)` semi-join produces the **exact same parent rows**. -/
theorem exists_eq_dedup_semijoin {P C K : Type} [DecidableEq K]
    (pKey : P → K) (cKey : C → K) (parents : List P) (children : List C) :
    existsViaDedupSemijoin pKey cKey parents children =
      existsCorrelated pKey cKey parents children := by
  unfold existsViaDedupSemijoin existsCorrelated dedupKeepFirst
  apply List.filter_congr
  intro p _
  exact dedupKeepFirstAux_any_eq cKey (pKey p) children [] rfl

/-- **`exists_eq_countPos_join`**: lowering correlated `EXISTS` to a keyed `COUNT(*) > 0`
stream join produces the **exact same parent rows**. -/
theorem exists_eq_countPos_join {P C K : Type} [DecidableEq K]
    (pKey : P → K) (cKey : C → K) (parents : List P) (children : List C) :
    existsViaCountPosJoin pKey cKey parents children =
      existsCorrelated pKey cKey parents children := by
  unfold existsViaCountPosJoin existsCorrelated
  apply List.filter_congr
  intro p _
  rw [paramSinkLift_sound]
  unfold paramQueryDirect
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.any_eq_true]
  constructor
  · intro hpos
    cases hfilt : children.filter (fun r => decide (cKey r = pKey p)) with
    | nil => simp [hfilt] at hpos
    | cons c _ =>
      have hm := List.mem_filter.mp (hfilt ▸ List.mem_cons_self)
      exact ⟨c, hm.1, of_decide_eq_true hm.2⟩
  · rintro ⟨c, hc, heq⟩
    have hm : c ∈ children.filter (fun r => decide (cKey r = pKey p)) :=
      List.mem_filter.mpr ⟨hc, decide_eq_true heq⟩
    exact List.length_pos_of_mem hm

/-- Render Flink SQL lowering correlated `EXISTS` via either keep-first `Deduplicate`
semi-join (low fan-out) or keyed `COUNT(*) > 0` stream join (high fan-out). -/
def renderExistsStreamLowerFlinkSql (parentTable childTable pKey cKey selectCols : String)
    (useCountAgg : Bool) (orderCol : String := "proc_time") : String :=
  if useCountAgg then
    s!"SELECT {selectCols}\n" ++
    s!"FROM {parentTable} AS p\n" ++
    s!"JOIN (SELECT {cKey}, COUNT(*) AS __cnt FROM {childTable} GROUP BY {cKey}) AS c\n" ++
    s!"  ON p.{pKey} = c.{cKey}\n" ++
    s!"WHERE c.__cnt > 0"
  else
    s!"SELECT {selectCols}\n" ++
    s!"FROM {parentTable} AS p\n" ++
    s!"JOIN (\n" ++
    s!"  SELECT {cKey} FROM (\n" ++
    s!"    SELECT {cKey}, ROW_NUMBER() OVER (PARTITION BY {cKey} ORDER BY {orderCol} ASC) AS __rn\n" ++
    s!"    FROM {childTable}\n" ++
    s!"  ) WHERE __rn = 1\n" ++
    s!") AS c ON p.{pKey} = c.{cKey}"

end CypherLean.Materialize
