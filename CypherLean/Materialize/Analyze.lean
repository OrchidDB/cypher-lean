import CypherLean.Materialize.FlinkDag
import CypherLean.Statistics

/-!
# Plan Analyzer: Flink Deduplication vs. PostgreSQL Upsert Sink Tradeoffs

When a query references a `DISTINCT` view over an append-only stream (or a
standalone `SELECT DISTINCT` over a stream with a primary key), there are two
fundamentally different execution strategies:

1. **`flinkDedupTemporal`** (Stateful Flink `ROW_NUMBER() ... = 1` + `FOR SYSTEM_TIME AS OF`):
   - Maintains `O(|distinct PKs|)` RocksDB state inside Flink.
   - **Required** when:
     - Historical **point-in-time** semantics are requested (`asOfEventTime = true`),
     - The stream can arrive **out-of-order** (`outOfOrdernessMs > 0`), where a
       naive arrival-order Postgres `ON CONFLICT DO UPDATE` could overwrite a newer
       version with an older late event,
     - Downstream Flink operators (such as `TUMBLE`/`HOP`/`CUMULATE` windows or
       pushed-down filters) depend on columns of the deduplicated stream.

2. **`postgresUpsertSink`** (Stateless Flink pass-through → PK-keyed Postgres upsert table):
   - **Zero Flink RocksDB state**! Flink streams rows straight into a Postgres
     JDBC sink declared with `PRIMARY KEY (<pk>) NOT ENFORCED`, and PostgreSQL
     handles deduplication via `ON CONFLICT (<pk>) DO UPDATE` and executes any
     join against the upserted table.
   - Preferred when:
     - Current-state (latest-per-PK) semantics suffice (`asOfEventTime = false`),
     - The stream is in-order (`outOfOrdernessMs == 0`, so arrival order = event-time order),
     - No Flink window or pushed filter needs the deduplicated columns (or the
       dimension table's estimated cardinality exceeds `maxFlinkDedupRows`).
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-- Chosen execution strategy for a `DISTINCT` stream subquery or standalone `DISTINCT` stream. -/
inductive DistinctStrategy where
  | flinkDedupTemporal (reason : String)
  | postgresUpsertSink (reason : String)
  deriving Repr, DecidableEq

/-- Policy thresholds for choosing between Flink dedup and PostgreSQL upsert sinks. -/
structure TradeoffPolicy where
  /-- If `true`, preserve historical point-in-time semantics (`FOR SYSTEM_TIME AS OF`).
  Forces `flinkDedupTemporal` for joins against deduplicated streams. -/
  requirePointInTime : Bool := false
  /-- Estimated row-count threshold above which Flink RocksDB dedup state is considered
  too expensive and `postgresUpsertSink` is preferred (when semantically safe). -/
  maxFlinkDedupRows : Nat := 100000
  /-- If `true`, allow `postgresUpsertSink` whenever semantically safe (even for small tables)
  to eliminate Flink state. -/
  preferStatelessFlink : Bool := true
  deriving Repr, DecidableEq

/-- Analysis report for one `DISTINCT` stream site in a query plan. -/
structure DistinctAnalysis where
  tableName : String
  primaryKey : List String
  outOfOrdernessMs : Nat
  estimatedRows : Option Nat
  hasDownstreamFlinkConsumers : Bool
  strategy : DistinctStrategy
  deriving Repr

/-- Look up estimated table cardinality from `Statistics`, if available. -/
def estimatedTableRows (stats : Statistics) (tableName : String) : Option Nat :=
  (stats.tables.find? (·.name == tableName)).bind (·.rows)

/-- Analyze whether a `DISTINCT` stream at position `distinctPos` in `q` should be
compiled to a Flink `dedup` Versioned View (`flinkDedupTemporal`) or a stateless
PostgreSQL upsert sink (`postgresUpsertSink`). -/
def analyzeDistinctStream (policy : TradeoffPolicy) (stats : Statistics) (m : Mapping)
    (q : Sql.Select) (distinctPos : Nat) (streamTable : String)
    (hasWindowAgg : Bool) : DistinctAnalysis :=
  let sm := tableStreamMeta m streamTable
  let ooMs := (sm.watermark.map (·.outOfOrdernessMs)).getD 0
  let estRows := estimatedTableRows stats streamTable
  -- Check whether any WHERE filter (other than PK equi-join) or GROUP BY uses `distinctPos`.
  let usesInGroupOrPostFilter : Bool :=
    match q with
    | .mk _ _ _ filter grp _ _ _ =>
      let inGrp := (grp.getD []).any fun e =>
        (collectLevel0Cols e).any (·.1 == distinctPos)
      let nonJoinFilter := filter.any fun e =>
        match e with
        | .cmp .eq (.col 0 p1 _) (.col 0 p2 _) =>
          if p1 == distinctPos || p2 == distinctPos then false else false
        | _ => (collectLevel0Cols e).any (·.1 == distinctPos)
      inGrp || (hasWindowAgg && nonJoinFilter)
    | .unionAll _ _ _ => false
  let strategy : DistinctStrategy :=
    if policy.requirePointInTime then
      .flinkDedupTemporal "point-in-time historical semantics require Flink FOR SYSTEM_TIME AS OF"
    else if ooMs > 0 then
      .flinkDedupTemporal s!"out-of-order stream (outOfOrdernessMs={ooMs}) requires Flink event-time ordering to avoid overwriting newer versions"
    else if usesInGroupOrPostFilter then
      .flinkDedupTemporal "downstream Flink window/group-by consumes columns of the deduplicated stream"
    else if policy.preferStatelessFlink then
      .postgresUpsertSink "in-order stream with current-state semantics: stateless Flink pass-through + Postgres PK upsert avoids Flink RocksDB state"
    else
      match estRows with
      | some n =>
        if n > policy.maxFlinkDedupRows then
          .postgresUpsertSink s!"estimated cardinality ({n}) exceeds maxFlinkDedupRows ({policy.maxFlinkDedupRows}); offloading dedup to Postgres PK upsert"
        else
          .flinkDedupTemporal s!"small table ({n} rows): keeping dedup in Flink avoids Postgres join"
      | none =>
        .flinkDedupTemporal "no statistics available and preferStatelessFlink=false; defaulting to Flink dedup"
  {
    tableName := streamTable
    primaryKey := sm.primaryKey
    outOfOrdernessMs := ooMs
    estimatedRows := estRows
    hasDownstreamFlinkConsumers := usesInGroupOrPostFilter
    strategy := strategy
  }

/-- Evaluate a stateless PostgreSQL upsert sink (`INSERT ... ON CONFLICT (pk) DO UPDATE`)
over an incoming stream of rows: for each distinct PK, keeps the **last-arrived** row! -/
def evalPostgresUpsert {α : Type} [DecidableEq α]
    (pk : List String) (rows : List (Row α)) : List (Row α) :=
  let groups := groupBy (fun r => pk.map r) rows
  groups.filterMap fun grp => grp.getLast?

/-- Compile a query where a `DISTINCT` stream subquery is offloaded to a **stateless
PostgreSQL upsert sink** (`postgresUpsertSink`), emitting TWO stateless Flink sinks
into the unified `FlinkDag`:
1. The driving stream sink (filtered & enriched),
2. The stateless PK-keyed upsert sink for the `DISTINCT` stream table (`PRIMARY KEY (pk) NOT ENFORCED`),
and rewriting the residual PostgreSQL query to join the two materialized tables! -/
def compileWithTradeoffs (policy : TradeoffPolicy) (stats : Statistics)
    (cfg : MultiSplitConfig) (m : Mapping) (queries : List Sql.Select) :
    MultiSplitPlan × List DistinctAnalysis :=
  let hasWin := cfg.windowSpec.isSome || cfg.tumbleWindowMs.isSome
  -- Inspect each query for `SELECT DISTINCT ... FROM <appendStream>` derived tables
  -- and decide whether to rewrite them into stateless Postgres upsert sinks!
  let initAnalyses : List DistinctAnalysis := []
  let initExtraSinks : List (String × FlinkPlan × SinkSpec) := []
  let (rewrittenQueries, extraSinks, analyses) :=
    queries.foldl (fun (qAcc, sAcc, aAcc) q =>
      match q with
      | .mk d items froms filter grp ord off lim =>
        let indexed := indexFroms froms
        let (newFroms, sAcc', aAcc') :=
          indexed.foldl (fun (fAcc, ss, aa) (pos, f) =>
            match matchDistinctStreamView m f with
            | some (sTbl, sSm) =>
              let analysis := analyzeDistinctStream policy stats m q pos sTbl hasWin
              match analysis.strategy with
              | .postgresUpsertSink _ =>
                let sinkName := s!"{cfg.sinkPrefix}upsert_{sTbl}"
                let tblCols := (findTable m sTbl).map (·.columns) |>.getD []
                let projItems := tblCols.map fun c => (.col 0 0 c.name, c.name)
                let fp := FlinkPlan.project projItems (.scan sTbl)
                let sink : SinkSpec := {
                  tableName := sinkName
                  columns := tblCols
                  primaryKey := sSm.primaryKey
                  eventTimeCol := sSm.watermark.map (·.column)
                  changelog := .appendOnly
                }
                let ss' :=
                  if ss.any (fun (n, _, _) => n == sinkName) then ss
                  else ss ++ [(sinkName, fp, sink)]
                (fAcc ++ [.item (.table sinkName)], ss', aa ++ [analysis])
              | .flinkDedupTemporal _ =>
                (fAcc ++ [f], ss, aa ++ [analysis])
            | none => (fAcc ++ [f], ss, aa)) ([], sAcc, aAcc)
        let q' := Sql.Select.mk d items newFroms filter grp ord off lim
        (qAcc ++ [q'], sAcc', aAcc')
      | other => (qAcc ++ [other], sAcc, aAcc)) ([], initExtraSinks, initAnalyses)
  -- Compile the rewritten queries into a single unified FlinkDag, then attach any
  -- stateless Postgres upsert sinks into the SAME FlinkDag (`BEGIN STATEMENT SET`)!
  let baseMp := compileMultiQuery cfg m rewrittenQueries
  let finalDag := extraSinks.foldl (fun (d : FlinkDag) (_, fp, sink) =>
    let (d1, nid) := d.insertPlan fp
    { d1 with sinks := d1.sinks ++ [{ nodeId := nid, spec := sink }] }) baseMp.dag
  ({ dag := finalDag, postgresQueries := baseMp.postgresQueries }, analyses)

/-! ## Formal Equivalence Theorem: In-Order Stream Upsert = Flink Dedup -/

/-- When a group of rows arrives in non-decreasing timestamp order (`t1 ≤ t2 ≤ ...`),
folding "keep latest timestamp" (`bestT ≤ rt`) selects the exact same row as `getLast?`
(PostgreSQL last-write-wins `ON CONFLICT (pk) DO UPDATE`)! -/
private theorem foldl_keepLast_eq_getLast_of_sorted {α : Type}
    (tsOf : Option α → Option Int) (timeCol : String) :
    ∀ (xs : List (Row α)) (t0 : Int) (r0 : Row α),
      (∀ r ∈ xs, ∃ t, tsOf (r timeCol) = some t) →
      (xs.Pairwise fun a b => ∀ ta tb, tsOf (a timeCol) = some ta → tsOf (b timeCol) = some tb → ta ≤ tb) →
      (∀ r ∈ xs, ∀ t, tsOf (r timeCol) = some t → t0 ≤ t) →
      (xs.foldl (fun best r =>
        match best, tsOf (r timeCol) with
        | none, some rt => some (rt, r)
        | some (bestT, _), some rt => if bestT ≤ rt then some (rt, r) else best
        | none, none => some (0, r)
        | some _, none => best) (some (t0, r0))).map Prod.snd =
      (r0 :: xs).getLast?
  | [], _, _, _, _, _ => rfl
  | x :: rest, t0, r0, hall, hpw, hge => by
    obtain ⟨tx, htx⟩ := hall x (by simp)
    have hle : t0 ≤ tx := hge x (by simp) tx htx
    rw [List.pairwise_cons] at hpw
    simp only [List.foldl_cons, htx, hle, ↓reduceIte]
    have hge' : ∀ r ∈ rest, ∀ t, tsOf (r timeCol) = some t → tx ≤ t := by
      intro r hr t ht
      exact hpw.1 r hr tx t htx ht
    have hall' : ∀ r ∈ rest, ∃ t, tsOf (r timeCol) = some t :=
      fun r hr => hall r (List.mem_cons_of_mem _ hr)
    have ih := foldl_keepLast_eq_getLast_of_sorted tsOf timeCol rest tx x hall' hpw.2 hge'
    simpa [List.getLast?_cons_cons] using ih

/-- **Ordered-Stream Upsert = Flink Dedup Equivalence**:
When a stream's events arrive in non-decreasing `timeCol` order (`outOfOrdernessMs == 0`)
with non-null timestamps, stateless PostgreSQL PK-upsert (`evalPostgresUpsert`) produces
the **exact same deduplicated rows** as stateful Flink `FlinkPlan.dedup (keepLast := true)`! -/
theorem postgresUpsert_eq_flinkDedup_of_ordered {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (streamTbl : String) (pk : List String) (timeCol : String)
    (hNonNull : ∀ r ∈ db streamTbl, ∃ t, tsOf (r timeCol) = some t)
    (hOrdered : (db streamTbl).Pairwise fun a b =>
      ∀ ta tb, tsOf (a timeCol) = some ta → tsOf (b timeCol) = some tb → ta ≤ tb) :
    evalPostgresUpsert pk (db streamTbl) =
    evalFlinkAt m db tsOf watermark (.dedup (.scan streamTbl) pk timeCol true) := by
  unfold evalPostgresUpsert
  simp only [evalFlinkAt]
  -- Every group produced by `groupBy` is a subsequence of `db streamTbl`, hence also ordered!
  have hSubPw : ∀ (l : List (Row α)),
      l.Pairwise (fun a b => ∀ ta tb, tsOf (a timeCol) = some ta → tsOf (b timeCol) = some tb → ta ≤ tb) →
      ∀ p : Row α → Bool,
      (l.filter p).Pairwise (fun a b => ∀ ta tb, tsOf (a timeCol) = some ta → tsOf (b timeCol) = some tb → ta ≤ tb) := by
    intro l hpw p
    exact hpw.filter p
  have hGroupPw : ∀ (n : Nat) (xs : List (Row α)), xs.length ≤ n →
      xs.Pairwise (fun a b => ∀ ta tb, tsOf (a timeCol) = some ta → tsOf (b timeCol) = some tb → ta ≤ tb) →
      ∀ g ∈ groupBy (fun r => pk.map r) xs,
        g.Pairwise (fun a b => ∀ ta tb, tsOf (a timeCol) = some ta → tsOf (b timeCol) = some tb → ta ≤ tb) := by
    intro n; induction n with
    | zero =>
      intro xs hl _ g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hl
    | succ k ih =>
      intro xs hl hpw g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x rest =>
        simp only [groupBy, List.mem_cons] at hg
        rw [List.pairwise_cons] at hpw
        rcases hg with rfl | hrest
        · rw [List.pairwise_cons]
          exact ⟨fun r hr => hpw.1 r (List.mem_filter.mp hr).1, hSubPw rest hpw.2 _⟩
        · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
            (hSubPw rest hpw.2 _) g hrest
  -- Show both `filterMap` bodies agree on every group `grp ∈ groupBy ... (db streamTbl)`.
  have hCongr : ∀ (gs : List (List (Row α))) (f1 f2 : List (Row α) → Option (Row α)),
      (∀ g ∈ gs, f1 g = f2 g) → gs.filterMap f1 = gs.filterMap f2 := by
    intro gs f1 f2 h
    induction gs with
    | nil => rfl
    | cons g rest ih =>
      simp only [List.filterMap_cons, h g (by simp)]
      cases f2 g <;> simp [ih (fun x hx => h x (by simp [hx]))]
  apply hCongr
  intro grp hgrp
  cases grp with
  | nil => rfl
  | cons r0 rest =>
    have hPwGrp := hGroupPw (db streamTbl).length (db streamTbl) (Nat.le_refl _) hOrdered (r0 :: rest) hgrp
    rw [List.pairwise_cons] at hPwGrp
    have hr0Mem : r0 ∈ db streamTbl := groupBy_mem_subset _ _ _ hgrp r0 (by simp)
    obtain ⟨t0, ht0⟩ := hNonNull r0 hr0Mem
    have hallRest : ∀ r ∈ rest, ∃ t, tsOf (r timeCol) = some t :=
      fun r hr => hNonNull r (groupBy_mem_subset _ _ _ hgrp r (by simp [hr]))
    have hgeRest : ∀ r ∈ rest, ∀ t, tsOf (r timeCol) = some t → t0 ≤ t :=
      fun r hr t ht => hPwGrp.1 r hr t0 t ht0 ht
    simp only [List.foldl_cons, ht0]
    exact (foldl_keepLast_eq_getLast_of_sorted tsOf timeCol rest t0 r0 hallRest hPwGrp.2 hgeRest).symm

end CypherLean.Materialize
