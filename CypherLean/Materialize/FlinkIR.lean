import CypherLean.Sql

/-!
# Flink SQL IR, Event-Time Tracking, and Watermark-Gated Streaming Semantics

This module models the Flink SQL half of a partially-materialized query plan.
A query plan (`Sql.Select`) is split into:

1. A continuous Flink SQL pipeline (`FlinkPlan`) that reads streaming / versioned
   tables, tracks Flink `ROWTIME` attributes and changelog modes (`appendOnly` vs
   `upsert` vs `retract`), and writes materialized rows (potentially enriched with
   extra primary-key, join-key, and event-time columns) into a PostgreSQL sink table.
2. A residual PostgreSQL `Sql.Select` that reads the materialized table alongside
   any unmaterialized PostgreSQL tables (avoiding unbounded stream-to-stream joins,
   recursive CTEs, and streaming `ORDER BY` / `OFFSET` / `LIMIT`).

Key Flink SQL invariants enforced statically by `FlinkPlan.inferMeta`:
- **No unbounded stream-to-stream joins**: `FlinkPlan` only supports event-time
  temporal joins (`FOR SYSTEM_TIME AS OF`), where the probe side has a `ROWTIME`
  attribute and the build side is a `versionedTable` joined on its complete
  `PRIMARY KEY`.
- **Event-time tracking**: `filter` preserves `ROWTIME`; `project` preserves
  `ROWTIME` only when the time column is projected unmodified; `temporalJoin`
  preserves the probe side's `ROWTIME`; `tumbleAgg` produces `window_time`
  (`window_end - 1ms`); unwindowed `upsertAgg` drops `ROWTIME`.
- **Sink PK discipline**: updating/upsert sinks require a non-empty `PRIMARY KEY`.
- **Watermark-gated emission**: `tumbleAgg` only emits a window `[ws, we)` once
  the watermark reaches `we` (`we ≤ w`), capturing eventual (over-time) rather
  than instantaneous equivalence.
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-- Flink SQL changelog mode of a dynamic table. -/
inductive ChangelogMode where
  /-- Insert-only (`+I`) stream. -/
  | appendOnly
  /-- Updating (`+I`, `-U`, `+U`, `-D`) dynamic table with a known non-empty upsert key. -/
  | upsert (pk : List String)
  /-- Updating dynamic table without a declared primary key (cannot directly target a JDBC upsert sink). -/
  | retract
  deriving Repr, DecidableEq

/-- Event-time attribute tracked through Flink SQL operators. -/
inductive EventTimeAttr where
  /-- No `ROWTIME` attribute (e.g. after unwindowed `GROUP BY` or expression transform on time). -/
  | absent
  /-- Column `col` carries a Flink `ROWTIME` time attribute with watermarks. -/
  | rowtime (col : String)
  /-- Output of a Windowing TVF (`TABLE(TUMBLE(...))`) or window aggregation:
  `timeCol` (`window_time`) is a `ROWTIME` attribute equal to `window_end - 1ms`. -/
  | windowTime (startCol endCol timeCol : String) (sizeMs : Nat)
  deriving Repr, DecidableEq

/-- Active `ROWTIME` column name if an event-time attribute is present. -/
def EventTimeAttr.timeCol? : EventTimeAttr → Option String
  | .absent => none
  | .rowtime c => some c
  | .windowTime _ _ tc _ => some tc

/-- Algebraic partial aggregates computable inside Flink (for tumble-window or upsert materialization). -/
inductive PartialAgg where
  | countStar
  | count (arg : Sql.Expr)
  | countDistinct (arg : Sql.Expr)
  | sum (arg : Sql.Expr)
  | min (arg : Sql.Expr)
  | max (arg : Sql.Expr)
  | jsonbObjAgg (fields : List (String × Sql.Expr)) (orderBy : List (Sql.Expr × GraphIR.SortDir) := [])
  /-- Collects child rows into a typed PostgreSQL composite-type array (`udt[]`) / Flink `ARRAY<ROW<...>>`,
  avoiding JSONB key repetition and parsing overhead. -/
  | rowArrayAgg (typeName : String) (fields : List (String × Ty × Sql.Expr)) (orderBy : List (Sql.Expr × GraphIR.SortDir) := [])
  /-- Collects non-null child column values into a Flink `ARRAY_AGG(expr)` (PostgreSQL `ARRAY_AGG(expr)`)
  so correlated `IN`/`NOT IN`/`EXISTS` child checks become single-row array membership checks. -/
  | arrayAgg (expr : Sql.Expr)
  /-- Conditional / filtered aggregate (`<agg> FILTER (WHERE <pred>)`, e.g. `COUNT(*) FILTER (WHERE price < 10000)`). -/
  | filtered (inner : PartialAgg) (pred : Sql.Expr)

/-- Windowing TVF specification supported by Flink SQL:
- `tumble sizeMs`: non-overlapping fixed windows `[ws, ws + sizeMs)`
- `hop slideMs sizeMs`: sliding windows advancing by `slideMs` (`sizeMs % slideMs == 0`)
- `cumulate stepMs sizeMs`: expanding windows within each `sizeMs` epoch (`sizeMs % stepMs == 0`). -/
inductive WindowSpec where
  | tumble (sizeMs : Nat)
  | hop (slideMs sizeMs : Nat)
  | cumulate (stepMs sizeMs : Nat)
  deriving Repr, DecidableEq

def WindowSpec.sizeMs : WindowSpec → Nat
  | .tumble sz => sz
  | .hop _ sz => sz
  | .cumulate _ sz => sz

def WindowSpec.isValid : WindowSpec → Bool
  | .tumble sz => sz > 0
  | .hop slide sz => slide > 0 && sz > 0 && sz % slide == 0
  | .cumulate step sz => step > 0 && sz > 0 && sz % step == 0

/-- Flink SQL continuous query IR.
Models Flink's streaming operators with exact `ROWTIME` and `ChangelogMode` rules:
- `dedup`: turns an append-only stream into a **versioned view** (`ROW_NUMBER() ... = 1`)
- `temporalJoin` / `temporalJoinView`: event-time temporal joins (`FOR SYSTEM_TIME AS OF`)
- `intervalJoin`: bounded event-time stream-to-stream join (preserves `ROWTIME` & `appendOnly`)
- `streamJoin`: regular stream-to-stream join (drops `ROWTIME`; `LEFT`/updating yields `upsert`/`retract`)
- `tumbleAgg` / `windowAgg`: `TUMBLE`, `HOP`, and `CUMULATE` Windowing TVFs
- `upsertAgg`: unwindowed continuous `GROUP BY` (upsert mode)
- `topN`: continuous Top-N (`ROW_NUMBER() OVER (PARTITION BY ... ORDER BY ...) <= k`, upsert mode). -/
inductive FlinkPlan where
  /-- Scan a streaming source table (`appendStream` or `versionedTable`). -/
  | scan (table : String)
  /-- Row-level filter (preserves `ROWTIME`, `ChangelogMode`, and `primaryKey`). -/
  | filter (pred : Sql.Expr) (input : FlinkPlan)
  /-- Projection `(expr, outColName)` over the input row (at level 0, pos 0).
  Preserves `ROWTIME` iff the active time column is passed through unmodified. -/
  | project (items : List (Sql.Expr × String)) (input : FlinkPlan)
  /-- Flink Deduplication / Versioned View:
  `SELECT ... FROM (SELECT *, ROW_NUMBER() OVER (PARTITION BY <pk> ORDER BY <timeCol> [DESC|ASC]) AS __rn FROM <input>) WHERE __rn = 1`.
  Converts an append-only stream into a PK-keyed versioned view while **preserving `ROWTIME`**,
  making it eligible as the build side of `temporalJoinView` (`FOR SYSTEM_TIME AS OF`)! -/
  | dedup
      (input : FlinkPlan)
      (partitionKeys : List String)
      (timeCol : String)
      (keepLast : Bool := true)
  /-- Event-time temporal join against a base `versionedTable`:
  `probe [LEFT] JOIN buildTable FOR SYSTEM_TIME AS OF probe.<probeTimeCol> ON ...`. -/
  | temporalJoin
      (isLeft : Bool)
      (probe : FlinkPlan)
      (buildTable : String)
      (probeTimeCol : String)
      (probeKeys : List Sql.Expr)
      (buildKeys : List String)
      (extraOn : List Sql.Expr)
      (probeOut : List (String × String))
      (buildOut : List (String × String))
  /-- Event-time temporal join against a **versioned view** (e.g. `dedup` over an append-only stream!):
  `probe [LEFT] JOIN <buildView> FOR SYSTEM_TIME AS OF probe.<probeTimeCol> ON ...`. -/
  | temporalJoinView
      (isLeft : Bool)
      (probe : FlinkPlan)
      (build : FlinkPlan)
      (probeTimeCol : String)
      (probeKeys : List Sql.Expr)
      (buildKeys : List String)
      (extraOn : List Sql.Expr)
      (probeOut : List (String × String))
      (buildOut : List (String × String))
  /-- Event-time Interval Join (bounded-state stream-to-stream join):
  `left [LEFT] JOIN right ON <keys> AND r.<rightTimeCol> BETWEEN l.<leftTimeCol> + <lowerMs> AND l.<leftTimeCol> + <upperMs>`.
  Preserves `appendOnly` and `ROWTIME`! -/
  | intervalJoin
      (isLeft : Bool)
      (left : FlinkPlan)
      (right : FlinkPlan)
      (leftTimeCol : String)
      (rightTimeCol : String)
      (lowerMs : Int)
      (upperMs : Int)
      (leftKeys : List Sql.Expr)
      (rightKeys : List Sql.Expr)
      (extraOn : List Sql.Expr)
      (leftOut : List (String × String))
      (rightOut : List (String × String))
  /-- Regular stream-to-stream join (`INNER` or `LEFT`):
  drops `ROWTIME`; `INNER` of two `appendOnly` streams is `appendOnly`, while `LEFT` or
  updating inputs yield `upsert (leftPk ++ rightPk)` (or `retract`). -/
  | streamJoin
      (isLeft : Bool)
      (left : FlinkPlan)
      (right : FlinkPlan)
      (onPreds : List Sql.Expr)
      (leftOut : List (String × String))
      (rightOut : List (String × String))
  /-- Tumbling window TVF pre-aggregation (`TABLE(TUMBLE(...))`). -/
  | tumbleAgg
      (input : FlinkPlan)
      (timeCol : String)
      (windowSizeMs : Nat)
      (groupKeys : List (Sql.Expr × String))
      (aggs : List (PartialAgg × String))
  /-- Generalized Windowing TVF (`TUMBLE`, `HOP`, or `CUMULATE`). -/
  | windowAgg
      (input : FlinkPlan)
      (timeCol : String)
      (spec : WindowSpec)
      (groupKeys : List (Sql.Expr × String))
      (aggs : List (PartialAgg × String))
  /-- Unwindowed continuous `GROUP BY` (upsert mode; drops `ROWTIME`). -/
  | upsertAgg
      (input : FlinkPlan)
      (groupKeys : List (Sql.Expr × String))
      (aggs : List (PartialAgg × String))
  /-- Continuous Top-N:
  `SELECT ... FROM (SELECT *, ROW_NUMBER() OVER (PARTITION BY <partitionKeys> ORDER BY <orderBy>) AS __rn FROM <input>) WHERE __rn <= <limit>`.
  Outputs `upsert (partitionKeys ++ ["__rn"])` and drops `ROWTIME`. -/
  | topN
      (input : FlinkPlan)
      (partitionKeys : List String)
      (orderBy : List (String × GraphIR.SortDir))
      (limit : Nat)

/-- Static metadata inferred for a `FlinkPlan`. -/
structure StreamPlanMeta where
  columns : List String
  changelog : ChangelogMode
  eventTime : EventTimeAttr
  primaryKey : List String
  deriving Repr, DecidableEq

/-- Specification of the materialized PostgreSQL table written by Flink. -/
structure SinkSpec where
  tableName : String
  /-- `(columnName, columnType, nullable)` for the materialized table. -/
  columns : List Column
  /-- Primary key columns for `PRIMARY KEY (...) NOT ENFORCED` (Flink) and `PRIMARY KEY (...)` (Postgres). -/
  primaryKey : List String
  /-- Event-time column carried into the materialized table, if any. -/
  eventTimeCol : Option String
  changelog : ChangelogMode
  /-- PostgreSQL composite UDT definitions `(typeName, [(fieldName, fieldTy)])` required by this sink. -/
  udtTypes : List (String × List (String × Ty)) := []
  /-- When `compressBlobs` packs read-only columns into `__blob BYTEA`, records the packed field schema
  for `clientResiduals` decoding. -/
  blobFields : List (String × Ty) := []
  /-- Additional PostgreSQL covering B-tree indexes `(idxName, keyCols, includeCols)` enabling
  order-preserving Index-Only Scans (`Heap Fetches: 0`, zero Sort). -/
  coveringIndexes : List (String × List String × List String) := []
  deriving Repr

/-- A partially-materialized query plan:
- `flink`: optional Flink continuous query + Postgres sink specification
- `postgres`: residual PostgreSQL `Sql.Select` reading from the sink table (and any unmaterialized tables). -/
structure SplitPlan where
  flink : Option (FlinkPlan × SinkSpec)
  postgres : Sql.Select

/-! ## Table metadata helpers -/

def findTable (m : Mapping) (name : String) : Option Table :=
  m.tables.find? (·.name == name)

def tableStreamMeta (m : Mapping) (name : String) : StreamMeta :=
  match findTable m name with
  | some t => t.stream.getD {}
  | none => {}

def isAppendStream (m : Mapping) (name : String) : Bool :=
  (tableStreamMeta m name).kind == .appendStream

def isVersionedTable (m : Mapping) (name : String) : Bool :=
  let sm := tableStreamMeta m name
  sm.kind == .versionedTable && !sm.primaryKey.isEmpty && sm.watermark.isSome

/-! ## Static Flink event-time, changelog, and PK inference -/

/-- Check if a projected item list passes a column `srcCol` through unmodified,
returning its output alias. -/
def projectedPassThrough (items : List (Sql.Expr × String)) (srcCol : String) : Option String :=
  items.findSome? fun (e, outName) =>
    match e with
    | .col 0 0 c => if c == srcCol then some outName else none
    | _ => none

/-- Check if all key columns `pk` are projected through unmodified, returning their new names. -/
def projectedKey (items : List (Sql.Expr × String)) (pk : List String) : Option (List String) :=
  if pk.isEmpty then none
  else pk.mapM (projectedPassThrough items)

/-- Whether the equality predicates bind every primary-key column on a join input. -/
def joinBindsKey (preds : List Sql.Expr) (side : Nat) (key : List String) : Bool :=
  let cols := preds.flatMap fun e => match e with
    | .cmp .eq (.col 0 0 l) (.col 0 1 r) | .cmp .eq (.col 0 1 r) (.col 0 0 l) =>
      [if side == 0 then l else r]
    | _ => []
  !key.isEmpty && key.all cols.contains

/-- Infer and validate columns, changelog, event time and primary key for a Flink plan. -/
def FlinkPlan.inferMeta (m : Mapping) : FlinkPlan → Except String StreamPlanMeta
  | .scan table => do
    let some tbl := findTable m table
      | throw s!"unknown table '{table}' in Flink scan"
    let sm := tbl.stream.getD {}
    match sm.kind with
    | .static => throw s!"table '{table}' is static (PostgreSQL-only) and cannot be scanned by Flink"
    | .appendStream =>
      let et := match sm.watermark with
        | some wm => .rowtime wm.column
        | none => .absent
      pure {
        columns := tbl.columns.map (·.name)
        changelog := .appendOnly
        eventTime := et
        primaryKey := sm.primaryKey
      }
    | .versionedTable =>
      if sm.primaryKey.isEmpty then
        throw s!"versioned table '{table}' must declare a non-empty primaryKey"
      let et := match sm.watermark with
        | some wm => .rowtime wm.column
        | none => .absent
      pure {
        columns := tbl.columns.map (·.name)
        changelog := .upsert sm.primaryKey
        eventTime := et
        primaryKey := sm.primaryKey
      }
  | .filter _ input =>
    -- Filter preserves columns, changelog mode, event-time attribute, and primary key.
    input.inferMeta m
  | .project items input => do
    let meta ← input.inferMeta m
    let newEt : EventTimeAttr :=
      match meta.eventTime with
      | .absent => .absent
      | .rowtime c =>
        match projectedPassThrough items c with
        | some c' => .rowtime c'
        | none => .absent
      | .windowTime s e t sz =>
        match projectedPassThrough items t with
        | some t' =>
          let s' := (projectedPassThrough items s).getD s
          let e' := (projectedPassThrough items e).getD e
          .windowTime s' e' t' sz
        | none => .absent
    let newPk := (projectedKey items meta.primaryKey).getD []
    let newChangelog :=
      match meta.changelog with
      | .appendOnly => .appendOnly
      | .upsert pk =>
        match projectedKey items pk with
        | some pk' => .upsert pk'
        | none => .retract
      | .retract => .retract
    pure {
      columns := items.map (·.2)
      changelog := newChangelog
      eventTime := newEt
      primaryKey := newPk
    }
  | .temporalJoin _ probe buildTable probeTimeCol probeKeys buildKeys _ probeOut buildOut => do
    let pMeta ← probe.inferMeta m
    let some activeRt := pMeta.eventTime.timeCol?
      | throw "temporal join requires the probe side to have a ROWTIME event-time attribute"
    if activeRt != probeTimeCol then
      throw s!"temporal join probe time column '{probeTimeCol}' does not match active ROWTIME '{activeRt}'"
    let some bTbl := findTable m buildTable
      | throw s!"unknown build table '{buildTable}' in temporal join"
    let bSm := bTbl.stream.getD {}
    if bSm.kind != .versionedTable then
      throw s!"temporal join build table '{buildTable}' must be a versionedTable (avoiding stream-to-stream join)"
    if bSm.primaryKey.isEmpty then
      throw s!"temporal join build table '{buildTable}' must declare a PRIMARY KEY"
    if bSm.watermark.isNone then
      throw s!"temporal join build table '{buildTable}' must declare a WATERMARK for event-time temporal join"
    if buildKeys != bSm.primaryKey || probeKeys.length != buildKeys.length then
      throw s!"temporal join must equate the complete PRIMARY KEY of '{buildTable}'"
    let outEt : EventTimeAttr :=
      match probeOut.find? (·.1 == probeTimeCol) with
      | some (_, outRt) => .rowtime outRt
      | none => .absent
    let outPk : List String :=
      if pMeta.primaryKey.isEmpty then []
      else
        match pMeta.primaryKey.mapM (fun k => (probeOut.find? (·.1 == k)).map (·.2)) with
        | some pk' => pk'
        | none => []
    pure {
      columns := probeOut.map (·.2) ++ buildOut.map (·.2)
      changelog := pMeta.changelog
      eventTime := outEt
      primaryKey := outPk
    }
  | .tumbleAgg input timeCol windowSizeMs groupKeys aggs => do
    if windowSizeMs == 0 then
      throw "TUMBLE window size must be > 0 ms"
    let iMeta ← input.inferMeta m
    if iMeta.changelog != .appendOnly then
      throw "TUMBLE window TVF requires an append-only input stream"
    let some activeRt := iMeta.eventTime.timeCol?
      | throw "TUMBLE window TVF requires an active ROWTIME attribute"
    if activeRt != timeCol then
      throw s!"TUMBLE DESCRIPTOR('{timeCol}') does not match active ROWTIME '{activeRt}'"
    let keyNames := groupKeys.map (·.2)
    let aggNames := aggs.map (·.2)
    pure {
      columns := ["window_start", "window_end", "window_time"] ++ keyNames ++ aggNames
      changelog := .appendOnly
      eventTime := .windowTime "window_start" "window_end" "window_time" windowSizeMs
      primaryKey := ["window_start", "window_end"] ++ keyNames
    }
  | .upsertAgg input groupKeys aggs => do
    let _ ← input.inferMeta m
    let keyNames := groupKeys.map (·.2)
    let aggNames := aggs.map (·.2)
    let (pkCols, outCols) :=
      if keyNames.isEmpty then
        (["__pk"], ["__pk"] ++ aggNames)
      else
        (keyNames, keyNames ++ aggNames)
    pure {
      columns := outCols
      changelog := .upsert pkCols
      eventTime := .absent
      primaryKey := pkCols
    }
  | .dedup input partitionKeys timeCol keepLast => do
    if partitionKeys.isEmpty then
      throw "Flink deduplication requires non-empty PARTITION BY keys"
    let iMeta ← input.inferMeta m
    if iMeta.changelog != .appendOnly then
      throw "Flink deduplication requires an append-only input stream"
    let some activeRt := iMeta.eventTime.timeCol?
      | throw "Flink event-time deduplication requires an active ROWTIME attribute"
    if activeRt != timeCol then
      throw s!"dedup ORDER BY '{timeCol}' does not match active ROWTIME '{activeRt}'"
    pure {
      columns := iMeta.columns
      changelog := if keepLast then .upsert partitionKeys else .appendOnly
      eventTime := .rowtime timeCol
      primaryKey := partitionKeys
    }
  | .temporalJoinView _ probe build probeTimeCol probeKeys buildKeys _ probeOut buildOut => do
    let pMeta ← probe.inferMeta m
    let some activeRt := pMeta.eventTime.timeCol?
      | throw "temporal join requires the probe side to have a ROWTIME event-time attribute"
    if activeRt != probeTimeCol then
      throw s!"temporal join probe time column '{probeTimeCol}' does not match active ROWTIME '{activeRt}'"
    let bMeta ← build.inferMeta m
    if bMeta.primaryKey.isEmpty then
      throw "temporal join versioned view must have a non-empty PRIMARY KEY (e.g. from dedup)"
    if bMeta.eventTime.timeCol?.isNone then
      throw "temporal join versioned view must preserve a ROWTIME event-time attribute"
    if buildKeys != bMeta.primaryKey || probeKeys.length != buildKeys.length then
      throw "temporal join must equate the complete PRIMARY KEY of the versioned view"
    let outEt : EventTimeAttr :=
      match probeOut.find? (·.1 == probeTimeCol) with
      | some (_, outRt) => .rowtime outRt
      | none => .absent
    let outPk : List String :=
      if pMeta.primaryKey.isEmpty then []
      else
        match pMeta.primaryKey.mapM (fun k => (probeOut.find? (·.1 == k)).map (·.2)) with
        | some pk' => pk'
        | none => []
    pure {
      columns := probeOut.map (·.2) ++ buildOut.map (·.2)
      changelog := pMeta.changelog
      eventTime := outEt
      primaryKey := outPk
    }
  | .intervalJoin _ left right leftTimeCol rightTimeCol lowerMs upperMs leftKeys rightKeys _ leftOut rightOut => do
    if lowerMs > upperMs then
      throw "interval join requires lowerMs ≤ upperMs"
    if leftKeys.length != rightKeys.length then
      throw "interval join key lists must have equal length"
    let lMeta ← left.inferMeta m
    let rMeta ← right.inferMeta m
    if lMeta.changelog != .appendOnly || rMeta.changelog != .appendOnly then
      throw "interval join requires both inputs to be append-only streams"
    let some lRt := lMeta.eventTime.timeCol?
      | throw "interval join requires left stream to have an active ROWTIME"
    let some rRt := rMeta.eventTime.timeCol?
      | throw "interval join requires right stream to have an active ROWTIME"
    if lRt != leftTimeCol || rRt != rightTimeCol then
      throw "interval join time columns must match active ROWTIME attributes"
    let outEt : EventTimeAttr :=
      match leftOut.find? (·.1 == leftTimeCol) with
      | some (_, outRt) => .rowtime outRt
      | none =>
        match rightOut.find? (·.1 == rightTimeCol) with
        | some (_, outRt) => .rowtime outRt
        | none => .absent
    let lPk := lMeta.primaryKey.filterMap fun k => (leftOut.find? (·.1 == k)).map (·.2)
    let rPk := rMeta.primaryKey.filterMap fun k => (rightOut.find? (·.1 == k)).map (·.2)
    let outPk :=
      if !lMeta.primaryKey.isEmpty && lPk.length == lMeta.primaryKey.length &&
         !rMeta.primaryKey.isEmpty && rPk.length == rMeta.primaryKey.length then
        lPk ++ rPk
      else []
    pure {
      columns := leftOut.map (·.2) ++ rightOut.map (·.2)
      changelog := .appendOnly
      eventTime := outEt
      primaryKey := outPk
    }
  | .streamJoin isLeft left right onPreds leftOut rightOut => do
    let lMeta ← left.inferMeta m
    let rMeta ← right.inferMeta m
    let lPk := lMeta.primaryKey.filterMap fun k => (leftOut.find? (·.1 == k)).map (·.2)
    let rPk := rMeta.primaryKey.filterMap fun k => (rightOut.find? (·.1 == k)).map (·.2)
    let hasLeftPk := !lMeta.primaryKey.isEmpty && lPk.length == lMeta.primaryKey.length
    let hasCompositePk := hasLeftPk && !rMeta.primaryKey.isEmpty && rPk.length == rMeta.primaryKey.length
    -- Right columns equated to left columns: when they cover the right side's key, each left
    -- row matches at most one right row and the left key stays a key (lookups, semi-/anti-
    -- joins against a deduplicated side, LEFT JOIN of a per-key aggregate).
    let rightUnique := joinBindsKey onPreds 1 rMeta.primaryKey
    -- Otherwise a left row may match many right rows: only an inner join has a key (both keys);
    -- a LEFT JOIN's right key is nullable, so it has none.
    let outPk :=
      if rightUnique then (if hasLeftPk then lPk else [])
      else if !isLeft && hasCompositePk then lPk ++ rPk
      else []
    let outChangelog : ChangelogMode :=
      if !isLeft && lMeta.changelog == .appendOnly && rMeta.changelog == .appendOnly then
        .appendOnly
      else if !outPk.isEmpty then
        .upsert outPk
      else
        .retract
    pure {
      columns := leftOut.map (·.2) ++ rightOut.map (·.2)
      changelog := outChangelog
      eventTime := .absent
      primaryKey := outPk
    }
  | .windowAgg input timeCol spec groupKeys aggs => do
    if !spec.isValid then
      throw "invalid WindowSpec (requires positive sizes and sizeMs % slide/step == 0)"
    let iMeta ← input.inferMeta m
    if iMeta.changelog != .appendOnly then
      throw "Windowing TVF requires an append-only input stream"
    let some activeRt := iMeta.eventTime.timeCol?
      | throw "Windowing TVF requires an active ROWTIME attribute"
    if activeRt != timeCol then
      throw s!"Windowing TVF DESCRIPTOR('{timeCol}') does not match active ROWTIME '{activeRt}'"
    let keyNames := groupKeys.map (·.2)
    let aggNames := aggs.map (·.2)
    pure {
      columns := ["window_start", "window_end", "window_time"] ++ keyNames ++ aggNames
      changelog := .appendOnly
      eventTime := .windowTime "window_start" "window_end" "window_time" spec.sizeMs
      primaryKey := ["window_start", "window_end"] ++ keyNames
    }
  | .topN input partitionKeys orderBy limit => do
    if limit == 0 then
      throw "Flink Top-N requires limit > 0"
    if orderBy.isEmpty then
      throw "Flink Top-N requires non-empty ORDER BY"
    let iMeta ← input.inferMeta m
    let pkCols := partitionKeys ++ ["__rn"]
    pure {
      columns := iMeta.columns ++ ["__rn"]
      changelog := .upsert pkCols
      eventTime := .absent
      primaryKey := pkCols
    }

/-- Check whether a sink specification is valid for Flink JDBC/Postgres:
updating (`upsert`/`retract`) plans MUST have a non-empty primary key. -/
def SinkSpec.isValid (s : SinkSpec) : Bool :=
  match s.changelog with
  | .appendOnly => true
  | .upsert pk => !pk.isEmpty && s.primaryKey == pk
  | .retract => !s.primaryKey.isEmpty

/-- Static Flink RocksDB state-complexity profile for a compiled `FlinkPlan`. -/
structure StateProfile where
  /-- State complexity class (e.g. `O(W)_window_bounded`, `O(K)_append_topN`, `O(G)_upsert_agg`,
  `O(N)_retract_topN`, `O(N)_stream_join`). -/
  stateClass : String
  /-- `true` iff RocksDB state is inherently bounded without requiring a lossy state TTL. -/
  bounded : Bool
  /-- Number of regular `streamJoin` operators in the plan (each holds both sides in RocksDB). -/
  streamJoinCount : Nat
  /-- Whether the plan contains a `COUNT(DISTINCT ...)` aggregate (maintains a per-group MapView). -/
  hasCountDistinct : Bool
  /-- Operator-level state guidance / warning. -/
  note : String
  deriving Repr, DecidableEq

/-- Count regular `streamJoin` nodes inside a `FlinkPlan`. -/
def FlinkPlan.streamJoinCount : FlinkPlan → Nat
  | .scan _ => 0
  | .filter _ i | .project _ i | .dedup i _ _ _ | .tumbleAgg i _ _ _ _
  | .windowAgg i _ _ _ _ | .upsertAgg i _ _ | .topN i _ _ _ => i.streamJoinCount
  | .temporalJoin _ p _ _ _ _ _ _ _ => p.streamJoinCount
  | .temporalJoinView _ p b _ _ _ _ _ _ => p.streamJoinCount + b.streamJoinCount
  | .intervalJoin _ l r _ _ _ _ _ _ _ _ _ => l.streamJoinCount + r.streamJoinCount
  | .streamJoin _ l r _ _ _ => 1 + l.streamJoinCount + r.streamJoinCount

/-- Source tables whose rows a plan's output carries one-for-one: the rows a regular join
stores when this plan is one of its sides. Temporal-join builds decorate rows without adding
any; aggregates and keep-last dedups hold one row per key, not per source row. -/
def FlinkPlan.rowSources : FlinkPlan → List String
  | .scan t => [t]
  | .filter _ i | .project _ i | .topN i _ _ _ => i.rowSources
  | .dedup _ _ _ _ | .tumbleAgg _ _ _ _ _ | .windowAgg _ _ _ _ _ | .upsertAgg _ _ _ => []
  | .temporalJoin _ p _ _ _ _ _ _ _ | .temporalJoinView _ p _ _ _ _ _ _ _ => p.rowSources
  | .intervalJoin _ l r _ _ _ _ _ _ _ _ _ | .streamJoin _ l r _ _ _ => l.rowSources ++ r.rowSources

/-- State bound of one regular-join side: `none` when the side carries an event table's rows
with no declared retention (its state would grow with history: not allowed); otherwise
`some ttl`, where `ttl` is the side's `STATE_TTL` (the longest retention of the event tables it
carries; `none` when it carries only state tables, whose rows are kept for as long as they live). -/
def joinSideTtl (m : Mapping) (side : FlinkPlan) : Option (Option Nat) :=
  side.rowSources.foldl (fun acc t =>
    match acc with
    | none => none
    | some ttl =>
      let sm := tableStreamMeta m t
      if !sm.isEventTable then some ttl
      else match sm.retentionMs with
        | none => none
        | some r => some (some (max r (ttl.getD 0)))) (some none)

/-- The `STATE_TTL` hint of a regular join between `l` and `r` (aliases `l` / `r`), if any side
needs one. -/
def stateTtlHint (m : Mapping) (l r : FlinkPlan) : String :=
  let side (alias : String) (p : FlinkPlan) : List String :=
    match joinSideTtl m p with
    | some (some ms) => [s!"'{alias}'='{ms} ms'"]
    | _ => []
  match side "l" l ++ side "r" r with
  | [] => ""
  | opts => s!"/*+ STATE_TTL({String.intercalate ", " opts}) */ "

/-- Whether a `FlinkPlan` contains a bounded event-time `intervalJoin`. -/
def FlinkPlan.hasIntervalJoin : FlinkPlan → Bool
  | .scan _ => false
  | .filter _ i | .project _ i | .dedup i _ _ _ | .tumbleAgg i _ _ _ _
  | .windowAgg i _ _ _ _ | .upsertAgg i _ _ | .topN i _ _ _ => i.hasIntervalJoin
  | .temporalJoin _ p _ _ _ _ _ _ _ => p.hasIntervalJoin
  | .temporalJoinView _ p b _ _ _ _ _ _ => p.hasIntervalJoin || b.hasIntervalJoin
  | .intervalJoin _ _ _ _ _ _ _ _ _ _ _ _ => true
  | .streamJoin _ l r _ _ _ => l.hasIntervalJoin || r.hasIntervalJoin

/-- Count event-time temporal joins (`FOR SYSTEM_TIME AS OF`) inside a `FlinkPlan`. -/
def FlinkPlan.temporalJoinCount : FlinkPlan → Nat
  | .scan _ => 0
  | .filter _ i | .project _ i | .dedup i _ _ _ | .tumbleAgg i _ _ _ _
  | .windowAgg i _ _ _ _ | .upsertAgg i _ _ | .topN i _ _ _ => i.temporalJoinCount
  | .temporalJoin _ p _ _ _ _ _ _ _ => 1 + p.temporalJoinCount
  | .temporalJoinView _ p b _ _ _ _ _ _ => 1 + p.temporalJoinCount + b.temporalJoinCount
  | .intervalJoin _ l r _ _ _ _ _ _ _ _ _ => l.temporalJoinCount + r.temporalJoinCount
  | .streamJoin _ l r _ _ _ => l.temporalJoinCount + r.temporalJoinCount

/-- Check whether a `PartialAgg` is (or wraps) `COUNT(DISTINCT ...)`. -/
def PartialAgg.isCountDistinct : PartialAgg → Bool
  | .countDistinct _ => true
  | .filtered inner _ => inner.isCountDistinct
  | _ => false

/-- Check whether a `FlinkPlan` contains any `COUNT(DISTINCT ...)` partial aggregate. -/
def FlinkPlan.hasCountDistinct : FlinkPlan → Bool
  | .scan _ => false
  | .filter _ i | .project _ i | .dedup i _ _ _ | .topN i _ _ _ => i.hasCountDistinct
  | .temporalJoin _ p _ _ _ _ _ _ _ => p.hasCountDistinct
  | .temporalJoinView _ p b _ _ _ _ _ _ => p.hasCountDistinct || b.hasCountDistinct
  | .intervalJoin _ l r _ _ _ _ _ _ _ _ _ => l.hasCountDistinct || r.hasCountDistinct
  | .streamJoin _ l r _ _ _ => l.hasCountDistinct || r.hasCountDistinct
  | .tumbleAgg i _ _ _ ag | .windowAgg i _ _ _ ag | .upsertAgg i _ ag =>
    i.hasCountDistinct || ag.any fun (a, _) => a.isCountDistinct

/-- Tables whose rows the plan's regular joins keep in state (with repeats). -/
def FlinkPlan.joinStateTables : FlinkPlan → List String
  | .scan _ => []
  | .filter _ i | .project _ i | .dedup i _ _ _ | .topN i _ _ _ | .tumbleAgg i _ _ _ _
  | .windowAgg i _ _ _ _ | .upsertAgg i _ _ => i.joinStateTables
  | .temporalJoin _ p _ _ _ _ _ _ _ => p.joinStateTables
  | .temporalJoinView _ p b _ _ _ _ _ _ => p.joinStateTables ++ b.joinStateTables
  | .intervalJoin _ l r _ _ _ _ _ _ _ _ _ => l.joinStateTables ++ r.joinStateTables
  | .streamJoin _ l r _ _ _ => l.rowSources ++ r.rowSources ++ l.joinStateTables ++ r.joinStateTables

/-- Estimated output rows for costing regular join inputs. Filters receive no reduction without
selectivity evidence. Unique equijoins bound fan-out, while other joins use a worst-case product
of the estimated input cardinalities. -/
def FlinkPlan.estimatedRows (m : Mapping) : FlinkPlan → Option Nat
  | .scan t => (tableStreamMeta m t).estimatedRows
  | .filter _ i | .project _ i | .dedup i _ _ _ | .topN i _ _ _ => i.estimatedRows m
  | .temporalJoin _ p _ _ _ _ _ _ _ | .temporalJoinView _ p _ _ _ _ _ _ _ =>
    p.estimatedRows m
  | .upsertAgg i keys _ =>
    if keys.isEmpty then some 1
    else do
      let rows ← i.estimatedRows m
      let groups := match i, keys with
        | .scan t, [(.col 0 0 c, _)] =>
          ((tableStreamMeta m t).distinctValues.lookup c).map (· + 1)
        | _, _ => none
      pure (min rows (groups.getD rows))
  | .tumbleAgg .. | .windowAgg .. => none
  | .intervalJoin isLeft l r _ _ _ _ _ _ _ _ _ => do
    let nl ← l.estimatedRows m
    let nr ← r.estimatedRows m
    pure (nl * if isLeft then max 1 nr else nr)
  | .streamJoin isLeft l r on _ _ => do
    let nl ← l.estimatedRows m
    let nr ← r.estimatedRows m
    let lKey := ((l.inferMeta m).toOption.map (·.primaryKey)).getD []
    let rKey := ((r.inferMeta m).toOption.map (·.primaryKey)).getD []
    if joinBindsKey on 1 rKey then pure (if !isLeft && joinBindsKey on 0 lKey then min nl nr else nl)
    else if joinBindsKey on 0 lKey then pure (if isLeft then nl + nr else nr)
    else pure (nl * if isLeft then max 1 nr else nr)

/-- Sum estimated rows held by regular joins, including intermediate inputs kept by another
join. Temporal joins and window operators have their own state and are outside this budget. -/
def FlinkPlan.regularJoinStateRows (m : Mapping) : FlinkPlan → Option Nat
  | .scan _ => some 0
  | .filter _ i | .project _ i | .dedup i _ _ _ | .topN i _ _ _ | .tumbleAgg i _ _ _ _
  | .windowAgg i _ _ _ _ | .upsertAgg i _ _ => i.regularJoinStateRows m
  | .temporalJoin _ p _ _ _ _ _ _ _ => p.regularJoinStateRows m
  | .temporalJoinView _ l r _ _ _ _ _ _ | .intervalJoin _ l r _ _ _ _ _ _ _ _ _ => do
    pure ((← l.regularJoinStateRows m) + (← r.regularJoinStateRows m))
  | .streamJoin _ l r _ _ _ => do
    pure ((← l.regularJoinStateRows m) + (← r.regularJoinStateRows m) +
      (← l.estimatedRows m) + (← r.estimatedRows m))

/-- With a positive budget, unknown regular join input sizes are ineligible. -/
def FlinkPlan.withinRegularJoinBudget (m : Mapping) (limit : Nat) (p : FlinkPlan) : Bool :=
  limit == 0 || p.joinStateTables.isEmpty ||
    ((p.regularJoinStateRows m).any (· ≤ limit) && (p.estimatedRows m).any (· ≤ limit))

/-- What a plan's regular joins keep, and whether that is bounded: state tables' live rows are,
event tables' rows only within a declared retention (`STATE_TTL`). -/
def FlinkPlan.joinStateSummary (m : Mapping) (p : FlinkPlan) : Bool × String :=
  let ts := p.joinStateTables.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) []
  let events := ts.filter fun t => (tableStreamMeta m t).isEventTable
  let states := ts.filter fun t => !(tableStreamMeta m t).isEventTable
  let unbounded := events.filter fun t => (tableStreamMeta m t).retentionMs.isNone
  let evStr := events.map fun t => match (tableStreamMeta m t).retentionMs with
    | some ms => s!"{t} (STATE_TTL {ms / 3600000} h)"
    | none => s!"{t} (UNBOUNDED)"
  let parts := (if states.isEmpty then [] else [s!"live rows of {String.intercalate ", " states}"]) ++
    (if events.isEmpty then [] else [s!"event rows of {String.intercalate ", " evStr}"])
  (unbounded.isEmpty, s!"regular join(s) keep {String.intercalate "; " parts}")

/-- Classify a `FlinkPlan`'s RocksDB state footprint and safety. -/
def FlinkPlan.stateProfile (m : Mapping) (p : FlinkPlan) : StateProfile :=
  let sj := p.streamJoinCount
  let cd := p.hasCountDistinct
  let meta? := (p.inferMeta m).toOption
  let isAppend : Bool := match meta? with | some mt => mt.changelog == .appendOnly | none => false
  match p with
  | .tumbleAgg _ _ _ _ _ | .windowAgg _ _ _ _ _ =>
    { stateClass := "O(W)_window_bounded", bounded := sj == 0, streamJoinCount := sj, hasCountDistinct := cd,
      note := if sj == 0 then "Watermark-evicted window state (bounded)" else s!"Windowed agg over {sj} streamJoin(s); set state.ttl" }
  | .topN input _ _ lim =>
    let inAppend : Bool := match (input.inferMeta m).toOption with | some mt => mt.changelog == .appendOnly | none => false
    if inAppend && sj == 0 then
      { stateClass := "O(K)_append_topN", bounded := true, streamJoinCount := 0, hasCountDistinct := cd,
        note := s!"AppendOnlyTopNFunction: holds at most {lim} rows/partition (bounded)" }
    else
      { stateClass := "O(N)_retract_topN", bounded := false, streamJoinCount := sj, hasCountDistinct := cd,
        note := s!"RetractableTopNFunction buffers all rows/partition ({sj} streamJoin(s)); use soft-delete appendStream + temporalJoin or set state.ttl" }
  | .upsertAgg _ _ _ =>
    if sj == 0 then
      { stateClass := "O(G)_upsert_agg", bounded := !cd, streamJoinCount := 0, hasCountDistinct := cd,
        note := if cd then "Bounded by group keys, but COUNT(DISTINCT) holds per-group MapView; enable mini-batch + distinct-agg.split" else "Bounded by distinct group key cardinality; enable mini-batch + TWO_PHASE" }
    else
      let (b, js) := p.joinStateSummary m
      { stateClass := "O(N)_join_O(G)_agg", bounded := b, streamJoinCount := sj, hasCountDistinct := cd,
        note := s!"Output is O(G); {sj} {js}" }
  | _ =>
    if sj > 0 then
      let (b, js) := p.joinStateSummary m
      { stateClass := "O(N)_stream_join", bounded := b, streamJoinCount := sj, hasCountDistinct := cd,
        note := s!"{sj} {js}" }
    else if p.temporalJoinCount > 0 then
      { stateClass := "O(D)_temporal", bounded := true, streamJoinCount := 0, hasCountDistinct := cd,
        note := s!"{p.temporalJoinCount} event-time temporal join(s): keep the build tables' latest versions below the watermark plus probe rows not yet past it (bounded)" }
    else if isAppend then
      { stateClass := "O(1)_stateless", bounded := true, streamJoinCount := 0, hasCountDistinct := cd,
        note := "Append-only stateless scan/filter/project" }
    else
      { stateClass := "O(1)_stateless", bounded := true, streamJoinCount := 0, hasCountDistinct := cd,
        note := "Stateless scan/filter/project" }

/-! ## Watermark-gated streaming operational semantics -/

/-- Tumbling window start `[ws, ws + sz)` for event timestamp `t` (Euclidean floor division). -/
def winStart (t : Int) (sz : Nat) : Int :=
  if sz == 0 then t else (t.ediv (Int.ofNat sz)) * Int.ofNat sz

/-- Tumbling window end `ws + sz`. -/
def winEnd (t : Int) (sz : Nat) : Int :=
  winStart t sz + Int.ofNat sz

/-- All `(window_start, window_end)` windows containing event timestamp `t` under `WindowSpec`. -/
def WindowSpec.windowsFor (t : Int) : WindowSpec → List (Int × Int)
  | .tumble sz =>
    if sz == 0 then [] else [(winStart t sz, winEnd t sz)]
  | .hop slide sz =>
    if slide == 0 || sz == 0 then []
    else
      let k := sz / slide
      let firstEnd := winStart t slide + Int.ofNat slide
      (List.range k).map fun i =>
        let we := firstEnd + Int.ofNat (i * slide)
        (we - Int.ofNat sz, we)
  | .cumulate step sz =>
    if step == 0 || sz == 0 then []
    else
      let ws := winStart t sz
      let k := sz / step
      (List.range k).filterMap fun i =>
        let we := ws + Int.ofNat ((i + 1) * step)
        if t < we then some (ws, we) else none

/-- Whether a window ending at `we` has closed under watermark `W`
(`none` models the final watermark `∞` / quiescent state). -/
def windowClosed (watermark : Option Int) (we : Int) : Bool :=
  match watermark with
  | none => true
  | some w => decide (we ≤ w)

/-- Evaluate a `PartialAgg` over a group of input rows. -/
def evalPartialAgg {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (rows : List (Row α)) : PartialAgg → Option α
  | .countStar => some (Scalar.ofNat rows.length)
  | .count e =>
    let vals := rows.filterMap fun r => Sql.evalExpr db [[r]] [] e
    some (Scalar.ofNat vals.length)
  | .countDistinct e =>
    let vals := (rows.filterMap fun r => Sql.evalExpr db [[r]] [] e).eraseDups
    some (Scalar.ofNat vals.length)
  | .sum e =>
    let vals := rows.filterMap fun r => Sql.evalExpr db [[r]] [] e
    if vals.isEmpty then none else some (Scalar.sum vals)
  | .min e =>
    let vals := rows.filterMap fun r => Sql.evalExpr db [[r]] [] e
    Scalar.min vals
  | .max e =>
    let vals := rows.filterMap fun r => Sql.evalExpr db [[r]] [] e
    Scalar.max vals
  | .jsonbObjAgg _ _ => none
  | .rowArrayAgg _ _ _ => none
  | .arrayAgg _ => none
  | .filtered inner pred =>
    evalPartialAgg db (rows.filter fun r => isTrue (Sql.evalExpr db [[r]] [] pred)) inner

/-- Construct a `Row α` from an association list of `(colName, value)`. -/
def rowOfPairs {α : Type} (pairs : List (String × Option α)) : Row α :=
  fun c => (pairs.find? (·.1 == c)).bind (·.2)

/-- For a versioned build table, select the latest version(s) for a given key
whose event timestamp is `≤ probeTs`. When `buildTimeCol` is `none` (or no
timestamps are extracted), falls back to matching by key directly. -/
def temporalLookup {α : Type} [Scalar α] [DecidableEq α]
    (buildRows : List (Row α))
    (buildKeys : List String)
    (pkVals : List (Option α))
    (buildTimeCol : Option String)
    (tsOf : Option α → Option Int)
    (probeTs : Option Int) : List (Row α) :=
  let keyMatched := buildRows.filter fun b => keyEq pkVals (buildKeys.map b)
  match buildTimeCol, probeTs with
  | some btc, some pt =>
    let eligible := keyMatched.filter fun b =>
      match tsOf (b btc) with
      | some bt => decide (bt ≤ pt)
      | none => false
    -- Keep the latest version with `bt ≤ pt` (last maximal timestamp).
    match eligible.foldl (fun best b =>
      match best, tsOf (b btc) with
      | none, some bt => some (bt, b)
      | some (bestT, _), some bt => if bestT ≤ bt then some (bt, b) else best
      | _, none => best) none with
    | some (_, b) => [b]
    | none => []
  | _, _ => keyMatched

/-- Shared row-level evaluator for event-time temporal joins (`temporalJoin` and `temporalJoinView`). -/
def evalTemporalJoinRows {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (tsOf : Option α → Option Int)
    (isLeft : Bool) (probeRows buildRows : List (Row α))
    (probeTimeCol : String) (buildTimeCol : Option String)
    (probeKeys : List Sql.Expr) (buildKeys : List String)
    (extraOn : List Sql.Expr) (probeOut buildOut : List (String × String)) : List (Row α) :=
  probeRows.flatMap fun p =>
    let pkVals := probeKeys.map fun e => Sql.evalExpr db [[p]] [] e
    let probeTs := tsOf (p probeTimeCol)
    let candidates := temporalLookup buildRows buildKeys pkVals buildTimeCol tsOf probeTs
    let matched := candidates.filter fun b => Sql.holdsAll db [[p, b]] extraOn
    if matched.isEmpty && isLeft then
      [rowOfPairs (probeOut.map (fun (src, dst) => (dst, p src)) ++
                   buildOut.map (fun (_, dst) => (dst, none)))]
    else
      matched.map fun b =>
        rowOfPairs (probeOut.map (fun (src, dst) => (dst, p src)) ++
                    buildOut.map (fun (src, dst) => (dst, b src)))

/-- Watermark-gated evaluation of a `FlinkPlan`.
- `m`: mapping (used to look up build-table event-time columns for temporal joins)
- `db`: current arriving events / versioned table rows
- `tsOf`: extracts an integer epoch-millisecond timestamp from a scalar cell
- `watermark`: `some w` for in-flight streaming at watermark `w`, `none` for quiescent (`∞`). -/
def evalFlinkAt {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int) :
    FlinkPlan → List (Row α)
  | .scan table => db table
  | .filter pred input =>
    (evalFlinkAt m db tsOf watermark input).filter fun r =>
      isTrue (Sql.evalExpr db [[r]] [] pred)
  | .project items input =>
    (evalFlinkAt m db tsOf watermark input).map fun r =>
      rowOfPairs (items.map fun (e, name) => (name, Sql.evalExpr db [[r]] [] e))
  | .temporalJoin isLeft probe buildTable probeTimeCol probeKeys buildKeys extraOn probeOut buildOut =>
    let buildTimeCol := (tableStreamMeta m buildTable).watermark.map (·.column)
    (evalFlinkAt m db tsOf watermark probe).flatMap fun p =>
      let pkVals := probeKeys.map fun e => Sql.evalExpr db [[p]] [] e
      let probeTs := tsOf (p probeTimeCol)
      let candidates := temporalLookup (db buildTable) buildKeys pkVals buildTimeCol tsOf probeTs
      let matched := candidates.filter fun b =>
        Sql.holdsAll db [[p, b]] extraOn
      if matched.isEmpty && isLeft then
        [rowOfPairs (probeOut.map (fun (src, dst) => (dst, p src)) ++
                     buildOut.map (fun (_, dst) => (dst, none)))]
      else
        matched.map fun b =>
          rowOfPairs (probeOut.map (fun (src, dst) => (dst, p src)) ++
                      buildOut.map (fun (src, dst) => (dst, b src)))
  | .tumbleAgg input timeCol windowSizeMs groupKeys aggs =>
    let rows := evalFlinkAt m db tsOf watermark input
    let stamped : List (Int × Int × List (Option α) × Row α) :=
      rows.filterMap fun r =>
        match tsOf (r timeCol) with
        | some t =>
          let ws := winStart t windowSizeMs
          let we := ws + Int.ofNat windowSizeMs
          let gVals := groupKeys.map fun (e, _) => Sql.evalExpr db [[r]] [] e
          some (ws, we, gVals, r)
        | none => none
    let groups := groupBy (fun x => (x.1, x.2.1, x.2.2.1)) stamped
    groups.filterMap fun grp =>
      match grp with
      | [] => none
      | (ws, we, gVals, _) :: _ =>
        if windowClosed watermark we then
          let gRows := grp.map (·.2.2.2)
          let keyPairs := (groupKeys.map (·.2)).zip gVals
          let aggPairs := aggs.map fun (a, name) => (name, evalPartialAgg db gRows a)
          some (rowOfPairs (
            [("window_start", Scalar.ofLit (.int ws)),
             ("window_end", Scalar.ofLit (.int we)),
             ("window_time", Scalar.ofLit (.int (we - 1)))] ++
            keyPairs ++ aggPairs))
        else none
  | .upsertAgg input groupKeys aggs =>
    let rows := evalFlinkAt m db tsOf watermark input
    if groupKeys.isEmpty then
      let aggPairs := aggs.map fun (a, name) => (name, evalPartialAgg db rows a)
      [rowOfPairs ([("__pk", Scalar.ofLit (.int 1))] ++ aggPairs)]
    else
      let groups := groupBy (fun r => groupKeys.map fun (e, _) => Sql.evalExpr db [[r]] [] e) rows
      groups.filterMap fun grp =>
        match grp with
        | [] => none
        | r0 :: _ =>
          let gVals := groupKeys.map fun (e, _) => Sql.evalExpr db [[r0]] [] e
          let keyPairs := (groupKeys.map (·.2)).zip gVals
          let aggPairs := aggs.map fun (a, name) => (name, evalPartialAgg db grp a)
          some (rowOfPairs (keyPairs ++ aggPairs))
  | .dedup input partitionKeys timeCol keepLast =>
    let rows := evalFlinkAt m db tsOf watermark input
    let groups := groupBy (fun r => partitionKeys.map r) rows
    groups.filterMap fun grp =>
      grp.foldl (fun best r =>
        match best, tsOf (r timeCol) with
        | none, some rt => some (rt, r)
        | some (bestT, _), some rt =>
          if keepLast then (if bestT ≤ rt then some (rt, r) else best)
          else (if rt < bestT then some (rt, r) else best)
        | none, none => some (0, r)
        | some _, none => best) none |>.map (·.2)
  | .temporalJoinView isLeft probe build probeTimeCol probeKeys buildKeys extraOn probeOut buildOut =>
    let (buildRows, buildTimeCol) :=
      match build with
      | .dedup rawInput _ btc true => (evalFlinkAt m db tsOf watermark rawInput, some btc)
      | other => (evalFlinkAt m db tsOf watermark other, none)
    evalTemporalJoinRows db tsOf isLeft (evalFlinkAt m db tsOf watermark probe) buildRows
      probeTimeCol buildTimeCol probeKeys buildKeys extraOn probeOut buildOut
  | .intervalJoin isLeft left right leftTimeCol rightTimeCol lowerMs upperMs leftKeys rightKeys extraOn leftOut rightOut =>
    let lRows := evalFlinkAt m db tsOf watermark left
    let rRows := evalFlinkAt m db tsOf watermark right
    lRows.flatMap fun l =>
      let lKeyVals := leftKeys.map fun e => Sql.evalExpr db [[l]] [] e
      let lTs := tsOf (l leftTimeCol)
      let matched := rRows.filter fun r =>
        let rKeyVals := rightKeys.map fun e => Sql.evalExpr db [[r]] [] e
        let keyOk := keyEq lKeyVals rKeyVals
        let timeOk :=
          match lTs, tsOf (r rightTimeCol) with
          | some lt, some rt => decide (lt + lowerMs ≤ rt && rt ≤ lt + upperMs)
          | _, _ => false
        keyOk && timeOk && Sql.holdsAll db [[l, r]] extraOn
      if matched.isEmpty && isLeft then
        [rowOfPairs (leftOut.map (fun (src, dst) => (dst, l src)) ++
                     rightOut.map (fun (_, dst) => (dst, none)))]
      else
        matched.map fun r =>
          rowOfPairs (leftOut.map (fun (src, dst) => (dst, l src)) ++
                      rightOut.map (fun (src, dst) => (dst, r src)))
  | .streamJoin isLeft left right onPreds leftOut rightOut =>
    let lRows := evalFlinkAt m db tsOf watermark left
    let rRows := evalFlinkAt m db tsOf watermark right
    lRows.flatMap fun l =>
      let matched := rRows.filter fun r => Sql.holdsAll db [[l, r]] onPreds
      if matched.isEmpty && isLeft then
        [rowOfPairs (leftOut.map (fun (src, dst) => (dst, l src)) ++
                     rightOut.map (fun (_, dst) => (dst, none)))]
      else
        matched.map fun r =>
          rowOfPairs (leftOut.map (fun (src, dst) => (dst, l src)) ++
                      rightOut.map (fun (src, dst) => (dst, r src)))
  | .windowAgg input timeCol spec groupKeys aggs =>
    let rows := evalFlinkAt m db tsOf watermark input
    let stamped : List (Int × Int × List (Option α) × Row α) :=
      rows.flatMap fun r =>
        match tsOf (r timeCol) with
        | some t =>
          let gVals := groupKeys.map fun (e, _) => Sql.evalExpr db [[r]] [] e
          (spec.windowsFor t).map fun (ws, we) => (ws, we, gVals, r)
        | none => []
    let groups := groupBy (fun x => (x.1, x.2.1, x.2.2.1)) stamped
    groups.filterMap fun grp =>
      match grp with
      | [] => none
      | (ws, we, gVals, _) :: _ =>
        if windowClosed watermark we then
          let gRows := grp.map (·.2.2.2)
          let keyPairs := (groupKeys.map (·.2)).zip gVals
          let aggPairs := aggs.map fun (a, name) => (name, evalPartialAgg db gRows a)
          some (rowOfPairs (
            [("window_start", Scalar.ofLit (.int ws)),
             ("window_end", Scalar.ofLit (.int we)),
             ("window_time", Scalar.ofLit (.int (we - 1)))] ++
            keyPairs ++ aggPairs))
        else none
  | .topN input partitionKeys orderBy limit =>
    let rows := evalFlinkAt m db tsOf watermark input
    let groups := groupBy (fun r => partitionKeys.map r) rows
    let sortDirs := orderBy.map fun (_, d) => (d, GraphIR.NullsOrder.last)
    groups.flatMap fun grp =>
      let sorted := sortBy (fun a b =>
        cmpKeys sortDirs (orderBy.map fun (c, _) => a c) (orderBy.map fun (c, _) => b c) == .lt) grp
      let top := sorted.take limit
      (top.zip (List.range top.length)).map fun (r, idx) =>
        fun c => if c == "__rn" then some (Scalar.ofNat (idx + 1)) else r c

/-- Update a database `db` with a newly materialized table `name := rows`. -/
def withMaterialized {α : Type} (db : Tables α) (name : String) (rows : List (Row α)) : Tables α :=
  fun t => if t == name then rows else db t

/-- Evaluate a `SplitPlan` at watermark `watermark`:
1. Run the Flink pipeline at `watermark` and materialize its output into `sink.tableName`.
2. Evaluate the residual PostgreSQL `Sql.Select` against the updated database. -/
def evalSplitAt {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (sp : SplitPlan) : List (Sql.OutRow α) :=
  match sp.flink with
  | none => Sql.evalQuery db sp.postgres
  | some (fp, sink) =>
    let matRows := evalFlinkAt m db tsOf watermark fp
    Sql.evalQuery (withMaterialized db sink.tableName matRows) sp.postgres

end CypherLean.Materialize
