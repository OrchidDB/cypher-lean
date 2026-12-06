import Std.Data.HashSet
import CypherLean.Materialize.FlinkDag
import CypherLean.Materialize.RenderFlink
import CypherLean.Materialize.RenderPlainPg

/-!
# Unified Flink SQL DAG Renderer (`CREATE TEMPORARY VIEW` + `STATEMENT SET`)

Renders a `MultiSplitPlan` into a single deployable Flink SQL job + PostgreSQL
materialized table DDLs + residual PostgreSQL queries:

1. **Deduplicated Flink Source DDLs**: each streaming / versioned source table
   referenced anywhere in the DAG is declared once with its `WATERMARK` and
   `PRIMARY KEY (...) NOT ENFORCED`.
2. **Shared DAG Views (`CREATE TEMPORARY VIEW`)**: any `DagNode` with fan-out ≥ 2
   (referenced by multiple downstream operators or sinks, e.g., a shared
   `temporalJoin` feeding both a filtered sink and a tumbling-window sink) is
   emitted as a named `CREATE TEMPORARY VIEW \`__v_<id>\` AS ...;`.
3. **Deduplicated Flink JDBC Sink DDLs**: one `CREATE TABLE` per coalesced sink.
4. **Single `BEGIN STATEMENT SET; ... END;` Block**: executes all `INSERT INTO`
   statements in a single unified Flink JobGraph!
5. **PostgreSQL Sink DDLs + Residual PostgreSQL Queries**: one `CREATE TABLE`
   per shared materialized table, plus one rendered PostgreSQL `SELECT` per
   original user query.
-/

namespace CypherLean.Materialize

open CypherLean Sql

private def dagBacktick (s : String) : String :=
  "`" ++ (s.replace "`" "``") ++ "`"

private def viewName (id : NodeId) : String :=
  s!"__v_{id}"

/-- Render a `DagOp` referencing upstream nodes either by their shared view name
(when `isView[id] = true`) or by inlining their rendered SQL (when fan-out = 1). -/
def renderDagOp (renderedNodes : Array String) (isView : Array Bool)
    (joinHint : NodeId → NodeId → String := fun _ _ => "") :
    DagOp → Except String String
  | .scan table => pure s!"SELECT * FROM {dagBacktick table}"
  | .filter pred inId => do
    let inRef :=
      if isView.getD inId false then dagBacktick (viewName inId)
      else s!"({renderedNodes.getD inId ""}) AS `f_in`"
    let pStr ← renderFlinkExpr (fun _ c => dagBacktick c) pred
    pure s!"SELECT * FROM {inRef} WHERE {pStr}"
  | .project items inId => do
    let inRef :=
      if isView.getD inId false then dagBacktick (viewName inId)
      else s!"({renderedNodes.getD inId ""}) AS `p_in`"
    let projStrs ← items.mapM fun (e, outName) => do
      pure s!"{← renderFlinkExpr (fun _ c => dagBacktick c) e} AS {dagBacktick outName}"
    pure s!"SELECT {String.intercalate ", " projStrs} FROM {inRef}"
  | .temporalJoin isLeft pId buildTable probeTimeCol probeKeys buildKeys extraOn probeOut buildOut => do
    let pRef :=
      if isView.getD pId false then s!"{dagBacktick (viewName pId)} AS `p`"
      else s!"({renderedNodes.getD pId ""}) AS `p`"
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let pCols := probeOut.map fun (src, dst) => s!"`p`.{dagBacktick src} AS {dagBacktick dst}"
    let bCols := buildOut.map fun (src, dst) => s!"`b`.{dagBacktick src} AS {dagBacktick dst}"
    let pkPreds ← (probeKeys.zip buildKeys).mapM fun (pe, bk) => do
      let ps ← renderFlinkExpr (fun _ c => s!"`p`.{dagBacktick c}") pe
      pure s!"{ps} = `b`.{dagBacktick bk}"
    let extraPreds ← extraOn.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`p`.{dagBacktick c}" else s!"`b`.{dagBacktick c}") oe
    let onClause := String.intercalate " AND " (pkPreds ++ extraPreds)
    pure s!"SELECT {String.intercalate ", " (pCols ++ bCols)} FROM {pRef} {joinKw} {dagBacktick buildTable} FOR SYSTEM_TIME AS OF `p`.{dagBacktick probeTimeCol} AS `b` ON {onClause}"
  | .tumbleAgg inId timeCol windowSizeMs groupKeys aggs => do
    let inRef :=
      if isView.getD inId false then dagBacktick (viewName inId)
      else s!"({renderedNodes.getD inId ""})"
    let winSelect := ["`window_start`", "`window_end`", "`window_time`"]
    let keySelect ← groupKeys.mapM fun (e, outName) => do
      pure s!"{← renderFlinkExpr (fun _ c => dagBacktick c) e} AS {dagBacktick outName}"
    let aggSelect ← aggs.mapM fun (a, outName) => do
      pure s!"{← renderPartialAgg (fun _ c => dagBacktick c) a} AS {dagBacktick outName}"
    let keyGrp ← groupKeys.mapM fun (e, _) => renderFlinkExpr (fun _ c => dagBacktick c) e
    let grpCols := winSelect ++ keyGrp
    pure s!"SELECT {String.intercalate ", " (winSelect ++ keySelect ++ aggSelect)} FROM TABLE(TUMBLE(TABLE {inRef}, DESCRIPTOR({dagBacktick timeCol}), {flinkIntervalMs (windowSizeMs)})) GROUP BY {String.intercalate ", " grpCols}"
  | .upsertAgg inId groupKeys aggs => do
    let inRef :=
      if isView.getD inId false then dagBacktick (viewName inId)
      else s!"({renderedNodes.getD inId ""}) AS `u_in`"
    let aggSelect ← aggs.mapM fun (a, outName) => do
      pure s!"{← renderPartialAgg (fun _ c => dagBacktick c) a} AS {dagBacktick outName}"
    if groupKeys.isEmpty then
      let sel := "CAST(1 AS BIGINT) AS `__pk`" :: aggSelect
      pure s!"SELECT {String.intercalate ", " sel} FROM {inRef}"
    else
      let keySelect ← groupKeys.mapM fun (e, outName) => do
        pure s!"{← renderFlinkExpr (fun _ c => dagBacktick c) e} AS {dagBacktick outName}"
      let keyGrp ← groupKeys.mapM fun (e, _) => renderFlinkExpr (fun _ c => dagBacktick c) e
      pure s!"SELECT {String.intercalate ", " (keySelect ++ aggSelect)} FROM {inRef} GROUP BY {String.intercalate ", " keyGrp}"
  | .dedup inId partitionKeys timeCol keepLast => do
    let inRef :=
      if isView.getD inId false then dagBacktick (viewName inId)
      else s!"({renderedNodes.getD inId ""}) AS `d_in`"
    let partStr := String.intercalate ", " (partitionKeys.map dagBacktick)
    let dir := if keepLast then "DESC" else "ASC"
    pure s!"SELECT * FROM (SELECT *, ROW_NUMBER() OVER (PARTITION BY {partStr} ORDER BY {dagBacktick timeCol} {dir}) AS `__rn` FROM {inRef}) AS `d_rn` WHERE `__rn` = 1"
  | .temporalJoinView isLeft pId bId probeTimeCol probeKeys buildKeys extraOn probeOut buildOut => do
    let pRef :=
      if isView.getD pId false then s!"{dagBacktick (viewName pId)} AS `p`"
      else s!"({renderedNodes.getD pId ""}) AS `p`"
    -- Build side of `FOR SYSTEM_TIME AS OF` is always materialized as a named Flink TEMPORARY VIEW!
    let bRef := dagBacktick (viewName bId)
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let pCols := probeOut.map fun (src, dst) => s!"`p`.{dagBacktick src} AS {dagBacktick dst}"
    let bCols := buildOut.map fun (src, dst) => s!"`b`.{dagBacktick src} AS {dagBacktick dst}"
    let pkPreds ← (probeKeys.zip buildKeys).mapM fun (pe, bk) => do
      let ps ← renderFlinkExpr (fun _ c => s!"`p`.{dagBacktick c}") pe
      pure s!"{ps} = `b`.{dagBacktick bk}"
    let extraPreds ← extraOn.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`p`.{dagBacktick c}" else s!"`b`.{dagBacktick c}") oe
    let onClause := String.intercalate " AND " (pkPreds ++ extraPreds)
    pure s!"SELECT {String.intercalate ", " (pCols ++ bCols)} FROM {pRef} {joinKw} {bRef} FOR SYSTEM_TIME AS OF `p`.{dagBacktick probeTimeCol} AS `b` ON {onClause}"
  | .intervalJoin isLeft lId rId leftTimeCol rightTimeCol lowerMs upperMs leftKeys rightKeys extraOn leftOut rightOut => do
    let lRef :=
      if isView.getD lId false then s!"{dagBacktick (viewName lId)} AS `l`"
      else s!"({renderedNodes.getD lId ""}) AS `l`"
    let rRef :=
      if isView.getD rId false then s!"{dagBacktick (viewName rId)} AS `r`"
      else s!"({renderedNodes.getD rId ""}) AS `r`"
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let lCols := leftOut.map fun (src, dst) => s!"`l`.{dagBacktick src} AS {dagBacktick dst}"
    let rCols := rightOut.map fun (src, dst) => s!"`r`.{dagBacktick src} AS {dagBacktick dst}"
    let keyPreds ← (leftKeys.zip rightKeys).mapM fun (le, re) => do
      let ls ← renderFlinkExpr (fun _ c => s!"`l`.{dagBacktick c}") le
      let rs ← renderFlinkExpr (fun _ c => s!"`r`.{dagBacktick c}") re
      pure s!"{ls} = {rs}"
    let offsetStr (ms : Int) : String :=
      if ms == 0 then s!"`l`.{dagBacktick leftTimeCol}"
      else if ms > 0 then s!"`l`.{dagBacktick leftTimeCol} + {flinkIntervalMs (ms)}"
      else s!"`l`.{dagBacktick leftTimeCol} - {flinkIntervalMs (-ms)}"
    let timePred := s!"`r`.{dagBacktick rightTimeCol} BETWEEN {offsetStr lowerMs} AND {offsetStr upperMs}"
    let extraPreds ← extraOn.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`l`.{dagBacktick c}" else s!"`r`.{dagBacktick c}") oe
    let onClause := String.intercalate " AND " (keyPreds ++ [timePred] ++ extraPreds)
    pure s!"SELECT {String.intercalate ", " (lCols ++ rCols)} FROM {lRef} {joinKw} {rRef} ON {onClause}"
  | .streamJoin isLeft lId rId onPreds leftOut rightOut => do
    let lRef :=
      if isView.getD lId false then s!"{dagBacktick (viewName lId)} AS `l`"
      else s!"({renderedNodes.getD lId ""}) AS `l`"
    let rRef :=
      if isView.getD rId false then s!"{dagBacktick (viewName rId)} AS `r`"
      else s!"({renderedNodes.getD rId ""}) AS `r`"
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let lCols := leftOut.map fun (src, dst) => s!"`l`.{dagBacktick src} AS {dagBacktick dst}"
    let rCols := rightOut.map fun (src, dst) => s!"`r`.{dagBacktick src} AS {dagBacktick dst}"
    let preds ← onPreds.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`l`.{dagBacktick c}" else s!"`r`.{dagBacktick c}") oe
    let onClause := if preds.isEmpty then "TRUE" else String.intercalate " AND " preds
    pure s!"SELECT {joinHint lId rId}{String.intercalate ", " (lCols ++ rCols)} FROM {lRef} {joinKw} {rRef} ON {onClause}"
  | .windowAgg inId timeCol spec groupKeys aggs => do
    let inRef :=
      if isView.getD inId false then dagBacktick (viewName inId)
      else s!"({renderedNodes.getD inId ""})"
    let winSelect := ["`window_start`", "`window_end`", "`window_time`"]
    let keySelect ← groupKeys.mapM fun (e, outName) => do
      pure s!"{← renderFlinkExpr (fun _ c => dagBacktick c) e} AS {dagBacktick outName}"
    let aggSelect ← aggs.mapM fun (a, outName) => do
      pure s!"{← renderPartialAgg (fun _ c => dagBacktick c) a} AS {dagBacktick outName}"
    let keyGrp ← groupKeys.mapM fun (e, _) => renderFlinkExpr (fun _ c => dagBacktick c) e
    let grpCols := winSelect ++ keyGrp
    let tvf := match spec with
      | .tumble sz => s!"TUMBLE(TABLE {inRef}, DESCRIPTOR({dagBacktick timeCol}), {flinkIntervalMs (sz)})"
      | .hop slide sz => s!"HOP(TABLE {inRef}, DESCRIPTOR({dagBacktick timeCol}), {flinkIntervalMs (slide)}, {flinkIntervalMs (sz)})"
      | .cumulate step sz => s!"CUMULATE(TABLE {inRef}, DESCRIPTOR({dagBacktick timeCol}), {flinkIntervalMs (step)}, {flinkIntervalMs (sz)})"
    pure s!"SELECT {String.intercalate ", " (winSelect ++ keySelect ++ aggSelect)} FROM TABLE({tvf}) GROUP BY {String.intercalate ", " grpCols}"
  | .topN inId partitionKeys orderBy limit => do
    let inRef :=
      if isView.getD inId false then dagBacktick (viewName inId)
      else s!"({renderedNodes.getD inId ""}) AS `t_in`"
    let partClause :=
      if partitionKeys.isEmpty then ""
      else s!"PARTITION BY {String.intercalate ", " (partitionKeys.map dagBacktick)} "
    let ordClause := String.intercalate ", " (orderBy.map fun (c, d) =>
      let dir := match d with | .asc => "ASC" | .desc => "DESC"
      s!"{dagBacktick c} {dir}")
    pure s!"SELECT * FROM (SELECT *, ROW_NUMBER() OVER ({partClause}ORDER BY {ordClause}) AS `__rn` FROM {inRef}) AS `t_rn` WHERE `__rn` <= {limit}"

/-- Complete rendered SQL bundle for a multi-query Flink DAG + PostgreSQL deployment. -/
structure RenderedMultiSplit where
  /-- Deduplicated Flink source `CREATE TABLE` DDLs. -/
  flinkSourceDDLs : List String
  /-- Shared `CREATE TEMPORARY VIEW` statements for DAG nodes with fan-out ≥ 2. -/
  flinkViewDDLs : List String
  /-- Deduplicated Flink JDBC sink `CREATE TABLE` DDLs. -/
  flinkSinkDDLs : List String
  /-- Single unified Flink `BEGIN STATEMENT SET; ... END;` script (when ≥ 1 sink). -/
  flinkStatementSet : Option String
  /-- Deduplicated PostgreSQL `CREATE TABLE` DDLs for the materialized sink tables. -/
  postgresSinkDDLs : List String
  /-- Rendered residual PostgreSQL queries (1-to-1 with the input queries). -/
  postgresQuerySQLs : List String
  deriving Repr

/-- Every `` `identifier` `` in rendered Flink SQL. -/
def backtickIdents (sql : String) : List String :=
  let parts := sql.splitOn "`"
  -- Odd-indexed parts are inside backticks (rendered identifiers never contain a backtick).
  (parts.zip (List.range parts.length)).filterMap fun (p, i) => if i % 2 == 1 then some p else none

/-- Validate and render a `MultiSplitPlan` for any `MaterializeTarget` and `SourceConnector`
(e.g. `SourceConnector.postgresCdc` consuming PostgreSQL WAL → Flink DAG → PostgreSQL JDBC sinks). -/
def renderMultiSplitPlanFor (target : MaterializeTarget) (m : Mapping) (mp : MultiSplitPlan)
    (source : SourceConnector := .kafka)
    (sinkProps : List (String × String) := [])
    (plainResiduals : Bool := false)
    (tuning : FlinkTuningConfig := {}) :
    Except String RenderedMultiSplit := do
  -- 1. Validate every sink's reconstructed FlinkPlan via `inferMeta` and `SinkSpec.isValid`.
  for s in mp.dag.sinks do
    let some fp := mp.dag.toPlan s.nodeId
      | throw s!"invalid DAG nodeId {s.nodeId} for sink '{s.spec.tableName}'"
    let _ ← fp.inferMeta m
    if !s.spec.isValid then
      throw s!"invalid Flink sink '{s.spec.tableName}': updating changelog requires a non-empty PRIMARY KEY"
  -- 3. Identify shared internal nodes (fan-out ≥ 2) OR versioned-view build sides of
  --    `temporalJoinView` (which Flink requires to be named views for `FOR SYSTEM_TIME AS OF`).
  let counts := mp.dag.refCounts
  let isView0 : Array Bool := counts.map (· >= 2)
  let isView : Array Bool := mp.dag.nodes.foldl (fun arr op =>
    match op with
    | .temporalJoinView _ _ bId _ _ _ _ _ _ =>
      if h : bId < arr.size then arr.set bId true else arr
    | _ => arr) isView0
  let mut renderedNodes : Array String := #[]
  let mut viewDDLs : List String := []
  for idx in [0:mp.dag.nodes.size] do
    if h : idx < mp.dag.nodes.size then
      -- Regular joins carrying an event table with declared retention get a STATE_TTL hint.
      let joinHint (lId rId : NodeId) : String :=
        match mp.dag.toPlan lId, mp.dag.toPlan rId with
        | some l, some r => stateTtlHint m l r
        | _, _ => ""
      let sql ← renderDagOp renderedNodes isView joinHint mp.dag.nodes[idx]
      renderedNodes := renderedNodes.push sql
      if isView.getD idx false then
        viewDDLs := viewDDLs ++ [s!"CREATE TEMPORARY VIEW {dagBacktick (viewName idx)} AS\n{sql};"]
  -- 2. Render source DDLs (deduplicated) declaring only the columns the job can read: a
  --    column whose name appears in no rendered operator is never decoded or kept in state.
  --    Primary key and watermark columns are always kept.
  let referenced : Std.HashSet String :=
    renderedNodes.foldl (fun acc sql => (backtickIdents sql).foldl (·.insert ·) acc) {}
  let srcDDLs : List String := mp.dag.sourceTables.filterMap fun tName =>
    (findTable m tName).map fun tbl =>
      let sm := tbl.stream.getD {}
      -- A computed rowtime (`COALESCE(`modified`, `created`)`) reads its own columns.
      let wmCols : List String := match sm.watermark with
        | some wm => wm.column :: (wm.computed.map backtickIdents).getD []
        | none => []
      let keep (c : Column) : Bool :=
        referenced.contains c.name || sm.primaryKey.contains c.name || wmCols.contains c.name
      renderFlinkSourceDDLFor source { tbl with columns := tbl.columns.filter keep }
  -- 4. Render target-specific Flink sink DDLs, target engine DDLs (with auto-indexes for Postgres),
  --    Flink runtime tuning hints, and `BEGIN STATEMENT SET; ... END;`.
  let flinkSinkDDLs := mp.dag.sinks.map fun s => renderFlinkSinkDDLFor target s.spec tuning sinkProps
  let targetSinkDDLs := mp.dag.sinks.map fun s => renderTargetSinkDDL target s.spec mp.postgresQueries
  let tuningBlock := String.intercalate "\n" (renderFlinkTuningHints tuning)
  let stmtSet : Option String :=
    if mp.dag.sinks.isEmpty then none
    else
      let inserts := mp.dag.sinks.map fun s =>
        let body :=
          if isView.getD s.nodeId false then s!"SELECT * FROM {dagBacktick (viewName s.nodeId)}"
          else renderedNodes.getD s.nodeId ""
        s!"  INSERT INTO {dagBacktick s.spec.tableName}\n  {body};"
      some (tuningBlock ++ "\nBEGIN STATEMENT SET;\n" ++ String.intercalate "\n" inserts ++ "\nEND;")
  -- 5. Render all residual queries for `target` with all shared sink tables added to `Mapping`.
  let sinkTables : List Table := mp.dag.sinks.map fun s =>
    { name := s.spec.tableName, columns := s.spec.columns }
  let m' : Mapping := { m with tables := sinkTables ++ m.tables }
  let targetSQLs ← mp.postgresQueries.mapM fun q =>
    if plainResiduals then
      -- A query that cannot be rendered stays on its source tables (the caller keeps its text).
      match PlainPg.render q with
      | .ok sql => pure sql
      | .error e => pure s!"-- unrenderable: {e}"
    else renderResidualQueryFor target m' q
  pure {
    flinkSourceDDLs := srcDDLs
    flinkViewDDLs := viewDDLs
    flinkSinkDDLs := flinkSinkDDLs
    flinkStatementSet := stmtSet
    postgresSinkDDLs := targetSinkDDLs
    postgresQuerySQLs := targetSQLs
  }

/-- Validate and render a `MultiSplitPlan` targeting PostgreSQL (default shorthand). -/
def renderMultiSplitPlan (m : Mapping) (mp : MultiSplitPlan) :
    Except String RenderedMultiSplit :=
  renderMultiSplitPlanFor (.postgres) m mp

end CypherLean.Materialize
