import CypherLean.Materialize.Split
import CypherLean.Render
import CypherLean.Sql.Portable

/-!
# Flink SQL + PostgreSQL Partial-Materialization Renderer

Renders a `SplitPlan` into executable SQL artifacts:
- Flink SQL source `CREATE TABLE` DDLs (backtick identifiers, Flink SQL types,
  `WATERMARK FOR <col> AS <col> - INTERVAL '<ms>' MILLISECOND`, and
  `PRIMARY KEY (...) NOT ENFORCED` for versioned tables),
- Flink SQL JDBC sink `CREATE TABLE` DDL (carrying synthesized PKs and
  event-time columns, with `PRIMARY KEY (...) NOT ENFORCED` for upsert sinks),
- Flink SQL continuous `INSERT INTO <sink> SELECT ...` query, including:
  - Event-time temporal joins (`[LEFT] JOIN <table> FOR SYSTEM_TIME AS OF <p>.<rt>`),
  - Tumbling window TVFs (`FROM TABLE(TUMBLE(TABLE (...), DESCRIPTOR(<rt>), INTERVAL '<ms>' MILLISECOND))`),
  - Unwindowed upsert aggregations (`GROUP BY ...`),
- PostgreSQL `CREATE TABLE` DDL for the materialized sink table, and
- Residual PostgreSQL query rendered via `Sql.renderPostgres`.
-/

namespace CypherLean.Materialize

open CypherLean Sql

private def backtick (s : String) : String :=
  "`" ++ (s.replace "`" "``") ++ "`"

private def pgIdent (s : String) : String :=
  "\"" ++ (s.replace "\"" "\"\"") ++ "\""

private def flinkSqlLit : GraphIR.Lit → String
  | .null => "NULL"
  | .bool true => "TRUE"
  | .bool false => "FALSE"
  | .int i => toString i
  | .float bits => toString (Float.ofBits bits.toUInt64)
  | .string s => "'" ++ (s.replace "'" "''") ++ "'"

private def flinkCmpOp : CmpOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

private def flinkArithOp : ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .pow => "^"

/-- Map `CypherLean.Ty` to a Flink SQL physical type. -/
def flinkTypeName : Ty → String
  | .int64 => "BIGINT"
  | .double => "DOUBLE"
  | .decimal12_2 => "DECIMAL(12, 2)"
  | .boolean => "BOOLEAN"
  | .text => "STRING"
  | .date => "DATE"
  | .timestamp => "TIMESTAMP(3)"
  | .jsonb => "STRING"
  | .list elem => s!"ARRAY<{flinkTypeName elem}>"

/-- Map `CypherLean.Ty` to a PostgreSQL physical type for materialized table DDL. -/
def pgTypeName : Ty → String
  | .int64 => "BIGINT"
  | .double => "DOUBLE PRECISION"
  | .decimal12_2 => "NUMERIC(12, 2)"
  | .boolean => "BOOLEAN"
  | .text => "TEXT"
  | .date => "DATE"
  | .timestamp => "TIMESTAMP"
  | .jsonb => "JSONB"
  | .list elem => s!"{pgTypeName elem}[]"

/-- Render a Flink-safe `Sql.Expr` with a column-resolution callback `colRef pos col`. -/
partial def renderFlinkExpr (colRef : Nat → String → String) : Sql.Expr → Except String String
  | .col 0 p c => pure (colRef p c)
  | .col l p c => throw s!"correlated column reference (lvl={l}, pos={p}, col={c}) is not supported in Flink SQL"
  | .lit v => pure (flinkSqlLit v)
  | .cmp op a b => do
    pure s!"({← renderFlinkExpr colRef a} {flinkCmpOp op} {← renderFlinkExpr colRef b})"
  | .arith op a b => do
    let sa ← renderFlinkExpr colRef a
    let sb ← renderFlinkExpr colRef b
    match op with
    | .pow => pure s!"POWER({sa}, {sb})"
    | _ => pure s!"({sa} {flinkArithOp op} {sb})"
  | .and a b => do pure s!"({← renderFlinkExpr colRef a} AND {← renderFlinkExpr colRef b})"
  | .or a b => do pure s!"({← renderFlinkExpr colRef a} OR {← renderFlinkExpr colRef b})"
  | .not a => do pure s!"(NOT {← renderFlinkExpr colRef a})"
  | .isNull a => do pure s!"({← renderFlinkExpr colRef a} IS NULL)"
  | .isNotNull a => do pure s!"({← renderFlinkExpr colRef a} IS NOT NULL)"
  | .caseWhen arms d => do
    let armStrs ← arms.mapM fun (c, v) => do
      pure s!"WHEN {← renderFlinkExpr colRef c} THEN {← renderFlinkExpr colRef v}"
    let sd ← renderFlinkExpr colRef d
    pure s!"(CASE {String.intercalate " " armStrs} ELSE {sd} END)"
  | .size a => do pure s!"CARDINALITY({← renderFlinkExpr colRef a})"
  | .abs a => do pure s!"ABS({← renderFlinkExpr colRef a})"
  | .strPred op a b => do
    let sa ← renderFlinkExpr colRef a
    let sb ← renderFlinkExpr colRef b
    match op with
    | .startsWith => pure s!"({sa} LIKE CONCAT({sb}, '%'))"
    | .endsWith => pure s!"({sa} LIKE CONCAT('%', {sb}))"
    | .contains => pure s!"(INSTR({sa}, {sb}) > 0)"
  | .fn name args => do
    let sArgs ← args.mapM (renderFlinkExpr colRef)
    pure s!"{name}({String.intercalate ", " sArgs})"
  | .array xs => do
    let sXs ← xs.mapM (renderFlinkExpr colRef)
    pure s!"ARRAY[{String.intercalate ", " sXs}]"
  | .countStar | .agg _ _ => throw "aggregate expression outside Flink aggregation operator"
  | .exists _ | .sub _ => throw "subquery expression is not supported inside Flink operator"

/-- Render a `PartialAgg` inside a Flink `SELECT`. -/
def renderPartialAgg (colRef : Nat → String → String) : PartialAgg → Except String String
  | .countStar => pure "COUNT(*)"
  | .count e => do pure s!"COUNT({← renderFlinkExpr colRef e})"
  | .sum e => do pure s!"SUM({← renderFlinkExpr colRef e})"
  | .min e => do pure s!"MIN({← renderFlinkExpr colRef e})"
  | .max e => do pure s!"MAX({← renderFlinkExpr colRef e})"

/-- Render a `FlinkPlan` into a Flink SQL `SELECT` query. -/
def renderFlinkSelect : FlinkPlan → Except String String
  | .scan table => pure s!"SELECT * FROM {backtick table}"
  | .filter pred input => do
    let sub ← renderFlinkSelect input
    let pStr ← renderFlinkExpr (fun _ c => backtick c) pred
    pure s!"SELECT * FROM ({sub}) AS `f_in` WHERE {pStr}"
  | .project items input => do
    let sub ← renderFlinkSelect input
    let projStrs ← items.mapM fun (e, outName) => do
      pure s!"{← renderFlinkExpr (fun _ c => backtick c) e} AS {backtick outName}"
    pure s!"SELECT {String.intercalate ", " projStrs} FROM ({sub}) AS `p_in`"
  | .temporalJoin isLeft probe buildTable probeTimeCol probeKeys buildKeys extraOn probeOut buildOut => do
    let pSub ← renderFlinkSelect probe
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let pCols := probeOut.map fun (src, dst) => s!"`p`.{backtick src} AS {backtick dst}"
    let bCols := buildOut.map fun (src, dst) => s!"`b`.{backtick src} AS {backtick dst}"
    let pkPreds ← (probeKeys.zip buildKeys).mapM fun (pe, bk) => do
      let ps ← renderFlinkExpr (fun _ c => s!"`p`.{backtick c}") pe
      pure s!"{ps} = `b`.{backtick bk}"
    let extraPreds ← extraOn.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`p`.{backtick c}" else s!"`b`.{backtick c}") oe
    let onClause := String.intercalate " AND " (pkPreds ++ extraPreds)
    pure s!"SELECT {String.intercalate ", " (pCols ++ bCols)} FROM ({pSub}) AS `p` {joinKw} {backtick buildTable} FOR SYSTEM_TIME AS OF `p`.{backtick probeTimeCol} AS `b` ON {onClause}"
  | .tumbleAgg input timeCol windowSizeMs groupKeys aggs => do
    let sub ← renderFlinkSelect input
    let winSelect := ["`window_start`", "`window_end`", "`window_time`"]
    let keySelect ← groupKeys.mapM fun (e, outName) => do
      pure s!"{← renderFlinkExpr (fun _ c => backtick c) e} AS {backtick outName}"
    let aggSelect ← aggs.mapM fun (a, outName) => do
      pure s!"{← renderPartialAgg (fun _ c => backtick c) a} AS {backtick outName}"
    let keyGrp ← groupKeys.mapM fun (e, _) => renderFlinkExpr (fun _ c => backtick c) e
    let grpCols := winSelect ++ keyGrp
    pure s!"SELECT {String.intercalate ", " (winSelect ++ keySelect ++ aggSelect)} FROM TABLE(TUMBLE(TABLE ({sub}), DESCRIPTOR({backtick timeCol}), INTERVAL '{windowSizeMs}' MILLISECOND)) GROUP BY {String.intercalate ", " grpCols}"
  | .upsertAgg input groupKeys aggs => do
    let sub ← renderFlinkSelect input
    let aggSelect ← aggs.mapM fun (a, outName) => do
      pure s!"{← renderPartialAgg (fun _ c => backtick c) a} AS {backtick outName}"
    if groupKeys.isEmpty then
      let sel := "CAST(1 AS BIGINT) AS `__pk`" :: aggSelect
      pure s!"SELECT {String.intercalate ", " sel} FROM ({sub}) AS `u_in`"
    else
      let keySelect ← groupKeys.mapM fun (e, outName) => do
        pure s!"{← renderFlinkExpr (fun _ c => backtick c) e} AS {backtick outName}"
      let keyGrp ← groupKeys.mapM fun (e, _) => renderFlinkExpr (fun _ c => backtick c) e
      pure s!"SELECT {String.intercalate ", " (keySelect ++ aggSelect)} FROM ({sub}) AS `u_in` GROUP BY {String.intercalate ", " keyGrp}"
  | .dedup input partitionKeys timeCol keepLast => do
    let sub ← renderFlinkSelect input
    let partStr := String.intercalate ", " (partitionKeys.map backtick)
    let dir := if keepLast then "DESC" else "ASC"
    pure s!"SELECT * FROM (SELECT *, ROW_NUMBER() OVER (PARTITION BY {partStr} ORDER BY {backtick timeCol} {dir}) AS `__rn` FROM ({sub}) AS `d_in`) AS `d_rn` WHERE `__rn` = 1"
  | .temporalJoinView isLeft probe build probeTimeCol probeKeys buildKeys extraOn probeOut buildOut => do
    let pSub ← renderFlinkSelect probe
    let bSub ← renderFlinkSelect build
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let pCols := probeOut.map fun (src, dst) => s!"`p`.{backtick src} AS {backtick dst}"
    let bCols := buildOut.map fun (src, dst) => s!"`b`.{backtick src} AS {backtick dst}"
    let pkPreds ← (probeKeys.zip buildKeys).mapM fun (pe, bk) => do
      let ps ← renderFlinkExpr (fun _ c => s!"`p`.{backtick c}") pe
      pure s!"{ps} = `b`.{backtick bk}"
    let extraPreds ← extraOn.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`p`.{backtick c}" else s!"`b`.{backtick c}") oe
    let onClause := String.intercalate " AND " (pkPreds ++ extraPreds)
    pure s!"WITH `__ver_view` AS ({bSub}) SELECT {String.intercalate ", " (pCols ++ bCols)} FROM ({pSub}) AS `p` {joinKw} `__ver_view` FOR SYSTEM_TIME AS OF `p`.{backtick probeTimeCol} AS `b` ON {onClause}"
  | .intervalJoin isLeft left right leftTimeCol rightTimeCol lowerMs upperMs leftKeys rightKeys extraOn leftOut rightOut => do
    let lSub ← renderFlinkSelect left
    let rSub ← renderFlinkSelect right
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let lCols := leftOut.map fun (src, dst) => s!"`l`.{backtick src} AS {backtick dst}"
    let rCols := rightOut.map fun (src, dst) => s!"`r`.{backtick src} AS {backtick dst}"
    let keyPreds ← (leftKeys.zip rightKeys).mapM fun (le, re) => do
      let ls ← renderFlinkExpr (fun _ c => s!"`l`.{backtick c}") le
      let rs ← renderFlinkExpr (fun _ c => s!"`r`.{backtick c}") re
      pure s!"{ls} = {rs}"
    let offsetStr (ms : Int) : String :=
      if ms == 0 then s!"`l`.{backtick leftTimeCol}"
      else if ms > 0 then s!"`l`.{backtick leftTimeCol} + INTERVAL '{ms}' MILLISECOND"
      else s!"`l`.{backtick leftTimeCol} - INTERVAL '{-ms}' MILLISECOND"
    let timePred := s!"`r`.{backtick rightTimeCol} BETWEEN {offsetStr lowerMs} AND {offsetStr upperMs}"
    let extraPreds ← extraOn.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`l`.{backtick c}" else s!"`r`.{backtick c}") oe
    let onClause := String.intercalate " AND " (keyPreds ++ [timePred] ++ extraPreds)
    pure s!"SELECT {String.intercalate ", " (lCols ++ rCols)} FROM ({lSub}) AS `l` {joinKw} ({rSub}) AS `r` ON {onClause}"
  | .streamJoin isLeft left right onPreds leftOut rightOut => do
    let lSub ← renderFlinkSelect left
    let rSub ← renderFlinkSelect right
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let lCols := leftOut.map fun (src, dst) => s!"`l`.{backtick src} AS {backtick dst}"
    let rCols := rightOut.map fun (src, dst) => s!"`r`.{backtick src} AS {backtick dst}"
    let preds ← onPreds.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`l`.{backtick c}" else s!"`r`.{backtick c}") oe
    let onClause := if preds.isEmpty then "TRUE" else String.intercalate " AND " preds
    pure s!"SELECT {String.intercalate ", " (lCols ++ rCols)} FROM ({lSub}) AS `l` {joinKw} ({rSub}) AS `r` ON {onClause}"
  | .windowAgg input timeCol spec groupKeys aggs => do
    let sub ← renderFlinkSelect input
    let winSelect := ["`window_start`", "`window_end`", "`window_time`"]
    let keySelect ← groupKeys.mapM fun (e, outName) => do
      pure s!"{← renderFlinkExpr (fun _ c => backtick c) e} AS {backtick outName}"
    let aggSelect ← aggs.mapM fun (a, outName) => do
      pure s!"{← renderPartialAgg (fun _ c => backtick c) a} AS {backtick outName}"
    let keyGrp ← groupKeys.mapM fun (e, _) => renderFlinkExpr (fun _ c => backtick c) e
    let grpCols := winSelect ++ keyGrp
    let tvf := match spec with
      | .tumble sz => s!"TUMBLE(TABLE ({sub}), DESCRIPTOR({backtick timeCol}), INTERVAL '{sz}' MILLISECOND)"
      | .hop slide sz => s!"HOP(TABLE ({sub}), DESCRIPTOR({backtick timeCol}), INTERVAL '{slide}' MILLISECOND, INTERVAL '{sz}' MILLISECOND)"
      | .cumulate step sz => s!"CUMULATE(TABLE ({sub}), DESCRIPTOR({backtick timeCol}), INTERVAL '{step}' MILLISECOND, INTERVAL '{sz}' MILLISECOND)"
    pure s!"SELECT {String.intercalate ", " (winSelect ++ keySelect ++ aggSelect)} FROM TABLE({tvf}) GROUP BY {String.intercalate ", " grpCols}"
  | .topN input partitionKeys orderBy limit => do
    let sub ← renderFlinkSelect input
    let partClause :=
      if partitionKeys.isEmpty then ""
      else s!"PARTITION BY {String.intercalate ", " (partitionKeys.map backtick)} "
    let ordClause := String.intercalate ", " (orderBy.map fun (c, d) =>
      let dir := match d with | .asc => "ASC" | .desc => "DESC"
      s!"{backtick c} {dir}")
    pure s!"SELECT * FROM (SELECT *, ROW_NUMBER() OVER ({partClause}ORDER BY {ordClause}) AS `__rn` FROM ({sub}) AS `t_in`) AS `t_rn` WHERE `__rn` <= {limit}"

/-- Render a Flink source `CREATE TABLE` DDL from a `Mapping.Table`. -/
def renderFlinkSourceDDL (tbl : Table) (connector : String := "kafka") : String :=
  let sm := tbl.stream.getD {}
  let colDefs := tbl.columns.map fun c =>
    let nullStr := if c.nullable && !sm.primaryKey.contains c.name then "" else " NOT NULL"
    s!"  {backtick c.name} {flinkTypeName c.type}{nullStr}"
  let wmDef := match sm.watermark with
    | some wm =>
      if wm.outOfOrdernessMs == 0 then
        [s!"  WATERMARK FOR {backtick wm.column} AS {backtick wm.column}"]
      else
        [s!"  WATERMARK FOR {backtick wm.column} AS {backtick wm.column} - INTERVAL '{wm.outOfOrdernessMs}' MILLISECOND"]
    | none => []
  let pkDef := if sm.primaryKey.isEmpty then [] else
    [s!"  PRIMARY KEY ({String.intercalate ", " (sm.primaryKey.map backtick)}) NOT ENFORCED"]
  let body := String.intercalate ",\n" (colDefs ++ wmDef ++ pkDef)
  s!"CREATE TABLE {backtick tbl.name} (\n{body}\n) WITH (\n  'connector' = '{connector}'\n);"

/-- Target storage & residual query engine paired with Apache Flink SQL:
- `postgres`: Flink JDBC sink → PostgreSQL residual queries
- `icebergDuckdb`: Flink Apache Iceberg v2 sink → DuckDB Iceberg connector residual queries
- `icebergTrino`: Flink Apache Iceberg v2 sink → Trino Iceberg catalog residual queries
- `kafkaKsql`: Flink Kafka / Upsert-Kafka sink → ksqlDB `CREATE STREAM`/`CREATE TABLE` + ksqlDB query. -/
inductive MaterializeTarget where
  | postgres (jdbcUrl : String := "jdbc:postgresql://localhost:5432/postgres")
  | icebergDuckdb (catalogName : String := "iceberg_cat") (warehouse : String := "s3://warehouse/iceberg")
  | icebergTrino (catalogName : String := "iceberg") (schemaName : String := "default") (warehouse : String := "s3://warehouse/iceberg")
  | kafkaKsql (bootstrapServers : String := "localhost:9092") (topicPrefix : String := "")
  deriving Repr, DecidableEq

/-- Map `CypherLean.Ty` to a ksqlDB physical type. -/
def ksqlTypeName : Ty → String
  | .int64 => "BIGINT"
  | .double => "DOUBLE"
  | .decimal12_2 => "DECIMAL(12, 2)"
  | .boolean => "BOOLEAN"
  | .text => "VARCHAR"
  | .date => "DATE"
  | .timestamp => "TIMESTAMP"
  | .jsonb => "VARCHAR"
  | .list elem => s!"ARRAY<{ksqlTypeName elem}>"

/-- Render the Flink sink `CREATE TABLE` DDL for a `SinkSpec` targeting `MaterializeTarget`.
Respects Flink connector nuances:
- PostgreSQL: `'connector' = 'jdbc'`
- Apache Iceberg (DuckDB / Trino): `'connector' = 'iceberg'`, `'format-version' = '2'`,
  `'write.upsert.enabled' = 'true'` when `PRIMARY KEY` / upsert mode is used
- Kafka / ksqlDB: `'connector' = 'kafka'` for append-only streams, or
  `'connector' = 'upsert-kafka'` (with `'key.format' = 'json'`) for upsert/keyed tables! -/
def renderFlinkSinkDDLFor (target : MaterializeTarget) (sink : SinkSpec) : String :=
  let colDefs := sink.columns.map fun c =>
    let nullStr := if c.nullable && !sink.primaryKey.contains c.name then "" else " NOT NULL"
    s!"  {backtick c.name} {flinkTypeName c.type}{nullStr}"
  let pkDef := if sink.primaryKey.isEmpty then [] else
    [s!"  PRIMARY KEY ({String.intercalate ", " (sink.primaryKey.map backtick)}) NOT ENFORCED"]
  let body := String.intercalate ",\n" (colDefs ++ pkDef)
  match target with
  | .postgres jdbcUrl =>
    s!"CREATE TABLE {backtick sink.tableName} (\n{body}\n) WITH (\n  'connector' = 'jdbc',\n  'url' = '{jdbcUrl}',\n  'table-name' = '{sink.tableName}'\n);"
  | .icebergDuckdb catalogName warehouse =>
    let upsertFlag := if sink.changelog == .appendOnly && sink.primaryKey.isEmpty then "false" else "true"
    s!"CREATE TABLE {backtick sink.tableName} (\n{body}\n) WITH (\n  'connector' = 'iceberg',\n  'catalog-name' = '{catalogName}',\n  'warehouse' = '{warehouse}',\n  'format-version' = '2',\n  'write.upsert.enabled' = '{upsertFlag}'\n);"
  | .icebergTrino catalogName schemaName warehouse =>
    let upsertFlag := if sink.changelog == .appendOnly && sink.primaryKey.isEmpty then "false" else "true"
    s!"CREATE TABLE {backtick sink.tableName} (\n{body}\n) WITH (\n  'connector' = 'iceberg',\n  'catalog-name' = '{catalogName}',\n  'catalog-database' = '{schemaName}',\n  'warehouse' = '{warehouse}',\n  'format-version' = '2',\n  'write.upsert.enabled' = '{upsertFlag}'\n);"
  | .kafkaKsql bootstrapServers topicPrefix =>
    let topic := s!"{topicPrefix}{sink.tableName}"
    match sink.changelog with
    | .appendOnly =>
      s!"CREATE TABLE {backtick sink.tableName} (\n{body}\n) WITH (\n  'connector' = 'kafka',\n  'topic' = '{topic}',\n  'properties.bootstrap.servers' = '{bootstrapServers}',\n  'format' = 'json'\n);"
    | .upsert _ | .retract =>
      s!"CREATE TABLE {backtick sink.tableName} (\n{body}\n) WITH (\n  'connector' = 'upsert-kafka',\n  'topic' = '{topic}',\n  'properties.bootstrap.servers' = '{bootstrapServers}',\n  'key.format' = 'json',\n  'value.format' = 'json'\n);"

/-- Render the Flink JDBC sink `CREATE TABLE` DDL for a `SinkSpec` (PostgreSQL shorthand). -/
def renderFlinkSinkDDL (sink : SinkSpec) (jdbcUrl : String := "jdbc:postgresql://localhost:5432/postgres") : String :=
  renderFlinkSinkDDLFor (.postgres jdbcUrl) sink

/-- Render the PostgreSQL `CREATE TABLE` DDL for the materialized sink table. -/
def renderPostgresSinkDDL (sink : SinkSpec) : String :=
  let colDefs := sink.columns.map fun c =>
    let nullStr := if c.nullable && !sink.primaryKey.contains c.name then "" else " NOT NULL"
    s!"  {pgIdent c.name} {pgTypeName c.type}{nullStr}"
  let pkDef := if sink.primaryKey.isEmpty then [] else
    [s!"  PRIMARY KEY ({String.intercalate ", " (sink.primaryKey.map pgIdent)})"]
  let body := String.intercalate ",\n" (colDefs ++ pkDef)
  s!"CREATE TABLE {pgIdent sink.tableName} (\n{body}\n);"

/-- Render the target-engine DDL / view registration for a materialized sink table:
- `postgres`: `CREATE TABLE ...`
- `icebergDuckdb`: DuckDB `CREATE OR REPLACE VIEW ... AS SELECT * FROM iceberg_scan(...)`
- `icebergTrino`: Trino Iceberg table registration comment / `USE catalog.schema` view
- `kafkaKsql`: ksqlDB `CREATE STREAM` (append-only) or `CREATE TABLE` (upsert with `PRIMARY KEY`). -/
def renderTargetSinkDDL (target : MaterializeTarget) (sink : SinkSpec) : String :=
  match target with
  | .postgres _ => renderPostgresSinkDDL sink
  | .icebergDuckdb _ warehouse =>
    s!"INSTALL iceberg; LOAD iceberg;\nCREATE OR REPLACE VIEW {pgIdent sink.tableName} AS SELECT * FROM iceberg_scan('{warehouse}/{sink.tableName}');"
  | .icebergTrino catalogName schemaName _ =>
    s!"-- Trino reads Iceberg table directly from catalog {catalogName}.{schemaName}\nCREATE OR REPLACE VIEW {pgIdent sink.tableName} AS SELECT * FROM {pgIdent catalogName}.{pgIdent schemaName}.{pgIdent sink.tableName};"
  | .kafkaKsql _ topicPrefix =>
    let topic := s!"{topicPrefix}{sink.tableName}"
    match sink.changelog with
    | .appendOnly =>
      let colDefs := sink.columns.map fun c => s!"  {backtick c.name} {ksqlTypeName c.type}"
      s!"CREATE STREAM {backtick sink.tableName} (\n{String.intercalate ",\n" colDefs}\n) WITH (\n  KAFKA_TOPIC = '{topic}',\n  VALUE_FORMAT = 'JSON'\n);"
    | .upsert _ | .retract =>
      let colDefs := sink.columns.map fun c =>
        let pkTag := if sink.primaryKey == [c.name] then " PRIMARY KEY" else ""
        s!"  {backtick c.name} {ksqlTypeName c.type}{pkTag}"
      s!"CREATE TABLE {backtick sink.tableName} (\n{String.intercalate ",\n" colDefs}\n) WITH (\n  KAFKA_TOPIC = '{topic}',\n  KEY_FORMAT = 'JSON',\n  VALUE_FORMAT = 'JSON'\n);"

private partial def renderKsqlExpr (colRef : Nat → String → String) : Sql.Expr → Except String String
  | .countStar => pure "COUNT(*)"
  | .agg .countStar _ => pure "COUNT(*)"
  | .agg .count a => do pure s!"COUNT({← renderKsqlExpr colRef a})"
  | .agg .sum a => do pure s!"SUM({← renderKsqlExpr colRef a})"
  | .agg .min a => do pure s!"MIN({← renderKsqlExpr colRef a})"
  | .agg .max a => do pure s!"MAX({← renderKsqlExpr colRef a})"
  | .agg .avg a => do pure s!"AVG({← renderKsqlExpr colRef a})"
  | .agg _ _ => throw "unsupported aggregate in ksqlDB"
  | .arith op a b => do
    let sa ← renderKsqlExpr colRef a
    let sb ← renderKsqlExpr colRef b
    pure s!"({sa} {flinkArithOp op} {sb})"
  | .cmp op a b => do
    let sa ← renderKsqlExpr colRef a
    let sb ← renderKsqlExpr colRef b
    pure s!"({sa} {flinkCmpOp op} {sb})"
  | .caseWhen arms d => do
    let as_ ← arms.mapM fun (c, v) => do
      pure s!"WHEN {← renderKsqlExpr colRef c} THEN {← renderKsqlExpr colRef v}"
    pure s!"(CASE {String.intercalate " " as_} ELSE {← renderKsqlExpr colRef d} END)"
  | .isNull a => do pure s!"({← renderKsqlExpr colRef a} IS NULL)"
  | .isNotNull a => do pure s!"({← renderKsqlExpr colRef a} IS NOT NULL)"
  | other => renderFlinkExpr colRef other

/-- Render a residual `Sql.Select` query for ksqlDB (backtick identifiers, ksqlDB aggregates). -/
def renderKsqlSelect (q : Sql.Select) : Except String String :=
  match q with
  | .unionAll _ _ _ => throw "UNION ALL is not supported in ksqlDB residual queries"
  | .mk _ items froms filter grp _ _ lim => do
    let colRef (p : Nat) (c : String) : String := s!"`t{p}`.{backtick c}"
    let itemStrs ← items.mapM fun (e, n) => do
      pure s!"{← renderKsqlExpr colRef e} AS {backtick n}"
    let fromStr ← match froms with
      | [] => throw "empty FROM in ksqlDB query"
      | .item (.table t0) :: rest => do
        let mut s := s!"{backtick t0} AS `t0`"
        let mut idx := 1
        for f in rest do
          match f with
          | .item (.table ti) =>
            s := s ++ s!" INNER JOIN {backtick ti} AS `t{idx}` ON TRUE"
            idx := idx + 1
          | _ => throw "unsupported FROM item in ksqlDB residual query"
        pure s
      | _ => throw "unsupported FROM item in ksqlDB residual query"
    let whereStr ←
      if filter.isEmpty then pure ""
      else do
        let ps ← filter.mapM (renderKsqlExpr colRef)
        pure s!" WHERE {String.intercalate " AND " ps}"
    let grpStr ← match grp with
      | none => pure ""
      | some [] => pure ""
      | some ks => do
        let gs ← ks.mapM (renderKsqlExpr colRef)
        pure s!" GROUP BY {String.intercalate ", " gs}"
    let limStr := match lim with
      | some n => s!" LIMIT {n}"
      | none => ""
    pure s!"SELECT {String.intercalate ", " itemStrs} FROM {fromStr}{whereStr}{grpStr} EMIT CHANGES{limStr}"

/-- Render a residual `Sql.Select` query for the chosen `MaterializeTarget`. -/
def renderResidualQueryFor (target : MaterializeTarget) (m : Mapping) (q : Sql.Select) :
    Except String String :=
  match target with
  | .postgres _ => Sql.renderPostgres m q
  | .icebergDuckdb _ _ => Sql.renderPortable .duckdb m q false
  | .icebergTrino _ _ _ => Sql.renderPortable .trino m q false
  | .kafkaKsql _ _ => renderKsqlSelect q

/-- Rendered SQL bundle for a partially-materialized query plan. -/
structure RenderedSplit where
  flinkSinkDDL : Option String
  flinkInsertSQL : Option String
  postgresSinkDDL : Option String
  postgresQuerySQL : String
  deriving Repr

/-- Render a complete `SplitPlan` for any `MaterializeTarget` (PostgreSQL, DuckDB+Iceberg,
Trino+Iceberg, or Kafka+ksqlDB). -/
def renderSplitPlanFor (target : MaterializeTarget) (m : Mapping) (sp : SplitPlan) :
    Except String RenderedSplit := do
  match sp.flink with
  | none =>
    let targetSql ← renderResidualQueryFor target m sp.postgres
    pure {
      flinkSinkDDL := none
      flinkInsertSQL := none
      postgresSinkDDL := none
      postgresQuerySQL := targetSql
    }
  | some (fp, sink) =>
    -- Validate Flink SQL event-time, changelog, and PK invariants before rendering!
    let _ ← fp.inferMeta m
    if !sink.isValid then
      throw s!"invalid Flink sink '{sink.tableName}': updating changelog requires a non-empty PRIMARY KEY"
    let selSql ← renderFlinkSelect fp
    let insertSql := s!"INSERT INTO {backtick sink.tableName}\n{selSql};"
    let sinkTable : Table := { name := sink.tableName, columns := sink.columns }
    let m' : Mapping := { m with tables := sinkTable :: m.tables }
    let targetSql ← renderResidualQueryFor target m' sp.postgres
    pure {
      flinkSinkDDL := some (renderFlinkSinkDDLFor target sink)
      flinkInsertSQL := some insertSql
      postgresSinkDDL := some (renderTargetSinkDDL target sink)
      postgresQuerySQL := targetSql
    }

/-- Render a complete `SplitPlan` targeting PostgreSQL (default shorthand). -/
def renderSplitPlan (m : Mapping) (sp : SplitPlan) : Except String RenderedSplit :=
  renderSplitPlanFor (.postgres) m sp

end CypherLean.Materialize
