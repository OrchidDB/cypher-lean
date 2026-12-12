import CypherLean.Materialize.Split
import CypherLean.Render
import CypherLean.Sql.Portable

/-!
# Flink SQL + PostgreSQL Partial-Materialization Renderer

Renders a `SplitPlan` into executable SQL artifacts:
- Flink SQL source `CREATE TABLE` DDLs (backtick identifiers, Flink SQL types,
  `WATERMARK FOR <col> AS <col> - <interval>`, and
  `PRIMARY KEY (...) NOT ENFORCED` for versioned tables),
- Flink SQL JDBC sink `CREATE TABLE` DDL (carrying synthesized PKs and
  event-time columns, with `PRIMARY KEY (...) NOT ENFORCED` for upsert sinks),
- Flink SQL continuous `INSERT INTO <sink> SELECT ...` query, including:
  - Event-time temporal joins (`[LEFT] JOIN <table> FOR SYSTEM_TIME AS OF <p>.<rt>`),
  - Tumbling window TVFs (`FROM TABLE(TUMBLE(TABLE (...), DESCRIPTOR(<rt>), <interval>))`),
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
  | .timestamp => "TIMESTAMP(6)"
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

/-- Render a Flink-safe `Sql.Expr` with a column-resolution callback `colRef pos col`.
When `useCypherUdfs := true`, Cypher-specific functions that lack exact stock Flink SQL
equivalents are emitted as calls to the separately published `flink-cypher-udfs` package. -/
partial def renderFlinkExpr (colRef : Nat → String → String) (e : Sql.Expr)
    (useCypherUdfs : Bool := false) : Except String String :=
  match e with
  | .col 0 p c => pure (colRef p c)
  | .col l p c => throw s!"correlated column reference (lvl={l}, pos={p}, col={c}) is not supported in Flink SQL"
  | .lit v => pure (flinkSqlLit v)
  | .cmp op a b => do
    pure s!"({← renderFlinkExpr colRef a useCypherUdfs} {flinkCmpOp op} {← renderFlinkExpr colRef b useCypherUdfs})"
  | .arith op a b => do
    let sa ← renderFlinkExpr colRef a useCypherUdfs
    let sb ← renderFlinkExpr colRef b useCypherUdfs
    match op with
    | .pow => pure s!"POWER({sa}, {sb})"
    | _ => pure s!"({sa} {flinkArithOp op} {sb})"
  | .and a b => do pure s!"({← renderFlinkExpr colRef a useCypherUdfs} AND {← renderFlinkExpr colRef b useCypherUdfs})"
  | .or a b => do pure s!"({← renderFlinkExpr colRef a useCypherUdfs} OR {← renderFlinkExpr colRef b useCypherUdfs})"
  | .not a => do pure s!"(NOT {← renderFlinkExpr colRef a useCypherUdfs})"
  | .isNull a => do pure s!"({← renderFlinkExpr colRef a useCypherUdfs} IS NULL)"
  | .isNotNull a => do pure s!"({← renderFlinkExpr colRef a useCypherUdfs} IS NOT NULL)"
  | .caseWhen arms d => do
    let armStrs ← arms.mapM fun (c, v) => do
      pure s!"WHEN {← renderFlinkExpr colRef c useCypherUdfs} THEN {← renderFlinkExpr colRef v useCypherUdfs}"
    let sd ← renderFlinkExpr colRef d useCypherUdfs
    pure s!"(CASE {String.intercalate " " armStrs} ELSE {sd} END)"
  | .size a => do pure s!"CARDINALITY({← renderFlinkExpr colRef a useCypherUdfs})"
  | .abs a => do pure s!"ABS({← renderFlinkExpr colRef a useCypherUdfs})"
  | .strPred op a b => do
    let sa ← renderFlinkExpr colRef a useCypherUdfs
    let sb ← renderFlinkExpr colRef b useCypherUdfs
    -- Use `LEFT`/`RIGHT` + `CHAR_LENGTH` instead of `LIKE CONCAT(...)` so `%` and `_`
    -- in the pattern are treated literally (matching Cypher `STARTS WITH` / `ENDS WITH`!).
    match op with
    | .startsWith => pure s!"(LEFT({sa}, CHAR_LENGTH({sb})) = {sb})"
    | .endsWith => pure s!"(RIGHT({sa}, CHAR_LENGTH({sb})) = {sb})"
    | .contains => pure s!"(INSTR({sa}, {sb}) > 0)"
  | .fn name args => do
    let sArgs ← args.mapM (renderFlinkExpr colRef · useCypherUdfs)
    match name, args, sArgs with
    | "__flink_cast_str", [_], [a] => pure s!"CAST({a} AS STRING)"
    | "date_trunc", [.lit (.string u), _], [_, a] => pure s!"FLOOR({a} TO {u.toUpper})"
    -- Standard Cypher built-in functions lowered directly to stock Flink SQL
    | "toLower", [_], [a] => pure s!"LOWER({a})"
    | "toUpper", [_], [a] => pure s!"UPPER({a})"
    | "log", [_], [a] => pure s!"LN({a})"
    | "log10", [_], [a] => pure s!"LOG10({a})"
    | "regex_match", [_, _], [a, b] => pure s!"REGEXP({a}, {b})"
    | "substring", [_, _], [s, start] => pure s!"SUBSTRING({s}, ({start}) + 1)"
    | "substring", [_, _, _], [s, start, len] => pure s!"SUBSTRING({s}, ({start}) + 1, {len})"
    | "left", [_, _], [s, n] => pure s!"LEFT({s}, {n})"
    | "right", [_, _], [s, n] => pure s!"RIGHT({s}, {n})"
    | "ltrim", [_], [s] => pure s!"LTRIM({s})"
    | "rtrim", [_], [s] => pure s!"RTRIM({s})"
    | "trim", [_], [s] => pure s!"TRIM({s})"
    | "reverse", [_], [s] => pure s!"REVERSE({s})"
    | "replace", [_, _, _], [s, a, b] => pure s!"REPLACE({s}, {a}, {b})"
    | "split", [_, _], [s, d] => pure s!"SPLIT({s}, {d})"
    | "toInteger", [_], [a] => pure s!"CAST({a} AS BIGINT)"
    | "toFloat", [_], [a] => pure s!"CAST({a} AS DOUBLE)"
    | "toString", [_], [a] => pure s!"CAST({a} AS STRING)"
    | "toBoolean", [_], [a] => pure s!"CAST({a} AS BOOLEAN)"
    -- Optional separately-published `flink-cypher-udfs` conformance functions
    | "cypher_subscript", [_, _], [arr, idx] =>
      if useCypherUdfs then pure s!"cypher_subscript({arr}, {idx})"
      else pure s!"ELEMENT_AT({arr}, ({idx}) + 1)"
    | "cypher_slice", [_, _, _], [arr, s, e] =>
      if useCypherUdfs then pure s!"cypher_slice({arr}, {s}, {e})"
      else pure s!"ARRAY_SLICE({arr}, ({s}) + 1, {e})"
    | "cypher_range", _, _ =>
      if useCypherUdfs then pure s!"cypher_range({String.intercalate ", " sArgs})"
      else pure s!"cypher_range({String.intercalate ", " sArgs})"
    | "cypher_in", [_, _], [v, arr] =>
      if useCypherUdfs then pure s!"cypher_in({v}, {arr})"
      else pure s!"ARRAY_CONTAINS({arr}, {v})"
    | "round", [_], [a] =>
      if useCypherUdfs then pure s!"cypher_round({a})"
      else pure s!"ROUND({a})"
    | "haversin", [_], [a] =>
      if useCypherUdfs then pure s!"cypher_haversin({a})"
      else pure s!"((1.0 - COS({a})) / 2.0)"
    | _, _, _ => pure s!"{name}({String.intercalate ", " sArgs})"
  | .array xs => do
    let sXs ← xs.mapM (renderFlinkExpr colRef · useCypherUdfs)
    pure s!"ARRAY[{String.intercalate ", " sXs}]"
  | .countStar | .agg _ _ => throw "aggregate expression outside Flink aggregation operator"
  | .exists _ | .sub _ => throw "subquery expression is not supported inside Flink operator"

/-- A millisecond duration as a Flink SQL interval literal. Flink's parser has no MILLISECOND
unit, and a plain `SECOND` field is limited to 2 digits, so render `DAY TO SECOND(3)`:
`INTERVAL '0 00:00:30.000' DAY TO SECOND(3)`. -/
def flinkIntervalMs (ms : Int) : String :=
  let n := ms.natAbs
  let pad (k w : Nat) : String := (String.mk (List.replicate (w - (toString k).length) '0')) ++ toString k
  let d := n / 86400000
  let h := n / 3600000 % 24
  let mi := n / 60000 % 60
  let s := n / 1000 % 60
  let f := n % 1000
  s!"INTERVAL '{d} {pad h 2}:{pad mi 2}:{pad s 2}.{pad f 3}' DAY TO SECOND(3)"

/-- Render a `PartialAgg` inside a Flink `SELECT`. -/
def renderPartialAgg (colRef : Nat → String → String) : PartialAgg → Except String String
  | .countStar => pure "COUNT(*)"
  | .count e => do pure s!"COUNT({← renderFlinkExpr colRef e})"
  | .countDistinct e => do pure s!"COUNT(DISTINCT {← renderFlinkExpr colRef e})"
  | .sum e => do pure s!"SUM({← renderFlinkExpr colRef e})"
  | .min e => do pure s!"MIN({← renderFlinkExpr colRef e})"
  | .max e => do pure s!"MAX({← renderFlinkExpr colRef e})"
  | .jsonbObjAgg fields _ => do
    let pairs ← fields.mapM fun (k, e) => do
      let kEsc := k.replace "'" "''"
      pure s!"'{kEsc}' VALUE {← renderFlinkExpr colRef e}"
    pure s!"JSON_ARRAYAGG(JSON_OBJECT({String.intercalate ", " pairs} NULL ON NULL) NULL ON NULL)"
  | .rowArrayAgg _ fields _ => do
    let vals ← fields.mapM fun (_, _, e) => renderFlinkExpr colRef e
    pure s!"ARRAY_AGG(ROW({String.intercalate ", " vals}))"
  | .arrayAgg e => do
    pure s!"ARRAY_AGG({← renderFlinkExpr colRef e})"
  | .filtered inner pred => do
    pure s!"{← renderPartialAgg colRef inner} FILTER (WHERE {← renderFlinkExpr colRef pred})"

/-- Render a projection item, omitting redundant `` `c` AS `c` `` when identity. -/
private def renderProjItem (e : Sql.Expr) (outName : String) (useCypherUdfs : Bool := false) : Except String String := do
  match e with
  | .col 0 0 c =>
    if c == outName then pure (backtick c)
    else pure s!"{backtick c} AS {backtick outName}"
  | _ => pure s!"{← renderFlinkExpr (fun _ c => backtick c) e useCypherUdfs} AS {backtick outName}"

/-- Render a `FlinkPlan` into a clean, flattened Flink SQL `SELECT` query
(collapsing `project(filter(scan))`, `project(scan)`, `filter(scan)`, and
inlining bare `.scan t` as direct `FROM` / `JOIN` table references without
redundant `(SELECT * FROM t)` subquery wrappers). -/
partial def renderFlinkSelect (fp : FlinkPlan) (useCypherUdfs : Bool := false) : Except String String := do
  let renderFrom (alias : String) (child : FlinkPlan) : Except String String :=
    match child with
    | .scan t => pure s!"{backtick t} AS {backtick alias}"
    | _ => do pure s!"({← renderFlinkSelect child useCypherUdfs}) AS {backtick alias}"
  match fp with
  | .scan table => pure s!"SELECT * FROM {backtick table}"
  | .filter pred (.scan table) => do
    let pStr ← renderFlinkExpr (fun _ c => backtick c) pred useCypherUdfs
    pure s!"SELECT * FROM {backtick table} WHERE {pStr}"
  | .filter pred input => do
    let sub ← renderFlinkSelect input useCypherUdfs
    let pStr ← renderFlinkExpr (fun _ c => backtick c) pred useCypherUdfs
    pure s!"SELECT * FROM ({sub}) AS `f_in` WHERE {pStr}"
  | .project items (.scan table) => do
    let projStrs ← items.mapM fun (e, outName) => renderProjItem e outName useCypherUdfs
    pure s!"SELECT {String.intercalate ", " projStrs} FROM {backtick table}"
  | .project items (.filter pred (.scan table)) => do
    let projStrs ← items.mapM fun (e, outName) => renderProjItem e outName useCypherUdfs
    let pStr ← renderFlinkExpr (fun _ c => backtick c) pred useCypherUdfs
    pure s!"SELECT {String.intercalate ", " projStrs} FROM {backtick table} WHERE {pStr}"
  | .project items input => do
    let sub ← renderFlinkSelect input useCypherUdfs
    let projStrs ← items.mapM fun (e, outName) => renderProjItem e outName useCypherUdfs
    pure s!"SELECT {String.intercalate ", " projStrs} FROM ({sub}) AS `p_in`"
  | .temporalJoin isLeft probe buildTable probeTimeCol probeKeys buildKeys extraOn probeOut buildOut => do
    let pFrom ← renderFrom "p" probe
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let pCols := probeOut.map fun (src, dst) => s!"`p`.{backtick src} AS {backtick dst}"
    let bCols := buildOut.map fun (src, dst) => s!"`b`.{backtick src} AS {backtick dst}"
    let pkPreds ← (probeKeys.zip buildKeys).mapM fun (pe, bk) => do
      let ps ← renderFlinkExpr (fun _ c => s!"`p`.{backtick c}") pe useCypherUdfs
      pure s!"{ps} = `b`.{backtick bk}"
    let extraPreds ← extraOn.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`p`.{backtick c}" else s!"`b`.{backtick c}") oe useCypherUdfs
    let onClause := String.intercalate " AND " (pkPreds ++ extraPreds)
    pure s!"SELECT {String.intercalate ", " (pCols ++ bCols)} FROM {pFrom} {joinKw} {backtick buildTable} FOR SYSTEM_TIME AS OF `p`.{backtick probeTimeCol} AS `b` ON {onClause}"
  | .tumbleAgg input timeCol windowSizeMs groupKeys aggs => do
    let tblArg ← match input with
      | .scan t => pure s!"TABLE {backtick t}"
      | _ => do pure s!"TABLE ({← renderFlinkSelect input useCypherUdfs})"
    let winSelect := ["`window_start`", "`window_end`", "`window_time`"]
    let keySelect ← groupKeys.mapM fun (e, outName) => renderProjItem e outName useCypherUdfs
    let aggSelect ← aggs.mapM fun (a, outName) => do
      pure s!"{← renderPartialAgg (fun _ c => backtick c) a} AS {backtick outName}"
    let keyGrp ← groupKeys.mapM fun (e, _) => renderFlinkExpr (fun _ c => backtick c) e useCypherUdfs
    let grpCols := winSelect ++ keyGrp
    pure s!"SELECT {String.intercalate ", " (winSelect ++ keySelect ++ aggSelect)} FROM TABLE(TUMBLE({tblArg}, DESCRIPTOR({backtick timeCol}), {flinkIntervalMs (windowSizeMs)})) GROUP BY {String.intercalate ", " grpCols}"
  | .upsertAgg input groupKeys aggs => do
    let fromClause ← match input with
      | .scan t => pure (backtick t)
      | .filter pred (.scan t) => do
        let pStr ← renderFlinkExpr (fun _ c => backtick c) pred useCypherUdfs
        pure s!"{backtick t} WHERE {pStr}"
      | _ => do pure s!"({← renderFlinkSelect input useCypherUdfs}) AS `u_in`"
    let aggSelect ← aggs.mapM fun (a, outName) => do
      pure s!"{← renderPartialAgg (fun _ c => backtick c) a} AS {backtick outName}"
    if groupKeys.isEmpty then
      let sel := "CAST(1 AS BIGINT) AS `__pk`" :: aggSelect
      pure s!"SELECT {String.intercalate ", " sel} FROM {fromClause}"
    else
      let keySelect ← groupKeys.mapM fun (e, outName) => renderProjItem e outName useCypherUdfs
      let keyGrp ← groupKeys.mapM fun (e, _) => renderFlinkExpr (fun _ c => backtick c) e useCypherUdfs
      pure s!"SELECT {String.intercalate ", " (keySelect ++ aggSelect)} FROM {fromClause} GROUP BY {String.intercalate ", " keyGrp}"
  | .dedup input partitionKeys timeCol keepLast => do
    let fromClause ← match input with
      | .scan t => pure (backtick t)
      | _ => do pure s!"({← renderFlinkSelect input useCypherUdfs}) AS `d_in`"
    let partStr := String.intercalate ", " (partitionKeys.map backtick)
    let dir := if keepLast then "DESC" else "ASC"
    pure s!"SELECT * FROM (SELECT *, ROW_NUMBER() OVER (PARTITION BY {partStr} ORDER BY {backtick timeCol} {dir}) AS `__rn` FROM {fromClause}) AS `d_rn` WHERE `__rn` = 1"
  | .temporalJoinView isLeft probe build probeTimeCol probeKeys buildKeys extraOn probeOut buildOut => do
    let pFrom ← renderFrom "p" probe
    let bSub ← renderFlinkSelect build useCypherUdfs
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let pCols := probeOut.map fun (src, dst) => s!"`p`.{backtick src} AS {backtick dst}"
    let bCols := buildOut.map fun (src, dst) => s!"`b`.{backtick src} AS {backtick dst}"
    let pkPreds ← (probeKeys.zip buildKeys).mapM fun (pe, bk) => do
      let ps ← renderFlinkExpr (fun _ c => s!"`p`.{backtick c}") pe useCypherUdfs
      pure s!"{ps} = `b`.{backtick bk}"
    let extraPreds ← extraOn.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`p`.{backtick c}" else s!"`b`.{backtick c}") oe useCypherUdfs
    let onClause := String.intercalate " AND " (pkPreds ++ extraPreds)
    pure s!"WITH `__ver_view` AS ({bSub}) SELECT {String.intercalate ", " (pCols ++ bCols)} FROM {pFrom} {joinKw} `__ver_view` FOR SYSTEM_TIME AS OF `p`.{backtick probeTimeCol} AS `b` ON {onClause}"
  | .intervalJoin isLeft left right leftTimeCol rightTimeCol lowerMs upperMs leftKeys rightKeys extraOn leftOut rightOut => do
    let lFrom ← renderFrom "l" left
    let rFrom ← renderFrom "r" right
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let lCols := leftOut.map fun (src, dst) => s!"`l`.{backtick src} AS {backtick dst}"
    let rCols := rightOut.map fun (src, dst) => s!"`r`.{backtick src} AS {backtick dst}"
    let keyPreds ← (leftKeys.zip rightKeys).mapM fun (le, re) => do
      let ls ← renderFlinkExpr (fun _ c => s!"`l`.{backtick c}") le useCypherUdfs
      let rs ← renderFlinkExpr (fun _ c => s!"`r`.{backtick c}") re useCypherUdfs
      pure s!"{ls} = {rs}"
    let offsetStr (ms : Int) : String :=
      if ms == 0 then s!"`l`.{backtick leftTimeCol}"
      else if ms > 0 then s!"`l`.{backtick leftTimeCol} + {flinkIntervalMs (ms)}"
      else s!"`l`.{backtick leftTimeCol} - {flinkIntervalMs (-ms)}"
    let timePred := s!"`r`.{backtick rightTimeCol} BETWEEN {offsetStr lowerMs} AND {offsetStr upperMs}"
    let extraPreds ← extraOn.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`l`.{backtick c}" else s!"`r`.{backtick c}") oe useCypherUdfs
    let onClause := String.intercalate " AND " (keyPreds ++ [timePred] ++ extraPreds)
    pure s!"SELECT {String.intercalate ", " (lCols ++ rCols)} FROM {lFrom} {joinKw} {rFrom} ON {onClause}"
  | .streamJoin isLeft left right onPreds leftOut rightOut => do
    let lFrom ← renderFrom "l" left
    let rFrom ← renderFrom "r" right
    let joinKw := if isLeft then "LEFT JOIN" else "JOIN"
    let lCols := leftOut.map fun (src, dst) => s!"`l`.{backtick src} AS {backtick dst}"
    let rCols := rightOut.map fun (src, dst) => s!"`r`.{backtick src} AS {backtick dst}"
    let preds ← onPreds.mapM fun oe =>
      renderFlinkExpr (fun pos c => if pos == 0 then s!"`l`.{backtick c}" else s!"`r`.{backtick c}") oe useCypherUdfs
    let onClause := if preds.isEmpty then "TRUE" else String.intercalate " AND " preds
    pure s!"SELECT {String.intercalate ", " (lCols ++ rCols)} FROM {lFrom} {joinKw} {rFrom} ON {onClause}"
  | .windowAgg input timeCol spec groupKeys aggs => do
    let tblArg ← match input with
      | .scan t => pure s!"TABLE {backtick t}"
      | _ => do pure s!"TABLE ({← renderFlinkSelect input useCypherUdfs})"
    let winSelect := ["`window_start`", "`window_end`", "`window_time`"]
    let keySelect ← groupKeys.mapM fun (e, outName) => renderProjItem e outName useCypherUdfs
    let aggSelect ← aggs.mapM fun (a, outName) => do
      pure s!"{← renderPartialAgg (fun _ c => backtick c) a} AS {backtick outName}"
    let keyGrp ← groupKeys.mapM fun (e, _) => renderFlinkExpr (fun _ c => backtick c) e useCypherUdfs
    let grpCols := winSelect ++ keyGrp
    let tvf := match spec with
      | .tumble sz => s!"TUMBLE({tblArg}, DESCRIPTOR({backtick timeCol}), {flinkIntervalMs (sz)})"
      | .hop slide sz => s!"HOP({tblArg}, DESCRIPTOR({backtick timeCol}), {flinkIntervalMs (slide)}, {flinkIntervalMs (sz)})"
      | .cumulate step sz => s!"CUMULATE({tblArg}, DESCRIPTOR({backtick timeCol}), {flinkIntervalMs (step)}, {flinkIntervalMs (sz)})"
    pure s!"SELECT {String.intercalate ", " (winSelect ++ keySelect ++ aggSelect)} FROM TABLE({tvf}) GROUP BY {String.intercalate ", " grpCols}"
  | .topN input partitionKeys orderBy limit => do
    let fromClause ← match input with
      | .scan t => pure (backtick t)
      | _ => do pure s!"({← renderFlinkSelect input useCypherUdfs}) AS `t_in`"
    let partClause :=
      if partitionKeys.isEmpty then ""
      else s!"PARTITION BY {String.intercalate ", " (partitionKeys.map backtick)} "
    let ordClause := String.intercalate ", " (orderBy.map fun (c, d) =>
      let dir := match d with | .asc => "ASC" | .desc => "DESC"
      s!"{backtick c} {dir}")
    pure s!"SELECT * FROM (SELECT *, ROW_NUMBER() OVER ({partClause}ORDER BY {ordClause}) AS `__rn` FROM {fromClause}) AS `t_rn` WHERE `__rn` <= {limit}"

/-- Wire format for Kafka / Upsert-Kafka sinks and ksqlDB. -/
inductive KafkaFormat where
  | json
  | avro
  | protobuf
  deriving Repr, DecidableEq

def KafkaFormat.flinkFormat : KafkaFormat → String
  | .json => "json"
  | .avro => "avro-confluent"
  | .protobuf => "protobuf"

def KafkaFormat.ksqlFormat : KafkaFormat → String
  | .json => "JSON"
  | .avro => "AVRO"
  | .protobuf => "PROTOBUF"

/-- Flink SQL source connector for streaming/versioned source tables:
- `kafka`: Kafka topic source (`'connector' = 'kafka'`)
- `postgresCdc`: Flink Postgres CDC (`'connector' = 'postgres-cdc'`) consuming PostgreSQL
  WAL via `pgoutput` logical replication. Requires `PRIMARY KEY (...) NOT ENFORCED`. -/
inductive SourceConnector where
  | kafka (bootstrapServers : String := "localhost:9092") (format : KafkaFormat := .json)
  | postgresCdc
      (hostname : String := "localhost")
      (port : Nat := 5432)
      (username : String := "postgres")
      (password : String := "postgres")
      (databaseName : String := "postgres")
      (schemaName : String := "public")
      (slotPrefix : String := "flink_cdc_")
      -- Existing publication shared by every table's slot (`""`: Debezium's default).
      (publication : String := "")
      -- `changelog-mode`: `""` picks `upsert` for keyed tables (legacy); `all` needs
      -- `REPLICA IDENTITY FULL` and gives retractions with before-images, so Flink adds no
      -- `ChangelogNormalize` (a full keyed copy of the table) after the source.
      (changelogMode : String := "")
      (props : List (String × String) := [])
  /-- Kafka topics carrying Debezium-JSON change events with full before-images (written by a
  single-slot Flink CDC pipeline): one replication slot for every table, retract-capable
  changelog without upsert normalization state. Topic is `topicPrefix ++ table`. -/
  | kafkaDebezium
      (bootstrapServers : String)
      (topicPrefix : String)
      (groupId : String)
      (startupMode : String := "earliest-offset")
      (props : List (String × String) := [])
  deriving Repr, DecidableEq

/-- Quote a Flink SQL `WITH (...)` option value. -/
def flinkOptLit (v : String) : String :=
  "'" ++ v.replace "'" "''" ++ "'"

/-- Render `WITH (...)` option lines. -/
def renderWithOpts (opts : List (String × String)) : String :=
  String.intercalate ",\n" (opts.map fun (k, v) => s!"  {flinkOptLit k} = {flinkOptLit v}")

/-- Render a Flink source `CREATE TABLE` DDL from a `Mapping.Table` using `SourceConnector`. -/
def renderFlinkSourceDDLFor (src : SourceConnector) (tbl : Table) : String :=
  let sm := tbl.stream.getD {}
  let directWmCol : Option String := match sm.watermark with
    | some { column := col, metadata := none, computed := none, .. } => some col
    | _ => none
  let colDefs := tbl.columns.map fun c =>
    let nullStr := if c.nullable && !sm.primaryKey.contains c.name then "" else " NOT NULL"
    let tyStr := if directWmCol == some c.name && c.type == .timestamp then "TIMESTAMP(3)" else flinkTypeName c.type
    s!"  {backtick c.name} {tyStr}{nullStr}"
  -- A metadata version time (CDC `op_ts`, TIMESTAMP_LTZ) or computed watermark expression is
  -- exposed as a TIMESTAMP(3) rowtime (Flink WATERMARK requires precision <= 3, and temporal
  -- joins need equal rowtime types; non-rowtime columns keep TIMESTAMP(6) for PG microseconds).
  let mdDefs := match sm.watermark with
    | some { column := col, metadata := some md, .. } =>
      [s!"  {backtick (col ++ "_ltz")} TIMESTAMP_LTZ(3) METADATA FROM '{md}' VIRTUAL",
       s!"  {backtick col} AS CAST({backtick (col ++ "_ltz")} AS TIMESTAMP(3))"]
    | some { column := col, computed := some e, .. } =>
      [s!"  {backtick col} AS CAST({e} AS TIMESTAMP(3))"]
    | _ => []
  let wmDef := match sm.watermark with
    | some wm =>
      if wm.outOfOrdernessMs == 0 then
        [s!"  WATERMARK FOR {backtick wm.column} AS {backtick wm.column}"]
      else
        [s!"  WATERMARK FOR {backtick wm.column} AS {backtick wm.column} - {flinkIntervalMs (wm.outOfOrdernessMs)}"]
    | none => []
  let pkDef := if sm.primaryKey.isEmpty then [] else
    [s!"  PRIMARY KEY ({String.intercalate ", " (sm.primaryKey.map backtick)}) NOT ENFORCED"]
  let body := String.intercalate ",\n" (colDefs ++ mdDefs ++ wmDef ++ pkDef)
  match src with
  | .kafka bootstrapServers fmt =>
    s!"CREATE TABLE {backtick tbl.name} (\n{body}\n) WITH (\n  'connector' = 'kafka',\n  'topic' = '{tbl.name}',\n  'properties.bootstrap.servers' = '{bootstrapServers}',\n  'format' = '{fmt.flinkFormat}'\n);"
  | .kafkaDebezium bootstrapServers topicPrefix groupId startupMode props =>
    let opts : List (String × String) :=
      [("connector", "kafka"),
       ("topic", s!"{topicPrefix}{tbl.name}"),
       ("properties.bootstrap.servers", bootstrapServers),
       ("properties.group.id", groupId),
       ("properties.isolation.level", "read_committed"),
       ("scan.startup.mode", startupMode),
       ("format", "debezium-json")] ++ props
    s!"CREATE TABLE {backtick tbl.name} (\n{body}\n) WITH (\n{renderWithOpts opts}\n);"
  | .postgresCdc hostname port username password dbName schemaName slotPrefix publication changelogMode props =>
    let cmMode := if !changelogMode.isEmpty then changelogMode
      else if sm.kind == .versionedTable && !sm.primaryKey.isEmpty then "upsert" else "all"
    let skipOps := if sm.kind == .appendStream then [("debezium.skipped.operations", "u,d")] else []
    if !publication.isEmpty || !props.isEmpty || !changelogMode.isEmpty || !skipOps.isEmpty then
      let opts : List (String × String) :=
        [("connector", "postgres-cdc"), ("hostname", hostname), ("port", toString port),
         ("username", username), ("password", password), ("database-name", dbName),
         ("schema-name", schemaName), ("table-name", tbl.name),
         ("decoding.plugin.name", "pgoutput"), ("slot.name", s!"{slotPrefix}{tbl.name}"),
         ("debezium.database.server.name", s!"{slotPrefix}{tbl.name}"),
         ("changelog-mode", cmMode)] ++
        (if publication.isEmpty then []
         else [("debezium.publication.name", publication),
               ("debezium.publication.autocreate.mode", "disabled")]) ++ skipOps ++ props
      s!"CREATE TABLE {backtick tbl.name} (\n{body}\n) WITH (\n{renderWithOpts opts}\n);"
    else
    s!"CREATE TABLE {backtick tbl.name} (\n{body}\n) WITH (\n  'connector' = 'postgres-cdc',\n  'hostname' = '{hostname}',\n  'port' = '{port}',\n  'username' = '{username}',\n  'password' = '{password}',\n  'database-name' = '{dbName}',\n  'schema-name' = '{schemaName}',\n  'table-name' = '{tbl.name}',\n  'decoding.plugin.name' = 'pgoutput',\n  'slot.name' = '{slotPrefix}{tbl.name}',\n  'debezium.database.server.name' = '{slotPrefix}{tbl.name}',\n  'changelog-mode' = '{cmMode}'\n);"

/-- Render a Flink source `CREATE TABLE` DDL from a `Mapping.Table` (Kafka shorthand). -/
def renderFlinkSourceDDL (tbl : Table) (connector : String := "kafka") : String :=
  if connector == "postgres-cdc" then
    renderFlinkSourceDDLFor (.postgresCdc) tbl
  else
    let sm := tbl.stream.getD {}
    let colDefs := tbl.columns.map fun c =>
      let nullStr := if c.nullable && !sm.primaryKey.contains c.name then "" else " NOT NULL"
      s!"  {backtick c.name} {flinkTypeName c.type}{nullStr}"
    let wmDef := match sm.watermark with
      | some wm =>
        if wm.outOfOrdernessMs == 0 then
          [s!"  WATERMARK FOR {backtick wm.column} AS {backtick wm.column}"]
        else
          [s!"  WATERMARK FOR {backtick wm.column} AS {backtick wm.column} - {flinkIntervalMs (wm.outOfOrdernessMs)}"]
      | none => []
    let pkDef := if sm.primaryKey.isEmpty then [] else
      [s!"  PRIMARY KEY ({String.intercalate ", " (sm.primaryKey.map backtick)}) NOT ENFORCED"]
    let body := String.intercalate ",\n" (colDefs ++ wmDef ++ pkDef)
    s!"CREATE TABLE {backtick tbl.name} (\n{body}\n) WITH (\n  'connector' = '{connector}'\n);"

/-- Flink SQL runtime execution tuning hints emitted before `BEGIN STATEMENT SET`. -/
structure FlinkTuningConfig where
  miniBatchEnabled : Bool := true
  miniBatchLatency : String := "1 s"
  miniBatchSize : Nat := 5000
  twoPhaseAgg : Bool := true
  sourceIdleTimeout : Option String := some "10 s"
  jdbcFlushMaxRows : Nat := 5000
  jdbcFlushInterval : String := "1s"
  deriving Repr, DecidableEq

/-- Render Flink `SET` runtime hints (mini-batching, local-global two-phase aggregation,
and idle-source watermark timeout). -/
def renderFlinkTuningHints (cfg : FlinkTuningConfig := {}) : List String :=
  let mb := if cfg.miniBatchEnabled then
      [s!"SET 'table.exec.mini-batch.enabled' = 'true';",
       s!"SET 'table.exec.mini-batch.allow-latency' = '{cfg.miniBatchLatency}';",
       s!"SET 'table.exec.mini-batch.size' = '{cfg.miniBatchSize}';"]
    else []
  let tp := if cfg.twoPhaseAgg then
      ["SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';"]
    else []
  let idle := match cfg.sourceIdleTimeout with
    | some t => [s!"SET 'table.exec.source.idle-timeout' = '{t}';"]
    | none => []
  mb ++ tp ++ idle

/-- Target storage & residual query engine paired with Apache Flink SQL:
- `postgres`: Flink JDBC sink → PostgreSQL residual queries
- `icebergDuckdb`: Flink Apache Iceberg v2 sink → DuckDB Iceberg connector residual queries
- `icebergTrino`: Flink Apache Iceberg v2 sink → Trino Iceberg catalog residual queries
- `kafkaKsql`: Flink Kafka / Upsert-Kafka sink → ksqlDB `CREATE STREAM`/`CREATE TABLE` + ksqlDB query. -/
inductive MaterializeTarget where
  | postgres (jdbcUrl : String := "jdbc:postgresql://localhost:5432/postgres")
  | icebergDuckdb (catalogName : String := "iceberg_cat") (warehouse : String := "s3://warehouse/iceberg")
  | icebergTrino (catalogName : String := "iceberg") (schemaName : String := "default") (warehouse : String := "s3://warehouse/iceberg")
  | kafkaKsql (bootstrapServers : String := "localhost:9092") (topicPrefix : String := "") (format : KafkaFormat := .json)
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
Respects Flink connector & storage performance nuances:
- PostgreSQL: `'connector' = 'jdbc'` with batched flush (`sink.buffer-flush.max-rows`, `interval`)
- Apache Iceberg (DuckDB / Trino): `'connector' = 'iceberg'`, `'format-version' = '2'`,
  `'write.upsert.enabled' = 'false'` for append-only sinks (avoiding equality-delete files!),
  `'write.upsert.enabled' = 'true'` only for `upsert`/`retract` sinks, and `PARTITIONED BY (<et>)`
  when an event-time column is present for partition pruning!
- Kafka / ksqlDB: `'connector' = 'kafka'` (no PK clause needed) for append-only streams, or
  `'connector' = 'upsert-kafka'` (with `PRIMARY KEY (...) NOT ENFORCED` and key/value formats)
  for updating sinks. -/
def renderFlinkSinkDDLFor (target : MaterializeTarget) (sink : SinkSpec)
    (tuning : FlinkTuningConfig := {}) (sinkProps : List (String × String) := []) : String :=
  let includePk := match target, sink.changelog with
    | .kafkaKsql _ _ _, .appendOnly => false
    | _, _ => !sink.primaryKey.isEmpty
  let colDefs := sink.columns.map fun c =>
    let nullStr := if c.nullable && !(includePk && sink.primaryKey.contains c.name) then "" else " NOT NULL"
    let flinkTy :=
      if c.sqlType == some "bytea" then "BYTES"
      else match c.sqlType.bind (fun st =>
        sink.udtTypes.find? fun (uName, _) => st == s!"{uName}[]") with
      | some (_, uFields) =>
        let fs := uFields.map fun (fn, ft) => s!"{backtick fn} {flinkTypeName ft}"
        s!"ARRAY<ROW<{String.intercalate ", " fs}>>"
      | none => flinkTypeName c.type
    s!"  {backtick c.name} {flinkTy}{nullStr}"
  let pkDef := if !includePk then [] else
    [s!"  PRIMARY KEY ({String.intercalate ", " (sink.primaryKey.map backtick)}) NOT ENFORCED"]
  let body := String.intercalate ",\n" (colDefs ++ pkDef)
  let partClause := match sink.eventTimeCol with
    | some et => s!"\nPARTITIONED BY ({backtick et})"
    | none => ""
  let icebergUpsert := match sink.changelog with
    | .appendOnly => "false"
    | .upsert _ | .retract => "true"
  match target with
  | .postgres jdbcUrl =>
    let opts : List (String × String) :=
      [("connector", "jdbc"), ("url", jdbcUrl), ("table-name", sink.tableName),
       ("sink.buffer-flush.max-rows", toString tuning.jdbcFlushMaxRows),
       ("sink.buffer-flush.interval", tuning.jdbcFlushInterval)] ++ sinkProps
    s!"CREATE TABLE {backtick sink.tableName} (\n{body}\n) WITH (\n{renderWithOpts opts}\n);"
  | .icebergDuckdb catalogName warehouse =>
    s!"CREATE TABLE {backtick sink.tableName} (\n{body}\n){partClause} WITH (\n  'connector' = 'iceberg',\n  'catalog-name' = '{catalogName}',\n  'warehouse' = '{warehouse}',\n  'format-version' = '2',\n  'write.upsert.enabled' = '{icebergUpsert}'\n);"
  | .icebergTrino catalogName schemaName warehouse =>
    s!"CREATE TABLE {backtick sink.tableName} (\n{body}\n){partClause} WITH (\n  'connector' = 'iceberg',\n  'catalog-name' = '{catalogName}',\n  'catalog-database' = '{schemaName}',\n  'warehouse' = '{warehouse}',\n  'format-version' = '2',\n  'write.upsert.enabled' = '{icebergUpsert}'\n);"
  | .kafkaKsql bootstrapServers topicPrefix fmt =>
    let topic := s!"{topicPrefix}{sink.tableName}"
    let fStr := fmt.flinkFormat
    match sink.changelog with
    | .appendOnly =>
      s!"CREATE TABLE {backtick sink.tableName} (\n{body}\n) WITH (\n  'connector' = 'kafka',\n  'topic' = '{topic}',\n  'properties.bootstrap.servers' = '{bootstrapServers}',\n  'format' = '{fStr}'\n);"
    | .upsert _ | .retract =>
      s!"CREATE TABLE {backtick sink.tableName} (\n{body}\n) WITH (\n  'connector' = 'upsert-kafka',\n  'topic' = '{topic}',\n  'properties.bootstrap.servers' = '{bootstrapServers}',\n  'key.format' = '{fStr}',\n  'value.format' = '{fStr}'\n);"

/-- Render the Flink JDBC sink `CREATE TABLE` DDL for a `SinkSpec` (PostgreSQL shorthand). -/
def renderFlinkSinkDDL (sink : SinkSpec) (jdbcUrl : String := "jdbc:postgresql://localhost:5432/postgres") : String :=
  renderFlinkSinkDDLFor (.postgres jdbcUrl) sink

/-- Render the PostgreSQL `CREATE TABLE` DDL for the materialized sink table.
`TEXT` columns declare `COLLATE "C"` so both `PRIMARY KEY` and secondary B-tree
indexes natively match `Render.lean`'s `::TEXT COLLATE "C"` predicates. -/
def renderPostgresSinkDDL (sink : SinkSpec) : String :=
  let udtPrefix :=
    if sink.udtTypes.isEmpty then ""
    else
      let stmts := sink.udtTypes.map fun (uName, uFields) =>
        let fDefs := uFields.map fun (fn, ft) =>
          let pgTy := if ft == Ty.text then "TEXT COLLATE \"C\"" else pgTypeName ft
          s!"  {pgIdent fn} {pgTy}"
        s!"DROP TYPE IF EXISTS {pgIdent uName} CASCADE;\nCREATE TYPE {pgIdent uName} AS (\n{String.intercalate ",\n" fDefs}\n);"
      String.intercalate "\n" stmts ++ "\n"
  let colDefs := sink.columns.map fun c =>
    let nullStr := if c.nullable && !sink.primaryKey.contains c.name then "" else " NOT NULL"
    let tyStr := match c.sqlType with
      | some t => t
      | none => if c.type == Ty.text then "TEXT COLLATE \"C\"" else pgTypeName c.type
    s!"  {pgIdent c.name} {tyStr}{nullStr}"
  let pkDef := if sink.primaryKey.isEmpty then [] else
    [s!"  PRIMARY KEY ({String.intercalate ", " (sink.primaryKey.map pgIdent)})"]
  let body := String.intercalate ",\n" (colDefs ++ pkDef)
  let extStorage :=
    (sink.columns.filter fun c => c.sqlType == some "bytea").map fun c =>
      s!"\nALTER TABLE {pgIdent sink.tableName} ALTER COLUMN {pgIdent c.name} SET STORAGE EXTERNAL;"
  let coverIdxs :=
    sink.coveringIndexes.map fun (idxName, keyCols, incCols) =>
      let keys := String.intercalate ", " (keyCols.map pgIdent)
      let inc := if incCols.isEmpty then "" else s!" INCLUDE ({String.intercalate ", " (incCols.map pgIdent)})"
      s!"\nCREATE INDEX {pgIdent idxName} ON {pgIdent sink.tableName} ({keys}){inc};"
  s!"{udtPrefix}CREATE TABLE {pgIdent sink.tableName} (\n{body}\n);{String.join extStorage}{String.join coverIdxs}"

private partial def collectSinkIndexSpecs (sink : SinkSpec) (q : Sql.Select) :
    List (Bool × List (String × GraphIR.SortDir)) :=
  let isArrayCol (c : String) : Bool :=
    match sink.columns.find? (·.name == c) with
    | some col => match col.type with | .list _ => true | _ => false
    | none => false
  let rec flattenAnds : Sql.Expr → List Sql.Expr
    | .and a b => flattenAnds a ++ flattenAnds b
    | e => [e]
  match q with
  | .unionAll _ a b => collectSinkIndexSpecs sink a ++ collectSinkIndexSpecs sink b
  | .mk _ items froms filter grp orderBy _ _ =>
    let subSpecs := froms.flatMap fun f =>
      match f with
      | .item (.derived sub) => collectSinkIndexSpecs sink sub
      | .leftJoin its _ => its.flatMap fun it =>
          match it with | .derived sub => collectSinkIndexSpecs sink sub | _ => []
      | _ => []
    let sinkPositions := (indexFroms froms).filterMap fun (pos, f) =>
      match f with
      | .item (.table t) => if t == sink.tableName then some pos else none
      | _ => none
    let hereSpecs : List (Bool × List (String × GraphIR.SortDir)) :=
      if sinkPositions.isEmpty then []
      else
        let allFilterCols := (filter.flatMap collectLevel0Cols ++ (grp.getD []).flatMap collectLevel0Cols).filterMap fun (p, c) =>
          if sinkPositions.contains p then some c else none
        let uniqAllFilterCols := allFilterCols.foldl (fun a c => if a.contains c then a else a ++ [c]) []
        let arrCols := uniqAllFilterCols.filter isArrayCol
        let flatFilters := filter.flatMap flattenAnds
        let eqScalarCols := (flatFilters.filterMap fun e =>
          match e with
          | .cmp .eq (.col 0 p c) rhs =>
            if sinkPositions.contains p && !isArrayCol c && (collectLevel0Cols rhs).isEmpty then some c else none
          | .cmp .eq lhs (.col 0 p c) =>
            if sinkPositions.contains p && !isArrayCol c && (collectLevel0Cols lhs).isEmpty then some c else none
          | _ => none).foldl (fun a c => if a.contains c then a else a ++ [c]) []
        let otherScalarCols := (uniqAllFilterCols.filter fun c => !isArrayCol c && !eqScalarCols.contains c)
        let allScalarFilterCols := eqScalarCols ++ otherScalarCols
        let ordCols : List (String × GraphIR.SortDir) :=
          (orderBy.filterMap fun (ord, dir, _) =>
            match items[ord]? with
            | some (.col 0 p c, _) =>
              if sinkPositions.contains p && !isArrayCol c then some (c, dir) else none
            | _ => none).foldl (fun a (c, d) => if a.any (·.1 == c) then a else a ++ [(c, d)]) []
        let isPkPrefix (cols : List (String × GraphIR.SortDir)) : Bool :=
          !cols.isEmpty && cols.length <= sink.primaryKey.length &&
            (cols.zip sink.primaryKey).all fun ((c, d), pk) => c == pk && d == .asc
        let ginSpecs := arrCols.map fun c => (true, [(c, GraphIR.SortDir.asc)])
        let ordSpec : List (Bool × List (String × GraphIR.SortDir)) :=
          if ordCols.isEmpty then []
          else
            let eqPairs := eqScalarCols.filter (fun c => !ordCols.any (·.1 == c)) |>.map (·, GraphIR.SortDir.asc)
            let combined := eqPairs ++ ordCols
            if isPkPrefix combined then [] else [(false, combined)]
        let filtSpec : List (Bool × List (String × GraphIR.SortDir)) :=
          if allScalarFilterCols.isEmpty then []
          else
            let pairs := allScalarFilterCols.map (·, GraphIR.SortDir.asc)
            if isPkPrefix pairs || !ordSpec.isEmpty && allScalarFilterCols.length == eqScalarCols.length then []
            else [(false, pairs)]
        ginSpecs ++ ordSpec ++ filtSpec
    hereSpecs ++ subSpecs

/-- Emit PostgreSQL secondary `CREATE INDEX IF NOT EXISTS` statements for `sink`:
1. `USING GIN` indexes for array columns (`Ty.list _`) referenced in `WHERE` filters,
2. Order-matching B-tree indexes `(eqScalarCols..., orderCols...)` (or `(orderCols...)` when
   no scalar equality filter is present) so `ORDER BY ... LIMIT K` queries can use an Index Scan
   with early exit and zero `Sort` node,
3. Composite / single-column B-tree indexes for non-leading-PK scalar filter/group columns,
   recursing into derived subqueries (`FROM (SELECT ...)` / `LEFT JOIN (SELECT ...)`). -/
def renderPostgresSinkIndexes (sink : SinkSpec) (queries : List Sql.Select) : List String :=
  if !sink.coveringIndexes.isEmpty then []
  else
  let specs := queries.foldl (fun acc q =>
    (collectSinkIndexSpecs sink q).foldl (fun a sp => if a.contains sp then a else a ++ [sp]) acc) []
  specs.map fun (isGin, cols) =>
    let idxSuffix := String.intercalate "_" (cols.map fun (c, d) => if d == .desc then s!"{c}_desc" else c)
    if isGin then
      let colList := String.intercalate ", " (cols.map fun (c, _) =>
        let isInt4Arr := (sink.columns.find? (·.name == c)).any (·.sqlType == some "integer[]")
        if isInt4Arr then s!"{pgIdent c} gin__int_ops" else pgIdent c)
      s!"CREATE INDEX IF NOT EXISTS {pgIdent s!"idx_{sink.tableName}_{idxSuffix}_gin"} ON {pgIdent sink.tableName} USING GIN ({colList});"
    else
      let colList := String.intercalate ", " (cols.map fun (c, d) =>
        if d == .desc then s!"{pgIdent c} DESC" else pgIdent c)
      s!"CREATE INDEX IF NOT EXISTS {pgIdent s!"idx_{sink.tableName}_{idxSuffix}"} ON {pgIdent sink.tableName} ({colList});"

/-- Render the target-engine DDL / view registration for a materialized sink table:
- `postgres`: `CREATE TABLE ...`
- `icebergDuckdb`: DuckDB `CREATE OR REPLACE VIEW ... AS SELECT * FROM iceberg_scan(...)`
- `icebergTrino`: Trino Iceberg table registration view
- `kafkaKsql`: ksqlDB `CREATE STREAM` (append-only) or `CREATE TABLE` (upsert with `PRIMARY KEY`). -/
def renderTargetSinkDDL (target : MaterializeTarget) (sink : SinkSpec)
    (queries : List Sql.Select := []) : String :=
  match target with
  | .postgres _ =>
    let idxDDLs := renderPostgresSinkIndexes sink queries
    if idxDDLs.isEmpty then renderPostgresSinkDDL sink
    else renderPostgresSinkDDL sink ++ "\n" ++ String.intercalate "\n" idxDDLs
  | .icebergDuckdb _ warehouse =>
    s!"INSTALL iceberg; LOAD iceberg;\nCREATE OR REPLACE VIEW {pgIdent sink.tableName} AS SELECT * FROM iceberg_scan('{warehouse}/{sink.tableName}');"
  | .icebergTrino catalogName schemaName _ =>
    s!"-- Trino reads Iceberg table directly from catalog {catalogName}.{schemaName}\nCREATE OR REPLACE VIEW {pgIdent sink.tableName} AS SELECT * FROM {pgIdent catalogName}.{pgIdent schemaName}.{pgIdent sink.tableName};"
  | .kafkaKsql _ topicPrefix fmt =>
    let topic := s!"{topicPrefix}{sink.tableName}"
    let fStr := fmt.ksqlFormat
    match sink.changelog with
    | .appendOnly =>
      let colDefs := sink.columns.map fun c => s!"  {backtick c.name} {ksqlTypeName c.type}"
      s!"CREATE STREAM {backtick sink.tableName} (\n{String.intercalate ",\n" colDefs}\n) WITH (\n  KAFKA_TOPIC = '{topic}',\n  VALUE_FORMAT = '{fStr}'\n);"
    | .upsert _ | .retract =>
      let colDefs := sink.columns.map fun c =>
        let pkTag := if sink.primaryKey == [c.name] then " PRIMARY KEY" else ""
        s!"  {backtick c.name} {ksqlTypeName c.type}{pkTag}"
      s!"CREATE TABLE {backtick sink.tableName} (\n{String.intercalate ",\n" colDefs}\n) WITH (\n  KAFKA_TOPIC = '{topic}',\n  KEY_FORMAT = '{fStr}',\n  VALUE_FORMAT = '{fStr}'\n);"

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
  | .kafkaKsql _ _ _ => renderKsqlSelect q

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
      postgresSinkDDL := some (renderTargetSinkDDL target sink [sp.postgres])
      postgresQuerySQL := targetSql
    }

/-- Render a complete `SplitPlan` targeting PostgreSQL (default shorthand). -/
def renderSplitPlan (m : Mapping) (sp : SplitPlan) : Except String RenderedSplit :=
  renderSplitPlanFor (.postgres) m sp

end CypherLean.Materialize
