import CypherLean.GraphIR
import CypherLean.Mapping
import CypherLean.StreamSql.IR
import CypherLean.StreamSql.Parser
import CypherLean.StreamSql.Render
import CypherLean.Unified.Bridge

/-!
# Elaborate `StreamSql.IR` (Flink / Spark / Spark Streaming / Postgres) → Unified `GraphIR.Plan`

Consumes parsed `StreamSql.IR` queries and multi-statement scripts (`CREATE TABLE` DDL +
`SELECT` / `INSERT INTO`) and elaborates them into the exact same `GraphIR.Plan` +
`Mapping` representation used by Cypher, Gremlin, and SPARQL:
- `CREATE TABLE` with `WATERMARK` / `PRIMARY KEY` → `Mapping.Table` with `StreamMeta`
- `FROM tbl` → `GraphIR.Node.tableScan`
- `FROM TABLE(TUMBLE/HOP/CUMULATE/SESSION(...))` + `GROUP BY` → `GraphIR.Node.streamWindowAgg`
- Spark `GROUP BY window(ts, size [, slide])` / `session_window(ts, gap)` → `GraphIR.Node.streamWindowAgg`
- `FOR SYSTEM_TIME AS OF` → `GraphIR.Node.streamTemporalJoin`
- Interval-bounded stream joins → `GraphIR.Node.streamIntervalJoin`
- Regular joins → `GraphIR.Node.streamJoin`
- `ROW_NUMBER() ... = 1` / `<= k` (including Spark `QUALIFY`) → `GraphIR.Node.streamDedup` / `streamTopN`
- `MATCH_RECOGNIZE` → `GraphIR.Node.streamMatchRecognize`
- `UNNEST` / `LATERAL VIEW explode` → `GraphIR.Node.graphUnwind`
- `WHERE` → `GraphIR.Node.graphFilter`
- `GROUP BY` (unwindowed) → `GraphIR.Node.graphAggregate`
- `SELECT` → `GraphIR.Node.graphProject` + `GraphIR.Node.graphReturn`
- `DISTINCT`, `ORDER BY`, `LIMIT`/`OFFSET`, `UNION [ALL]` → `graphDistinct`, `graphSort`, `graphSlice`, `graphUnion`
-/

namespace CypherLean.Unified

open CypherLean GraphIR StreamSql

/-! ## Dialect & Type Helpers -/

def streamDialectToLanguage : StreamSql.Dialect → GraphIR.Language
  | .flink => .flink
  | .spark => .spark
  | .sparkStreaming => .sparkStreaming
  | .ksql => .ksql
  | .arroyo => .arroyo
  | .feldera => .feldera
  | .postgres => .postgres
  | .duckdb => .duckdb
  | .trino => .trino
  | .clickhouse => .clickhouse
  | .mysql => .mysql
  | .sqlite => .sqlite
  | .snowflake => .snowflake
  | .bigquery => .bigquery
  | .polars => .polars
  | .risingwave => .risingwave
  | .materialize => .materialize
  | .redshift => .redshift
  | .fabric => .fabric
  | .databricks => .databricks
  | .starrocks => .starrocks
  | .doris => .doris
  | .athena => .athena
  | .teradata => .teradata

def sqlTypeToTy : StreamSql.SqlType → Ty
  | .boolean => .boolean
  | .tinyint | .smallint | .int | .bigint => .int64
  | .float | .double => .double
  | .decimal _ 0 => .int64
  | .decimal _ _ => .double
  | .string | .varchar _ | .bytes | .raw _ => .text
  | .date => .date
  | .time _ | .timestamp _ _ => .timestamp
  | .array elem => .list (sqlTypeToTy elem)
  | .map _ _ | .structType _ => .jsonb

private def extractWatermarkMs : StreamSql.Expr → Nat
  | .binOp "-" _ (.interval iv) => iv.toMs
  | .binOp "+" _ (.interval iv) => iv.toMs
  | _ => 0

private def extractIntLit : StreamSql.Expr → Option Int
  | .lit (.int n) => some n
  | .unOp "-" (.lit (.int n)) => some (-n)
  | _ => none

private def extractStrLit : StreamSql.Expr → Option String
  | .lit (.string s) => some s
  | _ => none

private def parseCheckOp : String → Option CheckOp
  | "=" => some .eq
  | "<>" | "!=" => some .ne
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | _ => none

private def flipCheckOp : CheckOp → CheckOp
  | .eq => .eq
  | .ne => .ne
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le

private partial def extractCheckConstraintsFromExpr : StreamSql.Expr → List CheckConstraint
  | .binOp op a b =>
    let opU := op.toUpper
    if opU == "AND" then
      extractCheckConstraintsFromExpr a ++ extractCheckConstraintsFromExpr b
    else
      match parseCheckOp op with
      | some cop =>
        match a, extractIntLit b with
        | .col _ c, some n => [.intCmp c cop n]
        | _, _ =>
          match extractIntLit a, b with
          | some n, .col _ c => [.intCmp c (flipCheckOp cop) n]
          | _, _ =>
            if cop == .ne then
              match a, extractStrLit b with
              | .col _ c, some s => [.strNeq c s]
              | _, _ =>
                match extractStrLit a, b with
                | some s, .col _ c => [.strNeq c s]
                | _, _ => []
            else []
      | none => []
  | .between (.col _ c) lo hi false =>
    match extractIntLit lo, extractIntLit hi with
    | some n1, some n2 => [.intCmp c .ge n1, .intCmp c .le n2]
    | _, _ => []
  | .inList (.col _ c) false xs =>
    let strs := xs.filterMap extractStrLit
    if strs.length == xs.length && !strs.isEmpty then [.strIn c strs] else []
  | _ => []

/-- Extract a `Mapping` (tables, `StreamMeta`, `NodeMapping`s from PKs, `EdgeMapping`s from FKs,
`CheckConstraint`s from `CHECK (...)`, and columnar `indexes` from `PRIMARY KEY`/`UNIQUE`/`CLUSTER BY`/`ORDER BY`/`PARTITION BY`)
from `CREATE TABLE` DDLs in a `StreamSql.Script` (Postgres, Snowflake, BigQuery, ClickHouse, Polars, etc.). -/
def extractMappingFromScript (script : StreamSql.Script)
    (base : Mapping := { tables := [], nodes := [], edges := [], computed := [] }) : Mapping :=
  let createStmts : List CreateTableStmt := script.filterMap fun
    | .createTable ct => some ct
    | _ => none
  let ddlTables : List Table := createStmts.map fun ct =>
    let cols : List Column := ct.columns.filterMap fun
      | .physical n ty notNull =>
        let isPk := ct.primaryKey.contains n
        some { name := n, type := sqlTypeToTy ty, nullable := !(notNull || isPk) }
      | .metadata n ty _ _ => some { name := n, type := sqlTypeToTy ty, nullable := true }
      | .computed _ _ => none
    let wmSpec : Option WatermarkSpec := ct.watermark?.map fun w =>
      { column := w.column, outOfOrdernessMs := extractWatermarkMs w.expr }
    let kind : TableKind :=
      if !ct.primaryKey.isEmpty then .versionedTable
      else if wmSpec.isSome then .appendStream
      else .static
    let idxCandidates : List (List String) :=
      ([ct.primaryKey] ++ ct.uniqueKeys ++ [ct.clusterBy, ct.partitionBy]).filter (!·.isEmpty)
    let sm : StreamMeta :=
      { kind := kind, primaryKey := ct.primaryKey, watermark := wmSpec, indexes := idxCandidates }
    let checks : List CheckConstraint := ct.checkExprs.flatMap extractCheckConstraintsFromExpr
    let colIndexes : List ColumnarIndexSpec :=
      (if !ct.primaryKey.isEmpty then [{ name := s!"{ct.name}_pk", kind := .btree, columns := ct.primaryKey }] else []) ++
      (if !ct.clusterBy.isEmpty then [{ name := s!"{ct.name}_sort", kind := .zoneMap, columns := ct.clusterBy }] else [])
    let cm : Option ColumnarMeta :=
      if ct.clusterBy.isEmpty && ct.partitionBy.isEmpty && colIndexes.isEmpty then none
      else some { sortKey := ct.clusterBy, partitionKey := ct.partitionBy, indexes := colIndexes }
    { name := ct.name, columns := cols, stream := some sm, checkConstraints := checks, columnar := cm }
  let existingTableNames := base.tables.map (·.name)
  let mergedTables := base.tables ++ ddlTables.filter fun t => !existingTableNames.contains t.name
  -- Harvest NodeMappings from PRIMARY KEY / UNIQUE constraints so CandidateKeys,
  -- JoinElim, LeftJoinElim, GroupByElim, and DistinctTopK fire automatically.
  let existingNodeTables := base.nodes.map (·.table)
  let harvestedNodes : List NodeMapping := createStmts.filterMap fun ct =>
    if existingNodeTables.contains ct.name then none
    else
      -- ClickHouse MergeTree PRIMARY KEY is a sparse sorting index, NOT a uniqueness constraint;
      -- only harvest MergeTree uniqueness from explicit UNIQUE constraints (or explicit Mapping).
      let isNonUniqueMergeTree :=
        match ct.engine? with
        | some eng => (eng.toLower.splitOn "mergetree").length > 1
        | none => false
      let keyCols :=
        if !ct.primaryKey.isEmpty && !isNonUniqueMergeTree && !ct.pkNotEnforced then ct.primaryKey
        else match ct.uniqueKeys with | k :: _ => k | [] => []
      if keyCols.isEmpty then none
      else
        let props := ct.columns.filterMap fun
          | .physical n _ _ => some (n, n)
          | _ => none
        some { label := ct.name, table := ct.name, key := keyCols, properties := props }
  let allNodes := base.nodes ++ harvestedNodes
  let nodeByTable (tbl : String) : Option NodeMapping := allNodes.find? (·.table == tbl)
  -- Harvest EdgeMappings from FOREIGN KEY constraints (2-FK join tables or 1-FK child->parent).
  let existingEdgeTables := base.edges.map (·.table)
  let harvestedEdges : List EdgeMapping := createStmts.flatMap fun ct =>
    if existingEdgeTables.contains ct.name then []
    else match ct.foreignKeys with
      | [fk1, fk2] =>
        match nodeByTable fk1.refTable, nodeByTable fk2.refTable with
        | some n1, some n2 =>
          let idCols := if !ct.primaryKey.isEmpty then ct.primaryKey else fk1.cols ++ fk2.cols
          let props := ct.columns.filterMap fun
            | .physical n _ _ =>
              if fk1.cols.contains n || fk2.cols.contains n then none else some (n, n)
            | _ => none
          [{ relationship := ct.name.toUpper, table := ct.name,
             sourceLabel := n1.label, targetLabel := n2.label,
             sourceKey := fk1.cols, targetKey := fk2.cols,
             id := idCols, properties := props }]
        | _, _ => []
      | fks =>
        fks.filterMap fun fk =>
          match nodeByTable ct.name, nodeByTable fk.refTable with
          | some srcN, some dstN =>
            let idCols := if !ct.primaryKey.isEmpty then ct.primaryKey else fk.cols
            some { relationship := s!"{ct.name}__{fk.refTable}".toUpper, table := ct.name,
                   sourceLabel := srcN.label, targetLabel := dstN.label,
                   sourceKey := srcN.key, targetKey := fk.cols,
                   id := idCols, properties := [] }
          | _, _ => none
  { base with tables := mergedTables, nodes := allNodes, edges := base.edges ++ harvestedEdges }

/-- Render a structured summary of all harvested constraints and columnar storage metadata
from a parsed `StreamSql.Script`. -/
def formatHarvestedConstraints (script : StreamSql.Script) : String :=
  let lines := script.flatMap fun
    | .createTable ct =>
      let hdr := s!"TABLE {ct.name}" ++ (match ct.engine? with | some e => s!" [ENGINE={e}]" | none => "")
      let nnCols := ct.columns.filterMap fun
        | .physical n _ true => some n
        | .physical n _ false => if ct.primaryKey.contains n then some n else none
        | _ => none
      let pkLine := if ct.primaryKey.isEmpty then []
        else [s!"  PRIMARY KEY ({String.intercalate ", " ct.primaryKey})"]
      let nnLine := if nnCols.isEmpty then []
        else [s!"  NOT NULL ({String.intercalate ", " nnCols})"]
      let ukLines := ct.uniqueKeys.map fun ks =>
        s!"  UNIQUE ({String.intercalate ", " ks})"
      let fkLines := ct.foreignKeys.map fun fk =>
        let rcs := if fk.refCols.isEmpty then "" else s!"({String.intercalate ", " fk.refCols})"
        s!"  FOREIGN KEY ({String.intercalate ", " fk.cols}) REFERENCES {fk.refTable}{rcs}"
      let clLine := if ct.clusterBy.isEmpty then []
        else [s!"  CLUSTER/ORDER BY ({String.intercalate ", " ct.clusterBy})"]
      let ptLine := if ct.partitionBy.isEmpty then []
        else [s!"  PARTITION BY ({String.intercalate ", " ct.partitionBy})"]
      [hdr] ++ pkLine ++ nnLine ++ ukLines ++ fkLines ++ clLine ++ ptLine
    | _ => []
  String.intercalate "\n" lines

/-! ## Expression Elaboration (`StreamSql.Expr` → `GraphIR.Expr`) -/

def streamLitToGraphLit : StreamSql.Lit → GraphIR.Lit
  | .null => .null
  | .bool b => .bool b
  | .int n => .int n
  | .float raw =>
    -- Encode simple decimal/int string or 0.0 bits cleanly
    match raw.toInt? with
    | some n => .int n
    | none => .string raw
  | .string s => .string s

private def binOpToGraph? (op : String) : Option GraphIR.BinaryOp :=
  match op.toUpper with
  | "=" => some .eq
  | "<>" | "!=" => some .neq
  | "<" => some .lt
  | "<=" => some .lte
  | ">" => some .gt
  | ">=" => some .gte
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "/" => some .div
  | "AND" => some .and
  | "OR" => some .or
  | _ => none

partial def elabStreamExpr : StreamSql.Expr → GraphIR.Expr
  | .col none name => .binding name
  | .col (some tbl) name => .property tbl name .nullOnMissing
  | .star none => .call "__star" []
  | .star (some tbl) => .call "__star" [.binding tbl]
  | .lit v => .lit (streamLitToGraphLit v)
  | .interval iv => .call "interval_ms" [.lit (.int (Int.ofNat iv.toMs))]
  | .rawInterval txt => .call "interval_raw" [.lit (.string txt)]
  | .cast e ty _ => .call "cast" [elabStreamExpr e, .lit (.string (StreamSql.Render.renderSqlType .flink ty))]
  | .binOp op a b =>
    match op.toUpper, a, b with
    | "=", .lit (.int x), .lit (.int y) => .lit (.bool (x == y))
    | "<>", .lit (.int x), .lit (.int y) | "!=", .lit (.int x), .lit (.int y) => .lit (.bool (x != y))
    | "=", .lit (.string x), .lit (.string y) => .lit (.bool (x == y))
    | "<>", .lit (.string x), .lit (.string y) | "!=", .lit (.string x), .lit (.string y) => .lit (.bool (x != y))
    | _, _, _ =>
      match binOpToGraph? op with
      | some bop => .binary bop (elabStreamExpr a) (elabStreamExpr b)
      | none => .call op [elabStreamExpr a, elabStreamExpr b]
  | .unOp op a =>
    if op.toUpper == "NOT" then .not (elabStreamExpr a)
    else .call op [elabStreamExpr a]
  | .isNull a false => .isNull (elabStreamExpr a)
  | .isNull a true => .isNotNull (elabStreamExpr a)
  | .isBool a val neg =>
    let base := .binary .eq (elabStreamExpr a) (.lit (.bool val))
    if neg then .not base else base
  | .isDistinctFrom a b neg =>
    let ea := elabStreamExpr a
    let eb := elabStreamExpr b
    if neg then
      -- IS NOT DISTINCT FROM: (a IS NULL AND b IS NULL) OR (a IS NOT NULL AND b IS NOT NULL AND a = b)
      .binary .or
        (.binary .and (.isNull ea) (.isNull eb))
        (.binary .and (.binary .and (.isNotNull ea) (.isNotNull eb)) (.binary .eq ea eb))
    else
      -- IS DISTINCT FROM: (a IS NULL AND b IS NOT NULL) OR (a IS NOT NULL AND b IS NULL) OR (a IS NOT NULL AND b IS NOT NULL AND a <> b)
      .binary .or
        (.binary .or
          (.binary .and (.isNull ea) (.isNotNull eb))
          (.binary .and (.isNotNull ea) (.isNull eb)))
        (.binary .and (.binary .and (.isNotNull ea) (.isNotNull eb)) (.binary .neq ea eb))
  | .inList a neg xs =>
    let mem := .call "cypher_in" [elabStreamExpr a, .list (xs.map elabStreamExpr)]
    if neg then .not mem else mem
  | .between a lo hi neg =>
    let cond := .binary .and (.binary .gte (elabStreamExpr a) (elabStreamExpr lo))
                             (.binary .lte (elabStreamExpr a) (elabStreamExpr hi))
    if neg then .not cond else cond
  | .like a pat _ neg _ =>
    let ea := elabStreamExpr a
    let e := match pat with
      | .lit (.string s) =>
        if s.contains '_' then
          .stringPredicate .contains ea (.lit (.string s))
        else if s.startsWith "%" && s.endsWith "%" && s.length ≥ 2 then
          let inner := (s.drop 1).dropRight 1
          if inner.contains '%' then .stringPredicate .contains ea (.lit (.string s))
          else .stringPredicate .contains ea (.lit (.string inner))
        else if s.endsWith "%" && s.length ≥ 1 then
          let inner := s.dropRight 1
          if inner.contains '%' then .stringPredicate .contains ea (.lit (.string s))
          else .stringPredicate .startsWith ea (.lit (.string inner))
        else if s.startsWith "%" && s.length ≥ 1 then
          let inner := s.drop 1
          if inner.contains '%' then .stringPredicate .contains ea (.lit (.string s))
          else .stringPredicate .endsWith ea (.lit (.string inner))
        else if !s.contains '%' then
          .binary .eq ea (.lit (.string s))
        else
          .stringPredicate .contains ea (.lit (.string s))
      | _ => .stringPredicate .contains ea (elabStreamExpr pat)
    if neg then .not e else e
  | .caseWhen none arms els? =>
    .caseWhen (arms.map fun (c, v) => (elabStreamExpr c, elabStreamExpr v)) (els?.map elabStreamExpr)
  | .caseWhen (some scrut) arms els? =>
    let s := elabStreamExpr scrut
    .caseWhen (arms.map fun (c, v) => (.binary .eq s (elabStreamExpr c), elabStreamExpr v)) (els?.map elabStreamExpr)
  | .arrayLit xs => .list (xs.map elabStreamExpr)
  | .tuple xs => .list (xs.map elabStreamExpr)
  | .fn name _ args _ _ _ =>
    match name.toLower, args with
    | "iff", [c, t, f] | "if", [c, t, f] =>
      .caseWhen [(elabStreamExpr c, elabStreamExpr t)] (some (elabStreamExpr f))
    | "zeroifnull", [x] =>
      .call "coalesce" [elabStreamExpr x, .lit (.int 0)]
    | "safe_divide", [a, b] =>
      let ea := elabStreamExpr a
      let eb := elabStreamExpr b
      .caseWhen [(.binary .eq eb (.lit (.int 0)), .lit .null)] (some (.binary .div ea eb))
    | "startswith", [a, b] | "starts_with", [a, b] =>
      .stringPredicate .startsWith (elabStreamExpr a) (elabStreamExpr b)
    | "endswith", [a, b] | "ends_with", [a, b] =>
      .stringPredicate .endsWith (elabStreamExpr a) (elabStreamExpr b)
    | "contains", [a, b] =>
      .stringPredicate .contains (elabStreamExpr a) (elabStreamExpr b)
    | "div", [a, b] =>
      .binary .div (elabStreamExpr a) (elabStreamExpr b)
    | _, _ =>
      let normName := match name.toLower with
        | "ifnull" | "nvl" => "coalesce"
        | "cardinality" | "array_size" | "array_length" | "char_length" | "character_length" | "length" => "size"
        | "group_concat" | "list_agg" | "listagg" => "string_agg"
        | "grouparray" => "array_agg"
        | "lower" => "toLower"
        | "upper" => "toUpper"
        | "substr" => "substring"
        | other => other
      .call normName (args.map elabStreamExpr)
  | .countStar _ _ => .call "count_star" []
  | .proctime => .call "proctime" []
  | .currentWatermark col => .call "current_watermark" [elabStreamExpr col]
  | .sparkWindow ts sz none =>
    .call "spark_window" [elabStreamExpr ts, .lit (.int (Int.ofNat sz.toMs))]
  | .sparkWindow ts sz (some sl) =>
    .call "spark_window" [elabStreamExpr ts, .lit (.int (Int.ofNat sz.toMs)), .lit (.int (Int.ofNat sl.toMs))]
  | .sparkSessionWindow ts gap =>
    .call "spark_session_window" [elabStreamExpr ts, .lit (.int (Int.ofNat gap.toMs))]
  | .groupWindow kind ts =>
    .call "group_window" [elabStreamExpr ts, .lit (.string (reprStr kind))]
  | .fieldAccess base f =>
    match base with
    | .col _ b => .property b f .nullOnMissing
    | _ => .call "field_access" [elabStreamExpr base, .lit (.string f)]
  | .subscript base idx => .call "subscript" [elabStreamExpr base, elabStreamExpr idx]
  | .raw sql => .call "__raw" [.lit (.string sql)]
  | .inSubquery a _ _ => .call "__in_subquery" [elabStreamExpr a]
  | .exists _ _ => .call "__exists" []
  | .subquery _ => .call "__subquery" []
  | .mapLit xs => .call "map" (xs.map elabStreamExpr)
  | .legacyWin k ts _ => .call (reprStr k) [elabStreamExpr ts]

private def windowTvfKindToUnified : StreamSql.WindowTvfKind → GraphIR.StreamWindowSpec
  | .tumble sz => .tumble sz.toMs
  | .hop sl sz => .hop sl.toMs sz.toMs
  | .cumulate st sz => .cumulate st.toMs sz.toMs
  | .session gap => .session gap.toMs

private def streamSortDirToGraph : StreamSql.SortDir → GraphIR.SortDir
  | .asc => .asc
  | .desc => .desc

private def streamNullsToGraph : StreamSql.NullsOrder → GraphIR.NullsOrder
  | .first => .first
  | .last => .last
  | .default => .providerDefined

private def elabOrderItem (oi : StreamSql.OrderItem) : GraphIR.SortKey :=
  { expr := elabStreamExpr oi.expr
    dir := streamSortDirToGraph oi.dir
    nulls := streamNullsToGraph oi.nulls }

/-! ## Aggregate & Join Helpers -/

private def isAggStreamExpr : StreamSql.Expr → Bool
  | .countStar _ none => true
  | .fn name _ _ _ _ none =>
    ["count", "sum", "avg", "min", "max", "collect_list", "array_agg",
     "uniq", "uniqexact", "grouparray", "group_concat", "list_agg", "string_agg"].contains name.toLower
  | _ => false

private def elabAggCall? (e : StreamSql.Expr) (alias : String) : Option GraphIR.AggCall :=
  match e with
  | .countStar _ none =>
    some { kind := .countRows, alias, arg := none, distinct := false }
  | .fn name distinct args _ _ none =>
    match name.toLower, args with
    | "count", [arg] =>
      some { kind := if distinct then .countDistinct else .countRows, alias,
             arg := some (elabStreamExpr arg), distinct }
    | "uniq", [arg] | "uniqexact", [arg] =>
      some { kind := .countDistinct, alias, arg := some (elabStreamExpr arg), distinct := true }
    | "sum", [arg] => some { kind := .sum, alias, arg := some (elabStreamExpr arg), distinct }
    | "avg", [arg] => some { kind := .avg, alias, arg := some (elabStreamExpr arg), distinct }
    | "min", [arg] => some { kind := .min, alias, arg := some (elabStreamExpr arg), distinct }
    | "max", [arg] => some { kind := .max, alias, arg := some (elabStreamExpr arg), distinct }
    | "collect_list", [arg] | "array_agg", [arg] | "grouparray", [arg] =>
      some { kind := .collectNonNull, alias, arg := some (elabStreamExpr arg), distinct }
    | _, _ => none
  | _ => none

private def defaultItemAlias (e : StreamSql.Expr) (idx : Nat) : String :=
  match e with
  | .col _ n => n
  | .fn n _ _ _ _ _ => n.toLower ++ s!"_{idx}"
  | .countStar _ _ => s!"cnt_{idx}"
  | _ => s!"col_{idx}"

private partial def splitStreamAnd : StreamSql.Expr → List StreamSql.Expr
  | .binOp op a b =>
    if op.toUpper == "AND" then splitStreamAnd a ++ splitStreamAnd b else [.binOp op a b]
  | e => [e]

private def extractColName? : StreamSql.Expr → Option String
  | .col _ n => some n
  | _ => none

/-- Extract `(probeKeys, buildKeys, extraOn)` from a temporal join `ON` predicate. -/
private def splitTemporalJoinOn (buildAlias : String) (on? : Option StreamSql.Expr) :
    List GraphIR.Expr × List String × List GraphIR.Expr :=
  match on? with
  | none => ([], [], [])
  | some e =>
    (splitStreamAnd e).foldl (fun (pks, bks, ex) pred =>
      match pred with
      | .binOp "=" lhs rhs =>
        match lhs, rhs with
        | .col (some ta) ca, .col (some tb) cb =>
          if tb == buildAlias then (pks ++ [.property ta ca .nullOnMissing], bks ++ [cb], ex)
          else if ta == buildAlias then (pks ++ [.property tb cb .nullOnMissing], bks ++ [ca], ex)
          else (pks, bks, ex ++ [elabStreamExpr pred])
        | lhs', .col (some tb) cb =>
          if tb == buildAlias then (pks ++ [elabStreamExpr lhs'], bks ++ [cb], ex)
          else (pks, bks, ex ++ [elabStreamExpr pred])
        | .col (some ta) ca, rhs' =>
          if ta == buildAlias then (pks ++ [elabStreamExpr rhs'], bks ++ [ca], ex)
          else (pks, bks, ex ++ [elabStreamExpr pred])
        | _, _ => (pks, bks, ex ++ [elabStreamExpr pred])
      | _ => (pks, bks, ex ++ [elabStreamExpr pred])) ([], [], [])

/-- Detect a Spark `window(ts, size [, slide])` or `session_window(ts, gap)` or legacy `TUMBLE/HOP`
in `GROUP BY`, returning `(timeCol, StreamWindowSpec)`. -/
private def detectGroupByWindow (groupBy : List StreamSql.Expr) :
    Option (String × GraphIR.StreamWindowSpec) :=
  groupBy.findSome? fun
    | .sparkWindow ts sz none =>
      (extractColName? ts).map fun c => (c, .tumble sz.toMs)
    | .sparkWindow ts sz (some sl) =>
      (extractColName? ts).map fun c => (c, .hop sl.toMs sz.toMs)
    | .sparkSessionWindow ts gap =>
      (extractColName? ts).map fun c => (c, .session gap.toMs)
    | .groupWindow kind ts =>
      (extractColName? ts).map fun c => (c, windowTvfKindToUnified kind)
    | _ => none

/-- Detect a `ROW_NUMBER() OVER (PARTITION BY pk ORDER BY ob) <= k` (or `= 1`) pattern
in `QUALIFY` or an outer `WHERE` over a derived query. -/
private def detectRowNumQualify (qualify : StreamSql.Expr) :
    Option (List String × List GraphIR.SortKey × Nat × Bool) :=
  match qualify with
  | .binOp op (.fn fnName _ _ _ _ (some over)) (.lit (.int k)) =>
    if fnName.toLower == "row_number" && k > 0 then
      let pk := over.partitionBy.filterMap extractColName?
      let ob := over.orderBy.map elabOrderItem
      let isDedup := op == "=" && k == 1
      let isTopN := (op == "<=" || op == "=") && k >= 1
      if isDedup || isTopN then some (pk, ob, k.toNat, isDedup) else none
    else none
  | _ => none

/-! ## Relation & Query Elaboration -/

mutual
partial def elabRelation (rel : StreamSql.Relation) : Except String GraphIR.Node := do
  match rel with
  | .table name alias? _ =>
    pure (.tableScan name (alias?.getD name))
  | .derived _ q _ _ =>
    elabQueryNode false q
  | .temporalJoin kind probe buildTable buildAlias? asOfExpr on? =>
    let pNode ← elabRelation probe
    let bAlias := buildAlias?.getD buildTable
    let probeTimeCol := (extractColName? asOfExpr).getD "ts"
    let (pks, bks, extraOn) := splitTemporalJoinOn bAlias on?
    pure (.streamTemporalJoin (kind == .left) pNode (.tableScan buildTable bAlias)
      probeTimeCol pks bks extraOn [] [])
  | .join kind left right on? _ =>
    let lNode ← elabRelation left
    let rNode ← elabRelation right
    let preds := match on? with
      | some e => (splitStreamAnd e).map elabStreamExpr
      | none => []
    -- Detect event-time interval join pattern: `r.ts BETWEEN l.ts + lo AND l.ts + hi`
    let interval? := preds.findSome? fun (e : GraphIR.Expr) => match e with
      | .binary .and (.binary .gte (.property _ rt _) (.binary .add (.property _ lt _) (.call "interval_ms" [.lit (.int lo)])))
                     (.binary .lte (.property _ _ _)  (.binary .add (.property _ _ _)  (.call "interval_ms" [.lit (.int hi)]))) =>
        some (lt, rt, lo, hi)
      | .binary .and (.binary .gte (.property _ rt _) (.binary .sub (.property _ lt _) (.call "interval_ms" [.lit (.int lo)])))
                     (.binary .lte (.property _ _ _)  (.binary .add (.property _ _ _)  (.call "interval_ms" [.lit (.int hi)]))) =>
        some (lt, rt, -lo, hi)
      | _ => none
    match interval? with
    | some (lt, rt, lo, hi) =>
      pure (.streamIntervalJoin (kind == .left) lNode rNode lt rt lo hi [] [] preds [] [])
    | none =>
      pure (.streamJoin (kind == .left) lNode rNode preds [] [])
  | .windowTvf kind input timeCol _ _ =>
    -- Bare Windowing TVF without outer GROUP BY becomes a degenerate windowAgg preserving input
    let inp ← elabRelation input
    pure (.streamWindowAgg inp timeCol (windowTvfKindToUnified kind) [] [])
  | .matchRecognize input spec _ =>
    let inp ← elabRelation input
    let partBy := spec.partitionBy.map elabStreamExpr
    let ob := spec.orderBy.map elabOrderItem
    let measures := spec.measures.map fun (e, a) => { alias := a, expr := elabStreamExpr e : ProjectionItem }
    let defs := spec.defines.map fun (v, e) => (v, elabStreamExpr e)
    let withinMs := spec.within?.map (·.toMs)
    pure (.streamMatchRecognize inp partBy ob measures (reprStr spec.pattern) withinMs defs)
  | .tableFunc _ outer _ args _ alias? colAliases =>
    let argExpr := match args with | a :: _ => elabStreamExpr a | [] => .lit .null
    let bind := colAliases.head?.getD (alias?.getD "elem")
    pure (.graphUnwind argExpr bind outer .graphOneRow)

partial def elabQueryNode (isTop : Bool) (q : StreamSql.Query) : Except String GraphIR.Node := do
  match q with
  | .setOp op left right _ _ _ =>
    let l ← elabQueryNode isTop left
    let r ← elabQueryNode isTop right
    let all := op == .unionAll || op == .intersectAll || op == .exceptAll
    pure (.graphUnion all .byPosition l r)
  | .values _ =>
    pure .graphOneRow
  | .select _ _ _ distinct _ items froms where? groupBy having? qualify? _ orderBy limit? offset? =>
    -- 1. FROM clause (with special-case detection for Windowing TVF + GROUP BY)
    let (baseNode, tvfWindow?) ← match froms with
      | [] => pure (.graphOneRow, none)
      | [.windowTvf kind inp timeCol _ _] =>
        let inner ← elabRelation inp
        pure (inner, some (timeCol, windowTvfKindToUnified kind))
      | r :: rest =>
        let first ← elabRelation r
        let combined ← rest.foldlM (fun acc r' => do
          let rn ← elabRelation r'
          pure (.streamJoin false acc rn [] [] [])) first
        pure (combined, none)
    -- 2. WHERE filter (elaborate EXISTS / NOT EXISTS / IN / NOT IN subqueries into graphApply)
    let outerAlias? : Option String := match froms with
      | [.table name alias? _] => some (alias?.getD name)
      | _ => none
    let qualifyIfUnqual (alias? : Option String) (e : GraphIR.Expr) : GraphIR.Expr :=
      match alias?, e with
      | some a, .binding c => .property a c .nullOnMissing
      | _, other => other
    let afterWhere ← match where? with
      | none => pure baseNode
      | some w =>
        (splitStreamAnd w).foldlM (fun acc conj => do
          match conj with
          | .exists sub neg =>
            let subNode ← elabQueryNode false sub
            pure (.graphApply (if neg then .anti else .semi) [] [] .null acc subNode)
          | .unOp op (.exists sub false) =>
            if op.toUpper == "NOT" then
              let subNode ← elabQueryNode false sub
              pure (.graphApply .anti [] [] .null acc subNode)
            else
              pure (.graphFilter (elabStreamExpr conj) acc)
          | .inSubquery lhs neg sub =>
            let ea := qualifyIfUnqual outerAlias? (elabStreamExpr lhs)
            let (subBase, innerExpr) ← match sub with
              | .select _ _ _ _ _ ((projExpr, _) :: _) subFroms subWhere? [] none none _ [] none none =>
                let innerAlias? : Option String := match subFroms with
                  | [.table name alias? _] => some (alias?.getD name)
                  | _ => none
                let sb ← match subFroms with
                  | [] => pure .graphOneRow
                  | r :: rest =>
                    let first ← elabRelation r
                    rest.foldlM (fun a r' => do pure (.streamJoin false a (← elabRelation r') [] [] [])) first
                let sbW := match subWhere? with
                  | some sw => .graphFilter (elabStreamExpr sw) sb
                  | none => sb
                pure (sbW, qualifyIfUnqual innerAlias? (elabStreamExpr projExpr))
              | _ =>
                let subNode ← elabQueryNode false sub
                pure (subNode, .binding "_col_0")
            let corrPred : GraphIR.Expr :=
              if neg then
                -- Exact 3-valued SQL NOT IN: `ea = inner OR ea IS NULL OR inner IS NULL`
                -- (NotNullFold + BoolNullSimplify fold away IS NULL terms whenever NOT NULL)
                .binary .or (.binary .eq ea innerExpr)
                  (.binary .or (.isNull ea) (.isNull innerExpr))
              else
                .binary .eq ea innerExpr
            pure (.graphApply (if neg then .anti else .semi) [] [] .null acc (.graphFilter corrPred subBase))
          | other =>
            pure (.graphFilter (elabStreamExpr other) acc)) baseNode
    -- 3. QUALIFY (Spark dedup / Top-N)
    let afterQualify := match qualify?.bind detectRowNumQualify with
      | some (pk, ob, lim, isDedup) =>
        if isDedup then
          let timeCol := match ob.head? with
            | some sk => match sk.expr with | .binding c => c | .property _ c _ => c | _ => "ts"
            | none => "ts"
          let keepLast := match ob.head? with | some sk => sk.dir == .desc | none => true
          .streamDedup afterWhere pk timeCol keepLast
        else
          .streamTopN afterWhere pk ob lim
      | none => afterWhere
    -- 4. Named SELECT items (elide identity `SELECT *` pass-through!)
    let isSelectStar := match items with
      | [(.star none, none)] => true
      | _ => false
    let namedItems : List (StreamSql.Expr × String) :=
      items.zipIdx.map fun ((e, a?), idx) => (e, a?.getD (defaultItemAlias e idx))
    let outFields := namedItems.map Prod.snd
    let hasAggs := !groupBy.isEmpty || namedItems.any (fun (e, _) => isAggStreamExpr e)
    -- 5. Windowed aggregation vs unwindowed aggregation vs projection
    let winSpec? := tvfWindow? <|> detectGroupByWindow groupBy
    let afterAgg : GraphIR.Node :=
      match winSpec? with
      | some (timeCol, wspec) =>
        let aggs := namedItems.filterMap fun (e, a) => elabAggCall? e a
        let gkItems : List ProjectionItem := namedItems.filterMap fun (e, a) =>
          if isAggStreamExpr e then none
          else match e with
            | .col _ "window_start" | .col _ "window_end" | .col _ "window_time" => none
            | .sparkWindow .. | .sparkSessionWindow .. | .groupWindow .. | .legacyWin .. => none
            | _ => some { alias := a, expr := elabStreamExpr e }
        .streamWindowAgg afterQualify timeCol wspec gkItems aggs
      | none =>
        if hasAggs then
          let aggs := namedItems.filterMap fun (e, a) => elabAggCall? e a
          let gkItems : List ProjectionItem := namedItems.filterMap fun (e, a) =>
            if isAggStreamExpr e then none
            else some { alias := a, expr := elabStreamExpr e }
          .graphAggregate gkItems aggs outFields afterQualify
        else if isSelectStar then
          afterQualify
        else
          let projItems := namedItems.map fun (e, a) =>
            { alias := a, expr := elabStreamExpr e : ProjectionItem }
          .graphProject .replaceScope projItems .propagateError afterQualify
    -- 6. HAVING
    let afterHaving := match having? with
      | some h => .graphFilter (elabStreamExpr h) afterAgg
      | none => afterAgg
    -- 7. DISTINCT
    let afterDistinct :=
      if distinct then .graphDistinct outFields .row .notApplicable afterHaving
      else afterHaving
    -- 8. ORDER BY
    let afterSort :=
      if orderBy.isEmpty then afterDistinct
      else .graphSort (orderBy.map elabOrderItem) afterDistinct
    -- 9. OFFSET / LIMIT
    let offNat := match offset? with | some (.lit (.int n)) => n.toNat | _ => 0
    let limNat? := match limit? with | some (.lit (.int n)) => some n.toNat | _ => none
    let afterSlice :=
      if offNat == 0 && limNat?.isNone then afterSort
      else .graphSlice offNat limNat? none afterSort
    -- 10. Top-level RETURN (only at top level, and skip redundant wrapper for `SELECT *`)
    if !isTop || isSelectStar then pure afterSlice
    else pure (.graphReturn outFields .rowSet afterSlice)
end

/-- Elaborate a single `StreamSql.Query` into a unified `GraphIR.Plan`. -/
def elaborateStreamQuery (dialect : StreamSql.Dialect) (q : StreamSql.Query) :
    Except String GraphIR.Plan := do
  let root ← elabQueryNode true q
  pure { policy := Policy.streaming (streamDialectToLanguage dialect), root }

/-- A compiled target in a multi-statement streaming script (`CREATE VIEW`, `INSERT INTO`, or `SELECT`). -/
structure ElaboratedStatement where
  sinkName? : Option String
  isView : Bool
  plan : GraphIR.Plan

/-- Parse a multi-statement Flink / Spark / Spark Streaming / Postgres script and elaborate
ALL `CREATE VIEW`, `INSERT INTO`, and `SELECT` statements alongside the extracted `Mapping`. -/
def parseAndElaborateStreamScript (dialect : StreamSql.Dialect) (sql : String)
    (baseMapping : Mapping := { tables := [], nodes := [], edges := [], computed := [] }) :
    Except String (Mapping × List ElaboratedStatement) := do
  let script ← StreamSql.Parser.parseStreamSql dialect sql
  let mapping := extractMappingFromScript script baseMapping
  let mut out : List ElaboratedStatement := []
  for stmt in script do
    match stmt with
    | .query q =>
      let plan ← elaborateStreamQuery dialect q
      out := out ++ [{ sinkName? := none, isView := false, plan }]
    | .insertInto ins =>
      let plan ← elaborateStreamQuery dialect ins.query
      out := out ++ [{ sinkName? := some ins.target, isView := false, plan }]
    | .createView cv =>
      let plan ← elaborateStreamQuery dialect cv.query
      out := out ++ [{ sinkName? := some cv.name, isView := true, plan }]
    | _ => pure ()
  if out.isEmpty then
    throw "no query/view/insert statement found in StreamSql script"
  pure (mapping, out)

/-- Parse raw Flink SQL / Spark SQL / Spark Streaming SQL / Postgres SQL and elaborate
both its DDL (`Mapping`) and its primary query into a unified `GraphIR.Plan`. -/
def parseAndElaborateStreamSql (dialect : StreamSql.Dialect) (sql : String)
    (baseMapping : Mapping := { tables := [], nodes := [], edges := [], computed := [] }) :
    Except String (Mapping × GraphIR.Plan) := do
  let script ← StreamSql.Parser.parseStreamSql dialect sql
  let mapping := extractMappingFromScript script baseMapping
  let query? := script.findSome? fun
    | .query q => some q
    | .insertInto ins => some ins.query
    | .createView cv => some cv.query
    | _ => none
  match query? with
  | some q =>
    let plan ← elaborateStreamQuery dialect q
    pure (mapping, plan)
  | none => throw "no query statement found in StreamSql script"

end CypherLean.Unified
