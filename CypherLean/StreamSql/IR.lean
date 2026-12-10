import CypherLean.GraphIR

/-!
# Unified Streaming & Batch SQL IR (`CypherLean.StreamSql.IR`)

A self-contained intermediate representation for Flink SQL, Spark SQL, and
PostgreSQL queries and multi-statement pipelines (`CREATE TABLE`, `CREATE VIEW`,
`INSERT INTO`, `SET`, `SELECT`).

It models:
- Streaming DDL metadata: `WATERMARK FOR col AS expr`, `PRIMARY KEY (...) NOT ENFORCED`,
  computed columns (`col AS expr`), `METADATA FROM ...`, connector `WITH (...)` options,
  Spark `USING <format>` and `TBLPROPERTIES (...)`.
- Streaming query operators:
  - Windowing TVFs (`TUMBLE`, `HOP`, `CUMULATE`, `SESSION`)
  - Legacy group windows (`GROUP BY TUMBLE(...)`, `TUMBLE_START`, `HOP_END`, etc.)
  - Event-time & processing-time temporal joins (`FOR SYSTEM_TIME AS OF`)
  - `MATCH_RECOGNIZE` CEP pattern matching
  - `UNNEST` / `LATERAL VIEW explode`
  - `QUALIFY`, window frames (`ROWS`/`RANGE BETWEEN`), query hints (`/*+ ... */`)
  - `PROCTIME()`, `CURRENT_WATERMARK(...)`, Spark `window(ts, size [, slide])`
-/

namespace CypherLean.StreamSql

/-- SQL dialect for parsing and rendering (symmetric with `CypherLean.Sql.Dialect` + streaming engines). -/
inductive Dialect where
  | flink
  | spark
  | sparkStreaming
  | ksql
  | arroyo
  | feldera
  | postgres
  | duckdb
  | trino
  | clickhouse
  | mysql
  | sqlite
  | snowflake
  | bigquery
  | polars
  | risingwave
  | materialize
  | redshift
  | fabric
  | databricks
  | starrocks
  | doris
  | athena
  | teradata
  deriving BEq, Repr, DecidableEq, Inhabited

def Dialect.ofString? (s : String) : Option Dialect :=
  match s.toLower with
  | "flink" | "flinksql" | "flink_sql" => some .flink
  | "spark" | "sparksql" | "spark_sql" | "spark-batch" | "spark_batch" => some .spark
  | "spark-streaming" | "spark_streaming" | "sparkstreaming" | "sss" => some .sparkStreaming
  | "ksql" | "ksqldb" => some .ksql
  | "arroyo" => some .arroyo
  | "feldera" | "dbsp" => some .feldera
  | "postgres" | "postgresql" | "pg" | "ansi" => some .postgres
  | "duckdb" => some .duckdb
  | "trino" | "presto" => some .trino
  | "clickhouse" | "ch" => some .clickhouse
  | "mysql" | "mariadb" => some .mysql
  | "sqlite" | "sqlite3" => some .sqlite
  | "snowflake" => some .snowflake
  | "bigquery" | "bq" => some .bigquery
  | "polars" => some .polars
  | "risingwave" | "rw" => some .risingwave
  | "materialize" | "mz" => some .materialize
  | "redshift" => some .redshift
  | "fabric" | "tsql" | "mssql" | "sqlserver" => some .fabric
  | "databricks" | "dbx" => some .databricks
  | "starrocks" => some .starrocks
  | "doris" => some .doris
  | "athena" => some .athena
  | "teradata" | "td" => some .teradata
  | _ => none

def Dialect.toString : Dialect → String
  | .flink => "flink"
  | .spark => "spark"
  | .sparkStreaming => "spark-streaming"
  | .ksql => "ksql"
  | .arroyo => "arroyo"
  | .feldera => "feldera"
  | .postgres => "postgres"
  | .duckdb => "duckdb"
  | .trino => "trino"
  | .clickhouse => "clickhouse"
  | .mysql => "mysql"
  | .sqlite => "sqlite"
  | .snowflake => "snowflake"
  | .bigquery => "bigquery"
  | .polars => "polars"
  | .risingwave => "risingwave"
  | .materialize => "materialize"
  | .redshift => "redshift"
  | .fabric => "fabric"
  | .databricks => "databricks"
  | .starrocks => "starrocks"
  | .doris => "doris"
  | .athena => "athena"
  | .teradata => "teradata"

def Dialect.isSpark (d : Dialect) : Bool :=
  d == .spark || d == .sparkStreaming || d == .databricks

def Dialect.usesBackticks (d : Dialect) : Bool :=
  d == .flink || d == .spark || d == .sparkStreaming || d == .databricks || d == .ksql ||
  d == .mysql || d == .starrocks || d == .doris || d == .clickhouse || d == .bigquery

/-- Structured SQL interval literal (e.g. `INTERVAL '5' MINUTE` or `INTERVAL 5 MINUTES`). -/
inductive IntervalUnit where
  | millisecond
  | second
  | minute
  | hour
  | day
  deriving BEq, Repr, DecidableEq, Inhabited

def IntervalUnit.toMs : IntervalUnit → Nat
  | .millisecond => 1
  | .second => 1000
  | .minute => 60000
  | .hour => 3600000
  | .day => 86400000

def IntervalUnit.ofString? (s : String) : Option IntervalUnit :=
  match s.toUpper with
  | "MILLISECOND" | "MILLISECONDS" | "MS" => some .millisecond
  | "SECOND" | "SECONDS" | "SEC" | "SECS" | "S" => some .second
  | "MINUTE" | "MINUTES" | "MIN" | "MINS" | "M" => some .minute
  | "HOUR" | "HOURS" | "HR" | "HRS" | "H" => some .hour
  | "DAY" | "DAYS" | "D" => some .day
  | _ => none

structure IntervalLit where
  amount : Nat
  unit : IntervalUnit
  negative : Bool := false
  deriving BEq, Repr, DecidableEq, Inhabited

def IntervalLit.toMs (iv : IntervalLit) : Nat :=
  iv.amount * iv.unit.toMs

def IntervalLit.toSeconds (iv : IntervalLit) : Nat :=
  iv.toMs / 1000

/-- Portable SQL type representation across Flink, Spark, and PostgreSQL. -/
inductive SqlType where
  | boolean
  | tinyint
  | smallint
  | int
  | bigint
  | float
  | double
  | decimal (precision : Nat) (scale : Nat)
  | string
  | varchar (len? : Option Nat)
  | bytes
  | date
  | time (precision? : Option Nat)
  | timestamp (precision? : Option Nat) (withLtz : Bool := false)
  | array (elem : SqlType)
  | map (key val : SqlType)
  | structType (fields : List (String × SqlType))
  | raw (name : String)
  deriving BEq, Repr, Inhabited

/-- SQL literal value. -/
inductive Lit where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | float (raw : String)
  | string (s : String)
  deriving BEq, Repr, Inhabited

/-- Sort direction. -/
inductive SortDir where
  | asc
  | desc
  deriving BEq, Repr, DecidableEq, Inhabited

/-- NULL ordering. -/
inductive NullsOrder where
  | default
  | first
  | last
  deriving BEq, Repr, DecidableEq, Inhabited

/-- Join kinds across Flink, Spark, and PostgreSQL. -/
inductive JoinKind where
  | inner
  | left
  | right
  | full
  | cross
  | leftSemi
  | leftAnti
  deriving BEq, Repr, DecidableEq, Inhabited

/-- Set operations. -/
inductive SetOp where
  | union
  | unionAll
  | intersect
  | intersectAll
  | except
  | exceptAll
  deriving BEq, Repr, DecidableEq, Inhabited

/-- Windowing TVF kinds. -/
inductive WindowTvfKind where
  | tumble (size : IntervalLit)
  | hop (slide : IntervalLit) (size : IntervalLit)
  | cumulate (step : IntervalLit) (maxSize : IntervalLit)
  | session (gap : IntervalLit)
  deriving BEq, Repr, DecidableEq, Inhabited

/-- Legacy Flink group-window helper functions. -/
inductive LegacyWinFn where
  | tumbleStart | tumbleEnd | tumbleRowtime | tumbleProctime
  | hopStart | hopEnd | hopRowtime | hopProctime
  | cumulateStart | cumulateEnd
  | sessionStart | sessionEnd | sessionRowtime
  deriving BEq, Repr, DecidableEq, Inhabited

/-- Query hint `/*+ NAME(arg1, arg2, ...) */`. -/
structure QueryHint where
  name : String
  args : List String := []
  deriving BEq, Repr, Inhabited

/-- Window frame unit (`ROWS` or `RANGE`). -/
inductive FrameUnit where
  | rows
  | range
  deriving BEq, Repr, DecidableEq, Inhabited

/-- Window frame bound. -/
inductive FrameBound where
  | unboundedPreceding
  | preceding (exprText : String)
  | currentRow
  | following (exprText : String)
  | unboundedFollowing
  deriving BEq, Repr, Inhabited

/-- Window frame specification. -/
structure WindowFrame where
  unit : FrameUnit
  startBound : FrameBound
  endBound? : Option FrameBound := none
  deriving BEq, Repr, Inhabited

/-- `MATCH_RECOGNIZE` output row mode. -/
inductive MatchRowsPerMatch where
  | oneRow
  | allRows
  deriving BEq, Repr, DecidableEq, Inhabited

/-- `MATCH_RECOGNIZE` AFTER MATCH SKIP strategy. -/
inductive MatchSkipTo where
  | pastLastRow
  | toNextRow
  | toFirst (var : String)
  | toLast (var : String)
  deriving BEq, Repr, DecidableEq, Inhabited

/-- A `MATCH_RECOGNIZE` pattern term (e.g., `A`, `B+`, `C*`, `D?`, `(A B)`). -/
inductive PatternTerm where
  | var (name : String)
  | quant (inner : PatternTerm) (q : String) -- "+", "*", "?", "{n}", "{n,m}"
  | seq (terms : List PatternTerm)
  | alt (left right : PatternTerm)
  deriving BEq, Repr, Inhabited

mutual
/-- Unified SQL expression AST. -/
inductive Expr where
  | col (table? : Option String) (name : String)
  | star (table? : Option String)
  | lit (v : Lit)
  | interval (iv : IntervalLit)
  | rawInterval (text : String)
  | cast (e : Expr) (ty : SqlType) (isTry : Bool := false)
  | binOp (op : String) (a b : Expr)
  | unOp (op : String) (a : Expr)
  | isNull (a : Expr) (neg : Bool)
  | isBool (a : Expr) (val : Bool) (neg : Bool)
  | isDistinctFrom (a b : Expr) (neg : Bool)
  | inList (a : Expr) (neg : Bool) (xs : List Expr)
  | inSubquery (a : Expr) (neg : Bool) (q : Query)
  | between (a lo hi : Expr) (neg : Bool)
  | like (a pat : Expr) (icase : Bool) (neg : Bool) (isRegex : Bool := false)
  | caseWhen (scrut? : Option Expr) (arms : List (Expr × Expr)) (els? : Option Expr)
  | exists (q : Query) (neg : Bool := false)
  | subquery (q : Query)
  | arrayLit (xs : List Expr)
  | mapLit (entries : List Expr)
  | tuple (xs : List Expr)
  | subscript (base idx : Expr)
  | fieldAccess (base : Expr) (field : String)
  | fn (name : String) (distinct : Bool) (args : List Expr)
       (filter? : Option Expr) (orderBy : List OrderItem)
       (over? : Option WindowOver)
  | countStar (filter? : Option Expr) (over? : Option WindowOver)
  | proctime
  | currentWatermark (col : Expr)
  | legacyWin (kind : LegacyWinFn) (timeExpr : Expr) (params : List Expr)
  | sparkWindow (timeExpr : Expr) (size : IntervalLit) (slide? : Option IntervalLit)
  | sparkSessionWindow (timeExpr : Expr) (gap : IntervalLit)
  | groupWindow (kind : WindowTvfKind) (timeExpr : Expr)
  | raw (sql : String)
  deriving Inhabited

/-- Window specification `OVER (PARTITION BY ... ORDER BY ... frame)`. -/
structure WindowOver where
  windowName? : Option String := none
  partitionBy : List Expr := []
  orderBy : List OrderItem := []
  frame? : Option WindowFrame := none

/-- ORDER BY item. -/
structure OrderItem where
  expr : Expr
  dir : SortDir := .asc
  nulls : NullsOrder := .default

/-- `MATCH_RECOGNIZE` specification. -/
structure MatchRecognizeSpec where
  partitionBy : List Expr := []
  orderBy : List OrderItem := []
  measures : List (Expr × String) := []
  rowsPerMatch : MatchRowsPerMatch := .oneRow
  afterMatchSkip : MatchSkipTo := .pastLastRow
  pattern : PatternTerm := .var "A"
  within? : Option IntervalLit := none
  defines : List (String × Expr) := []

/-- `FROM` clause relation. -/
inductive Relation where
  | table (name : String) (alias? : Option String) (hints : List QueryHint)
  | derived (lateral : Bool) (query : Query) (alias? : Option String) (colAliases : List String)
  | join (kind : JoinKind) (left right : Relation) (on? : Option Expr) (usingCols : List String)
  /-- Flink temporal join: `probe [LEFT] JOIN buildTable FOR SYSTEM_TIME AS OF asOfExpr ON ...`. -/
  | temporalJoin (kind : JoinKind) (probe : Relation) (buildTable : String)
                 (buildAlias? : Option String) (asOfExpr : Expr) (on? : Option Expr)
  /-- Flink Windowing TVF: `TABLE(TUMBLE/HOP/CUMULATE/SESSION(TABLE input, DESCRIPTOR(timeCol), ...))`. -/
  | windowTvf (kind : WindowTvfKind) (input : Relation) (timeCol : String)
              (partitionCols : List String) (alias? : Option String)
  /-- Flink `MATCH_RECOGNIZE` CEP operator. -/
  | matchRecognize (input : Relation) (spec : MatchRecognizeSpec) (alias? : Option String)
  /-- Table-valued function / `UNNEST` / Spark `LATERAL VIEW explode(...)`. -/
  | tableFunc (lateral : Bool) (outer : Bool) (name : String) (args : List Expr)
              (withOrdinality : Bool) (alias? : Option String)
              (colAliases : List String)
  deriving Inhabited

/-- Common Table Expression (`WITH name (cols) AS (query)`). -/
structure Cte where
  name : String
  colNames : List String := []
  query : Query

/-- Named `WINDOW w AS (...)` clause item. -/
structure NamedWindow where
  name : String
  spec : WindowOver

/-- Core `SELECT` or set-operation query. -/
inductive Query where
  | select
      (ctes : List Cte)
      (recursive : Bool)
      (hints : List QueryHint)
      (distinct : Bool)
      (distinctOn : List Expr)
      (items : List (Expr × Option String))
      (froms : List Relation)
      (where? : Option Expr)
      (groupBy : List Expr)
      (having? : Option Expr)
      (qualify? : Option Expr)
      (windows : List NamedWindow)
      (orderBy : List OrderItem)
      (limit? : Option Expr)
      (offset? : Option Expr)
  | setOp
      (op : SetOp)
      (left right : Query)
      (orderBy : List OrderItem)
      (limit? : Option Expr)
      (offset? : Option Expr)
  | values (rows : List (List Expr))
  deriving Inhabited
end

instance : Inhabited WindowOver := ⟨{}⟩
instance : Inhabited OrderItem := ⟨{ expr := .lit .null }⟩
instance : Inhabited MatchRecognizeSpec := ⟨{}⟩
instance : Inhabited Cte := ⟨{ name := "", query := default }⟩
instance : Inhabited NamedWindow := ⟨{ name := "", spec := {} }⟩

/-- Column definition inside `CREATE TABLE`. -/
inductive ColumnDef where
  | physical (name : String) (ty : SqlType) (notNull : Bool := false)
  | computed (name : String) (expr : Expr)
  | metadata (name : String) (ty : SqlType) (fromKey? : Option String := none) (isVirtual : Bool := false)
  deriving Inhabited

/-- Watermark declaration: `WATERMARK FOR col AS expr`. -/
structure WatermarkDef where
  column : String
  expr : Expr
  deriving Inhabited

/-- Foreign key declaration inside `CREATE TABLE`. -/
structure ForeignKeyDef where
  cols : List String
  refTable : String
  refCols : List String := []
  notEnforced : Bool := false
  deriving Inhabited, Repr

/-- `CREATE TABLE` statement (Flink, Spark, Postgres, Snowflake, BigQuery, ClickHouse, Polars, etc.). -/
structure CreateTableStmt where
  temporary : Bool := false
  orReplace : Bool := false
  ifNotExists : Bool := false
  name : String
  columns : List ColumnDef := []
  watermark? : Option WatermarkDef := none
  primaryKey : List String := []
  pkNotEnforced : Bool := false
  uniqueKeys : List (List String) := []
  foreignKeys : List ForeignKeyDef := []
  checkExprs : List Expr := []
  partitionBy : List String := []
  clusterBy : List String := []
  engine? : Option String := none
  usingFormat? : Option String := none
  withOptions : List (String × String) := []
  tblProperties : List (String × String) := []
  asQuery? : Option Query := none
  deriving Inhabited

/-- `CREATE VIEW` statement. -/
structure CreateViewStmt where
  temporary : Bool := false
  orReplace : Bool := false
  ifNotExists : Bool := false
  name : String
  colNames : List String := []
  query : Query
  deriving Inhabited

/-- `INSERT INTO / OVERWRITE` statement. -/
structure InsertStmt where
  overwrite : Bool := false
  target : String
  partitionSpec : List (String × Option Expr) := []
  targetCols : List String := []
  query : Query
  onConflict? : Option String := none
  deriving Inhabited

/-- `UPDATE` statement (standard `UPDATE ... SET ... [FROM ...] [WHERE ...]`,
MySQL `UPDATE ... JOIN ... SET`, `MERGE INTO ... WHEN MATCHED THEN UPDATE`,
or ClickHouse `ALTER TABLE ... UPDATE`). -/
structure UpdateStmt where
  table : String
  alias? : Option String := none
  assignments : List (String × Expr) := []
  fromRel? : Option Relation := none
  where? : Option Expr := none
  deriving Inhabited

/-- `DELETE` statement (standard `DELETE FROM ... [USING ...] [WHERE ...]`,
MySQL `DELETE ... FROM ... JOIN ...`, or ClickHouse `ALTER TABLE ... DELETE`). -/
structure DeleteStmt where
  table : String
  alias? : Option String := none
  usingRel? : Option Relation := none
  where? : Option Expr := none
  deriving Inhabited

/-- Top-level SQL statement in a Flink / Spark / PostgreSQL / Warehouse script. -/
inductive Stmt where
  | createTable (s : CreateTableStmt)
  | createView (s : CreateViewStmt)
  | insertInto (s : InsertStmt)
  | updateStmt (s : UpdateStmt)
  | deleteStmt (s : DeleteStmt)
  | setOption (key : String) (val : String)
  | query (q : Query)
  | comment (text : String)
  deriving Inhabited

/-- A multi-statement SQL script. -/
abbrev Script := List Stmt

end CypherLean.StreamSql
