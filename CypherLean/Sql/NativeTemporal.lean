import CypherLean.Output
import CypherLean.Cypher.Temporal

/-!
# Native SQL for Cypher dates and local times

SQL text for the Cypher `date`, `localtime`, and `localdatetime` families on
PostgreSQL, DuckDB, and Trino, plus low-level MySQL calendar primitives and SQLite.
The restricted MySQL renderer currently supports validated date literals and mapped
DATE columns only. Temporal representations avoid precision loss:

* a date is the engine's `DATE` (or canonical TEXT on SQLite), built from a day count since 1970-01-01;
* a local time is a BIGINT count of nanoseconds since midnight;
* a local datetime is two BIGINTs, its day count and its nanosecond of the day.

The PostgreSQL, DuckDB, and Trino constructors use integer arithmetic for
calendar work (the civil algorithm behind `Temporal.dateToEpochDays`); those
engines contribute `DATE` conversion and extraction. Constructors check their
components against the engine's reading of a built date where needed and raise
`InvalidArgumentValue` instead of rolling over. MySQL exposes low-level calendar
SQL helpers but does not enable those checked constructors in its scalar profile.
SQLite uses registered `cypher_epoch_*` and `cypher_date_part` helpers for its TEXT dates.
-/

namespace CypherLean.Sql

/-- SQL engines with a native renderer. -/
inductive Dialect where
  | postgres | duckdb | trino | spark | clickhouse | mysql | sqlite
  | snowflake | bigquery | polars
  deriving DecidableEq, Repr

/-- Array syntax is isolated from the rest of the renderer so engines can
replace native arrays with a different representation without touching callers. -/
structure ArrayOps where
  length : String → String
  elementAt : String → String → String
  concat : String → String → String
  /-- None when the dialect has no faithful scalar-expression implementation. -/
  join : Option (String → String → String)
  slice : Option (String → String → String → String)
  indices : Option ((String → String) → String → String)
  isNaN : String → String
  isInf : String → String

/-- SQL syntax choices shared by native SQL subsystems. -/
structure DialectOps where
  integerDivision : String → String → String
  textType : String
  doubleType : String
  bindAll : List (String × String) → String → String
  arrayType : String → String
  structType : List (String × String) → String
  field : String → String → String
  array : ArrayOps

namespace Dialect

def ofString? : String → Option Dialect
  | "postgres" | "postgresql" => some .postgres
  | "duckdb" => some .duckdb
  | "trino" => some .trino
  | "spark" | "sparksql" => some .spark
  | "clickhouse" => some .clickhouse
  | "mysql" => some .mysql
  | "sqlite" | "sqlite3" => some .sqlite
  | "snowflake" => some .snowflake
  | "bigquery" | "bq" => some .bigquery
  | "polars" => some .polars
  | "risingwave" | "rw" | "materialize" | "mz" | "redshift" | "teradata" | "td" | "fabric"
  | "arroyo" | "feldera" | "dbsp" => some .postgres
  | "databricks" | "dbx" => some .spark
  | "starrocks" | "doris" => some .mysql
  | "athena" => some .trino
  | _ => none

def name : Dialect → String
  | .postgres => "PostgreSQL" | .duckdb => "DuckDB" | .trino => "Trino"
  | .spark => "Spark SQL" | .clickhouse => "ClickHouse" | .mysql => "MySQL" | .sqlite => "SQLite"
  | .snowflake => "Snowflake" | .bigquery => "BigQuery" | .polars => "Polars"

/-- The dialect's 64-bit integer SQL type name. -/
def intType : Dialect → String
  | .bigquery => "INT64"
  | .mysql => "SIGNED"
  | _ => "BIGINT"

/-- The dialect's boolean SQL type name. -/
def boolType : Dialect → String
  | .bigquery => "BOOL"
  | .mysql => "UNSIGNED"
  | _ => "BOOLEAN"

/-- Whether the portable renderer encodes `#ord` as a zero-padded VARCHAR/STRING
so `MIN("#ord")` and `ORDER BY "#ord"` work natively without array ordering. -/
def usesStringOrd : Dialect → Bool
  | .snowflake | .bigquery | .polars => true
  | _ => false

private def pgArray : ArrayOps := {
  length := fun a => s!"CARDINALITY({a})",
  elementAt := fun a i => s!"({a})[{i}]",
  concat := fun a b => s!"({a} || {b})",
  join := some fun a sep => s!"array_to_string({a}, {sep})",
  slice := some fun a start count => s!"({a})[{start}:({start}) + ({count}) - 1]",
  indices := some fun len a => s!"ARRAY(SELECT generate_series(1, {len a}))",
  isNaN := fun x => s!"({x} = CAST('NaN' AS DOUBLE PRECISION))",
  isInf := fun x => s!"({x} IN (CAST('Infinity' AS DOUBLE PRECISION), CAST('-Infinity' AS DOUBLE PRECISION)))"
}

private def duckArray : ArrayOps := {
  length := fun a => s!"len({a})",
  elementAt := fun a i => s!"list_extract({a}, {i})",
  concat := fun a b => s!"list_concat({a}, {b})",
  join := some fun a sep => s!"array_to_string({a}, {sep})",
  slice := some fun a start count => s!"list_slice({a}, {start}, ({start}) + ({count}) - 1)",
  indices := some fun len a => s!"range(1, COALESCE({len a}, 0) + 1)",
  isNaN := fun x => s!"isnan({x})",
  isInf := fun x => s!"isinf({x})"
}

private def trinoArray : ArrayOps := {
  length := fun a => s!"cardinality({a})",
  elementAt := fun a i => s!"element_at({a}, {i})",
  concat := fun a b => s!"concat({a}, {b})",
  join := some fun a sep => s!"array_join({a}, {sep})",
  slice := some fun a start count => s!"slice({a}, {start}, {count})",
  indices := some fun len a => s!"(CASE WHEN {len a} > 0 THEN sequence(1, {len a}) ELSE CAST(ARRAY[] AS ARRAY(BIGINT)) END)",
  isNaN := fun x => s!"is_nan({x})",
  isInf := fun x => s!"is_infinite({x})"
}

/-- Recursive CTE capability of the supported SQL profile. Spark, Trino, and
this ClickHouse profile do not enable recursive CTEs. -/
def supportsRecursiveCTE : Dialect → Bool
  | .spark | .clickhouse | .trino | .snowflake | .bigquery | .polars => false
  | _ => true

private def sparkArray : ArrayOps := {
  length := fun a => s!"(CASE WHEN {a} IS NULL THEN NULL ELSE size({a}) END)",
  elementAt := fun a i => s!"try_element_at({a}, TRY_CAST({i} AS INT))",
  concat := fun a b => s!"concat({a}, {b})",
  join := some fun a sep => s!"array_join({a}, {sep})",
  slice := some fun a start count => s!"slice({a}, CAST({start} AS INT), CAST({count} AS INT))",
  indices := some fun len a => s!"(CASE WHEN {len a} > 0 THEN sequence(CAST(1 AS BIGINT), CAST({len a} AS BIGINT)) ELSE CAST(array() AS ARRAY<BIGINT>) END)",
  isNaN := fun x => s!"isnan({x})",
  isInf := fun x => s!"(abs({x}) = CAST('Infinity' AS DOUBLE))"
}

private def clickArray : ArrayOps := {
  length := fun a => s!"length({a})",
  elementAt := fun a i =>
    let index := s!"CAST(({i}) AS Int64)"
    let size := s!"CAST(length({a}) AS Int64)"
    s!"if({index} = 0 OR {index} > {size} OR {index} < -{size}, NULL, arrayElement({a}, {index}))",
  concat := fun a b => s!"arrayConcat({a}, {b})",
  join := some fun a sep => s!"arrayStringConcat({a}, {sep})",
  slice := some fun a start count => s!"arraySlice({a}, {start}, {count})",
  indices := some fun _ a => s!"arrayEnumerate({a})",
  isNaN := fun x => s!"isNaN({x})",
  isInf := fun x => s!"isInfinite({x})"
}

private def sqliteArray : ArrayOps := {
  length := fun a => s!"json_array_length({a})",
  elementAt := fun a i => s!"cypher_list_at({a}, {i})",
  concat := fun a b => s!"cypher_list_concat({a}, {b})",
  join := some fun a sep => s!"cypher_list_join({a}, {sep})",
  slice := some fun a start count => s!"cypher_list_slice({a}, {start}, {count})",
  indices := some fun len a => s!"cypher_range(1, COALESCE({len a}, 0), 1)",
  isNaN := fun _ => "FALSE",
  isInf := fun x => s!"(abs({x}) = 1e999)"
}

private def snowflakeArray : ArrayOps := {
  length := fun a => s!"ARRAY_SIZE({a})",
  elementAt := fun a i => s!"GET({a}, ({i}) - 1)",
  concat := fun a b => s!"ARRAY_CAT({a}, {b})",
  join := some fun a sep => s!"ARRAY_TO_STRING({a}, {sep})",
  slice := some fun a start count => s!"ARRAY_SLICE({a}, ({start}) - 1, ({start}) - 1 + ({count}))",
  indices := some fun len a => s!"ARRAY_GENERATE_RANGE(1, COALESCE({len a}, 0) + 1)",
  isNaN := fun x => s!"({x} = CAST('NaN' AS DOUBLE))",
  isInf := fun x => s!"({x} IN (CAST('inf' AS DOUBLE), CAST('-inf' AS DOUBLE)))"
}

private def bigqueryArray : ArrayOps := {
  length := fun a => s!"ARRAY_LENGTH({a})",
  elementAt := fun a i => s!"({a})[SAFE_ORDINAL({i})]",
  concat := fun a b => s!"ARRAY_CONCAT({a}, {b})",
  join := some fun a sep => s!"ARRAY_TO_STRING({a}, {sep})",
  slice := some fun a start count =>
    s!"ARRAY(SELECT _e FROM UNNEST({a}) AS _e WITH OFFSET AS _o WHERE _o >= ({start}) - 1 AND _o < ({start}) - 1 + ({count}) ORDER BY _o)",
  indices := some fun len a => s!"GENERATE_ARRAY(1, COALESCE({len a}, 0))",
  isNaN := fun x => s!"IS_NAN({x})",
  isInf := fun x => s!"IS_INF({x})"
}

private def polarsArray : ArrayOps := {
  length := fun a => s!"ARRAY_LENGTH({a})",
  elementAt := fun a i => s!"ARRAY_GET({a}, {i})",
  concat := fun a b => s!"ARRAY_CONCAT({a}, {b})",
  join := some fun a sep => s!"ARRAY_TO_STRING({a}, {sep})",
  slice := none,
  indices := none,
  isNaN := fun x => s!"({x} = CAST('NaN' AS DOUBLE))",
  isInf := fun x => s!"(ABS({x}) = CAST('Infinity' AS DOUBLE))"
}

def ops : Dialect → DialectOps
  | .spark => {
      integerDivision := fun a b => s!"({a} DIV {b})", textType := "STRING", doubleType := "DOUBLE",
      bindAll := fun bindings body => bindings.foldr (fun (n, v) inner => s!"element_at(transform(array({v}), {n} -> {inner}), 1)") body,
      arrayType := fun elem => s!"ARRAY<{elem}>",
      structType := fun fields => s!"STRUCT<{String.intercalate ", " (fields.map fun (n, t) => s!"{n}: {t}")}>",
      field := fun s name => s!"({s}).{name}", array := sparkArray }
  | .clickhouse => {
      integerDivision := fun a b => s!"intDiv({a}, {b})", textType := "String", doubleType := "Float64",
      bindAll := fun bindings body => bindings.foldr (fun (n, v) inner => s!"arrayMap({n} -> {inner}, [{v}])[1]") body,
      arrayType := fun elem => s!"Array({elem})",
      structType := fun fields => s!"Tuple({String.intercalate ", " (fields.map fun (n, t) => s!"{n} {t}")})",
      field := fun s name => s!"tupleElement({s}, '{name}')", array := clickArray }
  | .mysql => {
      integerDivision := fun a b => s!"({a} DIV {b})", textType := "CHAR", doubleType := "DOUBLE",
      bindAll := fun bindings body =>
        let columns := String.intercalate ", " (bindings.map fun (n, v) => s!"{v} AS {n}")
        s!"(SELECT {body} FROM LATERAL (SELECT {columns}) AS _binding)",
      arrayType := fun _ => "JSON", structType := fun _ => "JSON",
      field := fun s name => s!"JSON_EXTRACT({s}, '$.{name}')",
      array := {
        length := fun a => s!"JSON_LENGTH({a})",
        elementAt := fun a i => s!"JSON_EXTRACT({a}, CONCAT('$[', ({i}) - 1, ']'))",
        concat := fun a b => s!"JSON_MERGE_PRESERVE({a}, {b})",
        join := none, slice := none, indices := none,
        isNaN := fun _ => "FALSE", isInf := fun _ => "FALSE" } }
  | .sqlite => {
      integerDivision := fun a b => s!"CAST(({a}) / ({b}) AS INTEGER)", textType := "TEXT", doubleType := "REAL",
      bindAll := fun bindings body => bindings.foldr (fun (n, v) inner => s!"(SELECT {inner} FROM (SELECT {v} AS {n}))") body,
      arrayType := fun _ => "TEXT", structType := fun _ => "TEXT",
      field := fun s name => s!"json_extract({s}, '$.{name}')", array := sqliteArray }
  | .postgres => {
      integerDivision := fun a b => s!"({a} / {b})", textType := "TEXT", doubleType := "DOUBLE PRECISION",
      bindAll := fun bindings body =>
        let columns := String.intercalate ", " (bindings.map fun (n, v) => s!"{v} AS {n}")
        let rel := (bindings.head?.map (·.1)).getD "_b"
        s!"(SELECT {body} FROM (SELECT {columns}) AS {rel}_)" ,
      arrayType := fun elem => elem ++ "[]",
      structType := fun fields => s!"STRUCT({String.intercalate ", " (fields.map fun (n, t) => s!"{n} {t}")})",
      field := fun s name => s!"struct_extract({s}, '{name}')", array := pgArray }
  | .duckdb => {
      integerDivision := fun a b => s!"({a} // {b})", textType := "VARCHAR", doubleType := "DOUBLE",
      bindAll := fun bindings body => bindings.foldr (fun (n, v) inner => s!"list_transform([{v}], lambda {n}: {inner})[1]") body,
      arrayType := fun elem => elem ++ "[]",
      structType := fun fields => s!"STRUCT({String.intercalate ", " (fields.map fun (n, t) => s!"{n} {t}")})",
      field := fun s name => s!"struct_extract({s}, '{name}')", array := duckArray }
  | .trino => {
      integerDivision := fun a b => s!"({a} / {b})", textType := "VARCHAR", doubleType := "DOUBLE",
      bindAll := fun bindings body => bindings.foldr (fun (n, v) inner => s!"transform(ARRAY[{v}], {n} -> {inner})[1]") body,
      arrayType := fun elem => s!"ARRAY({elem})",
      structType := fun fields => s!"ROW({String.intercalate ", " (fields.map fun (n, t) => s!"{n} {t}")})",
      field := fun s name => s!"({s}).{name}", array := trinoArray }
  | .snowflake => {
      integerDivision := fun a b => s!"CAST(TRUNC(({a}) / ({b})) AS BIGINT)", textType := "VARCHAR", doubleType := "DOUBLE",
      bindAll := fun bindings body =>
        let columns := String.intercalate ", " (bindings.map fun (n, v) => s!"{v} AS {n}")
        let rel := (bindings.head?.map (·.1)).getD "_b"
        s!"(SELECT {body} FROM (SELECT {columns}) AS {rel}_)",
      arrayType := fun _ => "ARRAY",
      structType := fun _ => "OBJECT",
      field := fun s name => s!"GET({s}, '{name}')", array := snowflakeArray }
  | .bigquery => {
      integerDivision := fun a b => s!"DIV({a}, {b})", textType := "STRING", doubleType := "FLOAT64",
      bindAll := fun bindings body =>
        let columns := String.intercalate ", " (bindings.map fun (n, v) => s!"{v} AS {n}")
        let rel := (bindings.head?.map (·.1)).getD "_b"
        s!"(SELECT {body} FROM (SELECT {columns}) AS {rel}_)",
      arrayType := fun elem => s!"ARRAY<{elem}>",
      structType := fun fields => s!"STRUCT<{String.intercalate ", " (fields.map fun (n, t) => s!"{n} {t}")}>",
      field := fun s name => s!"({s}).{name}", array := bigqueryArray }
  | .polars => {
      integerDivision := fun a b => s!"DIV({a}, {b})", textType := "VARCHAR", doubleType := "DOUBLE",
      bindAll := fun bindings body =>
        let columns := String.intercalate ", " (bindings.map fun (n, v) => s!"{v} AS {n}")
        let rel := (bindings.head?.map (·.1)).getD "_b"
        s!"(SELECT {body} FROM (SELECT {columns}) AS {rel}_)",
      arrayType := fun elem => elem ++ "[]",
      structType := fun fields => s!"STRUCT({String.intercalate ", " (fields.map fun (n, t) => s!"{n} {t}")})",
      field := fun s name => s!"({s}).{name}", array := polarsArray }

/-- Translate SQL-standard quoted tokens to Spark's default parser syntax.
Only quoted tokens are touched: quotes/backslashes inside values are not identifiers. -/
private def sparkTokens : List Char → Nat → List Char
  | [], _ => []
  | '\'' :: '\'' :: cs, 1 => '\\' :: '\'' :: sparkTokens cs 1
  | '"' :: '"' :: cs, 2 => '"' :: sparkTokens cs 2
  | c :: cs, mode =>
    if mode == 1 then
      if c == '\'' then c :: sparkTokens cs 0
      else if c == '\\' then '\\' :: '\\' :: sparkTokens cs 1
      else c :: sparkTokens cs 1
    else if mode == 2 then
      if c == '"' then '`' :: sparkTokens cs 0
      else if c == '`' then '`' :: '`' :: sparkTokens cs 2
      else c :: sparkTokens cs 2
    else if c == '\'' then c :: sparkTokens cs 1
    else if c == '"' then '`' :: sparkTokens cs 2
    else c :: sparkTokens cs 0

def finishSql (d : Dialect) (sql : String) : String :=
  if d == .spark || d == .bigquery then String.mk (sparkTokens sql.toList 0) else sql

end Dialect

namespace NativeTemporal

abbrev M := Except String

def unsupported {α : Type} (d : Dialect) (what : String) : M α :=
  throw s!"unsupported in {d.name}: {what}"

def quote (s : String) : String := "'" ++ s.replace "'" "''" ++ "'"
def cast (s ty : String) : String := s!"CAST({s} AS {ty})"
def bigint (n : Int) : String := cast (toString n) "BIGINT"

/-- SQL type of one physical part of a value of type `t`. Local times and both
parts of a local datetime are BIGINT. -/
def typeName (d : Dialect) : OutputType → M String
  | .int64 | .time | .timestamp => pure d.intType
  | .double => pure d.ops.doubleType
  | .boolean => pure d.boolType
  | .text | .nullLit => pure d.ops.textType
  | .date => pure (if d == .clickhouse then "Date32" else if d == .sqlite then "TEXT" else "DATE")
  | .array elem => do
    if d == .mysql then unsupported d "SQL array"
    match elem with
    | .time | .timestamp => unsupported d "list of local times"
    -- PostgreSQL and BigQuery arrays cannot directly nest ARRAY<ARRAY<T>>.
    | .array _ => if d == .postgres || d == .bigquery then unsupported d "nested list" else do
      let e ← typeName d elem
      pure (d.ops.arrayType e)
    | _ =>
      let e ← typeName d elem
      pure (d.ops.arrayType e)
  | t => unsupported d s!"SQL type {repr t}"

/-- Raise a Cypher runtime error when the row reaches this expression. -/
def fail (d : Dialect) (code : String) (ty : OutputType) : M String := do
  let message := quote ("CypherError:" ++ code)
  let t ← typeName d ty
  match d with
  | .spark => pure (cast s!"raise_error({message})" t)
  | .clickhouse => unsupported d "runtime error expression (ClickHouse eagerly evaluates lambda branches)"
  | .mysql => unsupported d "runtime Cypher error"
  | .sqlite => pure s!"cypher_fail({message})"
  | .duckdb => pure (cast s!"error({message})" t)
  | .trino => pure (cast s!"fail({message})" t)
  | .bigquery => pure (cast s!"ERROR({message})" t)
  | .snowflake => pure s!"(CASE WHEN CAST({message} AS BIGINT) IS NULL THEN CAST(NULL AS {t}) END)"
  | .polars => unsupported d "runtime Cypher error"
  | .postgres =>
    pure s!"(CASE WHEN CAST({message} || SUBSTR(CAST(CLOCK_TIMESTAMP() AS TEXT), 1, 0) AS BIGINT) IS NULL THEN CAST(NULL AS {t}) END)"

def invalid (d : Dialect) (ty : OutputType) : M String := fail d "InvalidArgumentValue" ty

def text (d : Dialect) (s : String) : String := cast s d.ops.textType

/-! ## Integer primitives -/

/-- Exact division of BIGINT operands, truncating toward zero. -/
def tdiv (d : Dialect) (a b : String) : String := d.ops.integerDivision a b

/-- Remainder in `[0, b)` for a positive constant `b`. -/
def fmod (a b : String) : String := s!"((({a}) % {b} + {b}) % {b})"

/-- Division rounding toward negative infinity, for a positive constant `b`. -/
def fdiv (d : Dialect) (a b : String) : String := tdiv d s!"(({a}) - {fmod a b})" b

/-- Evaluate `body` once with each value bound to its name. `body` must not refer to
these names from an enclosing binding. PostgreSQL binds with a one-row scalar
subquery. DuckDB and Trino bind each value as a lambda parameter: Trino cannot
plan nested correlated subqueries, and DuckDB allows no subquery inside a lambda. -/
def bindAll (d : Dialect) (bindings : List (String × String)) (body : String) : String :=
  d.ops.bindAll bindings body

def bind (d : Dialect) (name value body : String) : String := bindAll d [(name, value)] body

def between (x lo hi : String) : String := s!"({x}) BETWEEN {lo} AND {hi}"

/-! ## Dates -/

/-- Days since 1970-01-01 of the proleptic Gregorian date `y-m-d`, for `m` in 1..12.
Counts from March so that leap days fall at the end of the shifted year `_y`. -/
def civilDays (d : Dialect) (y m day : String) : String :=
  let shifted := s!"(({y}) - CASE WHEN ({m}) <= 2 THEN 1 ELSE 0 END)"
  let dayOfYear := s!"({tdiv d s!"(153 * ((({m}) + 9) % 12) + 2)" "5"} + ({day}) - 1)"
  bind d "_y" shifted (s!"(365 * _y + {fdiv d "_y" "4"} - {fdiv d "_y" "100"} + {fdiv d "_y" "400"} + " ++
    s!"{dayOfYear} - 719468)")

/-- The `DATE` that is `n` days after 1970-01-01. -/
def epochPlus (d : Dialect) (n : String) : String :=
  match d with
  | .clickhouse => s!"addDays(toDate32('1970-01-01'), {n})"
  | .mysql | .bigquery => s!"DATE_ADD(DATE '1970-01-01', INTERVAL ({n}) DAY)"
  | .snowflake => s!"DATEADD('day', {n}, DATE '1970-01-01')"
  | .sqlite => s!"cypher_epoch_date({n})"
  | .trino => s!"date_add('day', {n}, DATE '1970-01-01')"
  | _ => s!"(DATE '1970-01-01' + CAST({n} AS INTEGER))"

/-- Days since 1970-01-01 of a `DATE`. -/
def epochDays (d : Dialect) (date : String) : String :=
  if d == .sqlite then s!"cypher_epoch_days({date})"
  else if d == .postgres then s!"CAST(({date}) - DATE '1970-01-01' AS BIGINT)"
  else if d == .spark then s!"CAST(datediff({date}, DATE '1970-01-01') AS BIGINT)"
  else if d == .clickhouse then s!"dateDiff('day', toDate32('1970-01-01'), {date})"
  else if d == .mysql then s!"DATEDIFF({date}, DATE '1970-01-01')"
  else if d == .snowflake then s!"DATEDIFF('day', DATE '1970-01-01', {date})"
  else if d == .bigquery then s!"DATE_DIFF({date}, DATE '1970-01-01', DAY)"
  else if d == .polars then s!"CAST(DATEDIFF('day', DATE '1970-01-01', {date}) AS BIGINT)"
  else s!"date_diff('day', DATE '1970-01-01', {date})"

inductive Part where
  | year | month | day | quarter | ordinalDay | week | weekYear | dayOfWeek

private def partName (d : Dialect) : Part → String
  | .year => "YEAR" | .month => "MONTH" | .day => "DAY" | .quarter => "QUARTER"
  | .ordinalDay => if d == .snowflake || d == .bigquery then "DAYOFYEAR" else "DOY"
  | .week => if d == .snowflake then "WEEKISO" else if d == .bigquery then "ISOWEEK" else "WEEK"
  | .weekYear =>
    if d == .trino then "YEAR_OF_WEEK"
    else if d == .snowflake then "YEAROFWEEKISO"
    else "ISOYEAR"
  | .dayOfWeek =>
    if d == .trino then "DAY_OF_WEEK"
    else if d == .snowflake then "DAYOFWEEKISO"
    else "ISODOW"

/-- An ISO calendar field of a `DATE` as BIGINT, with astronomical year numbering.
PostgreSQL numbers the year before 1 as -1, so its negative years shift by one. -/
def extract (d : Dialect) (p : Part) (date : String) : String :=
  let field := if d == .sqlite then s!"cypher_date_part('{partName d p}', {date})"
    else if d == .spark then
      let value := match p with
        | .ordinalDay => s!"dayofyear({date})"
        | .week => s!"weekofyear({date})"
        | .weekYear => s!"year(date_add({date}, 3 - weekday({date})))"
        | .dayOfWeek => s!"(weekday({date}) + 1)"
        | _ => s!"EXTRACT({partName d p} FROM {date})"
      cast value "BIGINT"
    else if d == .clickhouse then
      let fn := match p with
        | .year => "toYear" | .month => "toMonth" | .day => "toDayOfMonth"
        | .quarter => "toQuarter" | .ordinalDay => "toDayOfYear" | .week => "toISOWeek"
        | .weekYear => "toISOYear" | .dayOfWeek => "toDayOfWeek"
      s!"toInt64({fn}({date}))"
    else if d == .bigquery then
      match p with
      | .dayOfWeek => s!"(CASE WHEN EXTRACT(DAYOFWEEK FROM {date}) = 1 THEN 7 ELSE EXTRACT(DAYOFWEEK FROM {date}) - 1 END)"
      | _ => s!"CAST(EXTRACT({partName d p} FROM {date}) AS INT64)"
    else s!"CAST(EXTRACT({partName d p} FROM {date}) AS {d.intType})"
  match d, p with
  | .postgres, .year | .postgres, .weekYear => bind d "_e" field "CASE WHEN _e < 0 THEN _e + 1 ELSE _e END"
  | .mysql, .ordinalDay => s!"DAYOFYEAR({date})"
  | .mysql, .week => s!"WEEK({date}, 3)"
  | .mysql, .weekYear => s!"(YEARWEEK({date}, 3) DIV 100)"
  | .mysql, .dayOfWeek => s!"(WEEKDAY({date}) + 1)"
  | .mysql, _ => s!"EXTRACT({partName d p} FROM {date})"
  | _, _ => field

def civilDate (d : Dialect) (y m day : String) : String := epochPlus d (civilDays d y m day)

def dayOfQuarter (d : Dialect) (date : String) : String :=
  bind d "_q" date (s!"({epochDays d "_q"} - " ++
    s!"{civilDays d (extract d .year "_q") s!"(({extract d .quarter "_q"}) - 1) * 3 + 1" "1"} + 1)")

/-- Keep `date` when `valid _d` holds and raise `InvalidArgumentValue` otherwise. A null
date stays null: engines may evaluate a correlated subquery for rows that an
enclosing `CASE` discards, so the check must not fail on them. -/
private def checked (d : Dialect) (valid : String → String) (date : String) : M String := do
  pure (bind d "_d" date s!"CASE WHEN _d IS NULL THEN NULL WHEN {valid "_d"} THEN _d ELSE {← invalid d .date} END")

def calendarDate (d : Dialect) (y m day : String) : M String :=
  checked d (fun r => String.intercalate " AND " [between m "1" "12", between day "1" "31",
    s!"{extract d .month r} = ({m})"]) (civilDate d y m day)

def weekDate (d : Dialect) (wy w dow : String) : M String :=
  let jan4 := civilDays d wy "1" "4"
  let monday := bind d "_j" jan4 s!"(_j - {fmod "_j + 3" "7"})"
  let date := epochPlus d s!"({monday} + (({w}) - 1) * 7 + ({dow}) - 1)"
  checked d (fun r => String.intercalate " AND " [between w "1" "53", between dow "1" "7",
    s!"{extract d .weekYear r} = ({wy})"]) date

def ordinalDate (d : Dialect) (y o : String) : M String :=
  let date := epochPlus d s!"({civilDays d y "1" "1"} + ({o}) - 1)"
  checked d (fun r => s!"{between o "1" "366"} AND {extract d .year r} = ({y})") date

def quarterDate (d : Dialect) (y q dq : String) : M String :=
  let date := epochPlus d s!"({civilDays d y s!"(({q}) - 1) * 3 + 1" "1"} + ({dq}) - 1)"
  checked d (fun r => String.intercalate " AND " [between q "1" "4", between dq "1" "92",
    s!"{extract d .quarter r} = ({q})", s!"{extract d .year r} = ({y})"]) date

/-- A Cypher component of a `DATE` (`year`, `week`, `dayOfQuarter`, ...) as BIGINT. -/
def dateComponent (d : Dialect) (key date : String) : Option String :=
  match key with
  | "year" => some (extract d .year date) | "month" => some (extract d .month date)
  | "day" => some (extract d .day date) | "quarter" => some (extract d .quarter date)
  | "ordinalDay" => some (extract d .ordinalDay date) | "week" => some (extract d .week date)
  | "weekYear" => some (extract d .weekYear date)
  | "dayOfWeek" | "weekDay" => some (extract d .dayOfWeek date)
  | "dayOfQuarter" => some (dayOfQuarter d date)
  | "epochDays" => some (epochDays d date)
  | _ => none

def dateKeys : List String :=
  ["year", "month", "day", "week", "dayOfWeek", "quarter", "dayOfQuarter", "ordinalDay"]

/-- `date({...})` over rendered BIGINT components and an optional `DATE` base. Follows
`buildDateFromMap`: a week, quarter, ordinal, or calendar date, with absent or null
components taken from the base, or from the defaults when the base is absent or null.
Keys outside `dateKeys` are ignored, as `buildDateFromMap` ignores them. -/
def dateFromFields (d : Dialect) (fields : List (String × String)) (base : Option String) : M String := do
  let fields := fields.filter fun (k, _) => dateKeys.contains k
  let component := fun (k : String) (fromBase : String → String) (default : String) =>
    let fallback := (base.map fun b => s!"COALESCE({fromBase b}, {default})").getD default
    (fields.lookup k).map (fun v => s!"COALESCE({v}, {fallback})") |>.getD fallback
  let has := fun (k : String) => (fields.lookup k).isSome
  let conflict := invalid d .date
  let year := component "year" (extract d .year) "1970"
  if has "week" || has "dayOfWeek" then
    if ["month", "day", "quarter", "dayOfQuarter", "ordinalDay"].any has then conflict else
    let weekYear := component "year" (extract d .weekYear) "1970"
    let week := component "week" (extract d .week) "1"
    weekDate d weekYear week (component "dayOfWeek" (extract d .dayOfWeek) "1")
  else if has "quarter" || has "dayOfQuarter" then
    if ["month", "day", "ordinalDay"].any has then conflict else
    let quarter := component "quarter" (extract d .quarter) "1"
    quarterDate d year quarter (component "dayOfQuarter" (dayOfQuarter d) "1")
  else if has "ordinalDay" then
    if ["month", "day"].any has then conflict else
    ordinalDate d year (component "ordinalDay" (extract d .ordinalDay) "1")
  else
    let month := component "month" (extract d .month) "1"
    calendarDate d year month (component "day" (extract d .day) "1")

/-- `date.truncate(unit, date)` without adjustment, as `Temporal.truncateDate`. -/
def truncateDate (d : Dialect) (unit date : String) : Option String :=
  let y := extract d .year "_t"
  let block := fun (size : String) => civilDate d s!"{fdiv d y size} * {size}" "1" "1"
  let monday := s!"({epochDays d "_t"} - ({extract d .dayOfWeek "_t"} - 1))"
  let body := match unit.toLower with
    | "millennium" => some (block "1000")
    | "century" => some (block "100")
    | "decade" => some (block "10")
    | "year" => some (civilDate d y "1" "1")
    | "weekyear" => some (epochPlus d s!"({monday} - ({extract d .week "_t"} - 1) * 7)")
    | "quarter" => some (civilDate d y s!"({extract d .quarter "_t"} - 1) * 3 + 1" "1")
    | "month" => some (civilDate d y (extract d .month "_t") "1")
    | "week" => some (epochPlus d monday)
    | "day" => some "_t"
    | _ => none
  body.map (bind d "_t" date)

open CypherLean.Cypher in
/-- A date literal: an ISO `DATE` literal for years 1 through 9999, and a day count otherwise. -/
def dateLiteral (d : Dialect) (value : CypherDate) : String :=
  if d == .clickhouse then s!"toDate32({quote (Temporal.formatDate value)})"
  else if d == .sqlite then quote (Temporal.formatDate value)
  else if 1 ≤ value.year && value.year ≤ 9999 then s!"DATE {quote (Temporal.formatDate value)}"
  else epochPlus d (toString (Temporal.dateToEpochDays value))

/-- Cypher's ISO text for a `DATE`, as `Temporal.formatDate` writes it. -/
def formatDate (d : Dialect) (date : String) : String :=
  if d == .mysql then s!"DATE_FORMAT({date}, '%Y-%m-%d')"
  else if d == .sqlite then date else
  let pad := fun n s => s!"lpad({text d s}, {n}, '0')"
  let y := extract d .year "_f"
  let year := s!"CASE WHEN {y} < 0 THEN '-' || {pad 4 s!"-{y}"} WHEN {y} > 9999 THEN '+' || {text d y} " ++
    s!"ELSE {pad 4 y} END"
  bind d "_f" date (s!"CASE WHEN _f IS NULL THEN NULL ELSE {year} || '-' || {pad 2 (extract d .month "_f")} || '-' || {pad 2 (extract d .day "_f")} END")

/-! ## Local times: BIGINT nanoseconds since midnight -/

def nsSecond : Int := 1000000000
def nsMinute : Int := 60 * nsSecond
def nsHour : Int := 60 * nsMinute

/-- A component of a local time `t` (`hour` ... `nanosecond`), as `localTimeProp`. -/
def timeComponent (d : Dialect) (key t : String) : Option String :=
  let sub := s!"(({t}) % {nsSecond})"
  match key with
  | "hour" => some (tdiv d t (toString nsHour))
  | "minute" => some s!"({tdiv d t (toString nsMinute)} % 60)"
  | "second" => some s!"({tdiv d t (toString nsSecond)} % 60)"
  | "millisecond" => some (tdiv d sub "1000000")
  | "microsecond" => some (tdiv d sub "1000")
  | "nanosecond" => some sub
  | _ => none

def timeKeys : List String := ["hour", "minute", "second", "millisecond", "microsecond", "nanosecond"]

private def nonNegative (fields : List (String × String)) : List String :=
  fields.map fun (_, v) => s!"COALESCE({v}, 0) >= 0"

/-- Nanoseconds of `_h:_m:_s` plus `_n`, when every part is in range. A null part
gives null rather than an error, as in `checked`. -/
private def checkedTime (d : Dialect) (bindings : List (String × String)) (extra : List String) : M String := do
  let valid := extra ++ [between "_h" "0" "23", between "_m" "0" "59", between "_s" "0" "59",
    between "_n" "0" "999999999"]
  pure (bindAll d bindings (s!"CASE WHEN _h IS NULL OR _m IS NULL OR _s IS NULL OR _n IS NULL THEN NULL " ++
    s!"WHEN {String.intercalate " AND " valid} THEN " ++
    s!"((_h * 60 + _m) * 60 + _s) * {nsSecond} + _n ELSE {← invalid d .time} END"))

/-- `localtime({...})` over rendered BIGINT components and an optional local time
base, as `buildLocalTimeFromMap`. Sub-second fields replace the base fraction when
any of them is non-null. -/
def localTimeFromFields (d : Dialect) (fields : List (String × String)) (base : Option String) : M String :=
  let fields := fields.filter fun (k, _) => timeKeys.contains k
  let field := fun k => fields.lookup k
  let fromBase := fun k default =>
    (base.bind (timeComponent d k)).map (fun b => s!"COALESCE({b}, {default})") |>.getD default
  let component := fun k => ((field k).map fun v => s!"COALESCE({v}, {fromBase k "0"})").getD (fromBase k "0")
  let baseNanos := fromBase "nanosecond" "0"
  let subs := ["millisecond", "microsecond", "nanosecond"].filterMap fun k => (field k).map (k, ·)
  let nanos :=
    if subs.isEmpty then baseNanos else
    let value := fun k => ((field k).map fun v => s!"COALESCE({v}, 0)").getD "0"
    let given := String.intercalate " OR " (subs.map fun (_, v) => s!"{v} IS NOT NULL")
    s!"(CASE WHEN {given} THEN CASE WHEN {value "millisecond"} >= 1000 OR {value "microsecond"} >= 1000000 " ++
      s!"OR {value "nanosecond"} >= 1000000000 THEN 1000000000 ELSE {value "millisecond"} * 1000000 + " ++
      s!"{value "microsecond"} * 1000 + {value "nanosecond"} END ELSE {baseNanos} END)"
  checkedTime d [("_h", component "hour"), ("_m", component "minute"), ("_s", component "second"),
    ("_n", nanos)] (nonNegative fields)

/-- Adjust a non-null local time `t` after truncation, as `applyLocalTimeAdjust`:
hour, minute, and second replace, and sub-second fields add to the fraction. -/
def adjustTime (d : Dialect) (t : String) (fields : List (String × String)) : M String :=
  let fields := fields.filter fun (k, _) => timeKeys.contains k
  if fields.isEmpty then pure t else
  let part := fun k => ((timeComponent d k "_t").getD "0")
  let component := fun k => ((fields.lookup k).map fun v => s!"COALESCE({v}, {part k})").getD (part k)
  let add := fun (k : String) (scale : String) => ((fields.lookup k).map fun v => s!" + COALESCE({v}, 0) * {scale}").getD ""
  let nanos := s!"({part "nanosecond"}{add "millisecond" "1000000"}{add "microsecond" "1000"}{add "nanosecond" "1"})"
  do pure (bind d "_t" t (← checkedTime d [("_h", component "hour"), ("_m", component "minute"),
    ("_s", component "second"), ("_n", nanos)] (nonNegative fields)))

/-- `localtime.truncate(unit, t)` without adjustment, as `Temporal.truncateLocalTime`. -/
def truncateTime (d : Dialect) (unit t : String) : Option String :=
  let block := fun (size : Int) => some s!"({tdiv d s!"({t})" (toString size)} * {size})"
  match unit.toLower with
  | "day" => some (bigint 0)
  | "hour" => block nsHour
  | "minute" => block nsMinute
  | "second" => block nsSecond
  | "millisecond" => block 1000000
  | "microsecond" => block 1000
  | _ => none

def isTimeUnit (unit : String) : Bool := Cypher.Temporal.isTimeUnit unit

def partAt (d : Dialect) (a : String) (i : Nat) : String :=
  if d == .spark || d == .snowflake || d == .bigquery || d == .polars then
    d.ops.array.elementAt a (toString i)
  else s!"({a})[{i}]"

private def trimZeros (d : Dialect) (x : String) : String :=
  if d == .spark || d == .clickhouse then s!"trim(TRAILING '0' FROM {x})" else s!"rtrim({x}, '0')"

/-- Cypher's text for a local time, as `Temporal.formatLocalTime`. -/
def formatTime (d : Dialect) (t : String) : String :=
  if d == .sqlite then s!"cypher_format_time({t})" else
  let pad := fun n s => s!"lpad({text d s}, {n}, '0')"
  let part := fun k => (timeComponent d k "_lt").getD "0"
  bind d "_lt" t (s!"CASE WHEN _lt IS NULL THEN NULL ELSE {pad 2 (part "hour")} || ':' || {pad 2 (part "minute")} || " ++
    s!"CASE WHEN _lt % {nsMinute} = 0 THEN '' ELSE ':' || {pad 2 (part "second")} || " ++
    s!"CASE WHEN _lt % {nsSecond} = 0 THEN '' ELSE '.' || {trimZeros d (pad 9 (part "nanosecond"))} END END END")

/-- Cypher's text for a local datetime given its day count and nanosecond of the day. -/
def formatStamp (d : Dialect) (days nanos : String) : String :=
  s!"({formatDate d (epochPlus d days)} || 'T' || {formatTime d nanos})"

/-! ## Zoned times, datetimes, and durations

A time is a BIGINT array `[nanosecond of day, offset seconds]`, a datetime
`[days, nanosecond of day, offset seconds, zone]`, and a duration
`[months, days, seconds, nanoseconds]` normalized as `Temporal.normDuration`.
The zone is 0 for none, else the 1-based index of its name in `zones`, which is
sorted so zone numbers order as zone names do. -/

/-- The IANA zone names `Temporal.ianaOffsetSeconds` knows, in name order. -/
def zones : List String :=
  ["America/New_York", "Australia/Eucla", "Etc/GMT", "Etc/UTC", "Europe/London", "Europe/Stockholm",
   "GMT", "Pacific/Honolulu", "UTC", "Z"]

def zoneId : Option String → Option Nat
  | none => some 0
  | some z => (zones.idxOf? z).map (· + 1)

private def pad (d : Dialect) (n : Nat) (s : String) : String :=
  if d == .sqlite then s!"printf('%0{n}d', {s})" else s!"lpad({text d s}, {n}, '0')"

/-- `Temporal.formatOffset` of BIGINT offset seconds. -/
def formatOffset (d : Dialect) (off : String) : String :=
  bind d "_of" off (s!"CASE WHEN _of IS NULL THEN NULL WHEN _of = 0 THEN 'Z' ELSE " ++
    s!"(CASE WHEN _of < 0 THEN '-' ELSE '+' END) || {pad d 2 (tdiv d "abs(_of)" "3600")} || ':' || " ++
    s!"{pad d 2 (tdiv d "(abs(_of) % 3600)" "60")} || " ++
    s!"(CASE WHEN abs(_of) % 60 = 0 THEN '' ELSE ':' || {pad d 2 "(abs(_of) % 60)"} END) END")

/-- The name of zone number `z`, null for none. -/
def zoneName (z : String) : String :=
  let arms := String.join (zones.zipIdx.map fun (n, i) => s!" WHEN {i + 1} THEN {quote n}")
  s!"(CASE {z}{arms} END)"

/-- `Temporal.formatTime` of a time array. -/
def formatZonedTime (d : Dialect) (t : String) : String :=
  if d == .sqlite then s!"cypher_format_zoned_time({t})" else
  bind d "_zt" t s!"CASE WHEN _zt IS NULL THEN NULL ELSE {formatTime d (partAt d "_zt" 1)} || {formatOffset d (partAt d "_zt" 2)} END"

/-- `Temporal.formatDateTime` of a datetime array. -/
def formatDateTime (d : Dialect) (t : String) : String :=
  if d == .sqlite then s!"cypher_format_datetime({t})" else
  bind d "_zd" t (s!"CASE WHEN _zd IS NULL THEN NULL ELSE {formatStamp d (partAt d "_zd" 1) (partAt d "_zd" 2)} || " ++
    s!"{formatOffset d (partAt d "_zd" 3)} || COALESCE('[' || {zoneName (partAt d "_zd" 4)} || ']', '') END")

/-- `Temporal.formatDuration` of a duration array. -/
def formatDuration (d : Dialect) (v : String) : String :=
  if d == .sqlite then s!"cypher_format_duration({v})" else
  let tmod := fun (a b : String) => s!"({a} % {b})"
  let unit := fun (n sfx : String) => s!"(CASE WHEN {n} = 0 THEN '' ELSE {text d n} || '{sfx}' END)"
  -- whole seconds and nanoseconds, both truncated toward zero
  let p := partAt d "_du"
  let body := bindAll d [("_ts", s!"CASE WHEN {p 3} < 0 AND {p 4} > 0 THEN {p 3} + 1 ELSE {p 3} END"),
      ("_tn", s!"CASE WHEN {p 3} < 0 AND {p 4} > 0 THEN {p 4} - {nsSecond} ELSE {p 4} END")]
    (bindAll d [("_sh", tdiv d "_ts" "3600"), ("_sm", tdiv d (tmod "_ts" "3600") "60"), ("_ss", tmod "_ts" "60")]
      (s!"{unit (tdiv d (p 1) "12") "Y"} || {unit (tmod (p 1) "12") "M"} || {unit (p 2) "D"} || " ++
       s!"(CASE WHEN _sh = 0 AND _sm = 0 AND _ss = 0 AND _tn = 0 THEN '' ELSE 'T' || {unit "_sh" "H"} || {unit "_sm" "M"} || " ++
       s!"(CASE WHEN _ss = 0 AND _tn = 0 THEN '' WHEN _tn = 0 THEN {text d "_ss"} || 'S' " ++
       s!"ELSE (CASE WHEN _ts < 0 OR _tn < 0 THEN '-' ELSE '' END) || {text d "abs(_ss)"} || '.' || " ++
       s!"{trimZeros d (pad d 9 "abs(_tn)")} || 'S' END) END)"))
  bind d "_du" v s!"CASE WHEN _du IS NULL THEN NULL ELSE COALESCE('P' || NULLIF({body}, ''), 'PT0S') END"

/-! ## Stored timestamps -/

/-- The day count and nanosecond of the day of an engine `TIMESTAMP` column. -/
def ofTimestamp (d : Dialect) (ts : String) : String × String :=
  let utc := if d == .clickhouse then s!"toTimeZone({ts}, 'UTC')" else ts
  let day := if d == .sqlite then s!"substr({ts}, 1, 10)" else cast utc (if d == .clickhouse then "Date32" else "DATE")
  let nanos := match d with
    | .mysql => s!"(TIME_TO_SEC(TIME({ts})) * 1000000000)"
    | .sqlite => s!"cypher_timestamp_nanos({ts})"
    | .postgres =>
      s!"CAST(EXTRACT(EPOCH FROM ({ts} - CAST({day} AS TIMESTAMP))) * 1000000000 AS BIGINT)"
    | .spark => s!"(timestampdiff(MICROSECOND, CAST({day} AS TIMESTAMP_NTZ), CAST({ts} AS TIMESTAMP_NTZ)) * 1000)"
    | .clickhouse => s!"(toUnixTimestamp64Nano(toDateTime64({utc}, 9, 'UTC')) - toUnixTimestamp64Nano(toDateTime64({day}, 9, 'UTC')))"
    | .duckdb => s!"((epoch_us({ts}) - epoch_us(CAST({day} AS TIMESTAMP))) * 1000)"
    | .snowflake =>
      s!"((EXTRACT(HOUR FROM {ts}) * 3600 + EXTRACT(MINUTE FROM {ts}) * 60 + EXTRACT(SECOND FROM {ts})) * {nsSecond} + EXTRACT(NANOSECOND FROM {ts}))"
    | .bigquery =>
      s!"((EXTRACT(HOUR FROM {ts}) * 3600 + EXTRACT(MINUTE FROM {ts}) * 60 + EXTRACT(SECOND FROM {ts})) * {nsSecond} + EXTRACT(MICROSECOND FROM {ts}) * 1000)"
    | .polars =>
      s!"((EXTRACT(HOUR FROM {ts}) * 3600 + EXTRACT(MINUTE FROM {ts}) * 60 + EXTRACT(SECOND FROM {ts})) * {nsSecond})"
    | .trino =>
      s!"((hour({ts}) * 3600 + minute({ts}) * 60 + second({ts})) * {nsSecond} + " ++
      s!"CAST(rpad(COALESCE(regexp_extract(CAST({ts} AS VARCHAR), '\\.([0-9]+)$', 1), '0'), 9, '0') AS BIGINT))"
  (epochDays d day, nanos)

/-! ## Results -/

/-- A Lean wire value `{"$tag": text}` in the engine's JSON type. -/
def wireJson (d : Dialect) (tag text : String) : String :=
  let s := s!"('\{\"{tag}\":\"' || {text} || '\"}')"
  match d with
  | .mysql => s!"JSON_OBJECT({quote tag}, {text})"
  | .postgres => cast s "JSONB"
  | .duckdb => cast s "JSON"
  | .trino => s!"json_parse({s})"
  | .spark | .clickhouse | .polars => s
  | .snowflake => s!"PARSE_JSON({s})"
  | .bigquery => s!"PARSE_JSON({s})"
  | .sqlite => s!"json({s})"

end NativeTemporal
end CypherLean.Sql
