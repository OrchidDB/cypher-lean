import CypherLean.Mapping
import CypherLean.Sql.Values
import CypherLean.Cypher.Functions
import CypherLean.Optimize.InnerJoin
import CypherLean.Optimize.ColumnarPrewhereRules

/-!
# Native SQL for a declared profile

Renders checked SQL IR as native SQL for DuckDB, Trino, PostgreSQL, and SQLite,
plus a separate restricted scalar MySQL profile, over the typed values of
`CypherLean.Sql.Values`. The portable array profile covers projections, typed
comparisons, `CASE`, null tests, arithmetic, strings, lists, maps, values of mixed
types, `UNWIND`, `UNION ALL`, grouping and aggregation, `DISTINCT`, ordering and
paging, and the Cypher `date`, `localtime`, and `localdatetime` families.

In the portable renderer, subqueries over lists (list comprehensions,
quantifiers, pattern-free `EXISTS`) are folded into array operations: lambdas for
DuckDB and Trino, JSON1 correlated subqueries for SQLite, and `unnest` queries
for PostgreSQL. MySQL uses a separate restricted scalar renderer.

Portable queries return a hidden `#ord` order key (a BIGINT array, or JSON TEXT
on SQLite) encoding the evaluator's row order: `UNWIND` contributes the element
index, grouping keeps the first row of each group, and `ORDER BY` numbers its
rows. `collect` and the outermost query order by it, so lists and results keep
the evaluator's order.

Every construct outside the profile is rejected with an `unsupported` error, so
the caller can route the query to evaluation and report it, rather than guess
at semantics.
-/

namespace CypherLean.Sql

open GraphIR NativeTemporal

namespace Portable

private def mappedColumnType : Ty → Option VTy
  | .int64 => some .int | .double => some .float | .text => some .text | .boolean => some .bool
  | .date => some .date | .timestamp => some .localdatetime
  | _ => none

/-- A correlated SQLite recursive CTE encoded as a JSON array of composite target keys. -/
private def reachArraySql (edgeTable : String) (near far : List String)
    (targetTable : String) (targetKey : List String) (src : List String) : String := Id.run do
  let edge := ident "_e"
  let target := ident "_t"
  let recursive := ident "_r"
  let cteCols := (List.range targetKey.length).map fun i => ident s!"_k{i}"
  let binary := fun x => s!"({x} COLLATE BINARY)"
  let project := comma (targetKey.map fun k => binary s!"{target}.{ident k}")
  let targetJoin := String.intercalate " AND " (far.zip targetKey |>.map fun (a, b) =>
    s!"{binary s!"{edge}.{ident a}"} = {binary s!"{target}.{ident b}"}")
  let sourceTerms := (near.zip src).map fun (n, x) =>
    s!"{binary s!"{edge}.{ident n}"} = {binary x}"
  let sourceTerms := sourceTerms ++ src.map fun x => s!"({x}) IS NOT NULL"
  let recursiveJoin := String.intercalate " AND " ((near.zipIdx).map fun (n, i) =>
    s!"{binary s!"{recursive}.{cteCols[i]!}"} = {binary s!"{edge}.{ident n}"}")
  let orderedCols := comma cteCols
  return "(WITH RECURSIVE \"__reach\" (" ++ orderedCols ++ ") AS (" ++
    s!"SELECT {project} FROM {ident edgeTable} AS {edge} " ++
    s!"INNER JOIN {ident targetTable} AS {target} ON {targetJoin} WHERE {String.intercalate " AND " sourceTerms} " ++
    s!"UNION SELECT {project} FROM \"__reach\" AS {recursive} " ++
    s!"INNER JOIN {ident edgeTable} AS {edge} ON {recursiveJoin} " ++
    s!"INNER JOIN {ident targetTable} AS {target} ON {targetJoin}) " ++
    s!"SELECT COALESCE(json_group_array(json_array({orderedCols}) ORDER BY {orderedCols}), '[]') FROM \"__reach\")"

/-- Keyed minimum-depth reachability SQL for portable dialects.
- DuckDB uses `WITH RECURSIVE ... USING KEY (...)` so each key keeps its first-reached
  (minimum) `"_depth"` without exploring duplicates.
- Other recursive-CTE dialects (e.g. PostgreSQL) use a visited-key check and
  `GROUP BY ... MIN("_depth")`. -/
private def minDepthReachSql (d : Dialect) (edgeTable : String) (near far : List String)
    (targetTable : String) (targetKey : List String) (src : List String) : String :=
  let edge := ident "_e"
  let target := ident "_t"
  let recursive := ident "_r"
  let keyCols := comma (targetKey.map fun c => ident ("t." ++ c))
  let projCols := targetKey.map fun c => s!"{target}.{ident c}"
  let project := comma projCols
  let farEq := String.intercalate " AND " (far.zipWith (fun fc tc => s!"{edge}.{ident fc} = {target}.{ident tc}") targetKey)
  let startConds := (if src.isEmpty then ["FALSE"] else src.map (fun k => s!"({k}) IS NOT NULL")) ++
    near.zipWith (fun c k => s!"{edge}.{ident c} = ({k})") src
  let start := String.intercalate " AND " startConds
  let step := String.intercalate " AND " (targetKey.zipWith (fun tc nc => s!"{recursive}.{ident ("t." ++ tc)} = {edge}.{ident nc}") near)
  if d == .duckdb then
    s!"WITH RECURSIVE \"__sp\" ({keyCols}, \"_depth\") USING KEY ({keyCols}) AS (\n" ++
    s!"  SELECT {project}, CAST(1 AS BIGINT) AS \"_depth\"\n" ++
    s!"  FROM {ident edgeTable} AS {edge}\n" ++
    s!"  INNER JOIN {ident targetTable} AS {target} ON {farEq}\n" ++
    s!"  WHERE {start}\n" ++
    s!"  UNION\n" ++
    s!"  SELECT {project}, {recursive}.\"_depth\" + 1\n" ++
    s!"  FROM \"__sp\" AS {recursive}\n" ++
    s!"  INNER JOIN {ident edgeTable} AS {edge} ON {step}\n" ++
    s!"  INNER JOIN {ident targetTable} AS {target} ON {farEq}\n" ++
    s!")\nSELECT {keyCols}, \"_depth\" FROM \"__sp\""
  else
    let visited := s!"{recursive}.\"_visited\""
    let nodeKey := "to_jsonb(ARRAY[" ++ comma (projCols.map (fun c => s!"CAST({c} AS TEXT)")) ++ "])::TEXT"
    s!"WITH RECURSIVE \"__sp\" (\"_depth\", \"_visited\", {keyCols}) AS (\n" ++
    s!"  SELECT CAST(1 AS BIGINT), ARRAY[{nodeKey}], {project}\n" ++
    s!"  FROM {ident edgeTable} AS {edge}\n" ++
    s!"  INNER JOIN {ident targetTable} AS {target} ON {farEq}\n" ++
    s!"  WHERE {start}\n" ++
    s!"  UNION ALL\n" ++
    s!"  SELECT {recursive}.\"_depth\" + 1, {visited} || ({nodeKey}), {project}\n" ++
    s!"  FROM \"__sp\" AS {recursive}\n" ++
    s!"  INNER JOIN {ident edgeTable} AS {edge} ON {step}\n" ++
    s!"  INNER JOIN {ident targetTable} AS {target} ON {farEq}\n" ++
    s!"  WHERE NOT (({nodeKey}) = ANY({visited}))\n" ++
    s!")\nSELECT {keyCols}, MIN(\"_depth\") AS \"_depth\" FROM \"__sp\" GROUP BY {keyCols}"

/-- Columns of one FROM position, as typed SQL expressions. -/
abbrev Schema := List (String × Typed)
/-- FROM positions of one query level. -/
abbrev Level := List Schema
/-- Index 0 is the outermost level. -/
abbrev Stack := List Level

/-- The rows aggregates fold over. -/
inductive AggCtx where
  | none
  /-- SQL rows of the current FROM, in the order of the BIGINT array `ord`. -/
  | rows (ord : String)
  /-- The elements of the array `arr`, each bound to `var`. -/
  | array (arr var : String)

/-- A subquery folded into expressions: one row, or one row per element of an array. -/
inductive Rel where
  | one (cols : Schema)
  | many (arr var : String) (cols : Schema)

/-- A rendered query: its SQL (with a trailing `#ord` column) and its columns. -/
structure Out where
  sql : String
  cols : List (String × VTy)

private def alias (lvl pos : Nat) : String := ident s!"t{lvl}_{pos}"
private def paren (s : String) : String := "(" ++ s ++ ")"
private def ordCol : String := ident "#ord"
private def emptyOrd (d : Dialect) : String :=
  if d.usesStringOrd then "''"
  else if d == .sqlite then "'[]'"
  else cast (arrayLiteral d "") (arrayType d d.intType)

private def rawArray (d : Dialect) (items : String) : String :=
  if d == .sqlite then s!"json_array({items})" else arrayLiteral d items

private def ordSingle (d : Dialect) (n : String) : String :=
  if d.usesStringOrd then s!"LPAD(CAST({n} AS {textType d}), 10, '0')"
  else rawArray d n

private def ordConcat (d : Dialect) (a b : String) : String :=
  if d.usesStringOrd then s!"CONCAT({a}, '.', {b})"
  else concatOf d a b

private def intLit (d : Dialect) (n : Int) : String := cast (toString n) d.intType

private def lookupCol (s : Stack) (lvl pos : Nat) (c : String) : Option Typed := do
  let level ← s[lvl]?
  let schema ← level[pos]?
  schema.lookup c

/-- Render the bits of a finite IEEE double exactly. -/
private def finiteFloat (bits : Nat) : String :=
  let fractionBase := 2^52
  let encodedExponent := (bits / fractionBase) % 2048
  let fraction := bits % fractionBase
  let significand := if encodedExponent == 0 then fraction else fraction + fractionBase
  let exponent := Int.ofNat (max 1 encodedExponent) - 1075
  let sign := if bits ≥ 2^63 then "-" else ""
  if exponent ≥ 0 then sign ++ toString (significand * 2^exponent.toNat) ++ "e0"
  else
    let places := (-exponent).toNat
    sign ++ toString (significand * 5^places) ++ "e-" ++ toString places

def renderLit (d : Dialect) : Lit → P Typed
  | .null => pure ⟨"NULL", .null⟩
  | .bool b => pure ⟨if b then "TRUE" else "FALSE", .bool⟩
  | .int i =>
    if -2^63 ≤ i && i < 2^63 then pure ⟨intLit d i, .int⟩
    else unsupported d "integer literal outside BIGINT"
  | .string s =>
    if s.contains '\x00' then unsupported d "text containing NUL"
    else pure ⟨quote s, .text⟩
  | .float bits =>
    let f := Float.ofBits bits.toUInt64
    if f.isNaN || f.isInf then unsupported d "non-finite float literal"
    else pure ⟨cast (finiteFloat bits) (doubleType d), .float⟩

/-- Whether an expression aggregates at its own level. -/
partial def hasAgg : Expr → Bool
  | .countStar | .agg _ _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => hasAgg a || hasAgg b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => hasAgg a
  | .caseWhen arms e => arms.any (fun (c, v) => hasAgg c || hasAgg v) || hasAgg e
  | .fn _ xs | .array xs => xs.any hasAgg
  | _ => false

/-! ## Temporal values -/

private def dayPart (d : Dialect) (x : String) : String := elementAt d x "1"
private def nanoPart (d : Dialect) (x : String) : String := elementAt d x "2"

def partAt (d : Dialect) (a : String) (i : Nat) : String :=
  if d == .spark || d == .sqlite || d == .snowflake || d == .bigquery || d == .polars then
    elementAt d a (toString i)
  else s!"({a})[{i}]"

/-- A local datetime from a day count and a nanosecond of the day; null when either is. -/
def stamp (d : Dialect) (days nanos : String) : String :=
  bindAll d [("_sd", days), ("_sn", nanos)] s!"CASE WHEN _sd IS NULL OR _sn IS NULL THEN NULL ELSE {rawArray d "_sd, _sn"} END"

/-- A value as a `DATE`: a date, or the date of a local datetime. -/
private def dateOf (d : Dialect) (x : Typed) : Option String :=
  match x.ty with
  | .date => some x.sql
  | .localdatetime => some (epochPlus d (dayPart d x.sql))
  | .null => some (if d == .clickhouse then "CAST(NULL AS Nullable(Date32))" else if d == .sqlite then "CAST(NULL AS TEXT)" else "CAST(NULL AS DATE)")
  | _ => none

/-- A value as a local time: a local time, or the time of a local datetime. -/
private def timeOf (d : Dialect) (x : Typed) : Option String :=
  match x.ty with
  | .localtime => some x.sql
  | .localdatetime => some (nanoPart d x.sql)
  | .null => some "CAST(NULL AS BIGINT)"
  | _ => none

/-- A value as a local datetime: a local datetime, or a date at midnight. -/
private def stampOf (d : Dialect) (x : Typed) : Option String :=
  match x.ty with
  | .localdatetime => some x.sql
  | .date => some (stamp d (epochDays d x.sql) s!"CASE WHEN {x.sql} IS NULL THEN NULL ELSE {intLit d 0} END")
  | .null => some s!"CAST(NULL AS {arrayType d "BIGINT"})"
  | _ => none

private def unlessNull (x value : String) : String := s!"(CASE WHEN {x} IS NULL THEN NULL ELSE {value} END)"

/-- Fields of a literal `map(...)` argument whose keys are compile-time strings. -/
private def mapFields : List Expr → Option (List (String × Expr))
  | [] => some []
  | .lit (.string k) :: v :: rest => ((k, v) :: ·) <$> mapFields rest
  | _ => none

/-- Keys sorted, with duplicates resolved to the last occurrence (`mkMap`). -/
private def normalizeFields {α : Type} (fields : List (String × α)) : List (String × α) :=
  let dedup := fields.foldl (fun acc (k, v) => (acc.filter (·.1 != k)) ++ [(k, v)]) []
  dedup.mergeSort fun a b => decide (a.1 ≤ b.1)

/-! ## Constant temporal expressions

A closed expression over literals that involves a temporal function is evaluated
by the Lean semantics (`Cypher.callFn`, `Graph.propOf`, `Value.arith`) and emitted
as a typed SQL constant. Zone rules and duration arithmetic thus follow the
evaluator exactly. -/

private def emptyGraph : Cypher.Graph := ⟨[], [], []⟩

private def cypherArith : ArithOp → Cypher.ArithOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod | .pow => .pow

private def cypherCmp : CmpOp → Cypher.CmpOp
  | .eq => .eq | .ne => .ne | .lt => .lt | .le => .le | .gt => .gt | .ge => .ge

/-- Whether `e` calls a temporal function. -/
partial def hasTemporal : Expr → Bool
  | .fn name args => name.toLower.startsWith "cypher_temporal." || args.any hasTemporal
  | .array xs => xs.any hasTemporal
  | .arith _ a b | .cmp _ a b => hasTemporal a || hasTemporal b
  | _ => false

/-- The value of a closed expression, or `none` when `e` is not closed over the
supported forms. -/
partial def constValue : Expr → Option (Cypher.Result Cypher.Value)
  | .lit .null => some (.ok .null)
  | .lit (.bool b) => some (.ok (.bool b))
  | .lit (.int i) => some (.ok (.int i))
  | .lit (.float bits) => some (.ok (.float (Float.ofBits bits.toUInt64)))
  | .lit (.string t) => some (.ok (.string t))
  | .array xs => do
    let vs ← xs.mapM constValue
    some (do pure (.list (← vs.mapM id)))
  | .arith op a b => do
    let x ← constValue a
    let y ← constValue b
    some (do Cypher.Value.arith (cypherArith op) (← x) (← y))
  | .cmp op a b => do
    let x ← constValue a
    let y ← constValue b
    some (do pure (Cypher.Value.ofTruth (Cypher.Value.cmpOp (cypherCmp op) (← x) (← y))))
  | .fn name args =>
    let n := name.toLower
    match n, args with
    | "map", entries => do
      let fields ← mapFields entries
      let vs ← fields.mapM fun (k, e) => (k, ·) <$> constValue e
      some (do pure (Cypher.mkMap (← vs.mapM fun (k, r) => (k, ·) <$> r)))
    | "property", [obj, .lit (.string key)] => do
      let x ← constValue obj
      some (do Cypher.propOf emptyGraph (← x) key)
    | _, _ =>
      let callable := if n.startsWith "cypher_temporal." then some (n.drop "cypher_temporal.".length)
        else if n == "cypher_convert.tostring" then some "tostring" else none
      match callable with
      | none => none
      | some f => do
        let vs ← args.mapM constValue
        some (do Cypher.callFn emptyGraph f (← vs.mapM id))
  | _ => none

/-- The error code Cypher reports for a failure of a folded expression. -/
private def failureCode (msg : String) : String :=
  if msg.startsWith "cannot index MAP by " then "MapElementAccessByNonString"
  else if msg.startsWith "cannot " || msg == "type error" then "InvalidArgumentType"
  else "InvalidArgumentValue"

private def inBigint (i : Int) : Bool := -2^63 ≤ i && i < 2^63

private def clickhouseDateSupported (date : CypherLean.Cypher.CypherDate) : Bool :=
  1900 ≤ date.year && date.year ≤ 2299

/-- A Lean value as a typed SQL constant. -/
partial def literalOf (d : Dialect) : Cypher.Value → P Typed
  | .null => pure ⟨"NULL", .null⟩
  | .bool b => renderLit d (.bool b)
  | .int i => renderLit d (.int i)
  | .float f => if f.isNaN || f.isInf then unsupported d "non-finite float constant"
      else renderLit d (.float f.toBits.toNat)
  | .string t => renderLit d (.string t)
  | .list vs => do
    let xs ← vs.mapM (literalOf d)
    let elem := xs.foldl (fun t x => merge t x.ty) .null
    let _ ← sqlType d (.list elem)
    pure ⟨← arrayOf d elem (← xs.mapM (coerce d · elem)), .list elem⟩
  | .map es => do
    let fields ← es.mapM fun (k, v) => do pure (k, ← literalOf d v)
    let ty : VTy := .map (fields.map fun (k, x) => (k, x.ty))
    let _ ← sqlType d ty
    if fields.isEmpty then return ⟨structOf d [("e", "TRUE", "BOOLEAN")], ty⟩
    let parts ← fields.zipIdx.mapM fun ((_, x), i) => do pure (s!"f{i}", x.sql, ← sqlType d x.ty)
    pure ⟨structOf d parts, ty⟩
  | .date v => do
    if d == .clickhouse && !clickhouseDateSupported v then unsupported d "date outside Date32 profile range (1900–2299)"
    pure ⟨dateLiteral d v, .date⟩
  | .localTime t => pure ⟨intLit d (Cypher.Temporal.localTimeToNanos t), .localtime⟩
  | .localDateTime v => do
    if d == .clickhouse && !clickhouseDateSupported v.date then unsupported d "localdatetime outside Date32 formatting range (1900–2299)"
    ints [Cypher.Temporal.dateToEpochDays v.date, Cypher.Temporal.localTimeToNanos v.time] .localdatetime
  | .time t => ints [Cypher.Temporal.localTimeToNanos t.localTime, t.offsetSeconds] .time
  | .dateTime v => do
    if d == .clickhouse && !clickhouseDateSupported v.date then unsupported d "datetime outside Date32 formatting range (1900–2299)"
    let some z := zoneId v.zone | unsupported d "datetime in an unknown zone"
    ints [Cypher.Temporal.dateToEpochDays v.date, Cypher.Temporal.localTimeToNanos v.time, v.offsetSeconds, z] .datetime
  | .duration v => ints [v.months, v.days, v.seconds, v.nanoseconds] .duration
  | v => unsupported d s!"constant of type {v.typeName}"
where
  ints (xs : List Int) (t : VTy) : P Typed :=
    if xs.all inBigint then pure ⟨rawArray d (comma (xs.map bigint)), t⟩
    else unsupported d "temporal constant outside BIGINT"

/-- A folded closed temporal expression, if `e` is one. -/
def folded (d : Dialect) (e : Expr) : Option (P Typed) := do
  unless hasTemporal e do none
  let r ← constValue e
  some (match r with
    | .ok v => literalOf d v
    | .error msg => do pure ⟨← failAs d (failureCode msg) .null, .null⟩)

/-- Lean's `floatToString`: integral values below 1e15 print with `.0`, other values
as fixed six-place decimals without trailing zeros. -/
private def floatText (d : Dialect) (f : String) : String :=
  let fixed := match d with
    | .clickhouse => s!"toDecimalString({f}, 6)"
    | .sqlite | .duckdb => s!"printf('%.6f', {f})"
    | .spark => s!"format_string('%.6f', {f})"
    | .trino | .bigquery => s!"format('%.6f', {f})"
    | .mysql => s!"CAST(ROUND({f}, 6) AS CHAR)"
    | .snowflake => s!"TO_VARCHAR({f}, 'FM999999999999999990.000000')"
    | .polars => s!"CAST(ROUND({f}, 6) AS VARCHAR)"
    | .postgres => s!"CAST(ROUND(CAST({f} AS NUMERIC), 6) AS TEXT)"
  let stripped := if d == .clickhouse then s!"trim(TRAILING '0' FROM {fixed})"
    else if d == .sqlite then s!"rtrim(rtrim({fixed}, '0'), '.')"
    else s!"regexp_replace({fixed}, '0+$', '')"
  let integral := if d == .duckdb then s!"CAST(CAST({f} AS HUGEINT) AS VARCHAR)"
    else s!"CAST(CAST({f} AS DECIMAL(38, 0)) AS {textType d})"
  let floor := if d == .sqlite then s!"cypher_floor({f})" else s!"floor({f})"
  s!"(CASE WHEN {f} IS NULL THEN NULL WHEN {isNaN d f} THEN 'NaN' WHEN {isInf d f} AND {f} > 0 THEN 'Infinity' " ++
    s!"WHEN {isInf d f} THEN '-Infinity' WHEN {f} = {floor} AND abs({f}) < 1e15 THEN {integral} || '.0' ELSE {stripped} END)"

/-- `fn` (`trim`, `ltrim`, `rtrim`) of the characters `chars` around `x`. -/
private def trimOf (d : Dialect) (fn x chars : String) : String :=
  if d == .spark || (d == .polars && fn == "trim") then
    let side := if fn == "ltrim" then "LEADING" else if fn == "rtrim" then "TRAILING" else "BOTH"
    s!"trim({side} {chars} FROM {x})"
  else if d == .clickhouse then
    let side := if fn == "ltrim" then "LEADING" else if fn == "rtrim" then "TRAILING" else "BOTH"
    s!"trim({side} '\\t\\n\\v\\f\\r ' FROM {x})"
  else if d == .postgres && fn == "trim" then s!"btrim({x}, {chars})" else s!"{fn}({x}, {chars})"

/-- Whether text `t` matches the regular expression literal `pattern`. -/
private def regexTest (d : Dialect) (t pattern : String) : String :=
  match d with
  | .trino | .spark | .mysql | .snowflake | .polars => s!"regexp_like({t}, {pattern})"
  | .bigquery => s!"REGEXP_CONTAINS({t}, {pattern})"
  | .clickhouse => s!"match({t}, {pattern})"
  | .sqlite => s!"cypher_regex({t}, {pattern})"
  | .duckdb => s!"regexp_matches({t}, {pattern})"
  | .postgres => s!"({t} ~ {pattern})"

/-- Characters Lean's `String.trim` removes. -/
private def whitespace (d : Dialect) : String :=
  if d == .sqlite then "' ' || char(9) || char(10) || char(11) || char(12) || char(13)"
  else "' ' || chr(9) || chr(10) || chr(11) || chr(12) || chr(13)"



private def direction : SortDir → String
  | .asc => " ASC" | .desc => " DESC"

/-- Cypher sorts null after every value, so descending order puts nulls first. -/
private def nullPlacement (dir : SortDir) : NullsOrder → String
  | .first => " NULLS FIRST" | .last => " NULLS LAST"
  | .providerDefined => if dir == .asc then " NULLS LAST" else " NULLS FIRST"

private def sqliteDistinctType : VTy → Bool
  | .null | .bool | .int | .float | .text | .date => true
  | _ => false

/-! ## Expressions and queries -/

mutual
partial def renderExpr (d : Dialect) (m : Mapping) (ctx : AggCtx) (s : Stack) (e : Expr) : P Typed := do
  if d == .mysql then unsupported d "array-profile expression; use renderPortable"
  match (if (← read) then folded d e else none) with
  | some r => r
  | none => renderExpr' d m ctx s e

partial def renderExpr' (d : Dialect) (m : Mapping) (ctx : AggCtx) (s : Stack) : Expr → P Typed
  | .col l p c => do
    let some x := lookupCol s l p c | throw s!"unknown column {c} at level {l} position {p}"
    pure x
  | .lit v => renderLit d v
  | .cmp op a b => do
    let x ← renderExpr d m ctx s a
    let y ← renderExpr d m ctx s b
    pure ⟨← compareSql d op x y, .bool⟩
  | .and a b => do pure ⟨s!"({← predicate d m ctx s a} AND {← predicate d m ctx s b})", .bool⟩
  | .or a b => do pure ⟨s!"({← predicate d m ctx s a} OR {← predicate d m ctx s b})", .bool⟩
  | .not a => do pure ⟨s!"(NOT {← predicate d m ctx s a})", .bool⟩
  | .isNull a => do
    let x ← renderExpr d m ctx s a
    let cannotBeNull := d == .clickhouse && !x.ty.flat
    pure ⟨if cannotBeNull then "FALSE" else s!"({x.sql} IS NULL)", .bool⟩
  | .isNotNull a => do
    let x ← renderExpr d m ctx s a
    let cannotBeNull := d == .clickhouse && !x.ty.flat
    pure ⟨if cannotBeNull then "TRUE" else s!"({x.sql} IS NOT NULL)", .bool⟩
  | .caseWhen arms otherwise => do
    let fallback ← renderExpr d m ctx s otherwise
    let mut rendered : List (String × Typed) := []
    for (condition, value) in arms do
      let condition ← predicate d m ctx s condition
      if d == .clickhouse && condition == "FALSE" then continue
      rendered := rendered ++ [(condition, ← renderExpr d m ctx s value)]
    if rendered.isEmpty then return fallback
    let ty := rendered.foldl (fun t (_, v) => merge t v.ty) fallback.ty
    let whens ← rendered.mapM fun (c, v) => do pure s!" WHEN {c} THEN {← coerce d v ty}"
    pure ⟨s!"(CASE{String.join whens} ELSE {← coerce d fallback ty} END)", ty⟩
  | .array items => do
    let xs ← items.mapM (renderExpr d m ctx s)
    let elem := xs.foldl (fun t x => merge t x.ty) .null
    let _ ← sqlType d (.list elem)
    pure ⟨← arrayOf d elem (← xs.mapM (coerce d · elem)), .list elem⟩
  | .arith op a b => do arith d op (← renderExpr d m ctx s a) (← renderExpr d m ctx s b)
  | .size a => do
    let x ← renderExpr d m ctx s a
    onAltsT d x fun x => match x.ty with
      | .null => pure ⟨s!"CAST(NULL AS {d.intType})", .int⟩
      | .list _ => pure ⟨cast (lenOf d x.sql) d.intType, .int⟩
      | .text => pure ⟨cast (if d == .postgres then s!"CHAR_LENGTH({x.sql})" else if d == .clickhouse then s!"lengthUTF8({x.sql})" else s!"length({x.sql})") d.intType, .int⟩
      | _ => do pure ⟨unlessNull x.sql (← failAs d "InvalidArgumentType" .int), .int⟩
  | .abs a => do mathCall d "abs" [← renderExpr d m ctx s a]
  | .strPred op a b => do strPred d op (← renderExpr d m ctx s a) (← renderExpr d m ctx s b)
  | .fn name args => renderFn d m ctx s name.toLower args
  | .countStar => aggregate d ctx .countStar ⟨"TRUE", .bool⟩
  | .agg f a => do
    let inner : AggCtx := .none
    let x ← renderExpr d m inner s a
    aggregate d ctx f x
  | .exists q => do
    match ← relOf d m s q with
    | .one _ => pure ⟨"TRUE", .bool⟩
    | .many arr _ _ => pure ⟨s!"({lenOf d arr} > 0)", .bool⟩
  | .sub q => do
    match ← relOf d m s q with
    | .one ((_, x) :: _) => pure x
    | .many arr v ((_, x) :: _) => pure ⟨elementAt d (← transformOf d arr v x.sql) "1", x.ty⟩
    | _ => unsupported d "scalar subquery without columns"

/-- `STARTS WITH`, `ENDS WITH`, `CONTAINS`: null unless both operands are strings. -/
partial def strPred (d : Dialect) (op : StringOp) (x y : Typed) : P Typed := do
  match x.ty, y.ty with
  | .union _, _ => onAltsT d x fun a => strPred d op a y
  | _, .union _ => onAltsT d y fun b => strPred d op x b
  | .text, .text =>
    match op with
    | .startsWith => pure ⟨if d == .sqlite then s!"(instr({x.sql}, {y.sql}) = 1)"
        else s!"{if d == .spark || d == .snowflake then "startswith" else if d == .clickhouse then "startsWith" else "starts_with"}({x.sql}, {y.sql})", .bool⟩
    | .endsWith =>
      if d == .clickhouse then pure ⟨s!"endsWith({x.sql}, {y.sql})", .bool⟩
      else if d == .snowflake then pure ⟨s!"endswith({x.sql}, {y.sql})", .bool⟩
      else if d == .bigquery || d == .polars then pure ⟨s!"ends_with({x.sql}, {y.sql})", .bool⟩ else
      let len := if d == .postgres then "CHAR_LENGTH" else "length"
      pure ⟨s!"(CASE WHEN {x.sql} IS NULL OR {y.sql} IS NULL THEN NULL WHEN {len}({y.sql}) = 0 THEN TRUE " ++
        s!"ELSE substr({x.sql}, {len}({x.sql}) - {len}({y.sql}) + 1) = {y.sql} END)", .bool⟩
    | .contains => pure ⟨if d == .spark then s!"(instr({x.sql}, {y.sql}) > 0 OR {y.sql} = '')"
        else if d == .snowflake then s!"CONTAINS({x.sql}, {y.sql})"
        else if d == .clickhouse then s!"(positionUTF8({x.sql}, {y.sql}) > 0 OR {y.sql} = '')"
        else if d == .sqlite then s!"(instr({x.sql}, {y.sql}) > 0)"
        else s!"(strpos({x.sql}, {y.sql}) > 0 OR {y.sql} = '')", .bool⟩
  | _, _ => pure ⟨s!"CAST(NULL AS {d.boolType})", .bool⟩

partial def predicate (d : Dialect) (m : Mapping) (ctx : AggCtx) (s : Stack) (e : Expr) : P String := do
  let x ← renderExpr d m ctx s e
  match x.ty with
  | .bool => pure x.sql
  | .null => pure s!"CAST(NULL AS {d.boolType})"
  | _ => unsupported d s!"predicate over {x.ty.name}"

/-- Cypher arithmetic (`Value.arith`). -/
partial def arith (d : Dialect) (op : ArithOp) (x y : Typed) : P Typed := do
  match x.ty, y.ty with
  | .union _, _ => onAltsT d x fun a => arith d op a y
  | _, .union _ => onAltsT d y fun b => arith d op x b
  | .null, _ | _, .null =>
    let ty := if op == .add && (x.ty matches .list _ || y.ty matches .list _) then merge x.ty y.ty else .null
    pure ⟨← typedNull d ty, ty⟩
  | .int, .int =>
    match op with
    | .add => pure ⟨s!"({x.sql} + {y.sql})", .int⟩
    | .sub => pure ⟨s!"({x.sql} - {y.sql})", .int⟩
    | .mul => pure ⟨s!"({x.sql} * {y.sql})", .int⟩
    | .div => do
      if d == .clickhouse then unsupported d "integer division with runtime zero checking"
      if d == .polars then pure ⟨tdiv d x.sql y.sql, .int⟩
      else pure ⟨s!"(CASE WHEN {y.sql} = 0 THEN {← failAs d "DivisionByZero" .int} ELSE {tdiv d x.sql y.sql} END)", .int⟩
    | .mod => do
      if d == .clickhouse then unsupported d "integer modulo with runtime zero checking"
      if d == .polars then pure ⟨s!"({x.sql} % {y.sql})", .int⟩
      else pure ⟨s!"(CASE WHEN {y.sql} = 0 THEN {← failAs d "DivisionByZero" .int} ELSE {x.sql} % {y.sql} END)", .int⟩
    | .pow => pure ⟨if d == .sqlite then s!"cypher_math_power({cast x.sql (doubleType d)}, {cast y.sql (doubleType d)})"
        else s!"power({cast x.sql (doubleType d)}, {cast y.sql (doubleType d)})", .float⟩
  | .text, .text | .text, .int | .int, .text =>
    if op != .add then unsupported d "arithmetic over strings" else
    pure ⟨s!"({text d x.sql} || {text d y.sql})", .text⟩
  | .list a, .list b =>
    if op != .add then unsupported d "arithmetic over lists" else
    let elem := merge a b
    do pure ⟨concatOf d (← coerce d x (.list elem)) (← coerce d y (.list elem)), .list elem⟩
  | .list a, _ =>
    if op != .add then unsupported d "arithmetic over lists" else do
    let elem := merge a y.ty
    let sql := concatOf d (← coerce d x (.list elem)) (← arrayOf d elem [← coerce d y elem])
    pure ⟨if d == .clickhouse then sql else nullGuard [x.sql] sql, .list elem⟩
  | _, .list b =>
    if op != .add then unsupported d "arithmetic over lists" else do
    let elem := merge b x.ty
    let sql := concatOf d (← arrayOf d elem [← coerce d x elem]) (← coerce d y (.list elem))
    pure ⟨if d == .clickhouse then sql else nullGuard [y.sql] sql, .list elem⟩
  | a, b =>
    if a.isNumber && b.isNumber then
      let fx := cast x.sql (doubleType d)
      let fy := cast y.sql (doubleType d)
      let value := match op with
        | .add => s!"({fx} + {fy})" | .sub => s!"({fx} - {fy})" | .mul => s!"({fx} * {fy})"
        | .div => s!"({fx} / {fy})"
        | .mod => if d == .spark then s!"({fx} % {fy})"
            else s!"({fx} - {fy} * {if d == .sqlite then "cypher_trunc" else if d == .trino then "truncate" else "trunc"}({fx} / {fy}))"
        | .pow => if d == .sqlite then s!"cypher_math_power({fx}, {fy})" else s!"power({fx}, {fy})"
      -- PostgreSQL raises on a float division by zero; Cypher gives the IEEE result.
      if (d == .postgres || d == .spark) && (op == .div || op == .mod) then
        let nan := cast "'NaN'" (doubleType d)
        let ieee := if op == .mod then nan else
          s!"CASE WHEN {isNaN d "_fx"} OR _fx = 0 THEN {nan} " ++
          s!"WHEN (_fx > 0) <> ({text d "_fy"} LIKE '-%') THEN {cast "'Infinity'" (doubleType d)} " ++
          s!"ELSE {cast "'-Infinity'" (doubleType d)} END"
        let body := match op with
          | .div => "_fx / _fy"
          | _ => if d == Dialect.sqlite then "_fx - _fy * cypher_trunc(_fx / _fy)"
            else if d == Dialect.spark then "_fx % _fy" else "_fx - _fy * trunc(_fx / _fy)"
        return ⟨bindAll d [("_fx", fx), ("_fy", fy)] s!"CASE WHEN _fy = 0 THEN {ieee} ELSE {body} END", .float⟩
      pure ⟨value, .float⟩
    else unsupported d s!"arithmetic over {a.name} and {b.name}"

/-- A numeric function of Lean's `mathFn` family or `abs`/`sign`. -/
partial def mathCall (d : Dialect) (name : String) (args : List Typed) : P Typed := do
  match args with
  | [x] => onAltsT d x fun x => do
    if x.ty == .null then return ⟨"CAST(NULL AS BIGINT)", .null⟩
    unless x.ty.isNumber do return ⟨unlessNull x.sql (← failAs d "InvalidArgumentType" .float), .float⟩
    let f := cast x.sql (doubleType d)
    let mathFn := fun fn => if d == .sqlite then s!"cypher_math_{fn}({f})" else s!"{fn}({f})"
    let floorFn := if d == .sqlite then s!"cypher_floor({f})" else s!"floor({f})"
    match name with
    | "abs" => pure ⟨s!"abs({x.sql})", x.ty⟩
    | "sign" => pure ⟨if d == .sqlite then s!"cypher_math_sign({f})" else s!"sign({x.sql})", .int⟩
    | "ceil" => pure ⟨mathFn "ceil", .float⟩
    | "floor" => pure ⟨floorFn, .float⟩
    | "round" => pure ⟨if d == .sqlite then s!"cypher_floor({f} + 0.5)" else s!"floor({f} + 0.5)", .float⟩
    | "sqrt" | "exp" | "log" | "log10" | "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "degrees" | "radians" =>
      pure ⟨mathFn name, .float⟩
    | "cot" => pure ⟨if d == .sqlite then s!"(1.0 / cypher_math_tan({f}))" else s!"(1.0 / tan({f}))", .float⟩
    | "haversin" => pure ⟨if d == .sqlite then s!"((1.0 - cypher_math_cos({f})) / 2.0)" else s!"((1.0 - cos({f})) / 2.0)", .float⟩
    | _ => unsupported d s!"function {name}"
  | _ => unsupported d s!"function {name}/{args.length}"

/-- An aggregate over the rows of `ctx`. -/
partial def aggregate (d : Dialect) (ctx : AggCtx) (f : AggFn) (x : Typed) : P Typed := do
  let empty ← arrayOf d x.ty []
  match ctx with
  | .none => unsupported d "aggregate outside a grouping"
  | .rows ord =>
    let ordered := s!" ORDER BY {ord}"
    let chCollect := s!"arrayMap(_p -> _p.2, arraySort(_p -> _p.1, groupArray(tuple({ord}, {x.sql}))))"
    let sparkAllValues := s!"transform(array_sort(collect_list(named_struct('o', {ord}, 'v', {x.sql})), (_l, _r) -> CASE WHEN _l.o < _r.o THEN -1 WHEN _l.o > _r.o THEN 1 ELSE 0 END), _c -> _c.v)"
    let agg := if d == .sqlite then "json_group_array" else "array_agg"
    let allValues := if d == .spark then sparkAllValues else if d == .clickhouse then chCollect
      else if d == .snowflake then s!"COALESCE(ARRAY_AGG({x.sql}) WITHIN GROUP ({ordered}), {empty})"
      else s!"COALESCE({agg}({x.sql}{ordered}), {empty})"
    let collect := if d == .spark then s!"filter({allValues}, _c -> _c IS NOT NULL)"
      else if d == .clickhouse then s!"arrayFilter(_x -> isNotNull(_x), {chCollect})"
      else if d == .snowflake then s!"COALESCE(ARRAY_AGG({x.sql}) WITHIN GROUP ({ordered}), {empty})"
      else if d == .bigquery then s!"COALESCE(ARRAY_AGG({x.sql} IGNORE NULLS{ordered}), {empty})"
      else if d == .polars then s!"COALESCE(ARRAY_AGG({x.sql}{ordered}), {empty})"
      else s!"COALESCE({agg}({x.sql}{ordered}) FILTER (WHERE {x.sql} IS NOT NULL), {empty})"
    match f with
    | .countStar => pure ⟨"count(*)", .int⟩
    | .count => pure ⟨s!"count({x.sql})", .int⟩
    | .countDistinct =>
      if d == .sqlite && !sqliteDistinctType x.ty then unsupported d "count(DISTINCT over compound values)"
      else pure ⟨s!"count(DISTINCT {textOperand d x.ty x.sql})", .int⟩
    | .collect => let _ ← sqlType d (.list x.ty); pure ⟨collect, .list x.ty⟩
    | .collectList =>
      let _ ← sqlType d (.list x.ty)
      pure ⟨allValues, .list x.ty⟩
    | .collectDistinct => do pure ⟨← distinctList d ⟨collect, .list x.ty⟩, .list x.ty⟩
    | .sum => match x.ty with
      | .int => pure ⟨s!"COALESCE(CAST(sum({x.sql}) AS {d.intType}), {intLit d 0})", .int⟩
      | .null => pure ⟨intLit d 0, .int⟩
      | .float => pure ⟨s!"COALESCE(sum({x.sql}), {cast "0" (doubleType d)})", .float⟩
      | t => unsupported d s!"sum over {t.name}"
    | .avg => match x.ty with
      | .int | .float => pure ⟨s!"avg({cast x.sql (doubleType d)})", .float⟩
      | .null => pure ⟨s!"CAST(NULL AS {doubleType d})", .float⟩
      | t => unsupported d s!"avg over {t.name}"
    | .min | .max =>
      let fn := if f == .min then "min" else "max"
      if d == .sqlite && x.ty == .date then
        pure ⟨s!"cypher_epoch_date({fn}(cypher_epoch_days({x.sql})))", .date⟩
      else if d == .sqlite && x.ty == .localdatetime then
        unsupported d s!"{fn} over localdatetime"
      else if native x.ty || x.ty == .float then pure ⟨s!"{fn}({textOperand d x.ty x.sql})", x.ty⟩
      else if x.ty == .null then pure x
      else if d == .postgres || d == .sqlite then unsupported d s!"{fn} over {x.ty.name}"
      else do
        let (k, _) ← elementKey d x
        let byFn := if d == .trino || d == .spark then s!"{fn}_by" else s!"arg_{fn}"
        pure ⟨if d == .clickhouse then s!"{if f == .min then "argMin" else "argMax"}({x.sql}, {k})"
          else s!"{byFn}({x.sql}, {k}) FILTER (WHERE {x.sql} IS NOT NULL)", x.ty⟩
  | .array arr var =>
    let values ← transformOf d arr var x.sql
    let w ← fresh
    let nonNull ← filterOf d values w s!"{w} IS NOT NULL"
    match f with
    | .countStar => pure ⟨cast (lenOf d arr) "BIGINT", .int⟩
    | .count => pure ⟨cast (lenOf d nonNull) "BIGINT", .int⟩
    | .collectList => pure ⟨values, .list x.ty⟩
    | .collect => pure ⟨nonNull, .list x.ty⟩
    | .collectDistinct => do pure ⟨← distinctList d ⟨nonNull, .list x.ty⟩, .list x.ty⟩
    | .countDistinct => do pure ⟨cast (lenOf d (← distinctList d ⟨nonNull, .list x.ty⟩)) "BIGINT", .int⟩
    | .sum | .avg | .min | .max =>
      if (f == .sum || f == .avg) && !x.ty.isNumber then
        unsupported d s!"{if f == .sum then "sum" else "avg"} over {x.ty.name} in a list"
      else if !(x.ty.isNumber || native x.ty) then unsupported d s!"aggregate over {x.ty.name} in a list" else do
      let sql ← share d ⟨nonNull, .list x.ty⟩ fun vs => do
        let total (zero : String) : P String := match d with
          | .mysql | .snowflake | .polars => unsupported d "list aggregate"
          | .clickhouse => pure s!"arraySum({vs.sql})"
          | .sqlite => pure s!"COALESCE((SELECT sum(value) FROM json_each({vs.sql})), {zero})"
          | .duckdb => pure s!"COALESCE(list_sum({vs.sql}), {zero})"
          | .spark => pure s!"aggregate({vs.sql}, {zero}, (_s, _x) -> _s + _x, _s -> _s)"
          | .bigquery => pure s!"COALESCE((SELECT SUM(_x) FROM UNNEST({vs.sql}) AS _x), {zero})"
          | .postgres | .trino => pure s!"reduce({vs.sql}, {zero}, (_s, _x) -> _s + _x, _s -> _s)"
        match f, x.ty with
        | .sum, .int => do
          let sum ← total (intLit d 0)
          pure (NativeTemporal.cast sum d.intType)
        | .sum, .float => total (cast "0" (doubleType d))
        | .avg, _ => do
          let sum ← match d with
            | .mysql | .snowflake | .polars => unsupported d "list aggregate"
            | .sqlite => pure s!"(SELECT sum(CAST(value AS REAL)) FROM json_each({vs.sql}))"
            | .clickhouse => pure s!"arraySum(_a -> toFloat64(_a), {vs.sql})"
            | .duckdb => pure s!"list_sum(list_transform({vs.sql}, lambda _a: CAST(_a AS DOUBLE)))"
            | .spark => pure s!"aggregate({vs.sql}, CAST(0 AS DOUBLE), (_s, _x) -> _s + CAST(_x AS DOUBLE), _s -> _s)"
            | .bigquery => pure s!"(SELECT SUM(CAST(_a AS FLOAT64)) FROM UNNEST({vs.sql}) AS _a)"
            | .postgres | .trino => pure s!"reduce({vs.sql}, CAST(0 AS DOUBLE), (_s, _x) -> _s + CAST(_x AS DOUBLE), _s -> _s)"
          pure s!"(CASE WHEN {lenOf d vs.sql} = 0 THEN NULL ELSE {sum} / {lenOf d vs.sql} END)"
        | .min, .date => pure (if d == .sqlite then s!"cypher_epoch_date((SELECT min(cypher_epoch_days(value)) FROM json_each({vs.sql})))" else if d == .duckdb then s!"list_min({vs.sql})" else s!"array_min({vs.sql})")
        | .max, .date => pure (if d == .sqlite then s!"cypher_epoch_date((SELECT max(cypher_epoch_days(value)) FROM json_each({vs.sql})))" else if d == .duckdb then s!"list_max({vs.sql})" else s!"array_max({vs.sql})")
        | .min, .localdatetime | .max, .localdatetime => unsupported d "min/max over localdatetime list"
        | .min, _ => do
          if d == .mysql then unsupported d "list aggregate"
          else if d == .clickhouse then
            let ty ← sqlType d x.ty
            pure s!"if(length({vs.sql}) = 0, CAST(NULL AS {ty}), arrayMin({vs.sql}))"
          else pure (if d == .sqlite then s!"(SELECT min(value) FROM json_each({vs.sql}))" else if d == .duckdb then s!"list_min({vs.sql})" else s!"array_min({vs.sql})")
        | .max, _ => do
          if d == .mysql then unsupported d "list aggregate"
          else if d == .clickhouse then
            let ty ← sqlType d x.ty
            pure s!"if(length({vs.sql}) = 0, CAST(NULL AS {ty}), arrayMax({vs.sql}))"
          else pure (if d == .sqlite then s!"(SELECT max(value) FROM json_each({vs.sql}))" else if d == .duckdb then s!"list_max({vs.sql})" else s!"array_max({vs.sql})")
        | _, t => unsupported d s!"aggregate over {t.name}"
      pure (Typed.mk sql (if f == .avg then .float else x.ty))

/-- The distinct elements of a list, first occurrences in order. -/
partial def distinctList (d : Dialect) (xs : Typed) : P String := do
  match d with
  | .sqlite =>
    match xs.ty with
    | .list elem =>
      if sqliteDistinctType elem then pure s!"cypher_list_distinct({xs.sql})"
      else unsupported d s!"collect(DISTINCT over {elem.name})"
    | _ => unsupported d "collect(DISTINCT over non-list)"
  | .clickhouse => pure s!"arrayDistinct({xs.sql})"
  | .trino | .spark | .snowflake => pure s!"array_distinct({xs.sql})"
  | .bigquery => pure s!"ARRAY(SELECT DISTINCT _x FROM UNNEST({xs.sql}) AS _x)"
  | .duckdb => share d xs fun xs => do
    let v ← fresh
    let i ← fresh "_i"
    pure s!"list_filter({xs.sql}, lambda {v}, {i}: NOT list_contains(list_slice({xs.sql}, 1, {i} - 1), {v}))"
  | .mysql | .postgres | .polars => unsupported d "collect(DISTINCT ...)"

/-- A function call; `name` is lower-cased. -/
partial def renderFn (d : Dialect) (m : Mapping) (ctx : AggCtx) (s : Stack) (name : String) (args : List Expr) :
    P Typed := do
  let render := renderExpr d m ctx s
  if name.startsWith "cypher_temporal." then
    return ← temporalCall d m ctx s (name.drop "cypher_temporal.".length) args
  match name, args with
  | "__graph_public", [a] => render a
  | "__pg_param", [.lit (.int idx)] => pure ⟨s!"${idx}", .int⟩
  | "__pg_param", [.lit (.int idx), .lit (.string tyStr)] =>
    let ty : VTy := match tyStr with
      | "text" => .text
      | "float" | "double" => .float
      | "bool" | "boolean" => .bool
      | "timestamp" => .localdatetime
      | "date" => .date
      | _ => .int
    pure ⟨s!"${idx}", ty⟩
  | "lower", [a] => renderFn d m ctx s "tolower" [a]
  | "upper", [a] => renderFn d m ctx s "toupper" [a]
  | "length", [a] | "char_length", [a] => do
    let x ← render a
    pure ⟨cast (if d == .postgres then s!"CHAR_LENGTH({x.sql})" else s!"length({x.sql})") "BIGINT", .int⟩
  | "concat", xs => do
    let rs ← xs.mapM render
    pure ⟨s!"CONCAT({comma (rs.map (·.sql))})", .text⟩
  | "date_trunc", [.lit (.string unit), a] => do
    let x ← render a
    pure ⟨s!"date_trunc({quote unit}, {x.sql})", .localdatetime⟩
  | "extract", [.lit (.string field), a] => do
    let x ← render a
    pure ⟨cast s!"EXTRACT({field} FROM {x.sql})" "BIGINT", .int⟩
  | "now", [] | "current_timestamp", [] => pure ⟨"NOW()", .localdatetime⟩
  | "current_date", [] => pure ⟨"CURRENT_DATE", .date⟩
  | "__pg_like", [a, b] => do
    let xa ← render a; let xb ← render b
    pure ⟨s!"({xa.sql} LIKE {xb.sql})", .bool⟩
  | "__pg_ilike", [a, b] => do
    let xa ← render a; let xb ← render b
    pure ⟨s!"({xa.sql} ILIKE {xb.sql})", .bool⟩
  | "__pg_concat", [a, b] => do
    let xa ← render a; let xb ← render b
    pure ⟨s!"({xa.sql} || {xb.sql})", .text⟩
  | "__pg_jsonb_text", [a, b] => do
    let xa ← render a; let xb ← render b
    pure ⟨s!"({xa.sql} ->> {xb.sql})", .text⟩
  | "__pg_jsonb_get", [a, b] => do
    let xa ← render a; let xb ← render b
    pure ⟨s!"({xa.sql} -> {xb.sql})", .text⟩
  | "__pg_regex", [a, b] => do
    let xa ← render a; let xb ← render b
    pure ⟨s!"({xa.sql} ~ {xb.sql})", .bool⟩
  | "__pg_iregex", [a, b] => do
    let xa ← render a; let xb ← render b
    pure ⟨s!"({xa.sql} ~* {xb.sql})", .bool⟩
  | "jsonb_build_object", xs => do
    let rs ← xs.mapM render
    pure ⟨s!"JSONB_BUILD_OBJECT({comma (rs.map (·.sql))})", .text⟩
  | "jsonb_typeof", [a] => do
    let x ← render a; pure ⟨s!"JSONB_TYPEOF({x.sql})", .text⟩
  | "split_part", [a, b, c] => do
    let xa ← render a; let xb ← render b; let xc ← render c
    pure ⟨s!"SPLIT_PART({xa.sql}, {xb.sql}, {xc.sql})", .text⟩
  | "array_position", [a, b] => do
    let xa ← render a; let xb ← render b
    pure ⟨s!"ARRAY_POSITION({xa.sql}, {xb.sql})", .int⟩
  | "cardinality", [a] => do
    let x ← render a; pure ⟨s!"CARDINALITY({x.sql})", .int⟩
  | "bool_or", [a] => do
    let x ← render a; pure ⟨s!"BOOL_OR({x.sql})", .bool⟩
  | "array_agg", [a] => do
    let x ← render a; pure ⟨s!"ARRAY_AGG({x.sql})", .text⟩
  | "jsonb_agg", [a] => do
    let x ← render a; pure ⟨s!"JSONB_AGG({x.sql})", .text⟩
  | "string_agg", [a, b] => do
    let xa ← render a; let xb ← render b
    pure ⟨s!"STRING_AGG({xa.sql}, {xb.sql})", .text⟩
  | "map", entries =>
    let some fields := mapFields entries | unsupported d "map with computed keys"
    let fields ← (normalizeFields fields).mapM fun (k, e) => do pure (k, ← render e)
    let ty : VTy := .map (fields.map fun (k, x) => (k, x.ty))
    let _ ← sqlType d ty
    if fields.isEmpty then return ⟨structOf d [("e", "TRUE", "BOOLEAN")], ty⟩
    let parts ← fields.zipIdx.mapM fun ((_, x), i) => do pure (s!"f{i}", x.sql, ← sqlType d x.ty)
    pure ⟨structOf d parts, ty⟩
  | "property", [obj, .lit (.string key)] => do property d (← render obj) key
  | "cypher_subscript", [a, i] => do subscript d (← render a) (← render i)
  | "cypher_slice", [a, lo, hi] => do
    let constantBounds := match lo, hi with
      | .lit (.int _), .lit (.int _) => true
      | _, _ => false
    let x ← render a
    let lo ← render lo
    let hi ← render hi
    match x.ty with
    | .null => pure x
    | .list _ =>
      if lo.ty != .int && lo.ty != .null || hi.ty != .int && hi.ty != .null then
        unsupported d "slice bounds that may not be integers"
      if lo.ty == .null || hi.ty == .null then return ⟨← typedNull d x.ty, x.ty⟩
      if d == .clickhouse && !constantBounds then
        unsupported d "list slice with nullable bounds (nullable arrays are not representable)"
      let sql ← share d x fun x => do
        let n := lenOf d x.sql
        let greatest := if d == .sqlite then "max" else "GREATEST"
        let least := if d == .sqlite then "min" else "LEAST"
        let norm := fun (b : String) =>
          s!"CASE WHEN {b} IS NULL THEN NULL ELSE {greatest}(0, {least}({n}, CASE WHEN {b} < 0 THEN {b} + {n} ELSE {b} END)) END"
        if d == .clickhouse then
          let lo' := norm lo.sql
          let hi' := norm hi.sql
          let sliced ← sliceOf d x.sql s!"({lo'}) + 1" s!"GREATEST(0, ({hi'}) - ({lo'}))"
          pure sliced
        else
          let count := if d == .sqlite then "max(0, _hi - _lo)" else "GREATEST(0, _hi - _lo)"
          let sliced ← sliceOf d x.sql "_lo + 1" count
          pure (bindAll d [("_lo", norm lo.sql), ("_hi", norm hi.sql)]
            s!"CASE WHEN _lo IS NULL OR _hi IS NULL THEN NULL ELSE {sliced} END")
      pure ⟨if d == .clickhouse then sql else nullGuard [x.sql] sql, x.ty⟩
    | t => unsupported d s!"slice of {t.name}"
  | "cypher_range", bounds => do
    if d == .clickhouse then unsupported d "range (zero-step and type errors require eager runtime checks)"
    let xs ← bounds.mapM render
    unless xs.length == 2 || xs.length == 3 do unsupported d s!"range/{xs.length}"
    if xs.any (·.ty == .null) then return ⟨← typedNull d (.list .int), .list .int⟩
    unless xs.all (·.ty == .int) do
      return ⟨← failAs d "InvalidArgumentType" (.list .int), .list .int⟩
    let step := (xs[2]?.map (·.sql)).getD (intLit d 1)
    let names := ["_ra", "_rb", "_rs"]
    let body ← match d with
      | .mysql | .polars => unsupported d "list range"
      | .sqlite => pure "cypher_range(_ra, _rb, _rs)"
      | .clickhouse => pure "range(toInt64(_ra), toInt64(_rb + if(_rs > 0, 1, -1)), toInt64(_rs))"
      | .duckdb => pure "generate_series(_ra, _rb, _rs)"
      | .spark => pure "CASE WHEN (_rs > 0 AND _ra > _rb) OR (_rs < 0 AND _ra < _rb) THEN CAST(array() AS ARRAY<BIGINT>) ELSE sequence(_ra, _rb, _rs) END"
      | .trino => pure "CASE WHEN (_rs > 0 AND _ra > _rb) OR (_rs < 0 AND _ra < _rb) THEN CAST(ARRAY[] AS ARRAY(BIGINT)) ELSE sequence(_ra, _rb, _rs) END"
      | .snowflake => pure "ARRAY_GENERATE_RANGE(_ra, _rb + CASE WHEN _rs > 0 THEN 1 ELSE -1 END, _rs)"
      | .bigquery => pure "GENERATE_ARRAY(_ra, _rb, _rs)"
      | .postgres => pure "ARRAY(SELECT generate_series(_ra, _rb, _rs))"
    let zero ← failAs d "NumberOutOfRange" (.list .int)
    pure ⟨bindAll d (names.zip [xs[0]!.sql, xs[1]!.sql, step])
      s!"CASE WHEN _ra IS NULL OR _rb IS NULL OR _rs IS NULL THEN NULL WHEN _rs = 0 THEN {zero} ELSE {body} END", .list .int⟩
  | "regex_match", [a, b] => do
    let x ← render a
    let y ← render b
    if x.ty == .null || y.ty == .null then return ⟨s!"CAST(NULL AS {d.boolType})", .bool⟩
    unless x.ty == .text && y.ty == .text do unsupported d "regex_match over non-strings"
    pure ⟨nullGuard [x.sql, y.sql] (regexTest d x.sql y.sql), .bool⟩
  | "cypher_in", [a, b] => do pure ⟨← membership d (← render a) (← render b), .bool⟩
  | "cypher_coalesce", xs => do
    let xs ← xs.mapM render
    let ty := xs.foldl (fun t x => merge t x.ty) .null
    if xs.isEmpty then return ⟨"NULL", .null⟩
    pure ⟨s!"COALESCE({comma (← xs.mapM (coerce d · ty))})", ty⟩
  | "cypher_xor", [a, b] => do
    let x ← predicate d m ctx s a
    let y ← predicate d m ctx s b
    pure ⟨s!"({x} <> {y})", .bool⟩
  | "keys", [a] => do
    let x ← render a
    onAltsT d x fun x => match x.ty with
      | .null => do pure ⟨← typedNull d (.list .text), .list .text⟩
      | .map fs => do
        let keys ← arrayOf d .text (fs.map (quote ·.1))
        pure ⟨if d == .clickhouse then keys else unlessNull x.sql keys, .list .text⟩
      | t => unsupported d s!"keys of {t.name}"
  | "properties", [a] => do
    let x ← render a
    match x.ty with
    | .null | .map _ => pure x
    | t => unsupported d s!"properties of {t.name}"
  | "head", [a] | "last", [a] => do
    let x ← render a
    match x.ty with
    | .null => pure x
    | .list e => pure ⟨elementAt d x.sql (if name == "head" then "1" else "-1"), e⟩
    | t => unsupported d s!"{name} of {t.name}"
  | "tail", [a] => do
    let x ← render a
    match x.ty with
    | .null => pure x
    | .list _ => do
      let sql ← share d x fun x => sliceOf d x.sql "2" (lenOf d x.sql)
      pure (Typed.mk sql x.ty)
    | t => unsupported d s!"tail of {t.name}"
  | "reverse", [a] => do
    let x ← render a
    match x.ty with
    | .null => pure x
    | .text => pure ⟨if d == .sqlite then s!"cypher_reverse({x.sql})"
        else s!"{if d == .clickhouse then "reverseUTF8" else "reverse"}({x.sql})", .text⟩
    | .list _ =>
      match d with
      | .clickhouse => pure ⟨s!"arrayReverse({x.sql})", x.ty⟩
      | .mysql | .snowflake | .polars => unsupported d "list reverse"
      | .sqlite => pure ⟨s!"cypher_list_reverse({x.sql})", x.ty⟩
      | .duckdb => pure ⟨s!"list_reverse({x.sql})", x.ty⟩
      | .trino | .spark => pure ⟨s!"reverse({x.sql})", x.ty⟩
      | .bigquery => pure ⟨s!"ARRAY_REVERSE({x.sql})", x.ty⟩
      | .postgres => do
        let sql ← share d x fun x => pure (s!"(CASE WHEN {x.sql} IS NULL THEN NULL ELSE ARRAY(SELECT _r FROM " ++
          s!"unnest({x.sql}) WITH ORDINALITY AS _rev(_r, _o) ORDER BY _o DESC) END)")
        pure ⟨sql, x.ty⟩
    | t => unsupported d s!"reverse of {t.name}"
  | "cypher_convert.tostring", [a] => do convert d "tostring" (← render a)
  | "cypher_convert.toboolean", [a] => do convert d "toboolean" (← render a)
  | "cypher_convert.tointeger", [a] => do convert d "tointeger" (← render a)
  | "cypher_convert.tofloat", [a] => do convert d "tofloat" (← render a)
  | "toupper", [a] | "tolower", [a] | "trim", [a] | "ltrim", [a] | "rtrim", [a] => do
    let x ← render a
    match x.ty with
    | .null => pure ⟨cast "NULL" (textType d), .text⟩
    | .text =>
      let sql := match name with
        | "toupper" => s!"{if d == .clickhouse then "upperUTF8" else "upper"}({x.sql})"
        | "tolower" => s!"{if d == .clickhouse then "lowerUTF8" else "lower"}({x.sql})"
        | "trim" => trimOf d "trim" x.sql (whitespace d)
        | "ltrim" => trimOf d "ltrim" x.sql (whitespace d)
        | _ => trimOf d "rtrim" x.sql (whitespace d)
      pure ⟨sql, .text⟩
    | t => unsupported d s!"{name} of {t.name}"
  | "substring", a :: rest | "left", a :: rest | "right", a :: rest => do
    let x ← render a
    let ns ← rest.mapM render
    if x.ty == .null then return ⟨cast "NULL" (textType d), .text⟩
    unless x.ty == .text && ns.all (·.ty == .int) do unsupported d s!"{name} over these types"
    let x : Typed := ⟨text d x.sql, .text⟩
    -- PostgreSQL's `substr` takes INTEGER positions.
    let ns := if d == .postgres then ns.map fun n => ⟨cast n.sql "INTEGER", n.ty⟩ else ns
    let negative ← if d == .clickhouse then pure "" else failAs d "InvalidArgumentValue" .text
    let staticNonnegative := rest.all fun
      | .lit (.int n) => n ≥ 0
      | _ => false
    if d == .clickhouse && !staticNonnegative then
      unsupported d "substring with dynamic or negative bounds (runtime error arm is eager in array lambdas)"
    let guard := fun (body : String) =>
      if d == .clickhouse then body
      else s!"(CASE WHEN {String.intercalate " OR " (ns.map (s!"{·.sql} < 0"))} THEN {negative} ELSE {body} END)"
    match name, ns with
    | "substring", [a] => pure ⟨guard s!"{if d == .clickhouse then "substringUTF8" else "substr"}({x.sql}, {a.sql} + 1)", .text⟩
    | "substring", [a, l] => pure ⟨guard s!"{if d == .clickhouse then "substringUTF8" else "substr"}({x.sql}, {a.sql} + 1, {l.sql})", .text⟩
    | "left", [n] => pure ⟨guard s!"{if d == .clickhouse then "substringUTF8" else "substr"}({x.sql}, 1, {n.sql})", .text⟩
    | "right", [n] =>
      let len := if d == .postgres then "CHAR_LENGTH" else if d == .clickhouse then "lengthUTF8" else "length"
      let start := if d == .sqlite then "max(1, " else "GREATEST(1, "
      pure ⟨guard s!"{if d == .clickhouse then "substringUTF8" else "substr"}({x.sql}, {start}{len}({x.sql}) - {n.sql} + 1))", .text⟩
    | _, _ => unsupported d s!"{name}/{args.length}"
  | "replace", [a, b, c] => do
    let xs ← [a, b, c].mapM render
    if xs.any (·.ty == .null) then return ⟨cast "NULL" (textType d), .text⟩
    unless xs.all (·.ty == .text) do unsupported d "replace over non-strings"
    let replacement := if d == .clickhouse then
        s!"if({xs[1]!.sql} = '', {xs[0]!.sql}, replaceAll({xs[0]!.sql}, if({xs[1]!.sql} = '', 'x', {xs[1]!.sql}), {xs[2]!.sql}))"
      else s!"(CASE WHEN {xs[1]!.sql} = '' THEN {xs[0]!.sql} ELSE replace({xs[0]!.sql}, {xs[1]!.sql}, {xs[2]!.sql}) END)"
    pure ⟨replacement, .text⟩
  | "split", [a, b] => do
    let x ← render a
    let y ← render b
    if x.ty == .null || y.ty == .null then return ⟨← typedNull d (.list .text), .list .text⟩
    unless x.ty == .text && y.ty == .text do unsupported d "split over non-strings"
    let sql ← match d with
      | .mysql | .polars => unsupported d "list split"
      | .clickhouse => pure s!"splitByString({y.sql}, {x.sql})"
      | .duckdb => pure s!"string_split({x.sql}, {y.sql})"
      | .trino | .snowflake | .bigquery => pure s!"split({x.sql}, {y.sql})"
      | .spark => pure s!"split({x.sql}, concat('\\Q', replace({y.sql}, '\\E', '\\E\\\\E\\Q'), '\\E'))"
      | .sqlite => pure s!"cypher_split({x.sql}, {y.sql})"
      | .postgres => pure s!"string_to_array({x.sql}, {y.sql})"
    pure ⟨sql, .list .text⟩
  | "pow", [a, b] => do arith d .pow (← render a) (← render b)
  | "atan2", [a, b] => do
    let x ← render a
    let y ← render b
    unless (x.ty.isNumber || x.ty == .null) && (y.ty.isNumber || y.ty == .null) do unsupported d "atan2 over non-numbers"
    pure ⟨if d == .sqlite then s!"cypher_math_atan2({cast x.sql (doubleType d)}, {cast y.sql (doubleType d)})"
      else s!"atan2({cast x.sql (doubleType d)}, {cast y.sql (doubleType d)})", .float⟩
  | "pi", [] => pure ⟨if d == .sqlite then "cypher_pi()" else if d == .bigquery then "ACOS(-1)" else "pi()", .float⟩
  | "e", [] => pure ⟨if d == .sqlite then s!"cypher_math_exp({cast "1" (doubleType d)})"
      else s!"exp({cast "1" (doubleType d)})", .float⟩
  | "rand", [] => pure ⟨if d == .sqlite then "cypher_random()" else if d == .clickhouse then "randCanonical()"
      else if d == .bigquery then "RAND()"
      else if d == .snowflake then "UNIFORM(0::FLOAT, 1::FLOAT, RANDOM())"
      else "random()", .float⟩
  | n, [a] =>
    if ["abs", "sign", "ceil", "floor", "round", "sqrt", "exp", "log", "log10", "sin", "cos", "tan",
        "cot", "asin", "acos", "atan", "degrees", "radians", "haversin"].contains n then do
      mathCall d n [← render a]
    else unsupported d s!"function {n}"
  | n, xs => unsupported d s!"function {n}/{xs.length}"

/-- `x.key` (`propOf`): a map field, a temporal component, or null. -/
partial def property (d : Dialect) (x : Typed) (key : String) : P Typed := do
  onAltsT d x fun x => do
    match x.ty with
    | .null => pure ⟨"NULL", .null⟩
    | .map fs =>
      match fs.zipIdx.find? (·.1.1 == key) with
      | some ((_, t), i) => pure ⟨field d x.sql s!"f{i}", t⟩
      | none => pure ⟨"NULL", .null⟩
    | .date => pure (component (dateComponent d key x.sql))
    | .localtime => pure (component (timeComponent d key x.sql))
    | .localdatetime =>
      match dateComponent d key "_c", timeComponent d key "_c" with
      | none, none => pure ⟨"NULL", .null⟩
      | _, _ => do
        let sql ← share d x fun x => pure ((dateComponent d key (epochPlus d (dayPart d x.sql))).orElse
          (fun _ => timeComponent d key (nanoPart d x.sql)) |>.getD "NULL")
        pure (Typed.mk sql .int)
    | .time => zoned x fun v =>
      offsetKeys d (partAt d v 2) key |>.orElse fun _ => intPart (timeComponent d key (partAt d v 1))
    | .datetime => zoned x fun v =>
      let days := partAt d v 1
      let nanos := partAt d v 2
      let off := partAt d v 3
      match key with
      | "timezone" => some (s!"COALESCE({zoneName (partAt d v 4)}, {formatOffset d off})", .text)
      | "epochSeconds" => some (s!"({days} * 86400 - {off} + {tdiv d nanos (toString nsSecond)})", .int)
      | "epochMillis" => some (s!"(({days} * 86400 - {off}) * 1000 + {tdiv d nanos "1000000"})", .int)
      | _ => (offsetKeys d off key).orElse fun _ =>
        intPart ((dateComponent d key (epochPlus d days)).orElse fun _ => timeComponent d key nanos)
    | .duration => zoned x fun v =>
      let mo := partAt d v 1
      let dy := partAt d v 2
      let sec := partAt d v 3
      let ns := partAt d v 4
      let q := fun (a b : String) => tdiv d a b
      intPart <| match key with
        | "years" => some (q mo "12") | "quarters" => some (q mo "3") | "months" => some mo
        | "weeks" => some (q dy "7") | "days" => some dy
        | "hours" => some (q sec "3600") | "minutes" => some (q sec "60") | "seconds" => some sec
        | "milliseconds" => some s!"({sec} * 1000 + {q ns "1000000"})"
        | "microseconds" => some s!"({sec} * 1000000 + {q ns "1000"})"
        | "nanoseconds" => some s!"({sec} * {nsSecond} + {ns})"
        | "monthsOfYear" => some s!"({mo} % 12)" | "quartersOfYear" => some s!"({q mo "3"} % 4)"
        | "monthsOfQuarter" => some s!"({mo} % 3)" | "daysOfWeek" => some s!"({dy} % 7)"
        | "hoursOfDay" => some s!"({q sec "3600"} % 24)" | "minutesOfHour" => some s!"({q sec "60"} % 60)"
        | "secondsOfMinute" => some s!"({sec} % 60)"
        | "millisecondsOfSecond" => some (q ns "1000000") | "microsecondsOfSecond" => some (q ns "1000")
        | "nanosecondsOfSecond" => some ns
        | _ => none
    | _ => do
      -- `Graph.propOf` fails on any other value.
      pure ⟨unlessNull x.sql (← failAs d "InvalidArgumentType" .null), .null⟩
where
  component : Option String → Typed
    | some sql => ⟨sql, .int⟩
    | none => ⟨"NULL", .null⟩
  intPart : Option String → Option (String × VTy) := Option.map (·, .int)
  offsetKeys (d : Dialect) (off key : String) : Option (String × VTy) :=
    match key with
    | "offset" | "timezone" => some (formatOffset d off, .text)
    | "offsetMinutes" => some (tdiv d off "60", .int)
    | "offsetSeconds" => some (off, .int)
    | _ => none
  /-- A component of a zoned value `x`, null when `x` is. -/
  zoned (x : Typed) (part : String → Option (String × VTy)) : P Typed := do
    match part "_c" with
    | none => pure ⟨"NULL", .null⟩
    | some (_, ty) =>
      let sql ← share d x fun x => pure (unlessNull x.sql ((part x.sql).map (·.1) |>.getD "NULL"))
      pure ⟨sql, ty⟩

/-- `x[i]`: a list element or a map value. -/
partial def subscript (d : Dialect) (x i : Typed) : P Typed := do
  onAltsT d x fun x => do
    match x.ty, i.ty with
    | .null, _ => pure ⟨"NULL", .null⟩
    | .list e, .null => pure ⟨← typedNull d e, e⟩
    | .list e, .int =>
      if d == .spark then
        pure ⟨s!"get({x.sql}, TRY_CAST(CASE WHEN {i.sql} < 0 THEN size({x.sql}) + {i.sql} ELSE {i.sql} END AS INT))", e⟩
      else
      let index := match d with
        | .postgres => s!"CASE WHEN {i.sql} < 0 THEN CARDINALITY({x.sql}) + {i.sql} + 1 ELSE {i.sql} + 1 END"
        | _ => s!"CASE WHEN {i.sql} < 0 THEN {i.sql} ELSE {i.sql} + 1 END"
      pure ⟨elementAt d x.sql index, e⟩
    | .list e, _ => pure ⟨nullGuard [x.sql, i.sql] (← failAs d "InvalidArgumentType" e), e⟩
    | .map _, .text =>
      match i.sql.startsWith "'" && i.sql.endsWith "'" && !(i.sql.drop 1 |>.dropRight 1).contains '\'' with
      | true => property d x ((i.sql.drop 1).dropRight 1)
      | false => do
        let .map fs := x.ty | unreachable!
        let ty := fs.foldl (fun t (_, f) => merge t f) .null
        let arms ← fs.zipIdx.mapM fun ((k, t), j) => do
          pure s!" WHEN {i.sql} = {quote k} THEN {← coerce d ⟨field d x.sql s!"f{j}", t⟩ ty}"
        pure ⟨s!"(CASE{String.join arms} ELSE {← typedNull d ty} END)", ty⟩
    | .map _, .null => pure ⟨"NULL", .null⟩
    | .map _, _ => pure ⟨nullGuard [x.sql, i.sql] (← failAs d "MapElementAccessByNonString" .null), .null⟩
    | _, _ => do
      -- Indexing anything but a list or a map fails (`cannot index ...`).
      pure ⟨unlessNull x.sql (← failAs d "InvalidArgumentType" .null), .null⟩

/-- `toString`, `toBoolean`, `toInteger`, and `toFloat` (Lean's `callFn`). -/
partial def convert (d : Dialect) (fn : String) (x : Typed) : P Typed := do
  let result : VTy := match fn with
    | "tostring" => .text | "toboolean" => .bool | "tointeger" => .int | _ => .float
  onAltsT d x fun x => do
    let invalid := fun (_ : Unit) => do
      pure (Typed.mk (unlessNull x.sql (← failAs d "InvalidArgumentValue" result)) result)
    match fn, x.ty with
    | _, .null => pure ⟨← typedNull d result, result⟩
    | "tostring", .text => pure x
    | "tostring", .int => pure ⟨text d x.sql, .text⟩
    | "tostring", .float => pure ⟨floatText d x.sql, .text⟩
    | "tostring", .bool => pure ⟨s!"(CASE WHEN {x.sql} THEN 'true' WHEN NOT {x.sql} THEN 'false' END)", .text⟩
    | "tostring", .date => pure ⟨formatDate d x.sql, .text⟩
    | "tostring", .localtime => pure ⟨formatTime d x.sql, .text⟩
    | "tostring", .time => pure ⟨formatZonedTime d x.sql, .text⟩
    | "tostring", .datetime => pure ⟨formatDateTime d x.sql, .text⟩
    | "tostring", .duration => pure ⟨formatDuration d x.sql, .text⟩
    | "tostring", .localdatetime => do
      let sql ← share d x fun x => pure (formatStamp d (dayPart d x.sql) (nanoPart d x.sql))
      pure ⟨sql, .text⟩
    | "toboolean", .bool => pure x
    | "toboolean", .text =>
      pure ⟨s!"(CASE lower({trimOf d "trim" x.sql (whitespace d)}) WHEN 'true' THEN TRUE WHEN 'false' THEN FALSE END)", .bool⟩
    | "tointeger", .int => pure x
    | "tointeger", .float => pure ⟨floatToInt d x.sql, .int⟩
    | "tointeger", .text => do
      let sql ← share d x fun x => do
        let t := s!"{trimOf d "trim" x.sql (whitespace d)}"
        let integer := regexTest d t "'^[+-]?[0-9]+$'"
        let float := floatOfText d t
        if d == .sqlite then pure s!"cypher_to_integer({t})"
        else
          let int := if d == .clickhouse then s!"accurateCastOrNull({t}, 'Int64')"
            else if d == .bigquery then s!"SAFE_CAST({t} AS INT64)"
            else s!"{if d == .postgres || d == .polars then "CAST" else "TRY_CAST"}({t} AS {d.intType})"
          pure s!"(CASE WHEN {integer} THEN {int} ELSE {floatToInt d float} END)"
      pure (Typed.mk sql .int)
    | "tofloat", .int => pure ⟨cast x.sql (doubleType d), .float⟩
    | "tofloat", .float => pure x
    | "tofloat", .text => do
      let sql ← share d x fun x => pure (floatOfText d s!"{trimOf d "trim" x.sql (whitespace d)}")
      pure (Typed.mk sql .float)
    | _, _ => invalid ()
where
  floatToInt (d : Dialect) (f : String) : String :=
    if d == .clickhouse then s!"accurateCastOrNull(trunc({f}), 'Int64')"
    else
      let trunc := if d == .sqlite then s!"cypher_trunc({f})"
        else if d == .spark then f else s!"{if d == .trino then "truncate" else "trunc"}({f})"
      s!"(CASE WHEN {isNaN d f} OR abs({f}) >= 9.2233720368547758E18 THEN NULL ELSE CAST({trunc} AS {d.intType}) END)"
  /-- Lean's `parseFloatStr`: `[+-]digits[.digits][e[+-]digits]`, null otherwise. -/
  floatOfText (d : Dialect) (t : String) : String :=
    let pattern := "'^[+-]?([0-9]+(\\.[0-9]*)?|\\.[0-9]+)([eE][+-]?[0-9]+)?$'"
    let test := regexTest d t pattern
    if d == .clickhouse then s!"(CASE WHEN {test} THEN toFloat64OrNull({t}) END)"
    else s!"(CASE WHEN {test} THEN CAST({t} AS {doubleType d}) END)"

-- Temporal functions

/-- Integer components of a literal map, rendered; other keys must be in `bases`. -/
partial def components (d : Dialect) (m : Mapping) (ctx : AggCtx) (s : Stack) (fields : List (String × Expr))
    (bases : List String) : P (List (String × String)) := do
  let mut out := []
  for (k, e) in fields do
    if bases.contains k then continue
    unless dateKeys.contains k || timeKeys.contains k do unsupported d s!"temporal component {k}"
    let x ← renderExpr d m ctx s e
    unless x.ty == .int || x.ty == .null do unsupported d s!"temporal component {k} of type {x.ty.name}"
    out := out ++ [(k, x.sql)]
  pure out

/-- The first non-null base among `keys`, converted by `convert`. -/
partial def base (d : Dialect) (m : Mapping) (ctx : AggCtx) (s : Stack) (fields : List (String × Expr))
    (keys : List String) (convert : Typed → Option String) : P (Option String) := do
  let mut found := []
  for k in keys do
    if let some e := fields.lookup k then
      let x ← renderExpr d m ctx s e
      let some sql := convert x | unsupported d s!"temporal base {k} of type {x.ty.name}"
      found := found ++ [sql]
  pure (match found with
    | [] => none
    | [b] => some b
    | bs => some s!"COALESCE({comma bs})")

/-- The literal adjustment map of a truncation, if any. -/
partial def adjustment (d : Dialect) (m : Mapping) (ctx : AggCtx) (s : Stack) : List Expr → P (List (String × String))
  | [] => pure []
  | [.fn "map" entries] => do
    let some fields := mapFields entries | unsupported d "temporal map with computed keys"
    components d m ctx s fields []
  | _ => unsupported d "truncation adjustment that is not a literal map"

/-- The Cypher temporal function `name` (without its `cypher_temporal.` prefix). -/
partial def temporalCall (d : Dialect) (m : Mapping) (ctx : AggCtx) (s : Stack) (name : String) (args : List Expr) :
    P Typed := do
  let render := renderExpr d m ctx s
  let mapOf := fun (e : Expr) => match e with
    | .fn "map" entries => mapFields entries
    | _ => none
  let stampNull := s!"CAST(NULL AS {arrayType d "BIGINT"})"
  match name, args with
  -- date
  | "date", [.lit .null] => pure ⟨if d == .clickhouse then "CAST(NULL AS Nullable(Date32))" else "CAST(NULL AS DATE)", .date⟩
  | "date", [.lit (.string text)] =>
    match Cypher.Temporal.parseDateStr text with
    | some value => do
      if d == .clickhouse && !clickhouseDateSupported value then unsupported d "date outside Date32 profile range (1900–2299)"
      pure ⟨dateLiteral d value, .date⟩
    | none => do pure ⟨← invalid d .date, .date⟩
  | "date", [.fn "cypher_convert.tostring" [inner]] => do
    -- `date(toString(d))` is `d` for every date `d`.
    let x ← render inner
    if x.ty == .date then pure x else unsupported d "date parsing of computed text"
  | "date", [mp@(.fn "map" _)] => do
    if d == .clickhouse then unsupported d "dynamic date constructor (checked errors are eager in array lambdas)"
    let some fields := mapOf mp | unsupported d "temporal map with computed keys"
    let b ← base d m ctx s fields ["date", "datetime"] (dateOf d)
    let values ← components d m ctx s fields ["date", "datetime"]
    unless values.all (fun (k, _) => dateKeys.contains k) do unsupported d "time component in date"
    pure ⟨← dateFromFields d values b, .date⟩
  | "date", [a] => do
    let x ← render a
    let some sql := dateOf d x | unsupported d s!"date of {x.ty.name}"
    pure ⟨sql, .date⟩
  -- localtime
  | "localtime", [.lit .null] => pure ⟨"CAST(NULL AS BIGINT)", .localtime⟩
  | "localtime", [.lit (.string text)] =>
    match Cypher.Temporal.parseLocalTimeStr text with
    | some value => pure ⟨intLit d (Cypher.Temporal.localTimeToNanos value), .localtime⟩
    | none => do pure ⟨← invalid d .time, .localtime⟩
  | "localtime", [mp@(.fn "map" _)] => do
    if d == .clickhouse then unsupported d "dynamic localtime constructor (checked errors are eager in array lambdas)"
    let some fields := mapOf mp | unsupported d "temporal map with computed keys"
    let b ← base d m ctx s fields ["time", "datetime"] (timeOf d)
    let values ← components d m ctx s fields ["time", "datetime"]
    unless values.all (fun (k, _) => timeKeys.contains k) do unsupported d "date component in localtime"
    pure ⟨← localTimeFromFields d values b, .localtime⟩
  | "localtime", [a] => do
    let x ← render a
    let some sql := timeOf d x | unsupported d s!"localtime of {x.ty.name}"
    pure ⟨sql, .localtime⟩
  -- localdatetime
  | "localdatetime", [.lit .null] =>
    if d == .clickhouse then unsupported d "null localdatetime (nullable array carrier required)"
    else pure ⟨stampNull, .localdatetime⟩
  | "localdatetime", [.lit (.string text)] =>
    match Cypher.Temporal.parseLocalDateTimeStr text with
    | some value => do
      if d == .clickhouse && !clickhouseDateSupported value.date then unsupported d "localdatetime outside Date32 formatting range (1900–2299)"
      pure ⟨rawArray d s!"{intLit d (Cypher.Temporal.dateToEpochDays value.date)}, {intLit d (Cypher.Temporal.localTimeToNanos value.time)}", .localdatetime⟩
    | none => do pure ⟨← failAs d "InvalidArgumentValue" .localdatetime, .localdatetime⟩
  | "localdatetime", [mp@(.fn "map" _)] => do
    if d == .clickhouse then unsupported d "dynamic localdatetime (nullable array carrier required)"
    let some fields := mapOf mp | unsupported d "temporal map with computed keys"
    let dateBase ← base d m ctx s fields ["date", "datetime"] (dateOf d)
    let timeBase ← base d m ctx s fields ["time", "datetime"] (timeOf d)
    let values ← components d m ctx s fields ["date", "time", "datetime"]
    let date ← dateFromFields d values dateBase
    pure ⟨stamp d (epochDays d date) (← localTimeFromFields d values timeBase), .localdatetime⟩
  | "localdatetime", [a] => do
    let x ← render a
    if d == .clickhouse && x.ty != .localdatetime then
      unsupported d "dynamic localdatetime conversion (nullable array carrier required)"
    let some sql := stampOf d x | unsupported d s!"localdatetime of {x.ty.name}"
    pure ⟨sql, .localdatetime⟩
  -- truncation
  | "date.truncate", .lit (.string unit) :: a :: adjust => do
    let x ← render a
    let some date := dateOf d x | unsupported d s!"date.truncate of {x.ty.name}"
    let fields ← adjustment d m ctx s adjust
    if d == .clickhouse && ["millennium", "week", "weekyear"].contains unit.toLower then
      unsupported d "date.truncate may produce a value outside Date32 range"
    let some truncated := truncateDate d unit date | do
      if d == .clickhouse then unsupported d "date.truncate with unsupported unit"
      pure ⟨unlessNull date (← invalid d .date), .date⟩
    if d == .clickhouse && !fields.isEmpty then
      unsupported d "date.truncate with a runtime adjustment map"
    let adjusted ← if fields.isEmpty then pure truncated else dateFromFields d fields (some truncated)
    pure ⟨unlessNull date adjusted, .date⟩
  | "localtime.truncate", .lit (.string unit) :: a :: adjust => do
    let x ← render a
    let some t := timeOf d x | unsupported d s!"localtime.truncate of {x.ty.name}"
    let fields ← adjustment d m ctx s adjust
    let some truncated := truncateTime d unit t | do
      if d == .clickhouse then unsupported d "localtime.truncate with unsupported unit"
      pure ⟨unlessNull t (← invalid d .time), .localtime⟩
    if d == .clickhouse && !fields.isEmpty then
      unsupported d "localtime.truncate with a runtime adjustment map"
    pure ⟨unlessNull t (← adjustTime d truncated fields), .localtime⟩
  | "localdatetime.truncate", .lit (.string unit) :: a :: adjust => do
    if d == .clickhouse then unsupported d "localdatetime truncation (nullable array carrier required)"
    let x ← render a
    let some value := stampOf d x | unsupported d s!"localdatetime.truncate of {x.ty.name}"
    let fields ← adjustment d m ctx s adjust
    let dateFields := fields.filter fun (k, _) => dateKeys.contains k
    let adjustDate := fun (date : String) =>
      if dateFields.isEmpty then pure date else dateFromFields d dateFields (some date)
    let sql ← share d ⟨value, .localdatetime⟩ fun v => do
      let date := epochPlus d (dayPart d v.sql)
      let nanos := nanoPart d v.sql
      let result ← if isTimeUnit unit then do
          let some t := truncateTime d unit nanos | throw "unreachable time unit"
          pure (stamp d (epochDays d (← adjustDate date)) (← adjustTime d t fields))
        else match truncateDate d unit date with
          | some truncated => do
            pure (stamp d (epochDays d (← adjustDate truncated)) (← adjustTime d (intLit d 0) fields))
          | none => failAs d "InvalidArgumentValue" .localdatetime
      pure (unlessNull v.sql result)
    pure ⟨sql, .localdatetime⟩
  | _, [.lit .null] =>
    -- Clock functions read no clock for a null argument: the result is null.
    if [".transaction", ".statement", ".realtime"].any name.endsWith then pure ⟨"NULL", .null⟩
    else unsupported d s!"function {name}/1"
  | _, _ => unsupported d s!"function {name}/{args.length}"

-- Subqueries over lists

/-- Fold `q` into expressions over the enclosing rows of `outer`: one row, or one
row per element of an array. Covers the subqueries the compiler emits for list
comprehensions, quantifiers, and pattern-free `EXISTS`. -/
partial def relOf (d : Dialect) (m : Mapping) (outer : Stack) (q : Select) : P Rel := do
  match q with
  | .unionAll .. => unsupported d "UNION in a subquery"
  | .mk distinct items froms filters group order offset limit =>
    if distinct || !order.isEmpty then
      unsupported d "DISTINCT or ORDER BY in a subquery"
    let mut level : Level := []
    let mut source : Option (String × String) := none
    for f in froms do
      let .item i := f | unsupported d "OPTIONAL MATCH in a subquery"
      let here := outer ++ [level]
      let (cols, src) ← match i with
        | .unnest e => do
          let x ← renderExpr d m .none here e
          let v ← fresh
          match x.ty with
          | .list elem => pure ([("value", Typed.mk v elem)], some (x.sql, v))
          | .null => pure ([("value", Typed.mk v .null)], some (← typedNull d (.list .null), v))
          | t => pure ([("value", Typed.mk v t)], some (← arrayOf d t [x.sql], v))
        | .reach edgeTable near far targetTable targetKey srcKey => do
          if d != .sqlite then unsupported d "recursive reachability"
          unless !targetKey.isEmpty && near.length == srcKey.length && far.length == targetKey.length do
            unsupported d "recursive reachability with incompatible key widths"
          let src ← srcKey.mapM fun e => renderExpr d m .none here e
          let some edgeDef := m.tables.find? (·.name == edgeTable) | throw s!"unknown table {edgeTable}"
          let some targetDef := m.tables.find? (·.name == targetTable) | throw s!"unknown table {targetTable}"
          for k in near ++ far do
            unless edgeDef.columns.any (·.name == k) do throw s!"unknown recursive edge column {edgeTable}.{k}"
          let targetTypes ← targetKey.mapM fun k => do
            let some c := targetDef.columns.find? (·.name == k) | throw s!"unknown key column {targetTable}.{k}"
            let some ty := mappedColumnType c.type | unsupported d s!"column type {repr c.type}"
            if ty == .localdatetime then unsupported d "recursive reachability over timestamp keys"
            pure ty
          let arr := reachArraySql edgeTable near far targetTable targetKey (src.map (·.sql))
          let v ← fresh "_reach"
          let cols : Schema := (targetKey.zip targetTypes).zipIdx.map fun ((k, ty), i) =>
            ("t." ++ k, Typed.mk s!"json_extract({v}, '$[{i}]')" ty)
          pure (cols, some (arr, v))
        | .derived q' => do
          match ← relOf d m outer q' with
          | .one cols => pure (cols, none)
          | .many arr v cols => pure (cols, some (arr, v))
        | .lateral q' => do
          match ← relOf d m here q' with
          | .one cols => pure (cols, none)
          | .many arr v cols => pure (cols, some (arr, v))
        | _ => unsupported d "table in a subquery"
      if let some sv := src then
        if source.isSome then unsupported d "subquery over several lists"
        source := some sv
      level := level ++ [cols]
    let stack := outer ++ [level]
    let conds ← filters.mapM (predicate d m .none stack)
    let filtered ← match source, conds with
      | some (arr, v), [] => pure (some (arr, v))
      | some (arr, v), cs => do pure (some (← filterOf d arr v (String.intercalate " AND " cs), v))
      | none, [] => pure none
      | none, cs => do
        let v ← fresh
        pure (some (← filterOf d (rawArray d "TRUE") v (String.intercalate " AND " cs), v))
    -- OFFSET and LIMIT keep a slice of the (filtered) rows.
    let filtered ← if offset == 0 && limit.isNone then pure filtered else do
      let (arr, v) ← match filtered with
        | some src => pure src
        | none => do pure (rawArray d "TRUE", ← fresh)
      let count := match limit with
        | some n => if d == .sqlite then s!"min({n}, max(0, {lenOf d arr} - {offset}))"
            else s!"LEAST({n}, GREATEST(0, {lenOf d arr} - {offset}))"
        | none => if d == .sqlite then s!"max(0, {lenOf d arr} - {offset})"
            else s!"GREATEST(0, {lenOf d arr} - {offset})"
      let sliced ← sliceOf d arr s!"{offset + 1}" count
      pure (some (sliced, v))
    let aggregated := group.isSome || items.any (hasAgg ·.1)
    if aggregated then
      if let some (_ :: _) := group then unsupported d "grouping in a subquery"
      let ctx : AggCtx := match filtered with
        | some (arr, v) => .array arr v
        | none => .array (rawArray d "TRUE") "_one"
      let cols ← items.mapM fun (e, n) => do pure (n, ← renderExpr d m ctx stack e)
      pure (.one cols)
    else
      let cols ← items.mapM fun (e, n) => do pure (n, ← renderExpr d m .none stack e)
      match filtered with
      | some (arr, v) => pure (.many arr v cols)
      | none => pure (.one cols)

-- Queries

/-- An array computed once per row: a `LATERAL` source for a computed array, so
that reading its elements does not recompute it. -/
private partial def materialize (lvl pos : Nat) (first : Bool) (arr : String) : List String × String :=
  if arr.any (· == '(') then
    let src := ident s!"t{lvl}_{pos}_a"
    ([s!"{if first then "" else "LATERAL "}(SELECT {arr} AS a) AS {src}"], s!"{src}.a")
  else ([], arr)

/-- FROM items giving one row `t{lvl}_{pos}(…, i)` per element of `arr`, with `i`
its 1-based position, and the element. PostgreSQL, and Trino for elements that
are not structs, unnest the elements directly; otherwise positions index an
array computed once per row. -/
private partial def elementsFrom (d : Dialect) (lvl pos : Nat) (first : Bool) (arr : String) (elem : VTy) :
    P (List String × String) := do
  let a := alias lvl pos
  let structured := match elem with | .map _ | .union _ => true | _ => false
  if d == .sqlite then
    pure ([s!"json_each({arr}) AS {a}"], s!"{a}.value")
  else if d == .snowflake then
    pure ([s!"TABLE(FLATTEN(INPUT => {arr})) AS {a}"], s!"{a}.VALUE")
  else if d == .bigquery then
    pure ([s!"UNNEST({arr}) AS {a} WITH OFFSET AS {a}_i"], a)
  else if d == .polars then
    unsupported d "UNWIND with ordinality"
  else if d == .spark then do
    let indices ← indicesOf d arr
    pure ([s!"{if first then "" else "LATERAL "}explode({indices}) AS {a}(i)"], elementAt d arr s!"{a}.i")
  else if d == .clickhouse then
    pure ([s!"(SELECT arrayJoin(arrayEnumerate({arr})) AS i) AS {a}"], elementAt d arr s!"{a}.i")
  else if d == .postgres || (d == .trino && !structured) then
    pure ([s!"UNNEST({arr}) WITH ORDINALITY AS {a}(v, i)"], s!"{a}.v")
  else
    let (src, arr) := materialize lvl pos first arr
    let indices ← indicesOf d arr
    pure (src ++ [s!"UNNEST({indices}) AS {a}(i)"], elementAt d arr s!"{a}.i")

/-- Render `q`. `want` gives the column types a `UNION ALL` branch must produce. -/
partial def renderSelect (d : Dialect) (m : Mapping) (outer : Stack) (want : Option (List VTy))
    (trackOrd : Bool := true) :
    Select → P Out
  | .unionAll names a b => do
    let x ← renderSelect d m outer none trackOrd a
    let y ← renderSelect d m outer none trackOrd b
    unless x.cols.length == names.length && y.cols.length == names.length do
      throw "UNION ALL branches differ in width"
    let tys := (x.cols.zip y.cols).map fun ((_, a), (_, b)) => merge a b
    let tys := match want with
      | some ws => (tys.zip ws).map fun (t, w) => merge t w
      | none => tys
    let x ← renderSelect d m outer (some tys) trackOrd a
    let y ← renderSelect d m outer (some tys) trackOrd b
    let branch := fun (o : Out) (tag : Nat) (rel : String) =>
      let cols := (o.cols.zip names).map fun ((n, _), out) => s!"{rel}.{ident n} AS {ident out}"
      if trackOrd then
        s!"SELECT {comma cols}, {ordConcat d (ordSingle d (intLit d tag)) s!"{rel}.{ordCol}"} AS {ordCol} FROM ({o.sql}) AS {rel}"
      else
        s!"SELECT {comma cols} FROM ({o.sql}) AS {rel}"
    pure ⟨s!"{branch x 1 "_ua"}\nUNION ALL\n{branch y 2 "_ub"}", names.zip tys⟩
  | .mk distinct items froms filters group order offset limit => do
    let lvl := outer.length
    let mut level : Level := []
    let mut fromSql : List String := []
    let mut ords : List String := []
    for f in froms do
      let .item i := f | unsupported d "OPTIONAL MATCH join"
      let pos := level.length
      let a := alias lvl pos
      let here := outer ++ [level]
      match i with
      | .derived q => do
        let o ← renderSelect d m outer none trackOrd q
        fromSql := fromSql ++ [s!"({o.sql}) AS {a}"]
        if trackOrd then ords := ords ++ [s!"{a}.{ordCol}"]
        level := level ++ [o.cols.map fun (n, t) => (n, ⟨s!"{a}.{ident n}", t⟩)]
      | .unnest e => do
        if d == .clickhouse && !fromSql.isEmpty then
          unsupported d "correlated UNWIND (requires ARRAY JOIN lowering)"
        let x ← renderExpr d m .none here e
        match x.ty with
        | .list elem =>
          let (items, value) ← elementsFrom d lvl pos fromSql.isEmpty x.sql elem
          fromSql := fromSql ++ items
          let elemIdx := if d == .sqlite then s!"{a}.key + 1"
            else if d == .snowflake then s!"{a}.INDEX + 1"
            else if d == .bigquery then s!"{a}_i + 1"
            else cast s!"{a}.i" d.intType
          ords := ords ++ [ordSingle d elemIdx]
          level := level ++ [[("value", ⟨value, elem⟩)]]
        | .null =>
          fromSql := fromSql ++ [s!"(SELECT 1 AS i WHERE FALSE) AS {a}"]
          level := level ++ [[("value", ⟨"NULL", .null⟩)]]
        | .union _ => unsupported d "UNWIND over a value that may not be a list"
        | _ => level := level ++ [[("value", x)]]
      | .lateral q => do
        match ← relOf d m here q with
        | .one cols => level := level ++ [cols]
        | .many arr v cols =>
          if d == .clickhouse && !fromSql.isEmpty then
            unsupported d "correlated lateral array relation"
          -- The element type of `arr` is not known here: index it, except on PostgreSQL.
          let (items, element) ← elementsFrom d lvl pos fromSql.isEmpty arr (.map [])
          fromSql := fromSql ++ items
          let elemIdx := if d == .sqlite then s!"{a}.key + 1"
            else if d == .snowflake then s!"{a}.INDEX + 1"
            else if d == .bigquery then s!"{a}_i + 1"
            else cast s!"{a}.i" d.intType
          ords := ords ++ [ordSingle d elemIdx]
          level := level ++ [cols.map fun (n, x) => (n, ⟨bind d v element x.sql, x.ty⟩)]
      | .table n => do
        if m.dependentTables.any (·.name == n) then unsupported d "window-derived table"
        if m.tableFunctions.any (·.table == n) then unsupported d "table function"
        let some t := m.tables.find? (·.name == n) | throw s!"unknown table {n}"
        let cols ← t.columns.mapM fun c => do
          let some ty := mappedColumnType c.type | unsupported d s!"column type {repr c.type}"
          pure (c.name, ty)
        if d == .clickhouse && cols.any (·.2 == .localdatetime) then
          unsupported d "stored timestamp conversion (nullable localdatetime array carrier required)"
        let relSql := if cols.any (·.2 == .localdatetime) then
            let exprs := cols.map fun (n, ty) =>
              if ty == .localdatetime then
                -- A stored TIMESTAMP becomes a day count and a nanosecond of the day.
                let (days, nanos) := ofTimestamp d (ident n)
                s!"CASE WHEN {ident n} IS NULL THEN NULL ELSE {rawArray d s!"{days}, {nanos}"} END AS {ident n}"
              else ident n
            s!"(SELECT {comma exprs} FROM {ident n}) AS {a}"
          else s!"{ident n} AS {a}"
        fromSql := fromSql ++ [relSql]
        level := level ++ [cols.map fun (n, t) => (n, ⟨s!"{a}.{ident n}", t⟩)]
      | .recTrail .. | .magicRecTrail .. =>
        unsupported d (if d.supportsRecursiveCTE then "variable-length trail" else "recursive CTE (variable-length trail)")
      | .reach .. =>
        unsupported d (if !d.supportsRecursiveCTE then "recursive CTE (reachability)"
          else if d == .sqlite then "recursive reachability outside EXISTS" else "recursive reachability")
      | .minDepthReach edgeTable near far targetTable targetKey srcKey => do
        if !d.supportsRecursiveCTE then
          unsupported d "recursive CTE (shortest-path reachability)"
        unless !targetKey.isEmpty && near.length == srcKey.length && far.length == targetKey.length do
          unsupported d "shortest-path reachability with incompatible key widths"
        let src ← srcKey.mapM fun e => renderExpr d m .none here e
        let some edgeDef := m.tables.find? (·.name == edgeTable) | throw s!"unknown table {edgeTable}"
        let some targetDef := m.tables.find? (·.name == targetTable) | throw s!"unknown table {targetTable}"
        for k in near ++ far do
          unless edgeDef.columns.any (·.name == k) do throw s!"unknown recursive edge column {edgeTable}.{k}"
        let targetTypes ← targetKey.mapM fun k => do
          let some c := targetDef.columns.find? (·.name == k) | throw s!"unknown key column {targetTable}.{k}"
          let some ty := mappedColumnType c.type | unsupported d s!"column type {repr c.type}"
          if ty == .localdatetime then unsupported d "shortest-path reachability over timestamp keys"
          pure ty
        let body := minDepthReachSql d edgeTable near far targetTable targetKey (src.map (·.sql))
        let relSql := if fromSql.isEmpty then s!"({body}) AS {a}" else s!"LATERAL ({body}) AS {a}"
        fromSql := fromSql ++ [relSql]
        let keySchema : Schema := (targetKey.zip targetTypes).map fun (k, ty) =>
          ("t." ++ k, ⟨s!"{a}.{ident ("t." ++ k)}", ty⟩)
        level := level ++ [keySchema ++ [("_depth", ⟨s!"{a}.{ident "_depth"}", .int⟩)]]
      | .windowAgg tbl partCols winFn winAlias => do
        if m.dependentTables.any (·.name == tbl) then unsupported d "dependent table in windowAgg"
        if m.tableFunctions.any (·.table == tbl) then unsupported d "table function in windowAgg"
        let some t := m.tables.find? (·.name == tbl) | throw s!"unknown table {tbl}"
        let cols ← t.columns.mapM fun c => do
          let some ty := mappedColumnType c.type | unsupported d s!"column type {repr c.type}"
          pure (c.name, ty)
        if d == .clickhouse && cols.any (·.2 == .localdatetime) then
          unsupported d "stored timestamp conversion (nullable localdatetime array carrier required)"
        let overClause := if partCols.isEmpty then "OVER ()"
          else s!"OVER (PARTITION BY {comma (partCols.map ident)})"
        let (winExpr, winTy) ← match winFn with
          | none => pure (s!"COUNT(*) {overClause}", VTy.int)
          | some (fn, argCol) => do
            let some (_, argTy) := cols.find? (·.1 == argCol) | throw s!"unknown column {tbl}.{argCol}"
            let colSql := ident argCol
            match fn with
            | .countStar => pure (s!"COUNT(*) {overClause}", VTy.int)
            | .count => pure (s!"COUNT({colSql}) {overClause}", VTy.int)
            | .sum => pure (s!"COALESCE(SUM({colSql}) {overClause}, 0)", argTy)
            | .avg => pure (s!"AVG(CAST({colSql} AS {doubleType d})) {overClause}", VTy.float)
            | .min => pure (s!"MIN({colSql}) {overClause}", argTy)
            | .max => pure (s!"MAX({colSql}) {overClause}", argTy)
            | _ => unsupported d s!"window aggregate {repr fn}"
        let baseExprs := cols.map fun (cn, ty) =>
          if ty == .localdatetime then
            let (days, nanos) := ofTimestamp d (ident cn)
            s!"CASE WHEN {ident cn} IS NULL THEN NULL ELSE {rawArray d s!"{days}, {nanos}"} END AS {ident cn}"
          else ident cn
        let relSql := s!"(SELECT {comma (baseExprs ++ [s!"{winExpr} AS {ident winAlias}"])} FROM {ident tbl}) AS {a}"
        fromSql := fromSql ++ [relSql]
        let outCols := cols.map (fun (cn, ty) => (cn, ⟨s!"{a}.{ident cn}", ty⟩)) ++
          [(winAlias, ⟨s!"{a}.{ident winAlias}", winTy⟩)]
        level := level ++ [outCols]
    let stack := outer ++ [level]
    let ord := match ords with
      | [] => emptyOrd d
      | o :: rest => rest.foldl (ordConcat d) o
    let aggregated := group.isSome || items.any (hasAgg ·.1)
    let ctx : AggCtx := if aggregated then .rows ord else .none
    let typed ← items.mapM fun (e, n) => do pure (← renderExpr d m ctx stack e, n)
    if typed.isEmpty then unsupported d "empty projection"
    let types := typed.zipIdx.map fun ((x, _), i) => match want.bind (·[i]?) with
      | some w => merge x.ty w
      | none => x.ty
    let projection ← (typed.zip types).mapM fun ((x, n), t) => do
      let _ ← sqlType d t
      pure s!"{← coerce d x t} AS {ident n}"
    let canPlaceJoins := froms.all fun
      | .item (.table _) | .item (.derived _) => true
      | _ => false
    let (fromClause, prewheres, wheres) ← if canPlaceJoins && !fromSql.isEmpty then do
        let (joins, whereExprs) := planJoinPredicates lvl froms filters
        let mut clause := ""
        for ((rel, (_, onExprs)), idx) in (fromSql.zip joins).zipIdx do
          if idx == 0 then clause := "\nFROM\n  " ++ rel
          else if onExprs.isEmpty then clause := clause ++ "\n  CROSS JOIN " ++ rel
          else
            let onSql ← onExprs.mapM (predicate d m .none stack)
            clause := clause ++ s!"\n  INNER JOIN {rel} ON {String.intercalate " AND " onSql}"
        let singleBaseTable := match froms with
          | [.item (.table _)] => true
          | _ => false
        if d == .clickhouse && singleBaseTable && !whereExprs.isEmpty then
          let (pwExprs, rwExprs) := clickhousePrewhereSplit whereExprs
          let prewheres ← pwExprs.mapM (predicate d m .none stack)
          let wheres ← rwExprs.mapM (predicate d m .none stack)
          pure (clause, prewheres, wheres)
        else
          let wheres ← whereExprs.mapM (predicate d m .none stack)
          pure (clause, [], wheres)
      else do
        let clause := if fromSql.isEmpty then "" else "\nFROM\n  " ++ String.intercalate "\n  CROSS JOIN " fromSql
        let wheres ← filters.mapM (predicate d m .none stack)
        pure (clause, [], wheres)
    let groupKeys := items.zipIdx.filter (!hasAgg ·.1.1) |>.map (·.2 + 1)
    let groupSql ← match group with
      | some (k :: ks) =>
        unless (k :: ks).length == groupKeys.length do unsupported d "grouping keys outside the projection"
        pure s!"\nGROUP BY {comma (groupKeys.map toString)}"
      | _ =>
        if aggregated && !groupKeys.isEmpty then unsupported d "grouping keys outside the projection"
        pure ""
    let ord := if d == .sqlite then s!"({ord}) COLLATE CYPHER_ORD" else ord
    let rowOrd := if aggregated then s!"min({ord})" else ord
    let names := items.map (·.2)
    let selCols := if trackOrd then projection ++ [s!"{rowOrd} AS {ordCol}"] else projection
    let core := s!"SELECT\n  {String.intercalate ",\n  " selCols}" ++
      fromClause ++
      (if prewheres.isEmpty then "" else "\nPREWHERE " ++ String.intercalate " AND " prewheres) ++
      (if wheres.isEmpty then "" else "\nWHERE " ++ String.intercalate " AND " wheres) ++ groupSql
    let cols := names.zip types
    -- DISTINCT keeps the first row of each set of equal rows.
    let core := if distinct then
        if trackOrd then
          let keys := comma ((List.range names.length).map (toString <| · + 1))
          s!"SELECT {comma (names.map fun n => s!"_d.{ident n}")}, min(_d.{ordCol}) AS {ordCol} " ++
            s!"FROM ({core}) AS _d GROUP BY {keys}"
        else
          s!"SELECT DISTINCT {comma (names.map fun n => s!"_d.{ident n}")} FROM ({core}) AS _d"
      else core
    if order.isEmpty && offset == 0 && limit.isNone then return ⟨core, cols⟩
    let mut terms := []
    for (i, dir, nulls) in order do
      let some (n, t) := cols[i]? | throw "ORDER BY outside the projection"
      let keys ← orderKeys d ⟨s!"_o.{ident n}", t⟩
      terms := terms ++ keys.map fun k => s!"{k}{direction dir}{nullPlacement dir nulls}"
    let paging := match d with
      | .sqlite => [(limit.map (s!"LIMIT {·}")).getD (if offset == 0 then "" else "LIMIT -1"), if offset == 0 then "" else s!"OFFSET {offset}"]
      | .trino => [if offset == 0 then "" else s!"OFFSET {offset}", (limit.map (s!"LIMIT {·}")).getD ""]
      | _ => [(limit.map (s!"LIMIT {·}")).getD "", if offset == 0 then "" else s!"OFFSET {offset}"]
    if trackOrd then
      terms := terms ++ [s!"_o.{ordCol}{if d == .sqlite then " COLLATE CYPHER_ORD" else ""}"]
      let window := comma terms
      let sql := s!"SELECT {comma (names.map fun n => s!"_o.{ident n}")}, " ++
        s!"{ordSingle d s!"row_number() OVER (ORDER BY {window})"} AS {ordCol}\nFROM ({core}) AS _o\nORDER BY {window}" ++
        String.join (paging.filter (!·.isEmpty) |>.map ("\n" ++ ·))
      pure ⟨sql, cols⟩
    else
      let orderSql := if terms.isEmpty then "" else "\nORDER BY " ++ comma terms
      let pagingSql := String.join (paging.filter (!·.isEmpty) |>.map ("\n" ++ ·))
      let sql := s!"SELECT {comma (names.map fun n => s!"_o.{ident n}")}\nFROM ({core}) AS _o{orderSql}{pagingSql}"
      pure ⟨sql, cols⟩
end

-- MySQL deliberately uses scalar relational SQL, not the array-valued ordinal
-- machinery above. Unsupported expressions are rejected before rendering them.
private def mysqlIdent (s : String) : String := "`" ++ s.replace "`" "``" ++ "`"

private def mysqlText (s : String) : String :=
  let bytes := s.toUTF8.toList.map (fun b => toString b.toNat)
  if bytes.isEmpty then "''" else s!"CHAR({comma bytes} USING utf8mb4)"

private def mysqlScalar (t : VTy) : P Unit := do
  match t with
  | .null | .bool | .int | .float | .text | .date => pure ()
  | _ => unsupported .mysql s!"value of type {t.name}"

private partial def mysqlExpr (s : Stack) : Expr → P Typed
  | .lit (.int i) =>
    if inBigint i then pure ⟨cast (toString i) "SIGNED", .int⟩
    else unsupported .mysql "integer literal outside BIGINT"
  | .lit (.string v) => pure ⟨mysqlText v, .text⟩
  | .lit v => renderLit .mysql v
  | .col l p c => do
    let some x := lookupCol s l p c | throw s!"unknown column {c}"
    mysqlScalar x.ty
    pure x
  | .cmp op a b => do
    let x ← mysqlExpr s a
    let y ← mysqlExpr s b
    unless x.ty == y.ty || x.ty == .null || y.ty == .null do
      unsupported .mysql "comparison of different types"
    let operand := fun (v : Typed) => if v.ty == .text then s!"CAST({v.sql} AS BINARY)" else v.sql
    pure ⟨s!"({operand x} {cmpToken op} {operand y})", .bool⟩
  | .or a b => do
    let x ← mysqlExpr s a
    let y ← mysqlExpr s b
    unless (x.ty == .bool || x.ty == .null) && (y.ty == .bool || y.ty == .null) do
      unsupported .mysql "non-boolean predicate"
    pure ⟨s!"({x.sql} OR {y.sql})", .bool⟩
  | .and a b => do
    let x ← mysqlExpr s a
    let y ← mysqlExpr s b
    unless (x.ty == .bool || x.ty == .null) && (y.ty == .bool || y.ty == .null) do
      unsupported .mysql "non-boolean predicate"
    pure ⟨s!"({x.sql} AND {y.sql})", .bool⟩
  | .not a => do
    let x ← mysqlExpr s a
    unless x.ty == .bool || x.ty == .null do unsupported .mysql "non-boolean predicate"
    pure ⟨s!"(NOT {x.sql})", .bool⟩
  | .isNull a => do pure ⟨s!"({(← mysqlExpr s a).sql} IS NULL)", .bool⟩
  | .isNotNull a => do pure ⟨s!"({(← mysqlExpr s a).sql} IS NOT NULL)", .bool⟩
  | .arith op a b => do
    let x ← mysqlExpr s a
    let y ← mysqlExpr s b
    if op == .add && x.ty == .text && y.ty == .text then
      return ⟨s!"CONCAT({x.sql}, {y.sql})", .text⟩
    unless x.ty == y.ty && x.ty.isNumber do unsupported .mysql "arithmetic of mixed or non-numeric types"
    let token ← match op with
      | .add => pure "+" | .sub => pure "-" | .mul => pure "*"
      | _ => unsupported .mysql "division, remainder or exponentiation"
    pure ⟨s!"({x.sql} {token} {y.sql})", x.ty⟩
  | .caseWhen arms otherwise => do
    let fallback ← mysqlExpr s otherwise
    let rendered ← arms.mapM fun (c, v) => do
      let condition ← mysqlExpr s c
      unless condition.ty == .bool || condition.ty == .null do unsupported .mysql "non-boolean CASE"
      pure (condition.sql, ← mysqlExpr s v)
    let ty := rendered.foldl (fun t (_, v) => if t == .null then v.ty else t) fallback.ty
    unless (fallback.ty == ty || fallback.ty == .null) && rendered.all (fun (_, v) => v.ty == ty || v.ty == .null) do
      unsupported .mysql "CASE with mixed types"
    pure ⟨s!"(CASE{String.join (rendered.map fun (c, v) => s!" WHEN {c} THEN {v.sql}")} ELSE {fallback.sql} END)", ty⟩
  | .fn "cypher_temporal.date" [.lit (.string value)] => do
    let some date := Cypher.Temporal.parseDateStr value | unsupported .mysql "invalid date literal"
    unless 1000 ≤ date.year && date.year ≤ 9999 do unsupported .mysql "date outside MySQL range 1000..9999"
    pure ⟨dateLiteral .mysql date, .date⟩
  | .size a => do
    let x ← mysqlExpr s a
    unless x.ty == .text || x.ty == .null do unsupported .mysql "size of non-text value"
    pure ⟨s!"CHAR_LENGTH({x.sql})", .int⟩
  | .countStar => pure ⟨"COUNT(*)", .int⟩
  | .agg f a => do
    let x ← mysqlExpr s a
    match f with
    | .count => pure ⟨s!"COUNT({x.sql})", .int⟩
    | .countDistinct =>
      let v := if x.ty == .text then s!"CAST({x.sql} AS BINARY)" else x.sql
      pure ⟨s!"COUNT(DISTINCT {v})", .int⟩
    | .min | .max =>
      if x.ty == .text then unsupported .mysql "text min/max collation"
      else pure ⟨s!"{if f == .min then "MIN" else "MAX"}({x.sql})", x.ty⟩
    | _ => unsupported .mysql "aggregate (including ordered collect)"
  | .fn name [a] => do
    let x ← mysqlExpr s a
    match name.toLower with
    | "lower" | "tolower" | "upper" | "toupper" =>
      unless x.ty == .text || x.ty == .null do unsupported .mysql "string function on non-text"
      let fn := if name.toLower == "lower" || name.toLower == "tolower" then "LOWER" else "UPPER"
      pure ⟨s!"{fn}({x.sql})", .text⟩
    | _ => unsupported .mysql s!"function {name}"
  | .array _ => unsupported .mysql "list value (MySQL has no SQL arrays)"
  | _ => unsupported .mysql "expression outside scalar profile"

private partial def mysqlSelect (m : Mapping) (outer : Stack) (finalOutput : Bool := false) : Select → P Out
  | .unionAll _ _ _ => unsupported .mysql "UNION ALL with stable row ordering"
  | .mk distinct items froms filters group order offset limit => do
    let mut level : Level := []
    let mut sources : List String := []
    for f in froms do
      let a := mysqlIdent s!"t{outer.length}_{level.length}"
      match f with
      | .item (.table n) =>
        if m.dependentTables.any (·.name == n) || m.tableFunctions.any (·.table == n) then
          unsupported .mysql "derived table mapping"
        let some table := m.tables.find? (·.name == n) | throw s!"unknown table {n}"
        let cols ← table.columns.mapM fun c => do
          let ty ← match c.type with
            | .int64 => pure VTy.int | .double => pure .float | .text => pure .text
            | .boolean => pure .bool | .date => pure .date
            | _ => unsupported .mysql s!"column type {repr c.type}"
          pure (c.name, Typed.mk s!"{a}.{mysqlIdent c.name}" ty)
        level := level ++ [cols]
        sources := sources ++ [s!"{mysqlIdent n} AS {a}"]
      | .item (.derived q) =>
        match q with
        | .mk _ _ _ _ _ (_ :: _) _ _ =>
          unsupported .mysql "ordered derived query (MySQL does not preserve its row order)"
        | _ => pure ()
        let o ← mysqlSelect m outer false q
        sources := sources ++ [s!"({o.sql}) AS {a}"]
        level := level ++ [o.cols.map fun (n, t) => (n, ⟨s!"{a}.{mysqlIdent n}", t⟩)]
      | _ => unsupported .mysql "FROM item (UNWIND, lateral, optional or recursive match)"
    let stack := outer ++ [level]
    let typed ← items.mapM fun (e, n) => do pure (← mysqlExpr stack e, n)
    if typed.isEmpty then unsupported .mysql "empty projection"
    -- MySQL collations may fold case and trailing spaces. Do not silently use
    -- those equivalence classes for Cypher grouping or DISTINCT.
    if (distinct || group.isSome) && typed.any (fun (x, _) => x.ty == .text || (finalOutput && x.ty == .date)) then
      unsupported .mysql "text/date DISTINCT or grouping"
    let predicates ← filters.mapM fun e => do
      let x ← mysqlExpr stack e
      unless x.ty == .bool || x.ty == .null do unsupported .mysql "non-boolean WHERE"
      pure x.sql
    let keys := items.zipIdx.filter (!hasAgg ·.1.1) |>.map (·.2 + 1)
    let groupSql ← match group with
      | some (_ :: ks) =>
        unless keys.length == ks.length + 1 do unsupported .mysql "grouping keys outside projection"
        pure s!"\nGROUP BY {comma (keys.map toString)}"
      | _ =>
        if items.any (hasAgg ·.1) && !keys.isEmpty then unsupported .mysql "ungrouped projection"
        pure ""
    let mut ordering : List String := []
    for (i, dir, nulls) in order do
      let some (x, n) := typed[i]? | throw "ORDER BY outside projection"
      let k := if x.ty == .date then x.sql else mysqlIdent n
      let nullFirst : Bool := match nulls with
        | .first => true | .last => false | .providerDefined => dir == .desc
      ordering := ordering ++ [s!"({k} IS NULL) {if nullFirst then "DESC" else "ASC"}",
        s!"{if x.ty == .text then s!"CAST({k} AS BINARY)" else k}{direction dir}"]
    let projection := typed.map fun (x, n) =>
      let value := if finalOutput && x.ty == .date then
          s!"CASE WHEN {x.sql} IS NULL THEN NULL ELSE JSON_OBJECT('$date', DATE_FORMAT({x.sql}, '%Y-%m-%d')) END"
        else x.sql
      s!"{value} AS {mysqlIdent n}"
    let sql := s!"SELECT {if distinct then "DISTINCT " else ""}{comma projection}" ++
      (if sources.isEmpty then "" else "\nFROM " ++ String.intercalate " CROSS JOIN " sources) ++
      (if predicates.isEmpty then "" else "\nWHERE " ++ String.intercalate " AND " predicates) ++ groupSql ++
      (if ordering.isEmpty then "" else "\nORDER BY " ++ comma ordering) ++
      (match limit with
        | some n => s!"\nLIMIT {n}"
        | none => if offset == 0 then "" else "\nLIMIT 18446744073709551615") ++
      (if offset == 0 then "" else s!" OFFSET {offset}")
    pure ⟨sql, typed.map fun (x, n) => (n, x.ty)⟩

def renderMySQL (m : Mapping) (q : Select) : Except String String :=
  (((do return (← mysqlSelect m [] true q).sql : P String).run false).run' 0)

/-- Whether a top-level `Select` actually needs `"#ord"` ordinal tracking.
A flat single-block `Select` over plain base tables has no intrinsic input order
(its `"#ord"` column would be constant `ARRAY[]`), so eliding `"#ord"` avoids
no-op `ORDER BY "_top"."#ord"`, `GROUP BY min("#ord")`, and `row_number() OVER (...)`
wrappers while preserving exact Cypher semantics and enabling native top-N / LIMIT plans. -/
private def needsOrdTracking : Select → Bool
  | .unionAll .. => true
  | .mk _ _ froms _ _ _ _ _ =>
    froms.any fun
      | .item (.table _) => false
      | _ => true

end Portable

/-- Render checked SQL IR as native SQL for `d`, or explain why it is outside the profile.
With `fold`, closed temporal expressions are evaluated by Lean and emitted as constants;
without it, every temporal value is computed by the engine or the query is rejected. -/
def renderPortable (d : Dialect) (m : Mapping) (q : Select) (fold : Bool := true)
    (trackOrd : Bool := true) : Except String String := do
  if d == .mysql then return ← Portable.renderMySQL m q
  let effectiveTrackOrd := trackOrd && Portable.needsOrdTracking q
  let run : Portable.P String := do
    let o ← Portable.renderSelect d m [] none effectiveTrackOrd q
    if !effectiveTrackOrd then
      let needsFormat := o.cols.any fun (_, t) => match t with
        | .date | .time | .localtime | .datetime | .localdatetime | .duration | .list _ => true
        | _ => false
      if !needsFormat then
        pure o.sql
      else
        let top := "\"_top\""
        let columns ← o.cols.mapM fun (n, t) => do
          pure s!"{← Portable.result d ⟨s!"{top}.{Portable.ident n}", t⟩} AS {Portable.ident n}"
        pure s!"SELECT\n  {String.intercalate ",\n  " columns}\nFROM ({o.sql}) AS {top}"
    else
      let top := "\"_top\""
      let columns ← o.cols.mapM fun (n, t) => do
        pure s!"{← Portable.result d ⟨s!"{top}.{Portable.ident n}", t⟩} AS {Portable.ident n}"
      pure s!"SELECT\n  {String.intercalate ",\n  " columns}\nFROM ({o.sql}) AS {top}\nORDER BY {top}.\"#ord\"{if d == .sqlite then " COLLATE CYPHER_ORD" else ""}"
  return d.finishSql (← (run.run fold).run' 0)

end CypherLean.Sql
