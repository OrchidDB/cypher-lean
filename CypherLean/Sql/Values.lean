import CypherLean.Sql.NativeTemporal

/-!
# Typed Cypher values in native SQL

Every expression the native renderer emits has a static Cypher value type
(`VTy`). Operations are lowered by structural recursion over the types of their
operands, so equality, comparison, ordering, membership, and result encoding
follow the Lean evaluator (`Cypher.Value`) for nested lists, maps, and values of
mixed types, with no runtime type dispatch beyond a tag.

Physical representation, one SQL value per Cypher value:

* scalars use the engine's `BIGINT`, `DOUBLE`, `VARCHAR`, `BOOLEAN`, and `DATE`;
* a local time is a BIGINT of nanoseconds since midnight, and a local datetime a
  BIGINT array `[days, nanosecond of day]` (see `NativeTemporal`);
* PostgreSQL, DuckDB, and Trino use native arrays/structs where available. SQLite
  represents arrays, maps, mixed values, and temporal tuples as JSON TEXT via JSON1;
* a value of mixed types is a struct `(t, u0, u1, ...)` (or JSON object on SQLite)
  whose tag `t` selects the field that holds it.

SQLite's registered scalar-function and collation contract is documented in
`SQLITE_NATIVE.md`.

PostgreSQL has no anonymous structs and no nested arrays, so maps, mixed values,
and lists of compound values are outside its profile here.
-/

namespace CypherLean.Sql

open NativeTemporal

namespace Portable

/-- Rendering reads whether Lean may fold closed expressions, and numbers fresh names. -/
abbrev P := ReaderT Bool (StateT Nat (Except String))

def fresh (pfx : String := "_v") : P String := modifyGet fun n => (s!"{pfx}{n}", n + 1)

/-! ## Static value types -/

inductive VTy where
  | null | bool | int | float | text | date | localtime | localdatetime | time | datetime | duration
  | list (elem : VTy)
  | map (fields : List (String × VTy))
  | union (alts : List VTy)
  deriving Inhabited, Repr, BEq

namespace VTy

/-- Position in Cypher's global sort order (`Value.rank`). -/
def rank : VTy → Nat
  | .map _ => 0 | .list _ => 3 | .text => 5 | .bool => 6 | .int | .float => 7
  | .duration => 8 | .date => 9 | .localtime => 10 | .time => 11 | .localdatetime => 12
  | .datetime => 13 | .null => 14 | .union _ => 15

/-- Alternatives of a mixed type with the same shape merge into one. -/
def shape : VTy → String
  | .list _ => "list"
  | .map fs => "map:" ++ String.intercalate "," (fs.map (·.1))
  | t => toString (repr t)

def isNumber : VTy → Bool
  | .int | .float => true
  | _ => false

/-- One flat SQL value that PostgreSQL arrays can hold. -/
def flat : VTy → Bool
  | .null | .bool | .int | .float | .text | .date | .localtime => true
  | _ => false

def name : VTy → String
  | .null => "NULL" | .bool => "BOOLEAN" | .int => "INTEGER" | .float => "FLOAT" | .text => "STRING"
  | .date => "DATE" | .localtime => "LOCAL_TIME" | .localdatetime => "LOCAL_DATETIME"
  | .time => "TIME" | .datetime => "DATETIME" | .duration => "DURATION"
  | .list _ => "LIST" | .map _ => "MAP" | .union _ => "ANY"

end VTy

mutual
/-- The least type holding values of both types: lists and maps merge
elementwise, and other differences give a mixed type. -/
partial def merge (a b : VTy) : VTy :=
  if a == b then a else
  match a, b with
  | .null, t => t
  | t, .null => t
  | .list x, .list y => .list (merge x y)
  | .map xs, .map ys =>
    if xs.map (·.1) == ys.map (·.1) then .map (xs.zipWith (fun (k, x) (_, y) => (k, merge x y)) ys)
    else mkUnion [a, b]
  | _, _ => mkUnion [a, b]

partial def mkUnion (ts : List VTy) : VTy :=
  let flat := ts.flatMap fun
    | .union as => as
    | .null => []
    | t => [t]
  match flat.foldl addAlt [] with
  | [] => .null
  | [t] => t
  | alts => .union (alts.mergeSort fun x y => x.rank ≤ y.rank)

partial def addAlt (alts : List VTy) (t : VTy) : List VTy :=
  match alts.findIdx? (·.shape == t.shape) with
  | some i => alts.set i (merge alts[i]! t)
  | none => alts ++ [t]
end

/-! ## SQL building blocks -/

def comma := String.intercalate ", "
def ident (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""

def arrayType (d : Dialect) (elem : String) : String := d.ops.arrayType elem

def textType (d : Dialect) : String := d.ops.textType
def doubleType (d : Dialect) : String := d.ops.doubleType

def arrayLiteral (d : Dialect) (items : String) : String :=
  if d == .clickhouse || d == .bigquery then s!"[{items}]"
  else if d == .spark then s!"array({items})"
  else if d == .snowflake then s!"ARRAY_CONSTRUCT({items})"
  else s!"ARRAY[{items}]"

def structType (d : Dialect) (fields : List (String × String)) : String := d.ops.structType fields

/-- The SQL type of a value of type `t`. -/
partial def sqlType (d : Dialect) : VTy → P String
  | .null | .text => pure (if d == .clickhouse then "Nullable(String)" else textType d)
  | .bool => pure (if d == .clickhouse then "Nullable(Bool)" else d.boolType)
  | .int | .localtime => pure (if d == .clickhouse then "Nullable(Int64)" else d.intType)
  | .float => pure (if d == .clickhouse then "Nullable(Float64)" else doubleType d)
  | .date => pure (if d == .clickhouse then "Nullable(Date32)" else if d == .sqlite then "TEXT" else "DATE")
  | .localdatetime | .time | .datetime | .duration =>
    if d == .mysql then unsupported d "compound temporal value" else pure (arrayType d d.intType)
  | .list e => do
    if d == .mysql then unsupported d "list value"
    if (d == .postgres || d == .bigquery) && !e.flat then unsupported d s!"list of {e.name}"
    if d == .clickhouse && !e.flat then
      unsupported d s!"array of {e.name} (nullable compound elements are not representable)"
    pure (arrayType d (← sqlType d e))
  | .map fs => do
    if d == .postgres || d == .mysql || d == .polars then unsupported d "map value"
    if d == .clickhouse && fs.any (fun (_, t) => !t.flat) then
      unsupported d "map with compound-valued fields"
    if fs.isEmpty then return structType d [("e", d.boolType)]
    pure (structType d (← fs.zipIdx.mapM fun ((_, t), i) => do pure (s!"f{i}", ← sqlType d t)))
  | .union alts => do
    if d == .postgres || d == .mysql || d == .polars then unsupported d "value of mixed types"
    if d == .clickhouse then unsupported d "value of mixed types (nullable tuple carrier required)"
    let fields ← alts.zipIdx.mapM fun (t, i) => do pure (s!"u{i}", ← sqlType d t)
    pure (structType d (("t", d.intType) :: fields))

def typedNull (d : Dialect) (t : VTy) : P String := do
  if d == .clickhouse && !t.flat then unsupported d "null compound value (ClickHouse has no Nullable Array/Tuple)"
  pure (cast "NULL" (← sqlType d t))

def arraySql (d : Dialect) (items : List String) : String := arrayLiteral d (comma items)

/-- An array of already typed items, typed even when empty. -/
def arrayOf (d : Dialect) (elem : VTy) (items : List String) : P String := do
  if d == .mysql then unsupported d "list value"
  if d == .sqlite then pure s!"json_array({comma items})"
  else if items.isEmpty then pure (cast (arrayLiteral d "") (arrayType d (← sqlType d elem)))
  else pure (arrayLiteral d (comma items))

/-- A struct from `(field, value, SQL type)` triples. -/
def structOf (d : Dialect) (fields : List (String × String × String)) : String :=
  match d with
  | .spark => s!"named_struct({comma (fields.flatMap fun (n, v, t) => [quote n, cast v t])})"
  | .clickhouse => cast s!"tuple({comma (fields.map (·.2.1))})" (structType d (fields.map fun (n, _, t) => (n, t)))
  | .sqlite => s!"json_object({comma (fields.flatMap fun (n, v, _) => [quote n, v])})"
  | .trino => cast s!"ROW({comma (fields.map (·.2.1))})" (structType d (fields.map fun (n, _, t) => (n, t)))
  | .snowflake => s!"OBJECT_CONSTRUCT({comma (fields.flatMap fun (n, v, _) => [quote n, v])})"
  | .bigquery => s!"STRUCT({comma (fields.map fun (n, v, t) => s!"{cast v t} AS {n}")})"
  | _ => s!"struct_pack({comma (fields.map fun (n, v, t) => s!"{n} := {cast v t}")})"

def field (d : Dialect) (s name : String) : String := d.ops.field s name

def lenOf (d : Dialect) (a : String) : String := d.ops.array.length a

def elementAt (d : Dialect) (a i : String) : String := d.ops.array.elementAt a i

/-- A PostgreSQL array of the rows of `query`, null when `a` is. -/
private def pgArray (a query : String) : String :=
  s!"(CASE WHEN {a} IS NULL THEN NULL ELSE ARRAY({query}) END)"

def transformOf (d : Dialect) (a v body : String) : P String :=
  match d with
  | .clickhouse => pure s!"arrayMap({v} -> {body}, {a})"
  | .mysql | .snowflake | .polars => unsupported d "list transform"
  | .sqlite => pure s!"(CASE WHEN {a} IS NULL THEN NULL ELSE (SELECT json_group_array({body}) FROM (SELECT value AS {v} FROM json_each({a}) ORDER BY key)) END)"
  | .duckdb => pure s!"list_transform({a}, lambda {v}: {body})"
  | .trino | .spark => pure s!"transform({a}, {v} -> {body})"
  | .bigquery => pure (pgArray a s!"SELECT {body} FROM UNNEST({a}) AS {v} WITH OFFSET AS _o ORDER BY _o")
  | .postgres => pure (pgArray a s!"SELECT {body} FROM unnest({a}) WITH ORDINALITY AS \"_u{v}\"({v}, _o) ORDER BY _o")

def filterOf (d : Dialect) (a v body : String) : P String :=
  match d with
  | .clickhouse => pure s!"arrayFilter({v} -> {body}, {a})"
  | .mysql | .snowflake | .polars => unsupported d "list filter"
  | .sqlite => pure s!"(CASE WHEN {a} IS NULL THEN NULL ELSE (SELECT json_group_array({v}) FROM (SELECT value AS {v} FROM json_each({a}) ORDER BY key) WHERE {body}) END)"
  | .duckdb => pure s!"list_filter({a}, lambda {v}: {body})"
  | .trino | .spark => pure s!"filter({a}, {v} -> {body})"
  | .bigquery =>
    pure (pgArray a s!"SELECT {v} FROM UNNEST({a}) AS {v} WITH OFFSET AS _o WHERE {body} ORDER BY _o")
  | .postgres =>
    pure (pgArray a s!"SELECT {v} FROM unnest({a}) WITH ORDINALITY AS \"_u{v}\"({v}, _o) WHERE {body} ORDER BY _o")

/-- `body` over the pairs of equally long arrays `a` and `b`. -/
def zipWithOf (d : Dialect) (a b p q body : String) : P String := do
  match d with
  | .mysql | .snowflake | .polars => unsupported d "list zip"
  | .duckdb =>
    let i ← fresh "_i"
    pure s!"list_transform({a}, lambda {p}, {i}: {bind d q (elementAt d b i) body})"
  | .clickhouse => pure s!"arrayMap(({p}, {q}) -> {body}, {a}, {b})"
  | .trino | .spark => pure s!"zip_with({a}, {b}, ({p}, {q}) -> {body})"
  | .sqlite => pure s!"(CASE WHEN {a} IS NULL OR {b} IS NULL THEN NULL ELSE (SELECT json_group_array({body}) FROM (SELECT value AS {p}, {elementAt d b "(key + 1)"} AS {q} FROM json_each({a}) ORDER BY key)) END)"
  | .bigquery =>
    pure (pgArray a s!"SELECT {body} FROM UNNEST({a}) AS {p} WITH OFFSET AS _o JOIN UNNEST({b}) AS {q} WITH OFFSET AS _o2 ON _o = _o2 ORDER BY _o")
  | .postgres =>
    pure (pgArray a s!"SELECT {body} FROM unnest({a}, {b}) WITH ORDINALITY AS \"_u{p}\"({p}, {q}, _o) ORDER BY _o")

def concatOf (d : Dialect) (a b : String) : String := d.ops.array.concat a b

def joinOf (d : Dialect) (a sep : String) : P String := do
  match d.ops.array.join with
  | some render => pure (render a sep)
  | none => unsupported d "list join"

/-- Elements `start ..< start + count` (1-based) of `a`. -/
def sliceOf (d : Dialect) (a start count : String) : P String := do
  match d.ops.array.slice with
  | some render => pure (render a start count)
  | none => unsupported d "list slice"

/-- Indices `1 .. size(a)`, empty for an empty or null array. -/
def indicesOf (d : Dialect) (a : String) : P String := do
  match d.ops.array.indices with
  | some render => pure (render (lenOf d) a)
  | none => unsupported d "list indices"

def isNaN (d : Dialect) (x : String) : String := d.ops.array.isNaN x

def isInf (d : Dialect) (x : String) : String := d.ops.array.isInf x

/-! ## Typed values -/

structure Typed where
  sql : String
  ty : VTy
  deriving Inhabited

/-- A column, variable, or a chain of struct field reads from one: cheap to repeat,
and binding it would nest lambdas, which DuckDB binds in exponential time. -/
private partial def simple (s : String) : Bool :=
  let name := fun (t : String) => !t.isEmpty && t.all fun c => c.isAlphanum || c == '_' || c == '"' || c == '.'
  if name s then true
  else if s.startsWith "struct_extract(" && s.endsWith "')" then
    -- struct_extract(<path>, 'fN')
    match (s.drop "struct_extract(".length |>.dropRight 2).splitOn ", '" with
    | [inner, f] => name f && simple inner
    | _ => false
  else if s.startsWith "(" then
    -- (<path>).fN, split at the last `).`
    match (s.drop 1).splitOn ")." with
    | [] | [_] => false
    | parts => name parts.getLast! && simple (").".intercalate parts.dropLast)
  else false

/-- Evaluate `x` once and pass the bound value to `k`. -/
def share (d : Dialect) (x : Typed) (k : Typed → P String) : P String := do
  if simple x.sql then return ← k x
  let v ← fresh
  pure (bind d v x.sql (← k ⟨v, x.ty⟩))

def nullGuard (xs : List String) (value : String) : String :=
  s!"(CASE WHEN {String.intercalate " OR " (xs.map (· ++ " IS NULL"))} THEN NULL ELSE {value} END)"

/-- Alternative `j` of a mixed value holding `inner`. -/
def unionOf (d : Dialect) (alts : List VTy) (j : Nat) (inner : String) : P String := do
  let fields ← alts.zipIdx.mapM fun (t, i) => do
    let ty ← sqlType d t
    pure (s!"u{i}", (if i == j then inner else "NULL"), ty)
  pure (structOf d (("t", toString j, "BIGINT") :: fields))

/-- `x` as a value of the wider type `to`. -/
partial def coerce (d : Dialect) (x : Typed) (to : VTy) : P String := do
  if x.ty == to then return x.sql
  match x.ty, to with
  | .null, _ => typedNull d to
  | .list a, .list b => do
    let v ← fresh
    transformOf d x.sql v (← coerce d ⟨v, a⟩ b)
  | .map fa, .map fb => share d x fun x => do
    let fields ← (fa.zip fb).zipIdx.mapM fun (((_, ta), (_, tb)), i) => do
      pure (s!"f{i}", ← coerce d ⟨field d x.sql s!"f{i}", ta⟩ tb, ← sqlType d tb)
    pure (if d == .clickhouse then structOf d fields else nullGuard [x.sql] (structOf d fields))
  | .union xs, .union alts => share d x fun x => do
    let mut arms := ""
    for (t, i) in xs.zipIdx do
      let some j := alts.findIdx? (·.shape == t.shape) | throw s!"cannot widen {repr x.ty}"
      let inner ← coerce d ⟨field d x.sql s!"u{i}", t⟩ alts[j]!
      arms := arms ++ s!" WHEN {field d x.sql "t"} = {i} THEN {← unionOf d alts j inner}"
    pure s!"(CASE{arms} END)"
  | t, .union alts => share d x fun x => do
    let some j := alts.findIdx? (·.shape == t.shape) | throw s!"cannot widen {repr x.ty}"
    pure (nullGuard [x.sql] (← unionOf d alts j (← coerce d x alts[j]!)))
  | _, _ => throw s!"cannot widen {repr x.ty} to {repr to}"

/-- `k` over each alternative of a mixed value, in a `CASE` on its tag. -/
def onAlts (d : Dialect) (x : Typed) (k : Typed → P String) : P String :=
  match x.ty with
  | .union alts => share d x fun x => do
    let mut arms := ""
    for (t, i) in alts.zipIdx do
      arms := arms ++ s!" WHEN {field d x.sql "t"} = {i} THEN {← k ⟨field d x.sql s!"u{i}", t⟩}"
    pure s!"(CASE WHEN {x.sql} IS NULL THEN NULL{arms} END)"
  | _ => k x

/-- `k` over each alternative of a mixed value, giving a typed result. -/
def onAltsT (d : Dialect) (x : Typed) (k : Typed → P Typed) : P Typed :=
  match x.ty with
  | .union alts => do
    let v ← fresh
    let results ← alts.zipIdx.mapM fun (t, i) => do pure (i, ← k ⟨field d v s!"u{i}", t⟩)
    let ty := results.foldl (fun acc (_, r) => merge acc r.ty) .null
    let mut arms := ""
    for (i, r) in results do
      arms := arms ++ s!" WHEN {field d v "t"} = {i} THEN {← coerce d r ty}"
    pure ⟨bind d v x.sql s!"(CASE WHEN {v} IS NULL THEN NULL{arms} END)", ty⟩
  | _ => k x

/-- Raise a Cypher runtime error, typed as `t`. -/
def failAs (d : Dialect) (code : String) (t : VTy) : P String := do
  if d == .clickhouse && !t.flat then
    unsupported d "runtime error with compound result (requires a nullable compound carrier)"
  let message := quote ("CypherError:" ++ code)
  let ty ← sqlType d t
  match d with
  | .spark => pure (cast s!"raise_error({message})" ty)
  | .clickhouse => unsupported d "runtime error expression (ClickHouse eagerly evaluates lambda branches)"
  | .mysql => unsupported d "runtime Cypher error"
  | .sqlite => pure s!"cypher_fail({message})"
  | .duckdb => pure (cast s!"error({message})" ty)
  | .trino => pure (cast s!"fail({message})" ty)
  | .bigquery => pure (cast s!"ERROR({message})" ty)
  | .snowflake => pure s!"(CASE WHEN CAST({message} AS BIGINT) IS NULL THEN CAST(NULL AS {ty}) END)"
  | .polars => unsupported d "runtime Cypher error"
  | .postgres =>
    pure s!"(CASE WHEN CAST({message} || SUBSTR(CAST(CLOCK_TIMESTAMP() AS TEXT), 1, 0) AS BIGINT) IS NULL THEN CAST(NULL AS {ty}) END)"

/-! ## Equality and comparison -/

/-- Exact `-1`/`0`/`1` comparison of an integer with a float; null for NaN. -/
def intFloatCmp (d : Dialect) (i f : String) : String :=
  let fl := if d == .sqlite then s!"cypher_floor({f})" else s!"floor({f})"
  let n := cast fl d.intType
  s!"(CASE WHEN {i} IS NULL OR {f} IS NULL OR {isNaN d f} THEN NULL " ++
    s!"WHEN {f} >= 9.223372036854775808E18 THEN -1 WHEN {f} < -9.223372036854775808E18 THEN 1 " ++
    s!"WHEN {i} < {n} THEN -1 WHEN {i} > {n} THEN 1 WHEN {f} > {fl} THEN -1 ELSE 0 END)"

/-- Types whose SQL order and equality are Cypher's. -/
def native : VTy → Bool
  | .bool | .int | .text | .date | .localtime | .localdatetime => true
  | _ => false

def textOperand (d : Dialect) (t : VTy) (x : String) : String :=
  if d == .postgres && t == .text then s!"{x} COLLATE \"C\""
  else if d == .sqlite && t == .text then s!"{x} COLLATE BINARY"
  else x

def sign3 (d : Dialect) (t : VTy) (x y : String) : String :=
  let a := textOperand d t x
  let b := textOperand d t y
  s!"(CASE WHEN {a} < {b} THEN -1 WHEN {a} > {b} THEN 1 WHEN {a} = {b} THEN 0 END)"

/-- An array of truths folded as Cypher folds list equality: any false gives
false, then any null gives null. -/
def allTrue (d : Dialect) (truths : String) : P String := do
  let v ← fresh
  let falses ← filterOf d truths v s!"NOT {v}"
  let w ← fresh
  let nulls ← filterOf d truths w s!"{w} IS NULL"
  pure s!"(CASE WHEN {lenOf d falses} > 0 THEN FALSE WHEN {lenOf d nulls} > 0 THEN NULL ELSE TRUE END)"

/-- Seconds since the epoch and nanosecond of a datetime `[days, nanos, offset, zone]`. -/
def instantParts (d : Dialect) (v : String) : String × String :=
  (s!"({partAt d v 1} * 86400 + {tdiv d (partAt d v 2) (toString nsSecond)} - {partAt d v 3})", s!"({partAt d v 2} % {nsSecond})")

mutual
/-- Cypher `=` (`Value.eq3`), three-valued. -/
partial def eqSql (d : Dialect) (x y : Typed) : P String := do
  match x.ty, y.ty with
  | .null, _ | _, .null => pure "CAST(NULL AS BOOLEAN)"
  | .union _, _ => onAlts d x fun a => eqSql d a y
  | _, .union _ => onAlts d y fun b => eqSql d x b
  | .float, .float =>
    pure s!"(CASE WHEN {x.sql} IS NULL OR {y.sql} IS NULL THEN NULL WHEN {isNaN d x.sql} OR {isNaN d y.sql} THEN FALSE ELSE {x.sql} = {y.sql} END)"
  | .int, .float =>
    pure s!"(CASE WHEN {x.sql} IS NULL OR {y.sql} IS NULL THEN NULL ELSE COALESCE({intFloatCmp d x.sql y.sql} = 0, FALSE) END)"
  | .float, .int => eqSql d y x
  | .list a, .list b => share d x fun x => share d y fun y => do
    let p ← fresh
    let q ← fresh
    let truths ← zipWithOf d x.sql y.sql p q (← eqSql d ⟨p, a⟩ ⟨q, b⟩)
    pure (nullGuard [x.sql, y.sql]
      s!"(CASE WHEN {lenOf d x.sql} <> {lenOf d y.sql} THEN FALSE ELSE {← allTrue d truths} END)")
  | .map fa, .map fb =>
    if fa.map (·.1) != fb.map (·.1) then pure (nullGuard [x.sql, y.sql] "FALSE") else
    share d x fun x => share d y fun y => do
      let eqs ← (fa.zip fb).zipIdx.mapM fun (((_, ta), (_, tb)), i) =>
        eqSql d ⟨field d x.sql s!"f{i}", ta⟩ ⟨field d y.sql s!"f{i}", tb⟩
      pure (nullGuard [x.sql, y.sql] (if eqs.isEmpty then "TRUE" else s!"({String.intercalate " AND " eqs})"))
  | .datetime, .datetime => do pure s!"({← cmp3 d x y} = 0)"
  | a, b =>
    if a == b then pure s!"({x.sql} = {y.sql})"
    else pure (nullGuard [x.sql, y.sql] "FALSE")

/-- Cypher comparison (`Value.cmp3`) as `-1`, `0`, `1`, or null when the values are
not comparable or a null decides. -/
partial def cmp3 (d : Dialect) (x y : Typed) : P String := do
  match x.ty, y.ty with
  | .null, _ | _, .null => pure "CAST(NULL AS BIGINT)"
  | .union _, _ => onAlts d x fun a => cmp3 d a y
  | _, .union _ => onAlts d y fun b => cmp3 d x b
  | .float, .float =>
    pure s!"(CASE WHEN {isNaN d x.sql} OR {isNaN d y.sql} THEN NULL ELSE {sign3 d .float x.sql y.sql} END)"
  | .int, .float => pure (intFloatCmp d x.sql y.sql)
  | .float, .int => pure s!"(-{intFloatCmp d y.sql x.sql})"
  | .time, .time =>
    let utc := fun (v : String) => s!"({partAt d v 1} - {partAt d v 2} * {nsSecond})"
    pure (sign3 d .int (utc x.sql) (utc y.sql))
  | .datetime, .datetime =>
    let (sx, nx) := instantParts d x.sql
    let (sy, ny) := instantParts d y.sql
    pure s!"COALESCE(NULLIF({sign3 d .int sx sy}, 0), {sign3 d .int nx ny})"
  | .date, .date =>
    if d == .sqlite then pure (sign3 d .int (epochDays d x.sql) (epochDays d y.sql))
    else pure (sign3 d .date x.sql y.sql)
  | .list a, .list b => share d x fun x => share d y fun y => do
    let common := if d == .sqlite then s!"min({lenOf d x.sql}, {lenOf d y.sql})"
      else s!"LEAST({lenOf d x.sql}, {lenOf d y.sql})"
    let p ← fresh
    let q ← fresh
    let xs ← sliceOf d x.sql "1" common
    let ys ← sliceOf d y.sql "1" common
    let steps ← zipWithOf d xs ys p q s!"COALESCE({← cmp3 d ⟨p, a⟩ ⟨q, b⟩}, 2)"
    let c ← fresh
    let decided ← filterOf d steps c s!"{c} <> 0"
    let first := elementAt d decided "1"
    pure (nullGuard [x.sql, y.sql] (s!"(CASE WHEN {lenOf d decided} = 0 THEN {sign3 d .int (lenOf d x.sql) (lenOf d y.sql)} " ++
      s!"WHEN {first} = 2 THEN NULL ELSE {first} END)"))
  | a, b =>
    if a == b && native a then pure (sign3 d a x.sql y.sql)
    else pure s!"CAST(NULL AS {d.intType})"
end

def cmpToken : CmpOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

/-- The truth of `op` given a `cmp3` result `c`. -/
def cmpTest (op : CmpOp) (c : String) : String :=
  match op with
  | .lt => s!"({c} = -1)" | .le => s!"({c} IN (-1, 0))"
  | .gt => s!"({c} = 1)" | .ge => s!"({c} IN (0, 1))"
  | .eq => s!"({c} = 0)" | .ne => s!"({c} <> 0)"

/-- Cypher `op` (`Value.cmpOp`) as a SQL truth. -/
partial def compareSql (d : Dialect) (op : CmpOp) (x y : Typed) : P String := do
  match x.ty, y.ty with
  | .union _, _ => onAlts d x fun a => compareSql d op a y
  | _, .union _ => onAlts d y fun b => compareSql d op x b
  | _, _ =>
  let base : P String := match op with
    | .eq => eqSql d x y
    | .ne => do pure s!"(NOT {← eqSql d x y})"
    | _ =>
      if x.ty == y.ty && (native x.ty || x.ty == .float) then
        let a := if d == .sqlite && x.ty == .date then epochDays d x.sql else textOperand d x.ty x.sql
        let b := if d == .sqlite && y.ty == .date then epochDays d y.sql else textOperand d y.ty y.sql
        pure s!"({a} {cmpToken op} {b})"
      else do pure (cmpTest op (← cmp3 d x y))
  -- A NaN compares false with every number, and is unequal to it.
  if (x.ty == .float && y.ty.isNumber) || (y.ty == .float && x.ty.isNumber) then
    let nans := ([x, y].filter (·.ty == .float)).map fun v => isNaN d v.sql
    return s!"(CASE WHEN {x.sql} IS NULL OR {y.sql} IS NULL THEN NULL WHEN {String.intercalate " OR " nans} " ++
      s!"THEN {if op == .ne then "TRUE" else "FALSE"} ELSE {← base} END)"
  base

/-- `x IN xs` (`Value.listMembership`). -/
def membership (d : Dialect) (x xs : Typed) : P String := do
  match xs.ty with
  | .null => pure s!"CAST(NULL AS {d.boolType})"
  | .list elem =>
    if (d == .snowflake || d == .polars) && x.ty == elem && native x.ty then
      let call := if d == .snowflake then s!"ARRAY_CONTAINS(TO_VARIANT({x.sql}), {xs.sql})"
        else s!"ARRAY_CONTAINS({xs.sql}, {x.sql})"
      pure (nullGuard [xs.sql, x.sql] call)
    else share d x fun x => share d xs fun xs => do
      let e ← fresh
      let truths ← transformOf d xs.sql e (← eqSql d x ⟨e, elem⟩)
      share d ⟨truths, .list .bool⟩ fun ts => do
        let t ← fresh
        let hits ← filterOf d ts.sql t t
        let u ← fresh
        let unknown ← filterOf d ts.sql u s!"{u} IS NULL"
        pure (nullGuard [xs.sql] s!"(CASE WHEN {lenOf d hits} > 0 THEN TRUE WHEN {lenOf d unknown} > 0 THEN NULL ELSE FALSE END)")
  | _ => unsupported d s!"IN over {xs.ty.name}"

/-! ## Ordering keys -/

private def defaultOf (d : Dialect) : VTy → P String
  | .bool => pure "FALSE"
  | .int | .localtime => pure (cast "0" d.intType)
  | .float => pure (cast "0" (doubleType d))
  | .text => pure "''"
  | .date => pure (epochPlus d "0")
  | .localdatetime | .time => arrayOf d .int ["0", "0"]
  | .datetime | .duration => arrayOf d .int ["0", "0", "0", "0"]
  | t => unsupported d s!"ordering over {t.name}"

mutual
/-- A non-null struct `(r, ...)` whose order is Cypher's ORDER BY order of `x`,
nulls last, and its SQL type. Used for list elements and mixed values. -/
partial def elementKey (d : Dialect) (x : Typed) : P (String × String) := do
  let rankOf := fun (r : Nat) => s!"CASE WHEN {x.sql} IS NULL THEN 14 ELSE {r} END"
  let pack := fun (fields : List (String × String × String)) =>
    (structOf d fields, structType d (fields.map fun (n, _, t) => (n, t)))
  match x.ty with
  | .null => pure (pack [("r", "14", "BIGINT")])
  | .list _ => do
    let (k, kt) ← listKey d x
    let ty := arrayType d kt
    pure (pack [("r", rankOf 3, "BIGINT"), ("v", s!"COALESCE({k}, {if d == .sqlite then "'[]'" else cast "ARRAY[]" ty})", ty)])
  | .union alts => do
    let tag := field d x.sql "t"
    let ranks := String.join (alts.zipIdx.map fun (t, i) => s!"WHEN {i} THEN {t.rank} ")
    let mut fields := [("r", s!"CASE WHEN {x.sql} IS NULL THEN 14 ELSE CASE {tag} {ranks}END END", "BIGINT")]
    let numbers := alts.zipIdx.filter (·.1.isNumber)
    unless numbers.isEmpty do
      -- integers and floats compare by value
      let value := String.join (numbers.map fun (_, i) =>
        s!"WHEN {tag} = {i} THEN CAST({field d x.sql s!"u{i}"} AS {doubleType d}) ")
      fields := fields ++ [("n", s!"COALESCE(CASE {value}END, 0)", doubleType d)]
    for (t, i) in alts.zipIdx do
      unless t.isNumber do
        let (k, kt) ← elementKey d ⟨s!"CASE WHEN {tag} = {i} THEN {field d x.sql s!"u{i}"} END", t⟩
        fields := fields ++ [(s!"k{i}", k, kt)]
    pure (pack fields)
  | t => do
    let default ← defaultOf d t
    let ty ← sqlType d t
    pure (pack [("r", rankOf t.rank, "BIGINT"), ("v", s!"COALESCE({x.sql}, {default})", ty)])

/-- The key of a list: its elements' keys, compared lexicographically. -/
partial def listKey (d : Dialect) (x : Typed) : P (String × String) := do
  let .list e := x.ty | throw "list key of a non-list"
  let v ← fresh
  let (k, kt) ← elementKey d ⟨v, e⟩
  pure (← transformOf d x.sql v k, kt)
end

/-- SQL sort keys of `x`, ascending in Cypher order, all null when `x` is null. -/
def orderKeys (d : Dialect) (x : Typed) : P (List String) := do
  if d == .sqlite then
    match x.ty with
    | .list _ | .union _ | .duration => return ← unsupported d s!"ordering over {x.ty.name}"
    | .localdatetime => return [elementAt d x.sql "1", elementAt d x.sql "2"]
    | .date => return [epochDays d x.sql]
    | _ => pure ()
  match x.ty with
  | .null => pure []
  | .float | .int | .bool | .date | .localtime | .localdatetime => pure [x.sql]
  | .text => pure [textOperand d .text x.sql]
  | .time => pure [s!"({partAt d x.sql 1} - {partAt d x.sql 2} * {nsSecond})", partAt d x.sql 2]
  | .datetime => let (s, n) := instantParts d x.sql; pure [s, n, partAt d x.sql 3, partAt d x.sql 4]
  | .duration => pure [x.sql]
  | .list _ => do pure [(← listKey d x).1]
  | .union _ => do
    let (k, _) ← elementKey d x
    pure [s!"CASE WHEN {x.sql} IS NULL THEN NULL ELSE {k} END"]
  | t => unsupported d s!"ordering over {t.name}"

/-! ## Results as Lean wire JSON -/

def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    acc ++ match c with
      | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r" | '\t' => "\\t"
      | c => if c.toNat < 32 then
          let hex := (Nat.toDigits 16 c.toNat).asString
          "\\u" ++ "".pushn '0' (4 - hex.length) ++ hex
        else c.toString) ""

def tagged (tag text : String) : String := s!"('\{\"{tag}\":\"' || {text} || '\"}')"

/-- Types whose values the engines' own JSON renders in Lean's wire format. -/
partial def jsonNative : VTy → Bool
  | .null | .bool | .int | .text => true
  | .list e => jsonNative e
  | _ => false

/-- Field name standing for an empty map in `trinoNamedRow`; the JSON text
`{"$cypher-lean:empty":true}` it produces is rewritten to `{}`. -/
def trinoEmptyField : String := "$cypher-lean:empty"

/-- On Trino, a struct type with the map's own keys as field names, when the map
nests only maps with non-empty keys over JSON-native values: Trino casts such a
row to the JSON object Lean writes. Rendering JSON this way reads no field of the
row: Trino plans nested row dereferences in exponential time. -/
partial def trinoNamedRow : VTy → Option String
  | .map [] => some s!"ROW({ident trinoEmptyField} BOOLEAN)"
  | .map fs => do
    if fs.any (fun (k, _) => k.isEmpty || k == trinoEmptyField) then none
    let fields ← fs.mapM fun (k, t) => do pure s!"{ident k} {← trinoNamedRow t}"
    pure s!"ROW({comma fields})"
  | .null => some "BOOLEAN"
  | t =>
    if jsonNative t then
      let rec go : VTy → String
        | .list e => s!"ARRAY({go e})"
        | .int => "BIGINT" | .text => "VARCHAR" | _ => "BOOLEAN"
      some (go t)
    else none

/-- JSON text of `x` in Lean's wire format; `'null'` for null. -/
partial def toJson (d : Dialect) (x : Typed) : P String := do
  let orNull := fun (v : String) => s!"COALESCE({v}, 'null')"
  match x.ty with
  | .null => pure "'null'"
  | .bool => pure s!"(CASE WHEN {x.sql} IS NULL THEN 'null' WHEN {x.sql} THEN 'true' ELSE 'false' END)"
  | .int => pure (orNull (text d x.sql))
  | .float => share d x fun x => do
    let number := match d with
      | .trino => s!"json_format(CAST({x.sql} AS JSON))"
      | .clickhouse => s!"toJSONString({x.sql})"
      | .sqlite => s!"(json_quote(CAST({x.sql} AS REAL)) || '')"
      | .duckdb | .spark | .mysql | .snowflake | .bigquery | .polars => text d x.sql
      -- PostgreSQL writes integral doubles without a point; the wire needs a float.
      | .postgres => bind d "_ft" (text d x.sql) "CASE WHEN _ft ~ '[.eE]' THEN _ft ELSE _ft || '.0' END"
    pure (s!"(CASE WHEN {x.sql} IS NULL THEN 'null' WHEN {isNaN d x.sql} THEN '\{\"$float\":\"NaN\"}' " ++
      s!"WHEN {isInf d x.sql} AND {x.sql} > 0 THEN '\{\"$float\":\"Infinity\"}' " ++
      s!"WHEN {isInf d x.sql} THEN '\{\"$float\":\"-Infinity\"}' ELSE {number} END)")
  | .text =>
    match d with
    | .spark => pure (orNull s!"substring(to_json(array({x.sql})), 2, length(to_json(array({x.sql}))) - 2)")
    | .sqlite => pure s!"(json_quote({x.sql}) || '')"
    | .trino => pure (orNull s!"json_format(CAST({x.sql} AS JSON))")
    | .clickhouse => pure (orNull s!"toJSONString({x.sql})")
    | .mysql => unsupported d "JSON serialization"
    | .duckdb => pure (orNull s!"CAST(to_json({x.sql}) AS VARCHAR)")
    | .snowflake => pure (orNull s!"TO_JSON(TO_VARIANT({x.sql}))")
    | .bigquery => pure (orNull s!"TO_JSON_STRING({x.sql})")
    | .polars => pure (orNull s!"('\"' || REPLACE(REPLACE({x.sql}, '\\\\', '\\\\\\\\'), '\"', '\\\"') || '\"')")
    | .postgres => pure (orNull s!"CAST(to_jsonb({x.sql}) AS TEXT)")
  | .date => pure (orNull (tagged "$date" (formatDate d x.sql)))
  | .localtime => pure (orNull (tagged "$localtime" (formatTime d x.sql)))
  | .localdatetime => share d x fun x => do
    return orNull (tagged "$localdatetime" (formatStamp d (partAt d x.sql 1) (partAt d x.sql 2)))
  | .time => pure (orNull (tagged "$time" (formatZonedTime d x.sql)))
  | .datetime => pure (orNull (tagged "$datetime" (formatDateTime d x.sql)))
  | .duration => pure (orNull (tagged "$duration" (formatDuration d x.sql)))
  | .list e =>
    if jsonNative e && d != .sqlite then
      -- The engine's JSON of nulls, booleans, integers, text, and lists of them is the wire form.
      match d with
      | .spark => pure (orNull s!"to_json({x.sql})")
      | .trino => pure (orNull s!"json_format(CAST({x.sql} AS JSON))")
      | .clickhouse => pure (orNull s!"toJSONString({x.sql})")
      | .mysql => unsupported d "JSON serialization"
      | .duckdb => pure (orNull s!"CAST(to_json({x.sql}) AS VARCHAR)")
      | .snowflake => pure (orNull s!"TO_JSON({x.sql})")
      | .bigquery => pure (orNull s!"TO_JSON_STRING({x.sql})")
      | .polars => pure (orNull s!"('[' || ARRAY_TO_STRING({x.sql}, ',') || ']')")
      | .sqlite => pure (orNull x.sql)
      | .postgres => pure (orNull s!"CAST(to_jsonb({x.sql}) AS TEXT)")
    else share d x fun x => do
    let v ← fresh
    let items ← transformOf d x.sql v (← toJson d ⟨v, e⟩)
    let joined ← joinOf d items "','"
    pure (orNull s!"('[' || {joined} || ']')")
  | .map fs =>
    match d, trinoNamedRow x.ty with
    | .trino, some named =>
      let text := s!"json_format(CAST(CAST({x.sql} AS {named}) AS JSON))"
      let marker := "{\"" ++ trinoEmptyField ++ "\":true}"
      pure (orNull s!"replace({text}, {quote marker}, '\{}')")
    | _, _ => share d x fun x => do
    let parts ← fs.zipIdx.mapM fun ((k, t), i) => do
      let key := quote ("\"" ++ jsonEscape k ++ "\":")
      pure s!"{key} || {← toJson d ⟨field d x.sql s!"f{i}", t⟩}"
    let body := if parts.isEmpty then "'{}'" else s!"('\{' || {String.intercalate " || ',' || " parts} || '}')"
    pure s!"(CASE WHEN {x.sql} IS NULL THEN 'null' ELSE {body} END)"
  | .union _ => do pure (orNull (← onAlts d x (toJson d)))

/-- A value in the engine's JSON type. -/
def asJson (d : Dialect) (json : String) : String :=
  match d with
  | .mysql => cast json "JSON"
  | .postgres => cast json "JSONB"
  | .duckdb => cast json "JSON"
  | .sqlite => s!"json({json})"
  | .trino => s!"json_parse({json})"
  | .snowflake | .bigquery => s!"PARSE_JSON({json})"
  | .spark | .clickhouse | .polars => json

/-- A result column as clients read it: flat values and lists of integers,
strings, and booleans natively, everything else as wire JSON. -/
def result (d : Dialect) (x : Typed) : P String := do
  let plain := fun (t : VTy) => t == .null || t == .bool || t == .int || t == .float || t == .text || t == .date
  let listPlain := fun (t : VTy) => t == .null || t == .bool || t == .int || t == .text
  match x.ty with
  | .list e => if listPlain e && d != .sqlite then pure x.sql else pure (asJson d (← toJson d x))
  | t => if plain t then pure x.sql else pure (asJson d (← toJson d x))

end Portable
end CypherLean.Sql
