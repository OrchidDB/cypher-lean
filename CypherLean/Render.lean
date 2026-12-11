import CypherLean.ExactTemporalSql
import CypherLean.Optimize.InnerJoin
import CypherLean.Optimize.LateMaterialize
import CypherLean.Cypher.Temporal
import CypherLean.Sql.Portable

namespace CypherLean.Sql

open GraphIR

private def escapeQuoted (quote : Char) (backslash : Bool) (chars : List Char) : List Char :=
  chars.flatMap fun c => if c = quote ∨ (backslash = true ∧ c = '\\') then [c, c] else [c]

/-- A PostgreSQL quoted body whose delimiter and escape characters occur in pairs. -/
inductive QuotedBody (quote : Char) (backslash : Bool) : List Char → Prop
  | nil : QuotedBody quote backslash []
  | copy {c rest} : c ≠ quote → (backslash = true → c ≠ '\\') →
      QuotedBody quote backslash rest → QuotedBody quote backslash (c :: rest)
  | escape {c rest} : (c = quote ∨ (backslash = true ∧ c = '\\')) →
      QuotedBody quote backslash rest → QuotedBody quote backslash (c :: c :: rest)

private theorem escapeQuoted_body (quote : Char) (backslash : Bool) (chars : List Char) :
    QuotedBody quote backslash (escapeQuoted quote backslash chars) := by
  induction chars with
  | nil => exact .nil
  | cons c rest ih =>
    by_cases h : c = quote ∨ (backslash = true ∧ c = '\\')
    · simpa [escapeQuoted, h] using QuotedBody.escape h ih
    · have hq : c ≠ quote := fun hc => h (.inl hc)
      have hb : backslash = true → c ≠ '\\' := fun ht hc => h (.inr ⟨ht, hc⟩)
      simpa only [escapeQuoted, List.flatMap_cons, if_neg h, List.singleton_append] using QuotedBody.copy hq hb ih

private def ident (s : String) : String :=
  String.mk ('"' :: escapeQuoted '"' false s.toList ++ ['"'])

private def literal (s : String) : String :=
  let escape := s.contains '\\'
  let quoted := String.mk ('\'' :: escapeQuoted '\'' escape s.toList ++ ['\''])
  if escape then "E" ++ quoted else quoted

theorem ident_escaped (s : String) :
    ∃ body, ident s = String.mk ('"' :: body ++ ['"']) ∧ QuotedBody '"' false body :=
  ⟨_, rfl, escapeQuoted_body _ _ _⟩

theorem literal_escaped (s : String) :
    ∃ body, literal s =
      (if s.contains '\\' then "E" else "") ++ String.mk ('\'' :: body ++ ['\'']) ∧
      QuotedBody '\'' (s.contains '\\') body := by
  refine ⟨_, ?_, escapeQuoted_body _ _ s.toList⟩
  unfold literal
  split <;> simp_all

private theorem mem_escapeQuoted (quote : Char) (backslash : Bool) (x : Char) (chars : List Char) :
    x ∈ escapeQuoted quote backslash chars ↔ x ∈ chars := by
  induction chars with
  | nil => simp [escapeQuoted]
  | cons c cs ih =>
    change x ∈ (if c = quote ∨ (backslash = true ∧ c = '\\') then [c, c] else [c]) ++
      escapeQuoted quote backslash cs ↔ x ∈ c :: cs
    rw [List.mem_append, ih]
    split <;> simp

/-- Escaping preserves the absence of NUL in identifier names. -/
theorem ident_no_nul (s : String) (h : '\x00' ∉ s.toList) :
    '\x00' ∉ (ident s).toList := by
  change '\x00' ∉ '"' :: escapeQuoted '"' false s.toList ++ ['"']
  simpa [mem_escapeQuoted] using h

/-- Escaping preserves the absence of NUL in text, including escape strings. -/
theorem literal_no_nul (s : String) (h : '\x00' ∉ s.toList) :
    '\x00' ∉ (literal s).toList := by
  unfold literal
  by_cases he : s.contains '\\' = true <;>
    simp [he, String.append, String.toList, mem_escapeQuoted] <;> exact h

private def qualified (s : String) : String :=
  String.intercalate "." ((s.splitOn ".").map ident)
private def alias (lvl pos : Nat) : String := ident s!"t{lvl}_{pos}"
private def column (a c : String) : String := s!"{a}.{ident c}"
private def comma := String.intercalate ", "
private def conjunction := String.intercalate " AND "
private def paren (s : String) : String := "(" ++ s ++ ")"
private def cast (s ty : String) : String := paren s ++ "::" ++ ty
private def call (f : String) (args : List String) : String := f ++ paren (comma args)
private def binary (op a b : String) : String := paren s!"{a} {op} {b}"
private def renderSection (label : String) (xs : List String) (join : List String → String) : String :=
  if xs.isEmpty then "" else label ++ join xs

private def cmpToken : CypherLean.CmpOp → String
  | .eq => "=" | .ne => "<>" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

private def arithToken : CypherLean.ArithOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .pow => "^"

private def direction : GraphIR.SortDir → String
  | .asc => " ASC" | .desc => " DESC"

private def nullOrder : NullsOrder → String
  | .first => " NULLS FIRST" | .last => " NULLS LAST" | .providerDefined => ""

/-- Convert the binary significand to decimal without Float.toString's rounding. -/
private def finiteFloat (bits : Nat) : String :=
  let fractionBase := 2^52
  let encodedExponent := (bits / fractionBase) % 2048
  let fraction := bits % fractionBase
  let significand := if encodedExponent == 0 then fraction else fraction + fractionBase
  let exponent := Int.ofNat (max 1 encodedExponent) - 1075
  let sign := if bits ≥ 2^63 then "-" else ""
  if exponent ≥ 0 then sign ++ toString (significand * 2^exponent.toNat) ++ ".0"
  else
    let places := (-exponent).toNat
    sign ++ toString (significand * 5^places) ++ "e-" ++ toString places

private def renderLit : Lit → Except String String
  | .null => pure "NULL"
  | .bool b => pure (if b then "TRUE" else "FALSE")
  | .int i => pure (toString i)
  | .string s =>
    if s.contains '\x00' then throw "PostgreSQL text literals cannot contain NUL"
    else pure (literal s)
  | .float bits =>
    let f := Float.ofBits bits.toUInt64
    let value := if f.isNaN then "'NaN'" else if f.isInf then
      if f < 0 then "'-Infinity'" else "'Infinity'"
      else finiteFloat bits
    pure (value ++ "::DOUBLE PRECISION")

private def typeName : OutputType → String
  | .int64 => "BIGINT" | .double => "DOUBLE PRECISION" | .decimal => "NUMERIC"
  | .boolean => "BOOLEAN" | .text | .nullLit => "TEXT"
  | .date => "DATE" | .timestamp => "TIMESTAMP" | .timestamptz => "TIMESTAMPTZ"
  | .time => "TIME" | .timetz => "TIMETZ" | .duration => "INTERVAL" | .jsonb => "JSONB"
  | .array elem => typeName elem ++ "[]"

private def windowFn : WindowFn → String
  | .rowNumber => "ROW_NUMBER()" | .rank => "RANK()" | .denseRank => "DENSE_RANK()"
  | .lag c n => call "LAG" [ident c, toString n]
  | .lead c n => call "LEAD" [ident c, toString n]
  | .sum c => call "SUM" [ident c] | .avg c => call "AVG" [ident c]
  | .min c => call "MIN" [ident c] | .max c => call "MAX" [ident c]
  | .count c => call "COUNT" [c.map ident |>.getD "*"]

private def dependent (d : DependentTable) : String :=
  let cols := d.passThrough.map ident ++ d.windows.map fun w =>
    let partition := renderSection "PARTITION BY " (w.partitionBy.map ident) comma
    let order := renderSection "ORDER BY " (w.orderBy.map fun (c, dir) => ident c ++ direction dir) comma
    let over := String.intercalate " " ([partition, order].filter (!·.isEmpty))
    s!"{windowFn w.fn} OVER ({over}) AS {ident w.alias}"
  s!"(SELECT {comma cols} FROM {ident d.sourceTable})"

private def boundLiteral (lvl pos : Nat) (name : String) : Expr → Option Lit
  | .and a b => boundLiteral lvl pos name a <|> boundLiteral lvl pos name b
  | .cmp .eq (.col l p c) (.lit v) | .cmp .eq (.lit v) (.col l p c) =>
    if lvl == l && pos == p && name == c then some v else none
  | _ => none

private def tableFn (d : TableFunctionDecl) (lvl pos : Nat) (conds : List Expr) :
    Except String String := do
  let args ← d.arguments.filterMapM fun a => do
    match (conds.findSome? (boundLiteral lvl pos a.column)).orElse (fun _ => a.defaultValue) with
    | some v =>
      let named := a.paramName.map (fun n => ident n ++ " => ") |>.getD ""
      pure (some (named ++ (← renderLit v)))
    | none =>
      if a.optional then pure none
      else throw s!"missing required table function argument {a.column}"
  pure (call (qualified d.sqlFunction) args)

private def simpleFunction (name : String) : Option String :=
  match name with
  | "tolower" | "lower" => some "LOWER"
  | "toupper" | "upper" => some "UPPER"
  | "char_length" => some "CHAR_LENGTH"
  | "concat" => some "CONCAT"
  | "trim" => some "BTRIM" | "ltrim" => some "LTRIM" | "rtrim" => some "RTRIM"
  | "split" => some "STRING_TO_ARRAY" | "replace" => some "REPLACE"
  | _ => none

private def jsonBox (s : String) (ty : OutputType) : String :=
  call "to_jsonb" [if ty == .text || ty == .nullLit then cast s "TEXT" else s]

private def arrayInput : OutputType → Bool
  | .array _ => true
  | _ => false

private def temporalProperty : String → Option String
  | "year" => some "EXTRACT(YEAR FROM _o)::BIGINT"
  | "quarter" => some "EXTRACT(QUARTER FROM _o)::BIGINT"
  | "month" => some "EXTRACT(MONTH FROM _o)::BIGINT"
  | "week" => some "EXTRACT(WEEK FROM _o)::BIGINT"
  | "weekYear" => some "EXTRACT(ISOYEAR FROM _o)::BIGINT"
  | "day" => some "EXTRACT(DAY FROM _o)::BIGINT"
  | "ordinalDay" => some "EXTRACT(DOY FROM _o)::BIGINT"
  | "dayOfWeek" => some "EXTRACT(ISODOW FROM _o)::BIGINT"
  | "weekDay" => some "EXTRACT(ISODOW FROM _o)::BIGINT"
  | "dayOfQuarter" => some "(_o::DATE - DATE_TRUNC('quarter', _o::DATE)::DATE + 1)::BIGINT"
  | "hour" => some "EXTRACT(HOUR FROM _o)::BIGINT"
  | "minute" => some "EXTRACT(MINUTE FROM _o)::BIGINT"
  | "second" => some "FLOOR(EXTRACT(SECOND FROM _o))::BIGINT"
  | "millisecond" => some "(FLOOR(EXTRACT(MILLISECONDS FROM _o))::BIGINT % 1000)"
  | "microsecond" => some "(FLOOR(EXTRACT(MICROSECONDS FROM _o))::BIGINT % 1000000)"
  | "nanosecond" => some "((FLOOR(EXTRACT(MICROSECONDS FROM _o))::BIGINT % 1000000) * 1000)"
  | "epochSeconds" => some "FLOOR(EXTRACT(EPOCH FROM _o))::BIGINT"
  | "epochMillis" => some "FLOOR(EXTRACT(EPOCH FROM _o) * 1000)::BIGINT"
  | "years" => some "EXTRACT(YEAR FROM _o)::BIGINT"
  | "quarters" => some "(EXTRACT(YEAR FROM _o)::BIGINT * 4 + EXTRACT(MONTH FROM _o)::BIGINT / 3)"
  | "months" => some "(EXTRACT(YEAR FROM _o)::BIGINT * 12 + EXTRACT(MONTH FROM _o)::BIGINT)"
  | "weeks" => some "(EXTRACT(DAY FROM _o)::BIGINT / 7)"
  | "days" => some "EXTRACT(DAY FROM _o)::BIGINT"
  | "hours" => some "TRUNC(EXTRACT(EPOCH FROM _o) / 3600)::BIGINT"
  | "minutes" => some "TRUNC(EXTRACT(EPOCH FROM _o) / 60)::BIGINT"
  | "seconds" => some "TRUNC(EXTRACT(EPOCH FROM _o))::BIGINT"
  | "milliseconds" => some "TRUNC(EXTRACT(EPOCH FROM _o) * 1000)::BIGINT"
  | "microseconds" => some "TRUNC(EXTRACT(EPOCH FROM _o) * 1000000)::BIGINT"
  | "nanoseconds" => some "TRUNC(EXTRACT(EPOCH FROM _o) * 1000000000)::BIGINT"
  | "monthsOfYear" => some "(EXTRACT(MONTH FROM _o)::BIGINT % 12)"
  | "minutesOfHour" => some "(EXTRACT(MINUTE FROM _o)::BIGINT % 60)"
  | "secondsOfMinute" => some "(FLOOR(EXTRACT(SECOND FROM _o))::BIGINT % 60)"
  | "millisecondsOfSecond" => some "(FLOOR(EXTRACT(MILLISECONDS FROM _o))::BIGINT % 1000)"
  | "microsecondsOfSecond" => some "(FLOOR(EXTRACT(MICROSECONDS FROM _o))::BIGINT % 1000000)"
  | "nanosecondsOfSecond" => some "((FLOOR(EXTRACT(MICROSECONDS FROM _o))::BIGINT % 1000000) * 1000)"
  | _ => none

private abbrev Fields := List (String × String)

private def temporalType : String → Option (String × String)
  | "date" => some ("DATE", "CURRENT_DATE")
  | "localdatetime" => some ("TIMESTAMP", "LOCALTIMESTAMP")
  | "datetime" => some ("TIMESTAMPTZ", "CURRENT_TIMESTAMP")
  | "localtime" => some ("TIME", "LOCALTIME")
  | "time" => some ("TIMETZ", "CURRENT_TIME")
  | "duration" => some ("INTERVAL", "")
  | _ => none

private def fieldOr (fields : Fields) (k ty default : String) : String :=
  (fields.lookup k).map (fun e => cast e ty) |>.getD default

private def extracted (base : Option String) (field ty default : String) : String :=
  base.map (fun b => s!"EXTRACT({field} FROM {b})::{ty}") |>.getD default

/-- Shared with the DuckDB and Trino renderers: see `NativeTemporal.dateFromFields`. -/
private def mapDate (fields : Fields) : Except String String :=
  let base := (fields.lookup "date" <|> fields.lookup "datetime").map (cast · "DATE")
  let components := fields.filter fun (k, _) => k != "date" && NativeTemporal.dateKeys.contains k
  NativeTemporal.dateFromFields .postgres (components.map fun (k, v) => (k, cast v "BIGINT")) base

private def mapSeconds (fields : Fields) : String :=
  let whole := fieldOr fields "second" "DOUBLE PRECISION" "0.0"
  let parts := [("millisecond", "1000.0"), ("microsecond", "1000000.0"), ("nanosecond", "1000000000.0")]
  whole ++ String.join (parts.filterMap fun (k, scale) =>
    (fields.lookup k).map fun s => s!" + {cast s "DOUBLE PRECISION"} / {scale}")

private def mapTime (fields : Fields) : String :=
  let base := (fields.lookup "time" <|> fields.lookup "datetime").map (cast · "TIME")
  let h := fieldOr fields "hour" "INT" (extracted base "HOUR" "INT" "0")
  let m := fieldOr fields "minute" "INT" (extracted base "MINUTE" "INT" "0")
  let parts := ["second", "millisecond", "microsecond", "nanosecond"]
  let sec := if parts.any (fun k => (fields.lookup k).isSome) then mapSeconds fields
    else extracted base "SECOND" "DOUBLE PRECISION" "0.0"
  s!"MAKE_TIME({h}, {m}, {sec})"

private def temporalMap (name : String) (fields : Fields) : Except String String :=
  let tz := fun d => fieldOr fields "timezone" "TEXT" d
  match name with
  | "date" => mapDate fields
  | "localtime" => pure (mapTime fields)
  | "time" => pure s!"(({mapTime fields})::TEXT || {tz "'+00:00'"})::TIMETZ"
  | "localdatetime" => do pure s!"({← mapDate fields} + {mapTime fields})"
  | "datetime" =>
    if let some s := fields.lookup "epochSeconds" then
      let ns := fieldOr fields "nanosecond" "DOUBLE PRECISION" "0"
      pure s!"TO_TIMESTAMP({cast s "DOUBLE PRECISION"} + {ns} / 1000000000.0)"
    else if let some ms := fields.lookup "epochMillis" then
      pure s!"TO_TIMESTAMP({cast ms "DOUBLE PRECISION"} / 1000.0)"
    else do
      let stamp := s!"({← mapDate fields} + {mapTime fields})"
      let zone := tz "'UTC'"
      pure s!"(SELECT CASE WHEN _tz ~ '^[+-][0-9]' THEN _stamp AT TIME ZONE _tz::INTERVAL ELSE _stamp AT TIME ZONE _tz END FROM (SELECT {stamp} AS _stamp, {zone} AS _tz OFFSET 0) AS _z)"
  | "duration" =>
    let get := fun k => fieldOr fields k "INT" "0"
    let months := s!"{get "months"} + {get "quarters"} * 3"
    pure s!"MAKE_INTERVAL(years => {get "years"}, months => {months}, weeks => {get "weeks"}, days => {get "days"}, hours => {get "hours"}, mins => {get "minutes"}, secs => {mapSeconds fields})"
  | _ => throw s!"unsupported temporal map constructor {name}"

private def temporalText (name a ty : String) : String :=
  let dateCases := match name with
    | "date" =>
      "WHEN _v::TEXT ~ '^[0-9]{4}$' THEN (_v::TEXT || '-01-01')::DATE " ++
      "WHEN _v::TEXT ~ '^[0-9]{4}-[0-9]{2}$' THEN (_v::TEXT || '-01')::DATE "
    | "time" =>
      "WHEN pg_typeof(_v)::TEXT IN ('time without time zone', 'timestamp without time zone') THEN (_v::TIME::TEXT || '+00:00')::TIMETZ "
    | _ => ""
  s!"(SELECT CASE WHEN _v IS NULL THEN NULL {dateCases}ELSE (_v::TEXT)::{ty} END FROM (SELECT {a} AS _v OFFSET 0) AS _t)"

private def temporalTruncate (unit a ty : String) (source : OutputType) : String :=
  let stamp := if source == .time || source == .timetz then "(DATE '2000-01-01' + _v::TIME)"
    else "_v::TIMESTAMP"
  let block := fun size =>
    s!"MAKE_DATE((EXTRACT(YEAR FROM {stamp})::INT / {size}) * {size}, 1, 1)::TIMESTAMP"
  let week := s!"MAKE_DATE(EXTRACT(ISOYEAR FROM {stamp})::INT, 1, 4)"
  let truncated := s!"CASE LOWER(_u::TEXT) WHEN 'millennium' THEN {block "1000"} WHEN 'century' THEN {block "100"} WHEN 'decade' THEN {block "10"} WHEN 'weekyear' THEN ({week} - (EXTRACT(ISODOW FROM {week})::INT - 1))::TIMESTAMP ELSE DATE_TRUNC(_u::TEXT, {stamp}) END"
  let result := if ty == "TIMETZ" then
      let zone := if source == .timetz then "SUBSTRING(_v::TEXT FROM '[+-].*$')" else "'+00:00'"
      s!"(({truncated})::TIME::TEXT || {zone})::TIMETZ"
    else cast truncated ty
  s!"(SELECT {result} FROM (SELECT {unit} AS _u, {a} AS _v OFFSET 0) AS _tr)"

private def durationBetween (op a b : String) : Except String String := do
  let time := fun v => s!"CASE WHEN pg_typeof({v})::TEXT = 'date' THEN TIME '00:00:00' ELSE {v}::TEXT::TIME END"
  let delta := s!"({time "_b"} - {time "_a"})"
  let age := "AGE(_b::TEXT::DATE, _a::TEXT::DATE)"
  let (temporal, full) ← match op with
    | "between" => pure (delta, "AGE(_b::TEXT::TIMESTAMP, _a::TEXT::TIMESTAMP)")
    | "indays" => pure ("INTERVAL '0'", "MAKE_INTERVAL(days => _b::TEXT::DATE - _a::TEXT::DATE)")
    | "inmonths" => pure ("INTERVAL '0'",
        s!"MAKE_INTERVAL(months => EXTRACT(YEAR FROM {age})::INT * 12 + EXTRACT(MONTH FROM {age})::INT)")
    | "inseconds" => pure (s!"MAKE_INTERVAL(secs => EXTRACT(EPOCH FROM {delta}))",
        "MAKE_INTERVAL(secs => EXTRACT(EPOCH FROM (_b::TEXT::TIMESTAMPTZ - _a::TEXT::TIMESTAMPTZ)))")
    | _ => throw s!"unsupported duration function {op}"
  let times := "('time without time zone', 'time with time zone')"
  pure s!"(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL WHEN pg_typeof(_a)::TEXT IN {times} OR pg_typeof(_b)::TEXT IN {times} THEN {temporal} ELSE {full} END FROM (SELECT {a} AS _a, {b} AS _b OFFSET 0) AS _d)"

private def renderTemporal (name : String) (args : List String) (types : List OutputType)
    (fields : Option Fields) :
    Except String String := do
  let parts := name.splitOn "."
  let family := parts[1]?.getD ""
  let method := parts[2]?.getD ""
  let some (ty, current) := temporalType family | throw s!"unsupported temporal function {name}"
  let double := fun s => cast s "DOUBLE PRECISION"
  match family, method, args with
  | _, "", [] => if current.isEmpty then throw s!"unsupported arity for {name}" else pure current
  | _, "", [a] =>
    if let some fs := fields then temporalMap family fs
    else if a == "NULL" then pure ("NULL::" ++ ty)
    else pure (temporalText family a ty)
  | "datetime", "fromepoch", [s] => pure (call "TO_TIMESTAMP" [double s])
  | "datetime", "fromepoch", [s, ns] =>
    pure s!"TO_TIMESTAMP({double s} + {double ns} / 1000000000.0)"
  | "datetime", "fromepochmillis", [ms] => pure s!"TO_TIMESTAMP({double ms} / 1000.0)"
  | "duration", op, [a, b] => durationBetween op a b
  | _, "truncate", [u, a] | _, "truncate", [u, a, _] =>
    pure (temporalTruncate u a ty (types[1]?.getD .nullLit))
  | _, "transaction", _ | _, "statement", _ | _, "realtime", _ =>
    let now := if method == "statement" then "STATEMENT_TIMESTAMP()"
      else if method == "realtime" then "CLOCK_TIMESTAMP()" else "CURRENT_TIMESTAMP"
    match args with
    | [] => pure (cast now ty)
    | [a] => pure s!"(CASE WHEN {a} IS NULL THEN NULL ELSE {cast now ty} END)"
    | _ => throw s!"unsupported arity for {name}"
  | _, _, _ => throw s!"unsupported temporal function or arity: {name}"

private def graphKind (value : String) : String :=
  s!"(CASE WHEN jsonb_typeof({value}) = 'object' AND {value} ? '$identity' THEN CASE " ++
  s!"WHEN {value} ? '$node' THEN 1 WHEN {value} ? '$relationship' THEN 2 WHEN {value} ? '$path' THEN 4 END END)"

private def graphProperties (value : String) : String :=
  s!"(CASE WHEN {graphKind value} IS NOT NULL THEN COALESCE({value} -> '$node' -> 'properties', {value} -> '$relationship' -> 'properties', {value}) ELSE {value} END)"

private def pathItems (segments key : String) : String :=
  s!"(SELECT COALESCE(jsonb_agg(v -> {literal key} ORDER BY n), '[]'::JSONB) FROM jsonb_array_elements({segments}) WITH ORDINALITY AS _items(v,n))"

/-- True when every value inside a `map(...)` or `jsonb_strip_nulls(map(...))` expression is a
plain scalar (no nested `jsonb` / `$identity` / `$temporal` / `$components` objects). -/
private partial def isPlainScalarJson (ty : Expr → OutputType) : Expr → Bool
  | .fn "jsonb_strip_nulls" [inner] => isPlainScalarJson ty inner
  | .fn "map" args =>
    let rec checkPairs : List Expr → Bool
      | [] => true
      | _ :: v :: rest => isPlainScalarJson ty v && checkPairs rest
      | _ => false
    checkPairs args
  | e =>
    match ty e with
    | .jsonb | .array .jsonb => false
    | _ => true

/-- When `__graph_public` wraps a direct `$node` or `$relationship` literal whose properties are
all plain scalars, drop `"$identity"` statically instead of emitting a recursive JSONB cleaner. -/
private def stripDirectGraphIdentity (ty : Expr → OutputType) : Expr → Option Expr
  | .fn "map" [.lit (.string tag), body, .lit (.string "$identity"), _] =>
    if (tag == "$node" || tag == "$relationship") && isPlainScalarJson ty body then
      some (.fn "map" [.lit (.string tag), body])
    else none
  | .caseWhen [(cond, inner)] (.lit .null) =>
    (stripDirectGraphIdentity ty inner).map fun clean => .caseWhen [(cond, clean)] (.lit .null)
  | _ => none

private def graphPublic (value : String) : String :=
  s!"(WITH RECURSIVE _parts(v,p) AS (SELECT {value}, ARRAY[]::TEXT[] UNION ALL " ++
  "SELECT child.v, a.p || child.k FROM _parts a CROSS JOIN LATERAL (" ++
  "SELECT key, value FROM jsonb_each(CASE WHEN jsonb_typeof(a.v) = 'object' THEN a.v ELSE '{}'::JSONB END) " ++
  "UNION ALL SELECT (ordinality - 1)::TEXT, value FROM jsonb_array_elements(CASE WHEN jsonb_typeof(a.v) = 'array' THEN a.v ELSE '[]'::JSONB END) WITH ORDINALITY" ++
  ") child(k,v)), _internal AS (SELECT p || key AS p, row_number() OVER () AS n FROM _parts " ++
  "CROSS JOIN (VALUES ('$identity'), ('$temporal'), ('$components')) AS fields(key) " ++
  s!"WHERE (key = '$identity' AND {graphKind "v"} IS NOT NULL) OR (key <> '$identity' AND {exactRank "v"} IS NOT NULL)), " ++
  "_clean(n,v) AS (SELECT 0::BIGINT, v FROM _parts WHERE cardinality(p) = 0 UNION ALL " ++
  "SELECT c.n + 1, c.v #- i.p FROM _clean c JOIN _internal i ON i.n = c.n + 1) " ++
  "SELECT v FROM _clean ORDER BY n DESC LIMIT 1)"

private def propertySql (obj key : String) (ty : OutputType) (keyName : Option String) : String :=
  let plain := s!"NULLIF({jsonBox obj ty} -> {cast key "TEXT"}, 'null'::JSONB)"
  if ty == .jsonb then
    let jsonKey := cast key "TEXT"
    let stored := s!"(_v -> '$components' -> {jsonKey})"
    let component := match keyName.bind exactComponent with
      | some sql => s!"COALESCE({stored}, to_jsonb({sql}))"
      | none => stored
    s!"(SELECT NULLIF(CASE WHEN {exactRank "_v"} IS NOT NULL THEN {component} ELSE " ++
      s!"{graphProperties "_v"} -> {jsonKey} END, 'null'::JSONB) FROM (SELECT {obj} AS _v OFFSET 0) AS _property)"
  else if !ty.isTemporal then plain else
    match keyName with
    | some k =>
      let component := if ty == .date then NativeTemporal.dateComponent .postgres k "_o" else temporalProperty k
      match component with
      | some sql => s!"(SELECT to_jsonb({sql}) FROM (SELECT {obj} AS _o OFFSET 0) AS _p)"
      | none => "NULL::JSONB"
    | none => "NULL::JSONB"

open CypherLean.Cypher.Temporal in
/-- Normalize Cypher's compact and ISO-week literals before PostgreSQL parses them. -/
private def temporalLiteral (name text : String) : Option String := do
  let family := (name.splitOn ".")[1]?.getD ""
  let (ty, _) ← temporalType family
  if name == "cypher_temporal.date" then return NativeTemporal.dateLiteral .postgres (← parseDateStr text)
  let normalized ← match name with
    | "cypher_temporal.localtime" => (parseLocalTimeStr text).map formatLocalTime
    | "cypher_temporal.time" => (parseTimeStr text).map formatTime
    | "cypher_temporal.localdatetime" => (parseLocalDateTimeStr text).map formatLocalDateTime
    | "cypher_temporal.datetime" =>
      (parseDateTimeStr text).map (fun dt => formatDateTime { dt with zone := none })
    | _ => none
  return cast (literal normalized) ty

private def runtimeFailure (code : String) (ty : OutputType) : String :=
  let message := literal ("CypherError:" ++ code)
  let fail := s!"({message} || SUBSTR(CLOCK_TIMESTAMP()::TEXT, 1, 0))::BIGINT"
  s!"(CASE WHEN ({fail}) IS NULL THEN NULL::{typeName ty} END)"

private def boxedInteger (value : String) : String :=
  "(jsonb_typeof(" ++ value ++ ") = 'number' AND (" ++ value ++ " #>> '{}') ~ '^-?[0-9]+$')"

private def canBeInteger (ty : OutputType) : Bool :=
  ty == .int64 || ty == .jsonb || ty == .nullLit

private def windowBound (value : String) (ty : OutputType) : String :=
  let valid := if canBeInteger ty then boxedInteger "v" else "FALSE"
  let integer := "(v #>> '{}')::BIGINT"
  s!"(SELECT CASE WHEN {valid} THEN CASE WHEN {integer} >= 0 THEN {integer} " ++
    s!"ELSE {runtimeFailure "NegativeIntegerArgument" .int64} END ELSE {runtimeFailure "InvalidArgumentType" .int64} END " ++
    s!"FROM (SELECT {jsonBox value ty} AS v OFFSET 0) AS _window)"

private def checkedConversion (value : String) (ty resultType : OutputType)
    (kinds : List String) (converted : String) (allowTemporal : Bool := false) : String :=
  let allowed := s!"jsonb_typeof(_v) IN ({comma (kinds.map literal)})"
  let allowed := if allowTemporal then s!"({allowed} OR {exactRank "_v"} IS NOT NULL)" else allowed
  s!"(SELECT CASE WHEN _v IS NULL OR _v = 'null'::JSONB THEN NULL WHEN {allowed} THEN {converted} " ++
    s!"ELSE {runtimeFailure "InvalidArgumentValue" resultType} END FROM (SELECT {jsonBox value ty} AS _v OFFSET 0) AS _converted)"

private def renderFunction (m : Mapping) (name : String) (args : List String)
    (types : List OutputType) : Except String String := do
  let ty := types.headD .nullLit
  let numFns := ["ceil", "floor", "sqrt", "exp", "sin", "cos", "tan", "cot",
    "asin", "acos", "atan", "degrees", "radians", "atan2", "power"]
  let double := fun s => cast s "DOUBLE PRECISION"
  let bigint := fun s => cast s "BIGINT"
  let int := fun s => cast s "INT"
  let asText := fun s => cast s "TEXT"
  if let some f := simpleFunction name then return call f args
  if numFns.contains name then return call name.toUpper (args.map double)
  match name, args with
  | "__pg_param", idx :: _ => pure s!"${idx}"
  | "__pg_like", [a, b] => pure s!"({a} LIKE {b})"
  | "__pg_ilike", [a, b] => pure s!"({a} ILIKE {b})"
  | "__pg_concat", [a, b] => pure s!"({a} || {b})"
  | "__pg_jsonb_text", [a, b] => pure s!"({a} ->> {b})"
  | "__pg_jsonb_get", [a, b] => pure s!"({a} -> {b})"
  | "__pg_regex", [a, b] => pure s!"({a} ~ {b})"
  | "__pg_iregex", [a, b] => pure s!"({a} ~* {b})"
  | "jsonb_build_object", xs => pure (call "JSONB_BUILD_OBJECT" xs)
  | "jsonb_typeof", [a] => pure (call "JSONB_TYPEOF" [a])
  | "split_part", [a, b, c] => pure (call "SPLIT_PART" [a, b, c])
  | "array_position", [a, b] => pure (call "ARRAY_POSITION" [a, b])
  | "cardinality", [a] => pure (call "CARDINALITY" [a])
  | "bool_or", [a] => pure (call "BOOL_OR" [a])
  | "array_agg", [a] => pure (call "ARRAY_AGG" [a])
  | "jsonb_agg", [a] => pure (call "JSONB_AGG" [a])
  | "string_agg", [a, b] => pure (call "STRING_AGG" [a, b])
  | "now", [] | "current_timestamp", [] => pure "NOW()"
  | "current_date", [] => pure "CURRENT_DATE"
  | "date_trunc", [u, a] => pure (call "DATE_TRUNC" [u, a])
  | "extract", [f, a] => pure (bigint s!"EXTRACT({f.replace "'" ""} FROM {a})")
  | "pi", [] => pure "PI()"
  | "e", [] => pure "EXP(1::DOUBLE PRECISION)"
  | "rand", [] => pure "RANDOM()"
  | "log", [a] => pure (call "LN" [double a])
  | "log10", [a] => pure (double (call "LOG" [cast a "NUMERIC"]))
  | "pow", [a,b] => pure (call "POWER" [double a, double b])
  | "round", [a] => pure (call "ROUND" [double a])
  | "round", [a,b] => pure (double (call "ROUND" [cast a "NUMERIC", int b]))
  | "sign", [a] => pure (bigint (call "SIGN" [a]))
  | "negate", [a] => pure ("(-" ++ paren a ++ ")")
  | "haversin", [a] => pure s!"((1 - COS({double a})) / 2)"
  | "isnan", [a] => pure (binary "=" (double a) "'NaN'::DOUBLE PRECISION")
  | "cypher_xor", [a,b] => pure (binary "<>" a b)
  | "regex_match", [a,b] | "regexp_full_match", [a,b] =>
    pure s!"({a} ~ ('^(?:' || {b} || ')$'))"
  | "left", [a,b] | "right", [a,b] => pure (call name.toUpper [a, int b])
  | "substring", [a,b] => pure (call "SUBSTRING" [a, int s!"GREATEST(0, {b}) + 1"])
  | "substring", [a,b,c] =>
    pure (call "SUBSTRING" [a, int s!"GREATEST(0, {b}) + 1", int s!"GREATEST(0, {c})"])
  | "cypher_convert.tostring", [a] =>
    if ty == .date then return NativeTemporal.formatDate .postgres a
    let text := "COALESCE(_v ->> '$date', _v ->> '$time', _v ->> '$localtime', " ++
      "_v ->> '$datetime', _v ->> '$localdatetime', _v ->> '$duration', _v #>> '{}')"
    pure (checkedConversion a ty .text ["string", "number", "boolean"] text true)
  | "cypher_convert.toboolean", [a] =>
    let result := "(SELECT CASE WHEN v IN ('true', 'false') THEN v::BOOLEAN END FROM (SELECT LOWER(BTRIM(_v #>> '{}')) AS v OFFSET 0) AS _conv)"
    pure (checkedConversion a ty .boolean ["boolean", "string"] result)
  | "cypher_convert.tofloat", [a] =>
    let result := "(SELECT CASE WHEN v ~ '^[+-]?([0-9]+([.][0-9]*)?|[.][0-9]+)([eE][+-]?[0-9]+)?$' THEN v::DOUBLE PRECISION END FROM (SELECT BTRIM(_v #>> '{}') AS v OFFSET 0) AS _conv)"
    pure (checkedConversion a ty .double ["number", "string"] result)
  | "cypher_convert.tointeger", [a] =>
    let result := "(SELECT CASE WHEN n BETWEEN -9223372036854775808 AND 9223372036854775807 THEN n::BIGINT END FROM (SELECT CASE WHEN v ~ '^[+-]?([0-9]+([.][0-9]*)?|[.][0-9]+)([eE][+-]?[0-9]+)?$' THEN TRUNC(v::NUMERIC) END AS n FROM (SELECT BTRIM(_v #>> '{}') AS v OFFSET 0) AS _text OFFSET 0) AS _conv)"
    pure (checkedConversion a ty .int64 ["number", "string"] result)
  | "cypher_range", [_, _] | "cypher_range", [_, _, _] =>
    let aliases := args.zipIdx |>.map fun (_, i) => s!"a{i}"
    let inputs := (args.zipWith jsonBox types).zipWith (fun sql alias => s!"{sql} AS {alias}") aliases
    let integer := fun x => "(" ++ x ++ " #>> '{}')::BIGINT"
    let ints := aliases.map integer
    let nonzero := if args.length == 3 then
        s!"WHEN {integer "a2"} = 0 THEN {runtimeFailure "NumberOutOfRange" (.array .int64)} "
      else ""
    let valid := if types.all canBeInteger then String.intercalate " AND " (aliases.map boxedInteger)
      else "FALSE"
    let nulls := String.intercalate " OR " (aliases.map (· ++ " IS NULL"))
    pure (s!"(SELECT CASE WHEN {nulls} THEN NULL WHEN {valid} THEN CASE {nonzero}" ++
      s!"WHEN TRUE THEN ARRAY(SELECT v FROM {call "generate_series" ints} AS _g(v)) END " ++
      s!"ELSE {runtimeFailure "InvalidArgumentType" (.array .int64)} END FROM (SELECT {comma inputs} OFFSET 0) AS _range)")
  | "__percentile_disc", [values, p] | "__percentile_cont", [values, p] =>
    let fn := if name == "__percentile_disc" then "PERCENTILE_DISC" else "PERCENTILE_CONT"
    pure s!"(SELECT {fn}({double p}) WITHIN GROUP (ORDER BY v) FROM UNNEST({values}) AS _values(v))"
  | "reverse", [a] =>
    if arrayInput ty then
      pure s!"(SELECT CASE WHEN _a IS NULL THEN NULL ELSE ARRAY(SELECT v FROM UNNEST(_a) WITH ORDINALITY AS _u(v, i) ORDER BY i DESC) END FROM (SELECT {a} AS _a OFFSET 0) AS _r)"
    else if ty == .jsonb then
      pure (s!"(SELECT CASE jsonb_typeof(v) WHEN 'array' THEN " ++
        "(SELECT COALESCE(jsonb_agg(x ORDER BY i DESC), '[]'::JSONB) " ++
        "FROM jsonb_array_elements(v) WITH ORDINALITY AS _items(x,i)) " ++
        "WHEN 'string' THEN to_jsonb(REVERSE(v #>> '{}')) END " ++
        s!"FROM (SELECT {a} AS v OFFSET 0) AS _reverse)")
    else pure (call "REVERSE" [a])
  | "head", [a] =>
    if ty == .jsonb then pure s!"NULLIF(({a}) -> 0, 'null'::JSONB)"
    else if ty == .nullLit then pure "NULL"
    else pure s!"({a})[1]"
  | "last", [a] =>
    if ty == .jsonb then pure s!"NULLIF(({a}) -> -1, 'null'::JSONB)"
    else if ty == .nullLit then pure "NULL"
    else pure s!"({a})[CARDINALITY({a})]"
  | "tail", [a] =>
    if ty == .jsonb then pure s!"(({a}) - 0)"
    else if ty == .nullLit then pure "NULL"
    else pure s!"({a})[2:CARDINALITY({a})]"
  | "isempty", [a] =>
    let size := if arrayInput ty then call "CARDINALITY" [a] else if ty == .jsonb then
      s!"(SELECT CASE jsonb_typeof(_v) WHEN 'array' THEN jsonb_array_length(_v) WHEN 'object' THEN (SELECT COUNT(*) FROM jsonb_object_keys(_v)) END FROM (SELECT {a} AS _v OFFSET 0) AS _e)"
      else call "CHAR_LENGTH" [asText a]
    pure (binary "=" size "0")
  | "cypher_coalesce", _ =>
    let common : Option OutputType := types.foldlM OutputType.merge .nullLit
    let args := if common.isNone then args.zipWith jsonBox types else args
    pure (call "COALESCE" args)
  | "map", _ =>
    pure (call "jsonb_build_object" (args.zip types |>.map fun (a, t) =>
      if t == .text then asText a else a))
  | "jsonb_strip_nulls", [a] => pure (call "jsonb_strip_nulls" [a])
  | "cypher_subscript", [a,b] =>
    let index := "(_i #>> '{}')::INT"
    let inputType := types[1]?.getD .nullLit
    let valid := if canBeInteger inputType then boxedInteger "_i" else "FALSE"
    if let .array item := ty then
      pure (s!"(SELECT CASE WHEN _i IS NULL THEN NULL WHEN {valid} THEN " ++
        s!"CASE WHEN {index} < 0 THEN _a[CARDINALITY(_a) + {index} + 1] ELSE _a[{index} + 1] END " ++
        s!"ELSE {runtimeFailure "InvalidArgumentType" item} END FROM (SELECT {a} AS _a, {jsonBox b inputType} AS _i OFFSET 0) AS _sub)")
    else
      let badIndex := runtimeFailure "InvalidArgumentType" .jsonb
      let badMapKey := runtimeFailure "MapElementAccessByNonString" .jsonb
      pure (s!"(SELECT CASE WHEN _a IS NULL OR _i IS NULL THEN NULL ELSE CASE jsonb_typeof(_a) " ++
        s!"WHEN 'array' THEN CASE WHEN {valid} THEN NULLIF(_a -> {index}, 'null'::JSONB) ELSE {badIndex} END " ++
        s!"WHEN 'object' THEN CASE WHEN jsonb_typeof(_i) = 'string' THEN NULLIF({graphProperties "_a"} -> (_i #>> '\{}'), 'null'::JSONB) " ++
        s!"ELSE {badMapKey} END ELSE {badIndex} END END FROM " ++
        s!"(SELECT {jsonBox a ty} AS _a, {jsonBox b inputType} AS _i OFFSET 0) AS _sub)")
  | "cypher_slice", [a,b,c] =>
    if arrayInput ty then
      pure s!"(SELECT CASE WHEN _s IS NULL OR _e IS NULL THEN NULL ELSE _a[GREATEST(1, CASE WHEN _s < 0 THEN CARDINALITY(_a) + _s + 1 ELSE _s + 1 END):LEAST(CARDINALITY(_a), CASE WHEN _e < 0 THEN CARDINALITY(_a) + _e ELSE _e END)] END FROM (SELECT {a} AS _a, {bigint b} AS _s, {bigint c} AS _e OFFSET 0) AS _sl)"
    else
      pure s!"(SELECT CASE WHEN _a IS NULL OR _s IS NULL OR _e IS NULL THEN NULL ELSE COALESCE((SELECT jsonb_agg(v ORDER BY i) FROM jsonb_array_elements(_a) WITH ORDINALITY AS _v(v, i) WHERE i >= CASE WHEN _s < 0 THEN jsonb_array_length(_a) + _s + 1 ELSE _s + 1 END AND i <= CASE WHEN _e < 0 THEN jsonb_array_length(_a) + _e ELSE _e END), '[]'::JSONB) END FROM (SELECT {jsonBox a ty} AS _a, {bigint b} AS _s, {bigint c} AS _e OFFSET 0) AS _sl)"
  | _, _ =>
    let some d := m.functions.find? (fun d => d.name.toLower == name && d.argTypes.length == args.length)
      | throw s!"unsupported SQL function {name}"
    pure (call (qualified d.sqlName) args)

private def compareArrays (op : CypherLean.CmpOp) (a b : String) : String :=
  let source := s!"FROM (SELECT {a} AS _a, {b} AS _b OFFSET 0) AS _p"
  let indices := "generate_series(1, LEAST(CARDINALITY(_a), CARDINALITY(_b))) AS _g(i)"
  let missing := "_a[i] IS NULL OR _b[i] IS NULL"
  if op == .eq || op == .ne then
    let eq := s!"(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL WHEN CARDINALITY(_a) <> CARDINALITY(_b) THEN FALSE WHEN EXISTS (SELECT 1 FROM {indices} WHERE _a[i] <> _b[i]) THEN FALSE WHEN EXISTS (SELECT 1 FROM {indices} WHERE {missing}) THEN NULL ELSE TRUE END {source})"
    if op == .ne then "(NOT " ++ eq ++ ")" else eq
  else
    let sym := cmpToken op
    s!"(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL WHEN _diff.i IS NOT NULL THEN _a[_diff.i] {sym} _b[_diff.i] ELSE CARDINALITY(_a) {sym} CARDINALITY(_b) END {source} LEFT JOIN LATERAL (SELECT i FROM {indices} WHERE {missing} OR _a[i] <> _b[i] ORDER BY i LIMIT 1) AS _diff ON TRUE)"

private def jsonNaN (value : String) : String :=
  s!"({value} = jsonb_build_object('$float', 'NaN'))"

private def jsonEquality (a b : String) : String :=
  s!"(WITH RECURSIVE _pairs(l,r) AS (SELECT {a}, {b} UNION ALL " ++
  "SELECT x.v, y.v FROM _pairs p CROSS JOIN LATERAL (" ++
    "SELECT key, value AS v FROM jsonb_each(CASE WHEN jsonb_typeof(p.l) = 'object' THEN p.l ELSE '{}'::JSONB END) " ++
    "UNION ALL SELECT ordinality::TEXT, value FROM jsonb_array_elements(CASE WHEN jsonb_typeof(p.l) = 'array' THEN p.l ELSE '[]'::JSONB END) WITH ORDINALITY" ++
  ") x JOIN LATERAL (" ++
    "SELECT key, value AS v FROM jsonb_each(CASE WHEN jsonb_typeof(p.r) = 'object' THEN p.r ELSE '{}'::JSONB END) " ++
    "UNION ALL SELECT ordinality::TEXT, value FROM jsonb_array_elements(CASE WHEN jsonb_typeof(p.r) = 'array' THEN p.r ELSE '[]'::JSONB END) WITH ORDINALITY" ++
  s!") y ON y.key = x.key WHERE jsonb_typeof(p.l) = jsonb_typeof(p.r) AND {graphKind "p.l"} IS NULL AND {graphKind "p.r"} IS NULL AND NOT (p.l ? '$temporal' OR p.r ? '$temporal')) " ++
  "SELECT CASE WHEN BOOL_OR(CASE " ++
    "WHEN l IS NULL OR r IS NULL OR l = 'null'::JSONB OR r = 'null'::JSONB THEN FALSE " ++
    s!"WHEN {jsonNaN "l"} OR {jsonNaN "r"} THEN TRUE " ++
    "WHEN jsonb_typeof(l) <> jsonb_typeof(r) THEN TRUE " ++
    s!"WHEN {graphKind "l"} IS NOT NULL OR {graphKind "r"} IS NOT NULL THEN {graphKind "l"} IS DISTINCT FROM {graphKind "r"} OR (l -> '$identity') IS DISTINCT FROM (r -> '$identity') " ++
    s!"WHEN l ? '$temporal' OR r ? '$temporal' THEN CASE WHEN {exactRank "l"} IS DISTINCT FROM {exactRank "r"} THEN TRUE " ++
    s!"WHEN {exactRank "l"} = 13 THEN {exactInstant "l"} <> {exactInstant "r"} ELSE (l -> '$temporal') <> (r -> '$temporal') END " ++
    "WHEN jsonb_typeof(l) = 'array' THEN jsonb_array_length(l) <> jsonb_array_length(r) " ++
    "WHEN jsonb_typeof(l) = 'object' THEN ARRAY(SELECT key FROM jsonb_object_keys(l) AS k(key) ORDER BY key) <> ARRAY(SELECT key FROM jsonb_object_keys(r) AS k(key) ORDER BY key) " ++
    "ELSE l <> r END) THEN FALSE " ++
    "WHEN BOOL_OR(l IS NULL OR r IS NULL OR l = 'null'::JSONB OR r = 'null'::JSONB) THEN NULL ELSE TRUE END FROM _pairs)"

private def jsonComparison (op : CypherLean.CmpOp) (a b : String) : String :=
  let bothArrays := "jsonb_typeof(p.l) = 'array' AND jsonb_typeof(p.r) = 'array'"
  let leftLength := "jsonb_array_length(p.l)"
  let rightLength := "jsonb_array_length(p.r)"
  let common := s!"LEAST({leftLength}, {rightLength})"
  -- Array indices form the lexicographic path. A differing length is a
  -- decision after the common prefix, even when one side ends immediately.
  s!"(WITH RECURSIVE _pairs(l,r,path,shorter) AS (SELECT {a}, {b}, ARRAY[]::INT[], NULL::INT UNION ALL " ++
  s!"SELECT p.l -> i, p.r -> i, p.path || i, CASE WHEN i = {common} THEN SIGN({leftLength} - {rightLength})::INT END " ++
  s!"FROM _pairs p CROSS JOIN LATERAL generate_series(0, CASE WHEN {bothArrays} THEN " ++
  s!"{common} - CASE WHEN {leftLength} = {rightLength} THEN 1 ELSE 0 END ELSE -1 END) AS _g(i)) " ++
  s!"SELECT CASE WHEN {jsonNaN "root.l"} OR {jsonNaN "root.r"} THEN " ++
  s!"CASE WHEN ({jsonNaN "root.l"} OR jsonb_typeof(root.l) = 'number') AND " ++
  s!"({jsonNaN "root.r"} OR jsonb_typeof(root.r) = 'number') THEN FALSE END " ++
  "ELSE (CASE WHEN d.path IS NULL THEN 0 ELSE d.cmp END) " ++ cmpToken op ++ " 0 END " ++
  "FROM _pairs root LEFT JOIN LATERAL (" ++
    "SELECT path, CASE WHEN shorter IS NOT NULL THEN shorter " ++
    s!"WHEN {exactRank "l"} = {exactRank "r"} AND {exactRank "l"} BETWEEN 9 AND 13 THEN " ++
    s!"CASE WHEN {exactInstant "l"} < {exactInstant "r"} THEN -1 WHEN {exactInstant "l"} > {exactInstant "r"} THEN 1 ELSE 0 END " ++
    "WHEN jsonb_typeof(l) <> jsonb_typeof(r) OR jsonb_typeof(l) NOT IN ('string', 'number', 'boolean') " ++
      "OR l IS NULL OR r IS NULL THEN NULL " ++
    "WHEN jsonb_typeof(l) = 'string' THEN CASE WHEN (l #>> '{}') COLLATE \"C\" < (r #>> '{}') THEN -1 ELSE 1 END " ++
    "WHEN l < r THEN -1 ELSE 1 END AS cmp FROM _pairs " ++
    "WHERE shorter IS NOT NULL OR (NOT (jsonb_typeof(l) = 'array' AND jsonb_typeof(r) = 'array') " ++
      "AND (l IS DISTINCT FROM r OR jsonb_typeof(l) NOT IN ('string', 'number', 'boolean') OR l IS NULL)) " ++
      "OR l IS NULL OR r IS NULL ORDER BY path LIMIT 1) d ON TRUE WHERE CARDINALITY(root.path) = 0)"

private def jsonMembership (value values : String) : String :=
  let equal := jsonEquality "_input.x" "_element.v"
  "(SELECT CASE WHEN _input.xs IS NULL OR _input.xs = 'null'::JSONB THEN NULL " ++
    "ELSE (SELECT CASE WHEN BOOL_OR(_eq.match) THEN TRUE " ++
      "WHEN BOOL_OR(_eq.match IS NULL) THEN NULL ELSE FALSE END " ++
      "FROM jsonb_array_elements(_input.xs) AS _element(v) " ++
      s!"CROSS JOIN LATERAL (SELECT {equal} AS match OFFSET 0) AS _eq) END " ++
    s!"FROM (SELECT {value} AS x, {values} AS xs OFFSET 0) AS _input)"

/-- Turn a JSON value into lexicographic sort tokens. Each compound value has
an end token so that a prefix sorts before a longer value with that prefix.
Maps compare their sorted keys before comparing any values. -/
private def jsonOrderKey (input : String) : String :=
  s!"(WITH RECURSIVE _tree(v, path, ends) AS (SELECT {input}, ARRAY[]::INT[], FALSE UNION ALL " ++
  "SELECT child.v, parent.path || child.path, child.ends FROM _tree parent CROSS JOIN LATERAL (" ++
    "SELECT value, ARRAY[0, ordinality::INT], FALSE " ++
      "FROM jsonb_array_elements(CASE WHEN jsonb_typeof(parent.v) = 'array' THEN parent.v ELSE '[]'::JSONB END) WITH ORDINALITY " ++
    "UNION ALL SELECT CASE WHEN part = 0 THEN to_jsonb(key) ELSE value END, " ++
      "ARRAY[part, row_number::INT], FALSE FROM (" ++
        "SELECT key, value, ROW_NUMBER() OVER (ORDER BY key COLLATE \"C\") " ++
        s!"FROM jsonb_each(CASE WHEN jsonb_typeof(parent.v) = 'object' AND {graphKind "parent.v"} IS NULL AND NOT (parent.v ? '$temporal') THEN parent.v ELSE '\{}'::JSONB END)" ++
      ") AS _entries CROSS JOIN (VALUES (0), (1)) AS _parts(part) " ++
    "UNION ALL SELECT NULL::JSONB, ARRAY[0, 2147483647], TRUE " ++
      "WHERE jsonb_typeof(parent.v) IN ('array', 'object')" ++
  ") AS child(v, path, ends)) " ++
  "SELECT CASE WHEN BOOL_OR(CARDINALITY(path) = 0 AND (v IS NULL OR v = 'null'::JSONB)) THEN NULL " ++
  "ELSE ARRAY_AGG(ROW(" ++
    s!"CASE WHEN ends THEN -1 ELSE COALESCE({graphKind "v"}, {exactRank "v"}, CASE WHEN v ->> '$float' = 'NaN' THEN 7 END, CASE jsonb_typeof(v) WHEN 'object' THEN 0 WHEN 'array' THEN 3 " ++
      "WHEN 'string' THEN 5 WHEN 'boolean' THEN 6 WHEN 'number' THEN 7 ELSE 14 END) END, " ++
    s!"CASE WHEN v ? '$temporal' THEN {exactInstant "v"} || ARRAY[(v -> '$temporal' ->> 3)::NUMERIC] " ++
    s!"|| CASE WHEN {exactRank "v"} = 8 THEN ARRAY[(v -> '$temporal' ->> 4)::NUMERIC] ELSE ARRAY[]::NUMERIC[] END " ++
      "WHEN v ->> '$float' = 'NaN' THEN ARRAY['NaN'::NUMERIC] " ++
      "WHEN jsonb_typeof(v) = 'number' THEN ARRAY[(v #>> '{}')::NUMERIC] " ++
      "WHEN jsonb_typeof(v) = 'boolean' THEN ARRAY[(v = 'true'::JSONB)::INT::NUMERIC] END, " ++
    s!"CASE WHEN {graphKind "v"} IS NOT NULL THEN convert_to((v -> '$identity')::TEXT, 'UTF8') " ++
    "WHEN v ? '$temporal' THEN convert_to(v -> '$temporal' ->> 4, 'UTF8') " ++
    "WHEN jsonb_typeof(v) = 'string' THEN convert_to(v #>> '{}', 'UTF8') END) ORDER BY path) END FROM _tree)"

private structure Trail where
  edgeTable : String
  near : List String
  far : List String
  edgeId : List String
  targetTable : String
  targetKey : List String
  targetCols : List String
  minDepth : Nat

private def equalColumns (a : String) (xs : List String) (b : String) (ys : List String) :
    List String :=
  xs.zipWith (fun x y => s!"{column a x} = {column b y}") ys

private def anchorConditions (keys : List String) (filters : List (Nat × String)) : List String :=
  (if keys.isEmpty then ["FALSE"] else keys.map (fun k => s!"({k}) IS NOT NULL")) ++
  filters.filterMap (fun (i, rhs) => keys[i]?.map fun k => s!"({k}) = ({rhs})")

/-- `history` keeps the visited-relationship array that stops a trail from reusing
a relationship. Over a table declared `acyclic` no trail can revisit one, so the
plain recursion computes the same rows and terminates
(`Sql.recTrailStep_eq_noHist_of_acyclic`, `Sql.recTrailStepNoHist_long_nil`). -/
private def recTrail (t : Trail) (anchor : String) (magicKeys : List String)
    (prior : List (List String)) (filters : List (Nat × String)) (history : Bool := true) : String :=
  let cols := magicKeys ++ t.targetCols.map ("t." ++ ·)
  let edge := ident "_e"
  let target := ident "_t"
  let recursive := ident "_r"
  let visited := column recursive "_visited"
  let eid := "to_jsonb(ARRAY[" ++ comma (t.edgeId.map (fun c => cast (column edge c) "TEXT")) ++ "])::TEXT"
  let project := magicKeys.map (column recursive) ++ t.targetCols.map (column target)
  let near := conjunction (equalColumns recursive (t.targetKey.map ("t." ++ ·)) edge t.near)
  let far := conjunction (equalColumns edge t.far target t.targetKey)
  let keyConditions := filters.flatMap fun (i, v) =>
    [t.near[i]?.map (fun c => s!"{column edge c} = ({v})"),
     t.targetKey[i]?.map (fun c => s!"{column target c} = ({v})")].filterMap id
  let exclusions := prior.filterMap fun ids =>
    let eqs := t.edgeId.zipWith (fun c v => s!"{column edge c} = ({v})") ids
    if eqs.isEmpty then none else some s!"NOT ({conjunction eqs})"
  let conditions := (if history then [s!"NOT (({eid}) = ANY({visited}))"] else []) ++
    keyConditions ++ exclusions
  let condition := if conditions.isEmpty then "TRUE" else conjunction conditions
  let visitedCol := if history then "\"_visited\", " else ""
  let visitedNext := if history then s!"{visited} || ({eid}), " else ""
  s!"WITH RECURSIVE \"__rec\" (\"_depth\", {visitedCol}{comma (cols.map ident)}) AS (\n" ++
    s!"  {anchor}\n  UNION ALL\n" ++
    s!"  SELECT {column recursive "_depth"} + 1, {visitedNext}{comma project}\n" ++
    s!"  FROM \"__rec\" AS {recursive}\n" ++
    s!"  INNER JOIN {ident t.edgeTable} AS {edge} ON {near}\n" ++
    s!"  INNER JOIN {ident t.targetTable} AS {target} ON {far}\n" ++
    s!"  WHERE {condition}\n)\n" ++
    s!"SELECT {comma (cols.map ident)} FROM \"__rec\" WHERE \"_depth\" >= {t.minDepth}"

/-- Late-materialized recursive trail (`Sql.recTrailStep_eq_lateMat`): carries only
key columns through `WITH RECURSIVE` (no `targetTable` join on intermediate hops)
and joins `targetTable` once outside for `_depth >= minDepth`. -/
private def recTrailLateMat (t : Trail) (anchor : String) (magicKeys : List String)
    (prior : List (List String)) (filters : List (Nat × String)) (history : Bool := true) : String :=
  let keyCols := t.targetKey.map ("t." ++ ·)
  let cteCols := magicKeys ++ keyCols
  let edge := ident "_e"
  let target := ident "_t"
  let recursive := ident "_r"
  let visited := column recursive "_visited"
  let eid := "to_jsonb(ARRAY[" ++ comma (t.edgeId.map (fun c => cast (column edge c) "TEXT")) ++ "])::TEXT"
  let project := magicKeys.map (column recursive) ++ t.far.map (column edge)
  let near := conjunction (equalColumns recursive keyCols edge t.near)
  let keyConditions := filters.filterMap fun (i, v) =>
    t.near[i]?.map fun c => s!"{column edge c} = ({v})"
  let exclusions := prior.filterMap fun ids =>
    let eqs := t.edgeId.zipWith (fun c v => s!"{column edge c} = ({v})") ids
    if eqs.isEmpty then none else some s!"NOT ({conjunction eqs})"
  let conditions := (if history then [s!"NOT (({eid}) = ANY({visited}))"] else []) ++
    keyConditions ++ exclusions
  let condition := if conditions.isEmpty then "TRUE" else conjunction conditions
  let visitedCol := if history then "\"_visited\", " else ""
  let visitedNext := if history then s!"{visited} || ({eid}), " else ""
  let outSelect :=
    if t.targetCols == t.targetKey && t.minDepth >= 1 then
      s!"SELECT {comma (cteCols.map ident)} FROM \"__rec\" WHERE \"_depth\" >= {t.minDepth}"
    else
      let outCols := magicKeys.map (column recursive) ++
        t.targetCols.map fun c => s!"{column target c} AS {ident ("t." ++ c)}"
      let on := conjunction (equalColumns recursive keyCols target t.targetKey)
      s!"SELECT {comma outCols} FROM \"__rec\" AS {recursive} INNER JOIN {ident t.targetTable} AS {target} ON {on} WHERE {column recursive "_depth"} >= {t.minDepth}"
  s!"WITH RECURSIVE \"__rec\" (\"_depth\", {visitedCol}{comma (cteCols.map ident)}) AS (\n" ++
    s!"  {anchor}\n  UNION ALL\n" ++
    s!"  SELECT {column recursive "_depth"} + 1, {visitedNext}{comma project}\n" ++
    s!"  FROM \"__rec\" AS {recursive}\n" ++
    s!"  INNER JOIN {ident t.edgeTable} AS {edge} ON {near}\n" ++
    s!"  WHERE {condition}\n)\n" ++
    outSelect

/-- Distinct keys reachable from `keys` in one or more steps. `UNION` removes
repeated keys, so the recursion ends once no new key is reached. When `edgeOnly`
is true (`Sql.evalReach_eq_edgeOnly`), `targetTable` is not joined at all. -/
private def reach (et : String) (near far : List String) (tt : String) (tk : List String)
    (keys : List String) (edgeOnly : Bool := false) : String :=
  let edge := ident "_e"
  let target := ident "_t"
  let recursive := ident "_r"
  let cols := comma (tk.map fun c => ident ("t." ++ c))
  let start := conjunction (near.zipWith (fun c k => s!"{column edge c} = ({k})") keys)
  let step := conjunction (equalColumns recursive (tk.map ("t." ++ ·)) edge near)
  if edgeOnly then
    let project := comma (far.map (column edge))
    s!"WITH RECURSIVE \"__reach\" ({cols}) AS (\n" ++
      s!"  SELECT {project}\n  FROM {ident et} AS {edge}\n  WHERE {start}\n  UNION\n" ++
      s!"  SELECT {project}\n  FROM \"__reach\" AS {recursive}\n" ++
      s!"  INNER JOIN {ident et} AS {edge} ON {step}\n)\n" ++
      s!"SELECT {cols} FROM \"__reach\""
  else
    let project := comma (tk.map (column target))
    let farEq := conjunction (equalColumns edge far target tk)
    s!"WITH RECURSIVE \"__reach\" ({cols}) AS (\n" ++
      s!"  SELECT {project}\n  FROM {ident et} AS {edge}\n" ++
      s!"  INNER JOIN {ident tt} AS {target} ON {farEq}\n  WHERE {start}\n  UNION\n" ++
      s!"  SELECT {project}\n  FROM \"__reach\" AS {recursive}\n" ++
      s!"  INNER JOIN {ident et} AS {edge} ON {step}\n" ++
      s!"  INNER JOIN {ident tt} AS {target} ON {farEq}\n)\n" ++
      s!"SELECT {cols} FROM \"__reach\""

/-- Keyed minimum-depth reachability in PostgreSQL: computes shortest-path hop counts
(`"_depth" >= 1`) for every target key reachable from `keys`, using a visited-node
array to guarantee cycle safety and `GROUP BY ... MIN("_depth")` to select the minimum. -/
private def minDepthReach (et : String) (near far : List String) (tt : String) (tk : List String)
    (keys : List String) (edgeOnly : Bool := false) : String :=
  let edge := ident "_e"
  let target := ident "_t"
  let recursive := ident "_r"
  let cols := comma (tk.map fun c => ident ("t." ++ c))
  let startConds := (if keys.isEmpty then ["FALSE"] else keys.map (fun k => s!"({k}) IS NOT NULL")) ++
    near.zipWith (fun c k => s!"{column edge c} = ({k})") keys
  let start := conjunction startConds
  let step := conjunction (equalColumns recursive (tk.map ("t." ++ ·)) edge near)
  let visited := column recursive "_visited"
  if edgeOnly then
    let projCols := far.map (column edge)
    let project := comma projCols
    let nodeKey := "to_jsonb(ARRAY[" ++ comma (projCols.map (fun c => cast c "TEXT")) ++ "])::TEXT"
    s!"WITH RECURSIVE \"__sp\" (\"_depth\", \"_visited\", {cols}) AS (\n" ++
      s!"  SELECT 1::BIGINT, ARRAY[{nodeKey}], {project}\n  FROM {ident et} AS {edge}\n  WHERE {start}\n  UNION ALL\n" ++
      s!"  SELECT {column recursive "_depth"} + 1, {visited} || ({nodeKey}), {project}\n" ++
      s!"  FROM \"__sp\" AS {recursive}\n" ++
      s!"  INNER JOIN {ident et} AS {edge} ON {step}\n" ++
      s!"  WHERE NOT (({nodeKey}) = ANY({visited}))\n)\n" ++
      s!"SELECT {cols}, MIN(\"_depth\") AS \"_depth\" FROM \"__sp\" GROUP BY {cols}"
  else
    let projCols := tk.map (column target)
    let project := comma projCols
    let farEq := conjunction (equalColumns edge far target tk)
    let nodeKey := "to_jsonb(ARRAY[" ++ comma (projCols.map (fun c => cast c "TEXT")) ++ "])::TEXT"
    s!"WITH RECURSIVE \"__sp\" (\"_depth\", \"_visited\", {cols}) AS (\n" ++
      s!"  SELECT 1::BIGINT, ARRAY[{nodeKey}], {project}\n  FROM {ident et} AS {edge}\n" ++
      s!"  INNER JOIN {ident tt} AS {target} ON {farEq}\n  WHERE {start}\n  UNION ALL\n" ++
      s!"  SELECT {column recursive "_depth"} + 1, {visited} || ({nodeKey}), {project}\n" ++
      s!"  FROM \"__sp\" AS {recursive}\n" ++
      s!"  INNER JOIN {ident et} AS {edge} ON {step}\n" ++
      s!"  INNER JOIN {ident tt} AS {target} ON {farEq}\n" ++
      s!"  WHERE NOT (({nodeKey}) = ANY({visited}))\n)\n" ++
      s!"SELECT {cols}, MIN(\"_depth\") AS \"_depth\" FROM \"__sp\" GROUP BY {cols}"

private def fnUsesNumeric : AggFn → Bool
  | .sum | .avg => true
  | _ => false

mutual
private partial def exprUsesRandom : Expr → Bool
  | .fn name args => name == "rand" || args.any exprUsesRandom
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    exprUsesRandom a || exprUsesRandom b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => exprUsesRandom a
  | .caseWhen arms fallback =>
    arms.any (fun (test, value) => exprUsesRandom test || exprUsesRandom value) ||
      exprUsesRandom fallback
  | .exists query | .sub query => queryUsesRandom query
  | .array items => items.any exprUsesRandom
  | _ => false

private partial def itemUsesRandom : Item → Bool
  | .derived query | .lateral query => queryUsesRandom query
  | .unnest array => exprUsesRandom array
  | .recTrail _ _ _ _ _ _ _ _ keys columns prior filters =>
    keys.any exprUsesRandom || columns.any (exprUsesRandom ∘ Prod.snd) ||
      prior.any (·.any exprUsesRandom) || filters.any (exprUsesRandom ∘ Prod.snd)
  | .magicRecTrail seed _ _ _ _ _ _ _ _ filters =>
    queryUsesRandom seed || filters.any (exprUsesRandom ∘ Prod.snd)
  | .reach _ _ _ _ _ keys | .minDepthReach _ _ _ _ _ keys => keys.any exprUsesRandom
  | .table _ | .windowAgg .. => false

private partial def queryUsesRandom : Select → Bool
  | .unionAll _ a b => queryUsesRandom a || queryUsesRandom b
  | .mk _ items froms filters groups _ _ _ =>
    items.any (exprUsesRandom ∘ Prod.fst) || filters.any exprUsesRandom ||
      (groups.any (·.any exprUsesRandom)) ||
      froms.any fun
        | .item item => itemUsesRandom item
        | .leftJoin items on => items.any itemUsesRandom || exprUsesRandom on
end

mutual
private partial def renderExpr (m : Mapping) (s : TypeStack) (ordinality : Bool)
    (e : Expr) : Except String String := do
  let render := renderExpr m s ordinality
  let ty := fun x => (Expr.outputType (OutputContext.forPostgres m) s x).getD .nullLit
  let boolean := fun x => do
    let value ← render x
    pure (if ty x == .jsonb then cast (paren (value ++ " #>> '{}'")) "BOOLEAN" else value)
  match e with
  | .col l p c => pure (column (alias l p) c)
  | .lit v => renderLit v
  | .cmp op a b =>
    let ra ← render a
    let rb ← render b
    let ta := ty a
    let tb := ty b
    let box := ta == .jsonb || tb == .jsonb
    let arrays := arrayInput ta && arrayInput tb
    let equality := op == .eq || op == .ne
    if equality && (box || arrays) then
      let equal := jsonEquality (jsonBox ra ta) (jsonBox rb tb)
      return if op == .ne then s!"(NOT {equal})" else equal
    if arrays && ta == tb then return compareArrays op ra rb
    if box || arrays then return jsonComparison op (jsonBox ra ta) (jsonBox rb tb)
    if ta != tb && ta != .nullLit && tb != .nullLit && !(ta.isNumeric && tb.isNumeric) then
      let result := if equality then (if op == .eq then "FALSE" else "TRUE") else "NULL::BOOLEAN"
      let nullTest := fun expr t => binary "IS" (cast expr (typeName t)) "NULL"
      return s!"(CASE WHEN {nullTest ra ta} OR {nullTest rb tb} THEN NULL ELSE {result} END)"
    let text := ta == .text || tb == .text
    let operand := fun r => if text then cast r "TEXT" ++ " COLLATE \"C\"" else r
    pure (binary (cmpToken op) (operand ra) (operand rb))
  | .arith op a b =>
    let ra ← render a
    let rb ← render b
    let ta := ty a
    let tb := ty b
    if op == .add && (ta == .text || tb == .text) then
      return binary "||" (cast ra "TEXT") (cast rb "TEXT")
    if op == .add then
      if let .array t := ty e then
        let toArray := fun value valueType =>
          if arrayInput valueType then value else s!"ARRAY[{value}]::{typeName t}[]"
        return s!"(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL ELSE {toArray "_a" ta} || {toArray "_b" tb} END FROM (SELECT {ra} AS _a, {rb} AS _b OFFSET 0) AS _la)"
    let boxed := ta == .jsonb || tb == .jsonb
    let scalar := fun s => "(" ++ s ++ " #>> '{}')::NUMERIC"
    let addArrays := "WHEN jsonb_typeof(_a) = 'array' AND jsonb_typeof(_b) = 'array' THEN _a || _b " ++
      "WHEN jsonb_typeof(_a) = 'array' THEN _a || jsonb_build_array(_b) " ++
      "WHEN jsonb_typeof(_b) = 'array' THEN jsonb_build_array(_a) || _b "
    let numeric := s!"to_jsonb({scalar "_a"} {arithToken op} {scalar "_b"})"
    let arrayFallback := if op == .add then "(CASE " ++ addArrays ++ "ELSE " ++ numeric ++ " END)" else numeric
    if boxed && (ta == .date || tb == .date ||
        m.hasJsonColumns) then
      let asExact := fun value t => if t == .date then exactDate value else jsonBox value t
      return exactArithmetic op (asExact ra ta) (asExact rb tb) arrayFallback
    if op == .add && (boxed || arrayInput ta || arrayInput tb) then
      return s!"(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL {addArrays}ELSE {numeric} END FROM (SELECT {jsonBox ra ta} AS _a, {jsonBox rb tb} AS _b OFFSET 0) AS _ja)"
    if boxed then
      return s!"(SELECT {numeric} FROM (SELECT {jsonBox ra ta} AS _a, {jsonBox rb tb} AS _b OFFSET 0) AS _numeric)"
    if op == .mod && (ta == .double || tb == .double) then
      return cast (call "MOD" [cast ra "NUMERIC", cast rb "NUMERIC"]) "DOUBLE PRECISION"
    pure (binary (arithToken op) ra rb)
  | .and a b => pure (binary "AND" (← boolean a) (← boolean b))
  | .or a b => pure (binary "OR" (← boolean a) (← boolean b))
  | .not a => pure s!"(NOT {← boolean a})"
  | .isNull a => pure s!"({← render a} IS NULL)"
  | .isNotNull a => pure s!"({← render a} IS NOT NULL)"
  | .caseWhen arms otherwise =>
    let arms ← arms.mapM fun (c, v) => do
      let val ← render v
      let val := if ty e == .jsonb then jsonBox val (ty v) else val
      pure s!" WHEN {← boolean c} THEN {val}"
    let fallback ← render otherwise
    let fallback := if ty e == .jsonb then jsonBox fallback (ty otherwise) else fallback
    pure ("CASE" ++ String.join arms ++ s!" ELSE {fallback} END")
  | .array xs =>
    let args ← xs.mapM render
    match ty e with
    | .jsonb => pure (call "jsonb_build_array" (args.zipWith jsonBox (xs.map ty)))
    | .array t => pure (cast s!"ARRAY[{comma args}]" (typeName t ++ "[]"))
    | _ => throw "cannot determine the PostgreSQL array element type"
  | .size a =>
    let r ← render a
    match ty a with
    | .array _ => pure (call "CARDINALITY" [r])
    | .text => pure (call "CHAR_LENGTH" [r])
    | .jsonb => pure ("(SELECT CASE jsonb_typeof(_v) WHEN 'string' THEN CHAR_LENGTH(_v #>> '{}') " ++
      s!"ELSE jsonb_array_length(_v) END FROM (SELECT {r} AS _v OFFSET 0) AS _size)")
    | _ => pure "NULL::BIGINT"
  | .abs a => pure (call "ABS" [← render a])
  | .strPred op a b =>
    let asString := fun value valueType =>
      if valueType == .jsonb then
        "(SELECT CASE WHEN jsonb_typeof(_v) = 'string' THEN _v #>> '{}' END FROM (SELECT " ++
          value ++ " AS _v OFFSET 0) AS _s)"
      else if valueType == .text || valueType == .nullLit then cast value "TEXT" else "NULL::TEXT"
    let a := asString (← render a) (ty a)
    let b := asString (← render b) (ty b)
    pure (match op with
      | .startsWith => call "STARTS_WITH" [a, b]
      | .endsWith => binary "=" (call "RIGHT" [a, call "CHAR_LENGTH" [b]]) b
      | .contains => binary ">" (call "STRPOS" [a, b]) "0")
  | .fn "cypher_in" [x,xs] =>
    let xSql ← render x
    let xsSql ← render xs
    if let some elem := membershipType (OutputContext.forPostgres m) s x xs then
      let a := cast xSql elem
      let a := if elem == "text" then a ++ " COLLATE \"C\"" else a
      return s!"({a} = ANY({cast xsSql (elem ++ "[]")}))"
    pure (jsonMembership (jsonBox xSql (ty x)) (jsonBox xsSql (ty xs)))
  | .fn "__proc_equal" [a, b] =>
    pure (binary "IS NOT DISTINCT FROM" (jsonBox (← render a) (ty a)) (jsonBox (← render b) (ty b)))
  | .fn "__graph_all_rel_property" [rels, key, value] =>
    let property := s!"(_rel.v -> '$relationship' -> 'properties' -> {cast (← render key) "TEXT"})"
    let equality := jsonEquality property (jsonBox (← render value) (ty value))
    pure s!"NOT EXISTS (SELECT 1 FROM jsonb_array_elements({← render rels}) AS _rel(v) WHERE ({equality}) IS NOT TRUE)"
  | .fn "__graph_field" [value, key] =>
    pure s!"NULLIF({jsonBox (← render value) (ty value)} -> {cast (← render key) "TEXT"}, 'null'::JSONB)"
  | .fn "__graph_box" [value] => pure (jsonBox (← render value) (ty value))
  | .fn "__graph_public" [value] =>
    if let some clean := stripDirectGraphIdentity ty value then
      render clean
    else
      let sql ← render value
      pure (if ty value == .jsonb || ty value == .array .jsonb then
        graphPublic (jsonBox sql (ty value)) else sql)
  | .fn "__graph_id_equal" [a, b] => pure (binary "=" (← render a) (← render b))
  | .fn "__graph_trail_relationships" [segments] =>
    pure (pathItems (← render segments) "relationship")
  | .fn "nodes" [value] | .fn "relationships" [value] | .fn "length" [value] =>
    let value := jsonBox (← render value) (ty value)
    let segments := "(_v -> '$path' -> 'segments')"
    let result := match e with
      | .fn "length" _ => s!"jsonb_array_length({segments})"
      | .fn "nodes" _ => s!"jsonb_build_array(_v -> '$path' -> 'start') || {pathItems segments "node"}"
      | _ => pathItems segments "relationship"
    pure s!"(SELECT CASE WHEN {segments} IS NOT NULL THEN {result} END FROM (SELECT {value} AS _v OFFSET 0) AS _path)"
  | .fn "labels" [value] =>
    let value := jsonBox (← render value) (ty value)
    pure s!"(SELECT CASE WHEN v IS NULL THEN NULL WHEN v ? '$node' THEN v -> '$node' -> 'labels' ELSE {runtimeFailure "InvalidArgumentValue" .jsonb} END FROM (SELECT {value} AS v OFFSET 0) AS _labels)"
  | .fn "type" [value] =>
    let value := jsonBox (← render value) (ty value)
    pure s!"(SELECT CASE WHEN v IS NULL THEN NULL WHEN v ? '$relationship' THEN v -> '$relationship' ->> 'type' ELSE {runtimeFailure "InvalidArgumentValue" .text} END FROM (SELECT {value} AS v OFFSET 0) AS _type)"
  | .fn "__graph_has_label" [value, label] =>
    let value := jsonBox (← render value) (ty value)
    let label := cast (← render label) "TEXT"
    pure (s!"(SELECT CASE WHEN _v ? '$relationship' THEN (_v -> '$relationship' ->> 'type') = {label} " ++
      s!"ELSE (_v -> '$node' -> 'labels') ? {label} END FROM (SELECT {value} AS _v OFFSET 0) AS _label)")
  | .fn "keys" [value] =>
    if ty value == .jsonb || ty value == .nullLit then
      let v := jsonBox (← render value) (ty value)
      return s!"(SELECT CASE WHEN jsonb_typeof(_v) = 'object' THEN ARRAY(SELECT k FROM jsonb_object_keys({graphProperties "_v"}) AS _k(k) ORDER BY k COLLATE \"C\") END FROM (SELECT {v} AS _v OFFSET 0) AS _keys)"
    renderFunction m "keys" [← render value] [ty value]
  | .fn "properties" [value] =>
    if ty value == .jsonb || ty value == .nullLit then
      let v := jsonBox (← render value) (ty value)
      return s!"(SELECT CASE WHEN jsonb_typeof(_v) = 'object' THEN {graphProperties "_v"} END FROM (SELECT {v} AS _v OFFSET 0) AS _properties)"
    renderFunction m "properties" [← render value] [ty value]
  | .fn "property" [obj, key] =>
    let keyName := match key with | .lit (.string k) => some k | _ => none
    pure (propertySql (← render obj) (← render key) (ty obj) keyName)
  | .fn name args =>
    let lower := name.toLower
    if lower.startsWith "cypher_temporal." then
      if let [.lit (.string text)] := args then
        if let some sql := temporalLiteral lower text then return sql
      let fields ← match args with
        | [.fn "map" entries] =>
          let rec pairs : List Expr → Except String Fields
            | [] => pure []
            | .lit (.string k) :: v :: rest => do pure ((k, ← render v) :: (← pairs rest))
            | _ => throw "malformed temporal property map"
          some <$> pairs entries
        | _ => pure none
      renderTemporal lower (← args.mapM render) (args.map ty) fields
    else renderFunction m lower (← args.mapM render) (args.map ty)
  | .countStar => pure "COUNT(*)"
  | .agg f e =>
    let a ← render e
    let t := ty e
    let a := if fnUsesNumeric f && t == .nullLit then cast a "DOUBLE PRECISION"
      else if fnUsesNumeric f && t == .jsonb then cast (paren (a ++ " #>> '{}'")) "NUMERIC"
      else if t == .nullLit then cast a "TEXT"
      else a
    if (f == .min || f == .max) && t == .jsonb then
      let dir := if f == .min then "ASC" else "DESC"
      return s!"(ARRAY_AGG({a} ORDER BY {jsonOrderKey a} {dir}) FILTER (WHERE {a} IS NOT NULL))[1]"
    let collect := fun d =>
      if ty e == .jsonb then s!"COALESCE(jsonb_agg({d}{a}) FILTER (WHERE {a} IS NOT NULL), '[]'::JSONB)"
      else s!"COALESCE(ARRAY_AGG({d}{a}) FILTER (WHERE {a} IS NOT NULL), {literal "{}"})"
    pure (match f with
      | .countStar => "COUNT(*)" | .count => call "COUNT" [a]
      | .countDistinct => call "COUNT" ["DISTINCT " ++ a]
      | .sum => call "COALESCE" [call "SUM" [a], "0"]
      | .avg => call "AVG" [a] | .min => call "MIN" [a] | .max => call "MAX" [a]
      | .collect => collect ""
      | .collectDistinct => collect "DISTINCT "
      | .collectList =>
        let order := if ordinality then s!" ORDER BY {alias (s.length-1) 0}.ordinality" else ""
        if ty e == .jsonb || arrayInput (ty e) then
          s!"COALESCE(jsonb_agg({a}{order}), '[]'::JSONB)"
        else s!"COALESCE(ARRAY_AGG({a}{order}), {literal "{}"})")
  | .exists q => pure s!"EXISTS ({← renderSelect m s q})"
  | .sub q => pure (paren (← renderSelect m s q))

private partial def renderItem (m : Mapping) (s : TypeStack) (pos : Nat)
    (conds : List Expr) (ordinality : Bool) (item : Item) : Except String String := do
  let lvl := s.length - 1
  let a := alias lvl pos
  let render := renderExpr m s false
  let relation ← match item with
    | .table n =>
      if let some d := m.dependentTables.find? (·.name == n) then pure (dependent d)
      else if let some t := m.tableFunctions.find? (·.table == n) then tableFn t lvl pos conds
      else pure (ident n)
    | .derived q => pure (paren (← renderSelect m s.dropLast q))
    | .lateral q =>
      let query ← renderSelect m s q
      -- PostgreSQL can evaluate an uncorrelated lateral subquery only once.
      -- Give volatile draws a physical dependency on the current input row.
      let query := if pos > 0 && queryUsesRandom q then
          let dependencies := (List.range pos).map fun i =>
            s!"COALESCE(PG_COLUMN_SIZE({alias lvl i}), 0)"
          let zero := String.intercalate " + " dependencies
          s!"SELECT * FROM ({query}) AS _volatile OFFSET (({zero}) * 0)"
        else query
      pure ("LATERAL " ++ paren query)
    | .unnest (.fn "__graph_trail" [.sub adjacency, start, prior, min, max]) =>
      let edges ← renderSelect m s adjacency
      let start ← render start
      let priorType := (prior.outputType (OutputContext.forPostgres m) s).getD .nullLit
      let prior := jsonBox (← render prior) priorType
      let min := cast (← render min) "BIGINT"
      let max := cast (← render max) "BIGINT"
      pure (s!"LATERAL (WITH RECURSIVE _steps AS (SELECT _q.step::JSONB AS step FROM ({edges}) AS _q), " ++
        s!"_trails(depth, node_id, ids, segments) AS (SELECT 0::BIGINT, {start}, '[]'::JSONB, '[]'::JSONB WHERE {start} IS NOT NULL " ++
        "UNION ALL SELECT t.depth + 1, e.step -> 'to', t.ids || jsonb_build_array(e.step -> 'id'), " ++
        "t.segments || jsonb_build_array(e.step -> 'segment') FROM _trails t JOIN _steps e ON e.step -> 'from' = t.node_id " ++
        s!"WHERE ({max} IS NULL OR t.depth < {max}) AND NOT EXISTS " ++
        s!"(SELECT 1 FROM jsonb_array_elements(t.ids || {prior}) AS _id(v) WHERE _id.v = e.step -> 'id')) " ++
        s!"SELECT jsonb_build_object('end', node_id, 'ids', ids, 'segments', segments) AS \"value\" FROM _trails WHERE depth >= {min})")
    | .unnest e =>
      let value ← render e
      let ty := (e.outputType (OutputContext.forPostgres m) s).getD .nullLit
      if ty == .jsonb then
        let ord := if ordinality then " WITH ORDINALITY" else ""
        let column := if ordinality then ", ordinality" else ""
        pure s!"LATERAL (SELECT NULLIF(_v, 'null'::JSONB) AS \"value\"{column} FROM jsonb_array_elements({value}){ord} AS _je(_v))"
      else
        let value := if ty == .nullLit then "ARRAY[]::TEXT[]" else value
        let ord := if ordinality then " WITH ORDINALITY" else ""
        return s!"UNNEST({value}){ord} AS {a}(\"value\")"
    | .recTrail et near far eid tt tk tc depth sk sc prior kf =>
      let keys ← sk.mapM render
      let filters ← kf.mapM fun (i,v) => do pure (i, ← render v)
      let prior ← prior.mapM (·.mapM render)
      let where_ := conjunction (anchorConditions keys filters)
      let history := !(prior.isEmpty && m.acyclicTrail et near far eid)
      let visited := if history then "ARRAY[]::TEXT[] AS \"_visited\", " else ""
      if lateMatTrail m et near far tt tk && depth >= 1 then
        let keyCols := tk.zipWith (fun k v => s!"{v} AS {ident ("t." ++ k)}") keys
        let anchor := s!"SELECT 0 AS \"_depth\", {visited}{comma keyCols} WHERE {where_}"
        pure ("LATERAL " ++ paren (recTrailLateMat ⟨et, near, far, eid, tt, tk, tc, depth⟩ anchor [] prior filters history))
      else
        let cols ← sc.mapM fun (n,e) => do pure s!"{← render e} AS {ident n}"
        let anchor := s!"SELECT 0 AS \"_depth\", {visited}{comma cols} WHERE {where_}"
        pure ("LATERAL " ++ paren (recTrail ⟨et, near, far, eid, tt, tk, tc, depth⟩ anchor [] prior filters history))
    | .magicRecTrail seed et near far eid tt tk tc depth kf =>
      let seed ← renderSelect m s.dropLast seed
      let filters ← kf.mapM fun (i,v) => do pure (i, ← render v)
      let keys := (List.range tk.length).map fun i => s!"__mk{i}"
      let mk := ident "_m"
      let anchorKeys := keys.map (column mk)
      let where_ := conjunction (anchorConditions anchorKeys filters)
      let history := !m.acyclicTrail et near far eid
      let visited := if history then "ARRAY[]::TEXT[] AS \"_visited\", " else ""
      if lateMatTrail m et near far tt tk then
        let anchorCols := anchorKeys ++ anchorKeys
        let anchor := s!"SELECT 0 AS \"_depth\", {visited}{comma anchorCols} FROM ({seed}) AS {mk} WHERE {where_}"
        pure (paren (recTrailLateMat ⟨et, near, far, eid, tt, tk, tc, depth⟩ anchor keys [] filters history))
      else
        let target := ident "_t"
        let anchorCols := keys.map (column mk) ++ tc.map (column target)
        let on := conjunction (equalColumns mk keys target tk)
        let anchor := s!"SELECT 0 AS \"_depth\", {visited}{comma anchorCols} FROM ({seed}) AS {mk} INNER JOIN {ident tt} AS {target} ON {on} WHERE {where_}"
        pure (paren (recTrail ⟨et, near, far, eid, tt, tk, tc, depth⟩ anchor keys [] filters history))
    | .reach et near far tt tk sk =>
      let edgeOnly := lateMatTrail m et near far tt tk
      pure ("LATERAL " ++ paren (reach et near far tt tk (← sk.mapM render) edgeOnly))
    | .minDepthReach et near far tt tk sk =>
      let edgeOnly := lateMatTrail m et near far tt tk
      pure ("LATERAL " ++ paren (minDepthReach et near far tt tk (← sk.mapM render) edgeOnly))
    | .windowAgg tbl partCols winFn winAlias =>
      let overClause := if partCols.isEmpty then "OVER ()"
        else s!"OVER (PARTITION BY {comma (partCols.map ident)})"
      let winExpr := match winFn with
        | none => s!"COUNT(*) {overClause}"
        | some (fn, argCol) =>
          let colSql := ident argCol
          match fn with
          | .countStar => s!"COUNT(*) {overClause}"
          | .count => s!"COUNT({colSql}) {overClause}"
          | .countDistinct => s!"COUNT(DISTINCT {colSql}) {overClause}"
          | .sum => s!"COALESCE(SUM({colSql}) {overClause}, 0)"
          | .avg => s!"AVG({colSql}) {overClause}"
          | .min => s!"MIN({colSql}) {overClause}"
          | .max => s!"MAX({colSql}) {overClause}"
          | .collect => s!"COALESCE(ARRAY_AGG({colSql}) FILTER (WHERE {colSql} IS NOT NULL) {overClause}, {literal "{}"})"
          | .collectDistinct => s!"COALESCE(ARRAY_AGG(DISTINCT {colSql}) FILTER (WHERE {colSql} IS NOT NULL) {overClause}, {literal "{}"})"
          | .collectList => s!"COALESCE(ARRAY_AGG({colSql}) {overClause}, {literal "{}"})"
      pure (paren s!"SELECT *, {winExpr} AS {ident winAlias} FROM {ident tbl}")
  pure s!"{relation} AS {a}"

private partial def renderSelect (m : Mapping) (outer : TypeStack) (q : Select) :
    Except String String := do
  match q with
  | .unionAll _ a b =>
    pure s!"({← renderSelect m outer a})\nUNION ALL\n({← renderSelect m outer b})"
  | .mk distinct items froms filters group order offset limit =>
    let lvl := outer.length
    let stack := outer ++ [(fromColumns (OutputContext.forPostgres m) outer [] froms).getD []]
    let skips := filters.filterMap fun
      | .fn "__window_skip" [e] => some e
      | _ => none
    let limits := filters.filterMap fun
      | .fn "__window_limit" [e] => some e
      | _ => none
    let filters := filters.filter fun
      | .fn "__window_skip" [_] | .fn "__window_limit" [_] => false
      | _ => true
    let (joins, where_) := planJoinPredicates lvl froms filters
    let ordinality := match froms with
      | .item (.unnest _) :: _ => items.any fun (e, _) => match e with
        | .agg .collectList _ => true
        | _ => false
      | _ => false
    let render := renderExpr m stack ordinality
    let projection ← items.mapM fun (e, n) => do pure s!"{← render e} AS {ident n}"
    let mut fromSql := ""
    let mut pos := 0
    for (entry, on) in joins do
      match entry with
      | .item i =>
        let relation ← renderItem m stack pos filters (ordinality && pos == 0) i
        if pos == 0 then fromSql := "\nFROM\n  " ++ relation
        else if on.isEmpty then fromSql := fromSql ++ "\n  CROSS JOIN " ++ relation
        else
          let on ← on.mapM render
          fromSql := fromSql ++ s!"\n  INNER JOIN {relation} ON {conjunction on}"
      | .leftJoin is on =>
        if pos == 0 then
          fromSql := "\nFROM\n  (VALUES (1)) AS \"__cypher_one\""
        let rs ← is.zipIdx pos |>.mapM fun (i, p) => renderItem m stack p (on :: filters) false i
        let relation := String.intercalate " CROSS JOIN " rs
        let relation := if rs.length > 1 then paren relation else relation
        fromSql := fromSql ++ s!"\n  LEFT OUTER JOIN {relation} ON {← render on}"
      pos := pos + entry.width
    let asPredicate := fun e => do
      let sql ← render e
      let t := e.outputType (OutputContext.forPostgres m) stack
      pure (if t == some .jsonb then cast (paren (sql ++ " #>> '{}'")) "BOOLEAN" else sql)
    let whereSql := renderSection "\nWHERE " (← where_.mapM asPredicate) conjunction
    let groupSql ← match group with
      | some (keys@(_ :: _)) =>
        let groups ← keys.mapM fun key => do
          let expression ← render key
          -- PostgreSQL treats bare integer constants as output ordinals.
          pure (match key with | .lit _ => call "COALESCE" [expression, "NULL"] | _ => expression)
        pure (renderSection "\nGROUP BY " groups comma)
      | _ => pure ""
    let types := items.map fun (e, _) => e.outputType (OutputContext.forPostgres m) stack
    let jsonSort := order.any fun (i, _, _) => types[i]? == some (some .jsonb)
    let orderTerms := order.map fun (i, dir, nulls) =>
      let key := if types[i]? == some (some .jsonb) then
          jsonOrderKey (column (ident "_sortable") (items[i]?.map Prod.snd |>.getD ""))
        else toString (i+1)
      key ++ direction dir ++ nullOrder nulls
    -- Reapply the order when this outer projection hides the sort columns.
    -- The inner order still determines which rows survive OFFSET/LIMIT.
    let orderTerms := match froms with
      | [.item (.derived (.mk _ innerItems _ _ _ innerOrder _ _))] =>
        if !distinct && order.isEmpty && filters.isEmpty && group.isNone &&
            items.all (fun (e, _) => match e with | .col l 0 _ | .fn "__graph_public" [.col l 0 _] => l == lvl | _ => false) then
          innerOrder.filterMap fun (i, dir, nulls) => innerItems[i]?.map fun (_, name) =>
            let col := column (alias lvl 0) name
            let ty := (Expr.col lvl 0 name).outputType (OutputContext.forPostgres m) stack
            (if ty == some .jsonb then jsonOrderKey col else col) ++ direction dir ++ nullOrder nulls
        else orderTerms
      | _ => orderTerms
    let orderSql := renderSection "\nORDER BY " orderTerms comma
    let bound := fun e => do
      let value ← render e
      let ty := (e.outputType (OutputContext.forPostgres m) stack).getD .nullLit
      pure (windowBound value ty)
    let limitSql ← match limits with
      | [] => pure (limit.map (fun n => s!"\nLIMIT {n}") |>.getD "")
      | [e] => pure s!"\nLIMIT ({← bound e})"
      | _ => throw "multiple dynamic LIMIT expressions in one SELECT"
    let offsetSql ← match skips with
      | [] => pure (if offset == 0 then "" else s!"\nOFFSET {offset}")
      | [e] => pure s!"\nOFFSET ({← bound e})"
      | _ => throw "multiple dynamic SKIP expressions in one SELECT"
    let distinctSql := if distinct then " DISTINCT" else ""
    let projection := if projection.isEmpty then "" else "\n  " ++ String.intercalate ",\n  " projection
    let query := s!"SELECT{distinctSql}{projection}" ++ fromSql ++ whereSql ++ groupSql
    let query := if jsonSort then s!"SELECT * FROM ({query}) AS {ident "_sortable"}" else query
    pure (query ++ orderSql ++ limitSql ++ offsetSql)
end

/-- Render checked SQL IR into PostgreSQL text. -/
def renderPostgres (m : Mapping) (q : Select) : Except String String := do
  let text ← renderSelect m [] q
  if text.contains '\x00' then throw "PostgreSQL SQL text cannot contain NUL"
  pure text

theorem renderPostgres_no_nul {m : Mapping} {q : Select} {text : String}
    (h : renderPostgres m q = .ok text) : text.contains '\x00' = false := by
  simp only [renderPostgres, bind_ok] at h
  obtain ⟨rendered, _, h⟩ := h
  split at h
  · cases h
  · rename_i hfree
    cases h
    exact Bool.eq_false_iff.mpr hfree

end CypherLean.Sql
