import CypherLean.Optimize.InnerJoin

namespace CypherLean.Sql

open GraphIR

private def ident (s : String) : String := "\"" ++ s.replace "\"" "\"\"" ++ "\""
private def literal (s : String) : String :=
  let quoted := s.replace "'" "''"
  if s.contains '\\' then "E'" ++ quoted.replace "\\" "\\\\" ++ "'"
  else "'" ++ quoted ++ "'"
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
  | "tolower" => some "LOWER" | "toupper" => some "UPPER"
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

private def mapDate (fields : Fields) : String :=
  let base := (fields.lookup "date" <|> fields.lookup "datetime").map (cast · "DATE")
  let yearField := if (fields.lookup "week").isSome then "ISOYEAR" else "YEAR"
  let y := fieldOr fields "year" "INT" (extracted base yearField "INT" "1")
  if let some w := fields.lookup "week" then
    let jan4 := s!"MAKE_DATE({y}, 1, 4)"
    let dow := fieldOr fields "dayOfWeek" "INT" (extracted base "ISODOW" "INT" "1")
    s!"({jan4} - (EXTRACT(ISODOW FROM {jan4})::INT - 1) + ({cast w "INT"} - 1) * 7 + ({dow} - 1))"
  else if let some od := fields.lookup "ordinalDay" then
    s!"(MAKE_DATE({y}, 1, 1) + ({cast od "INT"} - 1))"
  else if let some q := fields.lookup "quarter" then
    let day := base.map (fun b => s!"({b} - DATE_TRUNC('quarter', {b})::DATE + 1)::INT") |>.getD "1"
    let day := fieldOr fields "dayOfQuarter" "INT" day
    s!"(MAKE_DATE({y}, ({cast q "INT"} - 1) * 3 + 1, 1) + ({day} - 1))"
  else
    let m := fieldOr fields "month" "INT" (extracted base "MONTH" "INT" "1")
    let d := fieldOr fields "day" "INT" (extracted base "DAY" "INT" "1")
    s!"MAKE_DATE({y}, {m}, {d})"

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
  | "date" => pure (mapDate fields)
  | "localtime" => pure (mapTime fields)
  | "time" => pure s!"(({mapTime fields})::TEXT || {tz "'+00:00'"})::TIMETZ"
  | "localdatetime" => pure s!"({mapDate fields} + {mapTime fields})"
  | "datetime" =>
    if let some s := fields.lookup "epochSeconds" then
      let ns := fieldOr fields "nanosecond" "DOUBLE PRECISION" "0"
      pure s!"TO_TIMESTAMP({cast s "DOUBLE PRECISION"} + {ns} / 1000000000.0)"
    else if let some ms := fields.lookup "epochMillis" then
      pure s!"TO_TIMESTAMP({cast ms "DOUBLE PRECISION"} / 1000.0)"
    else pure s!"(({mapDate fields} + {mapTime fields}) AT TIME ZONE {tz "'UTC'"})"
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

private def temporalTruncate (unit a ty : String) : String :=
  let block := fun size => s!"MAKE_DATE((EXTRACT(YEAR FROM _v::TIMESTAMP)::INT / {size}) * {size}, 1, 1)::{ty}"
  let week := "MAKE_DATE(EXTRACT(ISOYEAR FROM _v::TIMESTAMP)::INT, 1, 4)"
  s!"(SELECT CASE LOWER(_u::TEXT) WHEN 'millennium' THEN {block "1000"} WHEN 'century' THEN {block "100"} WHEN 'decade' THEN {block "10"} WHEN 'weekyear' THEN ({week} - (EXTRACT(ISODOW FROM {week})::INT - 1))::{ty} ELSE DATE_TRUNC(_u::TEXT, _v::TIMESTAMP)::{ty} END FROM (SELECT {unit} AS _u, {a} AS _v OFFSET 0) AS _tr)"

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

private def renderTemporal (name : String) (args : List String) (fields : Option Fields) :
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
  | _, "truncate", [u, a] | _, "truncate", [u, a, _] => pure (temporalTruncate u a ty)
  | _, "transaction", _ | _, "statement", _ | _, "realtime", _ =>
    let now := if method == "statement" then "STATEMENT_TIMESTAMP()"
      else if method == "realtime" then "CLOCK_TIMESTAMP()" else "CURRENT_TIMESTAMP"
    match args with
    | [] => pure (cast now ty)
    | [a] => pure s!"(CASE WHEN {a} IS NULL THEN NULL ELSE {cast now ty} END)"
    | _ => throw s!"unsupported arity for {name}"
  | _, _, _ => throw s!"unsupported temporal function or arity: {name}"

private def propertySql (obj key : String) (ty : OutputType) (keyName : Option String) : String :=
  let plain := s!"NULLIF({jsonBox obj ty} -> {cast key "TEXT"}, 'null'::JSONB)"
  if !ty.isTemporal then plain else
    match keyName with
    | some k =>
      match temporalProperty k with
      | some sql => s!"(SELECT to_jsonb({sql}) FROM (SELECT {obj} AS _o OFFSET 0) AS _p)"
      | none => "NULL::JSONB"
    | none => "NULL::JSONB"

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
  | "cypher_convert.tostring", [a] => pure (asText a)
  | "cypher_convert.toboolean", [a] =>
    pure s!"(SELECT CASE WHEN LOWER(BTRIM(v::TEXT)) IN ('true', 'false') THEN LOWER(BTRIM(v::TEXT))::BOOLEAN END FROM (SELECT {a} AS v OFFSET 0) AS _conv)"
  | "cypher_convert.tofloat", [a] =>
    pure s!"(SELECT CASE WHEN BTRIM(v::TEXT) ~ '^[+-]?([0-9]+([.][0-9]*)?|[.][0-9]+)([eE][+-]?[0-9]+)?$' THEN BTRIM(v::TEXT)::DOUBLE PRECISION END FROM (SELECT {a} AS v OFFSET 0) AS _conv)"
  | "cypher_convert.tointeger", [a] =>
    pure s!"(SELECT CASE WHEN pg_typeof(v)::TEXT IN ('double precision', 'real', 'numeric') THEN TRUNC(v::TEXT::NUMERIC)::BIGINT WHEN BTRIM(v::TEXT) ~ '^[+-]?[0-9]+$' THEN CASE WHEN BTRIM(v::TEXT)::NUMERIC BETWEEN -9223372036854775808 AND 9223372036854775807 THEN BTRIM(v::TEXT)::BIGINT END END FROM (SELECT {a} AS v OFFSET 0) AS _conv)"
  | "cypher_range", [_, _] | "cypher_range", [_, _, _] =>
    pure s!"ARRAY(SELECT v FROM {call "generate_series" (args.map bigint)} AS _g(v))"
  | "reverse", [a] =>
    if arrayInput ty then
      pure s!"(SELECT CASE WHEN _a IS NULL THEN NULL ELSE ARRAY(SELECT v FROM UNNEST(_a) WITH ORDINALITY AS _u(v, i) ORDER BY i DESC) END FROM (SELECT {a} AS _a OFFSET 0) AS _r)"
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
  | "cypher_subscript", [a,b] =>
    if arrayInput ty then
      pure s!"(SELECT CASE WHEN _i < 0 THEN _a[CARDINALITY(_a) + _i + 1] ELSE _a[_i + 1] END FROM (SELECT {a} AS _a, {bigint b} AS _i OFFSET 0) AS _sub)"
    else
      pure s!"(SELECT CASE jsonb_typeof(_a) WHEN 'array' THEN NULLIF(_a -> _i::INT, 'null'::JSONB) WHEN 'object' THEN NULLIF(_a -> _i, 'null'::JSONB) END FROM (SELECT {jsonBox a ty} AS _a, {asText b} AS _i OFFSET 0) AS _sub)"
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

private def recTrail (t : Trail) (anchor : String) (magicKeys : List String)
    (prior : List (List String)) (filters : List (Nat × String)) : String :=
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
  let conditions := [s!"NOT (({eid}) = ANY({visited}))"] ++ keyConditions ++ exclusions
  s!"WITH RECURSIVE \"__rec\" (\"_depth\", \"_visited\", {comma (cols.map ident)}) AS (\n" ++
    s!"  {anchor}\n  UNION ALL\n" ++
    s!"  SELECT {column recursive "_depth"} + 1, {visited} || ({eid}), {comma project}\n" ++
    s!"  FROM \"__rec\" AS {recursive}\n" ++
    s!"  INNER JOIN {ident t.edgeTable} AS {edge} ON {near}\n" ++
    s!"  INNER JOIN {ident t.targetTable} AS {target} ON {far}\n" ++
    s!"  WHERE {conjunction conditions}\n)\n" ++
    s!"SELECT {comma (cols.map ident)} FROM \"__rec\" WHERE \"_depth\" >= {t.minDepth}"

mutual
private partial def renderExpr (m : Mapping) (s : TypeStack) (e : Expr) : Except String String := do
  let render := renderExpr m s
  let ty := fun x => (Expr.outputType m s x).getD .nullLit
  match e with
  | .col l p c => pure (column (alias l p) c)
  | .lit v => renderLit v
  | .cmp op a b =>
    let ra ← render a
    let rb ← render b
    if arrayInput (ty a) && arrayInput (ty b) then return compareArrays op ra rb
    let text := ty a == .text || ty b == .text
    let box := ty a == .jsonb || ty b == .jsonb
    let operand := fun r t =>
      if box then jsonBox r t else if text then cast r "TEXT" ++ " COLLATE \"C\"" else r
    pure (binary (cmpToken op) (operand ra (ty a)) (operand rb (ty b)))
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
    if op == .add && (ta == .jsonb || tb == .jsonb || arrayInput ta || arrayInput tb) then
      return s!"(SELECT CASE WHEN _a IS NULL OR _b IS NULL THEN NULL WHEN jsonb_typeof(_a) = 'array' AND jsonb_typeof(_b) = 'array' THEN _a || _b WHEN jsonb_typeof(_a) = 'array' THEN _a || jsonb_build_array(_b) WHEN jsonb_typeof(_b) = 'array' THEN jsonb_build_array(_a) || _b ELSE to_jsonb(_a::TEXT::NUMERIC + _b::TEXT::NUMERIC) END FROM (SELECT {jsonBox ra ta} AS _a, {jsonBox rb tb} AS _b OFFSET 0) AS _ja)"
    if op == .mod && (ta == .double || tb == .double) then
      return cast (call "MOD" [cast ra "NUMERIC", cast rb "NUMERIC"]) "DOUBLE PRECISION"
    pure (binary (arithToken op) ra rb)
  | .and a b => pure (binary "AND" (← render a) (← render b))
  | .or a b => pure (binary "OR" (← render a) (← render b))
  | .not a => pure s!"(NOT {← render a})"
  | .isNull a => pure s!"({← render a} IS NULL)"
  | .isNotNull a => pure s!"({← render a} IS NOT NULL)"
  | .caseWhen arms otherwise =>
    let arms ← arms.mapM fun (c, v) => do
      let val ← render v
      let val := if ty e == .jsonb then jsonBox val (ty v) else val
      pure s!" WHEN {← render c} THEN {val}"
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
    if ty a == .nullLit then pure "NULL::BIGINT"
    else pure (call (if arrayInput (ty a) then "CARDINALITY" else "jsonb_array_length") [r])
  | .abs a => pure (call "ABS" [← render a])
  | .strPred op a b =>
    let a := cast (← render a) "TEXT"
    let b := cast (← render b) "TEXT"
    pure (match op with
      | .startsWith => call "STARTS_WITH" [a, b]
      | .endsWith => binary "=" (call "RIGHT" [a, call "CHAR_LENGTH" [b]]) b
      | .contains => binary ">" (call "STRPOS" [a, b]) "0")
  | .fn "cypher_in" [x,xs] =>
    let some elem := membershipType m s x xs | throw "IN requires a compatible, native scalar array"
    let a := cast (← render x) elem
    let a := if elem == "text" then a ++ " COLLATE \"C\"" else a
    pure s!"({a} = ANY({cast (← render xs) (elem ++ "[]")}))"
  | .fn "property" [obj, key] =>
    let keyName := match key with | .lit (.string k) => some k | _ => none
    pure (propertySql (← render obj) (← render key) (ty obj) keyName)
  | .fn name args =>
    let lower := name.toLower
    if lower.startsWith "cypher_temporal." then
      let fields ← match args with
        | [.fn "map" entries] =>
          let rec pairs : List Expr → Except String Fields
            | [] => pure []
            | .lit (.string k) :: v :: rest => do pure ((k, ← render v) :: (← pairs rest))
            | _ => throw "malformed temporal property map"
          some <$> pairs entries
        | _ => pure none
      renderTemporal lower (← args.mapM render) fields
    else renderFunction m lower (← args.mapM render) (args.map ty)
  | .countStar => pure "COUNT(*)"
  | .agg f e =>
    let a ← render e
    let a := if ty e == .nullLit then cast a "TEXT" else a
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
      | .collectList => s!"COALESCE(ARRAY_AGG({a} ORDER BY {alias (s.length-1) 0}.ordinality), {literal "{}"})")
  | .exists q => pure s!"EXISTS ({← renderSelect m s q})"
  | .sub q => pure (paren (← renderSelect m s q))

private partial def renderItem (m : Mapping) (s : TypeStack) (pos : Nat)
    (conds : List Expr) (ordinality : Bool) (item : Item) : Except String String := do
  let lvl := s.length - 1
  let a := alias lvl pos
  let render := renderExpr m s
  let relation ← match item with
    | .table n =>
      if let some d := m.dependentTables.find? (·.name == n) then pure (dependent d)
      else if let some t := m.tableFunctions.find? (·.table == n) then tableFn t lvl pos conds
      else pure (ident n)
    | .derived q => pure (paren (← renderSelect m s.dropLast q))
    | .lateral q => pure ("LATERAL " ++ paren (← renderSelect m s q))
    | .unnest e =>
      let value ← render e
      let ty := (e.outputType m s).getD .nullLit
      if ty == .jsonb then
        if ordinality then throw "ordered list collection requires a native array input"
        pure s!"LATERAL (SELECT NULLIF(_v, 'null'::JSONB) AS \"value\" FROM jsonb_array_elements({value}) AS _je(_v))"
      else
        let value := if ty == .nullLit then "ARRAY[]::TEXT[]" else value
        let ord := if ordinality then " WITH ORDINALITY" else ""
        return s!"UNNEST({value}){ord} AS {a}(\"value\")"
    | .recTrail et near far eid tt tk tc depth sk sc prior kf =>
      let keys ← sk.mapM render
      let filters ← kf.mapM fun (i,v) => do pure (i, ← render v)
      let prior ← prior.mapM (·.mapM render)
      let cols ← sc.mapM fun (n,e) => do pure s!"{← render e} AS {ident n}"
      let where_ := conjunction (anchorConditions keys filters)
      let anchor := s!"SELECT 0 AS \"_depth\", ARRAY[]::TEXT[] AS \"_visited\", {comma cols} WHERE {where_}"
      pure ("LATERAL " ++ paren (recTrail ⟨et, near, far, eid, tt, tk, tc, depth⟩ anchor [] prior filters))
    | .magicRecTrail seed et near far eid tt tk tc depth kf =>
      let seed ← renderSelect m s.dropLast seed
      let filters ← kf.mapM fun (i,v) => do pure (i, ← render v)
      let keys := (List.range tk.length).map fun i => s!"__mk{i}"
      let mk := ident "_m"
      let target := ident "_t"
      let anchorCols := keys.map (column mk) ++ tc.map (column target)
      let anchorKeys := keys.map (column mk)
      let where_ := conjunction (anchorConditions anchorKeys filters)
      let on := conjunction (equalColumns mk keys target tk)
      let anchor := s!"SELECT 0 AS \"_depth\", ARRAY[]::TEXT[] AS \"_visited\", {comma anchorCols} FROM ({seed}) AS {mk} INNER JOIN {ident tt} AS {target} ON {on} WHERE {where_}"
      pure (paren (recTrail ⟨et, near, far, eid, tt, tk, tc, depth⟩ anchor keys [] filters))
  pure s!"{relation} AS {a}"

private partial def renderSelect (m : Mapping) (outer : TypeStack) (q : Select) :
    Except String String := do
  match q with
  | .unionAll _ a b =>
    pure s!"({← renderSelect m outer a})\nUNION ALL\n({← renderSelect m outer b})"
  | .mk distinct items froms filters group order offset limit =>
    let lvl := outer.length
    let stack := outer ++ [(fromColumns m outer [] froms).getD []]
    let render := renderExpr m stack
    let (joins, where_) := planJoinPredicates lvl froms filters
    let ordinality := items.any fun (e, _) => match e with
      | .agg .collectList _ => true
      | _ => false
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
    let whereSql := renderSection "\nWHERE " (← where_.mapM render) conjunction
    let groupSql ← match group with
      | some (keys@(_ :: _)) => pure (renderSection "\nGROUP BY " (← keys.mapM render) comma)
      | _ => pure ""
    let orderSql := renderSection "\nORDER BY " (order.map fun (i, dir, nulls) =>
      toString (i+1) ++ direction dir ++ nullOrder nulls) comma
    let limitSql := limit.map (fun n => s!"\nLIMIT {n}") |>.getD ""
    let offsetSql := if offset == 0 then "" else s!"\nOFFSET {offset}"
    let distinctSql := if distinct then " DISTINCT" else ""
    let projection := if projection.isEmpty then "" else "\n  " ++ String.intercalate ",\n  " projection
    pure (s!"SELECT{distinctSql}{projection}" ++ fromSql ++ whereSql ++ groupSql ++ orderSql ++ limitSql ++ offsetSql)
end

/-- Render checked SQL IR into PostgreSQL text. -/
def renderPostgres (m : Mapping) (q : Select) : Except String String :=
  renderSelect m [] q

end CypherLean.Sql
