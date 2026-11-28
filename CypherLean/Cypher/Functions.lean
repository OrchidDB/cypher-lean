import CypherLean.Cypher.Graph

/-!
# openCypher 9 scalar functions

Every non-aggregating function of openCypher 9 except `rand()`, which is
nondeterministic and therefore an error here. Names are case-insensitive.
Unless stated otherwise a `null` argument gives `null`.
-/

namespace CypherLean.Cypher

open Value

def aggregateNames : List String :=
  ["count", "sum", "avg", "min", "max", "collect", "stdev", "stdevp", "percentilecont",
   "percentiledisc"]

def isAggregateName (name : String) : Bool := aggregateNames.contains name.toLower

/-! ## Strings -/

def strContains (s t : String) : Bool :=
  t.isEmpty || (s.splitOn t).length > 1

def strReplace (s search repl : String) : String :=
  if search.isEmpty then s else String.intercalate repl (s.splitOn search)

def strSubstring (s : String) (start : Nat) (len : Option Nat) : String :=
  let cs := s.toList.drop start
  String.mk (match len with | some n => cs.take n | none => cs)

/-- Float rendering: integral values print with `.0`, others without trailing
zeros. -/
def floatToString (f : Float) : String :=
  if f.isNaN then "NaN"
  else if f == Value.posInf then "Infinity"
  else if f == -Value.posInf then "-Infinity"
  else if f == f.floor && f.abs < 1e15 then
    let i : Int := if f < 0 then -((-f).toUInt64.toNat : Int) else (f.toUInt64.toNat : Int)
    s!"{i}.0"
  else
    let s := toString f
    if s.contains '.' && !s.contains 'e' then
      let t := (s.toList.reverse.dropWhile (· == '0')).reverse
      String.mk t
    else s

def parseIntStr (s : String) : Option Int :=
  let t := s.trim
  match t.toList with
  | '-' :: cs => (String.mk cs).toNat?.map (fun n => -(n : Int))
  | '+' :: cs => (String.mk cs).toNat?.map (fun n => (n : Int))
  | _ => t.toNat?.map (fun n => (n : Int))

/-- Decimal floats `[-]d+[.d+][e[-]d+]`. -/
def parseFloatStr (s : String) : Option Float :=
  let t := s.trim
  let (neg, body) := match t.toList with
    | '-' :: cs => (true, String.mk cs)
    | '+' :: cs => (false, String.mk cs)
    | cs => (false, String.mk cs)
  let (mant, ex) := match body.splitOn "e" with
    | [m] => (m, some 0)
    | [m, e] => (m, parseIntStr e)
    | _ => (body, none)
  let (mant, ex) := match mant.splitOn "E", ex with
    | [m], e => (m, e)
    | [m, e], _ => (m, parseIntStr e)
    | _, e => (mant, e)
  match mant.splitOn ".", ex with
  | [ip], some e => do
    let i ← (if ip.isEmpty then none else ip.toNat?)
    let v := (Float.ofNat i) * (10.0 : Float) ^ (Float.ofInt e)
    pure (if neg then -v else v)
  | [ip, fp], some e => do
    let i ← (if ip.isEmpty then some 0 else ip.toNat?)
    let f ← (if fp.isEmpty then some 0 else fp.toNat?)
    let v := (Float.ofNat i + Float.ofNat f / (10.0 : Float) ^ (Float.ofNat fp.length)) *
      (10.0 : Float) ^ (Float.ofInt e)
    pure (if neg then -v else v)
  | _, _ => none

def floatToInt? (f : Float) : Option Int :=
  if f.isNaN || f.abs ≥ 9.2233720368547758e18 then none
  else
    let t := if f < 0 then -(f.abs.floor) else f.floor
    some (if t < 0 then -((-t).toUInt64.toNat : Int) else (t.toUInt64.toNat : Int))

/-! ## Graph-reading functions -/

def pathNodes : Nat → List (Nat × Nat) → List Value
  | s, steps => .node s :: steps.map (fun p => .node p.2)

def pathRels (steps : List (Nat × Nat)) : List Value := steps.map (fun p => .rel p.1)

def range (a b step : Int) (fuel : Nat) : List Value :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    if (step > 0 && a > b) || (step < 0 && a < b) then []
    else .int a :: range (a + step) b step fuel

def numArg (name : String) : Value → Result Float
  | .int i => .ok (Float.ofInt i)
  | .float f => .ok f
  | v => .error s!"{name}: expected a number, got {v.typeName}"

def mathFn (name : String) (f : Float → Float) : List Value → Result Value
  | [.null] => .ok .null
  | [v] => do let x ← numArg name v; pure (.float (f x))
  | _ => .error s!"{name}: wrong number of arguments"

def pi : Float := 3.141592653589793

/-- A scalar function call. `name` is lower-cased by the caller. -/
def callFn (G : Graph) (name : String) (args : List Value) : Result Value :=
  match name, args with
  | "coalesce", vs => .ok ((vs.find? (!·.isNull)).getD .null)
  | "exists", [v] => .ok (.bool !v.isNull)
  -- lists
  | "head", [.null] => .ok .null
  | "head", [.list xs] => .ok (xs.headD .null)
  | "last", [.null] => .ok .null
  | "last", [.list xs] => .ok (xs.getLastD .null)
  | "tail", [.null] => .ok .null
  | "tail", [.list xs] => .ok (.list xs.tail)
  | "size", [.null] => .ok .null
  | "size", [.list xs] => .ok (.int xs.length)
  | "size", [.string s] => .ok (.int s.length)
  | "length", [.null] => .ok .null
  | "length", [.path _ steps] => .ok (.int steps.length)
  | "length", [.string s] => .ok (.int s.length)
  | "reverse", [.null] => .ok .null
  | "reverse", [.list xs] => .ok (.list xs.reverse)
  | "reverse", [.string s] => .ok (.string (String.mk s.toList.reverse))
  | "range", [.int a, .int b] => .ok (.list (range a b 1 ((b - a).toNat + 1)))
  | "range", [.int a, .int b, .int st] =>
    if st = 0 then .error "range: step must not be zero"
    else .ok (.list (range a b st (((b - a) / st).toNat + 1)))
  -- graph
  | "id", [.null] => .ok .null
  | "id", [.node i] => .ok (.int i)
  | "id", [.rel i] => .ok (.int i)
  | "labels", [.null] => .ok .null
  | "labels", [.node i] =>
    .ok (.list (((G.node? i).map (·.labels)).getD [] |>.map Value.string))
  | "type", [.null] => .ok .null
  | "type", [.rel i] => .ok (((G.rel? i).map (fun r => Value.string r.type)).getD .null)
  | "properties", [.null] => .ok .null
  | "properties", [.node i] => .ok (mkMap (((G.node? i).map (·.props)).getD []))
  | "properties", [.rel i] => .ok (mkMap (((G.rel? i).map (·.props)).getD []))
  | "properties", [.map es] => .ok (.map es)
  | "keys", [.null] => .ok .null
  | "keys", [.node i] =>
    .ok (.list ((((G.node? i).map (·.props)).getD []).map (fun p => Value.string p.1)))
  | "keys", [.rel i] =>
    .ok (.list ((((G.rel? i).map (·.props)).getD []).map (fun p => Value.string p.1)))
  | "keys", [.map es] => .ok (.list (es.map (fun p => Value.string p.1)))
  | "startnode", [.null] => .ok .null
  | "startnode", [.rel i] => .ok (((G.rel? i).map (fun r => Value.node r.src)).getD .null)
  | "endnode", [.null] => .ok .null
  | "endnode", [.rel i] => .ok (((G.rel? i).map (fun r => Value.node r.dst)).getD .null)
  | "nodes", [.null] => .ok .null
  | "nodes", [.path s steps] => .ok (.list (pathNodes s steps))
  | "relationships", [.null] => .ok .null
  | "relationships", [.path _ steps] => .ok (.list (pathRels steps))
  -- conversion
  | "toboolean", [.null] => .ok .null
  | "toboolean", [.bool b] => .ok (.bool b)
  | "toboolean", [.string s] =>
    .ok (match s.trim.toLower with | "true" => .bool true | "false" => .bool false | _ => .null)
  | "tointeger", [.null] => .ok .null
  | "tointeger", [.int i] => .ok (.int i)
  | "tointeger", [.float f] => .ok ((floatToInt? f).map Value.int |>.getD .null)
  | "tointeger", [.string s] => .ok (match parseIntStr s with
      | some i => .int i
      | none => ((parseFloatStr s).bind floatToInt?).map Value.int |>.getD .null)
  | "tofloat", [.null] => .ok .null
  | "tofloat", [.int i] => .ok (.float (Float.ofInt i))
  | "tofloat", [.float f] => .ok (.float f)
  | "tofloat", [.string s] => .ok ((parseFloatStr s).map Value.float |>.getD .null)
  | "tostring", [.null] => .ok .null
  | "tostring", [.string s] => .ok (.string s)
  | "tostring", [.int i] => .ok (.string (toString i))
  | "tostring", [.float f] => .ok (.string (floatToString f))
  | "tostring", [.bool b] => .ok (.string (if b then "true" else "false"))
  | "tostring", [.date d] => .ok (.string (Temporal.formatDate d))
  | "tostring", [.localTime t] => .ok (.string (Temporal.formatLocalTime t))
  | "tostring", [.time t] => .ok (.string (Temporal.formatTime t))
  | "tostring", [.localDateTime dt] => .ok (.string (Temporal.formatLocalDateTime dt))
  | "tostring", [.dateTime dt] => .ok (.string (Temporal.formatDateTime dt))
  | "tostring", [.duration d] => .ok (.string (Temporal.formatDuration d))
  -- temporal constructors
  | "date", [.null] => .ok .null
  | "date", [.string s] =>
    match Temporal.parseDateStr s with
    | some d => .ok (.date d)
    | none => .error s!"invalid date string: {s}"
  | "date", [.map es] =>
    let y := match lookupProp es "year" with | .int i => i | _ => 1970
    let mo := match lookupProp es "month" with | .int i => i.toNat | _ => 1
    let d := match lookupProp es "day" with | .int i => i.toNat | _ => 1
    let dt : CypherDate := ⟨y, mo, d⟩
    if Temporal.validDate dt then .ok (.date dt) else .error "invalid date components"
  | "localtime", [.null] => .ok .null
  | "localtime", [.string s] =>
    match Temporal.parseLocalTimeStr s with
    | some t => .ok (.localTime t)
    | none => .error s!"invalid localtime string: {s}"
  | "localtime", [.map es] =>
    let h := match lookupProp es "hour" with | .int i => i.toNat | _ => 0
    let mi := match lookupProp es "minute" with | .int i => i.toNat | _ => 0
    let sec := match lookupProp es "second" with | .int i => i.toNat | _ => 0
    let ms := match lookupProp es "millisecond" with | .int i => i.toNat | _ => 0
    let us := match lookupProp es "microsecond" with | .int i => i.toNat | _ => 0
    let ns := match lookupProp es "nanosecond" with | .int i => i.toNat | _ => 0
    let t : CypherLocalTime := ⟨h, mi, sec, ms * 1000000 + us * 1000 + ns⟩
    if Temporal.validLocalTime t then .ok (.localTime t) else .error "invalid localtime components"
  | "time", [.null] => .ok .null
  | "time", [.string s] =>
    match Temporal.parseTimeStr s with
    | some t => .ok (.time t)
    | none => .error s!"invalid time string: {s}"
  | "localdatetime", [.null] => .ok .null
  | "localdatetime", [.string s] =>
    match Temporal.parseLocalDateTimeStr s with
    | some dt => .ok (.localDateTime dt)
    | none => .error s!"invalid localdatetime string: {s}"
  | "datetime", [.null] => .ok .null
  | "datetime", [.string s] =>
    match Temporal.parseDateTimeStr s with
    | some dt => .ok (.dateTime dt)
    | none => .error s!"invalid datetime string: {s}"
  | "duration", [.null] => .ok .null
  | "duration", [.string s] =>
    match Temporal.parseDurationStr s with
    | some d => .ok (.duration d)
    | none => .error s!"invalid duration string: {s}"
  | "duration", [.map es] =>
    let getInt (k : String) : Int := match lookupProp es k with | .int i => i | _ => 0
    let months := getInt "years" * 12 + getInt "quarters" * 3 + getInt "months"
    let days := getInt "weeks" * 7 + getInt "days"
    let secs := getInt "hours" * 3600 + getInt "minutes" * 60 + getInt "seconds"
    let nanos := getInt "milliseconds" * 1000000 + getInt "microseconds" * 1000 + getInt "nanoseconds"
    .ok (.duration (Temporal.normDuration months days secs nanos))
  -- math
  | "abs", [.null] => .ok .null
  | "abs", [.int i] => checkInt i.natAbs
  | "abs", [.float f] => .ok (.float f.abs)
  | "sign", [.null] => .ok .null
  | "sign", [.int i] => .ok (.int i.sign)
  | "sign", [.float f] => .ok (.int (if f > 0 then 1 else if f < 0 then -1 else 0))
  | "ceil", vs => mathFn "ceil" Float.ceil vs
  | "floor", vs => mathFn "floor" Float.floor vs
  | "round", vs => mathFn "round" (fun x => (x + 0.5).floor) vs
  | "sqrt", vs => mathFn "sqrt" Float.sqrt vs
  | "exp", vs => mathFn "exp" Float.exp vs
  | "log", vs => mathFn "log" Float.log vs
  | "log10", vs => mathFn "log10" Float.log10 vs
  | "sin", vs => mathFn "sin" Float.sin vs
  | "cos", vs => mathFn "cos" Float.cos vs
  | "tan", vs => mathFn "tan" Float.tan vs
  | "cot", vs => mathFn "cot" (fun x => 1.0 / Float.tan x) vs
  | "asin", vs => mathFn "asin" Float.asin vs
  | "acos", vs => mathFn "acos" Float.acos vs
  | "atan", vs => mathFn "atan" Float.atan vs
  | "degrees", vs => mathFn "degrees" (fun x => x * 180.0 / pi) vs
  | "radians", vs => mathFn "radians" (fun x => x * pi / 180.0) vs
  | "haversin", vs => mathFn "haversin" (fun x => (1.0 - Float.cos x) / 2.0) vs
  | "atan2", [.null, _] | "atan2", [_, .null] => .ok .null
  | "atan2", [a, b] => do
    let y ← numArg "atan2" a; let x ← numArg "atan2" b; pure (.float (Float.atan2 y x))
  | "e", [] => .ok (.float (Float.exp 1.0))
  | "pi", [] => .ok (.float pi)
  | "rand", [] => .error "rand() is nondeterministic and not modeled"
  -- strings
  | "tolower", [.null] => .ok .null
  | "tolower", [.string s] => .ok (.string s.toLower)
  | "toupper", [.null] => .ok .null
  | "toupper", [.string s] => .ok (.string s.toUpper)
  | "trim", [.null] => .ok .null
  | "trim", [.string s] => .ok (.string s.trim)
  | "ltrim", [.null] => .ok .null
  | "ltrim", [.string s] => .ok (.string s.trimLeft)
  | "rtrim", [.null] => .ok .null
  | "rtrim", [.string s] => .ok (.string s.trimRight)
  | "left", [.null, _] => .ok .null
  | "left", [.string s, .int n] =>
    if n < 0 then .error "left: negative length" else .ok (.string (String.mk (s.toList.take n.toNat)))
  | "right", [.null, _] => .ok .null
  | "right", [.string s, .int n] =>
    if n < 0 then .error "right: negative length"
    else .ok (.string (String.mk (s.toList.drop (s.length - n.toNat))))
  | "substring", [.null, _] | "substring", [.null, _, _] => .ok .null
  | "substring", [.string s, .int a] =>
    if a < 0 then .error "substring: negative start" else .ok (.string (strSubstring s a.toNat none))
  | "substring", [.string s, .int a, .int l] =>
    if a < 0 || l < 0 then .error "substring: negative argument"
    else .ok (.string (strSubstring s a.toNat (some l.toNat)))
  | "replace", [.null, _, _] | "replace", [_, .null, _] | "replace", [_, _, .null] => .ok .null
  | "replace", [.string s, .string a, .string b] => .ok (.string (strReplace s a b))
  | "split", [.null, _] | "split", [_, .null] => .ok .null
  | "split", [.string s, .string d] => .ok (.list ((s.splitOn d).map Value.string))
  | n, vs => .error s!"unknown function {n}/{vs.length} or wrong argument types"

end CypherLean.Cypher
