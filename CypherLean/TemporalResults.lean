import CypherLean.Cypher.Run
import CypherLean.Output
import CypherLean.ExactTemporalSql

/-! Exact PostgreSQL transport for closed temporal result expressions. -/
namespace CypherLean

open Cypher

private def temporalConstructor (name : String) : Bool :=
  ["date", "time", "localtime", "datetime", "localdatetime", "duration"].contains name

private def pureTemporalCall (name : String) (arity : Nat) : Bool :=
  if temporalConstructor name then arity == 1
  else if name.endsWith ".truncate" then
    temporalConstructor (name.dropRight ".truncate".length) && (arity == 2 || arity == 3)
  else if name == "datetime.fromepochmillis" then arity == 1
  else ["datetime.fromepoch", "duration.between", "duration.indays", "duration.inmonths",
    "duration.inseconds"].contains name && arity == 2

/-- Recognize closed expressions that can be evaluated at compile time. The
flag records whether the expression uses temporal semantics. Calls with
implicit clocks, volatile functions and graph reads stay in SQL. -/
private partial def closedTemporal (scope : List (String × Bool)) (expression : Cypher.Expr) : Option Bool := do
  let combine := fun xs => xs.foldlM (fun seen e => do
    let temporal ← closedTemporal scope e
    pure (seen || temporal)) false
  match expression with
  | .lit _ => pure false
  | .var v => scope.lookup v
  | .fn name false args =>
    let name := name.toLower
    let temporal := pureTemporalCall name args.length
    guard (temporal || ["abs", "coalesce", "head", "last", "size", "tostring", "tointeger",
      "tofloat", "toboolean"].contains name)
    let nested ← combine args
    return temporal || nested
  | .list xs => combine xs
  | .map entries => combine (entries.map Prod.snd)
  | .prop e _ | .not e | .neg e | .pos e | .isNull e | .isNotNull e => closedTemporal scope e
  | .arith _ a b | .and a b | .or a b | .xor a b | .inList a b | .strPred _ a b | .index a b =>
    combine [a, b]
  | .slice e lo hi => combine (e :: lo.toList ++ hi.toList)
  | .cmp e rest => combine (e :: rest.map Prod.snd)
  | .caseSimple source arms fallback =>
    combine (source :: (arms.flatMap fun (a, b) => [a, b]) ++ fallback.toList)
  | .caseGeneric arms fallback =>
    combine ((arms.flatMap fun (a, b) => [a, b]) ++ fallback.toList)
  | .listComp name coll pred proj =>
    let temporal ← closedTemporal scope coll
    let predUses ← pred.mapM (closedTemporal ((name, temporal) :: scope))
    let projUses ← proj.mapM (closedTemporal ((name, temporal) :: scope))
    pure (temporal || predUses.getD false || projUses.getD false)
  | .quant _ name coll pred =>
    let temporal ← closedTemporal scope coll
    let predicate ← closedTemporal ((name, temporal) :: scope) pred
    return temporal || predicate
  | _ => none

private def taggedTemporal (key value : String) : Sql.Expr :=
  .fn "map" [.lit (.string key), .lit (.string value)]

private partial def exactValue : Value → Option Sql.Expr
  | .null => some (.lit .null)
  | .bool b => some (.lit (.bool b))
  | .int n => some (.lit (.int n))
  | .float f =>
    if f.isNaN || f.isInf then none else some (.lit (.float f.toBits.toNat))
  | .string s => some (.lit (.string s))
  | .list values => (.array ·) <$> values.mapM exactValue
  | .map entries => do
    let args ← entries.mapM fun (k, v) => do
      pure [Sql.Expr.lit (.string k), ← exactValue v]
    pure (.fn "map" args.flatten)
  | .date d => some (taggedTemporal "$date" (Temporal.formatDate d))
  | .localTime t => some (taggedTemporal "$localtime" (Temporal.formatLocalTime t))
  | .time t => some (taggedTemporal "$time" (Temporal.formatTime t))
  | .localDateTime t => some (taggedTemporal "$localdatetime" (Temporal.formatLocalDateTime t))
  | .dateTime t => some (taggedTemporal "$datetime" (Temporal.formatDateTime t))
  | .duration t => some (taggedTemporal "$duration" (Temporal.formatDuration t))
  | _ => none

private abbrev Constants := List (String × Value × Bool)

private def evalConstant (known : Constants) (expression : Cypher.Expr) : Option (Value × Bool) := do
  let temporal ← closedTemporal (known.map fun (name, _, usesTemporal) => (name, usesTemporal)) expression
  let env : Cypher.Env := ⟨⟨[], [], []⟩, [], fun _ _ => none⟩
  let row := known.map fun (name, value, _) => (name, value)
  let value ← (Cypher.evalE (m := Cypher.Result) env none row expression).toOption
  pure (value, temporal)

private def astTag (kind : String) (fields : List (String × WireValue)) : WireValue :=
  WireValue.mkObj (("k", toWire kind) :: fields)

private def astLit (kind : String) (value : String) : WireValue :=
  astTag "lit" [("v", astTag kind [("v", toWire value)])]

private def temporalAtom (value : Value) : Option WireValue := do
  let clock := fun (t : CypherLocalTime) => Temporal.localTimeToNanos t / 1000000000
  let expanded := fun rank seconds (fraction : Nat) offset zone =>
    ([rank, seconds, Int.ofNat fraction, offset].map (fun n => astLit "int" (toString n))) ++
      [astLit "string" zone]
  let (tag, text, parts) ← match value with
    | .date d => some ("$date", Temporal.formatDate d, expanded 9 (Temporal.dateToEpochDays d * 86400) 0 0 "")
    | .localTime t => some ("$localtime", Temporal.formatLocalTime t, expanded 10 (clock t) t.nanosecond 0 "")
    | .time t => some ("$time", Temporal.formatTime t, expanded 11 (clock t.localTime - t.offsetSeconds)
        t.localTime.nanosecond t.offsetSeconds "")
    | .localDateTime t => some ("$localdatetime", Temporal.formatLocalDateTime t, expanded 12
        (Temporal.dateToEpochDays t.date * 86400 + clock t.time) t.time.nanosecond 0 "")
    | .dateTime t => some ("$datetime", Temporal.formatDateTime t, expanded 13
        (Temporal.dateTimeToEpochSeconds t) t.time.nanosecond t.offsetSeconds (t.zone.getD ""))
    | .duration d => some ("$duration", Temporal.formatDuration d,
        [8, d.months, d.days, d.seconds, d.nanoseconds].map (fun n => astLit "int" (toString n)))
    | _ => none
  let key := astTag "list" [("items", toWire parts)]
  pure (astTag "map" [("entries", toWire
    [[toWire tag, astLit "string" text], [toWire "$temporal", key]])])

private partial def hasOrder (ast : WireValue) : Bool :=
  match ast with
  | .arr values => values.any hasOrder
  | .obj fields =>
    (WireValue.foldFields fields) (fun seen key value =>
      seen || (key == "order" && match value with | .arr xs => !xs.isEmpty | _ => false) ||
      hasOrder value) false
  | _ => false

private partial def packTemporalAtoms (ast : WireValue) : WireValue :=
  let atom := do
    let expression ← (Cypher.Wire.expr ast).toOption
    let (value, true) ← evalConstant [] expression | none
    temporalAtom value
  match atom with
  | some packed => packed
  | none => match ast with
    | .arr values => .arr (values.map packTemporalAtoms)
    | .obj fields =>
      WireValue.mkObj ((WireValue.foldFields fields)
        (fun acc key value => (key, packTemporalAtoms value) :: acc) [])
    | _ => ast

/-- Keep exact temporal atoms as JSONB when SQL must order or compare their intermediate values. -/
def packExactTemporal (mapping : Mapping) (ast : WireValue) : WireValue :=
  if hasOrder ast || mapping.hasJsonColumns
    then packTemporalAtoms ast else ast

private def exactItem (known : Constants) (item : Cypher.Item) : Option (String × Sql.Expr) := do
  let .mk expression name _ := item
  let (value, temporal) ← evalConstant known expression
  guard temporal
  pure (name, ← exactValue value)

private def propagate (known : Constants) : Clause → Constants
  | .with (.mk _ star items _ _ _) _ =>
    let bound := items.map fun | .mk _ name _ => name
    let retained := if star then known.filter (fun entry => !bound.contains entry.1) else []
    let projected := items.filterMap fun item =>
      let .mk expression name _ := item
      (evalConstant known expression).map fun (value, temporal) => (name, value, temporal)
    projected ++ retained
  | .unwind e name =>
    let retained := known.filter (·.1 != name)
    match evalConstant known e with
    | some (.list [value], temporal) => (name, value, temporal) :: retained
    | some (.list _, _) | some (.null, _) | none => retained
    | some (value, temporal) => (name, value, temporal) :: retained
  | .match .. => known
  | _ => []

/-- Replace only terminal projections, where the PostgreSQL transport type
cannot change an intermediate comparison, sort, grouping or set operation. -/
def exactTemporalProjection (mapping : Mapping) (ast : WireValue) (sql : Sql.Query) : Sql.Query := Id.run do
  let .ok (.mk clauses []) := Cypher.Wire.query ast | return sql
  let some (.return (.mk false _ items [] _ _)) := clauses.getLast? | return sql
  let .mk false projection froms filters groups [] offset limit := sql | return sql
  if groups.isSome then return sql
  let known := clauses.dropLast.foldl propagate []
  let constants := items.filterMap (exactItem known)
  if constants.isEmpty then return sql
  let projection := projection.map fun (expr, name) => ((constants.lookup name).getD expr, name)
  let exact := Sql.Select.mk false projection froms filters none [] offset limit
  if (Sql.checkOutput mapping exact).isOk then return exact
  return sql

end CypherLean
