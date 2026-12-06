import CypherLean.Sql

/-! Static result contracts for the SQL IR emitted by the lowerer. -/
namespace CypherLean.Sql

/-- Type families used for positional compatibility. Numeric types remain distinct.
A bare NULL can acquire the type of the other union operand. -/
inductive OutputType where
  | nullLit | int64 | decimal | double | text | boolean
  | date | time | timetz | timestamp | timestamptz | duration
  | jsonb | array (elem : OutputType)
  deriving DecidableEq, Repr

namespace OutputType

def ofTy : Ty → OutputType
  | .int64 => .int64
  | .double => .double
  | .decimal12_2 => .decimal
  | .jsonb => .jsonb
  | .text => .text
  | .boolean => .boolean
  | .date => .date
  | .timestamp => .timestamp
  | .list t => .array (ofTy t)

def Compatible (a b : OutputType) : Prop := a = b ∨ a = .nullLit ∨ b = .nullLit

/-- Delay defaulting two unknowns until the enclosing set operation or CASE
has consumed all its inputs. -/
def merge (a b : OutputType) : Option OutputType :=
  if a = .nullLit then some b else if b = .nullLit ∨ a = b then some a else none

def resolved : OutputType → OutputType
  | .nullLit => .text
  | t => t

def isNumeric : OutputType → Bool
  | .int64 | .double | .decimal => true
  | _ => false

def isTemporal : OutputType → Bool
  | .date | .time | .timetz | .timestamp | .timestamptz | .duration => true
  | _ => false

/-- PostgreSQL equality on these native scalar domains implements Cypher equality.
Text membership uses the C collation in the renderer. -/
def membershipSqlType : OutputType → Option String
  | .int64 => some "bigint"
  | .decimal => some "numeric"
  | .boolean => some "boolean"
  | .text => some "text"
  | .date => some "date"
  | .timestamp => some "timestamp"
  | _ => none

def isPredicate (t : OutputType) : Bool := t == .boolean || t == .nullLit || t == .jsonb

private def commonOperand (a b : OutputType) : Option OutputType :=
  if (a == .int64 && b == .decimal) || (a == .decimal && b == .int64)
  then some .decimal
  else if a == .jsonb || b == .jsonb then some .jsonb
  else a.merge b

private def arithOperand (a b : OutputType) : Option OutputType :=
  if (a == .int64 && b == .double) || (a == .double && b == .int64) ||
     (a == .decimal && b == .double) || (a == .double && b == .decimal)
  then some .double
  else commonOperand a b

end OutputType

abbrev OutputSchema := List (String × OutputType)
abbrev TypeLevel := List OutputSchema
abbrev TypeStack := List TypeLevel

/-- The SQL text backend supports scalar operations beyond the portable wire IR. -/
structure OutputContext where
  mapping : Mapping
  postgres : Bool := false

instance : Coe Mapping OutputContext where
  coe m := ⟨m, false⟩

def OutputContext.forPostgres (m : Mapping) : OutputContext := ⟨m, true⟩


def mergeOutputs : List OutputType → List OutputType → Option (List OutputType)
  | [], [] => some []
  | a :: as, b :: bs => do
    let t ← a.merge b
    return t.resolved :: (← mergeOutputs as bs)
  | _, _ => none

private def lookupUnique {α : Type} (xs : List α) (p : α → Bool) : Option α :=
  match xs.filter p with
  | [x] => some x
  | _ => none

def validOutputName (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ 63 && !s.contains (Char.ofNat 0)

def validSqlFnName (s : String) : Bool :=
  let parts := s.splitOn "."
  !parts.isEmpty && parts.all validOutputName

private def windowColType (cols : List Column) (w : WindowCol) : Option OutputType := do
  guard (validOutputName w.alias)
  guard (w.partitionBy.all fun c => cols.any (·.name == c))
  guard (w.orderBy.all fun p => cols.any (·.name == p.1))
  match w.fn with
  | .rowNumber | .rank | .denseRank => some .int64
  | .count none => some .int64
  | .count (some c) => do
    let _ ← lookupUnique cols (·.name == c)
    some .int64
  | .lag c _ | .lead c _ | .min c | .max c => do
    let col ← lookupUnique cols (·.name == c)
    some (OutputType.ofTy col.type)
  | .sum c | .avg c => do
    let col ← lookupUnique cols (·.name == c)
    let t := OutputType.ofTy col.type
    guard t.isNumeric
    return if t == .int64 then .decimal else t

private def dependentTableSchema (m : Mapping) (dt : DependentTable) : Option OutputSchema := do
  guard (validOutputName dt.name && validOutputName dt.sourceTable)
  let src ← lookupUnique m.tables (·.name == dt.sourceTable)
  let baseCols ← dt.passThrough.mapM fun c => do
    let col ← lookupUnique src.columns (·.name == c)
    return (col.name, OutputType.ofTy col.type)
  let winCols ← dt.windows.mapM fun w => do
    return (w.alias, ← windowColType src.columns w)
  let all := baseCols ++ winCols
  guard (decide (all.map Prod.fst).Nodup)
  return all

private def mergeAll : List OutputType → OutputType → Option OutputType
  | [], t => some t.resolved
  | u :: us, t => do mergeAll us (← t.merge u)

private def matchDeclaredArgs : List OutputType → List Ty → Bool
  | [], [] => true
  | t :: ts, ty :: tys => (t == OutputType.ofTy ty || t == .nullLit) && matchDeclaredArgs ts tys
  | _, _ => false

private def temporalOutputType : String → Option OutputType
  | "date" => some .date
  | "time" => some .timetz
  | "localtime" => some .time
  | "datetime" => some .timestamptz
  | "localdatetime" => some .timestamp
  | "duration" => some .duration
  | _ => none

private def temporalReturnType (name : String) (arity : Nat) : Option OutputType :=
  match name.toLower.splitOn "." with
  | ["cypher_temporal", family] => do
    guard (if family == "duration" then arity == 1 else decide (arity ≤ 1))
    temporalOutputType family
  | ["cypher_temporal", family, method] => do
    let supported : Bool := match family, method with
      | "duration", "between" | "duration", "inmonths"
      | "duration", "indays" | "duration", "inseconds" => arity == 2
      | "duration", _ => false
      | "datetime", "fromepoch" => arity == 1 || arity == 2
      | "datetime", "fromepochmillis" => arity == 1
      | _, "truncate" => arity == 2 || arity == 3
      | _, "transaction" | _, "statement" | _, "realtime" => decide (arity ≤ 1)
      | _, _ => false
    guard supported
    temporalOutputType family
  | _ => none

private def fnReturnType (m : Mapping) (name : String) (ts : List OutputType) : Option OutputType :=
  match name, ts with
  | "pi", [] | "e", [] | "rand", [] => some .double
  | "tolower", [t] | "toupper", [t] | "trim", [t] | "ltrim", [t] | "rtrim", [t] => do
    guard (t == .text || t == .nullLit || t == .jsonb); return .text
  | "reverse", [t] => match t with
    | .text | .nullLit => some .text
    | .array u => some (.array u)
    | .jsonb => some .jsonb
    | _ => none
  | "left", [ta, tb] | "right", [ta, tb] | "substring", [ta, tb] => do
    guard ((ta == .text || ta == .nullLit || ta == .jsonb) && (tb == .int64 || tb == .nullLit || tb == .jsonb)); return .text
  | "substring", [ta, tb, tc] => do
    guard ((ta == .text || ta == .nullLit || ta == .jsonb) && (tb == .int64 || tb == .nullLit || tb == .jsonb) && (tc == .int64 || tc == .nullLit || tc == .jsonb))
    return .text
  | "replace", [ta, tb, tc] => do
    guard ((ta == .text || ta == .nullLit || ta == .jsonb) && (tb == .text || tb == .nullLit || tb == .jsonb) && (tc == .text || tc == .nullLit || tc == .jsonb))
    return .text
  | "split", [ta, tb] => do
    guard ((ta == .text || ta == .nullLit || ta == .jsonb) && (tb == .text || tb == .nullLit || tb == .jsonb)); return .array .text
  | "regex_match", [ta, tb] | "regexp_full_match", [ta, tb] => do
    guard ((ta == .text || ta == .nullLit || ta == .jsonb) && (tb == .text || tb == .nullLit || tb == .jsonb)); return .boolean
  | "ceil", [t] | "floor", [t] | "round", [t] | "sqrt", [t] | "exp", [t] | "log", [t] | "log10", [t]
  | "sin", [t] | "cos", [t] | "tan", [t] | "cot", [t] | "asin", [t] | "acos", [t] | "atan", [t]
  | "degrees", [t] | "radians", [t] | "haversin", [t] => do
    guard (t.isNumeric || t == .nullLit || t == .jsonb); return .double
  | "sign", [t] => do guard (t.isNumeric || t == .nullLit || t == .jsonb); return .int64
  | "isnan", [t] => do guard (t.isNumeric || t == .nullLit || t == .jsonb); return .boolean
  | "negate", [t] => do guard (t.isNumeric || t == .nullLit || t == .duration || t == .jsonb); return t
  | "atan2", [ta, tb] | "pow", [ta, tb] | "power", [ta, tb] => do
    guard ((ta.isNumeric || ta == .nullLit || ta == .jsonb) && (tb.isNumeric || tb == .nullLit || tb == .jsonb)); return .double
  | "round", [ta, tb] => do
    guard ((ta.isNumeric || ta == .nullLit || ta == .jsonb) && (tb == .int64 || tb == .nullLit || tb == .jsonb)); return .double
  | "cypher_convert.tostring", [_] => some .text
  | "cypher_convert.tointeger", [t] => do guard (t.isNumeric || t == .text || t == .nullLit || t == .jsonb); return .int64
  | "cypher_convert.tofloat", [t] => do guard (t.isNumeric || t == .text || t == .nullLit || t == .jsonb); return .double
  | "cypher_convert.toboolean", [t] => do guard (t == .boolean || t == .text || t == .nullLit || t == .jsonb); return .boolean
  | "cypher_range", [ta, tb] => do
    guard ((ta == .int64 || ta == .nullLit || ta == .jsonb) && (tb == .int64 || tb == .nullLit || tb == .jsonb)); return .array .int64
  | "cypher_range", [ta, tb, tc] => do
    guard ((ta == .int64 || ta == .nullLit || ta == .jsonb) && (tb == .int64 || tb == .nullLit || tb == .jsonb) && (tc == .int64 || tc == .nullLit || tc == .jsonb))
    return .array .int64
  | "head", [.array t] | "last", [.array t] => some t
  | "head", [.jsonb] | "last", [.jsonb] => some .jsonb
  | "head", [.nullLit] | "last", [.nullLit] => some .nullLit
  | "tail", [.array t] => some (.array t)
  | "tail", [.jsonb] => some .jsonb
  | "tail", [.nullLit] => some .nullLit
  | "isempty", [t] => match t with | .array _ | .text | .jsonb | .nullLit => some .boolean | _ => none
  | "cypher_coalesce", t :: rest => match mergeAll rest t with | some u => some u | none => some .jsonb
  | "cypher_xor", [ta, tb] => do guard (ta.isPredicate && tb.isPredicate); return .boolean
  | "map", args => do guard (args.length % 2 == 0); return .jsonb
  | "jsonb_strip_nulls", [.jsonb] => some .jsonb
  | "property", [_, tk] => do guard (tk == .text || tk == .nullLit || tk == .jsonb); return .jsonb
  | "cypher_subscript", [ta, ti] => match ta with
    | .array t => do guard (ti == .int64 || ti == .nullLit || ti == .jsonb); return t
    | .jsonb => some .jsonb
    | .nullLit => some .nullLit
    | _ => none
  | "cypher_slice", [ta, _, _] => match ta with
    | .array t => some (.array t)
    | .jsonb => some .jsonb
    | .nullLit => some .nullLit
    | _ => none
  | "cypher_in", _ => none
  | _, _ => do
    if name.toLower.startsWith "cypher_temporal." then
      return ← temporalReturnType name ts.length
    let f ← lookupUnique m.functions (fun d => d.name.toLower == name && d.argTypes.length == ts.length)
    guard (validSqlFnName f.sqlName && matchDeclaredArgs ts f.argTypes)
    return OutputType.ofTy f.returnType

private def isUntypedArray : Expr → Bool
  | .array es => es.all fun
    | .lit .null => true
    | _ => false
  | _ => false

private def membershipTypeOf (tx ts : OutputType) (xs : Expr) : Option String := do
  let t ← match ts with
    | .array elem => tx.merge (if isUntypedArray xs then .nullLit else elem)
    | .nullLit => some tx
    | _ => none
  t.resolved.membershipSqlType

private def eqLitsInExpr (lvl pos : Nat) (col : String) : Expr → List GraphIR.Lit
  | .and a b => eqLitsInExpr lvl pos col a ++ eqLitsInExpr lvl pos col b
  | .cmp .eq (.col l p c) (.lit v) => if l == lvl && p == pos && c == col && v != .null then [v] else []
  | .cmp .eq (.lit v) (.col l p c) => if l == lvl && p == pos && c == col && v != .null then [v] else []
  | _ => []

private def eqLitsInConds (lvl pos : Nat) (col : String) (conds : List Expr) : List GraphIR.Lit :=
  conds.flatMap (eqLitsInExpr lvl pos col)

private def checkTableFnArgs (tf : TableFunctionDecl) (lvl pos : Nat) (conds : List Expr) : Except String Unit := do
  ensure (validSqlFnName tf.sqlFunction) s!"invalid table function name {tf.sqlFunction}"
  for arg in tf.arguments do
    let lits := uniqueBy id (eqLitsInConds lvl pos arg.column conds)
    if lits.length > 1 then
      throw s!"contradictory bindings for table function argument {arg.column}"
    if lits.isEmpty && !arg.optional && arg.defaultValue.isNone then
      throw s!"required argument {arg.column} is missing for table function {tf.sqlFunction}"

mutual

def checkTableFnItem (m : Mapping) (lvl pos : Nat) (conds : List Expr) : Item → Except String Unit
  | .table n =>
    match m.tableFunctions.find? (·.table == n) with
    | some tf =>
      if m.dependentTables.any (·.name == n) then pure ()
      else checkTableFnArgs tf lvl pos conds
    | none => pure ()
  | .derived q | .magicRecTrail q .. => checkTableFnSelect m lvl q
  | .lateral q => checkTableFnSelect m (lvl + 1) q
  | _ => pure ()

def checkTableFnItems (m : Mapping) (lvl : Nat) (conds : List Expr) :
    Nat → List Item → Except String Unit
  | _, [] => pure ()
  | pos, i :: rest => do
    checkTableFnItem m lvl pos conds i
    checkTableFnItems m lvl conds (pos + 1) rest

def checkTableFnFroms (m : Mapping) (lvl : Nat) (conds : List Expr) : Nat → List From → Except String Unit
  | _, [] => pure ()
  | pos, .item i :: rest => do
    checkTableFnItem m lvl pos conds i
    checkTableFnFroms m lvl conds (pos + 1) rest
  | pos, .leftJoin is on :: rest => do
    checkTableFnItems m lvl (on :: conds) pos is
    checkTableFnFroms m lvl conds (pos + is.length) rest

def checkTableFnSelect (m : Mapping) (lvl : Nat) : Select → Except String Unit
  | .mk _ _ froms cond _ _ _ _ => checkTableFnFroms m lvl cond 0 froms
  | .unionAll _ a b => do
    checkTableFnSelect m lvl a
    checkTableFnSelect m lvl b

end

mutual
def Expr.outputType (m : OutputContext) (s : TypeStack) : Expr → Option OutputType
  | .col lvl pos name => do
    guard (validOutputName name)
    let level ← s[lvl]?
    let cols ← level[pos]?
    return (← lookupUnique cols (·.1 == name)).2
  | .lit .null => some .nullLit
  | .lit (.int n) => do
    guard (-(2^63 : Int) ≤ n && n < (2^63 : Int))
    return .int64
  | .lit (.float bits) => do
    guard (bits < 2^64 && (bits / 2^52) % 2048 != 2047)
    return .double
  | .lit (.string v) => do
    guard (!v.contains (Char.ofNat 0))
    return .text
  | .lit (.bool _) => some .boolean
  | .cmp _ a b => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    guard (m.postgres || (OutputType.commonOperand ta tb).isSome)
    return .boolean
  | .and a b | .or a b => do
    guard ((← a.outputType m s).isPredicate && (← b.outputType m s).isPredicate)
    return .boolean
  | .not a => do
    guard (← a.outputType m s).isPredicate
    return .boolean
  | .isNull a | .isNotNull a => do
    let _ ← a.outputType m s
    return .boolean
  | .exists q => do
    guard (checkTableFnSelect m.mapping s.length q).isOk
    let _ ← q.outputSchema m s
    return .boolean
  | .size a => do
    match ← a.outputType m s with
    | .array _ | .jsonb | .nullLit => return .int64
    | .text => if m.postgres then some .int64 else none
    | _ => none
  | .countStar => some .int64
  | .arith op a b => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    if op == .div || op == .mod then
      match b with
      | .lit (.int 0) => none
      | .lit (.float bits) => if bits % (2^63) == 0 then none else pure ()
      | _ => pure ()
    match op, ta, tb with
    | .add, .text, .text | .add, .text, .nullLit | .add, .nullLit, .text => return .text
    | .add, .array u, .array v => match u.merge v with | some w => return .array w.resolved | none => return .jsonb
    | .add, .array u, v | .add, v, .array u => match u.merge v with | some w => return .array w.resolved | none => return .jsonb
    | .add, .jsonb, _ | .add, _, .jsonb => return .jsonb
    | .add, t, .duration | .add, .duration, t => if t.isTemporal || t == .nullLit then return t else none
    | .sub, t, .duration => if t.isTemporal || t == .nullLit then return t else none
    | .mul, .duration, t | .mul, t, .duration => if t.isNumeric || t == .nullLit then return .duration else none
    | .div, .duration, t => if t.isNumeric || t == .nullLit then return .duration else none
    | _, _, _ =>
      let t ← OutputType.arithOperand ta tb
      guard (t.isNumeric || t == .nullLit || t == .jsonb)
      return t
  | .abs a => do
    let t ← a.outputType m s
    guard (t.isNumeric || t == .nullLit || t == .jsonb)
    return t
  | .strPred _ a b => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    guard (m.postgres || ((ta == .text || ta == .nullLit || ta == .jsonb) && (tb == .text || tb == .nullLit || tb == .jsonb)))
    return .boolean
  | .fn name xs => do
    let ts ← exprTypes m s xs
    match name, xs, ts with
    | "cypher_in", [_, array], [tx, ta] => do
      guard ((membershipTypeOf tx ta array).isSome ||
        (m.postgres && match ta with | .array _ | .jsonb | .nullLit => true | _ => false))
      return .boolean
    | "__proc_equal", [_, _], [_, _] => if m.postgres then some .boolean else none
    | "__window_skip", [_], [_] | "__window_limit", [_], [_] =>
      if m.postgres then some .boolean else none
    | "cypher_range", _, ts =>
      if m.postgres && (ts.length == 2 || ts.length == 3) then some (.array .int64)
      else fnReturnType m.mapping name ts
    | "cypher_subscript", [_, _], [ta, ti] =>
      if m.postgres then
        match ta with | .array t => some t | _ => some .jsonb
      else fnReturnType m.mapping name [ta, ti]
    | "__percentile_disc", [_, _], [.array t, p] =>
      if m.postgres && p.isNumeric then some t else none
    | "__percentile_cont", [_, _], [.array t, p] =>
      if m.postgres && t.isNumeric && p.isNumeric then some .double else none
    | "__graph_all_rel_property", [_, _, _], [.jsonb, .text, _] =>
      if m.postgres then some .boolean else none
    | "__graph_field", [_, _], [t, .text] =>
      if m.postgres && (t == .jsonb || t == .nullLit) then some .jsonb else none
    | "__graph_trail", [_, _, _, _, _], [_, .jsonb, _, .int64, max] =>
      if m.postgres && (max == .int64 || max == .nullLit) then some .jsonb else none
    | "__graph_public", [_], [t] =>
      if m.postgres then some (if t == .array .jsonb then .jsonb else t) else none
    | "__graph_id_equal", [_, _], [.jsonb, .jsonb] =>
      if m.postgres then some .boolean else none
    | "__graph_box", [_], [_] => if m.postgres then some .jsonb else none
    | name, [_], [t] =>
      if m.postgres && (t == .jsonb || t == .nullLit) then
        match name with
        | "__graph_trail_relationships" | "nodes" | "relationships" | "labels" | "properties" => some .jsonb
        | "length" => some .int64
        | "type" => some .text
        | "keys" => some (.array .text)
        | _ => fnReturnType m.mapping name ts
      else fnReturnType m.mapping name ts
    | "__graph_has_label", [_, _], [t, .text] =>
      if m.postgres && (t == .jsonb || t == .nullLit) then some .boolean else none
    | _, _, _ => fnReturnType m.mapping name ts
  | .array xs => do
    match arrayType m s xs .nullLit with
    | some (.array _) => return .jsonb
    | some t => return .array t.resolved
    | none =>
      let _ ← exprTypes m s xs
      return .jsonb
  | .caseWhen arms e => do
    return (← armType m s arms (← e.outputType m s)).resolved
  | .agg fn e => do
    let t ← e.outputType m s
    match fn with
    | .countStar => none
    | .count | .countDistinct => return .int64
    | .sum | .avg =>
      guard (t.isNumeric || t == .nullLit || t == .jsonb)
      return if t == .int64 then .decimal else t
    | .min | .max =>
      guard (t.isNumeric || t == .text || t == .boolean || t.isTemporal || t == .jsonb || t == .nullLit)
      return t
    | .collectList =>
      match t with
      | .array _ | .jsonb => return .jsonb
      | _ => return .array t.resolved
    | .collect | .collectDistinct =>
      return if t == .jsonb then .jsonb else .array t.resolved
  | .sub q => do
    guard (checkTableFnSelect m.mapping s.length q).isOk
    let [(_, t)] ← q.outputSchema m s | none
    return t.resolved

private def arrayType (m : OutputContext) (s : TypeStack) : List Expr → OutputType → Option OutputType
  | [], t => some t
  | e :: es, t => do
    let u ← e.outputType m s
    if let .array _ := u then none else arrayType m s es (← t.merge u)

private def exprTypes (m : OutputContext) (s : TypeStack) : List Expr → Option (List OutputType)
  | [] => some []
  | e :: es => do return (← e.outputType m s) :: (← exprTypes m s es)

private def armType (m : OutputContext) (s : TypeStack) : List (Expr × Expr) → OutputType → Option OutputType
  | [], t => some t
  | (c, v) :: vs, t => do
    guard (← c.outputType m s).isPredicate
    let value ← v.outputType m s
    let merged ← (t.merge value).orElse (fun _ => if m.postgres then some .jsonb else none)
    armType m s vs merged

private def itemColumns (m : OutputContext) (outer : TypeStack) (level : TypeLevel) : Item → Option OutputSchema
  | .table n => do
    guard (validOutputName n)
    match lookupUnique m.mapping.tables (·.name == n) with
    | some table => return table.columns.map fun c => (c.name, OutputType.ofTy c.type)
    | none =>
      let dt ← lookupUnique m.mapping.dependentTables (·.name == n)
      dependentTableSchema m.mapping dt
  | .derived q => do
    return (← q.outputSchema m outer).map fun (n, t) => (n, t.resolved)
  | .unnest e => do
    match ← e.outputType m (outer ++ [level]) with
    | .array t => return [("value", t)]
    | .jsonb => return [("value", .jsonb)]
    | .nullLit => return [("value", .nullLit)]
    | _ => none
  | .lateral q => do
    return (← q.outputSchema m (outer ++ [level])).map fun (n, t) => (n, t.resolved)
  | .recTrail et near far eid tt tk tc _ sk sc prior kf => do
    guard (validOutputName et && validOutputName tt)
    let etab ← lookupUnique m.mapping.tables (·.name == et)
    let ttab ← lookupUnique m.mapping.tables (·.name == tt)
    guard (near.all fun c => etab.columns.any (·.name == c))
    guard (far.all fun c => etab.columns.any (·.name == c))
    guard (eid.all fun c => etab.columns.any (·.name == c))
    guard (tk.all fun c => ttab.columns.any (·.name == c))
    guard (kf.all fun p => p.1 < tk.length && p.1 < near.length && p.1 < sk.length)
    let s := outer ++ [level]
    checkExprs m s false sk
    checkNamedExprs m s sc
    checkExprLists m s prior
    checkKeyFilters m s kf
    tc.mapM fun c => do
      guard (validOutputName ("t." ++ c))
      let col ← lookupUnique ttab.columns (·.name == c)
      return ("t." ++ c, OutputType.ofTy col.type)
  | .magicRecTrail seed et near far eid tt tk tc _ kf => do
    guard (validOutputName et && validOutputName tt)
    let etab ← lookupUnique m.mapping.tables (·.name == et)
    let ttab ← lookupUnique m.mapping.tables (·.name == tt)
    guard (near.all fun c => etab.columns.any (·.name == c))
    guard (far.all fun c => etab.columns.any (·.name == c))
    guard (eid.all fun c => etab.columns.any (·.name == c))
    guard (tk.all fun c => ttab.columns.any (·.name == c))
    guard (kf.all fun p => p.1 < tk.length && p.1 < near.length)
    let seedCols ← seed.outputSchema m outer
    guard (seedCols.map Prod.fst == (List.range tk.length).map (fun i => "__mk" ++ toString i))
    checkKeyFilters m outer kf
    let tcols ← tc.mapM fun c => do
      guard (validOutputName ("t." ++ c))
      let col ← lookupUnique ttab.columns (·.name == c)
      return ("t." ++ c, OutputType.ofTy col.type)
    return (seedCols.map fun (n, t) => (n, t.resolved)) ++ tcols
  | .reach et near far tt tk sk => do
    guard (validOutputName et && validOutputName tt)
    let etab ← lookupUnique m.mapping.tables (·.name == et)
    let ttab ← lookupUnique m.mapping.tables (·.name == tt)
    guard (near.all fun c => etab.columns.any (·.name == c))
    guard (far.all fun c => etab.columns.any (·.name == c))
    guard (!tk.isEmpty && near.length == sk.length && far.length == tk.length &&
      tk.eraseDups.length == tk.length)
    checkExprs m (outer ++ [level]) false sk
    tk.mapM fun c => do
      guard (validOutputName ("t." ++ c))
      let col ← lookupUnique ttab.columns (·.name == c)
      return ("t." ++ c, OutputType.ofTy col.type)
  | .minDepthReach et near far tt tk sk => do
    guard (validOutputName et && validOutputName tt)
    let etab ← lookupUnique m.mapping.tables (·.name == et)
    let ttab ← lookupUnique m.mapping.tables (·.name == tt)
    guard (near.all fun c => etab.columns.any (·.name == c))
    guard (far.all fun c => etab.columns.any (·.name == c))
    guard (!tk.isEmpty && near.length == sk.length && far.length == tk.length &&
      tk.eraseDups.length == tk.length)
    checkExprs m (outer ++ [level]) false sk
    let keyCols ← tk.mapM fun c => do
      guard (validOutputName ("t." ++ c))
      let col ← lookupUnique ttab.columns (·.name == c)
      return ("t." ++ c, OutputType.ofTy col.type)
    return keyCols ++ [("_depth", .int64)]
  | .windowAgg tbl partCols winFn winAlias => do
    guard (validOutputName tbl && validOutputName winAlias)
    let baseCols ← match lookupUnique m.mapping.tables (·.name == tbl) with
      | some table => some (table.columns.map fun c => (c.name, OutputType.ofTy c.type))
      | none =>
        let dt ← lookupUnique m.mapping.dependentTables (·.name == tbl)
        dependentTableSchema m.mapping dt
    guard (partCols.all fun c => baseCols.any (·.1 == c))
    let winTy ← match winFn with
      | none => some .int64
      | some (fn, argCol) => do
        let (_, t) ← lookupUnique baseCols (·.1 == argCol)
        match fn with
        | .countStar => none
        | .count | .countDistinct => some .int64
        | .sum | .avg =>
          guard (t.isNumeric || t == .nullLit || t == .jsonb)
          some (if t == .int64 then .decimal else t)
        | .min | .max =>
          guard (t.isNumeric || t == .text || t == .boolean || t.isTemporal || t == .jsonb || t == .nullLit)
          some t
        | .collectList =>
          match t with
          | .array _ | .jsonb => some .jsonb
          | _ => some (.array t.resolved)
        | .collect | .collectDistinct =>
          some (if t == .jsonb then .jsonb else .array t.resolved)
    return baseCols ++ [(winAlias, winTy)]

private def extendItems (m : OutputContext) (outer : TypeStack) (level : TypeLevel) : List Item → Option TypeLevel
  | [] => some level
  | i :: rest => do extendItems m outer (level ++ [← itemColumns m outer level i]) rest

def fromColumns (m : OutputContext) (outer : TypeStack) (level : TypeLevel) : List From → Option TypeLevel
  | [] => some level
  | .item i :: rest => do fromColumns m outer (level ++ [← itemColumns m outer level i]) rest
  | .leftJoin items on :: rest => do
    let joined ← extendItems m outer level items
    guard (← on.outputType m (outer ++ [joined])).isPredicate
    fromColumns m outer joined rest

def checkExprs (m : OutputContext) (s : TypeStack) (predicate : Bool) : List Expr → Option Unit
  | [] => some ()
  | e :: es => do
    let t ← e.outputType m s
    guard (!predicate || t.isPredicate)
    checkExprs m s predicate es

private def checkNamedExprs (m : OutputContext) (s : TypeStack) : List (String × Expr) → Option Unit
  | [] => some ()
  | (_, e) :: rest => do
    let _ ← e.outputType m s
    checkNamedExprs m s rest

private def checkKeyFilters (m : OutputContext) (s : TypeStack) : List (Nat × Expr) → Option Unit
  | [] => some ()
  | (_, e) :: rest => do
    let _ ← e.outputType m s
    checkKeyFilters m s rest

private def checkExprLists (m : OutputContext) (s : TypeStack) : List (List Expr) → Option Unit
  | [] => some ()
  | xs :: rest => do
    checkExprs m s false xs
    checkExprLists m s rest

def projectionTypes (m : OutputContext) (s : TypeStack) : List (Expr × String) → Option OutputSchema
  | [] => some []
  | (e, n) :: rest => do return (n, ← e.outputType m s) :: (← projectionTypes m s rest)

def Select.outputSchema (m : OutputContext) (outer : TypeStack) : Select → Option OutputSchema
  | .mk _ items froms cond grp ord .. => do
    let names := items.map Prod.snd
    guard (names.all validOutputName && decide names.Nodup)
    guard (ord.all fun k => k.1 < names.length && k.2.2 != .providerDefined)
    let s := outer ++ [← fromColumns m outer [] froms]
    checkExprs m s true cond
    match grp with
    | some keys => checkExprs m s false keys
    | none => pure ()
    projectionTypes m s items
  | .unionAll names a b => do
    let left ← a.outputSchema m outer
    let right ← b.outputSchema m outer
    guard (names == left.map Prod.fst)
    return names.zip (← mergeOutputs (left.map Prod.snd) (right.map Prod.snd))
end

/-- Element type used by the typed membership encoder. -/
def membershipType (m : OutputContext) (s : TypeStack) (x xs : Expr) : Option String := do
  membershipTypeOf (← x.outputType m s) (← xs.outputType m s) xs

/-- Check each SELECT and set operation in the outer result tree. -/
def checkOutput (m : OutputContext) : Select → Except String Unit
  | q@(.mk _ items froms cond _ ord _ _) => do
    let names := items.map Prod.snd
    ensure (names.all validOutputName) "invalid PostgreSQL output column name"
    ensure names.Nodup "duplicate output column name"
    ensure (ord.all fun k => k.1 < names.length) "ORDER BY ordinal outside output columns"
    checkTableFnFroms m.mapping 0 cond 0 froms
    ensure (q.outputSchema m []).isSome "unsupported SQL expression type, unresolved column, or unsafe division"
  | .unionAll names a b => do
    checkOutput m a
    checkOutput m b
    ensure (names == a.outputNames) "UNION column names must come from the left branch"
    ensure (names.length == b.outputNames.length) "UNION sides must return the same number of columns"
    let some left := a.outputSchema m [] | throw "cannot infer left UNION column types"
    let some right := b.outputSchema m [] | throw "cannot infer right UNION column types"
    ensure ((mergeOutputs (left.map Prod.snd) (right.map Prod.snd)).isSome)
      "UNION sides must have compatible column types at every position"

theorem singletonColumn_outputType (m : OutputContext) (name : String) (ty : OutputType)
    (h : validOutputName name = true) :
    (Expr.col 0 0 name).outputType m [[[(name, ty)]]] = some ty := by
  delta Expr.outputType
  simp [lookupUnique, h, guard, bind, Option.bind, pure, Option.pure_def]

private def physicalSchema (t : Table) : OutputSchema :=
  t.columns.map fun col => (col.name, OutputType.ofTy col.type)

private theorem singleTableColumns {m : Mapping} {name : String} {t : Table}
    (ht : m.tables.filter (·.name == name) = [t]) (nt : validOutputName name) :
    fromColumns m [] [] [.item (.table name)] = some [physicalSchema t] := by
  have h : itemColumns m [] [] (.table name) = some (physicalSchema t) := by
    simp [itemColumns, nt, guard, lookupUnique, ht, physicalSchema]
  simp [fromColumns, h]

private theorem singleColumnType {m : Mapping} {t : Table} {c : Column}
    (hc : t.columns.filter (·.name == c.name) = [c]) (nc : validOutputName c.name) :
    (Expr.col 0 0 c.name).outputType m [[physicalSchema t]] = some (OutputType.ofTy c.type) := by
  simp [Expr.outputType, nc, guard, lookupUnique, physicalSchema, List.filter_map, Function.comp_def, hc]

theorem columnScan_schema {m : Mapping} {tableName alias : String} {t : Table} {c : Column}
    (ht : m.tables.filter (·.name == tableName) = [t])
    (hc : t.columns.filter (·.name == c.name) = [c])
    (nt : validOutputName tableName) (nc : validOutputName c.name) (na : validOutputName alias)
    (off : Nat) (lim : Option Nat) :
    (Select.mk false [(.col 0 0 c.name, alias)] [.item (.table tableName)] [] none [] off lim).outputSchema m [] =
      some [(alias, OutputType.ofTy c.type)] := by
  change (do
    guard ([alias].all validOutputName && decide [alias].Nodup)
    guard true
    let level ← fromColumns m [] [] [.item (.table tableName)]
    checkExprs m [level] true []
    pure ()
    projectionTypes m [level] [(.col 0 0 c.name, alias)]) = _
  simp only [singleTableColumns ht nt]
  simp [na, guard, checkExprs, projectionTypes, singleColumnType hc nc]

theorem checkExprs_true_cons (m : Mapping) (s : TypeStack) (rest : List Expr) :
    checkExprs m s true (.lit (.bool true) :: rest) = checkExprs m s true rest := rfl

theorem checkExprs_and_cons (m : Mapping) (s : TypeStack) (a b : Expr) (rest : List Expr) :
    checkExprs m s true (.and a b :: rest) = checkExprs m s true (a :: b :: rest) := by
  change (do
    let t ← (do
      guard ((← a.outputType m s).isPredicate && (← b.outputType m s).isPredicate)
      return OutputType.boolean)
    guard (!true || t.isPredicate)
    checkExprs m s true rest) =
    (do
      let ta ← a.outputType m s
      guard (!true || ta.isPredicate)
      let tb ← b.outputType m s
      guard (!true || tb.isPredicate)
      checkExprs m s true rest)
  cases ha : a.outputType m s with
  | none => rfl
  | some ta =>
    cases hb : b.outputType m s with
    | none =>
      cases ta <;> simp [ha, hb, guard, OutputType.isPredicate, Option.bind]
    | some tb =>
      cases ta <;> cases tb <;> rfl

theorem Select.outputSchema_filter_congr (m : Mapping) (outer : TypeStack)
    (d items froms f₁ f₂ grp ord off lim)
    (h : ∀ s, checkExprs m s true f₁ = checkExprs m s true f₂) :
    (Select.mk d items froms f₁ grp ord off lim).outputSchema m outer =
    (Select.mk d items froms f₂ grp ord off lim).outputSchema m outer := by
  cases grp with
  | none =>
    change (do
      let names := items.map Prod.snd
      guard (names.all validOutputName && decide names.Nodup)
      guard (ord.all fun k => k.1 < names.length && k.2.2 != .providerDefined)
      let level ← fromColumns m outer [] froms
      let s := outer ++ [level]
      checkExprs m s true f₁
      pure ()
      projectionTypes m s items) =
      (do
      let names := items.map Prod.snd
      guard (names.all validOutputName && decide names.Nodup)
      guard (ord.all fun k => k.1 < names.length && k.2.2 != .providerDefined)
      let level ← fromColumns m outer [] froms
      let s := outer ++ [level]
      checkExprs m s true f₂
      pure ()
      projectionTypes m s items)
    dsimp only
    cases h1 : (items.map Prod.snd).all validOutputName && decide (items.map Prod.snd).Nodup
    · simp only [guard, h1, Bool.false_eq_true, if_false]; rfl
    · cases h2 : ord.all fun k => k.1 < (items.map Prod.snd).length && k.2.2 != .providerDefined
      · simp only [guard, h1, h2, Bool.false_eq_true, if_true, if_false]; rfl
      · cases h3 : fromColumns m outer [] froms with
        | none => simp only [guard, h1, h2, h3, if_true]; rfl
        | some level => simp [guard, h1, h2, h3, h]
  | some keys =>
    change (do
      let names := items.map Prod.snd
      guard (names.all validOutputName && decide names.Nodup)
      guard (ord.all fun k => k.1 < names.length && k.2.2 != .providerDefined)
      let level ← fromColumns m outer [] froms
      let s := outer ++ [level]
      checkExprs m s true f₁
      checkExprs m s false keys
      projectionTypes m s items) =
      (do
      let names := items.map Prod.snd
      guard (names.all validOutputName && decide names.Nodup)
      guard (ord.all fun k => k.1 < names.length && k.2.2 != .providerDefined)
      let level ← fromColumns m outer [] froms
      let s := outer ++ [level]
      checkExprs m s true f₂
      checkExprs m s false keys
      projectionTypes m s items)
    dsimp only
    cases h1 : (items.map Prod.snd).all validOutputName && decide (items.map Prod.snd).Nodup
    · simp only [guard, h1, Bool.false_eq_true, if_false]; rfl
    · cases h2 : ord.all fun k => k.1 < (items.map Prod.snd).length && k.2.2 != .providerDefined
      · simp only [guard, h1, h2, Bool.false_eq_true, if_true, if_false]; rfl
      · cases h3 : fromColumns m outer [] froms with
        | none => simp only [guard, h1, h2, h3, if_true]; rfl
        | some level => simp [guard, h1, h2, h3, h]

theorem Select.outputSchema_unionAll_congr (m : Mapping) (outer : TypeStack)
    (names : List String) (a₁ a₂ b₁ b₂ : Select)
    (ha : a₁.outputSchema m outer = a₂.outputSchema m outer)
    (hb : b₁.outputSchema m outer = b₂.outputSchema m outer) :
    (Select.unionAll names a₁ b₁).outputSchema m outer =
    (Select.unionAll names a₂ b₂).outputSchema m outer := by
  change (do
    let left ← a₁.outputSchema m outer
    let right ← b₁.outputSchema m outer
    guard (names == left.map Prod.fst)
    return names.zip (← mergeOutputs (left.map Prod.snd) (right.map Prod.snd))) =
    (do
    let left ← a₂.outputSchema m outer
    let right ← b₂.outputSchema m outer
    guard (names == left.map Prod.fst)
    return names.zip (← mergeOutputs (left.map Prod.snd) (right.map Prod.snd)))
  rw [ha, hb]

end CypherLean.Sql
