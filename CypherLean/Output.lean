import CypherLean.Sql

/-! Static result contracts for the SQL IR emitted by the lowerer. -/
namespace CypherLean.Sql

/-- Type families used for positional compatibility. Numeric types remain distinct.
A bare NULL can acquire the type of the other union operand. -/
inductive OutputType where
  | nullLit | int64 | decimal | double | text | boolean | date | timestamp | array (elem : OutputType)
  deriving DecidableEq, Repr

namespace OutputType

def ofTy : Ty → OutputType
  | .int64 => .int64
  | .double => .double
  | .decimal12_2 => .decimal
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

def isPredicate (t : OutputType) : Bool := t == .boolean || t == .nullLit

private def commonOperand (a b : OutputType) : Option OutputType :=
  if (a == .int64 && b == .decimal) || (a == .decimal && b == .int64)
  then some .decimal else a.merge b

end OutputType

abbrev OutputSchema := List (String × OutputType)
private abbrev TypeLevel := List OutputSchema
private abbrev TypeStack := List TypeLevel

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

mutual
def Expr.outputType (m : Mapping) (s : TypeStack) : Expr → Option OutputType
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
    let _ ← OutputType.commonOperand (← a.outputType m s) (← b.outputType m s)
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
    let _ ← q.outputSchema m s
    return .boolean
  | .size a => do
    let .array _ ← a.outputType m s | none
    return .int64
  | .countStar => some .int64
  | .arith op a b => do
    let t ← OutputType.commonOperand (← a.outputType m s) (← b.outputType m s)
    guard t.isNumeric
    if op == .div || op == .mod then
      guard ((match b with
        | .lit (.int n) => n != 0
        | .lit (.float bits) => bits % (2^63) != 0
        | _ => false) = true)
    return t
  | .abs a => do
    let t ← a.outputType m s
    guard t.isNumeric
    return t
  | .strPred _ a b => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    guard ((ta == .text || ta == .nullLit) && (tb == .text || tb == .nullLit))
    return .boolean
  | .fn name xs => fnOutputType m s name xs
  | .array xs => do return .array (← arrayType m s xs .nullLit).resolved
  | .caseWhen arms e => do
    return (← armType m s arms (← e.outputType m s)).resolved
  | .agg fn e => do
    let t ← e.outputType m s
    match fn with
    | .countStar => none
    | .count | .countDistinct => return .int64
    | .sum | .avg =>
      guard t.isNumeric
      return if t == .int64 then .decimal else t
    | .min | .max =>
      guard (t.isNumeric || t == .text || t == .date || t == .timestamp)
      return t
    | .collect =>
      guard (t != .nullLit)
      return .array t
  | .sub q => do
    let [(_, t)] ← q.outputSchema m s | none
    return t.resolved

private def arrayType (m : Mapping) (s : TypeStack) : List Expr → OutputType → Option OutputType
  | [], t => some t
  | e :: es, t => do
    let u ← e.outputType m s
    if let .array _ := u then none else arrayType m s es (← t.merge u)

private def coalesceType (m : Mapping) (s : TypeStack) : List Expr → OutputType → Option OutputType
  | [], t => some t.resolved
  | e :: es, t => do
    let u ← e.outputType m s
    coalesceType m s es (← t.merge u)

private def fnOutputType (m : Mapping) (s : TypeStack) (name : String) (xs : List Expr) : Option OutputType :=
  match name, xs with
  | "pi", [] | "e", [] | "rand", [] => some .double
  | "tolower", [a] | "toupper", [a] | "trim", [a] | "ltrim", [a] | "rtrim", [a] | "reverse", [a] => do
    let t ← a.outputType m s
    guard (t == .text || t == .nullLit)
    return .text
  | "left", [a, b] | "right", [a, b] | "substring", [a, b] => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    guard ((ta == .text || ta == .nullLit) && (tb == .int64 || tb == .nullLit))
    return .text
  | "substring", [a, b, c] => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    let tc ← c.outputType m s
    guard ((ta == .text || ta == .nullLit) && (tb == .int64 || tb == .nullLit) && (tc == .int64 || tc == .nullLit))
    return .text
  | "replace", [a, b, c] => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    let tc ← c.outputType m s
    guard ((ta == .text || ta == .nullLit) && (tb == .text || tb == .nullLit) && (tc == .text || tc == .nullLit))
    return .text
  | "split", [a, b] => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    guard ((ta == .text || ta == .nullLit) && (tb == .text || tb == .nullLit))
    return .array .text
  | "regex_match", [a, b] | "regexp_full_match", [a, b] => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    guard ((ta == .text || ta == .nullLit) && (tb == .text || tb == .nullLit))
    return .boolean
  | "ceil", [a] | "floor", [a] | "round", [a] | "sqrt", [a] | "exp", [a] | "log", [a] | "log10", [a]
  | "sin", [a] | "cos", [a] | "tan", [a] | "cot", [a] | "asin", [a] | "acos", [a] | "atan", [a]
  | "degrees", [a] | "radians", [a] | "haversin", [a] => do
    let t ← a.outputType m s
    guard (t.isNumeric || t == .nullLit)
    return .double
  | "sign", [a] => do
    let t ← a.outputType m s
    guard (t.isNumeric || t == .nullLit)
    return .int64
  | "isnan", [a] => do
    let t ← a.outputType m s
    guard (t.isNumeric || t == .nullLit)
    return .boolean
  | "negate", [a] => do
    let t ← a.outputType m s
    guard (t.isNumeric || t == .nullLit)
    return t
  | "atan2", [a, b] | "pow", [a, b] | "power", [a, b] => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    guard ((ta.isNumeric || ta == .nullLit) && (tb.isNumeric || tb == .nullLit))
    return .double
  | "round", [a, b] => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    guard ((ta.isNumeric || ta == .nullLit) && (tb == .int64 || tb == .nullLit))
    return .double
  | "cypher_convert.tostring", [a] => do
    let _ ← a.outputType m s
    return .text
  | "cypher_convert.tointeger", [a] => do
    let t ← a.outputType m s
    guard (t.isNumeric || t == .text || t == .nullLit)
    return .int64
  | "cypher_convert.tofloat", [a] => do
    let t ← a.outputType m s
    guard (t.isNumeric || t == .text || t == .nullLit)
    return .double
  | "cypher_convert.toboolean", [a] => do
    let t ← a.outputType m s
    guard (t == .boolean || t == .text || t == .nullLit)
    return .boolean
  | "cypher_range", [a, b] => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    guard ((ta == .int64 || ta == .nullLit) && (tb == .int64 || tb == .nullLit))
    return .array .int64
  | "cypher_range", [a, b, c] => do
    let ta ← a.outputType m s
    let tb ← b.outputType m s
    let tc ← c.outputType m s
    guard ((ta == .int64 || ta == .nullLit) && (tb == .int64 || tb == .nullLit) && (tc == .int64 || tc == .nullLit))
    return .array .int64
  | "head", [a] | "last", [a] => do
    let .array t ← a.outputType m s | none
    return t
  | "tail", [a] => do
    let .array t ← a.outputType m s | none
    return .array t
  | "isempty", [a] => do
    let t ← a.outputType m s
    match t with
    | .array _ | .text | .nullLit => return .boolean
    | _ => none
  | "cypher_coalesce", e :: es => do
    let t ← e.outputType m s
    coalesceType m s es t
  | _, _ => none

private def armType (m : Mapping) (s : TypeStack) : List (Expr × Expr) → OutputType → Option OutputType
  | [], t => some t
  | (c, v) :: vs, t => do
    guard (← c.outputType m s).isPredicate
    armType m s vs (← t.merge (← v.outputType m s))

private def itemColumns (m : Mapping) (outer : TypeStack) (level : TypeLevel) : Item → Option OutputSchema
  | .table n => do
    guard (validOutputName n)
    let table ← lookupUnique m.tables (·.name == n)
    return table.columns.map fun c => (c.name, OutputType.ofTy c.type)
  | .derived q => do
    return (← q.outputSchema m outer).map fun (n, t) => (n, t.resolved)
  | .unnest e => do
    let .array t ← e.outputType m (outer ++ [level]) | none
    return [("value", t)]
  | .lateral q => do
    return (← q.outputSchema m (outer ++ [level])).map fun (n, t) => (n, t.resolved)
  | .recTrail et near far eid tt tk tc _ sk sc prior => do
    guard (validOutputName et && validOutputName tt)
    let etab ← lookupUnique m.tables (·.name == et)
    let ttab ← lookupUnique m.tables (·.name == tt)
    guard (near.all fun c => etab.columns.any (·.name == c))
    guard (far.all fun c => etab.columns.any (·.name == c))
    guard (eid.all fun c => etab.columns.any (·.name == c))
    guard (tk.all fun c => ttab.columns.any (·.name == c))
    let s := outer ++ [level]
    checkExprs m s false sk
    checkNamedExprs m s sc
    checkExprLists m s prior
    tc.mapM fun c => do
      guard (validOutputName ("t." ++ c))
      let col ← lookupUnique ttab.columns (·.name == c)
      return ("t." ++ c, OutputType.ofTy col.type)

private def extendItems (m : Mapping) (outer : TypeStack) (level : TypeLevel) : List Item → Option TypeLevel
  | [] => some level
  | i :: rest => do extendItems m outer (level ++ [← itemColumns m outer level i]) rest

private def fromColumns (m : Mapping) (outer : TypeStack) (level : TypeLevel) : List From → Option TypeLevel
  | [] => some level
  | .item i :: rest => do fromColumns m outer (level ++ [← itemColumns m outer level i]) rest
  | .leftJoin items on :: rest => do
    let joined ← extendItems m outer level items
    guard (← on.outputType m (outer ++ [joined])).isPredicate
    fromColumns m outer joined rest

def checkExprs (m : Mapping) (s : TypeStack) (predicate : Bool) : List Expr → Option Unit
  | [] => some ()
  | e :: es => do
    let t ← e.outputType m s
    guard (!predicate || t.isPredicate)
    checkExprs m s predicate es

private def checkNamedExprs (m : Mapping) (s : TypeStack) : List (String × Expr) → Option Unit
  | [] => some ()
  | (_, e) :: rest => do
    let _ ← e.outputType m s
    checkNamedExprs m s rest

private def checkExprLists (m : Mapping) (s : TypeStack) : List (List Expr) → Option Unit
  | [] => some ()
  | xs :: rest => do
    checkExprs m s false xs
    checkExprLists m s rest

private def projectionTypes (m : Mapping) (s : TypeStack) : List (Expr × String) → Option OutputSchema
  | [] => some []
  | (e, n) :: rest => do return (n, ← e.outputType m s) :: (← projectionTypes m s rest)

def Select.outputSchema (m : Mapping) (outer : TypeStack) : Select → Option OutputSchema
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

def Select.outputNames : Select → List String
  | .mk _ items .. => items.map Prod.snd
  | .unionAll names .. => names


/-- Check each SELECT and set operation in the outer result tree. -/
def checkOutput (m : Mapping) : Select → Except String Unit
  | q@(.mk _ items _ _ _ ord _ _) => do
    let names := items.map Prod.snd
    ensure (names.all validOutputName) "invalid PostgreSQL output column name"
    ensure names.Nodup "duplicate output column name"
    ensure (ord.all fun k => k.1 < names.length) "ORDER BY ordinal outside output columns"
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
