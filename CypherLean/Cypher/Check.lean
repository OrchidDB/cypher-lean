import CypherLean.Cypher.Semantics

/-!
# Static semantics: which queries are well-formed

openCypher rejects some queries before running them. `check` decides this and
names the error as the TCK does (`VariableTypeConflict`, `UndefinedVariable`,
…). A query that passes `check` is *well-formed*; `elaboration_complete` is
stated for exactly these queries.

The checker tracks the variables in scope and what kind of value each holds.
-/

namespace CypherLean.Cypher

/-- What a variable statically holds. `scalar` is a boolean, number or
string; `any` is unknown (including `null`). -/
inductive Kind where
  | node | rel | relList | path | map | list | scalar | bool | str | any
  deriving DecidableEq, Repr, Inhabited

abbrev Scope := List (String × Kind)

/-- A compile-time error, named as in the TCK. -/
abbrev CheckResult (α : Type) := Except String α

/-- Procedure signatures: input names, input type strings, and output field names. -/
abbrev ProcSigs := String → Option (List String × List String × List String)

def knownFunctions : List String :=
  ["coalesce", "exists", "head", "last", "tail", "size", "length", "reverse", "range", "id",
   "labels", "type", "properties", "keys", "startnode", "endnode", "nodes", "relationships",
   "toboolean", "tointeger", "tofloat", "tostring", "abs", "sign", "ceil", "floor", "round",
   "sqrt", "exp", "log", "log10", "sin", "cos", "tan", "cot", "asin", "acos", "atan", "atan2",
   "degrees", "radians", "haversin", "e", "pi", "rand", "tolower", "toupper", "trim", "ltrim",
   "rtrim", "left", "right", "substring", "replace", "split",
   "date", "datetime", "localdatetime", "time", "localtime", "duration"] ++ aggregateNames

def Scope.kind? (sc : Scope) (x : String) : Option Kind := sc.lookup x

def Scope.add (sc : Scope) (x : String) (k : Kind) : Scope := (sc.filter (·.1 != x)) ++ [(x, k)]

/-- `v.k.…` as a path of names, to compare grouping expressions. -/
def Expr.simplePath? : Expr → Option (List String)
  | .var x => some [x]
  | .prop t k => (t.simplePath?).map (· ++ [k])
  | _ => none

def Literal.key : Literal → String
  | .null => "null" | .bool b => s!"b{b}" | .int i => s!"i{i}"
  | .float f => s!"f{f.toBits}" | .string t => s!"s{t.quote}"

mutual
/-- A canonical rendering: two expressions are the same expression iff their
keys are equal. Patterns and subqueries are not compared (they never match). -/
def Expr.key : Expr → String
  | .lit l => l.key
  | .param n => s!"${n}"
  | .var x => s!"v{x.quote}"
  | .list xs => s!"[{Expr.keys xs}]"
  | .map es => s!"\{{Expr.keyEntries es}}"
  | .prop t k => s!"({t.key}).{k.quote}"
  | .hasLabels t ls => s!"({t.key}):{ls}"
  | .index a b => s!"({a.key})[{b.key}]"
  | .slice t lo hi => s!"({t.key})[{Expr.keyOpt lo}..{Expr.keyOpt hi}]"
  | .not e => s!"not({e.key})" | .neg e => s!"neg({e.key})" | .pos e => s!"pos({e.key})"
  | .and a b => s!"and({a.key},{b.key})" | .or a b => s!"or({a.key},{b.key})"
  | .xor a b => s!"xor({a.key},{b.key})"
  | .cmp a rest => s!"cmp({a.key}{Expr.keyCmp rest})"
  | .arith op a b => s!"{repr op}({a.key},{b.key})"
  | .inList a b => s!"in({a.key},{b.key})"
  | .strPred op a b => s!"{repr op}({a.key},{b.key})"
  | .isNull e => s!"isnull({e.key})" | .isNotNull e => s!"isnotnull({e.key})"
  | .caseSimple s arms d => s!"case({s.key};{Expr.keyArms arms};{Expr.keyOpt d})"
  | .caseGeneric arms d => s!"case(;{Expr.keyArms arms};{Expr.keyOpt d})"
  | .countStar => "count(*)"
  | .fn n d args => s!"{n.toLower}({d};{Expr.keys args})"
  | .listComp v c p e => s!"lc({v.quote};{c.key};{Expr.keyOpt p};{Expr.keyOpt e})"
  | .quant q v c p => s!"{repr q}({v.quote};{c.key};{p.key})"
  | .reduce a i v c st => s!"reduce({a.quote};{i.key};{v.quote};{c.key};{st.key})"
  | .patternComp .. | .patternPred _ | .exists _ => "<pattern>"

def Expr.keyOpt : Option Expr → String
  | some e => e.key
  | none => "_"

def Expr.keys : List Expr → String
  | [] => ""
  | e :: es => e.key ++ "," ++ Expr.keys es

def Expr.keyEntries : List (String × Expr) → String
  | [] => ""
  | (k, e) :: es => k.quote ++ ":" ++ e.key ++ "," ++ Expr.keyEntries es

def Expr.keyArms : List (Expr × Expr) → String
  | [] => ""
  | (a, b) :: es => a.key ++ "=>" ++ b.key ++ "," ++ Expr.keyArms es

def Expr.keyCmp : List (CmpOp × Expr) → String
  | [] => ""
  | (op, e) :: es => s!"{repr op}{e.key}," ++ Expr.keyCmp es
end

/-- Where an expression may sit, for the aggregation rules. -/
inductive Ctx where
  /-- No aggregates allowed (WHERE, patterns, UNWIND, procedure arguments …). -/
  | plain
  /-- Inside an aggregating projection item, outside any aggregate. -/
  | aggItem (keys : List (List String))
  /-- Inside an aggregate's argument: no nested aggregates. -/
  | inAgg
  /-- ORDER BY after DISTINCT or aggregation: an expression equal to a
  projected item is covered; aggregates are allowed iff the projection
  aggregates. -/
  | order (covered : List String) (allowAgg : Bool)
  deriving Inhabited

def Ctx.covers : Ctx → Expr → Bool
  | .order cov _, e => cov.contains e.key
  | _, _ => false

/-- Literal values that can never be a truth value. -/
def Expr.notBoolean : Expr → Bool
  | .lit (.int _) | .lit (.float _) | .lit (.string _) | .list _ | .map _ => true
  | _ => false

/-- What a projected expression statically is. -/
def staticKind (sc : Scope) : Expr → Kind
  | .var x => (sc.kind? x).getD .any
  | .lit .null => .any
  | .lit (.bool _) | .cmp .. | .and .. | .or .. | .xor .. | .not _ | .isNull _ | .isNotNull _
  | .inList .. | .strPred .. | .quant .. | .patternPred _ | .exists _ => .bool
  | .lit (.string _) => .str
  | .lit _ | .countStar => .scalar
  | .list _ | .listComp .. | .patternComp .. => .list
  | .map _ => .map
  | _ => .any

/-- Element kind of a literal list when all elements share a known non-numeric kind. -/
def listElemKind : Expr → Kind
  | .list [] => .any
  | .list xs =>
    if xs.all (fun | .lit (.string _) => true | _ => false) then .str
    else if xs.all (fun | .lit (.bool _) => true | _ => false) then .bool
    else .any
  | _ => .any

/-- Whether a literal expression conflicts with a declared procedure parameter type. -/
def badProcArgType (ty : String) (e : Expr) : Bool :=
  let t := ty.trim.toUpper
  let base := if t.endsWith "?" then t.dropRight 1 else t
  match base, e with
  | "INTEGER", .lit (.bool _) | "INTEGER", .lit (.string _) | "INTEGER", .lit (.float _) => true
  | "FLOAT", .lit (.bool _) | "FLOAT", .lit (.string _) => true
  | "STRING", .lit (.bool _) | "STRING", .lit (.int _) | "STRING", .lit (.float _) => true
  | "BOOLEAN", .lit (.int _) | "BOOLEAN", .lit (.float _) | "BOOLEAN", .lit (.string _) => true
  | _, _ => false

/-- Kinds an argument may not have, per function. -/
def badArgKind (fn : String) (k : Kind) : Bool :=
  let k : Kind := match k with | .bool | .str => .scalar | k => k
  match fn, k with
  | "type", .node | "type", .path | "type", .scalar | "type", .map | "type", .list => true
  | "length", .node | "length", .rel | "length", .scalar | "length", .map => true
  | "size", .path | "size", .node | "size", .rel | "size", .map => true
  | "labels", .path | "labels", .rel | "labels", .scalar | "labels", .list | "labels", .map => true
  | "properties", .scalar | "properties", .list | "properties", .path => true
  | "nodes", .node | "nodes", .rel | "nodes", .scalar | "nodes", .map => true
  | "relationships", .node | "relationships", .rel | "relationships", .scalar => true
  | _, _ => false

/-- SKIP and LIMIT take a constant, non-negative integer. -/
def checkWindow : Option Expr → CheckResult Unit
  | none => pure ()
  | some (.lit (.int i)) => if i < 0 then throw "NegativeIntegerArgument" else pure ()
  | some (.lit (.float _)) => throw "InvalidArgumentType"
  | some _ => pure ()

def temporalFunction (n : String) : Bool :=
  ["date", "datetime", "localdatetime", "time", "localtime", "duration"].any fun t =>
    n == t || (n.startsWith (t ++ "."))

/-- Operands of boolean operators that are statically not booleans. -/
def boolOperand (e : Expr) : CheckResult Unit :=
  if e.notBoolean then throw "InvalidArgumentType" else pure ()

def boolOperandIn (sc : Scope) (e : Expr) : CheckResult Unit := do
  boolOperand e
  match e with
  | .var x => match sc.kind? x with
    | some .node | some .rel | some .path | some .relList | some .map | some .list =>
      throw "InvalidArgumentType"
    | _ => pure ()
  | _ => pure ()

mutual
def checkE (sc : Scope) (cx : Ctx) (e : Expr) : CheckResult Unit :=
  match cx.covers e with
  | true => pure ()
  | false =>
  match e with
  | .lit (.float f) =>
    if f.isInf then throw "FloatingPointOverflow" else pure ()
  | .lit (.int i) =>
    if Value.int64Min ≤ i ∧ i ≤ Value.int64Max then pure () else throw "IntegerOverflow"
  | .lit _ | .param _ => pure ()
  | .var x => do
    if (sc.kind? x).isNone then throw "UndefinedVariable"
    match cx with
    | .aggItem keys => if keys.contains [x] then pure () else throw "AmbiguousAggregationExpression"
    | _ => pure ()
  | .prop t k => do
    match staticKind sc t with
    | .scalar | .bool | .str | .list | .path | .relList => throw "InvalidArgumentType"
    | _ => pure ()
    match cx, (Expr.prop t k).simplePath? with
    | .aggItem keys, some p =>
      if keys.contains p then checkE sc .plain t else checkE sc cx t
    | _, _ => checkE sc cx t
  | .list xs => checkEs sc cx xs
  | .map es => checkEntries sc cx es
  | .hasLabels t _ => do
    checkE sc cx t
    match t with
    | .var x => if sc.kind? x == some .path then throw "InvalidArgumentType"
    | _ => pure ()
  | .and a b | .or a b | .xor a b => do
    boolOperand a; boolOperand b; checkE sc cx a; checkE sc cx b
  | .inList a b => do
    match staticKind sc b with
    | .scalar | .bool | .str | .map | .node | .rel | .path => throw "InvalidArgumentType"
    | _ => pure ()
    checkE sc cx a; checkE sc cx b
  | .arith op a b => do
    if op != .add then
      match staticKind sc a, staticKind sc b with
      | .str, _ | _, .str | .bool, _ | _, .bool => throw "InvalidArgumentType"
      | _, _ => pure ()
    checkE sc cx a; checkE sc cx b
  | .index a b | .strPred _ a b => do
    checkE sc cx a; checkE sc cx b
  | .slice t lo hi => do checkE sc cx t; checkOptE sc cx lo; checkOptE sc cx hi
  | .not e => do boolOperand e; checkE sc cx e
  | .neg e | .pos e | .isNull e | .isNotNull e => checkE sc cx e
  | .cmp a rest => do checkE sc cx a; checkCmp sc cx rest
  | .caseSimple s arms d => do checkE sc cx s; checkArms sc cx arms; checkOptE sc cx d
  | .caseGeneric arms d => do checkArms sc cx arms; checkOptE sc cx d
  | .countStar => match cx with
    | .aggItem _ | .order _ true => pure ()
    | .inAgg => throw "NestedAggregation"
    | _ => throw "InvalidAggregation"
  | .fn name _ args => do
    let n := name.toLower
    unless knownFunctions.contains n || temporalFunction n do throw "UnknownFunction"
    if n == "size" || n == "head" then
      if let [.patternPred _] := args then throw "UnexpectedSyntax"
    if let [a] := args then
      if badArgKind n (staticKind sc a) then throw "InvalidArgumentType"
    if n == "rand" then
      if let .inAgg := cx then throw "NonConstantExpression"
    if isAggregateName n then
      match cx with
      | .aggItem _ | .order _ true => checkEs sc .inAgg args
      | .inAgg => throw "NestedAggregation"
      | _ => throw "InvalidAggregation"
    else checkEs sc cx args
  | .listComp v c p e => do
    checkE sc cx c
    let sc' := sc.add v (listElemKind c)
    checkOptE sc' (inner cx) p; checkOptE sc' (inner cx) e
  | .quant _ v c p => do checkE sc cx c; checkE (sc.add v (listElemKind c)) (inner cx) p
  | .reduce acc i v c s => do
    checkE sc cx i; checkE sc cx c; checkE ((sc.add acc .any).add v .any) (inner cx) s
  | .patternComp pv pat p e => do
    let sc' ← checkElem sc pat
    let sc' := match pv with | some x => sc'.add x .path | none => sc'
    checkOptE sc' .plain p; checkE sc' (inner cx) e
  | .patternPred pat => do
    let sc' ← checkElem sc pat
    if sc'.length != sc.length then throw "UndefinedVariable"
  | .exists (.pattern parts p) => do
    let sc' ← checkParts sc [] parts
    checkOptE sc'.1 .plain p
  | .exists (.query q) => do
    if q.isUpdating then throw "InvalidClauseComposition"
    let _ ← checkQuery (fun _ => none) [] sc q

/-- Inside a comprehension the aggregation context is kept, except that an
aggregating item's keys no longer cover the new variable. -/
def inner : Ctx → Ctx
  | .aggItem _ | .order _ _ => .plain
  | c => c

def checkOptE (sc : Scope) (cx : Ctx) : Option Expr → CheckResult Unit
  | none => pure ()
  | some e => checkE sc cx e

def checkEs (sc : Scope) (cx : Ctx) : List Expr → CheckResult Unit
  | [] => pure ()
  | e :: es => do checkE sc cx e; checkEs sc cx es

def checkEntries (sc : Scope) (cx : Ctx) : List (String × Expr) → CheckResult Unit
  | [] => pure ()
  | (_, e) :: es => do checkE sc cx e; checkEntries sc cx es

def checkArms (sc : Scope) (cx : Ctx) : List (Expr × Expr) → CheckResult Unit
  | [] => pure ()
  | (a, b) :: es => do checkE sc cx a; checkE sc cx b; checkArms sc cx es

def checkCmp (sc : Scope) (cx : Ctx) : List (CmpOp × Expr) → CheckResult Unit
  | [] => pure ()
  | (_, e) :: es => do checkE sc cx e; checkCmp sc cx es

/-- Pattern properties: a map literal, checked without aggregates. A bare
parameter is not allowed in `MATCH`. -/
def checkProps (sc : Scope) : Option Expr → CheckResult Unit
  | none => pure ()
  | some (.param _) => throw "InvalidParameterUse"
  | some e => checkE sc .plain e

def bindNode (sc : Scope) : NodePat → CheckResult Scope
  | .mk v _ pm => do
    checkProps sc pm
    match v with
    | none => pure sc
    | some x => match sc.kind? x with
      | none => pure (sc.add x .node)
      | some .node | some .any => pure sc
      | some _ => throw "VariableTypeConflict"

/-- Bind a pattern element's variables; `rels` are the relationship variables
already used in this `MATCH`, which may not repeat. -/
def checkChain (sc : Scope) (rels : List String) :
    List (RelPat × NodePat) → CheckResult (Scope × List String)
  | [] => pure (sc, rels)
  | (.mk v _ range _ pm, np) :: rest => do
    checkProps sc pm
    let want := if range.isSome then Kind.relList else Kind.rel
    let (sc, rels) ← match v with
      | none => pure (sc, rels)
      | some x => do
        if rels.contains x then throw "RelationshipUniquenessViolation"
        match sc.kind? x with
        | none => pure (sc.add x want, x :: rels)
        | some k =>
          if k == want || k == .any || (want == .relList && k == .list) then pure (sc, x :: rels)
          else throw "VariableTypeConflict"
    let sc ← bindNode sc np
    checkChain sc rels rest

def checkElem (sc : Scope) : PatternElem → CheckResult Scope
  | .mk start chain => do
    let sc ← bindNode sc start
    pure (← checkChain sc [] chain).1

def checkParts (sc : Scope) (rels : List String) :
    List PatternPart → CheckResult (Scope × List String)
  | [] => pure (sc, rels)
  | .mk pv (.mk start chain) :: rest => do
    if let some p := pv then
      if (sc.kind? p).isSome then throw "VariableAlreadyBound"
    let sc ← bindNode sc start
    let (sc, rels) ← checkChain sc rels chain
    if let some p := pv then
      if (sc.kind? p).isSome then throw "VariableAlreadyBound"
    let sc := match pv with | some p => sc.add p .path | none => sc
    checkParts sc rels rest

def itemKeys : List Item → List (List String)
  | [] => []
  | .mk e name _ :: rest =>
    (if e.hasAgg then [] else (e.simplePath?.toList ++ [[name]])) ++ itemKeys rest

def checkItems (sc : Scope) (agg : Bool) (keys : List (List String)) (isWith : Bool) :
    List Item → CheckResult Unit
  | [] => pure ()
  | .mk e _ explicit :: rest => do
    if let .patternPred _ := e then throw "UnexpectedSyntax"
    if isWith && !explicit && (match e with | .var _ => false | _ => true) then
      throw "NoExpressionAlias"
    if agg && e.hasAgg then checkE sc (.aggItem keys) e else checkE sc .plain e
    checkItems sc agg keys isWith rest

/-- SKIP and LIMIT may not read variables. -/
def checkConst : Option Expr → CheckResult Unit
  | none => pure ()
  | some e => match checkE [] .plain e with
    | .error "UndefinedVariable" => throw "NonConstantExpression"
    | r => r

def checkOrder (sc : Scope) (cx : Ctx) : List (Expr × SortDir) → CheckResult Unit
  | [] => pure ()
  | (e, _) :: rest => do checkE sc cx e; checkOrder sc cx rest

def exprHasKey (ks : List String) (e : Expr) : Bool :=
  if ks.contains e.key then true
  else match e with
    | .prop t _ | .hasLabels t _ | .not t | .neg t | .pos t | .isNull t | .isNotNull t =>
      exprHasKey ks t
    | .index a b | .and a b | .or a b | .xor a b | .arith _ a b | .inList a b | .strPred _ a b =>
      exprHasKey ks a || exprHasKey ks b
    | .slice t lo hi =>
      exprHasKey ks t || exprHasKeyOpt ks lo || exprHasKeyOpt ks hi
    | .list xs => exprHasKeyList ks xs
    | .map es => exprHasKeyEntries ks es
    | .cmp a rest => exprHasKey ks a || exprHasKeyCmp ks rest
    | .caseSimple s arms d =>
      exprHasKey ks s || exprHasKeyArms ks arms || exprHasKeyOpt ks d
    | .caseGeneric arms d =>
      exprHasKeyArms ks arms || exprHasKeyOpt ks d
    | .fn _ _ args => exprHasKeyList ks args
    | _ => false

def exprHasKeyOpt (ks : List String) : Option Expr → Bool
  | none => false
  | some e => exprHasKey ks e

def exprHasKeyList (ks : List String) : List Expr → Bool
  | [] => false
  | e :: es => exprHasKey ks e || exprHasKeyList ks es

def exprHasKeyEntries (ks : List String) : List (String × Expr) → Bool
  | [] => false
  | (_, e) :: es => exprHasKey ks e || exprHasKeyEntries ks es

def exprHasKeyCmp (ks : List String) : List (CmpOp × Expr) → Bool
  | [] => false
  | (_, e) :: es => exprHasKey ks e || exprHasKeyCmp ks es

def exprHasKeyArms (ks : List String) : List (Expr × Expr) → Bool
  | [] => false
  | (a, b) :: es => exprHasKey ks a || exprHasKey ks b || exprHasKeyArms ks es

def checkOrderAgg (projected : Scope) (cov simpleCov compoundCov : List String) (agg : Bool) :
    List (Expr × SortDir) → CheckResult Unit
  | [] => pure ()
  | (oe, _) :: rest => do
    if agg && oe.hasAgg && !cov.contains oe.key then
      if exprHasKey compoundCov oe then
        throw "AmbiguousAggregationExpression"
      else
        checkE projected (.order simpleCov true) oe
    else
      checkE projected (.order cov agg) oe
    checkOrderAgg projected cov simpleCov compoundCov agg rest

/-- The scope after a projection. -/
def checkProjection (sc : Scope) (isWith allowEmptyStar : Bool) : Projection → CheckResult Scope
  | .mk distinct star items order skip limit => do
    if star && sc.isEmpty && !allowEmptyStar then throw "NoVariablesInScope"
    let names := items.map fun | .mk _ n _ => n
    if names.length != names.eraseDups.length then throw "ColumnNameConflict"
    let agg := itemsAgg items
    let kindOf : Expr → Kind := staticKind sc
    let projected : Scope := (if star then sc else []) ++ items.map fun | .mk e n _ => (n, kindOf e)
    let projected := projected.foldl (fun (acc : Scope) (x, k) => Scope.add acc x k) []
    -- Check ambiguous aggregation in ORDER BY before NoExpressionAlias
    if agg then
      let cov := items.map (·.expr.key)
      let compoundCov := items.filterMap fun
        | .mk e _ _ => if !e.hasAgg && e.simplePath?.isNone then some e.key else none
      for (oe, _) in order do
        if oe.hasAgg && !cov.contains oe.key && exprHasKey compoundCov oe then
          throw "AmbiguousAggregationExpression"
    checkItems sc agg (itemKeys items) isWith items
    -- ORDER BY: after DISTINCT or aggregation only the projected columns, and
    -- expressions equal to projected items, are visible
    if agg || distinct then
      let cov := items.map (·.expr.key)
      let compoundCov := items.filterMap fun
        | .mk e _ _ => if !e.hasAgg && e.simplePath?.isNone then some e.key else none
      let simpleCov := items.filterMap fun
        | .mk e _ _ => if e.hasAgg || e.simplePath?.isSome then some e.key else none
      checkOrderAgg projected cov simpleCov compoundCov agg order
    else
      checkOrder (projected.foldl (fun (acc : Scope) (x, k) => Scope.add acc x k) sc) .plain order
    checkWindow skip
    checkWindow limit
    checkConst skip
    checkConst limit
    pure projected

def checkWriteNode (input sc : Scope) (allowBound : Bool) : NodePat → CheckResult Scope
  | .mk v labels props => do
    if let some x := v then
      if let some kind := sc.kind? x then
        unless allowBound && labels.isEmpty && props.isNone do throw "VariableAlreadyBound"
        unless kind == .node || kind == .any do throw "VariableTypeConflict"
        return sc
    checkProps input props
    pure (v.elim sc (sc.add · .node))

def checkWriteChain (input sc : Scope) (merge : Bool) :
    List (RelPat × NodePat) → CheckResult Scope
  | [] => pure sc
  | (.mk v types range dir props, node) :: chain => do
    if v.any (fun name => (sc.kind? name).isSome) then throw "VariableAlreadyBound"
    unless types.length == 1 do throw "NoSingleRelationshipType"
    if range.isSome then throw "CreatingVarLength"
    if !merge && (match dir with | .both => true | _ => false) then
      throw "RequiresDirectedRelationship"
    checkProps input props
    let sc := v.elim sc (sc.add · .rel)
    checkWriteChain input (← checkWriteNode input sc true node) merge chain

def checkWritePart (input sc : Scope) (merge : Bool) : PatternPart → CheckResult Scope
  | .mk path (.mk start chain) => do
    let sc ← checkWriteNode input sc (!chain.isEmpty) start
    let out ← checkWriteChain input sc merge chain
    if let some p := path then
      if (out.kind? p).isSome then throw "VariableAlreadyBound"
      return out.add p .path
    pure out

def checkCreateParts (input sc : Scope) : List PatternPart → CheckResult Scope
  | [] => pure sc
  | part :: rest => do checkCreateParts input (← checkWritePart input sc false part) rest

def checkSetItems (sc : Scope) : List SetItem → CheckResult Unit
  | [] => pure ()
  | .property v _ value :: rest | .properties v _ value :: rest => do
    let some kind := sc.kind? v | throw "UndefinedVariable"
    unless kind == .node || kind == .rel || kind == .any do throw "InvalidArgumentType"
    checkE sc .plain value
    checkSetItems sc rest
  | .labels v _ :: rest => do
    let some kind := sc.kind? v | throw "UndefinedVariable"
    unless kind == .node || kind == .any do throw "InvalidArgumentType"
    checkSetItems sc rest

def checkRemoveItems (sc : Scope) (items : List RemoveItem) : CheckResult Unit :=
  items.forM fun item => do
    let (v, labels) := match item with
      | .property v _ => (v, false)
      | .labels v _ => (v, true)
    let some kind := sc.kind? v | throw "UndefinedVariable"
    unless kind == .node || (!labels && kind == .rel) || kind == .any do throw "InvalidArgumentType"

def checkDeleteTargets (sc : Scope) : List Expr → CheckResult Unit
  | [] => pure ()
  | e :: rest => do
    match e with
    | .hasLabels .. => throw "InvalidDelete"
    | .arith _ (.lit _) (.lit _) | .neg (.lit _) | .pos (.lit _) => throw "InvalidArgumentType"
    | _ => match staticKind sc e with
      | .node | .rel | .path | .any => pure ()
      | _ => throw "InvalidArgumentType"
    checkE sc .plain e
    checkDeleteTargets sc rest

def checkClause (procs : ProcSigs) (paramNames : List String) (sc : Scope)
    (last afterUpdate : Bool) : Clause → CheckResult Scope
  | .match _ parts pred => do
    let (sc, _) ← checkParts sc [] parts
    if let some p := pred then boolOperandIn sc p
    checkOptE sc .plain pred
    pure sc
  | .unwind e v => do
    checkE sc .plain e
    if (sc.kind? v).isSome then throw "VariableAlreadyBound"
    pure (sc.add v .any)
  | .call proc args yields pred => do
    match args with
    | some as => checkEs sc .plain as
    | none => pure ()
    match procs proc.toLower with
    | none => throw "ProcedureNotFound"
    | some (ins, inTypes, outs) =>
      match args with
      | some as =>
        if as.length != ins.length then throw "InvalidNumberOfArguments"
        for (a, ty) in as.zip inTypes do
          if badProcArgType ty a then throw "InvalidArgumentType"
      | none =>
        for inp in ins do
          unless paramNames.contains inp do throw "MissingParameter"
      let bound ← match yields with
        | some ys => do
          for (f, _) in ys do
            unless outs.contains f do throw "UndefinedVariable"
          pure (ys.map (·.2))
        | none => pure (if last then outs else [])
      if bound.length != bound.eraseDups.length then throw "VariableAlreadyBound"
      for x in bound do
        if (sc.kind? x).isSome then throw "VariableAlreadyBound"
      let sc := bound.foldl (fun (acc : Scope) x => Scope.add acc x .any) sc
      checkOptE sc .plain pred
      pure sc
  | .with proj pred => do
    let out ← checkProjection sc true afterUpdate proj
    if let some p := pred then boolOperand p
    -- WHERE sees the projected columns and, unless the projection
    -- aggregates, the variables before it
    let visible := if itemsAgg proj.items then out
      else out.foldl (fun (acc : Scope) (x, k) => Scope.add acc x k) sc
    checkOptE visible .plain pred
    pure out
  | .return proj => checkProjection sc false false proj
  | .merge pattern onCreate onMatch => do
    let out ← checkWritePart sc sc true pattern
    checkSetItems out onCreate
    checkSetItems out onMatch
    pure (if last then [] else out)
  | .set items => do
    checkSetItems sc items
    pure (if last then [] else sc)
  | .remove items => do
    checkRemoveItems sc items
    pure (if last then [] else sc)
  | .create parts => do
    let out ← checkCreateParts sc sc parts
    pure (if last then [] else out)
  | .delete exprs _ => do
    checkDeleteTargets sc exprs
    pure (if last then [] else sc)

def checkClauses (procs : ProcSigs) (paramNames : List String) (sc : Scope)
    (afterUpdate : Bool) : List Clause → CheckResult Scope
  | [] => pure sc
  | [c] => checkClause procs paramNames sc true afterUpdate c
  | c :: cs => do
    if let .return _ := c then throw "InvalidClauseComposition"
    checkClauses procs paramNames (← checkClause procs paramNames sc false afterUpdate c) c.isUpdating cs

def checkUnions (procs : ProcSigs) (paramNames : List String) (sc : Scope) (cols : List String) :
    List (Bool × List Clause) → CheckResult Unit
  | [] => pure ()
  | (_, cs) :: rest => do
    let out ← checkClauses procs paramNames sc false cs
    if out.map (·.1) != cols then throw "DifferentColumnsInUnion"
    checkUnions procs paramNames sc cols rest

/-- Check a query in an outer scope; returns its output columns. -/
def checkQuery (procs : ProcSigs) (paramNames : List String) (sc : Scope) : Query → CheckResult Scope
  | .mk first rest => do
    let out ← checkClauses procs paramNames sc false first
    if !rest.isEmpty && !(rest.all (·.1) || rest.all (!·.1)) then throw "InvalidClauseComposition"
    checkUnions procs paramNames sc (out.map (·.1)) rest
    pure out
end

/-- Well-formed with known parameter names: `checkWithParams` accepts. Returns the result columns. -/
def checkWithParams (procs : ProcSigs) (paramNames : List String) (q : Query) : CheckResult (List String) := do
  pure ((← checkQuery procs paramNames [] q).map (·.1))

/-- Well-formed: `check` accepts. Returns the result columns. -/
def check (procs : ProcSigs) (q : Query) : CheckResult (List String) :=
  checkWithParams procs [] q

end CypherLean.Cypher
