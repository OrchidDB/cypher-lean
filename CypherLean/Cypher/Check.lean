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
  | node | rel | relList | path | map | list | scalar | any
  deriving DecidableEq, Repr, Inhabited

abbrev Scope := List (String × Kind)

/-- A compile-time error, named as in the TCK. -/
abbrev CheckResult (α : Type) := Except String α

/-- Procedure signatures: input and output field names. -/
abbrev ProcSigs := String → Option (List String × List String)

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
  | .lit _ | .cmp .. | .and .. | .or .. | .xor .. | .not _ | .isNull _ | .isNotNull _
  | .inList .. | .strPred .. | .countStar | .quant .. | .patternPred _ | .exists _ => .scalar
  | .list _ | .listComp .. | .patternComp .. => .list
  | .map _ => .map
  | _ => .any

/-- Kinds an argument may not have, per function. -/
def badArgKind (fn : String) (k : Kind) : Bool :=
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
    | .scalar | .list | .path | .relList => throw "InvalidArgumentType"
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
    | .scalar | .map | .node | .rel | .path => throw "InvalidArgumentType"
    | _ => pure ()
    checkE sc cx a; checkE sc cx b
  | .index a b | .arith _ a b | .strPred _ a b => do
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
    if n == "size" then
      if let [.patternPred _] := args then throw "UnexpectedSyntax"
    if let [a] := args then
      if badArgKind n (staticKind sc a) then throw "InvalidArgumentType"
    if isAggregateName n then
      match cx with
      | .aggItem _ | .order _ true => checkEs sc .inAgg args
      | .inAgg => throw "NestedAggregation"
      | _ => throw "InvalidAggregation"
    else checkEs sc cx args
  | .listComp v c p e => do
    checkE sc cx c
    let sc' := sc.add v .any
    checkOptE sc' (inner cx) p; checkOptE sc' (inner cx) e
  | .quant _ v c p => do checkE sc cx c; checkE (sc.add v .any) (inner cx) p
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
  | .exists (.query q) => do let _ ← checkQuery (fun _ => none) sc q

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

/-- The scope after a projection. -/
def checkProjection (sc : Scope) (isWith : Bool) : Projection → CheckResult Scope
  | .mk distinct star items order skip limit => do
    if star && sc.isEmpty then throw "NoVariablesInScope"
    let names := items.map fun | .mk _ n _ => n
    if names.length != names.eraseDups.length then throw "ColumnNameConflict"
    let agg := itemsAgg items
    checkItems sc agg (itemKeys items) isWith items
    let kindOf : Expr → Kind := staticKind sc
    let projected : Scope := (if star then sc else []) ++ items.map fun | .mk e n _ => (n, kindOf e)
    let projected := projected.foldl (fun (acc : Scope) (x, k) => Scope.add acc x k) []
    -- ORDER BY: after DISTINCT or aggregation only the projected columns, and
    -- expressions equal to projected items, are visible
    if agg || distinct then
      checkOrder projected (.order (items.map (·.expr.key)) agg) order
    else
      checkOrder (projected.foldl (fun (acc : Scope) (x, k) => Scope.add acc x k) sc) .plain order
    checkWindow skip
    checkWindow limit
    checkConst skip
    checkConst limit
    pure projected

def checkClause (procs : ProcSigs) (sc : Scope) (last : Bool) : Clause → CheckResult Scope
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
    | some (ins, outs) =>
      if let some as := args then
        if as.length != ins.length then throw "InvalidNumberOfArguments"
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
    let out ← checkProjection sc true proj
    if let some p := pred then boolOperand p
    -- WHERE sees the projected columns and, unless the projection
    -- aggregates, the variables before it
    let visible := if itemsAgg proj.items then out
      else out.foldl (fun (acc : Scope) (x, k) => Scope.add acc x k) sc
    checkOptE visible .plain pred
    pure out
  | .return proj => checkProjection sc false proj
  | .create _ => pure sc

def checkClauses (procs : ProcSigs) (sc : Scope) : List Clause → CheckResult Scope
  | [] => pure sc
  | [c] => checkClause procs sc true c
  | c :: cs => do
    if let .return _ := c then throw "InvalidClauseComposition"
    checkClauses procs (← checkClause procs sc false c) cs

def checkUnions (procs : ProcSigs) (sc : Scope) (cols : List String) :
    List (Bool × List Clause) → CheckResult Unit
  | [] => pure ()
  | (_, cs) :: rest => do
    let out ← checkClauses procs sc cs
    if out.map (·.1) != cols then throw "DifferentColumnsInUnion"
    checkUnions procs sc cols rest

/-- Check a query in an outer scope; returns its output columns. -/
def checkQuery (procs : ProcSigs) (sc : Scope) : Query → CheckResult Scope
  | .mk first rest => do
    let out ← checkClauses procs sc first
    if !rest.isEmpty && !(rest.all (·.1) || rest.all (!·.1)) then throw "InvalidClauseComposition"
    checkUnions procs sc (out.map (·.1)) rest
    pure out
end

/-- Well-formed: `check` accepts. Returns the result columns. -/
def check (procs : ProcSigs) (q : Query) : CheckResult (List String) := do
  pure ((← checkQuery procs [] q).map (·.1))

end CypherLean.Cypher
