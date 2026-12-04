import Std.Data.HashMap
import Std.Data.HashSet
import CypherLean.Elaborate.Query
import CypherLean.Cypher.Wire
import CypherLean.Cypher.Run

/-!
Runtime elaboration for expressions which need relational operators or SQL-specific
calls. The core elaborator remains available for the fragment used in the
Cypher-to-Graph-IR theorems.
-/

namespace CypherLean.Elaborate

open GraphIR
open Cypher hiding Expr

private structure Names where
  used : Std.HashSet String := {}
  expressions : Std.HashMap String WireValue := {}
  hidden : Std.HashSet String := {}
  next : Nat := 0
  procedures : List Cypher.TableProc := []
  params : List (String × Cypher.Value) := []

private abbrev ElabM := StateT Names (Except String)

private partial def strings (j : WireValue) (acc : Std.HashSet String := {}) :
    Std.HashSet String :=
  match j with
  | .str s => acc.insert s
  | .arr xs => xs.foldl (fun a v => strings v a) acc
  | .obj fs => (WireValue.foldFields fs) (fun a _ v => strings v a) acc
  | _ => acc

private partial def fresh : ElabM String := do
  let state ← get
  let name := s!"__cypher_{state.next}"
  set { state with next := state.next + 1 }
  if state.used.contains name then fresh else pure name

private def kind (j : WireValue) : String := (Wire.str j "k").toOption.getD ""
private def fnName (j : WireValue) : String := (Wire.str j "name").toOption.getD "" |>.toLower

private def standardCall (name : String) : String :=
  if ["tostring", "tointeger", "tofloat", "toboolean"].contains name then
    "cypher_convert." ++ name
  else if ["date", "time", "localtime", "datetime", "localdatetime", "duration"].any
      (fun n => name == n || name.startsWith (n ++ ".")) then
    "cypher_temporal." ++ name
  else
    match name with
    | "range" => "cypher_range"
    | "coalesce" => "cypher_coalesce"
    | _ => name

private def requiresRelational (j : WireValue) : Bool :=
  ["listComp", "patternComp", "exists", "patternPred", "quant"].contains (kind j)

private def extension (j : WireValue) : Bool :=
  let k := kind j
  requiresRelational j || ["index", "slice", "labels", "str", "in", "map"].contains k ||
    (k == "arith" && ["mod", "pow"].contains ((Wire.str j "op").toOption.getD "")) ||
    (k == "fn" && fnName j != "size" && !Cypher.isAggregateName (fnName j)) ||
    (k == "prop" && ((Wire.field j "target").toOption.map kind) != some "var")

private def placeholder (j : WireValue) : ElabM WireValue := do
  let name ← fresh
  modify fun s => { s with expressions := s.expressions.insert name j }
  return WireValue.mkObj [("k", "var"), ("name", toWire name)]

private partial def includes (p : WireValue → Bool) (j : WireValue) : Bool :=
  p j || match j with
    | .arr xs => xs.any (includes p)
    | .obj xs => (WireValue.foldFields xs) (fun found _ v => found || includes p v) false
    | _ => false

private def usesRandom (j : WireValue) : Bool :=
  includes (fun e => kind e == "fn" && fnName e == "rand") j

/-- Leave property maps at the pattern boundary as maps, so the core
elaborator can lower each property predicate separately. -/
private partial def prepare (j : WireValue) : ElabM WireValue := do
  match j with
  | .arr xs => return .arr (← xs.mapM prepare)
  | .obj fs =>
    if ["caseSimple", "caseGeneric"].contains (kind j) && includes requiresRelational j then
      throw "relational expression inside CASE requires lazy evaluation"
    if extension j then placeholder j
    else
      let fields ← ((WireValue.foldFields fs) (fun xs k v => (k,v) :: xs) []).mapM fun (k,v) => do
        if k == "props" && kind v == "map" then
          let entries ← liftM (Wire.field v "entries")
          pure (k, v.setObjVal! "entries" (← prepare entries))
        else pure (k, ← prepare v)
      let prepared := WireValue.mkObj fields
      let isNode := (Wire.opt j "labels").isSome && (Wire.field j "var").isOk
      let hasRelProps := (Wire.opt j "types").isSome && (Wire.opt j "props").isSome
      if (isNode || hasRelProps) && (Wire.opt j "var").isNone then
        let v ← fresh
        modify fun s => { s with hidden := s.hidden.insert v }
        pure (prepared.setObjVal! "var" (toWire v))
      else pure prepared
  | _ => pure j

private partial def references (j : WireValue) (acc : Std.HashSet String := {}) :
    Std.HashSet String :=
  match j with
  | .arr xs => xs.foldl (fun a v => references v a) acc
  | .obj fs =>
    let candidate := if kind j == "var" then Wire.opt j "name" else Wire.opt j "var"
    let acc := match candidate with | some (.str v) => acc.insert v | _ => acc
    (WireValue.foldFields fs) (fun a _ v => references v a) acc
  | _ => acc

private def scopeUsed (scope : List String) (j : WireValue) : List String :=
  let names := references j
  scope.filter names.contains

private partial def exprBindings : Expr → List String
  | .binding b | .property b _ _ => [b]
  | .binary _ a b | .stringPredicate _ a b => exprBindings a ++ exprBindings b
  | .not e | .isNull e | .isNotNull e => exprBindings e
  | .list args | .call _ args => args.flatMap exprBindings
  | .caseWhen arms fallback =>
    arms.flatMap (fun (c,v) => exprBindings c ++ exprBindings v) ++
      (fallback.toList.flatMap exprBindings)
  | .lit _ => []

private def relationshipTypes (parts : List Cypher.PatternPart) : List (List String) :=
  parts.flatMap fun
    | .mk _ (.mk _ chain) => chain.map fun
      | (.mk _ types _ _ _, _) => types

private def matchHistory (parts : List Cypher.PatternPart) : ElabM (Option String) := do
  let types := relationshipTypes parts
  if types.length < 2 then return none
  -- Different explicit relationship types cannot reuse the same edge.
  let names := types.flatten
  if types.all (!·.isEmpty) && names.eraseDups.length == names.length then return none
  return some (← fresh)

private def materializeHops (path : Option String) : List (Option String) → Node → Node
  | [], node => node
  | flags@(binding :: _), .graphFilter condition input =>
    let condition := match condition with
      | .call "cypher_eq" [.property name prop .nullOnMissing, value] =>
        if binding == some name then
          .call "__graph_all_rel_property" [.binding name, .lit (.string prop), value]
        else condition
      | _ => condition
    .graphFilter condition (materializeHops path flags input)
  | ranged :: rest, .graphExpand spec input =>
    let materialization := if ranged.isSome then PathMaterialization.visitedEdgesAndVertices
      else if path.isSome then .nodesAndRelationships else .none
    let update := if path.isSome then PathUpdate.appendEdgeAndTargetVertex else .none
    .graphExpand { spec with
        path := path
        pathMaterialization := materialization
        pathUpdate := update }
      (materializeHops path rest input)
  | _, node => node

private def runtimeMatch (scope : List String) (input : Node) (parts : List Cypher.PatternPart) :
    ElabM (Node × List String) := do
  let history ← matchHistory parts
  parts.foldlM (fun (node, sc) part => do
    let node := match part with
      | .mk _ (.mk (.mk (some v) labels _) _) =>
        if sc.contains v then labels.foldl (fun acc label =>
          .graphFilter (.call "cypher_has_label" [.binding v, .lit (.string label)]) acc) node
        else node
      | _ => node
    let .mk path element := part
    let .mk start chain := element
    let (node, sc) ← liftM (elabPatternPart history sc node (.mk none element))
    let ranged := chain.reverse.map fun (rel, _) =>
      match rel with | .mk binding _ range _ _ => if range.isSome then binding else none
    match path, chain with
    | some binding, [] =>
      let .mk (some source) _ _ := start | throw "path start needs a node binding"
      pure (.graphProject .preserveVisible
        [⟨binding, .call "cypher_path_start" [.binding source]⟩] .propagateError node, sc ++ [binding])
    | _, _ => pure (materializeHops path ranged node, sc ++ path.toList)) (input, scope)

private def runtimeSortNulls : Node → Node
  | .graphReturn fields mode input => .graphReturn fields mode (runtimeSortNulls input)
  | .graphSlice offset limit tail input => .graphSlice offset limit tail (runtimeSortNulls input)
  | .graphFilter pred input => .graphFilter pred (runtimeSortNulls input)
  | .graphSort keys input =>
    .graphSort (keys.map fun k => { k with nulls := if k.dir == .desc then .first else .last }) input
  | node => node

private def runtimeWindow (name : String) (skip : Option Cypher.Expr) :
    Except String (Option Cypher.Expr × Option GraphIR.Expr) := do
  if (elabConstNat name skip).isOk then return (skip, none)
  return (none, ← skip.mapM elabExpr)

private def installWindow (skip limit : Option GraphIR.Expr) (node : Node) : Node :=
  let filtered := fun child =>
    let child := (skip.map fun e => Node.graphFilter (.call "__window_skip" [e]) child).getD child
    let child := (limit.map fun e => Node.graphFilter (.call "__window_limit" [e]) child).getD child
    Node.graphSort [] child
  if skip.isNone && limit.isNone then node else
    match node with
    | .graphReturn fields mode input => .graphReturn fields mode (filtered input)
    | .graphFilter pred input => .graphFilter pred (filtered input)
    | _ => filtered node

private partial def procedureValue : Cypher.Value → Except String GraphIR.Expr
  | .null => pure (.lit .null)
  | .bool b => pure (.lit (.bool b))
  | .int n => pure (.lit (.int n))
  | .float f => pure (.lit (.float f.toBits.toNat))
  | .string s => pure (.lit (.string s))
  | .list values => .list <$> values.mapM procedureValue
  | .map entries => do
    let args ← entries.mapM fun (key, value) => do pure [.lit (.string key), ← procedureValue value]
    pure (.call "map" args.flatten)
  | _ => throw "fixture procedures only support scalar values, lists and maps"

private def runtimeCall (scope : List String) (input : Node) (last : Bool)
    (proc : String) (args : Option (List Cypher.Expr)) (yields : Option (List (String × String)))
    (pred : Option Cypher.Expr) : ElabM (Node × List String × Bool) := do
  let state ← get
  let some p := state.procedures.find? (·.name.toLower == proc.toLower) | throw "ProcedureNotFound"
  let args ← liftM (match args with
    | some args => args.mapM elabExpr
    | none => p.inputs.mapM fun name => do
      let some value := state.params.lookup name | throw "MissingParameter"
      procedureValue value)
  ensure (args.length == p.inputs.length) "InvalidNumberOfArguments"
  let yields := yields.getD (if last then p.outputs.map fun name => (name, name) else [])
  let names := yields.map Prod.snd
  let mut row := input
  if !p.outputs.isEmpty then
    let temp ← fresh
    let fields := p.inputs.mapIdx (fun i _ => s!"input_{i}") ++
      p.outputs.map (fun name => "output_" ++ name)
    let rows ← liftM (p.rows.mapM fun values => do
      ensure (values.length == fields.length) "invalid fixture procedure row width"
      let cells ← (fields.zip values).mapM fun (key, value) =>
        return [GraphIR.Expr.lit (.string key), ← procedureValue value]
      pure (GraphIR.Expr.call "map" cells.flatten))
    row := .graphUnwind (.list rows) temp false row
    for (arg, i) in args.zipIdx do
      let value := GraphIR.Expr.property temp s!"input_{i}" .nullOnMissing
      row := .graphFilter (.call "__proc_equal" [value, arg]) row
    let carried := scope.map fun name => ProjectionItem.mk name (.binding name)
    let aliases := yields.map fun (field, alias) =>
      ProjectionItem.mk alias (.property temp ("output_" ++ field) .nullOnMissing)
    row := .graphProject .replaceScope (carried ++ aliases) .propagateError row
  if let some pred := pred then
    row := .graphFilter (← liftM (elabExpr pred)) row
  if last then
    if p.outputs.isEmpty then return (.graphReturn [] .rowSet (.graphFilter (.lit (.bool false)) row), [], true)
    return (.graphReturn names .rowSet row, names, true)
  return (row, scope ++ names, false)

private def volatileProjection (clause : Cypher.Clause) : ElabM Bool := do
  let .with (.mk _ _ items _ _ _) _ := clause | return false
  let expressions := (← get).expressions
  let bound := items.flatMap fun
    | .mk expression _ _ => (elabExpr expression).toOption.map exprBindings |>.getD []
  pure (bound.any fun name => (expressions.get? name).any usesRandom)

private def stageVolatileProjection : Node → Node
  | .graphFilter pred input => .graphFilter pred (.graphSort [] input)
  | node@(.graphSlice ..) | node@(.graphSort ..) => node
  | node => .graphSort [] node

private def runtimeClause (scope : List String) (input : Node) (last : Bool) (clause : Cypher.Clause) :
    ElabM (Node × List String × Bool) := do
  match clause with
  | .match optional parts pred =>
    let seed := if optional then Node.graphCorrelate scope else input
    let (right, sc) ← runtimeMatch scope seed parts
    let right ← match pred with
      | none => pure right
      | some p => do pure (.graphFilter (← liftM (elabExpr p)) right)
    let node := if optional then
      Node.graphApply .optional scope (sc.filter (!scope.contains ·)) .null input right
      else right
    pure (node, sc, false)
  | .call proc args yields pred => runtimeCall scope input last proc args yields pred
  | .with .. | .return .. =>
    let (clause, dynamicSkip, dynamicLimit) ← liftM (match clause with
      | .with (.mk distinct star items order skip limit) pred => do
        let (skip, skipExpr) ← runtimeWindow "SKIP" skip
        let (limit, limitExpr) ← runtimeWindow "LIMIT" limit
        pure (Cypher.Clause.with (.mk distinct star items order skip limit) pred, skipExpr, limitExpr)
      | .return (.mk distinct star items order skip limit) => do
        let (skip, skipExpr) ← runtimeWindow "SKIP" skip
        let (limit, limitExpr) ← runtimeWindow "LIMIT" limit
        pure (Cypher.Clause.return (.mk distinct star items order skip limit), skipExpr, limitExpr)
      | _ => pure (clause, none, none))
    let volatile ← volatileProjection clause
    let hidden := (← get).hidden
    let (node, fields, returned) ← liftM (elabClause (scope.filter (!hidden.contains ·)) input clause)
    let node := installWindow dynamicSkip dynamicLimit node
    let node := match node with
      | .graphFilter pred (.graphProject .replaceScope items .propagateError child) =>
        if (exprBindings pred).any (fun name => scope.contains name && !fields.contains name) then
          let carried := .graphProject .preserveVisible items .propagateError child
          let visible := fields.map fun name => ProjectionItem.mk name (.binding name)
          .graphProject .replaceScope visible .propagateError (.graphFilter pred carried)
        else node
      | _ => runtimeSortNulls node
    pure (if volatile then stageVolatileProjection node else node, fields, returned)
  | _ => liftM (elabClause scope input clause)

private def runtimeClauses (clauses : List Cypher.Clause) (seed : Node)
    (scope : List String) (requireReturn : Bool) : ElabM Node := do
  let mut input := seed
  let mut sc := scope
  let mut returned := false
  for (clause, index) in clauses.zipIdx do
    if returned then throw "RETURN must be the final clause"
    let (node, nextScope, isReturn) ← runtimeClause sc input (index + 1 == clauses.length) clause
    input := node
    sc := nextScope
    returned := isReturn
  if requireReturn && !returned then throw "query must end with RETURN"
  pure input

private def projectOne (name : String) (e : Expr) (input : Node) : Node :=
  .graphProject .replaceScope [⟨name, e⟩] .propagateError input

private def withScalar (input : Node) (captures : List String) (output : String) (right : Node) :
    Node :=
  .graphApply .scalar captures [output] .null input right

mutual
private partial def wireExpr (scope : List String) (input : Node) (j : WireValue) :
    ElabM (Expr × Node) := do
  let prepared ← prepare j
  let e ← liftM (Wire.expr prepared >>= elabExpr)
  rewriteExpr scope input e

private partial def wireExprs (scope : List String) (input : Node) (js : List WireValue) :
    ElabM (List Expr × Node) :=
  js.foldlM (fun (acc, input) j => do
    let (e, input) ← wireExpr scope input j
    pure (acc ++ [e], input)) ([], input)

private partial def rewriteExpr (scope : List String) (input : Node) :
    Expr → ElabM (Expr × Node)
  | .binding name => do
    match (← get).expressions.get? name with
    | some j => runtimeExpr scope input j
    | none => pure (.binding name, input)
  | .binary op a b => do
    let (a, input) ← rewriteExpr scope input a
    let (b, input) ← rewriteExpr scope input b
    pure (.binary op a b, input)
  | .stringPredicate op a b => do
    let (a, input) ← rewriteExpr scope input a
    let (b, input) ← rewriteExpr scope input b
    pure (.stringPredicate op a b, input)
  | .call name es => do
    let (es, input) ← rewriteExprs scope input es
    pure (.call name es, input)
  | .list es => do
    let (es, input) ← rewriteExprs scope input es
    pure (.list es, input)
  | .not e => do
    let (e, input) ← rewriteExpr scope input e
    pure (.not e, input)
  | .isNull e => do
    let (e, input) ← rewriteExpr scope input e
    pure (.isNull e, input)
  | .isNotNull e => do
    let (e, input) ← rewriteExpr scope input e
    pure (.isNotNull e, input)
  | .caseWhen arms fallback => do
    let (arms', input) ← arms.foldlM (fun (acc, input) (c,v) => do
      let (c, input) ← rewriteExpr scope input c
      let (v, input) ← rewriteExpr scope input v
      pure (acc ++ [(c, v)], input)) ([], input)
    let (fallback, input) ← match fallback with
      | some e => do
        let (e, input) ← rewriteExpr scope input e
        pure (some e, input)
      | none => pure (none, input)
    pure (.caseWhen arms' fallback, input)
  | e => pure (e, input)

private partial def rewriteExprs (scope : List String) (input : Node) (es : List Expr) :
    ElabM (List Expr × Node) :=
  es.foldlM (fun (acc, input) e => do
    let (e, input) ← rewriteExpr scope input e
    pure (acc ++ [e], input)) ([], input)

private partial def runtimeExpr (scope : List String) (input : Node) (j : WireValue) :
    ElabM (Expr × Node) := do
  let field := fun s => liftM (Wire.field j s)
  let str := fun s => liftM (Wire.str j s)
  let k := kind j
  match k with
  | "listComp" =>
    let item ← str "v"
    let coll ← field "coll"
    let (source, input) ← wireExpr scope input coll
    match source with
    | .lit .null | .list [] => pure (source, input)
    | _ =>
      let sourceName ← fresh
      let sourceCaptures := (exprBindings source).eraseDups
      let left := withScalar input sourceCaptures sourceName
        (projectOne sourceName source (.graphCorrelate sourceCaptures))
      let captures := sourceName :: (scopeUsed scope
        (toWire [Wire.opt j "pred", Wire.opt j "proj"])).filter (· != item)
      let rows := Node.graphUnwind (.binding sourceName) item false (.graphCorrelate captures)
      let innerScope := item :: captures
      let rows ← match Wire.opt j "pred" with
        | some p => do
          let (p, rows) ← wireExpr innerScope rows p
          pure (.graphFilter p rows)
        | none => pure rows
      let (body, rows) ← match Wire.opt j "proj" with
        | some e => wireExpr innerScope rows e
        | none => pure (.binding item, rows)
      let output ← fresh
      let reduction := Node.graphAggregate [] [⟨.collectList, output, some body, false⟩] [output] rows
      let right := withScalar left captures output reduction
      let guarded := Expr.caseWhen [(.isNull (.binding sourceName), .lit .null)] (some (.binding output))
      pure (guarded, right)
  | "quant" =>
    let coll ← field "coll"
    let (source, input) ← wireExpr scope input coll
    let item ← str "v"
    let predicate ← field "pred"
    let q ← str "q"
    let quantifier : QuantifierKind ← match q with
      | "all" => pure QuantifierKind.all | "any" => pure QuantifierKind.any
      | "none" => pure QuantifierKind.none | "single" => pure QuantifierKind.single
      | _ => throw s!"unknown quantifier {q}"
    let volatile := usesRandom predicate
    if includes requiresRelational predicate || volatile then
      let sourceName ← fresh
      let sourceCaptures := (exprBindings source).eraseDups
      let left := withScalar input sourceCaptures sourceName
        (projectOne sourceName source (.graphCorrelate sourceCaptures))
      let captures := sourceName :: (scopeUsed scope predicate).filter (· != item)
      let rows := Node.graphUnwind (.binding sourceName) item false (.graphCorrelate captures)
      let (pred, rows) ← wireExpr (item :: captures) rows predicate
      let (pred, rows) ← if volatile then do
          let name ← fresh
          let deps := (exprBindings pred).eraseDups
          pure (.binding name, withScalar rows deps name (projectOne name pred (.graphCorrelate deps)))
        else pure (pred, rows)
      let hit ← fresh
      let miss ← fresh
      let unknown ← fresh
      let output ← fresh
      let tally := fun name cond =>
        AggCall.mk .countRows name (some (.caseWhen [(cond, .lit (.int 1))] none)) false
      let counts := Node.graphAggregate []
        [tally hit pred, tally miss (.not pred), tally unknown (.isNull pred)]
        [hit, miss, unknown] rows
      let moreThan := fun name n => Expr.binary .gt (.binding name) (.lit (.int n))
      let yes := GraphIR.Expr.lit (.bool true)
      let no := GraphIR.Expr.lit (.bool false)
      let unknownArm := (moreThan unknown 0, GraphIR.Expr.lit .null)
      let result := match quantifier with
        | .all => Expr.caseWhen [(moreThan miss 0, no), unknownArm] (some yes)
        | .any => Expr.caseWhen [(moreThan hit 0, yes), unknownArm] (some no)
        | .none => Expr.caseWhen [(moreThan hit 0, no), unknownArm] (some yes)
        | .single => Expr.caseWhen [(moreThan hit 1, no), unknownArm] (some (moreThan hit 0))
      let right := withScalar left captures output (projectOne output result counts)
      return (.caseWhen [(.isNull (.binding sourceName), .lit .null)] (some (.binding output)), right)
    let (pred, _) ← wireExpr (item :: scope) .graphOneRow predicate
    let output ← fresh
    pure (.binding output, .graphQuantifier quantifier item source pred output input)
  | "fn" =>
    let name := fnName j
    if (← liftM (Wire.bool j "distinct")) then
      throw s!"DISTINCT is only valid on aggregate function {name}"
    let js := (← liftM (Wire.arr j "args")).toList
    if name == "coalesce" && js.any (includes requiresRelational) then
      throw "relational expression inside COALESCE requires lazy evaluation"
    let (args, input) ← wireExprs scope input js
    pure (.call (standardCall name) args, input)
  | "map" =>
    let entries ← liftM (Wire.arr j "entries")
    let entries ← liftM (entries.toList.mapM Wire.pair)
    let (args, input) ← entries.foldlM (fun (args, input) (key, v) => do
      let key ← liftM key.getStr?
      let (value, input) ← wireExpr scope input v
      pure (args ++ [.lit (.string key), value], input)) ([], input)
    pure (.call "map" args, input)
  | "index" =>
    let (args, input) ← wireExprs scope input [← field "target", ← field "idx"]
    pure (.call "cypher_subscript" args, input)
  | "slice" =>
    let lo := (Wire.opt j "lo").getD (WireValue.mkObj [("k", "lit"), ("v", WireValue.mkObj [("k", "int"), ("v", "0")])])
    let hi := (Wire.opt j "hi").getD (WireValue.mkObj [("k", "lit"), ("v", WireValue.mkObj [("k", "int"), ("v", "9223372036854775807")])])
    let (args, input) ← wireExprs scope input [← field "target", lo, hi]
    pure (.call "cypher_slice" args, input)
  | "prop" =>
    let (target, input) ← wireExpr scope input (← field "target")
    pure (.call "property" [target, .lit (.string (← str "key"))], input)
  | "labels" =>
    let (target, input) ← wireExpr scope input (← field "target")
    let labels ← liftM (Wire.strs j "labels")
    let checks := labels.map fun label => Expr.call "cypher_has_label" [target, .lit (.string label)]
    pure (checks.foldr (fun e acc => acc.map (Expr.binary .and e) |>.orElse (fun _ => some e))
      none |>.getD (.lit (.bool true)), input)
  | "str" | "arith" | "in" =>
    let (a, input) ← wireExpr scope input (← field "a")
    let (b, input) ← wireExpr scope input (← field "b")
    if k == "in" then return (.call "cypher_in" [a,b], input)
    let op ← str "op"
    let e := match op with
      | "startsWith" => Expr.stringPredicate .startsWith a b
      | "endsWith" => .stringPredicate .endsWith a b
      | "contains" => .stringPredicate .contains a b
      | "regex" => .call "regex_match" [a,b]
      | _ => .call op [a,b]
    pure (e, input)
  | "exists" | "patternPred" =>
    let (right, captures) ← existsPlan scope j
    let output ← fresh
    let count := Node.graphAggregate [] [⟨.countRows, output, none, false⟩] [output] right
    pure (.binary .gt (.binding output) (.lit (.int 0)), withScalar input captures output count)
  | "patternComp" =>
    let part := WireValue.mkObj [("pathVar", (Wire.opt j "pathVar").getD .null), ("elem", ← field "pattern")]
    let captures := scopeUsed scope j
    let (right, innerScope) ← patternPlan captures (.graphCorrelate captures) [part]
    let right ← wireFilter innerScope right (Wire.opt j "pred")
    let (value, right) ← wireExpr innerScope right (← field "proj")
    let output ← fresh
    pure (.binding output, withScalar input captures output (.graphCollect value false [] output right))
  | _ => throw s!"{k} needs a predicate position in the SQL compiler"

private partial def patternPlan (scope : List String) (input : Node) (parts : List WireValue) :
    ElabM (Node × List String) := do
  let parts ← parts.mapM prepare
  let parts ← liftM (parts.mapM Wire.part)
  let (plan, scope') ← runtimeMatch scope input parts
  let (plan, _) ← rewriteNode scope plan
  pure (plan, scope')

private partial def existsPlan (scope : List String) (j : WireValue) :
    ElabM (Node × List String) := do
  let captures := scopeUsed scope j
  let seed := Node.graphCorrelate captures
  if kind j == "patternPred" then
    let elem ← liftM (Wire.field j "pattern")
    let (plan, _) ← patternPlan captures seed [WireValue.mkObj [("pathVar", .null), ("elem", elem)]]
    return (plan, captures)
  let body ← liftM (Wire.field j "body")
  if let some query := Wire.opt body "query" then
    if captures.isEmpty then
      if let .ok (.mk [.match false [.mk none (.mk (.mk none labels none) [])] none] []) :=
          Wire.query query then
        return (anonymousNodeScan (← fresh) labels, [])
    let prepared ← prepare query
    let .mk clauses [] ← liftM (Wire.query prepared)
      | throw "UNION in an EXISTS predicate is unsupported"
    let plan ← runtimeClauses clauses seed captures false
    let node := match plan with | .graphReturn _ _ inner => inner | _ => plan
    let (result, _) ← rewriteNode captures node
    return (result, captures)
  let parts ← liftM (Wire.arr body "pattern")
  if captures.isEmpty && (Wire.opt body "pred").isNone then
    if let [part] := parts.toList then
      if let .ok (.mk none (.mk (.mk none labels none) [])) := Wire.part part then
        return (anonymousNodeScan (← fresh) labels, [])
  let (node, sc) ← patternPlan captures seed parts.toList
  return (← wireFilter sc node (Wire.opt body "pred"), captures)

private partial def wireFilter (scope : List String) (input : Node) (pred : Option WireValue) :
    ElabM Node := do
  match pred with
  | none => pure input
  | some pred =>
    let expr ← prepare pred
    let expr ← liftM (Wire.expr expr >>= elabExpr)
    rewriteFilter scope input expr

private partial def hasExistence (e : Expr) : ElabM Bool := do
  match e with
  | .binding marker =>
    pure (((← get).expressions.get? marker).any (fun j => ["exists", "patternPred"].contains (kind j)))
  | .not a => hasExistence a
  | .binary .and a b => return (← hasExistence a) || (← hasExistence b)
  | _ => pure false

private partial def rewriteFilter (scope : List String) (input : Node) (e : Expr) :
    ElabM Node := do
  let (negated, atom) := match e with | .not a => (true, a) | _ => (false, e)
  if let .binding marker := atom then
    if let some j := (← get).expressions.get? marker then
      if ["exists", "patternPred"].contains (kind j) then
        let (right, captures) ← existsPlan scope j
        return .graphApply (if negated then .anti else .semi) captures [] .null input right
  if let .binary .and a b := e then
    if ← hasExistence e then
      return ← rewriteFilter scope (← rewriteFilter scope input a) b
  let (e, input) ← rewriteExpr scope input e
  pure (.graphFilter e input)

private partial def rewriteItems (scope : List String) (input : Node) (items : List ProjectionItem) :
    ElabM (List ProjectionItem × Node) :=
  items.foldlM (fun (acc, input) item => do
    let (e, input) ← rewriteExpr scope input item.expr
    pure (acc ++ [{ item with expr := e }], input)) ([], input)

private partial def rewriteNode (outer : List String) : Node → ElabM (Node × List String)
  | .graphOneRow => pure (.graphOneRow, [])
  | .graphNodeScan g b l => pure (.graphNodeScan g b l, [b])
  | .graphCorrelate bindings => pure (.graphCorrelate bindings, bindings)
  | .graphReturn fs r input => do
    let (n, _) ← rewriteNode outer input
    pure (.graphReturn fs r n, fs)
  | .graphExpand spec input => do
    let (n, scope) ← rewriteNode outer input
    pure (.graphExpand spec n, (scope ++ [spec.target] ++ spec.relBinding.toList ++ spec.path.toList).eraseDups)
  | .graphFilter e input => do
    let (n, scope) ← rewriteNode outer input
    pure (← rewriteFilter scope n e, scope)
  | .graphProject mode items policy input => do
    let (n, scope) ← rewriteNode outer input
    let (items, n) ← rewriteItems scope n items
    let names := items.map (·.alias)
    pure (.graphProject mode items policy n, if mode == .preserveVisible then (scope ++ names).eraseDups else names)
  | .graphApply k captures out missing left right => do
    let (l, scope) ← rewriteNode outer left
    let (r, _) ← rewriteNode captures right
    pure (.graphApply k captures out missing l r, (scope ++ out).eraseDups)
  | .graphDistinct ks mode bulk input => do
    let (n, scope) ← rewriteNode outer input
    pure (.graphDistinct ks mode bulk n, scope)
  | .graphSort ks input => do
    let (n, scope) ← rewriteNode outer input
    let (keys, n) ← ks.foldlM (fun (acc, n) key => do
      let (e, n) ← rewriteExpr scope n key.expr
      pure (acc ++ [{ key with expr := e }], n)) ([], n)
    pure (.graphSort keys n, scope)
  | .graphSlice off lim tail input => do
    let (n, scope) ← rewriteNode outer input
    pure (.graphSlice off lim tail n, scope)
  | .graphAggregate groups aggs fs input => do
    let (n, scope) ← rewriteNode outer input
    let (groups, n) ← rewriteItems scope n groups
    let (aggs, n) ← aggs.foldlM (fun (acc, n) a => do
      match a.arg with
      | none => pure (acc ++ [a], n)
      | some e =>
        let (e, n) ← rewriteExpr scope n e
        pure (acc ++ [{ a with arg := some e }], n)) ([], n)
    pure (.graphAggregate groups aggs fs n, fs)
  | .graphUnwind e v b input => do
    let (n, scope) ← rewriteNode outer input
    let (e, n) ← rewriteExpr scope n e
    pure (.graphUnwind e v b n, scope ++ [v])
  | .graphUnion all align left right => do
    let (l, scope) ← rewriteNode outer left
    let (r, _) ← rewriteNode outer right
    pure (.graphUnion all align l r, scope)
  | n => pure (n, outer)
end

private def wireBinding (name : String) : WireValue :=
  WireValue.mkObj [("k", "var"), ("name", toWire name)]

private def isAggregate (j : WireValue) : Bool :=
  kind j == "countStar" || (kind j == "fn" && Cypher.isAggregateName (fnName j))

private def ownsScope (j : WireValue) : Bool :=
  ["exists", "patternComp", "patternPred"].contains (kind j)

private partial def hasLocalAggregate (j : WireValue) : Bool :=
  isAggregate j || (!ownsScope j && match j with
    | .arr values => values.any hasLocalAggregate
    | .obj fields => WireValue.foldFields fields (fun acc _ v => acc || hasLocalAggregate v) false
    | _ => false)

private abbrev ProjectionAliases := List (WireValue × String)

private def projectionAlias (aliases : ProjectionAliases) (j : WireValue) : Option String := do
  if kind j == "var" && aliases.any (fun (_, alias) => (Wire.str j "name").toOption == some alias)
    then none
    else (aliases.find? (fun (expr, _) => expr == j)).map Prod.snd

private partial def rewriteProjectionRefs (aliases : ProjectionAliases) (j : WireValue) : WireValue :=
  if let some name := projectionAlias aliases j then wireBinding name
  else if ownsScope j || ["listComp", "quant"].contains (kind j) then j
  else match j with
    | .arr xs => .arr (xs.map (rewriteProjectionRefs aliases))
    | .obj fields =>
      WireValue.mkObj (WireValue.foldFields fields (fun entries key value =>
        (key, rewriteProjectionRefs aliases value) :: entries) [])
    | _ => j

private partial def liftProjectionAggregates (aliases : ProjectionAliases) (j : WireValue) :
    ElabM (WireValue × List WireValue) := do
  if let some name := projectionAlias aliases j then return (wireBinding name, [])
  if isAggregate j then
    let name ← fresh
    let item := WireValue.mkObj [("e", j), ("name", toWire name), ("explicit", toWire true)]
    return (wireBinding name, [item])
  if ownsScope j then return (j, [])
  let aliases := if ["listComp", "quant"].contains (kind j) then [] else aliases
  match j with
  | .arr xs =>
    let parts ← xs.mapM (liftProjectionAggregates aliases)
    pure (.arr (parts.map Prod.fst), parts.toList.flatMap Prod.snd)
  | .obj fields =>
    let entries := WireValue.foldFields fields (fun acc key value => (key, value) :: acc) []
    let parts ← entries.mapM fun (key, value) => do
      let (expr, items) ← liftProjectionAggregates aliases value
      pure ((key, expr), items)
    pure (WireValue.mkObj (parts.map Prod.fst), parts.flatMap Prod.snd)
  | _ => pure (j, [])

private def foldWindow (proj : WireValue) (key : String) : WireValue := Id.run do
  let some expr := Wire.opt proj key | return proj
  if includes (fun j => kind j == "fn" &&
    !["abs", "ceil", "floor", "round", "tointeger", "tofloat"].contains (fnName j)) expr then
    return proj
  let .ok expression := Wire.expr expr | return proj
  let env : Cypher.Env := ⟨⟨[], [], []⟩, [], fun _ _ => none⟩
  let .ok (.int n) := Cypher.evalE (m := Cypher.Result) env none [] expression | return proj
  if n < 0 then return proj
  let literal := WireValue.mkObj [("k", "lit"), ("v", WireValue.mkObj [("k", "int"), ("v", toWire (toString n))])]
  return proj.setObjVal! key literal

private def functionWire (name : String) (args : List WireValue) (distinct : Bool := false) : WireValue :=
  WireValue.mkObj [("k", "fn"), ("name", toWire name), ("distinct", toWire distinct), ("args", toWire args)]

private partial def desugarPercentile (j : WireValue) : WireValue :=
  if kind j == "fn" && ["percentilecont", "percentiledisc"].contains (fnName j) then
    match (Wire.arr j "args").toOption.map Array.toList with
    | some [value, p] =>
      let collect := functionWire "collect" [value] ((Wire.bool j "distinct").toOption.getD false)
      functionWire (if fnName j == "percentilecont" then "__percentile_cont" else "__percentile_disc")
        [collect, p]
    | _ => j
  else match j with
    | .arr values => .arr (values.map desugarPercentile)
    | .obj fields =>
      WireValue.mkObj (WireValue.foldFields fields
        (fun acc key value => (key, desugarPercentile value) :: acc) [])
    | _ => j

private def normalizeProjection (clause : WireValue) : ElabM (List WireValue) := do
  if !["with", "return"].contains (kind clause) then return [clause]
  let proj ← liftM (Wire.field clause "proj")
  let proj := foldWindow (foldWindow proj "skip") "limit"
  let items ← (← liftM (Wire.arr proj "items")).toList.mapM fun item => do
    let expr ← liftM (Wire.field item "e")
    let alias ← liftM (Wire.str item "name")
    pure (item, expr, alias)
  let aliases := items.map (·.2)
  let order ← (← liftM (Wire.arr proj "order")).mapM fun key => do
    let (expr, dir) ← liftM (Wire.pair key)
    pure (.arr #[rewriteProjectionRefs aliases expr, dir])
  let proj := proj.setObjVal! "order" (.arr order)
  let clause := clause.setObjVal! "proj" proj
  let restricted := (Wire.field proj "distinct" >>= WireValue.getBool?).toOption == some true ||
    items.any (hasLocalAggregate ∘ (·.2.1))
  let clause := if restricted then
      match Wire.opt clause "pred" with
      | some pred => clause.setObjVal! "pred" (rewriteProjectionRefs aliases pred)
      | none => clause
    else clause
  let nested := fun expr => !isAggregate expr && hasLocalAggregate expr
  if !items.any (nested ∘ (·.2.1)) ||
      (Wire.field proj "star" >>= WireValue.getBool?).toOption != some false then
    return [clause]
  let reusable := aliases.filter fun (expr, _) => !nested expr
  let columns ← items.mapM fun (item, expr, alias) => do
    if nested expr then
      let (expr, extracted) ← liftProjectionAggregates reusable expr
      pure (item.setObjVal! "e" expr, extracted)
    else pure (item.setObjVal! "e" (wireBinding alias), [item])
  let inner := WireValue.mkObj [("k", "with"), ("pred", .null), ("proj", WireValue.mkObj [
    ("distinct", toWire false), ("star", toWire false), ("items", toWire (columns.flatMap Prod.snd)),
    ("order", .arr #[]), ("skip", .null), ("limit", .null)])]
  let outer := clause.setObjVal! "proj" (proj.setObjVal! "items" (toWire (columns.map Prod.fst)))
  pure [inner, outer]

private def normalizeProjections (ast : WireValue) : ElabM WireValue := do
  let normalize := fun (clauses : Array WireValue) => do
    let normalized ← clauses.toList.mapM normalizeProjection
    pure (toWire normalized.flatten)
  let first ← normalize (← liftM (Wire.arr ast "first"))
  let rest ← (← liftM (Wire.arr ast "rest")).mapM fun branch => do
    let (mode, clauses) ← liftM (Wire.pair branch)
    let .arr clauses := clauses | throw "UNION branch needs a clause list"
    pure (.arr #[mode, ← normalize clauses])
  pure ((ast.setObjVal! "first" first).setObjVal! "rest" (.arr rest))

private def staticProjection : Cypher.Projection → Bool
  | .mk _ _ _ order skip limit =>
    order.all (fun (_, dir) => match dir with | .asc => true | .desc => false) &&
    (elabConstNat "SKIP" skip).isOk && (elabConstNat "LIMIT" limit).isOk

private def coreProjectionClause : Cypher.Clause → Bool
  | .unwind .. => true
  | .with proj none | .return proj => staticProjection proj
  | _ => false

private def coreBranch : List Cypher.Clause → Bool
  | .match optional [.mk none (.mk _ chain)] _ :: rest =>
    (if optional then chain.isEmpty else chain.length ≤ 1) &&
    chain.all (fun (rel, _) => match rel with | .mk _ _ range _ _ => range.isNone) &&
    rest.all coreProjectionClause
  | clauses => clauses.all coreProjectionClause

/-- Clause forms shared by the core elaborator and the frontend after preparation. -/
def frontendCoreQuery : Cypher.Query → Bool
  | .mk first rest => coreBranch first && rest.all (coreBranch ∘ Prod.snd)

private def prepareFrontend (ast : WireValue) : ElabM Cypher.Query := do
  let prepared ← prepare (← normalizeProjections (desugarPercentile ast))
  liftM (Wire.query prepared)

/-- The prepared AST can use the core elaborator when no hidden bindings or
relational placeholders were introduced and the clauses are in its shared fragment. -/
def frontendCoreAst (ast : WireValue) (procedures : List Cypher.TableProc := [])
    (params : List (String × Cypher.Value) := []) : Except String (Option Cypher.Query) := do
  let (q, state) ← prepareFrontend ast { used := strings ast, procedures, params }
  pure (if state.expressions.isEmpty && state.hidden.isEmpty && frontendCoreQuery q then some q else none)

/-- Elaborate Cypher AST JSON using the checked core and the runtime clause extensions. -/
def elaborateFrontend (ast : WireValue) (procedures : List Cypher.TableProc := [])
    (params : List (String × Cypher.Value) := []) : Except String Plan := do
  let initial : Names := { used := strings ast, procedures, params }
  let (q, state) ← prepareFrontend ast initial
  if state.expressions.isEmpty && state.hidden.isEmpty && frontendCoreQuery q then
    elaborate q
  else
    let action : ElabM Plan := do
      let .mk first rest := q
      let mut root ← runtimeClauses first .graphOneRow [] true
      for (all, clauses) in rest do
        let right ← runtimeClauses clauses .graphOneRow [] true
        root := .graphUnion all .byPosition root right
      if !(← get).expressions.isEmpty then
        let (rewritten, _) ← rewriteNode [] root
        root := rewritten
      pure ⟨cypherPolicy, root⟩
    return (← action state).1

theorem elaborateFrontend_eq_elaborate {ast : WireValue}
    {procedures : List Cypher.TableProc} {params : List (String × Cypher.Value)}
    {q : Cypher.Query} (h : frontendCoreAst ast procedures params = .ok (some q)) :
    elaborateFrontend ast procedures params = elaborate q := by
  unfold frontendCoreAst at h
  unfold elaborateFrontend
  generalize hp : prepareFrontend ast { used := strings ast, procedures, params } = prepared at h
  cases prepared with
  | error e => cases h
  | ok result =>
    obtain ⟨decoded, state⟩ := result
    by_cases hcore : (state.expressions.isEmpty && state.hidden.isEmpty && frontendCoreQuery decoded) = true
    · simp only [bind, Except.bind, hcore, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq, Option.some.injEq] at h
      subst decoded
      simp [bind, Except.bind, hp, hcore]
    · simp [bind, Except.bind, pure, Except.pure, hcore] at h

end CypherLean.Elaborate
