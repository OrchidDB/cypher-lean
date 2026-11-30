import Std.Data.HashMap
import Std.Data.HashSet
import CypherLean.Elaborate.Query
import CypherLean.Cypher.Wire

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
    liftM (elabPatternPart history sc node part)) (input, scope)

private def runtimeClause (scope : List String) (input : Node) (clause : Cypher.Clause) :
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
  | .with .. | .return .. =>
    let hidden := (← get).hidden
    liftM (elabClause (scope.filter (!hidden.contains ·)) input clause)
  | _ => liftM (elabClause scope input clause)

private def runtimeClauses (clauses : List Cypher.Clause) (seed : Node)
    (scope : List String) (requireReturn : Bool) : ElabM Node := do
  let mut input := seed
  let mut sc := scope
  let mut returned := false
  for clause in clauses do
    if returned then throw "RETURN must be the final clause"
    let (node, nextScope, isReturn) ← runtimeClause sc input clause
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
    if includes (fun e => kind e == "fn" && fnName e == "rand") j then
      throw "rand() in a list comprehension requires per-row evaluation"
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
    if includes requiresRelational predicate then
      throw "relational expressions inside a quantifier predicate require its item scope"
    let (pred, _) ← wireExpr (item :: scope) .graphOneRow predicate
    let q ← str "q"
    let quantifier : QuantifierKind ← match q with
      | "all" => pure .all | "any" => pure .any | "none" => pure .none | "single" => pure .single
      | _ => throw s!"unknown quantifier {q}"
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
  | "patternComp" =>
    if (Wire.opt j "pathVar").isSome then throw "named paths in comprehensions are unsupported"
    let part := WireValue.mkObj [("pathVar", .null), ("elem", ← field "pattern")]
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
    let prepared ← prepare query
    let .mk clauses [] ← liftM (Wire.query prepared)
      | throw "UNION in an EXISTS predicate is unsupported"
    let plan ← runtimeClauses clauses seed captures false
    let node := match plan with | .graphReturn _ _ inner => inner | _ => plan
    let (result, _) ← rewriteNode captures node
    return (result, captures)
  let parts ← liftM (Wire.arr body "pattern")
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
    pure (.graphExpand spec n, (scope ++ [spec.target] ++ spec.relBinding.toList).eraseDups)
  | .graphFilter e input => do
    let (n, scope) ← rewriteNode outer input
    pure (← rewriteFilter scope n e, scope)
  | .graphProject mode items policy input => do
    let (n, scope) ← rewriteNode outer input
    let (items, n) ← rewriteItems scope n items
    pure (.graphProject mode items policy n, items.map (·.alias))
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

/-- Elaborate Cypher AST JSON using the checked core and the runtime clause extensions. -/
def elaborateFrontend (ast : WireValue) : Except String Plan := do
  let action : ElabM Plan := do
    let prepared ← prepare ast
    let .mk first rest ← liftM (Wire.query prepared)
    let mut root ← runtimeClauses first .graphOneRow [] true
    for (all, clauses) in rest do
      let right ← runtimeClauses clauses .graphOneRow [] true
      root := .graphUnion all .byPosition root right
    if !(← get).expressions.isEmpty then
      let (rewritten, _) ← rewriteNode [] root
      root := rewritten
    pure ⟨cypherPolicy, root⟩
  return (← action { used := strings ast }).1

end CypherLean.Elaborate
