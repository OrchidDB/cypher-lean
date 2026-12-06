import CypherLean.Gremlin.Parser
import CypherLean.GraphIR
import CypherLean.Lower
import CypherLean.Sql.Dml

/-!
# Gremlin elaboration (reads & writes) wired into the certified SQL optimizer

Elaborates Gremlin traversals against a `Mapping`:
- **Read traversals** elaborate to `GraphIR.Plan` (with `language := .gremlin`),
  lower via `lowerPlan` to `Sql.Query`, and optimize via `Sql.optimizeWith` +
  `Sql.chooseTopPlan`.
- **Write traversals** (`addV`, `addE`, `property`, `drop`, `mergeV`) elaborate to
  `Sql.Statement.dml`, where every read prefix / match query elaborates to
  `GraphIR.Plan`, lowers via `lowerPlan`, and optimizes via `Sql.optimizeWith`
  (certified by `Sql.Dml.optimizeWith_sound`).
-/

namespace CypherLean.Elaborate.Gremlin

open CypherLean GraphIR
open CypherLean.Gremlin

private def gremlinPolicy : GraphIR.Policy :=
  { language := .cypher
    resultForm := .rowSet
    multiplicity := .bag
    propertyMissing := .nullOnMissing
    optionalMissing := .null }

private def gremlinLit : CypherLean.Gremlin.Value → Except String GraphIR.Lit
  | .null => pure .null
  | .bool b => pure (.bool b)
  | .num (.int _ n) => pure (.int n)
  | .num (.float f) => pure (.float f.toBits.toNat)
  | .num (.double f) => pure (.float f.toBits.toNat)
  | .str s => pure (.string s)
  | v => throw s!"Gremlin SQL lowering: unsupported literal value {v.javaString}"

private def argToLit : Arg → Except String GraphIR.Lit
  | .lit v => gremlinLit v
  | _ => throw "Gremlin SQL lowering: expected literal argument"

private def argToStr : Arg → Except String String
  | .lit (.str s) => pure s
  | _ => throw "Gremlin SQL lowering: expected string argument"

private def argToNat : Arg → Except String Nat
  | .lit (.num (.int _ n)) =>
    if n < 0 then throw s!"Gremlin SQL lowering: expected non-negative integer, got {n}"
    else pure n.toNat
  | _ => throw "Gremlin SQL lowering: expected integer argument"

private def findNodeMapping (m : Mapping) (label : String) : Except String NodeMapping :=
  match m.nodes.find? (·.label == label) with
  | some nm => pure nm
  | none => throw s!"Gremlin SQL lowering: unknown vertex label '{label}'"

private def findEdgeMapping (m : Mapping) (rel : String) : Except String EdgeMapping :=
  match m.edges.find? (·.relationship == rel) with
  | some em => pure em
  | none => throw s!"Gremlin SQL lowering: unknown edge label '{rel}'"

private def resolveNodePropCol (nm : NodeMapping) (prop : String) : Except String String :=
  match nm.properties.find? (·.1 == prop) with
  | some (_, col) => pure col
  | none =>
    if nm.key.contains prop then pure prop
    else throw s!"Gremlin SQL lowering: unknown property '{prop}' on label '{nm.label}'"

private def resolveEdgePropCol (em : EdgeMapping) (prop : String) : Except String String :=
  match em.properties.find? (·.1 == prop) with
  | some (_, col) => pure col
  | none =>
    if em.id.contains prop then pure prop
    else throw s!"Gremlin SQL lowering: unknown property '{prop}' on edge '{em.relationship}'"

private partial def predExpr (lhs : GraphIR.Expr) : Arg → Except String GraphIR.Expr
  | .lit v => do pure (.binary .eq lhs (.lit (← gremlinLit v)))
  | .call name args => do
    let short := (name.splitOn ".").getLast!
    match short, args.toList with
    | "eq", [a] => pure (.binary .eq lhs (.lit (← argToLit a)))
    | "neq", [a] => pure (.binary .neq lhs (.lit (← argToLit a)))
    | "lt", [a] => pure (.binary .lt lhs (.lit (← argToLit a)))
    | "lte", [a] => pure (.binary .lte lhs (.lit (← argToLit a)))
    | "gt", [a] => pure (.binary .gt lhs (.lit (← argToLit a)))
    | "gte", [a] => pure (.binary .gte lhs (.lit (← argToLit a)))
    | "inside", [a, b] =>
      pure (.binary .and (.binary .gt lhs (.lit (← argToLit a)))
                         (.binary .lt lhs (.lit (← argToLit b))))
    | "between", [a, b] =>
      pure (.binary .and (.binary .gte lhs (.lit (← argToLit a)))
                         (.binary .lt lhs (.lit (← argToLit b))))
    | "outside", [a, b] =>
      pure (.binary .or (.binary .lt lhs (.lit (← argToLit a)))
                        (.binary .gt lhs (.lit (← argToLit b))))
    | "within", xs => do
      let vals ← xs.mapM fun a => do
        match a with
        | .list ys => ys.toList.mapM argToLit
        | _ => pure [← argToLit a]
      let flat := vals.flatten
      match flat with
      | [] => pure (.lit (.bool false))
      | v :: vs => pure (vs.foldl (fun acc x => .binary .or acc (.binary .eq lhs (.lit x))) (.binary .eq lhs (.lit v)))
    | "without", xs => do
      let vals ← xs.mapM fun a => do
        match a with
        | .list ys => ys.toList.mapM argToLit
        | _ => pure [← argToLit a]
      let flat := vals.flatten
      match flat with
      | [] => pure (.lit (.bool true))
      | v :: vs => pure (vs.foldl (fun acc x => .binary .and acc (.binary .neq lhs (.lit x))) (.binary .neq lhs (.lit v)))
    | "startingWith", [a] => pure (.stringPredicate .startsWith lhs (.lit (← argToLit a)))
    | "endingWith", [a] => pure (.stringPredicate .endsWith lhs (.lit (← argToLit a)))
    | "containing", [a] => pure (.stringPredicate .contains lhs (.lit (← argToLit a)))
    | "not", [a] => pure (.not (← predExpr lhs a))
    | "and", [a, b] => pure (.binary .and (← predExpr lhs a) (← predExpr lhs b))
    | "or", [a, b] => pure (.binary .or (← predExpr lhs a) (← predExpr lhs b))
    | _, _ => throw s!"Gremlin SQL lowering: unsupported predicate {name}"
  | _ => throw "Gremlin SQL lowering: unsupported predicate argument"

/-- State tracked while lowering a chain of read Gremlin steps to `GraphIR.Node`. -/
structure ReadState where
  node : GraphIR.Node
  curBinding : String
  curLabel : Option String := none
  aliases : List (String × String) := []
  nextVar : Nat := 0
  projected : Option (List String) := none

private def freshBinding (st : ReadState) (pfx : String := "_v") : String × ReadState :=
  (s!"{pfx}{st.nextVar}", { st with nextVar := st.nextVar + 1 })

private def inferSingleLabel (m : Mapping) : Option String :=
  match m.nodes with
  | [nm] => some nm.label
  | _ => none

private def targetLabelFor (m : Mapping) (srcLabel : Option String) (relTypes : List String)
    (dir : GraphIR.Direction) : Option String :=
  let candidates := m.edges.filter fun e =>
    (relTypes.isEmpty || relTypes.contains e.relationship) &&
    match dir, srcLabel with
    | .out, some sl => e.sourceLabel == sl
    | .inbound, some sl => e.targetLabel == sl
    | .both, some sl => e.sourceLabel == sl || e.targetLabel == sl
    | _, none => true
  let targets := (candidates.map fun e =>
    match dir, srcLabel with
    | .out, _ => e.targetLabel
    | .inbound, _ => e.sourceLabel
    | .both, some sl => if e.sourceLabel == sl then e.targetLabel else e.sourceLabel
    | .both, none => e.targetLabel).eraseDups
  match targets with
  | [l] => some l
  | _ => none

private def makeExpandSpec (src tgt : String) (relTypes : List String) (dir : GraphIR.Direction)
    (targetLabels : LabelExpr := .any) (minLen : Nat := 1) (maxLen : Option Nat := some 1) : ExpandSpec :=
  { graph := ""
    source := src
    target := tgt
    targetMode := .bindNew
    targetLabels
    relBinding := none
    relTypes := if relTypes.isEmpty then .any else .anyOf relTypes
    dir
    length := ⟨minLen, maxLen⟩
    history := none
    path := none
    pathMode := .walk
    matchMode := .repeatableElements
    pathMaterialization := .none
    pathUpdate := .none }

/-- Lower a read-only Gremlin step sequence to a `ReadState` (before wrapping in `graphReturn`). -/
partial def elaborateReadSteps (m : Mapping) (steps : List Step) : Except String ReadState := do
  -- Look ahead for `V().hasLabel(...)` so `graphNodeScan` gets the concrete label immediately
  let (initLabel, restSteps) ← match steps with
    | .mk "V" vArgs :: .mk "hasLabel" lblArgs :: rest =>
      if vArgs.isEmpty && lblArgs.size == 1 then
        pure (some (← argToStr lblArgs[0]!), rest)
      else
        pure (inferSingleLabel m, steps.drop 1)
    | .mk "V" _ :: rest =>
      pure (inferSingleLabel m, rest)
    | _ => throw "Gremlin SQL lowering: traversal must start with V() (or a write step)"
  let lblExpr : LabelExpr := match initLabel with
    | some l => .anyOf [l]
    | none => .any
  let mut st : ReadState := {
    node := .graphNodeScan "" "_v0" lblExpr
    curBinding := "_v0"
    curLabel := initLabel
    nextVar := 1
  }
  -- If V(id) had an explicit id argument, filter on the node's key column
  if let some (Step.mk "V" vArgs) := (steps[0]? : Option Step) then
    if vArgs.size == 1 then
      let idLit ← argToLit vArgs[0]!
      let keyProp := match st.curLabel.bind (fun l => m.nodes.find? (·.label == l)) with
        | some nm => nm.key.headD "id"
        | none => "id"
      st := { st with node := .graphFilter (.binary .eq (.property st.curBinding keyProp .nullOnMissing) (.lit idLit)) st.node }
  let mut idx := 0
  let arr := restSteps.toArray
  while idx < arr.size do
    let s := arr[idx]!
    idx := idx + 1
    match s.name with
    | "hasLabel" =>
      let labels ← s.args.toList.mapM argToStr
      match labels with
      | [l] =>
        if st.node matches .graphNodeScan _ _ .any then
          st := { st with node := .graphNodeScan "" st.curBinding (.anyOf [l]), curLabel := some l }
        else
          st := { st with curLabel := some l }
      | _ => throw "Gremlin SQL lowering: hasLabel() requires a single label"
    | "has" =>
      match s.args.toList with
      | [kArg] =>
        let prop ← argToStr kArg
        st := { st with node := .graphFilter (.isNotNull (.property st.curBinding prop .nullOnMissing)) st.node }
      | [kArg, vArg] =>
        let prop ← argToStr kArg
        let cond ← predExpr (.property st.curBinding prop .nullOnMissing) vArg
        st := { st with node := .graphFilter cond st.node }
      | [lblArg, kArg, vArg] =>
        let l ← argToStr lblArg
        let prop ← argToStr kArg
        let cond ← predExpr (.property st.curBinding prop .nullOnMissing) vArg
        let base := if st.node matches .graphNodeScan _ _ .any then
            .graphNodeScan "" st.curBinding (.anyOf [l])
          else st.node
        st := { st with node := .graphFilter cond base, curLabel := some l }
      | _ => throw "Gremlin SQL lowering: unsupported has() arity"
    | "hasNot" =>
      let prop ← argToStr s.args[0]!
      st := { st with node := .graphFilter (.isNull (.property st.curBinding prop .nullOnMissing)) st.node }
    | "out" | "in" | "both" =>
      let dir : GraphIR.Direction := match s.name with
        | "out" => .out | "in" => .inbound | _ => .both
      let rels ← s.args.toList.mapM argToStr
      let (tgt, st1) := freshBinding st
      let tgtLbl := targetLabelFor m st.curLabel rels dir
      let tgtLblExpr : LabelExpr := match tgtLbl with
        | some l => .anyOf [l]
        | none => .any
      let spec := makeExpandSpec st.curBinding tgt rels dir tgtLblExpr
      st := { st1 with node := .graphExpand spec st.node, curBinding := tgt, curLabel := tgtLbl }
    | "as" =>
      for a in s.args do
        let lbl ← argToStr a
        st := { st with aliases := (lbl, st.curBinding) :: st.aliases }
    | "values" =>
      let props ← s.args.toList.mapM argToStr
      let items := props.map fun p =>
        ProjectionItem.mk p (.property st.curBinding p .nullOnMissing)
      st := { st with
        node := .graphProject .replaceScope items .propagateError st.node
        projected := some props }
    | "id" =>
      let keyProp := match st.curLabel.bind (fun l => m.nodes.find? (·.label == l)) with
        | some nm => nm.key.headD "id"
        | none => "id"
      st := { st with
        node := .graphProject .replaceScope [⟨"id", .property st.curBinding keyProp .nullOnMissing⟩] .propagateError st.node
        projected := some ["id"] }
    | "select" =>
      let names ← s.args.toList.mapM argToStr
      let items ← names.mapM fun n => do
        match st.aliases.lookup n with
        | some b => pure (ProjectionItem.mk n (.binding b))
        | none => throw s!"Gremlin SQL lowering: unknown step label '{n}' in select()"
      st := { st with
        node := .graphProject .replaceScope items .propagateError st.node
        projected := some names }
    | "dedup" =>
      let keys := st.projected.getD [st.curBinding]
      st := { st with node := .graphDistinct keys .row .notApplicable st.node }
    | "limit" =>
      let n ← argToNat s.args[0]!
      st := { st with node := .graphSlice 0 (some n) none st.node }
    | "skip" =>
      let n ← argToNat s.args[0]!
      st := { st with node := .graphSlice n none none st.node }
    | "range" =>
      let lo ← argToNat s.args[0]!
      let hi ← argToNat s.args[1]!
      let fetch := if hi ≥ lo then some (hi - lo) else some 0
      st := { st with node := .graphSlice lo fetch none st.node }
    | "count" =>
      st := { st with
        node := .graphAggregate [] [⟨.countRows, "count", none, false⟩] ["count"] st.node
        projected := some ["count"] }
    | "order" =>
      -- Consume any immediately following `.by(...)` modulators
      let mut keys : List SortKey := []
      while idx < arr.size && arr[idx]!.name == "by" do
        let byStep := arr[idx]!
        idx := idx + 1
        let (expr, dir) ← match byStep.args.toList with
          | [] => pure (.binding st.curBinding, SortDir.asc)
          | [.enum _ d] => pure (.binding st.curBinding, if d == "desc" || d == "decr" then SortDir.desc else SortDir.asc)
          | [pArg] => pure (.property st.curBinding (← argToStr pArg) .nullOnMissing, SortDir.asc)
          | [pArg, .enum _ d] => pure (.property st.curBinding (← argToStr pArg) .nullOnMissing, if d == "desc" || d == "decr" then SortDir.desc else SortDir.asc)
          | _ => throw "Gremlin SQL lowering: unsupported order().by() arguments"
        keys := keys ++ [⟨expr, dir, .providerDefined⟩]
      if keys.isEmpty then
        keys := [⟨.binding st.curBinding, .asc, .providerDefined⟩]
      st := { st with node := .graphSort keys st.node }
    | "identity" => pure ()
    | other => throw s!"Gremlin SQL lowering: unsupported read step '{other}()'"
  return st

/-- Elaborate a read-only Gremlin traversal into a `GraphIR.Plan`. -/
def elaborateGremlinRead (m : Mapping) (t : Traversal) : Except String GraphIR.Plan := do
  let st ← elaborateReadSteps m t.steps.toList
  let (node, fields) := match st.projected with
    | some fs => (st.node, fs)
    | none =>
      -- Project the key column(s) of the current vertex binding
      match st.curLabel.bind (fun l => m.nodes.find? (·.label == l)) with
      | some nm =>
        let items := nm.key.map fun k => ProjectionItem.mk k (.property st.curBinding k .nullOnMissing)
        (.graphProject .replaceScope items .propagateError st.node, nm.key)
      | none => (st.node, [st.curBinding])
  return { policy := gremlinPolicy, root := .graphReturn fields .rowSet node }

private def isWriteStepName (n : String) : Bool :=
  ["addV", "addE", "property", "drop", "mergeV", "mergeE"].contains n

/-- Whether a Gremlin traversal performs graph mutations. -/
def isWriteTraversal (t : Traversal) : Bool :=
  t.steps.any fun s => isWriteStepName s.name

/-- Lower a `GraphIR.Plan` and optimize it with the certified SQL optimizer. -/
private def lowerAndOptimize (m : Mapping) (choice : Sql.PlanChoice) (plan : GraphIR.Plan) :
    Except String Sql.Query := do
  let q ← lowerPlan m plan
  let opt := Sql.optimizeWith m choice q
  pure (Sql.chooseTopPlan m choice.join opt)

/-- Lower a `GraphIR.Plan` and optimize it with `Sql.optimizeWith` (for DML subqueries,
preserving exact row semantics via `Sql.Dml.optimizeWith_sound`). -/
private def lowerAndOptimizeSubquery (m : Mapping) (choice : Sql.PlanChoice) (plan : GraphIR.Plan) :
    Except String Sql.Query := do
  let q ← lowerPlan m plan
  pure (Sql.optimizeWith m choice q)

/-- Parse property arguments `(k, v)` or `(Cardinality, k, v)` into `(propName, litExpr)`. -/
private def extractPropPairs (s : Step) : Except String (List (String × Sql.Expr)) := do
  let args := match s.args.toList with
    | .enum _ _ :: rest => rest
    | xs => xs
  match args with
  | [.map kvs] =>
    kvs.toList.mapM fun (k, v) => do
      pure (← argToStr k, Sql.Expr.lit (← argToLit v))
  | [kArg, vArg] =>
    pure [(← argToStr kArg, Sql.Expr.lit (← argToLit vArg))]
  | _ => throw "Gremlin SQL lowering: property() expects (key, value) or (map)"

/-- Compile a Gremlin traversal (read OR write) into an optimized `Sql.Statement`.
All read queries and all read subqueries embedded in writes pass through
`Optimize/Pipeline.lean` (`Sql.optimizeWith` / `Sql.chooseTopPlan`). -/
def compileGremlinStatement (m : Mapping) (choice : Sql.PlanChoice) (t : Traversal) :
    Except String Sql.Statement := do
  let steps := t.steps.toList
  if !isWriteTraversal t then
    let plan ← elaborateGremlinRead m t
    return .query (← lowerAndOptimize m choice plan)
  -- Case 1: `g.addV('Label').property('k', v)...`
  match steps with
  | .mk "addV" vArgs :: propSteps =>
    if propSteps.all (·.name == "property") then
      let label ← match vArgs.toList with
        | [a] => argToStr a
        | [] =>
          match inferSingleLabel m with
          | some l => pure l
          | none => throw "Gremlin SQL lowering: addV() requires an explicit label"
        | _ => throw "Gremlin SQL lowering: invalid addV() arguments"
      let nm ← findNodeMapping m label
      let pairs := (← propSteps.mapM extractPropPairs).flatten
      let mapped ← pairs.mapM fun (prop, expr) => do
        pure (← resolveNodePropCol nm prop, expr)
      if mapped.isEmpty then
        throw s!"Gremlin SQL lowering: addV('{label}') requires at least one property"
      let cols := mapped.map Prod.fst
      let vals := mapped.map Prod.snd
      return .dml [.insertValues nm.table cols [vals]]
    else
      throw "Gremlin SQL lowering: only property() steps may follow addV()"
  | _ => pure ()
  -- Split into read prefix + trailing write suffix
  let firstWriteIdx := steps.findIdx (fun s => isWriteStepName s.name)
  let prefixSteps := steps.take firstWriteIdx
  let suffixSteps := steps.drop firstWriteIdx
  match suffixSteps with
  -- Case 2: `g.<readPrefix>.drop()`
  | [.mk "drop" _] =>
    let st ← elaborateReadSteps m prefixSteps
    let some lbl := st.curLabel | throw "Gremlin SQL lowering: drop() requires a known vertex label"
    let nm ← findNodeMapping m lbl
    let keyItems := nm.key.map fun k => ProjectionItem.mk k (.property st.curBinding k .nullOnMissing)
    let plan : GraphIR.Plan := {
      policy := gremlinPolicy
      root := .graphReturn nm.key .rowSet (.graphProject .replaceScope keyItems .propagateError st.node)
    }
    let src ← lowerAndOptimizeSubquery m choice plan
    let joinCols := nm.key.map fun k => (k, k)
    return .dml [.deleteUsing nm.table src joinCols]
  -- Case 3: `g.<readPrefix>.property(k1, v1).property(k2, v2)...`
  | (.mk "property" _) :: _ =>
    unless suffixSteps.all (·.name == "property") do
      throw "Gremlin SQL lowering: unsupported steps after property()"
    let st ← elaborateReadSteps m prefixSteps
    let some lbl := st.curLabel | throw "Gremlin SQL lowering: property() update requires a known vertex label"
    let nm ← findNodeMapping m lbl
    let pairs := (← suffixSteps.mapM extractPropPairs).flatten
    let assigns ← pairs.mapM fun (prop, expr) => do
      pure (← resolveNodePropCol nm prop, expr)
    let keyItems := nm.key.map fun k => ProjectionItem.mk k (.property st.curBinding k .nullOnMissing)
    let plan : GraphIR.Plan := {
      policy := gremlinPolicy
      root := .graphReturn nm.key .rowSet (.graphProject .replaceScope keyItems .propagateError st.node)
    }
    let src ← lowerAndOptimizeSubquery m choice plan
    let joinCols := nm.key.map fun k => (k, k)
    return .dml [.updateFrom nm.table assigns src joinCols]
  -- Case 4: `g.<readPrefix>.addE('REL').to(<toTrav>)[.property(k, v)...]`
  | (.mk "addE" eArgs) :: rest =>
    let rel ← argToStr eArgs[0]!
    let em ← findEdgeMapping m rel
    let (toStep?, propSteps) := match rest with
      | (s@(.mk "to" _)) :: ps => (some s, ps)
      | ps => (none, ps)
    let some toStep := toStep? | throw "Gremlin SQL lowering: addE() requires a .to(...) modulator"
    unless propSteps.all (·.name == "property") do
      throw "Gremlin SQL lowering: only property() steps may follow addE().to(...)"
    let srcSt ← elaborateReadSteps m prefixSteps
    let tgtSteps ← match (toStep.args[0]? : Option Arg) with
      | some (Arg.trav ts) => pure ts.toList
      | _ => throw "Gremlin SQL lowering: addE().to(...) expects a traversal"
    let _ ← elaborateReadSteps m tgtSteps
    -- Rename target binding to avoid collision with source binding
    let tgtBinding := "_tgt"
    let tgtNode := match tgtSteps with
      | .mk "V" _ :: .mk "hasLabel" lblArgs :: _ =>
        match (lblArgs[0]? : Option Arg) with
        | some (Arg.lit (.str l)) => GraphIR.Node.graphNodeScan "" tgtBinding (.anyOf [l])
        | _ => GraphIR.Node.graphNodeScan "" tgtBinding (.anyOf [em.targetLabel])
      | _ => GraphIR.Node.graphNodeScan "" tgtBinding (.anyOf [em.targetLabel])
    -- Apply any `has` filters from tgtSteps onto `tgtNode`
    let tgtFiltered ← tgtSteps.foldlM (fun acc s =>
      match s with
      | .mk "has" #[kArg, vArg] => do
        let prop ← argToStr kArg
        let cond ← predExpr (.property tgtBinding prop .nullOnMissing) vArg
        pure (.graphFilter cond acc)
      | .mk "V" #[idArg] => do
        let nmT ← findNodeMapping m em.targetLabel
        let keyProp := nmT.key.headD "id"
        pure (.graphFilter (.binary .eq (.property tgtBinding keyProp .nullOnMissing) (.lit (← argToLit idArg))) acc)
      | _ => pure acc) tgtNode
    let nmSrc ← findNodeMapping m em.sourceLabel
    let nmTgt ← findNodeMapping m em.targetLabel
    let combined : GraphIR.Node := .graphApply .inner [] [tgtBinding] .null srcSt.node tgtFiltered
    let srcItems := (em.sourceKey.zip nmSrc.key).map fun (ek, nk) =>
      ProjectionItem.mk ek (.property srcSt.curBinding nk .nullOnMissing)
    let tgtItems := (em.targetKey.zip nmTgt.key).map fun (ek, nk) =>
      ProjectionItem.mk ek (.property tgtBinding nk .nullOnMissing)
    let propPairs := (← propSteps.mapM extractPropPairs).flatten
    let propItems ← propPairs.mapM fun (prop, expr) => do
      let col ← resolveEdgePropCol em prop
      match expr with
      | .lit l => pure (ProjectionItem.mk col (.lit l))
      | _ => throw "Gremlin SQL lowering: edge property value must be a literal"
    let allItems := srcItems ++ tgtItems ++ propItems
    let cols := allItems.map (·.alias)
    let plan : GraphIR.Plan := {
      policy := gremlinPolicy
      root := .graphReturn cols .rowSet (.graphProject .replaceScope allItems .propagateError combined)
    }
    let src ← lowerAndOptimizeSubquery m choice plan
    return .dml [.insertSelect em.table cols src]
  -- Case 5: `g.mergeV([T.label: 'Label', k: v, ...])`
  | [.mk "mergeV" mArgs] =>
    let kvs : List (Arg × Arg) ← match (mArgs[0]? : Option Arg) with
      | some (Arg.map xs) => pure xs.toList
      | _ => throw "Gremlin SQL lowering: mergeV() expects a map literal"
    let lblOpt ← kvs.findSomeM? fun (k, v) =>
      match k with
      | .enum _ "label" => some <$> argToStr v
      | _ => pure none
    let label ← match lblOpt with
      | some l => pure l
      | none =>
        match inferSingleLabel m with
        | some l => pure l
        | none => throw "Gremlin SQL lowering: mergeV() requires T.label"
    let nm ← findNodeMapping m label
    let mut mapped : List (String × Sql.Expr) := []
    for (k, v) in kvs do
      match k with
      | .enum _ "label" => pure ()
      | .enum _ "id" =>
        let keyCol := nm.key.headD "id"
        mapped := mapped ++ [(keyCol, .lit (← argToLit v))]
      | _ =>
        let col ← resolveNodePropCol nm (← argToStr k)
        mapped := mapped ++ [(col, .lit (← argToLit v))]
    if mapped.isEmpty then throw "Gremlin SQL lowering: mergeV() requires at least one property"
    return .dml [.insertValues nm.table (mapped.map Prod.fst) [mapped.map Prod.snd]]
  | _ => throw "Gremlin SQL lowering: unsupported write traversal shape"

/-- Parse and compile a Gremlin text traversal (read or write) into an optimized `Sql.Statement`. -/
def compileGremlinText (m : Mapping) (choice : Sql.PlanChoice) (source : String) :
    Except String Sql.Statement := do
  let t ← CypherLean.Gremlin.Parser.parse source
  compileGremlinStatement m choice t

end CypherLean.Elaborate.Gremlin
