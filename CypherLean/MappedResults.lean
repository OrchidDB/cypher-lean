import CypherLean.Optimize.Pipeline

/-! PostgreSQL row projections for the mapped execution interface. -/
namespace CypherLean

open GraphIR

private def jsonObject (fields : List (String × Sql.Expr)) : Sql.Expr :=
  .fn "map" (fields.flatMap fun (key, value) => [.lit (.string key), value])

private def jsonProps (fields : List (String × Sql.Expr)) : Sql.Expr :=
  .fn "jsonb_strip_nulls" [jsonObject fields]

private def mappedLabels (nm : NodeMapping) (lvl pos : Nat) (pre : String) : Sql.Expr :=
  let labels := (nm.allLabels.eraseDups.filter (!·.isEmpty)).mergeSort (fun a b => a ≤ b)
  labels.foldl (fun acc label =>
    let names : Sql.Expr := .caseWhen
      [(singleLabelSql nm lvl pos pre label, .array [.lit (.string label)])] (.array [])
    .arith .add acc names) (.array [])

private def nodeProperties (nm : NodeMapping) (lvl pos : Nat) (pre : String) :
    List (String × Sql.Expr) :=
  nm.properties.map fun (name, col) => (name, .col lvl pos (pre ++ col))

private def jsonField (value : Sql.Expr) (field : String) : Sql.Expr :=
  .fn "__graph_field" [value, .lit (.string field)]

/-- Keep physical identities inside graph values until the public result projection. -/
private def identified (key : Sql.Expr) (tag : String) (identity : Sql.Expr)
    (fields : List (String × Sql.Expr)) : Sql.Expr :=
  .caseWhen [(.isNotNull key, jsonObject [(tag, jsonObject fields), ("$identity", identity)])]
    (.lit .null)

private def nodeId (nm : NodeMapping) (keys : List Sql.Expr) : Sql.Expr :=
  .array [.lit (.string nm.label), .array keys]

private def relId (rel : RelMapping) (keys : List Sql.Expr) : Sql.Expr :=
  let partition := match rel with | .table e => e.table | .computed e => e.relationship
  let (source, target) := nearFarLabels .out rel
  .array ([rel.type, partition, source, target].map (Sql.Expr.lit ∘ Lit.string) ++ [.array keys])

private def packedNode (nm : NodeMapping) (lvl pos : Nat) (pre : String) : Sql.Expr :=
  let keys := nodeKey lvl pos nm pre
  identified (keys.headD (.lit .null)) "$node" (nodeId nm keys)
    [("labels", mappedLabels nm lvl pos pre), ("properties", jsonProps (nodeProperties nm lvl pos pre))]

private def packedRel (rel : RelMapping) (props : List (String × Sql.Expr))
    (ids : List Sql.Expr) : Sql.Expr :=
  identified (ids.headD (.lit .null)) "$relationship" (relId rel ids)
    [("type", .lit (.string rel.type)), ("properties", jsonProps props)]

private def packedSlot : Slot → Option Sql.Expr
  | .node lvl pos nm pre => some (packedNode nm lvl pos pre)
  | .rel rel props ids => some (packedRel rel props ids)
  | _ => none

private def pathStart (start : Sql.Expr) : Sql.Expr :=
  identified start "$path" (.array [jsonField start "$identity", .array []])
    [("start", start), ("segments", .array [])]

private def metadata (ctx : Ctx) (fn binding : String) : Option Sql.Expr := do
  let slot ← (ctxLookup ctx binding).toOption
  let guardValue := fun key value => Sql.Expr.caseWhen [(.isNotNull key, value)] (.lit .null)
  match fn, slot with
  | "cypher_path_start", s => pathStart <$> packedSlot s
  | "labels", .node lvl pos nm pre =>
    (nodeKey lvl pos nm pre).head?.map fun key => guardValue key (mappedLabels nm lvl pos pre)
  | "type", .rel r _ ids =>
    ids.head?.map fun key => guardValue key (.lit (.string r.type))
  | "properties", .node lvl pos nm pre =>
    (nodeKey lvl pos nm pre).head?.map fun key => guardValue key (jsonProps (nodeProperties nm lvl pos pre))
  | "properties", .rel _ props ids =>
    ids.head?.map fun key => guardValue key (jsonProps props)
  | "keys", .node lvl pos nm pre =>
    (nodeKey lvl pos nm pre).head?.map fun key =>
      guardValue key (.fn "keys" [jsonProps (nodeProperties nm lvl pos pre)])
  | "keys", .rel _ props ids =>
    ids.head?.map fun key => guardValue key (.fn "keys" [jsonProps props])
  | _, _ => none

private abbrev MetadataM := StateM Ctx

private def addExprBinding (expr : Sql.Expr) : MetadataM Expr := do
  let ctx ← get
  let names := ctx.map (·.1)
  let binding := ((List.range (ctx.length + 1)).map (fun i => s!"__mapped_expr_{i}"))
    |>.find? (!names.contains ·) |>.getD ""
  set ((binding, .val expr) :: ctx)
  pure (.binding binding)

private def packBinding (name : String) : MetadataM Expr := do
  let ctx ← get
  match (ctxLookup ctx name).toOption.bind packedSlot with
  | some expr => addExprBinding expr
  | none => pure (.binding name)

mutual

private partial def bindMetadata : Expr → MetadataM Expr
  | .call fn [.binding name] => do
    let ctx ← get
    match metadata ctx fn name with
    | some expr => addExprBinding expr
    | none => return .call fn [← packBinding name]
  | .call "cypher_has_label" [.binding name, label] => do
    let ctx ← get
    match ctxLookup ctx name with
    | .ok (.node ..) => return .call "cypher_has_label" [.binding name, label]
    | .ok (.rel rel _ (id :: _)) =>
      if let .lit (.string type) := label then
        addExprBinding (.caseWhen [(.isNotNull id, .lit (.bool (type == rel.type)))] (.lit .null))
      else return .call "__graph_has_label" [← packBinding name, label]
    | _ => return .call "__graph_has_label" [.binding name, label]
  | e@(.property name prop .nullOnMissing) => do
    if let .ok (.rel _ props _) := ctxLookup (← get) name then
      if !props.any (·.1 == prop) then return .lit .null
    pure e
  | .call fn args => return .call fn (← args.mapM packExpr)
  | .binary .div a@(.lit (.float n)) b@(.lit (.float d)) =>
    if n % (2^63) == 0 && d % (2^63) == 0 then
      addExprBinding (jsonObject [("$float", .lit (.string "NaN"))])
    else pure (.binary .div a b)
  | .binary op a b => return .binary op (← packExpr a) (← packExpr b)
  | .stringPredicate op a b => return .stringPredicate op (← packExpr a) (← packExpr b)
  | .not e => return .not (← packExpr e)
  | .isNull e => return .isNull (← bindMetadata e)
  | .isNotNull e => return .isNotNull (← bindMetadata e)
  | .list xs => return .list (← xs.mapM packExpr)
  | .caseWhen arms fallback =>
    return .caseWhen (← arms.mapM fun (c, v) => do pure (← packExpr c, ← packExpr v))
      (← fallback.mapM packExpr)
  | e => pure e

private partial def packExpr : Expr → MetadataM Expr
  | .binding name => packBinding name
  | e => bindMetadata e

end

private def lowerPacked (ctx : Ctx) (expr : Expr) : Except String Sql.Expr := do
  let (expr, ctx) := (packExpr expr).run ctx
  lowerExpr ctx expr

private def mappedItem (ctx : Ctx) (field : String) : Except String Sql.Expr := do
  match ← ctxLookup ctx field with
  | .val e =>
    ensure e.noAgg "returned value must not aggregate"
    pure e
  | slot =>
    let some value := packedSlot slot | throw s!"returning graph binding {field} requires materialization"
    pure value

private def mergeBranches (names : List String) (branches : List Sql.Query) : Sql.Query :=
  match branches with
  | [] => .mk false (names.map fun name => (.lit .null, name)) [] [.lit (.bool false)] none [] 0 none
  | first :: rest => rest.foldl (Sql.Select.unionAll names) first

private def projectBranch (items : List ProjectionItem) (F : Frag) : Except String Frag := do
  let projections ← items.mapM fun item => do
    let (expr, ctx) := (bindMetadata item.expr).run F.ctx
    projSlot ctx { item with expr }
  pure { F with ctx := projections }

/-- One orientation of one edge partition, with a normalized target and payload. -/
private def trailStep (m : Mapping) (lvl : Nat) (edge : EdgeMapping) (dir : Direction) (skipLoops : Bool) :
    Except String Sql.Query := do
  let ((nearLabel, nearCols), (farLabel, farCols)) := nearFar dir edge
  let near ← findUnique m.nodes (·.label == nearLabel) s!"node mapping for {nearLabel}"
  let far ← findUnique m.nodes (·.label == farLabel) s!"node mapping for {farLabel}"
  checkKeys near.key nearCols "trail source"
  checkKeys far.key farCols "trail target"
  ensure (!edge.id.isEmpty) "trail relationships need an id"
  let source := nodeId near (cols lvl 0 "" nearCols)
  let target := nodeId far (cols lvl 0 "" farCols)
  let ids := cols lvl 0 "" edge.id
  let relationship := packedRel (.table edge)
    (edge.properties.map fun (name, col) => (name, .col lvl 0 col)) ids
  let loop := conjE (eqExprs (cols lvl 0 "" nearCols) (cols lvl 0 "" farCols))
  let forward := Sql.Expr.lit (.string "forward")
  let direction := if dir != .inbound then forward
    else if nearLabel == farLabel then .caseWhen [(loop, forward)] (.lit (.string "backward"))
    else .lit (.string "backward")
  let segment := jsonObject [("direction", direction),
    ("relationship", relationship), ("node", packedNode far lvl 1 "")]
  let step := jsonObject [("from", source), ("to", target), ("id", relId (.table edge) ids),
    ("segment", segment)]
  let filters := eqExprs (cols lvl 0 "" farCols) (nodeKey lvl 1 far "") ++
    (if skipLoops && nearLabel == farLabel then [.not loop] else [])
  pure (.mk false [(step, "step")] [.item (.table edge.table), .item (.table far.table)]
    filters none [] 0 none)

private def trailHistory (ctx : Ctx) (history : Option String) : Except String Sql.Expr := do
  match history.bind (fun name => (ctxLookup ctx name).toOption) with
  | none => pure (.array [])
  | some (.path edges) => pure (.array (edges.map fun (rel, keys) => relId rel keys))
  | some (.val value) => pure value
  | _ => throw "trail needs a materialized relationship history"

private def trailBranches (m : Mapping) (lvl base : Nat) (F : Frag)
    (spec : ExpandSpec) : Except String (List Frag) := do
  ensure (spec.pathMode == .trail && spec.matchMode == .differentRelationships)
    "invalid trail expansion"
  if spec.length.max.any (· < spec.length.min) then return []
  let source ← ctxLookup F.ctx spec.source
  let (start, sourceId, sourceLabel) ← match source with
    | .node sl sp nm pre => do
      let keys := nodeKey sl sp nm pre
      let some first := keys.head? | throw "trail source needs a key"
      let id := Sql.Expr.caseWhen [(.isNotNull first, nodeId nm keys)] (.lit .null)
      pure (packedNode nm sl sp pre, id, some nm.label)
    | .val v => pure (v, jsonField (.fn "__graph_box" [v]) "$identity", none)
    | _ => throw "trail source needs a mapped node"
  ensure (!(m.computed.any fun e => labelMatch spec.relTypes e.relationship))
    "materialized trails need table-backed relationships"
  let edges := m.edges.filter fun e => labelMatch spec.relTypes e.relationship
  let directions := if spec.dir == .both then [Direction.out, Direction.inbound] else [spec.dir]
  -- A single hop only needs partitions connected to its source and target labels.
  let fixed := spec.length.min == 1 && spec.length.max == some 1
  let oriented := (edges.flatMap fun e => directions.map (e, ·)).filter fun (edge, dir) =>
    !fixed || sourceLabel.all (· == (nearFar dir edge).1.1)
  let targets ← if spec.targetMode == .existing then do
      match ← ctxLookup F.ctx spec.target with
      | .node _ _ target _ => pure [target]
      | .val _ => pure m.nodes
      | _ => throw "trail target needs a mapped node"
    else pure m.nodes
  let prior ← trailHistory F.ctx spec.history
  let pos := base + width F.froms
  let ranged := !singleHop spec || spec.pathMaterialization == .visitedEdgesAndVertices
  let targets := targets.filter fun target =>
    target.canMatch spec.targetLabels &&
      (!fixed || oriented.any fun (edge, dir) => (nearFar dir edge).2.1 == target.label) &&
      (spec.length.max != some 0 || sourceLabel.all (· == target.label))
  targets.mapM fun target => do
    let targetSlot := if spec.targetMode == .existing then (ctxLookup F.ctx spec.target).toOption else none
    let (tl, tp, tpre, addTable) := match targetSlot with
      | some (.node l p _ pre) => (l, p, pre, false)
      | _ => (lvl, pos + 1, "", true)
    let keys := nodeKey tl tp target tpre
    ensure (!keys.isEmpty) "trail target needs a key"
    let steps ← (oriented.filter fun (edge, dir) => !fixed || (nearFar dir edge).2.1 == target.label).mapM
      fun (edge, dir) => trailStep m (lvl + 1) edge dir (spec.dir == .both && dir == .inbound)
    let trail := Sql.Expr.col lvl pos "value"
    let segments := jsonField trail "segments"
    let ids := jsonField trail "ids"
    let relationships := Sql.Expr.fn "__graph_trail_relationships" [segments]
    let relationship := jsonField (.fn "head" [segments]) "relationship"
    let relValue := Sql.Expr.caseWhen [(.isNotNull trail, if ranged then relationships else relationship)] (.lit .null)
    let bound := spec.relBinding.bind fun name => (ctxLookup F.ctx name).toOption
    let reuse ← match bound with
      | none => pure []
      | some s => do
        let old ← match s with
          | .val e => pure e
          | _ =>
            let some value := packedSlot s | throw "reused relationship needs a mapped id"
            pure value
        pure [.cmp .eq old relValue]
    let ctx := match spec.history with
      | some name => (name, Slot.val (.arith .add prior ids)) :: F.ctx
      | none => F.ctx
    let ctx := match spec.relBinding with
      | some name => (name, Slot.val relValue) :: ctx
      | none => ctx
    let ctx := if spec.targetMode != .existing then (spec.target, .node tl tp target tpre) :: ctx else ctx
    let ctx := match spec.path with
      | none => ctx
      | some name =>
        let previous := match ctxLookup F.ctx name with
          | .ok (.val value) => value
          | _ => pathStart start
        let info := jsonField previous "$path"
        let original := jsonField info "start"
        let path := identified trail "$path"
          (.array [jsonField original "$identity", .arith .add (.fn "last" [jsonField previous "$identity"]) ids])
          [("start", original), ("segments", .arith .add (jsonField info "segments") segments)]
        (name, Slot.val path) :: ctx
    let max := spec.length.max.map (fun n => Sql.Expr.lit (.int n)) |>.getD (.lit .null)
    let targetId := nodeId target keys
    let eqId := fun x y => Sql.Expr.fn "__graph_id_equal" [x, y]
    let endFilter := eqId (jsonField trail "end") targetId
    let targetFilter := match targetSlot with
      | some (.val v) => [eqId (jsonField (.fn "__graph_box" [v]) "$identity") targetId]
      | _ => []
    let froms := F.froms ++ [.item (.unnest (.fn "__graph_trail"
      [.sub (mergeBranches ["step"] steps), sourceId, prior, .lit (.int spec.length.min), max]))] ++
      if addTable then [.item (.table target.table)] else []
    pure ⟨froms, F.conds ++ [endFilter] ++ targetFilter ++ labelConds target tl tp tpre spec.targetLabels ++ reuse, ctx⟩

private def expandBranches (m : Mapping) (lvl base : Nat) (input : Frag)
    (spec : ExpandSpec) : Except String (List Frag) := do
  let bound := spec.relBinding.bind fun name => (ctxLookup input.ctx name).toOption
  let constrain (frag : Frag) : Except String Frag := do
    match bound, spec.relBinding with
    | none, _ => pure frag
    | some (.rel old _ oldIds), some name =>
      let .rel rel _ ids ← ctxLookup frag.ctx name | throw "reused relationship needs an id"
      let condition ← if old = rel then do
          ensure (!oldIds.isEmpty && oldIds.length == ids.length) "reused relationship ids must align"
          pure (eqExprs oldIds ids)
        else pure [.lit (.bool false)]
      pure { frag with conds := frag.conds ++ condition }
    | _, _ => throw "reused relationship binding is not a single relationship"
  if let .ok frag := lowerExpand m lvl base input spec then
    if let .ok constrained := constrain frag then return [constrained]
  let packedEndpoint := [spec.source, spec.target].any fun name =>
    match ctxLookup input.ctx name with | .ok (.val _) => true | _ => false
  if !singleHop spec || spec.path.isSome || spec.pathMaterialization != .none || packedEndpoint ||
      (spec.history.any fun name => match ctxLookup input.ctx name with | .ok (.val _) => true | _ => false) ||
      (bound.any fun slot => match slot with | .val _ => true | _ => false) then
    return ← trailBranches m lvl base input spec
  let partitioned : Except String (List Frag) := do
    ensure (singleHop spec && expandSupported { spec with dir := .out } &&
      m.nodes.all (·.subtypes.isNone)) "partitioned expansion requires a fixed hop and physical labels"
    let .node _ _ node _ ← ctxLookup input.ctx spec.source | throw "hop source is not a node"
    let target ← if spec.targetMode == .existing then do
        let .node _ _ nm _ ← ctxLookup input.ctx spec.target | throw "hop target is not a node"
        pure (some nm.label)
      else pure none
    let dirs := if spec.dir == .both then [Direction.out, Direction.inbound] else [spec.dir]
    let choices := dirs.flatMap fun dir =>
      (relList m).filterMap fun rel =>
        let ends := nearFarLabels dir rel
        if okRel m { spec with dir } node.label rel &&
            target.all (· == ends.2) && !(spec.dir == .both && dir == .inbound && ends.1 == ends.2) then
          let dir := if spec.dir == .both && ends.1 == ends.2 then .both else dir
          some (dir, rel.type, ends.2)
        else none
    choices.mapM fun (dir, rel, label) => do
      constrain (← lowerExpand m lvl base input
        { spec with dir, relTypes := .allOf [rel], targetLabels := .allOf [label] })
  match partitioned with
  | .ok branches => pure branches
  | .error _ => trailBranches m lvl base input spec

private def mappedAgg (ctx : Ctx) (a : AggCall) : Except String Sql.Expr := do
  let (arg, ctx) := (a.arg.mapM packExpr).run ctx
  lowerAgg ctx { a with arg }

private def aggregateBranches (lvl : Nat) (group : List ProjectionItem) (aggs : List AggCall)
    (branches : List Frag) : Except String Frag := do
  let fields := group.map (·.alias) ++ aggs.map (·.alias)
  ensure fields.Nodup "duplicate aggregation output"
  if branches.isEmpty then
    let args := aggs.map fun a => { a with arg := a.arg.map fun _ => Expr.lit .null }
    let keys := group.map fun item => (Sql.Expr.lit .null, item.alias)
    let sums ← args.mapM fun a => do pure (← lowerAgg [] a, a.alias)
    let result := Sql.Select.mk false (keys ++ sums) [] [.lit (.bool false)]
      (some (keys.map Prod.fst)) [] 0 none
    return ⟨[.item (.derived result)], [], stageCtx lvl fields⟩
  if let [F] := branches then
    let gs ← group.mapM fun it => do
      let (expr, ctx) := (bindMetadata it.expr).run F.ctx
      (groupItem ctx { it with expr }) <|> (do
        let v ← lowerPacked F.ctx it.expr
        pure ([(v, it.alias)], [v], fun l p => .val (.col l p it.alias)))
    let sums ← aggs.mapM fun a => do pure (← mappedAgg F.ctx a, a.alias)
    let cols := (gs.flatMap (·.1)) ++ sums
    ensure (cols.map (·.2)).Nodup "duplicate aggregation column"
    let result := Sql.Select.mk false cols F.froms F.conds (some (gs.flatMap (·.2.1))) [] 0 none
    let ctx := (group.zip gs).map (fun (g, value) => (g.alias, value.2.2 lvl 0)) ++
      stageCtx lvl (aggs.map (·.alias))
    return ⟨[.item (.derived result)], [], ctx⟩
  let groupNames := group.map (·.alias)
  let args := aggs.filter (·.arg.isSome)
  let argNames := args.mapIdx fun i _ => s!"__aggregate_arg_{i}"
  let inputs := (groupNames ++ argNames).mapIdx fun i _ => s!"__aggregate_input_{i}"
  let argInputs := inputs.drop groupNames.length
  let groups := inputs.take groupNames.length |>.map (.col lvl 0 ·)
  let rowNames := if inputs.isEmpty then ["__aggregate_row"] else inputs
  let rows ← branches.mapM fun F => do
    let keys ← group.mapM (lowerPacked F.ctx ∘ (·.expr))
    let values ← args.mapM fun a => lowerPacked F.ctx (a.arg.getD (.lit .null))
    let cols := if inputs.isEmpty then [(.lit (.int 1), "__aggregate_row")] else (keys ++ values).zip inputs
    pure (.mk false cols F.froms F.conds none [] 0 none : Sql.Query)
  let ctx := (argNames.zip argInputs).map fun (name, col) => (name, Slot.val (.col lvl 0 col))
  let projections ← aggs.mapM fun a => do
    let arg := ((args.map (·.alias)).zip argNames).lookup a.alias |>.map Expr.binding
    pure (← lowerAgg ctx { a with arg }, a.alias)
  let result := Sql.Select.mk false (groups.zip groupNames ++ projections)
    [.item (.derived (mergeBranches rowNames rows))] [] (some groups) [] 0 none
  pure ⟨[.item (.derived result)], [], stageCtx lvl fields⟩

/-- Keep disjoint table branches as fragments until the final row projection. -/
private partial def lowerBranches (m : Mapping) (lvl base : Nat) (outer : Ctx)
    (node : Node) : Except String (List Frag) :=
  match node with
  | .graphNodeScan _ binding labels => do
    if let .ok frag := lower m lvl base outer node then return [frag]
    ensure (decide (m.nodes.map (·.label)).Nodup) "partitioned scans require disjoint physical labels"
    pure ((m.nodes.filter (·.canMatch labels)).map fun nm =>
      ⟨[.item (.table nm.table)], labelConds nm lvl base "" labels,
        [(binding, .node lvl base nm "")]⟩)
  | .graphFilter condition input => do
    (← lowerBranches m lvl base outer input).mapM fun F => do
      let (condition, ctx) := (bindMetadata condition).run F.ctx
      pure { F with conds := F.conds ++ [← lowerExpr ctx condition] }
  | .graphProject mode items .propagateError input => do
    (← lowerBranches m lvl base outer input).mapM fun F => do
      let projected ← projectBranch items F
      match mode with
      | .replaceScope | .replaceCurrent => pure projected
      | .preserveVisible => pure { F with ctx := mergeCtx F.ctx projected.ctx (items.map (·.alias)) }
  | .graphExpand spec input => do
    let input ← lowerBranches m lvl base outer input
    return (← input.mapM (expandBranches m lvl base · spec)).flatten
  | .graphQuantifier kind item values pred output input => do
    (← lowerBranches m lvl base outer input).mapM fun F => do
      let value ← lowerPacked F.ctx values
      ensure (value.levelsBelow (lvl + 1)) "quantifier collection must be a plain SQL value"
      let ctx := F.ctx.map fun p => if p.2.levelsBelow (lvl + 1) then p else (p.1, .untracked)
      let pred ← lowerPacked ((item, .val (.col (lvl + 1) 0 "value")) :: ctx) pred
      pure { F with ctx := (output, .val (arrayQuantSql kind value pred)) :: F.ctx }
  | .graphUnwind values binding false input => do
    (← lowerBranches m lvl base outer input).mapM fun F => do
      let pos := base + width F.froms
      ensure (F.scoped lvl pos) "UNWIND input scope is invalid"
      let value ← lowerPacked F.ctx values
      pure ⟨F.froms ++ [.item (.unnest value)], F.conds,
        (binding, .val (.col lvl pos "value")) :: F.ctx⟩
  | .graphApply kind correlation outputs .null left right => do
    let parts ← (← lowerBranches m lvl base outer left).mapM fun L => do
      let rbase := base + width L.froms
      ensure (L.scoped lvl rbase) "internal: fragment refers past its FROM items"
      let captured := corrCtx L.ctx correlation
      match kind with
      | .inner =>
        let rs ← lowerBranches m lvl rbase captured right
        pure (rs.map fun R => ⟨L.froms ++ R.froms, L.conds ++ R.conds, mergeCtx L.ctx R.ctx outputs⟩)
      | .optional => do
        let branches ← lowerBranches m lvl rbase captured right
        if branches.isEmpty then
          let absent := outputs.map fun name => (name, Slot.val (.lit .null))
          return [{ L with ctx := mergeCtx L.ctx absent outputs }]
        if let [R] := branches then
          if let .ok items := asItems R.froms then
            let rightCtx := untrackPaths R.ctx
            if !items.isEmpty && (rightCtx.filter fun p => p.1 ∈ outputs).all (·.2.strict lvl rbase) then
              return [⟨L.froms ++ [.leftJoin items (conjE R.conds)], L.conds, mergeCtx L.ctx rightCtx outputs⟩]
        ensure (captured.all (·.2.levelsBelow (lvl + 1))) "invalid optional correlation"
        let branches ← lowerBranches m (lvl + 1) 0 captured right
        let rows ← branches.mapM fun R => do
          let items ← outputs.mapM fun name => do pure (← mappedItem R.ctx name, name)
          pure (Sql.Select.mk false items R.froms R.conds none [] 0 none)
        let query := mergeBranches outputs rows
        pure [⟨L.froms ++ [.leftJoin [.lateral query] (.lit (.bool true))], L.conds,
          mergeCtx L.ctx (stageCtx lvl outputs rbase) outputs⟩]
      | .semi | .anti => do
        ensure (captured.all (·.2.levelsBelow (lvl + 1))) "correlated subquery inputs must be plain values"
        let rs ← lowerBranches m (lvl + 1) 0 captured right
        let queries := rs.map fun R => Sql.Select.mk false [(.lit (.int 1), "one")] R.froms R.conds none [] 0 none
        let condition := Sql.Expr.exists (mergeBranches ["one"] queries)
        pure [{ L with conds := L.conds ++ [if kind == .semi then condition else .not condition] }]
      | .scalar => do
        ensure (captured.all (·.2.levelsBelow (lvl + 1))) "invalid scalar correlation"
        match right with
        | .graphCollect expr false [] name input =>
          ensure (outputs == [name]) "pattern comprehension must output its list"
          let rs ← lowerBranches m (lvl + 2) 0 captured input
          let rows ← rs.mapM fun R => do
            let v ← lowerPacked R.ctx expr
            pure (Sql.Select.mk false [(.fn "__graph_box" [v], "value")] R.froms R.conds none [] 0 none)
          let rows := mergeBranches ["value"] rows
          let collect := Sql.Expr.agg .collectList (.fn "__graph_box" [.col (lvl + 1) 0 "value"])
          let list := Sql.Select.mk false [(collect, name)]
            [.item (.lateral rows)] [] (some []) [] 0 none
          pure [{ L with ctx := (name, .val (.sub list)) :: L.ctx }]
        | _ => do
          ensure right.singleRow "scalar subquery must produce exactly one row"
          let [R] ← lowerBranches m (lvl + 1) 0 captured right | throw "invalid scalar result"
          let items ← outputs.mapM fun name => do pure (← mappedItem R.ctx name, name)
          pure [scalarFrag lvl base outputs L R items]
    pure parts.flatten
  | .graphSlice _ _ none _ | .graphSort .. | .graphDistinct _ .row _ _ => do
    ensure (base == 0) "WITH modifiers need a separate query level"
    let (offset, limit, child) := peelSlice node
    let (keys, child) := peelSort child
    let (distinct, child) := peelDistinct child
    let branches ← match child with
      | .graphProject .replaceScope items .propagateError input => do
        (← lowerBranches m lvl 0 outer input).mapM fun source => do
          let projected ← projectBranch items source
          let scope := if distinct.isSome then projected.ctx
            else mergeCtx source.ctx projected.ctx (items.map (·.alias))
          pure (projected, scope)
      | _ => do
        pure ((← lowerBranches m lvl 0 outer child).map fun F => (F, F.ctx))
    if let [(F, scope)] := branches then
      if let .ok frag := lowerStage lvl base F distinct keys offset limit then return [frag]
      if distinct.isNone then
        if let .ok slots := F.ctx.mapM (stageSlot F.ctx ∘ Prod.fst) then
          let cols := slots.flatMap Prod.fst
          let names := cols.map Prod.snd
          let (extra, order) ← lowerSortKeysLoop scope [] cols.length keys
          ensure (names ++ extra.map Prod.snd).Nodup "duplicate WITH sort column"
          let query := Sql.Select.mk false (cols ++ extra) F.froms F.conds none order offset limit
          let ctx := (F.ctx.zip slots).map fun ((name, _), _, slot) => (name, slot lvl 0)
          return [⟨[.item (.derived query)], [], ctx⟩]
    let fields := branches.head?.map (fun (F, _) => F.ctx.map Prod.fst) |>.getD []
    ensure (fields.Nodup && distinct.all (· == fields)) "invalid WITH fields"
    let rows ← branches.mapM fun (F, scope) => do
      let values ← fields.mapM (mappedItem F.ctx)
      let (extra, order) ← lowerSortKeysLoop scope fields fields.length keys
      let items := values.zip fields ++ extra
      pure ((.mk false items F.froms F.conds none [] 0 none : Sql.Query), extra.map Prod.snd, order)
    let (_, extras, order) :: _ := rows | pure []
    let names := fields ++ extras
    ensure names.Nodup "duplicate WITH sort column"
    let union := mergeBranches names (rows.map Prod.fst)
    let stage := Sql.Select.mk distinct.isSome (names.map fun f => (.col lvl 0 f, f))
      [.item (.derived union)] [] none order offset limit
    pure [⟨[.item (.derived stage)], [], stageCtx lvl fields⟩]
  | .graphAggregate group aggs _ input => do
    ensure (base == 0) "aggregation needs a separate query level"
    pure [← aggregateBranches lvl group aggs (← lowerBranches m lvl 0 outer input)]
  | _ => do pure [← lower m lvl base outer node]

/-- An alias-only RETURN can project an ordered WITH's union without changing
the inputs to its sort or moving evaluation of new expressions before the slice. -/
private def terminalWith (input : Node) :
    Option (List ProjectionItem × Nat × Option Nat × List SortKey × Node) := do
  let .graphProject .replaceScope items .propagateError staged := input | none
  guard (items.all fun item => match item.expr with | .binding _ => true | _ => false)
  let (offset, limit, staged) := peelSlice staged
  let (keys, child) := peelSort staged
  guard (!keys.isEmpty || offset != 0 || limit.isSome)
  guard (peelDistinct child).1.isNone
  pure (items, offset, limit, keys, child)

private def mappedQuery (m : Mapping) (root : Node) (allowInherited : Bool) : Except String Sql.Query := do
  let .graphReturn fields .rowSet input := root | throw "mapped projection requires a row-set return"
  let (offset, limit, input) := peelSlice input
  let (keys, input) := peelSort input
  let (distinct, input) := peelDistinct input
  ensure (distinct.all (· == fields) && fields.Nodup) "invalid return fields"
  if distinct.isSome then
    ensure (keys.all fun key =>
      match key.expr with
      | .property binding _ _ => fields.contains binding
      | expr => (sortBinding expr).any fields.contains)
      "mapped DISTINCT sort keys must come from the returned values"
  let inherited := if allowInherited && distinct.isNone && keys.isEmpty && offset == 0 && limit.isNone then
      terminalWith input
    else none
  let (aliases, offset, limit, keys, input) := match inherited with
    | some (items, off, lim, order, child) => (some items, off, lim, order, child)
    | none =>
      match input with
      | .graphProject .replaceScope items .propagateError child =>
        if distinct.isNone && !keys.isEmpty then (some items, offset, limit, keys, child)
        else (none, offset, limit, keys, input)
      | _ => (none, offset, limit, keys, input)
  let frags ← lowerBranches m 0 0 [] input
  if frags.isEmpty then return mergeBranches fields []
  let branches ← frags.mapM fun F => do
    let out ← match aliases with
      | some items => projectBranch items F
      | none => pure F
    let items ← fields.mapM (mappedItem out.ctx)
    let sortFields := match inherited with
      | some (items, _, _, _, _) => items.map fun (item : ProjectionItem) => sortBinding item.expr |>.getD ""
      | none => fields
    let sortCtx := if inherited.isSome then F.ctx
      else mergeCtx F.ctx out.ctx (out.ctx.map Prod.fst)
    let (keys, sortCtx) := (keys.mapM fun (key : SortKey) => do
      let expr ← bindMetadata key.expr
      pure { key with expr }).run sortCtx
    let (extra, order) ← lowerSortKeysLoop sortCtx sortFields fields.length keys
    let projections := items.zip fields ++ extra
    pure ((.mk false projections F.froms F.conds none [] 0 none : Sql.Query), extra.map (·.2), order)
  let (_, extras, order) :: _ := branches | throw "missing return branch"
  let names := fields ++ extras
  ensure names.Nodup "duplicate mapped projection columns"
  let result := mergeBranches names (branches.map Prod.fst)
  if distinct.isNone && order.isEmpty && offset == 0 && limit.isNone then return result
  let result := if distinct.isSome then
      Sql.Select.mk true (names.map fun n => (.col 0 0 n, n))
        [.item (.derived result)] [] none [] 0 none
    else result
  let visible := fields.map fun f => (Sql.Expr.col 0 0 f, f)
  let sorted := Sql.Select.mk false (visible ++ extras.map (fun f => (.col 0 0 f, f)))
    [.item (.derived result)] [] none order offset limit
  if extras.isEmpty then return sorted
  pure (.mk false visible [.item (.derived sorted)] [] none [] 0 none)

private def alignUnion (m : Mapping) (a b : Sql.Query) : Sql.Query × Sql.Query := Id.run do
  let ctx := Sql.OutputContext.forPostgres m
  let some left := a.outputSchema ctx [] | return (a, b)
  let some right := b.outputSchema ctx [] | return (a, b)
  let boxed := (left.zip right).map fun ((_, l), (_, r)) =>
    l != r && [l, r].any (fun t => t == .jsonb || t == .array .jsonb)
  if !boxed.any id then return (a, b)
  let align := fun (q : Sql.Query) (schema : Sql.OutputSchema) =>
    let items := (schema.zip boxed).map fun ((name, _), box) =>
      let col := Sql.Expr.col 0 0 name
      (if box then Sql.Expr.fn "__graph_box" [col] else col, name)
    Sql.Select.mk false items [.item (.derived q)] [] none [] 0 none
  return (align a left, align b right)

private def mappedRows (m : Mapping) : Node → Except String (List String × Sql.Query)
  | .graphUnion all .byPosition left right => do
    let (names, a) ← mappedRows m left
    let (other, b) ← mappedRows m right
    ensure (names.length == other.length) "UNION sides must return the same number of columns"
    let (a, b) := alignUnion m a b
    pure (names, unionResult all names a b)
  | root@(.graphReturn fields .rowSet _) => do
    pure (fields, ← mappedQuery m root true <|> mappedQuery m root false)
  | _ => throw "mapped projection requires a row-set return"

private def publicRows (fields : List String) (rows : Sql.Query) : Sql.Query :=
  let visible := fields.map fun f => (Sql.Expr.fn "__graph_public" [.col 0 0 f], f)
  let rows := match rows with
    | .mk false items [.item (.derived inner)] [] none [] 0 none =>
      let direct := items.all fun (expr, name) => match expr with
        | .col 0 0 field => field == name
        | _ => false
      if direct && items.map Prod.snd == fields then inner else rows
    | _ => rows
  .mk false visible [.item (.derived rows)] [] none [] 0 none

private def mappedProjection (req : Request) : Except String Sql.Query := do
  let (fields, rows) ← mappedRows req.mapping req.plan.root
  let sql := publicRows fields rows
  Sql.checkOutput (Sql.OutputContext.forPostgres req.mapping) sql
  pure sql

private def scalarProjection (req : Request) : Except String Sql.Query := do
  let (_, sql) ← lowerQuery req.mapping req.plan.root
  Sql.checkOutput (Sql.OutputContext.forPostgres req.mapping) sql
  pure sql

private def selectedProjection (req : Request) : Except String Sql.Query :=
  match mappedProjection req with
  | .ok sql => .ok sql
  | .error reason => scalarProjection req <|> throw reason

/-- Compile the mapped PostgreSQL projection when the certified scalar path
cannot represent a graph-valued return or a heterogeneous table scan. Runs the
full certified optimizer against `OutputContext.forPostgres` and applies
leading-node join elimination and statistics-driven join ordering. -/
def compileMappedResults (req : Request) (choice : Sql.PlanChoice := {}) :
    Except String Sql.Query := do
  ensure (policySupported req.plan.policy) "mapped results require the Cypher row-set policy"
  let sql ← selectedProjection req
  let ctx := Sql.OutputContext.forPostgres req.mapping
  let opt := Sql.optimizeWithContext ctx req.mapping choice sql
  pure (Sql.checkedQueryCtx ctx opt (Sql.chooseTopPlan req.mapping choice.join opt))

private theorem mappedRows_declaredNames (m : Mapping) :
    ∀ {root : Node} {fields : List String} {sql : Sql.Query},
      mappedRows m root = .ok (fields, sql) → root.resultNames = some fields
  | .graphUnion _ .byPosition left _, _, _, h => by
    simp only [mappedRows, bind_ok] at h
    obtain ⟨⟨_, _⟩, hleft, _, _, h⟩ := h
    simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, _, _⟩ := h
    have hn := mappedRows_declaredNames m (root := left) hleft
    simp_all only [GraphIR.Node.resultNames]
  | .graphReturn _ .rowSet _, _, _, h => by
    simp only [mappedRows, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl, _⟩ := h
    rfl
  | .graphNodeScan .., _, _, h | .graphOneRow, _, _, h | .graphCorrelate .., _, _, h
  | .graphExpand .., _, _, h | .graphFilter .., _, _, h | .graphProject .., _, _, h
  | .graphApply .., _, _, h | .graphDistinct .., _, _, h | .graphSort .., _, _, h
  | .graphSlice .., _, _, h | .graphAggregate .., _, _, h | .graphCollect .., _, _, h
  | .graphUnwind .., _, _, h | .graphQuantifier .., _, _, h
  | .graphUnion _ .byVariableName _ _, _, _, h | .graphReturn _ .boolean _, _, _, h
  | .graphReturn _ .rdfGraph _, _, _, h | .graphReturn _ .traverserStream _, _, _, h
  | .tableScan .., _, _, h | .streamDedup .., _, _, h | .streamTemporalJoin .., _, _, h
  | .streamIntervalJoin .., _, _, h | .streamJoin .., _, _, h | .streamWindowAgg .., _, _, h
  | .streamTopN .., _, _, h | .streamMatchRecognize .., _, _, h => by
    simp [mappedRows] at h

/-- Every successful mapped compilation exposes exactly the declared result columns. -/
theorem compileMappedResults_outputNames {req : Request} {choice : Sql.PlanChoice}
    {sql : Sql.Query} (h : compileMappedResults req choice = .ok sql) :
    req.plan.root.resultNames = some sql.outputNames := by
  simp only [compileMappedResults, bind_ok, pure_ok] at h
  obtain ⟨_, _, lowered, h, hsql⟩ := h
  subst sql
  unfold selectedProjection at h
  rw [Sql.checkedQueryCtx_preserves Sql.Select.outputNames (Sql.chooseTopPlan_outputNames _ _ _),
    Sql.optimizeWithContext_outputNames]
  cases hm : mappedProjection req with
  | ok q =>
    rw [hm] at h
    change Except.ok q = Except.ok lowered at h
    cases h
    simp only [mappedProjection, bind_ok, pure_ok] at hm
    obtain ⟨⟨fields, rows⟩, hrows, _, _, rfl⟩ := hm
    simpa [publicRows, Sql.Select.outputNames, Function.comp_def] using
      mappedRows_declaredNames req.mapping hrows
  | error e =>
    rw [hm] at h
    cases hs : scalarProjection req with
    | error err => rw [hs] at h; cases h
    | ok q =>
      rw [hs] at h
      change Except.ok q = Except.ok lowered at h
      cases h
      simp only [scalarProjection, bind_ok, pure_ok] at hs
      obtain ⟨⟨fields, q⟩, hq, _, _, rfl⟩ := hs
      obtain ⟨hn, he⟩ := lowerQuery_declaredNames _ _ _ hq
      rw [he]
      exact hn

/-- Every successful mapped compilation satisfies the PostgreSQL output contract. -/
theorem compileMappedResults_checkOutput {req : Request} {choice : Sql.PlanChoice}
    {sql : Sql.Query} (h : compileMappedResults req choice = .ok sql) :
    Sql.checkOutput (Sql.OutputContext.forPostgres req.mapping) sql = .ok () := by
  simp only [compileMappedResults, bind_ok, pure_ok] at h
  obtain ⟨_, _, lowered, h, hsql⟩ := h
  subst sql
  have hlowered : Sql.checkOutput (Sql.OutputContext.forPostgres req.mapping) lowered = .ok () := by
    unfold selectedProjection at h
    cases hm : mappedProjection req with
    | ok q =>
      rw [hm] at h
      change Except.ok q = Except.ok lowered at h
      cases h
      simp only [mappedProjection, bind_ok, pure_ok] at hm
      obtain ⟨⟨fields, rows⟩, _, _, hchk, rfl⟩ := hm
      exact hchk
    | error e =>
      rw [hm] at h
      cases hs : scalarProjection req with
      | error err => rw [hs] at h; cases h
      | ok q =>
        rw [hs] at h
        change Except.ok q = Except.ok lowered at h
        cases h
        simp only [scalarProjection, bind_ok, pure_ok] at hs
        obtain ⟨⟨fields, q⟩, _, _, hchk, rfl⟩ := hs
        exact hchk
  exact Sql.checkOutput_checkedQueryCtx (Sql.checkOutput_optimizeWithContext hlowered)

end CypherLean
