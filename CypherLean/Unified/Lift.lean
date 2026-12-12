import CypherLean.GraphIR
import CypherLean.Mapping
import CypherLean.Sql
import CypherLean.Materialize.Split
import CypherLean.Materialize.FlinkDag
import CypherLean.Materialize.FlinkPlanOpt
import CypherLean.Unified.Bridge

/-!
# Relational IR (`Sql.Select`) → Unified `GraphIR.Plan` Lifters

Lifts relational `Sql.Select` queries (whether freshly parsed from Postgres/Spark SQL,
lowered from Flink/Spark, or after running `Optimize/Pipeline.lean`) **back** into
the unified `GraphIR.Plan`:

1. **`liftSqlToStream`**:
   Uses `Mapping`'s `StreamMeta` and `Materialize.splitQuery` + `flinkPlanToPlan`
   to lift `Sql.Select` into streaming operators (`streamTemporalJoin`,
   `streamIntervalJoin`, `streamJoin`, `streamWindowAgg`, `streamDedup`,
   `streamTopN`, `graphAggregate`), returning both the streaming `GraphIR.Plan`
   and any residual relational `Sql.Select` (for hybrid execution).

2. **`liftSqlToGraph`**:
   Uses `Mapping`'s `nodes` and `edges` to lift `Sql.Select` into graph operators:
   - node table scans → `graphNodeScan`
   - `src ⋈ edge ⋈ target` join chains → 1-hop `graphExpand` (`.out` / `.inbound`)
   - `recTrail` / `magicRecTrail` / `reach` / `minDepthReach` → variable-length `graphExpand`
   - remaining `WHERE` predicates → `graphFilter` (mapping table columns back to graph properties)
   - `GROUP BY`, `SELECT`, `DISTINCT`, `ORDER BY`, `OFFSET`/`LIMIT`, `UNION ALL` →
     `graphAggregate`, `graphProject`, `graphDistinct`, `graphSort`, `graphSlice`, `graphUnion`, `graphReturn`.
-/

namespace CypherLean.Unified

open CypherLean GraphIR Sql Materialize

/-! ## 1. Relational IR (`Sql.Select`) → Streaming Unified `GraphIR.Plan` -/

/-- Result of lifting a relational `Sql.Select` into a streaming `GraphIR.Plan`. -/
structure StreamLiftResult where
  /-- Streaming portion represented as a unified `GraphIR.Plan`. -/
  streamPlan : Option GraphIR.Plan
  /-- Optional sink specification (when materialized via `Materialize.splitQuery`). -/
  sinkSpec : Option SinkSpec
  /-- Residual relational query (if partial materialization split the query). -/
  residualSql : Sql.Select

/-- Strip a redundant post-join as-of filter (`buildVerCol <= probeTimeCol`) directly above
a `streamTemporalJoin` whose `FOR SYSTEM_TIME AS OF probeTimeCol` already enforces it. -/
private def stripRedundantAsOfFilter : GraphIR.Node → GraphIR.Node
  | .graphReturn fs form inp => .graphReturn fs form (stripRedundantAsOfFilter inp)
  | .graphProject mode items ep inp => .graphProject mode items ep (stripRedundantAsOfFilter inp)
  | .graphFilter cond inp =>
    let inp' := stripRedundantAsOfFilter inp
    match inp', cond with
    | .streamTemporalJoin _ _ _ pt _ _ _ _ _, .binary .lte (.binding _) (.binding rt) =>
      if rt == pt then inp' else .graphFilter cond inp'
    | _, _ => .graphFilter cond inp'
  | n => n

/-- Apply clean user-level `RETURN` aliases (and outer `HAVING` filter when reading directly
from an `upsertAgg` sink) from `sp.postgres` onto `fp`, eliminating PG-sink-only surrogate PK
columns (`__t1_nr`) and internal prefixes (`__t1_label`) from direct Cypher/SQL → Flink queries. -/
private def applyResidualProjectionIfPure (sinkTable : String) (fp : FlinkPlan) (pg : Sql.Select) : FlinkPlan :=
  match pg with
  | .mk false items [.item (.table tbl)] [] none _ 0 none =>
    if tbl == sinkTable && !items.isEmpty && items.all (fun (e, n) => !n.isEmpty && exprUsesOnlyPos 0 e) then
      match fp with
      | .topN _ _ _ _ => .project items fp
      | .upsertAgg _ _ _ =>
        let isId := items.all fun (e, n) => match e with | .col 0 0 c => c == n | _ => false
        if isId then fp else .project items fp
      | _ => .project items fp
    else fp
  | .mk false outerItems [.item (.derived (.mk false innerItems [.item (.table tbl)] [] _ _ 0 none))]
        outerFilter none _ 0 _ =>
    let isAggFp := match fp with
      | .upsertAgg _ _ _ | .tumbleAgg _ _ _ _ _ | .windowAgg _ _ _ _ _ => true
      | _ => false
    if isAggFp && tbl == sinkTable && !outerItems.isEmpty && outerItems.all (fun (e, n) => !n.isEmpty && exprUsesOnlyPos 0 e) then
      -- Map inner output aliases back to sink columns
      let mapToSink (e : Sql.Expr) : Sql.Expr :=
        rewriteLevel0Expr (fun _ c =>
          match innerItems.find? (·.2 == c) with
          | some (ie, _) =>
            match ie with
            | .agg _ (.col 0 0 sc) => .col 0 0 sc
            | .caseWhen [(.isNull (.agg _ (.col 0 0 sc)), _)] _ => .col 0 0 sc
            | .col 0 0 sc => .col 0 0 sc
            | other => other
          | none => .col 0 0 c) e
      let filteredFp := outerFilter.foldl (fun acc p => .filter (mapToSink p) acc) fp
      let projItems := outerItems.map fun (e, n) => (mapToSink e, n)
      .project projItems filteredFp
    else fp
  | _ => fp

/-- Lift a relational `Sql.Select` into a streaming `GraphIR.Plan` using `Mapping`'s
`StreamMeta` and `Materialize.splitSelect`. Runs the verified `FlinkPlanOpt` passes
(`optimizeFlinkPlan`) to push predicates before joins, prune RocksDB join state width,
simplify self-join edge predicates, and eliminate redundant projection wrappers. -/
def liftSqlToStream (m : Mapping) (q : Sql.Select)
    (cfg : SplitConfig := { allowUpsertAgg := true, allowStreamToStreamJoin := true,
                            allowMutableDrive := true, pushTopN := true,
                            allowNullableDistinct := true })
    (lang : GraphIR.Language := .flink) : StreamLiftResult :=
  let sp := splitSelect cfg m q
  match sp.flink with
  | some (fp, sink) =>
    let fpAliased := applyResidualProjectionIfPure sink.tableName fp sp.postgres
    let fpOpt := optimizeFlinkPlan m fpAliased
    let outFields := match fpOpt with
      | .project items _ => items.map (·.2)
      | .streamJoin _ _ _ _ lOut rOut => lOut.map (·.2) ++ rOut.map (·.2)
      | _ => sink.columns.map (·.name)
    let rawPlan := flinkPlanToPlan fpOpt outFields lang
    let cleanPlan := { rawPlan with root := stripRedundantAsOfFilter rawPlan.root }
    { streamPlan := some cleanPlan
      sinkSpec := some sink
      residualSql := sp.postgres }
  | none =>
    { streamPlan := none
      sinkSpec := none
      residualSql := sp.postgres }

/-- Fallback pure lifter from `Sql.Select` into a table-based unified `GraphIR.Plan`
when `splitQuery` doesn't materialize a sink (e.g. static tables or direct SQL→IR lift). -/
partial def liftSqlToUnifiedTablePlan (m : Mapping) (q : Sql.Select)
    (lang : GraphIR.Language := .flink) : Except String GraphIR.Plan := do
  match q with
  | .unionAll _ a b =>
    let pa ← liftSqlToUnifiedTablePlan m a lang
    let pb ← liftSqlToUnifiedTablePlan m b lang
    pure { policy := Policy.streaming lang, root := .graphUnion true .byPosition pa.root pb.root }
  | .mk dist items froms filter groupBy orderBy offset limit =>
    let mut posAliases : List (Nat × String) := []
    let mut curNode : Option GraphIR.Node := none
    let mut curPos : Nat := 0
    for f in froms do
      match f with
      | .item (.table tbl) =>
        let alias := s!"t{curPos}"
        posAliases := posAliases ++ [(curPos, alias)]
        let scan := GraphIR.Node.tableScan tbl alias
        curNode := match curNode with
          | none => some scan
          | some acc => some (.streamJoin false acc scan [] [] [])
        curPos := curPos + 1
      | .item (.derived sub) =>
        let subPlan ← liftSqlToUnifiedTablePlan m sub lang
        let alias := s!"d{curPos}"
        posAliases := posAliases ++ [(curPos, alias)]
        curNode := match curNode with
          | none => some subPlan.root
          | some acc => some (.streamJoin false acc subPlan.root [] [] [])
        curPos := curPos + 1
      | .leftJoin ljItems onExpr =>
        let mut rNode : Option GraphIR.Node := none
        for it in ljItems do
          match it with
          | .table tbl =>
            let alias := s!"t{curPos}"
            posAliases := posAliases ++ [(curPos, alias)]
            let scan := GraphIR.Node.tableScan tbl alias
            rNode := match rNode with | none => some scan | some a => some (.streamJoin false a scan [] [] [])
            curPos := curPos + 1
          | _ => curPos := curPos + 1
        match curNode, rNode with
        | some acc, some r =>
          let colFn := fun p c =>
            match posAliases.find? (·.1 == p) with
            | some (_, a) => GraphIR.Expr.property a c .nullOnMissing
            | none => .binding c
          curNode := some (.streamJoin true acc r [sqlExprToGraphExpr colFn onExpr] [] [])
        | none, some r => curNode := some r
        | _, none => pure ()
      | _ => curPos := curPos + 1
    let colFn := fun p c =>
      match posAliases.find? (·.1 == p) with
      | some (_, a) => GraphIR.Expr.property a c .nullOnMissing
      | none => .binding c
    let base := curNode.getD .graphOneRow
    let filtered := filter.foldl (fun acc p => .graphFilter (sqlExprToGraphExpr colFn p) acc) base
    let outFields := items.map Prod.snd
    let afterProj := match groupBy with
      | some gbExprs =>
        let gk := gbExprs.zipIdx.map fun (e, i) =>
          { alias := s!"g{i}", expr := sqlExprToGraphExpr colFn e : ProjectionItem }
        let aggs := items.filterMap fun (e, a) =>
          match e with
          | .countStar => some { kind := .countRows, alias := a, arg := none, distinct := false : AggCall }
          | .agg .count x => some { kind := .countRows, alias := a, arg := some (sqlExprToGraphExpr colFn x), distinct := false }
          | .agg .sum x => some { kind := .sum, alias := a, arg := some (sqlExprToGraphExpr colFn x), distinct := false }
          | .agg .avg x => some { kind := .avg, alias := a, arg := some (sqlExprToGraphExpr colFn x), distinct := false }
          | .agg .min x => some { kind := .min, alias := a, arg := some (sqlExprToGraphExpr colFn x), distinct := false }
          | .agg .max x => some { kind := .max, alias := a, arg := some (sqlExprToGraphExpr colFn x), distinct := false }
          | _ => none
        .graphAggregate gk aggs outFields filtered
      | none =>
        let proj := items.map fun (e, a) => { alias := a, expr := sqlExprToGraphExpr colFn e : ProjectionItem }
        .graphProject .replaceScope proj .propagateError filtered
    let afterDist := if dist then .graphDistinct outFields .row .notApplicable afterProj else afterProj
    let afterSort := if orderBy.isEmpty then afterDist else
      let sks := orderBy.filterMap fun (ord, dir, nulls) =>
        (outFields[ord]?).map fun f => { expr := .binding f, dir, nulls : SortKey }
      .graphSort sks afterDist
    let afterSlice := if offset == 0 && limit.isNone then afterSort else .graphSlice offset limit none afterSort
    pure { policy := Policy.streaming lang, root := .graphReturn outFields .rowSet afterSlice }

/-! ## 2. Relational IR (`Sql.Select`) → Graph Unified `GraphIR.Plan` -/

private def findNodeMappingByTable (m : Mapping) (tbl : String) : Option NodeMapping :=
  m.nodes.find? (·.table == tbl)

private def findEdgeMappingByTable (m : Mapping) (tbl : String) : Option EdgeMapping :=
  m.edges.find? (·.table == tbl)

private def colToGraphProp (nm : NodeMapping) (col : String) : String :=
  match nm.properties.find? (·.2 == col) with
  | some (propName, _) => propName
  | none => col

private def edgeColToGraphProp (em : EdgeMapping) (col : String) : String :=
  match em.properties.find? (·.2 == col) with
  | some (propName, _) => propName
  | none => col

/-- Check whether `conds` contains `col 0 p1 c1 = col 0 p2 c2` (in either operand order)
for all `(c1, c2) ∈ cols1.zip cols2`. -/
private def hasKeyJoin (conds : List Sql.Expr) (p1 : Nat) (cols1 : List String)
    (p2 : Nat) (cols2 : List String) : Bool :=
  !cols1.isEmpty && cols1.length == cols2.length &&
  (cols1.zip cols2).all fun (c1, c2) =>
    conds.any fun
      | .cmp .eq (.col 0 pa ca) (.col 0 pb cb) =>
        (pa == p1 && ca == c1 && pb == p2 && cb == c2) ||
        (pa == p2 && ca == c2 && pb == p1 && cb == c1)
      | _ => false

/-- Remove the equality conjuncts matching `hasKeyJoin`. -/
private def stripKeyJoin (conds : List Sql.Expr) (p1 : Nat) (cols1 : List String)
    (p2 : Nat) (cols2 : List String) : List Sql.Expr :=
  conds.filter fun
    | .cmp .eq (.col 0 pa ca) (.col 0 pb cb) =>
      !((cols1.zip cols2).any fun (c1, c2) =>
        (pa == p1 && ca == c1 && pb == p2 && cb == c2) ||
        (pa == p2 && ca == c2 && pb == p1 && cb == c1))
    | _ => true

private def mkEdgeKeyAliases (edgePos : Nat) (edgeKeyCols : List String)
    (nodeVar : String) (nm : NodeMapping) : List (Nat × String × String × String) :=
  (edgeKeyCols.zip nm.key).map fun (ec, nc) =>
    (edgePos, ec, nodeVar, colToGraphProp nm nc)

private structure LiftedBinding where
  pos : Nat
  varName : String
  nodeMap? : Option NodeMapping
  edgeMap? : Option EdgeMapping

private def mkExpandSpec (srcVar dstVar : String) (relVar? : Option String)
    (em : EdgeMapping) (dstNm : NodeMapping) (dir : Direction)
    (minLen : Nat) (maxLen : Option Nat) (pathMode : PathMode := .trail)
    (targetMode : TargetMode := .bindNew) : ExpandSpec :=
  { graph := "default"
    source := srcVar
    target := dstVar
    targetMode := targetMode
    targetLabels := .anyOf [dstNm.label]
    relBinding := relVar?
    relTypes := .anyOf [em.relationship]
    dir := dir
    length := { min := minLen, max := maxLen }
    history := none
    path := none
    pathMode := pathMode
    matchMode := .differentRelationships
    pathMaterialization := .none
    pathUpdate := .none }

/-- Lift a relational `Sql.Select` (using `Mapping`'s node/edge tables) back into a native
Graph `GraphIR.Plan` (`graphNodeScan`, `graphExpand`, `graphFilter`, `graphProject`,
`graphAggregate`, `graphDistinct`, `graphSort`, `graphSlice`, `graphUnion`, `graphReturn`). -/
partial def liftSqlToGraph (m : Mapping) (q : Sql.Select) : Except String GraphIR.Plan := do
  let cypherPolicy : Policy :=
    { language := .cypher, resultForm := .rowSet, multiplicity := .bag,
      propertyMissing := .nullOnMissing, optionalMissing := .null }
  match q with
  | .unionAll _ a b =>
    let pa ← liftSqlToGraph m a
    let pb ← liftSqlToGraph m b
    pure { policy := cypherPolicy, root := .graphUnion true .byPosition pa.root pb.root }
  | .mk dist items froms filter groupBy orderBy offset limit =>
    -- Collect flat base items (separating inner FROM items from LEFT JOIN groups)
    let mut posItems : List (Nat × Sql.Item) := []
    let mut leftJoinGroups : List (Nat × List Sql.Item × Sql.Expr) := []
    let mut curPos : Nat := 0
    for f in froms do
      match f with
      | .item it =>
        posItems := posItems ++ [(curPos, it)]
        curPos := curPos + 1
      | .leftJoin its onExpr =>
        leftJoinGroups := leftJoinGroups ++ [(curPos, its, onExpr)]
        curPos := curPos + its.length
    -- Identify node scans, edge tables, and recursive graph items
    let mut bindings : List LiftedBinding := []
    let mut edgeKeyAliases : List (Nat × String × String × String) := []
    let mut consumedPos : List Nat := []
    let mut remainingConds : List Sql.Expr := filter
    let mut curNode : Option GraphIR.Node := none
    let mut nodeIdx : Nat := 0
    let mut relIdx : Nat := 0
    -- Seed with the first node table scan (or fallback to tableScan)
    for (p, it) in posItems do
      if curNode.isNone then
        match it with
        | .table tbl =>
          match findNodeMappingByTable m tbl with
          | some nm =>
            let v := s!"n{nodeIdx}"
            nodeIdx := nodeIdx + 1
            curNode := some (.graphNodeScan "default" v (.anyOf [nm.label]))
            bindings := bindings ++ [{ pos := p, varName := v, nodeMap? := some nm, edgeMap? := none }]
            consumedPos := consumedPos ++ [p]
          | none => pure ()
        | _ => pure ()
    -- Iteratively absorb 1-hop edge patterns `(boundSrc)-[edge]->(freshTarget)` or `<-`
    -- and recursive `recTrail` / `reach` / `minDepthReach` items
    let mut progress := true
    while progress do
      progress := false
      for (p, it) in posItems do
        if !consumedPos.contains p then
          match it with
          | .table edgeTbl =>
            match findEdgeMappingByTable m edgeTbl with
            | some em =>
              -- Look for a bound source node and an unconsumed target node (outgoing)
              let outMatch? := bindings.findSome? fun sb =>
                match sb.nodeMap? with
                | some snm =>
                  if snm.label == em.sourceLabel && hasKeyJoin remainingConds sb.pos snm.key p em.sourceKey then
                    posItems.findSome? fun (tp, tit) =>
                      if !consumedPos.contains tp && tp != p then
                        match tit with
                        | .table dstTbl =>
                          match findNodeMappingByTable m dstTbl with
                          | some dnm =>
                            if dnm.label == em.targetLabel && hasKeyJoin remainingConds p em.targetKey tp dnm.key then
                              some (sb, snm, tp, dnm, Direction.out)
                            else none
                          | none => none
                        | _ => none
                      else none
                  else if snm.label == em.targetLabel && hasKeyJoin remainingConds sb.pos snm.key p em.targetKey then
                    posItems.findSome? fun (tp, tit) =>
                      if !consumedPos.contains tp && tp != p then
                        match tit with
                        | .table dstTbl =>
                          match findNodeMappingByTable m dstTbl with
                          | some dnm =>
                            if dnm.label == em.sourceLabel && hasKeyJoin remainingConds p em.sourceKey tp dnm.key then
                              some (sb, snm, tp, dnm, Direction.inbound)
                            else none
                          | none => none
                        | _ => none
                      else none
                  else none
                | none => none
              match outMatch?, curNode with
              | some (sb, snm, tp, dnm, dir), some acc =>
                let rv := s!"r{relIdx}"
                relIdx := relIdx + 1
                let dv := s!"n{nodeIdx}"
                nodeIdx := nodeIdx + 1
                let spec := mkExpandSpec sb.varName dv (some rv) em dnm dir 1 (some 1)
                curNode := some (.graphExpand spec acc)
                bindings := bindings ++
                  [{ pos := p, varName := rv, nodeMap? := none, edgeMap? := some em },
                   { pos := tp, varName := dv, nodeMap? := some dnm, edgeMap? := none }]
                consumedPos := consumedPos ++ [p, tp]
                if dir == .out then
                  edgeKeyAliases := edgeKeyAliases ++
                    mkEdgeKeyAliases p em.sourceKey sb.varName snm ++
                    mkEdgeKeyAliases p em.targetKey dv dnm
                  remainingConds := stripKeyJoin remainingConds sb.pos snm.key p em.sourceKey
                  remainingConds := stripKeyJoin remainingConds p em.targetKey tp dnm.key
                else
                  edgeKeyAliases := edgeKeyAliases ++
                    mkEdgeKeyAliases p em.targetKey sb.varName snm ++
                    mkEdgeKeyAliases p em.sourceKey dv dnm
                  remainingConds := stripKeyJoin remainingConds sb.pos snm.key p em.targetKey
                  remainingConds := stripKeyJoin remainingConds p em.sourceKey tp dnm.key
                progress := true
              | _, _ =>
                -- Check for a closing edge between TWO already-bound nodes (triangles / cycles -> TargetMode.existing!)
                let closeMatch? := bindings.findSome? fun sb =>
                  match sb.nodeMap? with
                  | some snm =>
                    if snm.label == em.sourceLabel && hasKeyJoin remainingConds sb.pos snm.key p em.sourceKey then
                      bindings.findSome? fun db =>
                        match db.nodeMap? with
                        | some dnm =>
                          if dnm.label == em.targetLabel && hasKeyJoin remainingConds p em.targetKey db.pos dnm.key then
                            some (sb, snm, db, dnm)
                          else none
                        | none => none
                    else none
                  | none => none
                match closeMatch?, curNode with
                | some (sb, snm, db, dnm), some acc =>
                  let rv := s!"r{relIdx}"
                  relIdx := relIdx + 1
                  let spec := mkExpandSpec sb.varName db.varName (some rv) em dnm .out 1 (some 1) .trail .existing
                  curNode := some (.graphExpand spec acc)
                  bindings := bindings ++ [{ pos := p, varName := rv, nodeMap? := none, edgeMap? := some em }]
                  edgeKeyAliases := edgeKeyAliases ++
                    mkEdgeKeyAliases p em.sourceKey sb.varName snm ++
                    mkEdgeKeyAliases p em.targetKey db.varName dnm
                  consumedPos := consumedPos ++ [p]
                  remainingConds := stripKeyJoin remainingConds sb.pos snm.key p em.sourceKey
                  remainingConds := stripKeyJoin remainingConds p em.targetKey db.pos dnm.key
                  progress := true
                | _, _ => pure ()
            | none => pure ()
          | .recTrail edgeTbl _ _ _ targetTbl _ _ _ _ _ _ _
          | .reach edgeTbl _ _ targetTbl _ _
          | .minDepthReach edgeTbl _ _ targetTbl _ _ =>
            let minD := match it with | .recTrail _ _ _ _ _ _ _ md _ _ _ _ => md | _ => 1
            let pMode := match it with | .recTrail .. => PathMode.trail | _ => PathMode.walk
            match findEdgeMappingByTable m edgeTbl, findNodeMappingByTable m targetTbl, bindings.head?, curNode with
            | some em, some dnm, some sb, some acc =>
              let dv := s!"n{nodeIdx}"
              nodeIdx := nodeIdx + 1
              let spec := mkExpandSpec sb.varName dv none em dnm .out minD none pMode
              curNode := some (.graphExpand spec acc)
              bindings := bindings ++ [{ pos := p, varName := dv, nodeMap? := some dnm, edgeMap? := none }]
              consumedPos := consumedPos ++ [p]
              progress := true
            | _, _, _, _ => pure ()
          | _ => pure ()
    -- Any unconsumed node tables become independent `graphNodeScan`s joined via `graphApply .inner`
    for (p, it) in posItems do
      if !consumedPos.contains p then
        match it with
        | .table tbl =>
          match findNodeMappingByTable m tbl with
          | some nm =>
            let v := s!"n{nodeIdx}"
            nodeIdx := nodeIdx + 1
            let scan := GraphIR.Node.graphNodeScan "default" v (.anyOf [nm.label])
            curNode := match curNode with
              | none => some scan
              | some acc => some (.graphApply .inner [] [v] .null acc scan)
            bindings := bindings ++ [{ pos := p, varName := v, nodeMap? := some nm, edgeMap? := none }]
            consumedPos := consumedPos ++ [p]
          | none =>
            let v := s!"t{p}"
            let scan := GraphIR.Node.tableScan tbl v
            curNode := match curNode with
              | none => some scan
              | some acc => some (.streamJoin false acc scan [] [] [])
            bindings := bindings ++ [{ pos := p, varName := v, nodeMap? := none, edgeMap? := none }]
            consumedPos := consumedPos ++ [p]
        | .unnest arrExpr =>
          let v := s!"u{p}"
          let colToGraphTmp := fun (pos : Nat) (col : String) =>
            match bindings.find? (·.pos == pos) with
            | some b => GraphIR.Expr.property b.varName col .nullOnMissing
            | none => GraphIR.Expr.binding col
          let acc := curNode.getD .graphOneRow
          curNode := some (.graphUnwind (sqlExprToGraphExpr colToGraphTmp arrExpr) v false acc)
          bindings := bindings ++ [{ pos := p, varName := v, nodeMap? := none, edgeMap? := none }]
          consumedPos := consumedPos ++ [p]
        | _ => pure ()
    -- Lift LEFT JOIN groups (either grouped `[edge, dst]` or consecutive `[edge]` + `[dst]`)
    -- over mapped edge+node pairs into `graphApply .optional` (OPTIONAL MATCH)!
    let mut ljConsumed : List Nat := []
    for (startPos, ljItems, onExpr) in leftJoinGroups do
      if !ljConsumed.contains startPos then
        let onConds := splitConjuncts onExpr
        let pair? : Option (Nat × String × Nat × String × List Sql.Expr) :=
          match ljItems with
          | [.table edgeTbl, .table dstTbl] =>
            some (startPos, edgeTbl, startPos + 1, dstTbl, onConds)
          | [.table edgeTbl] =>
            match leftJoinGroups.find? (fun (sp2, its2, _) => sp2 == startPos + 1 && its2.length == 1) with
            | some (sp2, [.table dstTbl], on2) =>
              some (startPos, edgeTbl, sp2, dstTbl, onConds ++ splitConjuncts on2)
            | _ => none
          | _ => none
        match pair? with
        | some (ep, edgeTbl, tp, dstTbl, allOnConds) =>
          match findEdgeMappingByTable m edgeTbl, findNodeMappingByTable m dstTbl, curNode with
          | some em, some dnm, some acc =>
            let optSrc? := bindings.findSome? fun sb =>
              match sb.nodeMap? with
              | some snm =>
                if snm.label == em.sourceLabel && hasKeyJoin allOnConds sb.pos snm.key ep em.sourceKey &&
                   hasKeyJoin allOnConds ep em.targetKey tp dnm.key then some (sb, Direction.out)
                else if snm.label == em.targetLabel && hasKeyJoin allOnConds sb.pos snm.key ep em.targetKey &&
                   hasKeyJoin allOnConds ep em.sourceKey tp dnm.key then some (sb, Direction.inbound)
                else none
              | none => none
            match optSrc? with
            | some (sb, dir) =>
              let rv := s!"r{relIdx}"
              relIdx := relIdx + 1
              let dv := s!"n{nodeIdx}"
              nodeIdx := nodeIdx + 1
              let spec := mkExpandSpec sb.varName dv (some rv) em dnm dir 1 (some 1)
              let rhs := GraphIR.Node.graphExpand spec (.graphCorrelate [sb.varName])
              curNode := some (.graphApply .optional [sb.varName] [rv, dv] .null acc rhs)
              bindings := bindings ++
                [{ pos := ep, varName := rv, nodeMap? := none, edgeMap? := some em },
                 { pos := tp, varName := dv, nodeMap? := some dnm, edgeMap? := none }]
              if dir == .out then
                edgeKeyAliases := edgeKeyAliases ++
                  mkEdgeKeyAliases ep em.sourceKey sb.varName (sb.nodeMap?.getD dnm) ++
                  mkEdgeKeyAliases ep em.targetKey dv dnm
              else
                edgeKeyAliases := edgeKeyAliases ++
                  mkEdgeKeyAliases ep em.targetKey sb.varName (sb.nodeMap?.getD dnm) ++
                  mkEdgeKeyAliases ep em.sourceKey dv dnm
              ljConsumed := ljConsumed ++ [ep, tp]
            | none => pure ()
          | _, _, _ => pure ()
        | none => pure ()
    -- Map positional Sql.Expr back to GraphIR.Expr using lifted bindings
    let colToGraph := fun (pos : Nat) (col : String) =>
      let cleanCol := if col.startsWith "t." then col.drop 2 else col
      match bindings.find? (·.pos == pos) with
      | some b =>
        match b.nodeMap?, b.edgeMap? with
        | some nm, _ => GraphIR.Expr.property b.varName (colToGraphProp nm cleanCol) .nullOnMissing
        | _, some em =>
          match em.properties.find? (·.2 == cleanCol) with
          | some (propName, _) => GraphIR.Expr.property b.varName propName .nullOnMissing
          | none =>
            match edgeKeyAliases.find? (fun (ep, ec, _, _) => ep == pos && ec == cleanCol) with
            | some (_, _, nodeVar, nodeProp) => GraphIR.Expr.property nodeVar nodeProp .nullOnMissing
            | none => GraphIR.Expr.property b.varName cleanCol .nullOnMissing
        | none, none =>
          if cleanCol == "value" then GraphIR.Expr.binding b.varName
          else GraphIR.Expr.property b.varName cleanCol .nullOnMissing
      | none => GraphIR.Expr.binding cleanCol
    let base := curNode.getD .graphOneRow
    -- Lift EXISTS / NOT EXISTS predicates in WHERE into `graphApply .semi` / `.anti`!
    -- Deduplicate identical lifted filter predicates (e.g. when equivalence-class propagation
    -- copied a node key predicate onto an edge key column that maps back to the same node).
    let (filtered, _) := remainingConds.foldl (fun (acc, seen) c =>
      match c with
      | .exists subQ =>
        match liftSqlToGraph m subQ with
        | .ok subP => (.graphApply .semi (bindings.map (·.varName)) [] .null acc subP.root, seen)
        | .error _ =>
          let ge := sqlExprToGraphExpr colToGraph c
          let k := reprStr ge
          if seen.contains k then (acc, seen) else (.graphFilter ge acc, seen ++ [k])
      | .not (.exists subQ) =>
        match liftSqlToGraph m subQ with
        | .ok subP => (.graphApply .anti (bindings.map (·.varName)) [] .null acc subP.root, seen)
        | .error _ =>
          let ge := sqlExprToGraphExpr colToGraph c
          let k := reprStr ge
          if seen.contains k then (acc, seen) else (.graphFilter ge acc, seen ++ [k])
      | _ =>
        let ge := sqlExprToGraphExpr colToGraph c
        let k := reprStr ge
        if seen.contains k then (acc, seen) else (.graphFilter ge acc, seen ++ [k])) (base, ([] : List String))
    let outFields := items.map Prod.snd
    let afterProj := match groupBy with
      | some gbExprs =>
        let gk := gbExprs.zipIdx.map fun (e, i) =>
          let alias := match items.find? (fun (ie, _) => sqlExprBeq ie e) with
            | some (_, a) => a
            | none => s!"g{i}"
          { alias, expr := sqlExprToGraphExpr colToGraph e : ProjectionItem }
        let aggs := items.filterMap fun (e, a) =>
          match e with
          | .countStar => some { kind := .countRows, alias := a, arg := none, distinct := false : AggCall }
          | .agg .count x => some { kind := .countRows, alias := a, arg := some (sqlExprToGraphExpr colToGraph x), distinct := false }
          | .agg .sum x => some { kind := .sum, alias := a, arg := some (sqlExprToGraphExpr colToGraph x), distinct := false }
          | .agg .avg x => some { kind := .avg, alias := a, arg := some (sqlExprToGraphExpr colToGraph x), distinct := false }
          | .agg .min x => some { kind := .min, alias := a, arg := some (sqlExprToGraphExpr colToGraph x), distinct := false }
          | .agg .max x => some { kind := .max, alias := a, arg := some (sqlExprToGraphExpr colToGraph x), distinct := false }
          | _ => none
        .graphAggregate gk aggs outFields filtered
      | none =>
        let proj := items.map fun (e, a) => { alias := a, expr := sqlExprToGraphExpr colToGraph e : ProjectionItem }
        .graphProject .replaceScope proj .propagateError filtered
    let afterDist := if dist then .graphDistinct outFields .row .notApplicable afterProj else afterProj
    let afterSort := if orderBy.isEmpty then afterDist else
      let sks := orderBy.filterMap fun (ord, dir, nulls) =>
        (outFields[ord]?).map fun f => { expr := .binding f, dir, nulls : SortKey }
      .graphSort sks afterDist
    let afterSlice := if offset == 0 && limit.isNone then afterSort else .graphSlice offset limit none afterSort
    pure { policy := cypherPolicy, root := .graphReturn outFields .rowSet afterSlice }

end CypherLean.Unified
