import CypherLean.Sparql.Parser
import CypherLean.GraphIR
import CypherLean.Lower
import CypherLean.Sql.Dml

/-!
# SPARQL 1.1 Query & Update elaboration wired into the certified SQL optimizer

Elaborates SPARQL 1.1 queries (`SELECT`, `ASK`) and updates (`INSERT DATA`,
`DELETE DATA`, `DELETE WHERE`, `DELETE/INSERT ... WHERE`, `CLEAR`, `DROP`)
against a `Mapping`:
- **Read queries** elaborate to `GraphIR.Plan` (with `language := .sparql`),
  lower via `lowerPlan` to `Sql.Query`, and optimize via `Sql.optimizeWith` +
  `Sql.chooseTopPlan`.
- **Update requests** elaborate to `Sql.Statement.dml`, where every `WHERE`
  pattern elaborates to `GraphIR.Plan`, lowers via `lowerPlan`, and optimizes
  via `Sql.optimizeWith` (certified by `Sql.Dml.optimizeWith_sound`).
-/

namespace CypherLean.Elaborate.Sparql

open CypherLean GraphIR
open CypherLean.Sparql

private def sparqlPolicy : GraphIR.Policy :=
  { language := .cypher
    resultForm := .rowSet
    multiplicity := .bag
    propertyMissing := .nullOnMissing
    optionalMissing := .null }

/-- Extract the local name of an IRI (after the last `#`, `/`, or `:`). -/
def localName (iri : String) : String :=
  let afterHash := (iri.splitOn "#").getLast!
  let afterSlash := (afterHash.splitOn "/").getLast!
  (afterSlash.splitOn ":").getLast!

private def rdfTypeIri : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"

private def isRdfType (iri : String) : Bool :=
  iri == rdfTypeIri || localName iri == "type"

private def isIntDt (dt : String) : Bool :=
  dt == xsdInteger || dt == "http://www.w3.org/2001/XMLSchema#int" ||
  dt == "http://www.w3.org/2001/XMLSchema#long" || dt == "http://www.w3.org/2001/XMLSchema#short"

private def termToLit : Term → Except String GraphIR.Lit
  | .iri i => pure (.string (localName i))
  | .lit lex dt _ =>
    if dt == xsdBoolean then pure (.bool (lex == "true" || lex == "1"))
    else if isIntDt dt then
      match lex.toInt? with
      | some n => pure (.int n)
      | none => throw s!"SPARQL SQL lowering: invalid integer literal '{lex}'"
    else if dt == xsdDouble || dt == xsdFloat || dt == xsdDecimal then
      match lex.toInt? with
      | some n => pure (.int n)
      | none => pure (.string lex)
    else pure (.string lex)
  | .bnode b => pure (.string b)

private def findNodeByIri (m : Mapping) (iri : String) : Option NodeMapping :=
  let name := localName iri
  m.nodes.find? (fun n => n.label == name || n.label == iri)

private def findEdgeByIri (m : Mapping) (iri : String) : Option EdgeMapping :=
  let name := localName iri
  m.edges.find? (fun e => e.relationship == name || e.relationship == iri)

private def findPropOnNode (nm : NodeMapping) (iri : String) : Option (String × String) :=
  let name := localName iri
  match nm.properties.find? (fun (p, _) => p == name || p == iri) with
  | some pair => some pair
  | none =>
    if nm.key.contains name then some (name, name) else none

/-- State accumulated while lowering a SPARQL BGP / group pattern to `GraphIR.Node`. -/
structure PatState where
  node : Option GraphIR.Node := none
  /-- Graph node bindings: SPARQL var name → label name -/
  nodeVars : List (String × String) := []
  /-- Scalar property bindings: SPARQL var name → GraphIR.Expr -/
  scalarVars : List (String × GraphIR.Expr) := []

private def resolveVarExpr (st : PatState) (v : String) : GraphIR.Expr :=
  match st.scalarVars.lookup v with
  | some e => e
  | none => .binding v

private partial def translateExpr (st : PatState) (e : CypherLean.Sparql.Expr) : Except String GraphIR.Expr := do
  match e with
  | .var v => pure (resolveVarExpr st v)
  | .term t => pure (.lit (← termToLit t))
  | .or a b => pure (.binary .or (← translateExpr st a) (← translateExpr st b))
  | .and a b => pure (.binary .and (← translateExpr st a) (← translateExpr st b))
  | .not a => pure (.not (← translateExpr st a))
  | .cmp op a b =>
    let bop : BinaryOp := match op with
      | .eq => .eq | .ne => .neq | .lt => .lt | .le => .lte | .gt => .gt | .ge => .gte
    pure (.binary bop (← translateExpr st a) (← translateExpr st b))
  | .arith op a b =>
    let bop : BinaryOp := match op with
      | .add => .add | .sub => .sub | .mul => .mul | .div => .div
    pure (.binary bop (← translateExpr st a) (← translateExpr st b))
  | .call "BOUND" [.var v] => pure (.isNotNull (resolveVarExpr st v))
  | .call "CONTAINS" [a, b] => pure (.stringPredicate .contains (← translateExpr st a) (← translateExpr st b))
  | .call "STRSTARTS" [a, b] => pure (.stringPredicate .startsWith (← translateExpr st a) (← translateExpr st b))
  | .call "STRENDS" [a, b] => pure (.stringPredicate .endsWith (← translateExpr st a) (← translateExpr st b))
  | .call "ABS" [a] => pure (.call "abs" [← translateExpr st a])
  | e => throw s!"SPARQL SQL lowering: unsupported filter expression {reprStr e}"

private def attachScan (st : PatState) (var label : String) : PatState :=
  let scan := GraphIR.Node.graphNodeScan "" var (.anyOf [label])
  let node' := match st.node with
    | none => some scan
    | some prev => some (.graphApply .inner [] [var] .null prev scan)
  { st with node := node', nodeVars := (var, label) :: st.nodeVars }

private def makeExpand (src tgt : String) (rel : String) (tgtLabel : String)
    (targetMode : TargetMode) : ExpandSpec :=
  { graph := ""
    source := src
    target := tgt
    targetMode
    targetLabels := .anyOf [tgtLabel]
    relBinding := none
    relTypes := .anyOf [rel]
    dir := .out
    length := ⟨1, some 1⟩
    history := none
    path := none
    pathMode := .walk
    matchMode := .repeatableElements
    pathMaterialization := .none
    pathUpdate := .none }

private def lowerBgp (m : Mapping) (st : PatState) (ts : List TriplePath) : Except String PatState := do
  let mut st := st
  -- Pass 1: `rdf:type` triples to establish node scans and labels
  let mut remaining : List TriplePath := []
  for tp in ts do
    match tp.s, tp.p, tp.o with
    | .var v, .path (.iri pIri), .term (.iri clsIri) =>
      if isRdfType pIri then
        match findNodeByIri m clsIri with
        | some nm =>
          if (st.nodeVars.lookup v).isNone then
            st := attachScan st v nm.label
        | none => throw s!"SPARQL SQL lowering: unknown class '{clsIri}'"
      else
        remaining := remaining ++ [tp]
    | _, _, _ => remaining := remaining ++ [tp]
  -- Pass 2: edge triples (predicates matching an EdgeMapping)
  let mut propTriples : List TriplePath := []
  for tp in remaining do
    match tp.s, tp.p, tp.o with
    | .var sv, .path (.iri pIri), .var ov =>
      match findEdgeByIri m pIri with
      | some em =>
        if (st.nodeVars.lookup sv).isNone then
          st := attachScan st sv em.sourceLabel
        let some cur := st.node | throw "SPARQL SQL lowering: internal empty node"
        let alreadyBound := (st.nodeVars.lookup ov).isSome
        let tMode := if alreadyBound then TargetMode.existing else TargetMode.bindNew
        let spec := makeExpand sv ov em.relationship em.targetLabel tMode
        st := { st with
          node := some (.graphExpand spec cur)
          nodeVars := if alreadyBound then st.nodeVars else (ov, em.targetLabel) :: st.nodeVars }
      | none => propTriples := propTriples ++ [tp]
    | _, _, _ => propTriples := propTriples ++ [tp]
  -- Pass 3: property triples (predicates matching a node property or key column)
  for tp in propTriples do
    match tp.s, tp.p, tp.o with
    | .var sv, .path (.iri pIri), obj =>
      -- Infer subject node label if not yet scanned
      if (st.nodeVars.lookup sv).isNone then
        let matchingNodes := m.nodes.filter fun nm => (findPropOnNode nm pIri).isSome
        match matchingNodes with
        | [nm] => st := attachScan st sv nm.label
        | _ => throw s!"SPARQL SQL lowering: cannot infer node label for variable ?{sv} with predicate '{pIri}'"
      let some lbl := st.nodeVars.lookup sv | throw s!"SPARQL SQL lowering: unbound subject ?{sv}"
      let some nm := m.nodes.find? (·.label == lbl) | throw s!"SPARQL SQL lowering: unknown label '{lbl}'"
      let some (propName, _) := findPropOnNode nm pIri
        | throw s!"SPARQL SQL lowering: unknown property '{pIri}' on label '{lbl}'"
      let propExpr := GraphIR.Expr.property sv propName .nullOnMissing
      match obj with
      | .var ov =>
        match st.scalarVars.lookup ov with
        | some prevExpr =>
          let some cur := st.node | throw "SPARQL SQL lowering: internal empty node"
          st := { st with node := some (.graphFilter (.binary .eq propExpr prevExpr) cur) }
        | none =>
          st := { st with scalarVars := (ov, propExpr) :: st.scalarVars }
      | .term t =>
        let lit ← termToLit t
        let some cur := st.node | throw "SPARQL SQL lowering: internal empty node"
        st := { st with node := some (.graphFilter (.binary .eq propExpr (.lit lit)) cur) }
    | _, _, _ => throw "SPARQL SQL lowering: unsupported triple pattern shape"
  return st

private partial def lowerPattern (m : Mapping) (st : PatState) : Pattern → Except String PatState
  | .group elems => do
    let mut st := st
    for el in elems do
      match el with
      | .triples ts => st ← lowerBgp m st ts
      | .filter e =>
        let cond ← translateExpr st e
        let some cur := st.node | throw "SPARQL SQL lowering: FILTER without base pattern"
        st := { st with node := some (.graphFilter cond cur) }
      | .group inner => st ← lowerPattern m st inner
      | .optional inner =>
        let some left := st.node | throw "SPARQL SQL lowering: OPTIONAL without left pattern"
        let rightSt ← lowerPattern m { node := some (.graphCorrelate (st.nodeVars.map Prod.fst)), nodeVars := st.nodeVars, scalarVars := st.scalarVars } inner
        let some right := rightSt.node | throw "SPARQL SQL lowering: empty OPTIONAL body"
        let newNodeVars := rightSt.nodeVars.filter fun (v, _) => (st.nodeVars.lookup v).isNone
        let corr := st.nodeVars.map Prod.fst
        st := {
          node := some (.graphApply .optional corr (newNodeVars.map Prod.fst) .null left right)
          nodeVars := rightSt.nodeVars
          scalarVars := rightSt.scalarVars
        }
      | .bind e v =>
        let expr ← translateExpr st e
        st := { st with scalarVars := (v, expr) :: st.scalarVars }
      | other => throw s!"SPARQL SQL lowering: unsupported pattern element {reprStr other}"
    return st
  | .sub _ => throw "SPARQL SQL lowering: nested subqueries not yet supported"

/-- Elaborate a read-only SPARQL `Query` (`SELECT` or `ASK`) into a `GraphIR.Plan`. -/
def elaborateSparqlRead (m : Mapping) (q : Query) : Except String GraphIR.Plan := do
  let st ← lowerPattern m {} q.where_
  let some baseNode := st.node | throw "SPARQL SQL lowering: empty WHERE pattern"
  let (projItems, fields, isDistinct) ← match q.form with
    | .select .star distinct _ =>
      let scalarItems := st.scalarVars.reverse.map fun (v, e) => ProjectionItem.mk v e
      let nodeItems := st.nodeVars.reverse.filterMap fun (v, lbl) =>
        (m.nodes.find? (·.label == lbl)).map fun nm =>
          ProjectionItem.mk v (.property v (nm.key.headD "id") .nullOnMissing)
      let all := nodeItems ++ scalarItems
      pure (all, all.map (·.alias), distinct)
    | .select (.items xs) distinct _ =>
      let items ← xs.mapM fun (v, expr?) => do
        match expr? with
        | some e => pure (ProjectionItem.mk v (← translateExpr st e))
        | none =>
          match st.scalarVars.lookup v with
          | some e => pure (ProjectionItem.mk v e)
          | none =>
            match st.nodeVars.lookup v with
            | some lbl =>
              let some nm := m.nodes.find? (·.label == lbl)
                | throw s!"SPARQL SQL lowering: unknown label '{lbl}'"
              pure (ProjectionItem.mk v (.property v (nm.key.headD "id") .nullOnMissing))
            | none => throw s!"SPARQL SQL lowering: unbound projected variable ?{v}"
      pure (items, items.map (·.alias), distinct)
    | .ask =>
      pure ([ProjectionItem.mk "ask" (.lit (.bool true))], ["ask"], false)
    | _ => throw "SPARQL SQL lowering: only SELECT and ASK read queries are supported"
  let mut node : GraphIR.Node := .graphProject .replaceScope projItems .propagateError baseNode
  if isDistinct then
    node := .graphDistinct fields .row .notApplicable node
  if !q.orderBy.isEmpty then
    let sortKeys ← q.orderBy.mapM fun (isDesc, e) => do
      let dir := if isDesc then SortDir.desc else SortDir.asc
      match e with
      | .var v =>
        if fields.contains v then pure (SortKey.mk (.binding v) dir .providerDefined)
        else pure (SortKey.mk (← translateExpr st e) dir .providerDefined)
      | _ => pure (SortKey.mk (← translateExpr st e) dir .providerDefined)
    node := .graphSort sortKeys node
  let lim := match q.form with | .ask => some 1 | _ => q.limit
  if q.offset.isSome || lim.isSome then
    node := .graphSlice (q.offset.getD 0) lim none node
  return { policy := sparqlPolicy, root := .graphReturn fields .rowSet node }

private def lowerAndOptimize (m : Mapping) (choice : Sql.PlanChoice) (plan : GraphIR.Plan) :
    Except String Sql.Query := do
  let q ← lowerPlan m plan
  let opt := Sql.optimizeWith m choice q
  pure (Sql.chooseTopPlan m choice.join opt)

private def lowerAndOptimizeSubquery (m : Mapping) (choice : Sql.PlanChoice) (plan : GraphIR.Plan) :
    Except String Sql.Query := do
  let q ← lowerPlan m plan
  pure (Sql.optimizeWith m choice q)

/-- Group ground triples by subject term. -/
private def groupBySubject (ts : List (PTerm × PTerm × PTerm)) :
    List (Term × List (String × Term)) := Id.run do
  let mut groups : List (Term × List (String × Term)) := []
  for (s, p, o) in ts do
    if let (.term st, .term (.iri pIri), .term ot) := (s, p, o) then
      match groups.find? (·.1 == st) with
      | some _ =>
        groups := groups.map fun (k, ps) => if k == st then (k, ps ++ [(pIri, ot)]) else (k, ps)
      | none =>
        groups := groups ++ [(st, [(pIri, ot)])]
  return groups

/-- Lower a single SPARQL 1.1 `UpdateOp` into one or more optimized `Sql.Dml` statements. -/
partial def compileUpdateOp (m : Mapping) (choice : Sql.PlanChoice) : UpdateOp → Except String (List Sql.Dml)
  | .insertData quads => do
    let allTriples := quads.dflt ++ (quads.named.flatMap Prod.snd)
    let groups := groupBySubject allTriples
    let mut dmls : List Sql.Dml := []
    for (subj, poList) in groups do
      -- Check if this subject has an `rdf:type` declaring a node label
      let typeOpt := poList.findSome? fun (p, o) =>
        if isRdfType p then match o with | .iri cls => findNodeByIri m cls | _ => none
        else none
      match typeOpt with
      | some nm =>
        let mut colVals : List (String × Sql.Expr) := []
        for (p, o) in poList do
          if !isRdfType p then
            if let some (_, col) := findPropOnNode nm p then
              colVals := colVals ++ [(col, .lit (← termToLit o))]
        -- If primary key wasn't provided as a property triple, derive from subject IRI/literal
        let pkCol := nm.key.headD "id"
        if !colVals.any (·.1 == pkCol) then
          colVals := (pkCol, .lit (← termToLit subj)) :: colVals
        dmls := dmls ++ [.insertValues nm.table (colVals.map Prod.fst) [colVals.map Prod.snd]]
      | none =>
        -- Check for edge triples `<s> <REL> <o>`
        for (p, o) in poList do
          match findEdgeByIri m p with
          | some em =>
            let srcCol := em.sourceKey.headD "src"
            let tgtCol := em.targetKey.headD "dst"
            let sLit ← termToLit subj
            let oLit ← termToLit o
            dmls := dmls ++ [.insertValues em.table [srcCol, tgtCol] [[.lit sLit, .lit oLit]]]
          | none =>
            throw s!"SPARQL SQL lowering: INSERT DATA triple with predicate '{p}' does not match any node class or edge type"
    if dmls.isEmpty then throw "SPARQL SQL lowering: empty INSERT DATA"
    return dmls
  | .deleteData quads => do
    let allTriples := quads.dflt ++ (quads.named.flatMap Prod.snd)
    let groups := groupBySubject allTriples
    let mut dmls : List Sql.Dml := []
    for (subj, poList) in groups do
      let typeOpt := poList.findSome? fun (p, o) =>
        if isRdfType p then match o with | .iri cls => findNodeByIri m cls | _ => none
        else none
      match typeOpt with
      | some nm =>
        let mut conds : List Sql.Expr := []
        for (p, o) in poList do
          if !isRdfType p then
            if let some (_, col) := findPropOnNode nm p then
              conds := conds ++ [.cmp .eq (.col 0 0 col) (.lit (← termToLit o))]
        let pkCol := nm.key.headD "id"
        if conds.isEmpty then
          conds := [.cmp .eq (.col 0 0 pkCol) (.lit (← termToLit subj))]
        dmls := dmls ++ [.delete nm.table conds]
      | none =>
        for (p, o) in poList do
          match findEdgeByIri m p with
          | some em =>
            let srcCol := em.sourceKey.headD "src"
            let tgtCol := em.targetKey.headD "dst"
            dmls := dmls ++ [.delete em.table [
              .cmp .eq (.col 0 0 srcCol) (.lit (← termToLit subj)),
              .cmp .eq (.col 0 0 tgtCol) (.lit (← termToLit o))]]
          | none =>
            throw s!"SPARQL SQL lowering: DELETE DATA predicate '{p}' does not match any node class or edge type"
    if dmls.isEmpty then throw "SPARQL SQL lowering: empty DELETE DATA"
    return dmls
  | .deleteWhere quads => do
    let toTP (t : PTerm × PTerm × PTerm) : TriplePath :=
      ⟨t.1, (match t.2.1 with | .var v => .var v | .term (.iri i) => .path (.iri i) | _ => .path (.iri "")), t.2.2⟩
    let pat : Pattern := .group [.triples (quads.dflt.map toTP)]
    compileUpdateOp m choice (.modify none (some quads) none [] [] pat)
  | .modify _ delOpt insOpt _ _ where_ => do
    let st ← lowerPattern m {} where_
    let some baseNode := st.node | throw "SPARQL SQL lowering: empty WHERE in SPARQL Update"
    let mut dmls : List Sql.Dml := []
    -- Detect property-update pattern: DELETE { ?x <prop> ?old } INSERT { ?x <prop> <new> } WHERE { ... }
    let mut handledUpdate := false
    if let (some dq, some iq) := (delOpt, insOpt) then
      if dq.named.isEmpty && iq.named.isEmpty then
        match dq.dflt, iq.dflt with
        | [(.var sv1, .term (.iri p1), _)], [(.var sv2, .term (.iri p2), newObj)] =>
          if sv1 == sv2 && localName p1 == localName p2 then
            if let some lbl := st.nodeVars.lookup sv1 then
              if let some nm := m.nodes.find? (·.label == lbl) then
                if let some (_, col) := findPropOnNode nm p1 then
                  let keyItems := nm.key.map fun k => ProjectionItem.mk k (.property sv1 k .nullOnMissing)
                  let plan : GraphIR.Plan := {
                    policy := sparqlPolicy
                    root := .graphReturn nm.key .rowSet (.graphProject .replaceScope keyItems .propagateError baseNode)
                  }
                  let src ← lowerAndOptimizeSubquery m choice plan
                  let newExpr ← match newObj with
                    | .term t => pure (Sql.Expr.lit (← termToLit t))
                    | .var _ => throw "SPARQL SQL lowering: UPDATE value must be a constant term"
                  let joinCols := nm.key.map fun k => (k, k)
                  dmls := dmls ++ [.updateFrom nm.table [(col, newExpr)] src joinCols]
                  handledUpdate := true
        | _, _ => pure ()
    if !handledUpdate then
      -- General DELETE { ... } WHERE { ... }
      if let some dq := delOpt then
        for (s, p, o) in dq.dflt do
          match s, p, o with
          | .var sv, .term (.iri pIri), .term (.iri clsIri) =>
            if isRdfType pIri then
              if let some nm := findNodeByIri m clsIri then
                let keyItems := nm.key.map fun k => ProjectionItem.mk k (.property sv k .nullOnMissing)
                let plan : GraphIR.Plan := {
                  policy := sparqlPolicy
                  root := .graphReturn nm.key .rowSet (.graphProject .replaceScope keyItems .propagateError baseNode)
                }
                let src ← lowerAndOptimizeSubquery m choice plan
                let joinCols := nm.key.map fun k => (k, k)
                dmls := dmls ++ [.deleteUsing nm.table src joinCols]
          | .var sv, .term (.iri pIri), .var ov =>
            if let some em := findEdgeByIri m pIri then
              let some nmS := m.nodes.find? (·.label == em.sourceLabel)
                | throw s!"SPARQL SQL lowering: unknown source label '{em.sourceLabel}'"
              let some nmT := m.nodes.find? (·.label == em.targetLabel)
                | throw s!"SPARQL SQL lowering: unknown target label '{em.targetLabel}'"
              let sItems := (em.sourceKey.zip nmS.key).map fun (ek, nk) =>
                ProjectionItem.mk ek (.property sv nk .nullOnMissing)
              let tItems := (em.targetKey.zip nmT.key).map fun (ek, nk) =>
                ProjectionItem.mk ek (.property ov nk .nullOnMissing)
              let allItems := sItems ++ tItems
              let cols := allItems.map (·.alias)
              let plan : GraphIR.Plan := {
                policy := sparqlPolicy
                root := .graphReturn cols .rowSet (.graphProject .replaceScope allItems .propagateError baseNode)
              }
              let src ← lowerAndOptimizeSubquery m choice plan
              let joinCols := cols.map fun c => (c, c)
              dmls := dmls ++ [.deleteUsing em.table src joinCols]
          | _, _, _ => pure ()
      -- General INSERT { ... } WHERE { ... }
      if let some iq := insOpt then
        for (s, p, o) in iq.dflt do
          match s, p, o with
          | .var sv, .term (.iri pIri), .var ov =>
            if let some em := findEdgeByIri m pIri then
              let some nmS := m.nodes.find? (·.label == em.sourceLabel)
                | throw s!"SPARQL SQL lowering: unknown source label '{em.sourceLabel}'"
              let some nmT := m.nodes.find? (·.label == em.targetLabel)
                | throw s!"SPARQL SQL lowering: unknown target label '{em.targetLabel}'"
              let sItems := (em.sourceKey.zip nmS.key).map fun (ek, nk) =>
                ProjectionItem.mk ek (.property sv nk .nullOnMissing)
              let tItems := (em.targetKey.zip nmT.key).map fun (ek, nk) =>
                ProjectionItem.mk ek (.property ov nk .nullOnMissing)
              let allItems := sItems ++ tItems
              let cols := allItems.map (·.alias)
              let plan : GraphIR.Plan := {
                policy := sparqlPolicy
                root := .graphReturn cols .rowSet (.graphProject .replaceScope allItems .propagateError baseNode)
              }
              let src ← lowerAndOptimizeSubquery m choice plan
              dmls := dmls ++ [.insertSelect em.table cols src]
          | _, _, _ => pure ()
    if dmls.isEmpty then
      throw "SPARQL SQL lowering: unsupported DELETE/INSERT WHERE template"
    return dmls
  | .clear _ target | .drop _ target => do
    match target with
    | .default | .all =>
      return (m.edges.map fun e => .delete e.table []) ++ (m.nodes.map fun n => .delete n.table [])
    | .graph iri =>
      match findNodeByIri m iri with
      | some nm => return [.delete nm.table []]
      | none =>
        match findEdgeByIri m iri with
        | some em => return [.delete em.table []]
        | none => throw s!"SPARQL SQL lowering: unknown target graph '{iri}'"
    | .named => return []
  | other => throw s!"SPARQL SQL lowering: unsupported update operation {reprStr other}"

/-- Compile a SPARQL 1.1 text (either a read query or an update request) into an
optimized `Sql.Statement`. All read queries and all `WHERE` subqueries inside
updates pass through `Optimize/Pipeline.lean`. -/
def compileSparqlText (m : Mapping) (choice : Sql.PlanChoice) (source : String)
    (base : String := "") : Except String Sql.Statement := do
  match CypherLean.Sparql.Parser.parse source base with
  | .ok q =>
    let plan ← elaborateSparqlRead m q
    return .query (← lowerAndOptimize m choice plan)
  | .error _ =>
    let req ← CypherLean.Sparql.Parser.parseUpdate source base
    let dmls := (← req.ops.mapM (compileUpdateOp m choice)).flatten
    if dmls.isEmpty then throw "SPARQL SQL lowering: empty update request"
    return .dml dmls

end CypherLean.Elaborate.Sparql
