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

/-- Extract trailing integer from an IRI local name (e.g. `Product111111` -> `111111`)
when the target key column has integer type. -/
private def extractTrailingInt? (s : String) : Option Int :=
  let cs := s.toList.reverse
  let digits := cs.takeWhile (·.isDigit) |>.reverse
  if digits.isEmpty then none
  else (String.mk digits).toInt?

private def isIntKeyCol (m : Mapping) (nm : NodeMapping) : Bool :=
  match nm.key with
  | k :: _ =>
    match m.tables.find? (·.name == nm.table) with
    | some td =>
      match td.columns.find? (·.name == k) with
      | some cd => cd.type == .int64
      | none => false
    | none => false
  | [] => false

private def termToKeyLit (m : Mapping) (nm : NodeMapping) (t : Term) : Except String GraphIR.Lit := do
  if isIntKeyCol m nm then
    match t with
    | .iri i =>
      match extractTrailingInt? (localName i) with
      | some n => pure (.int n)
      | none => pure (.string (localName i))
    | .lit lex _ _ =>
      match lex.toInt? with
      | some n => pure (.int n)
      | none =>
        match extractTrailingInt? lex with
        | some n => pure (.int n)
        | none => pure (.string lex)
    | .bnode b => pure (.string b)
  else
    termToLit t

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
  /-- Constant terms mapped to synthetic node variable names. -/
  constVars : List (Term × String) := []
  /-- Counter for synthetic node variable names. -/
  nextSynth : Nat := 0
  /-- Tracks which node variable owns each scalar property variable (for `lang(?text)`). -/
  scalarOwners : List (String × String) := []

private def resolveVarExpr (m : Mapping) (st : PatState) (v : String) : GraphIR.Expr :=
  match st.scalarVars.lookup v with
  | some e => e
  | none =>
    match st.nodeVars.lookup v with
    | some lbl =>
      match m.nodes.find? (·.label == lbl) with
      | some nm => .property v (nm.key.headD "id") .nullOnMissing
      | none => .binding v
    | none => .binding v

private def xsdDateTimeIri : String := "http://www.w3.org/2001/XMLSchema#dateTime"

private def termToExpr (t : Term) : Except String GraphIR.Expr := do
  match t with
  | .lit lex dt _ =>
    if dt == xsdDateTimeIri then
      pure (.call "cypher_temporal.localdatetime" [.lit (.string lex)])
    else
      pure (.lit (← termToLit t))
  | _ => pure (.lit (← termToLit t))

private def translateTermForCmp (m : Mapping) (st : PatState) (other : CypherLean.Sparql.Expr) (t : Term) :
    Except String GraphIR.Expr := do
  match other with
  | .var v =>
    if let some lbl := st.nodeVars.lookup v then
      if let some nm := m.nodes.find? (·.label == lbl) then
        return .lit (← termToKeyLit m nm t)
  | _ => pure ()
  termToExpr t

private partial def translateExpr (m : Mapping) (st : PatState) (e : CypherLean.Sparql.Expr) :
    Except String GraphIR.Expr := do
  match e with
  | .var v => pure (resolveVarExpr m st v)
  | .term t => termToExpr t
  | .or a b => pure (.binary .or (← translateExpr m st a) (← translateExpr m st b))
  | .and a b => pure (.binary .and (← translateExpr m st a) (← translateExpr m st b))
  | .not a => pure (.not (← translateExpr m st a))
  | .cmp op a b =>
    let bop : BinaryOp := match op with
      | .eq => .eq | .ne => .neq | .lt => .lt | .le => .lte | .gt => .gt | .ge => .gte
    let lhs ← match a with
      | .term t => translateTermForCmp m st b t
      | _ => translateExpr m st a
    let rhs ← match b with
      | .term t => translateTermForCmp m st a t
      | _ => translateExpr m st b
    pure (.binary bop lhs rhs)
  | .arith op a b =>
    let bop : BinaryOp := match op with
      | .add => .add | .sub => .sub | .mul => .mul | .div => .div
    pure (.binary bop (← translateExpr m st a) (← translateExpr m st b))
  | .call "BOUND" [.var v] => pure (.isNotNull (resolveVarExpr m st v))
  | .call "CONTAINS" [a, b] => pure (.stringPredicate .contains (← translateExpr m st a) (← translateExpr m st b))
  | .call "STRSTARTS" [a, b] => pure (.stringPredicate .startsWith (← translateExpr m st a) (← translateExpr m st b))
  | .call "STRENDS" [a, b] => pure (.stringPredicate .endsWith (← translateExpr m st a) (← translateExpr m st b))
  | .call "ABS" [a] => pure (.call "abs" [← translateExpr m st a])
  | .call "STR" [a] => translateExpr m st a
  | .call "LANGMATCHES" [.call "LANG" [.var v], .term (.lit langTag _ _)] =>
    let some owner := st.scalarOwners.lookup v
      | throw s!"SPARQL SQL lowering: lang(?{v}) has no owning node"
    let some lbl := st.nodeVars.lookup owner
      | throw s!"SPARQL SQL lowering: lang(?{v}) owner ?{owner} unbound"
    let some nm := m.nodes.find? (·.label == lbl)
      | throw s!"SPARQL SQL lowering: unknown label '{lbl}'"
    let some (langProp, _) := findPropOnNode nm "language"
      | throw s!"SPARQL SQL lowering: label '{lbl}' has no language property"
    pure (.binary .eq (.property owner langProp .nullOnMissing) (.lit (.string langTag.toLower)))
  | .fn iri [a] =>
    let ln := localName iri
    if ln == "double" || ln == "float" || ln == "decimal" || ln == "integer" || ln == "int" || ln == "long" || ln == "string" then
      translateExpr m st a
    else
      throw s!"SPARQL SQL lowering: unsupported function '{iri}'"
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

private def bindConstNode (m : Mapping) (st : PatState) (t : Term) (label : String) :
    Except String (String × PatState) := do
  match st.constVars.lookup t with
  | some v =>
    if (st.nodeVars.lookup v).isSome then
      return (v, st)
    else
      let some nm := m.nodes.find? (·.label == label)
        | throw s!"SPARQL SQL lowering: unknown label '{label}'"
      let st1 := attachScan st v label
      let lit ← termToKeyLit m nm t
      let pk := nm.key.headD "id"
      let some cur := st1.node | throw "SPARQL SQL lowering: internal empty node"
      return (v, { st1 with node := some (.graphFilter (.binary .eq (.property v pk .nullOnMissing) (.lit lit)) cur) })
  | none =>
    let v := s!"_c{st.nextSynth}"
    let some nm := m.nodes.find? (·.label == label)
      | throw s!"SPARQL SQL lowering: unknown label '{label}'"
    let st1 := attachScan { st with constVars := (t, v) :: st.constVars, nextSynth := st.nextSynth + 1 } v label
    let lit ← termToKeyLit m nm t
    let pk := nm.key.headD "id"
    let some cur := st1.node | throw "SPARQL SQL lowering: internal empty node"
    return (v, { st1 with node := some (.graphFilter (.binary .eq (.property v pk .nullOnMissing) (.lit lit)) cur) })

private def inferLabelForPred (m : Mapping) (pIri : String) : Option String :=
  match findEdgeByIri m pIri with
  | some em => some em.sourceLabel
  | none =>
    let matchingNodes := m.nodes.filter fun nm => (findPropOnNode nm pIri).isSome
    match matchingNodes with
    | [nm] => some nm.label
    | _ => none

private def inferLabelForTerm (m : Mapping) (ts : List TriplePath) (t : Term) : Option String :=
  -- First try matching by IRI prefix (e.g. Product123 -> Product, Offer123 -> Offer, Review123 -> Review)
  let byIri : Option String := match t with
    | .iri i =>
      let ln := localName i
      let stem := String.mk (ln.toList.takeWhile (fun c => !c.isDigit))
      (m.nodes.find? (fun (nm : NodeMapping) => nm.label.toLower == stem.toLower)).map (·.label)
    | _ => none
  match byIri with
  | some lbl => some lbl
  | none =>
    ts.findSome? fun (tp : TriplePath) =>
      if tp.s == PTerm.term t then
        match tp.p with
        | Predicate.path (Path.iri pIri) => inferLabelForPred m pIri
        | _ => none
      else none

private def lowerBgp (m : Mapping) (st : PatState) (ts : List TriplePath) : Except String PatState := do
  let mut st := st
  -- Pass 1: `rdf:type` triples where object is a NodeMapping label; otherwise fall through to Pass 2 (edge)
  let mut remaining : List TriplePath := []
  for tp in ts do
    match tp.s, tp.p, tp.o with
    | .var v, .path (.iri pIri), .term (.iri clsIri) =>
      if isRdfType pIri then
        match findNodeByIri m clsIri with
        | some nm =>
          if (st.nodeVars.lookup v).isNone then
            st := attachScan st v nm.label
        | none =>
          -- Class IRI not a NodeMapping label: fall through to edge mapping (e.g. rdf:type -> TYPE edge)
          remaining := remaining ++ [tp]
      else
        remaining := remaining ++ [tp]
    | _, _, _ => remaining := remaining ++ [tp]
  -- Pass 2: edge triples (predicates matching an EdgeMapping, supporting both var and constant subjects/objects)
  let mut propTriples : List TriplePath := []
  for tp in remaining do
    match tp.s, tp.p, tp.o with
    | subj, .path (.iri pIri), obj =>
      match findEdgeByIri m pIri with
      | some em =>
        let (sv, st') ← match subj with
          | .var v =>
            let st0 := if (st.nodeVars.lookup v).isNone then attachScan st v em.sourceLabel else st
            pure (v, st0)
          | .term t => bindConstNode m st t em.sourceLabel
        st := st'
        match obj with
        | .var ov =>
          let some cur := st.node | throw "SPARQL SQL lowering: internal empty node"
          let alreadyBound := (st.nodeVars.lookup ov).isSome
          let tMode := if alreadyBound then TargetMode.existing else TargetMode.bindNew
          let spec := makeExpand sv ov em.relationship em.targetLabel tMode
          st := { st with
            node := some (.graphExpand spec cur)
            nodeVars := if alreadyBound then st.nodeVars else (ov, em.targetLabel) :: st.nodeVars }
        | .term ot =>
          let ov := s!"_e{st.nextSynth}"
          st := { st with nextSynth := st.nextSynth + 1 }
          let some cur := st.node | throw "SPARQL SQL lowering: internal empty node"
          let spec := makeExpand sv ov em.relationship em.targetLabel .bindNew
          let expanded := GraphIR.Node.graphExpand spec cur
          let some nmT := m.nodes.find? (·.label == em.targetLabel)
            | throw s!"SPARQL SQL lowering: unknown target label '{em.targetLabel}'"
          let lit ← termToKeyLit m nmT ot
          let pk := nmT.key.headD "id"
          st := { st with
            node := some (.graphFilter (.binary .eq (.property ov pk .nullOnMissing) (.lit lit)) expanded)
            nodeVars := (ov, em.targetLabel) :: st.nodeVars }
      | none => propTriples := propTriples ++ [tp]
    | _, _, _ => propTriples := propTriples ++ [tp]
  -- Pass 3: property triples (predicates matching a node property or key column)
  for tp in propTriples do
    match tp.s, tp.p, tp.o with
    | subj, .path (.iri pIri), obj =>
      let (sv, st') ← match subj with
        | .var v =>
          if (st.nodeVars.lookup v).isNone then
            let matchingNodes := m.nodes.filter fun nm => (findPropOnNode nm pIri).isSome
            match matchingNodes with
            | [nm] => pure (v, attachScan st v nm.label)
            | _ => throw s!"SPARQL SQL lowering: cannot infer node label for variable ?{v} with predicate '{pIri}'"
          else pure (v, st)
        | .term t =>
          match st.constVars.lookup t with
          | some v => pure (v, st)
          | none =>
            let some lbl := inferLabelForTerm m propTriples t
              | throw s!"SPARQL SQL lowering: cannot infer node label for constant subject with predicate '{pIri}'"
            bindConstNode m st t lbl
      st := st'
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
          st := { st with
            scalarVars := (ov, propExpr) :: st.scalarVars
            scalarOwners := (ov, sv) :: st.scalarOwners }
      | .term t =>
        let lit ← termToLit t
        let some cur := st.node | throw "SPARQL SQL lowering: internal empty node"
        st := { st with node := some (.graphFilter (.binary .eq propExpr (.lit lit)) cur) }
    | .term t, .var pv, .var ov =>
      -- Variable predicate on constant subject (e.g. Q11: `%OfferXYZ% ?property ?hasValue`)
      let some lbl := inferLabelForTerm m propTriples t
        | throw "SPARQL SQL lowering: cannot infer node label for variable-predicate subject"
      let (sv, st') ← bindConstNode m st t lbl
      let some nm := m.nodes.find? (·.label == lbl)
        | throw s!"SPARQL SQL lowering: unknown label '{lbl}'"
      let pk := nm.key.headD "id"
      st := { st' with
        scalarVars := (pv, .lit (.string lbl)) :: (ov, .property sv pk .nullOnMissing) :: st'.scalarVars }
    | .var sv, .var pv, .term t =>
      -- Variable predicate on constant object (e.g. Q11: `?isValueOf ?property %OfferXYZ%`)
      let some lbl := inferLabelForTerm m propTriples t
        | throw "SPARQL SQL lowering: cannot infer node label for variable-predicate object"
      let (ov, st') ← bindConstNode m st t lbl
      let some nm := m.nodes.find? (·.label == lbl)
        | throw s!"SPARQL SQL lowering: unknown label '{lbl}'"
      let pk := nm.key.headD "id"
      st := { st' with
        scalarVars := (pv, .lit (.string lbl)) :: (sv, .property ov pk .nullOnMissing) :: st'.scalarVars }
    | _, _, _ => throw "SPARQL SQL lowering: unsupported triple pattern shape"
  return st

/-- Check if an OPTIONAL pattern is purely nullable property reads on already-bound nodes
(e.g. `OPTIONAL { ?review bsbm:rating1 ?rating1 }`), which can be projected directly
without a redundant self-LEFT OUTER JOIN. -/
private def tryElideSameNodeOptional (m : Mapping) (st : PatState) : Pattern → Option PatState
  | .group [.triples ts] => Id.run do
    let mut st' := st
    for tp in ts do
      match tp.s, tp.p, tp.o with
      | subj, .path (.iri pIri), .var ov =>
        if (findEdgeByIri m pIri).isSome then return none
        if (st'.scalarVars.lookup ov).isSome then return none
        let sv? := match subj with
          | .var v => some v
          | .term t => st'.constVars.lookup t
        let some sv := sv? | return none
        let some lbl := st'.nodeVars.lookup sv | return none
        let some nm := m.nodes.find? (·.label == lbl) | return none
        let some (propName, _) := findPropOnNode nm pIri | return none
        st' := { st' with
          scalarVars := (ov, .property sv propName .nullOnMissing) :: st'.scalarVars
          scalarOwners := (ov, sv) :: st'.scalarOwners }
      | _, _, _ => return none
    return some st'
  | _ => none

private def collectPatternOutVars (st : PatState) : List String :=
  let ns := st.nodeVars.reverse.map Prod.fst |>.filter (fun v => !v.startsWith "_")
  let ss := st.scalarVars.reverse.map Prod.fst
  (ns ++ ss).eraseDups

private partial def lowerPattern (m : Mapping) (st : PatState) : Pattern → Except String PatState
  | .group elems => do
    -- SPARQL 1.1: FILTERs apply to the entire group graph pattern, so lower all BGPs
    -- before applying FILTERs (ensuring variables referenced in early FILTERs are bound).
    let mut allTriples : List TriplePath := []
    let mut nonTriples : List Elem := []
    let mut filters : List CypherLean.Sparql.Expr := []
    for el in elems do
      match el with
      | .triples ts => allTriples := allTriples ++ ts
      | .filter e => filters := filters ++ [e]
      | other => nonTriples := nonTriples ++ [other]
    let mut st := st
    if !allTriples.isEmpty then
      st ← lowerBgp m st allTriples
    for el in nonTriples do
      match el with
      | .group inner => st ← lowerPattern m st inner
      | .optional inner =>
        match tryElideSameNodeOptional m st inner with
        | some st' => st := st'
        | none =>
          let some left := st.node | throw "SPARQL SQL lowering: OPTIONAL without left pattern"
          let rightSt ← lowerPattern m {
            node := some (.graphCorrelate (st.nodeVars.map Prod.fst))
            nodeVars := st.nodeVars
            scalarVars := st.scalarVars
            constVars := st.constVars
            nextSynth := st.nextSynth
            scalarOwners := st.scalarOwners
          } inner
          let some right := rightSt.node | throw "SPARQL SQL lowering: empty OPTIONAL body"
          let newNodeVars := rightSt.nodeVars.filter fun (v, _) => (st.nodeVars.lookup v).isNone
          let newScalarVars := rightSt.scalarVars.filter fun (v, _) => (st.scalarVars.lookup v).isNone
          -- If OPTIONAL introduced new node(s) and bound a scalar var from an outer node
          -- (e.g. BSBM Q3: `OPTIONAL { ?p :feat %f2 . ?p :label ?testVar } FILTER (!bound(?testVar))`),
          -- bind that witness variable to the new optional node's key so `BOUND(?testVar)` tests
          -- whether the OPTIONAL match actually succeeded (turning `!bound(?testVar)` into an anti-join!).
          let patchedScalars := match newNodeVars with
            | (optV, optLbl) :: _ =>
              let optPk := (m.nodes.find? (·.label == optLbl)).map (fun nm => nm.key.headD "id") |>.getD "id"
              let optKeyExpr := GraphIR.Expr.property optV optPk .nullOnMissing
              let newSet := newScalarVars.map Prod.fst
              rightSt.scalarVars.map fun (sv, expr) =>
                if newSet.contains sv then
                  match rightSt.scalarOwners.lookup sv with
                  | some owner =>
                    if (st.nodeVars.lookup owner).isSome then (sv, optKeyExpr) else (sv, expr)
                  | none => (sv, expr)
                else (sv, expr)
            | [] => rightSt.scalarVars
          let corr := st.nodeVars.map Prod.fst
          st := {
            node := some (.graphApply .optional corr (newNodeVars.map Prod.fst) .null left right)
            nodeVars := rightSt.nodeVars
            scalarVars := patchedScalars
            constVars := rightSt.constVars
            nextSynth := rightSt.nextSynth
            scalarOwners := rightSt.scalarOwners
          }
      | .union ps =>
        if ps.isEmpty then throw "SPARQL SQL lowering: empty UNION"
        let mut branchStates : List PatState := []
        for p in ps do
          branchStates := branchStates ++ [← lowerPattern m st p]
        let allVars := (branchStates.flatMap collectPatternOutVars).eraseDups
        let mut branchNodes : List GraphIR.Node := []
        for bst in branchStates do
          let some bn := bst.node | throw "SPARQL SQL lowering: empty UNION branch"
          let items := allVars.map fun v =>
            match bst.scalarVars.lookup v with
            | some e => ProjectionItem.mk v e
            | none =>
              match bst.nodeVars.lookup v with
              | some lbl =>
                match m.nodes.find? (·.label == lbl) with
                | some nm => ProjectionItem.mk v (.property v (nm.key.headD "id") .nullOnMissing)
                | none => ProjectionItem.mk v (.lit .null)
              | none => ProjectionItem.mk v (.lit .null)
          branchNodes := branchNodes ++ [.graphProject .replaceScope items .propagateError bn]
        let some first := branchNodes.head? | throw "SPARQL SQL lowering: empty UNION"
        let unionNode := branchNodes.tail!.foldl (fun acc n => .graphUnion true .byVariableName acc n) first
        st := {
          node := some unionNode
          nodeVars := []
          scalarVars := allVars.map fun v => (v, .binding v)
          constVars := st.constVars
          nextSynth := st.nextSynth
          scalarOwners := []
        }
      | .bind e v =>
        let expr ← translateExpr m st e
        st := { st with scalarVars := (v, expr) :: st.scalarVars }
      | other => throw s!"SPARQL SQL lowering: unsupported pattern element {reprStr other}"
    for e in filters do
      let cond ← translateExpr m st e
      let some cur := st.node | throw "SPARQL SQL lowering: FILTER without base pattern"
      st := { st with node := some (.graphFilter cond cur) }
    return st
  | .sub _ => throw "SPARQL SQL lowering: nested subqueries not yet supported"

private def buildProjection (m : Mapping) (st : PatState) (form : Form) :
    Except String (List ProjectionItem × List String × Bool) := do
  match form with
  | .select .star distinct _ =>
    let scalarItems := st.scalarVars.reverse.map fun (v, e) => ProjectionItem.mk v e
    let nodeItems := st.nodeVars.reverse.filterMap fun (v, lbl) =>
      if v.startsWith "_" then none
      else (m.nodes.find? (·.label == lbl)).map fun nm =>
        ProjectionItem.mk v (.property v (nm.key.headD "id") .nullOnMissing)
    let all := nodeItems ++ scalarItems
    pure (all, all.map (·.alias), distinct)
  | .select (.items xs) distinct _ =>
    let items ← xs.mapM fun (v, expr?) => do
      match expr? with
      | some e => pure (ProjectionItem.mk v (← translateExpr m st e))
      | none =>
        match st.scalarVars.lookup v with
        | some e => pure (ProjectionItem.mk v e)
        | none =>
          match st.nodeVars.lookup v with
          | some lbl =>
            let some nm := m.nodes.find? (·.label == lbl)
              | throw s!"SPARQL SQL lowering: unknown label '{lbl}'"
            pure (ProjectionItem.mk v (.property v (nm.key.headD "id") .nullOnMissing))
          | none => pure (ProjectionItem.mk v (.lit .null))
    pure (items, items.map (·.alias), distinct)
  | .ask =>
    pure ([ProjectionItem.mk "ask" (.lit (.bool true))], ["ask"], false)
  | .describe targets _ =>
    let vars := targets.filterMap fun | .var v => some v | .term _ => none
    let mut items : List ProjectionItem := []
    for v in vars do
      match st.nodeVars.lookup v with
      | some lbl =>
        let some nm := m.nodes.find? (·.label == lbl)
          | throw s!"SPARQL SQL lowering: unknown label '{lbl}'"
        for (propName, _) in nm.properties do
          items := items ++ [ProjectionItem.mk propName (.property v propName .nullOnMissing)]
      | none =>
        items := items ++ [ProjectionItem.mk v (resolveVarExpr m st v)]
    pure (items, items.map (·.alias), false)
  | .construct tpl =>
    let vars := (tpl.flatMap fun (s, p, o) => s.vars ++ p.vars ++ o.vars).eraseDups
    let items ← vars.mapM fun v => do
      match st.scalarVars.lookup v with
      | some e => pure (ProjectionItem.mk v e)
      | none =>
        match st.nodeVars.lookup v with
        | some lbl =>
          let some nm := m.nodes.find? (·.label == lbl)
            | throw s!"SPARQL SQL lowering: unknown label '{lbl}'"
          pure (ProjectionItem.mk v (.property v (nm.key.headD "id") .nullOnMissing))
        | none => throw s!"SPARQL SQL lowering: unbound CONSTRUCT variable ?{v}"
    pure (items, items.map (·.alias), false)

/-- Elaborate a read-only SPARQL `Query` (`SELECT`, `ASK`, `DESCRIBE`, `CONSTRUCT`) into a `GraphIR.Plan`. -/
def elaborateSparqlRead (m : Mapping) (q : Query) : Except String GraphIR.Plan := do
  -- Top-level UNION: emit `.graphUnion all .byPosition` of `.graphReturn` branches
  match q.where_ with
  | .group [.union ps] => do
    if ps.isEmpty then throw "SPARQL SQL lowering: empty UNION"
    let mut branchRoots : List GraphIR.Node := []
    let mut outDistinct := false
    for p in ps do
      let bst ← lowerPattern m {} p
      let some bn := bst.node | throw "SPARQL SQL lowering: empty UNION branch"
      let (items, flds, dist) ← buildProjection m bst q.form
      outDistinct := outDistinct || dist
      let proj := GraphIR.Node.graphProject .replaceScope items .propagateError bn
      branchRoots := branchRoots ++ [.graphReturn flds .rowSet proj]
    let some first := branchRoots.head? | throw "SPARQL SQL lowering: empty UNION"
    let unionRoot := branchRoots.tail!.foldl (fun acc n => .graphUnion (!outDistinct) .byPosition acc n) first
    return { policy := sparqlPolicy, root := unionRoot }
  | _ => do
    let st ← lowerPattern m {} q.where_
    let some baseNode := st.node | throw "SPARQL SQL lowering: empty WHERE pattern"
    let (projItems, fields, isDistinct) ← buildProjection m st q.form
    let mut node : GraphIR.Node := .graphProject .replaceScope projItems .propagateError baseNode
    if isDistinct then
      node := .graphDistinct fields .row .notApplicable node
    if !q.orderBy.isEmpty then
      let sortKeys ← q.orderBy.mapM fun (isAsc, e) => do
        let dir := if isAsc then SortDir.asc else SortDir.desc
        let np := if isAsc then NullsOrder.last else NullsOrder.first
        match e with
        | .var v =>
          if fields.contains v then pure (SortKey.mk (.binding v) dir np)
          else pure (SortKey.mk (← translateExpr m st e) dir np)
        | _ =>
          let tr ← translateExpr m st e
          let keyExpr := match e with
            | .fn _ [.call "STR" [.var v]] | .fn _ [.var v] | .call "STR" [.var v] =>
              if fields.contains v then .binding v else tr
            | _ => tr
          pure (SortKey.mk keyExpr dir np)
      node := .graphSort sortKeys node
    let lim := match q.form with | .ask => some 1 | _ => q.limit
    if q.offset.isSome || lim.isSome then
      node := .graphSlice (q.offset.getD 0) lim none node
    return { policy := sparqlPolicy, root := .graphReturn fields .rowSet node }

private def sqlOutputNames : Sql.Query → List String
  | .mk _ items _ _ _ _ _ _ => items.map Prod.snd
  | .unionAll names _ _ => names

private def wrapUnionOrderSlice (q : Query) (sql : Sql.Query) : Sql.Query :=
  match q.where_ with
  | .group [.union _] =>
    if q.orderBy.isEmpty && q.offset.isNone && q.limit.isNone then sql
    else
      let fields := sqlOutputNames sql
      let items := fields.map fun f => (Sql.Expr.col 0 0 f, f)
      let ord : List (Nat × SortDir × NullsOrder) := q.orderBy.filterMap fun (isAsc, e) =>
        let varName? := match e with
          | .var v => some v
          | .fn _ [.call "STR" [.var v]] | .fn _ [.var v] | .call "STR" [.var v] => some v
          | _ => none
        varName?.bind fun v =>
          (fields.findIdx? (· == v)).map fun idx =>
            (idx, if isAsc then .asc else .desc, if isAsc then .last else .first)
      Sql.Select.mk false items [.item (.derived sql)] [] none ord (q.offset.getD 0) q.limit
  | _ => sql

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
    let lowered ← lowerPlan m plan
    let wrapped := wrapUnionOrderSlice q lowered
    let opt := Sql.optimizeWith m choice wrapped
    return .query (Sql.chooseTopPlan m choice.join opt)
  | .error _ =>
    let req ← CypherLean.Sparql.Parser.parseUpdate source base
    let dmls := (← req.ops.mapM (compileUpdateOp m choice)).flatten
    if dmls.isEmpty then throw "SPARQL SQL lowering: empty update request"
    return .dml dmls

end CypherLean.Elaborate.Sparql
