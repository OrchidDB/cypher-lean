import CypherLean.Cypher.Wire
import CypherLean.Cypher.Check

/-!
# Running the specification on conformance scenarios

Reading clauses use the read-only evaluator. Updates carry an immutable graph
through the rows of a clause so later rows observe earlier writes.
-/

namespace CypherLean.Cypher

open Lean Value

structure Snapshot where
  graph : Graph
  nextId : Nat

private def Snapshot.start (graph : Graph) : Snapshot :=
  ⟨graph, (graph.nodes.map (·.id) ++ graph.rels.map (·.id)).foldl max 0 + 1⟩

section
variable {m : Type → Type} [Monad m] [MonadExceptOf Err m] [EvalEffects m]

private def propMap (env : Env) (row : Row) : Option Expr → m (List (String × Value))
  | none => pure []
  | some expr => do
    match ← evalE env none row expr with
    | .map props => pure (props.filter (!·.2.isNull))
    | .null => pure []
    | value => throw s!"properties must be a map, got {value.typeName}"

private def createNode (env : Env) (state : Snapshot) (row : Row) :
    NodePat → m (Snapshot × Row × Nat)
  | .mk binding labels props =>
    match binding.bind (row.lookup ·) with
    | some (.node id) =>
      if (state.graph.node? id).isSome then pure (state, row, id)
      else throw "cannot attach a relationship to a deleted node"
    | some value => throw s!"cannot create a node from {value.typeName}"
    | none => do
      let props ← propMap { env with G := state.graph } row props
      let id := state.nextId
      let graph := { state.graph with nodes := state.graph.nodes ++ [⟨id, labels.eraseDups, props⟩] }
      pure (⟨graph, id + 1⟩, binding.elim row (row.bindV · (.node id)), id)

private def createPart (env : Env) (allowUndirected : Bool) (state : Snapshot) (row : Row) :
    PatternPart → m (Snapshot × Row)
  | PatternPart.mk pv (PatternElem.mk start chain) => do
    let (state, row, first) ← createNode env state row start
    let mut state := state
    let mut row := row
    let mut current := first
    let mut steps := []
    for step in chain do
      match step.1 with
      | .mk binding types range dir props =>
        let [relType] := types | throw "creation requires exactly one relationship type"
        if range.isSome then throw "cannot create a variable-length relationship"
        let (nextState, nextRow, next) ← createNode env state row step.2
        let props ← propMap { env with G := nextState.graph } nextRow props
        let (src, dst) ← match dir with
          | .left => pure (next, current)
          | .right => pure (current, next)
          | .both =>
            if allowUndirected then pure (current, next)
            else throw "CREATE needs a directed relationship"
        let id := nextState.nextId
        let graph := { nextState.graph with rels := nextState.graph.rels ++ [⟨id, relType, src, dst, props⟩] }
        state := ⟨graph, id + 1⟩
        row := binding.elim nextRow (nextRow.bindV · (.rel id))
        steps := (id, next) :: steps
        current := next
    return (state, pv.elim row (row.bindV · (.path first steps.reverse)))

/-- Materialize a MERGE key once per input row, before trying either arm. -/
private def freezeProps (env : Env) (row : Row) (slotPrefix : String) (keys : Row) :
    Option Expr → m (Row × Option Expr)
  | none => pure (keys, none)
  | some expr => do
    let value ← evalE env none row expr
    let .map props := value | throw s!"pattern properties must be a map, got {value.typeName}"
    if props.any (·.2.isNull) then throw "MergeReadOwnWrites"
    let slot := slotPrefix ++ toString keys.length
    pure ((slot, value) :: keys, some (.var slot))

private def freezeMergePattern (env : Env) (row : Row) (part : PatternPart) :
    m (Row × PatternPart) := do
  match part with
  | .mk pv (.mk (.mk v labels props) chain) => do
    -- Longer than any source binding, including quoted identifiers.
    let longest := ((row.map Prod.fst ++ part.vars).map String.length).foldl max 0
    let slotPrefix := String.mk (List.replicate (longest + 1) '_')
    let (keys, props) ← freezeProps env row slotPrefix [] props
    let mut keys := keys
    let mut frozen := []
    for step in chain do
      match step.1, step.2 with
      | .mk rv types range dir rp, .mk nv labels np =>
        let (next, rp) ← freezeProps env row slotPrefix keys rp
        let (next, np) ← freezeProps env row slotPrefix next np
        keys := next
        frozen := (.mk rv types range dir rp, .mk nv labels np) :: frozen
    return (keys, .mk pv (.mk (.mk v labels props) frozen.reverse))

private def updateProperties (graph : Graph) (target : Value)
    (update : List (String × Value) → List (String × Value)) : m Graph :=
  match target with
  | .null => pure graph
  | .node id => pure { graph with nodes := graph.nodes.map fun node =>
      if node.id == id then { node with props := update node.props } else node }
  | .rel id => pure { graph with rels := graph.rels.map fun rel =>
      if rel.id == id then { rel with props := update rel.props } else rel }
  | value => throw s!"cannot set properties on {value.typeName}"

private def patchProperties (before patch : List (String × Value)) : List (String × Value) :=
  patch.foldl (fun props (key, value) =>
    let rest := props.filter (·.1 != key)
    if value.isNull then rest else rest ++ [(key, value)]) before

private def validPropertyValue (value : Value) : Bool :=
  let scalar : Value → Bool
    | .map _ | .list _ | .node _ | .rel _ | .path .. => false
    | _ => true
  match value with
  | .list values => values.all scalar
  | value => scalar value

private def actionProperties (env : Env) : Value → m (List (String × Value))
  | .map props => pure props
  | .node id => pure ((env.G.node? id).map (·.props) |>.getD [])
  | .rel id => pure ((env.G.rel? id).map (·.props) |>.getD [])
  | value => throw s!"cannot assign properties from {value.typeName}"

private def applyAction (env : Env) (row : Row) (graph : Graph) : SetItem → m Graph
  | .property binding key expr => do
    let value ← evalE { env with G := graph } none row expr
    unless validPropertyValue value do throw "InvalidPropertyType"
    updateProperties graph (lookupProp row binding) (patchProperties · [(key, value)])
  | .properties binding replace expr => do
    let env := { env with G := graph }
    let props ← actionProperties env (← evalE env none row expr)
    unless props.all (validPropertyValue ·.2) do throw "InvalidPropertyType"
    updateProperties graph (lookupProp row binding) fun before =>
      patchProperties (if replace then [] else before) props
  | .labels binding labels =>
    match lookupProp row binding with
    | .null => pure graph
    | .node id => pure { graph with nodes := graph.nodes.map fun node =>
        if node.id == id then { node with labels := (node.labels ++ labels).eraseDups } else node }
    | value => throw s!"cannot set labels on {value.typeName}"

private def applyRemove (row : Row) (graph : Graph) : RemoveItem → m Graph
  | .property binding key =>
    updateProperties graph (lookupProp row binding) (List.filter (·.1 != key))
  | .labels binding labels =>
    match lookupProp row binding with
    | .null => pure graph
    | .node id => pure { graph with nodes := graph.nodes.map fun node =>
        if node.id == id then { node with labels := node.labels.filter (!labels.contains ·) } else node }
    | value => throw s!"cannot remove labels from {value.typeName}"

private def mergeRow (env : Env) (part : PatternPart) (onCreate onMatch : List SetItem)
    (acc : Snapshot × List Row) (row : Row) : m (Snapshot × List Row) := do
  let (state, output) := acc
  let env := { env with G := state.graph }
  let (keys, part) ← freezeMergePattern env row part
  let row := row ++ keys
  let hits ← matchParts env row [] [part]
  let (state, rows, actions) ← if hits.isEmpty then do
      let (state, created) ← createPart env true state row part
      pure (state, [created], onCreate)
    else pure (state, hits.map Prod.fst, onMatch)
  let rows := rows.map fun r => r.filter (!keys.has ·.1)
  let graph ← rows.foldlM (fun graph row => actions.foldlM (applyAction env row) graph) state.graph
  pure ({ state with graph }, output ++ rows)

private def deleteRows (env : Env) (rows : List Row) (exprs : List Expr) (detach : Bool) : m Graph := do
  let targets ← rows.flatMapM fun row => exprs.mapM (evalE env none row)
  let mut nodes := []
  let mut rels := []
  for target in targets do
    match target with
    | .node id => nodes := id :: nodes
    | .rel id => rels := id :: rels
    | .path first steps =>
      nodes := first :: (steps.map Prod.snd ++ nodes)
      rels := steps.map Prod.fst ++ rels
    | .null => pure ()
    | value => throw s!"cannot delete {value.typeName}"
  let incident := fun (rel : RelRec) => nodes.contains rel.src || nodes.contains rel.dst
  let remaining := env.G.rels.filter (!rels.contains ·.id)
  if !detach && remaining.any incident then
    throw "DeleteConnectedNode"
  let removed := env.G.rels.filter (fun rel => rels.contains rel.id || (detach && incident rel))
  pure {
    nodes := env.G.nodes.filter (!nodes.contains ·.id)
    rels := if detach then remaining.filter (!incident ·) else remaining
    deletedRelTypes := removed.map (fun rel => (rel.id, rel.type)) ++ env.G.deletedRelTypes
  }

private def execClauses (env : Env) (state : Snapshot) (clauses : List Clause) :
    m (Snapshot × List Row) :=
  clauses.foldlM (fun (state, rows) clause => do
    let env := { env with G := state.graph }
    match clause with
    | .create parts =>
      rows.foldlM (fun (state, output) row => do
        let (state, row) ← parts.foldlM (fun (state, row) => createPart env false state row) (state, row)
        pure (state, output ++ [row])) (state, [])
    | .merge part onCreate onMatch =>
      rows.foldlM (mergeRow env part onCreate onMatch) (state, [])
    | .set items =>
      let graph ← rows.foldlM (fun graph row => items.foldlM (applyAction env row) graph) state.graph
      pure ({ state with graph }, rows)
    | .remove items =>
      let graph ← rows.foldlM (fun graph row => items.foldlM (applyRemove row) graph) state.graph
      pure ({ state with graph }, rows)
    | .delete exprs detach =>
      pure ({ state with graph := ← deleteRows env rows exprs detach }, rows)
    | clause => pure (state, ← evalClause env rows clause)) (state, [[]])

private def execQuery (env : Env) (initial : Snapshot) : Query → m (Snapshot × List Row)
  | .mk first rest => do
    let (state, rows) ← execClauses env initial first
    let rows := if rest.any (!·.1) then distinctBy rowEquiv rows else rows
    let (state, rows) ← rest.foldlM (fun (state, rows) (all, clauses) => do
      let (state, next) ← execClauses env state clauses
      pure (state, if all then rows ++ next else distinctBy rowEquiv (rows ++ next))) (state, rows)
    pure (state, rows)

end

/-- Evaluate fixture setup clauses and return the resulting graph and rows. -/
def exec (params : List (String × Value)) (procs : Procs) (graph : Graph) (query : Query) :
    Result (Graph × List Row) :=
  (execQuery (m := Result) ⟨graph, params, procs⟩ (Snapshot.start graph) query).map fun (state, rows) =>
    (state.graph, rows)

def execSnapshot (params : List (String × Value)) (procs : Procs) (state : Snapshot) (seed : Nat) (query : Query) :
    Result (Snapshot × List Row) :=
  (execQuery (m := RandomEval) ⟨state.graph, params, procs⟩ state query (mkStdGen seed)).map Prod.fst

/-- A procedure given by a table, as the TCK declares them: rows whose input
columns equal the arguments, projected to the output columns. -/
structure TableProc where
  name : String
  inputs : List String
  inputTypes : List String
  outputs : List String
  rows : List (List Value)

def tableProcs (params : List (String × Value)) (ps : List TableProc) : Procs := fun name optArgs =>
  (ps.find? (·.name.toLower == name)).map fun p =>
    let argsRes : Result (List Value) := match optArgs with
      | some args => .ok args
      | none => p.inputs.mapM fun inp =>
          match params.lookup inp with
          | some v => .ok v
          | none => .error s!"missing parameter {inp}"
    match argsRes with
    | .error e => .error e
    | .ok args =>
      if args.length != p.inputs.length then .error s!"{p.name}: wrong number of arguments"
      else
        let n := p.inputs.length
        let hits := p.rows.filter fun row =>
          (row.take n).zip args |>.all fun (a, b) => equiv a b
        -- A procedure without outputs passes each input row through once.
        if p.outputs.isEmpty then .ok [[]] else .ok (hits.map fun row => p.outputs.zip (row.drop n))

/-- Columns of a query's final `RETURN`, when they are static. -/
def returnColumns : Query → Option (List String)
  | .mk first _ => match first.getLast? with
    | some (.return (.mk _ false items _ _ _)) => some (items.map fun | .mk _ n _ => n)
    | _ => none

namespace Wire

def params (j : WireValue) : Except String (List (String × Value)) :=
  match j with
  | .obj kvs => ((WireValue.foldFields kvs) (fun acc k v => acc ++ [(k, v)]) ([] : List (String × WireValue))).mapM
      fun (k, v) => do pure (k, ← value v)
  | .null => pure []
  | _ => throw "parameters must be an object"

def tableProcWith (decode : WireValue → Except String Value) (j : WireValue) : Except String TableProc := do
  let inTypes ← match Wire.opt j "input_types" with
    | some a => (← a.getArr?).toList.mapM (·.getStr?)
    | none => pure []
  pure ⟨← str j "name", ← strs j "inputs", inTypes, ← strs j "outputs",
    ← (← arr j "rows").toList.mapM fun r => do (← r.getArr?).toList.mapM decode⟩

def tableProc (j : WireValue) : Except String TableProc := tableProcWith value j

end Wire

def setupGraph (params : List (String × Value)) (procs : Procs) (setup : List Query) :
    Result Graph :=
  setup.foldlM (fun graph q => do pure (← exec params procs graph q).1) ⟨[], [], []⟩

private def graphDelta (before after : Graph) : WireValue := Id.run do
  let labels (graph : Graph) := (graph.nodes.flatMap (·.labels)).eraseDups
  let properties (graph : Graph) :=
    (graph.nodes.flatMap fun n => n.props.map fun (key, value) => (n.id, key, Wire.render graph value)) ++
    (graph.rels.flatMap fun r => r.props.map fun (key, value) => (r.id, key, Wire.render graph value))
  let countNew {α : Type} [BEq α] (old new : List α) := (new.filter (!old.contains ·)).length
  let counts (old new : Graph) := [
    ("nodes", countNew (old.nodes.map (·.id)) (new.nodes.map (·.id))),
    ("relationships", countNew (old.rels.map (·.id)) (new.rels.map (·.id))),
    ("labels", countNew (labels old) (labels new)),
    ("properties", countNew (properties old) (properties new))]
  return WireValue.mkObj ([("+", counts before after), ("-", counts after before)].flatMap
    fun (sign, entries) => entries.map fun (name, n) => (sign ++ name, toWire n))

def scenarioRows (graph : Graph) (cols : List String) (rows : List Row) :
    List (String × WireValue) :=
  let rows := if cols.isEmpty then [] else rows
  [("columns", toWire cols), ("rows", toWire (rows.map fun row =>
    cols.map fun col => Wire.render graph (lookupProp row col)))]

def runtimeFailure (msg : String) : WireValue :=
  let codes := ["MergeReadOwnWrites", "DeleteConnectedNode", "DeletedEntityAccess", "InvalidPropertyType"]
  let code := if codes.contains msg then some msg
    else if msg.startsWith "cannot index MAP by " then some "MapElementAccessByNonString"
    else if msg.startsWith "cannot index " || msg.startsWith "unknown function range/" ||
        msg.startsWith "LIMIT must be an integer" || msg.startsWith "SKIP must be an integer" then
      some "InvalidArgumentType"
    else if msg == "range: step must not be zero" || msg == "percentile must be in [0, 1]" then
      some "NumberOutOfRange"
    else if msg == "LIMIT must be non-negative" || msg == "SKIP must be non-negative" then
      some "NegativeIntegerArgument"
    else if ["toboolean", "tofloat", "tointeger", "tostring", "type", "labels"].any
        (fun name => msg.startsWith ("unknown function " ++ name ++ "/")) then
      some "InvalidArgumentValue"
    else none
  WireValue.mkObj (("runtime_error", toWire msg) ::
    code.toList.map (fun code => ("runtime_error_code", toWire code)))

/-- One TCK scenario: setup queries, then the query, all as AST JSON. -/
def specRun (j : WireValue) : Except String WireValue := do
  let ps ← (match Wire.opt j "procedures" with
    | some a => do (← a.getArr?).toList.mapM Wire.tableProc
    | none => pure [])
  let params ← Wire.params ((Wire.opt j "params").getD .null)
  let procs := tableProcs params ps
  let seed ← ((Wire.opt j "seed").getD (toWire (0 : Nat))).getNat?
  let setup ← (match Wire.opt j "setup" with
    | some a => do (← a.getArr?).toList.mapM Wire.query
    | none => pure [])
  let G ← setupGraph params procs setup
  let q ← Wire.query (← Wire.field j "query")
  let sigs : ProcSigs := fun n => (ps.find? (·.name.toLower == n)).map fun p => (p.inputs, p.inputTypes, p.outputs)
  match checkWithParams sigs (params.map (·.1)) q with
  | .error code => pure (WireValue.mkObj [("compile_error", code)])
  | .ok cols => do
    let observe := ((Wire.opt j "observe_writes").bind (·.getBool?.toOption)).getD false
    let env := ⟨G, params, procs⟩
    match (execQuery (m := RandomEval) env (Snapshot.start G) q (mkStdGen seed)).map Prod.fst with
    | .error msg => pure (runtimeFailure msg)
    | .ok (state, rows) => do
      let graph := state.graph
      if !observe then return WireValue.mkObj (scenarioRows graph cols rows)
      let controlQueries ← ((Wire.arr j "controls").toOption.getD #[]).mapM Wire.query
      let controls ← controlQueries.mapM fun control => do
        let cols ← checkWithParams sigs (params.map (·.1)) control
        let rows ← runWithRandom { env with G := graph } (mkStdGen seed) control
        pure (WireValue.mkObj (scenarioRows graph cols rows))
      return WireValue.mkObj (scenarioRows graph cols rows ++ [
        ("effects", graphDelta G graph), ("controls", .arr controls)])

end CypherLean.Cypher
