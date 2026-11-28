import CypherLean.Cypher.Json
import CypherLean.Cypher.Check

/-!
# Running the specification on conformance scenarios

`CREATE` here only builds fixtures for the TCK: it is not part of the
specification and no theorem mentions it. Reading clauses use the
specification's `evalClause` unchanged.
-/

namespace CypherLean.Cypher

open Lean Value

/-- The next unused id, shared by nodes and relationships. -/
def Graph.freshId (G : Graph) : Nat :=
  (G.nodes.map (·.id) ++ G.rels.map (·.id)).foldl max 0 + 1

def propMap (E : Env) (r : Row) : Option Expr → Result (List (String × Value))
  | none => .ok []
  | some e => do
    match ← evalE E none r e with
    | .map es => pure (es.filter (!·.2.isNull))
    | .null => pure []
    | v => throw s!"properties must be a map, got {v.typeName}"

/-- Create (or reuse, when bound) the node of a node pattern. -/
def createNode (params : List (String × Value)) (procs : Procs) (G : Graph) (r : Row) :
    NodePat → Result (Graph × Row × Nat)
  | .mk v ls pm =>
    match v.bind (r.lookup ·) with
    | some (.node i) => .ok (G, r, i)
    | some w => .error s!"cannot create a node from {w.typeName}"
    | none => do
      let ps ← propMap ⟨G, params, procs⟩ r pm
      let i := G.freshId
      let G' := { G with nodes := G.nodes ++ [⟨i, ls.eraseDups, ps⟩] }
      pure (G', (match v with | some x => r.bindV x (.node i) | none => r), i)

def createElem (params : List (String × Value)) (procs : Procs) (G : Graph) (r : Row)
    (pe : PatternElem) : Result (Graph × Row × Nat × List (Nat × Nat)) :=
  match pe with
  | .mk start chain => do
    let (G, r, s) ← createNode params procs G r start
    chain.foldlM (fun (acc : Graph × Row × Nat × List (Nat × Nat)) (rp, np) => do
      let (G, r, cur, st) := acc
      let (G, r, nxt) ← createNode params procs G r np
      match rp with
      | .mk v types _ dir pm =>
        let ty ← match types with
          | [t] => pure t
          | _ => throw "CREATE needs exactly one relationship type"
        let ps ← propMap ⟨G, params, procs⟩ r pm
        let i := G.freshId
        let (src, dst) ← match dir with
          | .right => pure (cur, nxt)
          | .left => pure (nxt, cur)
          | .both => throw "CREATE needs a directed relationship"
        let G := { G with rels := G.rels ++ [⟨i, ty, src, dst, ps⟩] }
        let r := match v with | some x => r.bindV x (.rel i) | none => r
        pure (G, r, nxt, st ++ [(i, nxt)])) (G, r, s, [])

def createRow (params : List (String × Value)) (procs : Procs) (G : Graph) (r : Row)
    (parts : List PatternPart) : Result (Graph × Row) :=
  parts.foldlM (fun (acc : Graph × Row) part => do
    match part with
    | .mk pv pe =>
      let (G, r, s, st) ← createElem params procs acc.1 acc.2 pe
      pure (G, match pv with | some p => r.bindV p (.path s st) | none => r)) (G, r)

/-- Run a query that may contain `CREATE`; returns the new graph and the rows. -/
def exec (params : List (String × Value)) (procs : Procs) (G : Graph) (q : Query) :
    Result (Graph × List Row) :=
  match q with
  | .mk first [] => do
    first.foldlM (fun (acc : Graph × List Row) c => do
      let (G, t) := acc
      match c with
      | .create parts =>
        t.foldlM (fun (acc : Graph × List Row) r => do
          let (G', r') ← createRow params procs acc.1 r parts
          pure (G', acc.2 ++ [r'])) (G, [])
      | .delete exprs =>
        let G' ← t.foldlM (fun G r =>
          exprs.foldlM (fun G e => do
            match ← evalE ⟨G, params, procs⟩ none r e with
            | .rel i => pure { G with rels := G.rels.filter (·.id != i) }
            | .node i => pure { G with nodes := G.nodes.filter (·.id != i) }
            | .null => pure G
            | _ => pure G) G) G
        pure (G', t)
      | c => do pure (G, ← evalClause ⟨G, params, procs⟩ t c)) (G, [[]])
  | q => do pure (G, ← run ⟨G, params, procs⟩ q)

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

def params (j : Json) : Except String (List (String × Value)) :=
  match j with
  | .obj kvs => (kvs.fold (fun acc k v => acc ++ [(k, v)]) ([] : List (String × Json))).mapM
      fun (k, v) => do pure (k, ← value v)
  | .null => pure []
  | _ => throw "parameters must be an object"

def tableProc (j : Json) : Except String TableProc := do
  let inTypes ← match Wire.opt j "input_types" with
    | some a => (← a.getArr?).toList.mapM (·.getStr?)
    | none => pure []
  pure ⟨← str j "name", ← strs j "inputs", inTypes, ← strs j "outputs",
    ← (← arr j "rows").toList.mapM fun r => do (← r.getArr?).toList.mapM value⟩

end Wire

/-- One TCK scenario: setup queries, then the query, all as AST JSON. -/
def specRun (j : Json) : Except String Json := do
  let ps ← (match Wire.opt j "procedures" with
    | some a => do (← a.getArr?).toList.mapM Wire.tableProc
    | none => pure [])
  let params ← Wire.params ((Wire.opt j "params").getD .null)
  let procs := tableProcs params ps
  let setup ← (match Wire.opt j "setup" with
    | some a => do (← a.getArr?).toList.mapM Wire.query
    | none => pure [])
  let G ← setup.foldlM (fun G q => do pure (← exec params procs G q).1) (⟨[], []⟩ : Graph)
  let q ← Wire.query (← Wire.field j "query")
  let sigs : ProcSigs := fun n => (ps.find? (·.name.toLower == n)).map fun p => (p.inputs, p.inputTypes, p.outputs)
  match checkWithParams sigs (params.map (·.1)) q with
  | .error code => pure (Json.mkObj [("compile_error", code)])
  | .ok cols =>
  match exec params procs G q with
  | .error msg => pure (Json.mkObj [("runtime_error", msg)])
  | .ok (G', rows) =>
    -- A query without RETURN (a standalone void CALL) has no result rows.
    let rows := if cols.isEmpty then [] else rows
    pure (Json.mkObj [
      ("columns", toJson cols),
      ("rows", .arr (rows.map fun r =>
        Json.arr (cols.map fun c => Wire.render G' ((r.lookup c).getD .null)).toArray).toArray)])

end CypherLean.Cypher

open Lean in
/-- C ABI: a scenario in, `{"columns", "rows"}`, `{"runtime_error"}` or `{"error"}` out. -/
@[export orchid_lean_spec]
def specJson (input : String) : String :=
  match (do CypherLean.Cypher.specRun (← Json.parse input)) with
  | .ok v => v.compress
  | .error msg => (Json.mkObj [("error", toJson msg)]).compress
