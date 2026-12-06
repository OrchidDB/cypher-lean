import CypherLean.Optimize.InnerJoin
import CypherLean.Cypher.Run
import CypherLean.Elaborate.Frontend
import CypherLean.Elaborate.Gremlin
import CypherLean.Elaborate.Sparql
import CypherLean.Proof.EndToEnd

namespace CypherLean

open Lean

def compileResponse (req : Request) : Except String WireValue := do
  let q ← compileOptimized req
  pure (WireValue.mkObj [("query", q.wireWithJoins ⟨Sql.planJoinPredicates, some req.mapping⟩ [])])

private partial def checkFunctions (m : Mapping) (ast : WireValue) : WireValue :=
  match ast with
  | .arr xs => .arr (xs.map (checkFunctions m))
  | .obj fs =>
    let checked := (WireValue.foldFields fs) (fun acc k v => acc.setObjVal! k (checkFunctions m v)) (WireValue.mkObj [])
    if (Cypher.Wire.str ast "k").toOption == some "fn" then
      let name := (Cypher.Wire.str ast "name").toOption.getD ""
      if m.functions.any (fun f => f.name.toLower == name.toLower) then
        checked.setObjVal! "name" "coalesce"
      else checked
    else checked
  | _ => ast

private def checkFrontendAst (m : Mapping) (ast : WireValue)
    (procedures : List Cypher.TableProc) (params : List (String × Cypher.Value)) :
    Except String Unit := do
  let q ← Cypher.Wire.query (checkFunctions m ast)
  let signatures : Cypher.ProcSigs := fun name =>
    (procedures.find? (·.name.toLower == name)).map fun p => (p.inputs, p.inputTypes, p.outputs)
  let _ ← Cypher.checkWithParams signatures (params.map Prod.fst) q
  pure ()

/-- Validate and elaborate the same AST wire format used by the CLI and spec runner. -/
def elaborateCypher (m : Mapping) (ast : WireValue) (procedures : List Cypher.TableProc := [])
    (params : List (String × Cypher.Value) := []) (checkAst : Option WireValue := none) :
    Except String GraphIR.Plan := do
  checkFrontendAst m (checkAst.getD ast) procedures params
  Elaborate.elaborateFrontend ast procedures params

/-- A successful CLI frontend elaboration in the shared fragment is exactly
the core elaboration of the prepared query. -/
theorem elaborateCypher_core {m : Mapping} {ast : WireValue} {procedures : List Cypher.TableProc}
    {params : List (String × Cypher.Value)} {checkAst : Option WireValue}
    {query : Cypher.Query} {plan : GraphIR.Plan}
    (hcore : Elaborate.frontendCoreAst ast procedures params = .ok (some query))
    (h : elaborateCypher m ast procedures params checkAst = .ok plan) :
    Elaborate.elaborate query = .ok plan := by
  simp only [elaborateCypher, bind_ok] at h
  obtain ⟨_, _, h⟩ := h
  rwa [Elaborate.elaborateFrontend_eq_elaborate hcore] at h

/-- Compose checked frontend elaboration with the compiler used by the CLI. -/
theorem frontend_end_to_end
    {m : Mapping} {ast : WireValue} {procedures : List Cypher.TableProc}
    {params : List (String × Cypher.Value)} {checkAst : Option WireValue}
    {query : Cypher.Query} {plan : GraphIR.Plan} {sql : Sql.Query}
    (db : Tables Elaborate.CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (procs : Cypher.Procs)
    (hcore : Elaborate.frontendCoreAst ast procedures params = .ok (some query))
    (helab : elaborateCypher m ast procedures params checkAst = .ok plan)
    (hcomp : compileOptimized ⟨plan, m⟩ = .ok sql)
    (hcorrect : Elaborate.elaborate query = .ok plan →
      ElaborationResultRel (graphOf m db)
        (Cypher.run ⟨Elaborate.embedGraph (graphOf m db), params, procs⟩ query)
        (run (graphOf m db) plan)) :
    Sql.ResultContract m sql ∧ plan.root.resultNames = some sql.outputNames ∧
      ElaborationResultRel (graphOf m db)
        (Cypher.run ⟨Elaborate.embedGraph (graphOf m db), params, procs⟩ query)
        (some ((Sql.evalQuery db sql).map outS)) := by
  obtain ⟨contract, names, hrun⟩ := compileOptimized_verified hcomp
  exact ⟨contract, names, hrun db hv href hnn ▸ hcorrect (elaborateCypher_core hcore helab)⟩

def compileCypherResponse (value : WireValue) : Except String WireValue := do
  let ast ← Cypher.Wire.field value "query"
  let m : Mapping ← fromWire? (← Cypher.Wire.field value "mapping")
  let plan ← elaborateCypher m ast
  compileResponse ⟨plan, m⟩

/-- Compile a Gremlin read or write traversal through the certified SQL optimizer. -/
def compileGremlin (m : Mapping) (choice : Sql.PlanChoice := {}) (source : String) :
    Except String Sql.Statement :=
  Elaborate.Gremlin.compileGremlinText m choice source

/-- Compile a SPARQL 1.1 query or update request through the certified SQL optimizer. -/
def compileSparql (m : Mapping) (choice : Sql.PlanChoice := {}) (source : String)
    (base : String := "") : Except String Sql.Statement :=
  Elaborate.Sparql.compileSparqlText m choice source base

end CypherLean
