import CypherLean.Optimize.InnerJoin
import CypherLean.Cypher.Run
import CypherLean.Elaborate.Frontend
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

/-- Validate and elaborate the same AST wire format used by the CLI and spec runner. -/
def elaborateCypher (m : Mapping) (ast : WireValue) (procedures : List Cypher.TableProc := [])
    (params : List (String × Cypher.Value) := []) (checkAst : Option WireValue := none) :
    Except String GraphIR.Plan := do
  let q ← Cypher.Wire.query (checkFunctions m (checkAst.getD ast))
  let signatures : Cypher.ProcSigs := fun name =>
    (procedures.find? (·.name.toLower == name)).map fun p => (p.inputs, p.inputTypes, p.outputs)
  let _ ← Cypher.checkWithParams signatures (params.map Prod.fst) q
  Elaborate.elaborateFrontend ast procedures params

def compileCypherResponse (value : WireValue) : Except String WireValue := do
  let ast ← Cypher.Wire.field value "query"
  let m : Mapping ← fromWire? (← Cypher.Wire.field value "mapping")
  let plan ← elaborateCypher m ast
  compileResponse ⟨plan, m⟩

end CypherLean
