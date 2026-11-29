import CypherLean.Compile
import CypherLean.Optimize.InnerJoin
import CypherLean.Cypher.Run
import CypherLean.Proof.EndToEnd
open Lean CypherLean

namespace CypherLean

def compileResponse (req : Request) : Except String Json := do
  let q ← compileOptimized req
  pure (Json.mkObj [("query", q.jsonWithJoins ⟨Sql.planJoinPredicates, some req.mapping⟩ [])])

def compileCypherResponse (json : Json) : Except String Json := do
  let q ← Cypher.Wire.query (← Cypher.Wire.field json "query")
  let m : Mapping ← fromJson? (← Cypher.Wire.field json "mapping")
  let _ ← Cypher.check (fun _ => none) q
  let sql ← compileCypher m q
  pure (Json.mkObj [("query", sql.jsonWithJoins ⟨Sql.planJoinPredicates, some m⟩ [])])

end CypherLean

/-- C ABI entry point: a JSON `Request` in, `{"query": …}` or `{"error": …}` out. -/
@[export orchid_lean_compile]
def compileJson (input : String) : String := Id.run do
  let result := do
    let json ← Json.parse input
    compileResponse (← decode json)
  match result with
  | .ok value => return value.compress
  | .error msg => return (Json.mkObj [("error", toJson msg)]).compress

/-- C ABI entry point for the full verified Cypher AST → Graph IR → SQL IR → Optimized SQL IR pipeline. -/
@[export orchid_lean_compile_cypher]
def compileCypherJson (input : String) : String := Id.run do
  let result := do
    let json ← Json.parse input
    compileCypherResponse json
  match result with
  | .ok value => return value.compress
  | .error msg => return (Json.mkObj [("error", toJson msg)]).compress
