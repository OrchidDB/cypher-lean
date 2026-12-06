import CypherLean.Gremlin.Parser
import CypherLean.Gremlin.Semantics

open CypherLean

def main : IO Unit := do
  let require (cond : Bool) (msg : String) : IO Unit :=
    if !cond then throw (IO.userError msg) else pure ()
  let runG (g : Gremlin.Graph) (src : String) (writable : Bool := true) :
      Except String (Array Gremlin.Value × Gremlin.Graph) := do
    let t ← Gremlin.Parser.parse src
    let (rs, st) ← (Gremlin.evalTraversal t).run { graph := g, writable }
    pure (rs, st.graph)
  let (_, g1) ← IO.ofExcept (runG {} "g.addV('person').property('name', 'marko').as('a').addV('person').property('name', 'josh').addE('knows').from('a')")
  require (g1.vertices.size == 2 && g1.edges.size == 1)
    s!"expected 2 vertices and 1 edge after Gremlin addV/addE, got {g1.vertices.size}v/{g1.edges.size}e"
  let (_, g2) ← IO.ofExcept (runG g1 "g.mergeV([(T.label): 'person', name: 'marko']).option(Merge.onMatch, [age: 29])")
  require (g2.vertices.size == 2)
    s!"expected mergeV to match existing marko vertex without duplicating, got {g2.vertices.size}"
  let (_, g3) ← IO.ofExcept (runG g2 "g.V().has('name', 'josh').drop()")
  require (g3.vertices.size == 1 && g3.edges.size == 0)
    s!"expected drop() to remove vertex and incident edge, got {g3.vertices.size}v/{g3.edges.size}e"
  match runG g3 "g.withStrategies(ReadOnlyStrategy).addV('person')" true with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "expected ReadOnlyStrategy to reject addV")
  IO.println "gremlin-tests passed"
