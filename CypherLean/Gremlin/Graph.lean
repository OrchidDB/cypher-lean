import Std.Data.HashMap
import CypherLean.Gremlin.Value

/-!
# In-memory property graph

A TinkerGraph-like store: vertices with (multi-, meta-) properties, directed
labelled edges with properties. Adjacency lists keep the order the graph was
loaded in, which mirrors TinkerGraph's iteration order in the GraphSON files.
Element ids are arbitrary values; numeric ids are looked up by integral value
(TinkerGraph's id managers coerce `1`, `1L` and `"1"` alike for numeric ids).
-/

namespace CypherLean.Gremlin

structure VProp where
  id : Value
  key : String
  value : Value
  meta : Array (String × Value) := #[]
  deriving Inhabited

structure VertexRec where
  id : Value
  label : String
  props : Array VProp := #[]
  outE : Array Nat := #[]
  inE : Array Nat := #[]
  deriving Inhabited

structure EdgeRec where
  id : Value
  label : String
  outV : Nat
  inV : Nat
  props : Array (String × Value) := #[]
  deriving Inhabited

structure Graph where
  vertices : Array VertexRec := #[]
  edges : Array EdgeRec := #[]
  vIndex : Std.HashMap String Nat := {}
  eIndex : Std.HashMap String Nat := {}
  /-- vertex-property id → (vertex index, property index) -/
  vpIndex : Std.HashMap String (Nat × Nat) := {}
  nextId : Int := 0
  deriving Inhabited

/-- Lookup key of an element id. -/
def idKey : Value → String
  | .num (.int _ v) => s!"n:{v}"
  | .num n => s!"n:{n.toJavaString}"
  | .str s => match s.toInt? with
    | some v => s!"n:{v}"
    | none => s!"s:{s}"
  | v => s!"x:{v.javaString}"

namespace Graph

def vertexIdx? (g : Graph) (id : Value) : Option Nat := g.vIndex.get? (idKey id)
def edgeIdx? (g : Graph) (id : Value) : Option Nat := g.eIndex.get? (idKey id)

def vertex? (g : Graph) (id : Value) : Option VertexRec := (g.vertexIdx? id).map (g.vertices[·]!)
def edge? (g : Graph) (id : Value) : Option EdgeRec := (g.edgeIdx? id).map (g.edges[·]!)

def vprop? (g : Graph) (id : Value) : Option VProp :=
  (g.vpIndex.get? (idKey id)).bind fun (vi, pi) => g.vertices[vi]? >>= (·.props[pi]?)

def bumpId (g : Graph) (id : Value) : Graph :=
  match id with
  | .num (.int _ v) => if v ≥ g.nextId then { g with nextId := v + 1 } else g
  | _ => g

def freshId (g : Graph) : Value × Graph :=
  (.num (.int .long g.nextId), { g with nextId := g.nextId + 1 })

def addVertex (g : Graph) (id : Value) (label : String) : Except String Graph := do
  if (g.vertexIdx? id).isSome then throw s!"Vertex with id already exists: {id.javaString}"
  let i := g.vertices.size
  let g := g.bumpId id
  return { g with vertices := g.vertices.push { id, label }, vIndex := g.vIndex.insert (idKey id) i }

def addEdge (g : Graph) (id : Value) (label : String) (outV inV : Nat) : Except String Graph := do
  if (g.edgeIdx? id).isSome then throw s!"Edge with id already exists: {id.javaString}"
  let i := g.edges.size
  let g := g.bumpId id
  let vs := g.vertices.modify outV (fun v => { v with outE := v.outE.push i })
  let vs := vs.modify inV (fun v => { v with inE := v.inE.push i })
  return { g with edges := g.edges.push { id, label, outV, inV }, vertices := vs,
                  eIndex := g.eIndex.insert (idKey id) i }

/-- Add a vertex property (cardinality list: always appends). -/
def addVProp (g : Graph) (vi : Nat) (p : VProp) : Graph :=
  let pi := (g.vertices[vi]!).props.size
  let g := g.bumpId p.id
  { g with vertices := g.vertices.modify vi (fun v => { v with props := v.props.push p }),
           vpIndex := g.vpIndex.insert (idKey p.id) (vi, pi) }

/-- Replace all properties of a key (cardinality single). -/
def setVProp (g : Graph) (vi : Nat) (p : VProp) : Graph :=
  let v := g.vertices[vi]!
  let kept := v.props.filter (·.key != p.key)
  let g := { g with vertices := g.vertices.set! vi { v with props := kept } }
  -- rebuild the property index of this vertex
  let idx := (kept.zipIdx).foldl (fun m (q, i) => m.insert (idKey q.id) (vi, i)) g.vpIndex
  addVProp { g with vpIndex := idx } vi p

def setEdgeProp (g : Graph) (ei : Nat) (k : String) (v : Value) : Graph :=
  { g with edges := g.edges.modify ei (fun e =>
      { e with props := (e.props.filter (·.1 != k)).push (k, v) }) }

end Graph

end CypherLean.Gremlin
