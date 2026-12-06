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

def dropEdgeProp (g : Graph) (ei : Nat) (k : String) : Graph :=
  { g with edges := g.edges.modify ei (fun e =>
      { e with props := e.props.filter (·.1 != k) }) }

def setMetaProp (g : Graph) (vi pi : Nat) (k : String) (v : Value) : Graph :=
  { g with vertices := g.vertices.modify vi fun vtx =>
      { vtx with props := vtx.props.modify pi fun p =>
          { p with meta := (p.meta.filter (·.1 != k)).push (k, v) } } }

def dropMetaProp (g : Graph) (vi pi : Nat) (k : String) : Graph :=
  { g with vertices := g.vertices.modify vi fun vtx =>
      { vtx with props := vtx.props.modify pi fun p =>
          { p with meta := p.meta.filter (·.1 != k) } } }

/-- Rebuild all indices and adjacency lists from dense vertex/edge arrays. -/
def rebuild (vs : Array VertexRec) (es : Array EdgeRec) (nextId : Int) : Graph := Id.run do
  let mut verts := vs.map fun v => { v with outE := #[], inE := #[] }
  let mut vIdx : Std.HashMap String Nat := {}
  let mut vpIdx : Std.HashMap String (Nat × Nat) := {}
  for vi in [0:verts.size] do
    let v := verts[vi]!
    vIdx := vIdx.insert (idKey v.id) vi
    for pi in [0:v.props.size] do
      vpIdx := vpIdx.insert (idKey (v.props[pi]!).id) (vi, pi)
  let mut eIdx : Std.HashMap String Nat := {}
  for ei in [0:es.size] do
    let e := es[ei]!
    eIdx := eIdx.insert (idKey e.id) ei
    verts := verts.modify e.outV fun v => { v with outE := v.outE.push ei }
    verts := verts.modify e.inV fun v => { v with inE := v.inE.push ei }
  return { vertices := verts, edges := es, vIndex := vIdx, eIndex := eIdx, vpIndex := vpIdx, nextId }

/-- Drop vertex at index `vi` and all incident edges. -/
def dropVertex (g : Graph) (vi : Nat) : Graph := Id.run do
  if vi ≥ g.vertices.size then return g
  let mut vs : Array VertexRec := #[]
  for i in [0:g.vertices.size] do
    if i != vi then vs := vs.push g.vertices[i]!
  let remap (idx : Nat) : Nat := if idx > vi then idx - 1 else idx
  let mut es : Array EdgeRec := #[]
  for e in g.edges do
    if e.outV != vi && e.inV != vi then
      es := es.push { e with outV := remap e.outV, inV := remap e.inV }
  return rebuild vs es g.nextId

/-- Drop edge at index `ei`. -/
def dropEdge (g : Graph) (ei : Nat) : Graph := Id.run do
  if ei ≥ g.edges.size then return g
  let mut es : Array EdgeRec := #[]
  for i in [0:g.edges.size] do
    if i != ei then es := es.push g.edges[i]!
  return rebuild g.vertices es g.nextId

/-- Drop vertex property `pi` on vertex `vi`. -/
def dropVProp (g : Graph) (vi pi : Nat) : Graph := Id.run do
  if vi ≥ g.vertices.size then return g
  let v := g.vertices[vi]!
  if pi ≥ v.props.size then return g
  let mut ps : Array VProp := #[]
  for i in [0:v.props.size] do
    if i != pi then ps := ps.push v.props[i]!
  let vs := g.vertices.set! vi { v with props := ps }
  return rebuild vs g.edges g.nextId

end Graph

end CypherLean.Gremlin
