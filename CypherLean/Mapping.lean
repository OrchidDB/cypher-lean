import CypherLean.Basic

/-!
# Table-backed graph mappings and the property graph they denote

`graphOf` is the meaning of a mapping: each row of a node table is a node
whose identity is its label and key tuple; each row of an edge table is an
edge, identified by its relationship type and id tuple, between the node
identities named by its endpoint key columns.

`ValidDb` is the data precondition of the correctness theorem: node key
columns and edge id columns are non-NULL and unique in their tables, as a
primary key guarantees.
-/

namespace CypherLean

structure Column where
  name : String
  type : Ty
  nullable : Bool
  deriving Lean.FromJson, Lean.ToJson, Repr

structure Table where
  name : String
  columns : List Column
  deriving Lean.FromJson, Lean.ToJson, Repr

structure NodeMapping where
  label : String
  table : String
  key : List String
  properties : List (String × String)
  deriving Lean.FromJson, Repr, DecidableEq

structure EdgeMapping where
  relationship : String
  table : String
  sourceLabel : String
  targetLabel : String
  sourceKey : List String
  targetKey : List String
  id : List String
  properties : List (String × String)
  deriving Lean.FromJson, Repr, DecidableEq

inductive Side where
  | source | target
  deriving Lean.FromJson, Repr, DecidableEq

/-- Expressions of computed relationships, over the two endpoint rows. -/
inductive PExpr where
  | col (side : Side) (column : String)
  | lit (value : GraphIR.Lit)
  | cmp (op : CmpOp) (a b : PExpr)
  | arith (op : ArithOp) (a b : PExpr)
  | abs (a : PExpr)
  | and (a b : PExpr)
  | or (a b : PExpr)
  | not (a : PExpr)
  deriving Lean.FromJson, Repr, DecidableEq

/-- A relationship defined by a predicate between its endpoints rather than
by a table. With `orderBy`/`limit`, each source keeps only its first
`limit` targets in that order (ascending keys, NULLs last). -/
structure ComputedEdge where
  relationship : String
  sourceLabel : String
  targetLabel : String
  predicate : PExpr
  properties : List (String × PExpr)
  orderBy : List (PExpr × GraphIR.SortDir)
  limit : Option Nat
  deriving Lean.FromJson, Repr, DecidableEq

structure Mapping where
  nodes : List NodeMapping
  edges : List EdgeMapping
  computed : List ComputedEdge
  tables : List Table
  deriving Lean.FromJson, Repr

/-- A physical row: a nullable cell per column name. -/
abbrev Row (α : Type) := String → Option α
abbrev Tables (α : Type) := String → List (Row α)

structure GNode (α : Type) where
  label : String
  key : List (Option α)
  props : List (String × Option α)
  deriving DecidableEq

structure GEdge (α : Type) where
  type : String
  id : List (Option α)
  srcLabel : String
  dstLabel : String
  src : List (Option α)
  dst : List (Option α)
  props : List (String × Option α)
  deriving DecidableEq

structure PGraph (α : Type) where
  nodes : List (GNode α)
  edges : List (GEdge α)

/-- A missing property reads as NULL (`PropertyMissing::NullOnMissing`). -/
def lookupProp (props : List (String × Option α)) (name : String) : Option α :=
  match props.find? (·.1 == name) with
  | some p => p.2
  | none => none

def nodeOf (nm : NodeMapping) (row : Row α) : GNode α :=
  ⟨nm.label, nm.key.map row, nm.properties.map fun p => (p.1, row p.2)⟩

def edgeOf (em : EdgeMapping) (row : Row α) : GEdge α :=
  ⟨em.relationship, em.id.map row, em.sourceLabel, em.targetLabel, em.sourceKey.map row,
    em.targetKey.map row, em.properties.map fun p => (p.1, row p.2)⟩

section
variable [Scalar α] [DecidableEq α]

def evalP (s t : Row α) : PExpr → Option α
  | .col .source c => s c
  | .col .target c => t c
  | .lit l => Scalar.ofLit l
  | .cmp op a b => cmpCell op (evalP s t a) (evalP s t b)
  | .arith op a b => arithCell op (evalP s t a) (evalP s t b)
  | .abs a => (evalP s t a).bind Scalar.abs
  | .and a b => andCell (evalP s t a) (evalP s t b)
  | .or a b => orCell (evalP s t a) (evalP s t b)
  | .not a => notCell (evalP s t a)

/-- The targets a computed relationship keeps for one source row. -/
def rankTargets (ce : ComputedEdge) (s : Row α) (ts : List (Row α)) : List (Row α) :=
  let ts := ts.filter fun t => isTrue (evalP s t ce.predicate)
  let ts := if ce.orderBy.isEmpty then ts else
    sortBy (fun x y => cmpKeys (ce.orderBy.map fun k => (k.2, .last))
      (ce.orderBy.map fun k => evalP s x k.1) (ce.orderBy.map fun k => evalP s y k.1) == .lt) ts
  match ce.limit with
  | some n => ts.take n
  | none => ts

theorem mem_rankTargets {ce : ComputedEdge} {s t : Row α} {ts : List (Row α)} (h : t ∈ rankTargets ce s ts) :
    t ∈ ts ∧ isTrue (evalP s t ce.predicate) = true := by
  unfold rankTargets at h
  simp only at h
  have h1 : ∀ ts2 : List (Row α), t ∈ (match ce.limit with
      | some n => ts2.take n
      | none => ts2) → t ∈ ts2 := by
    intro ts2 h; split at h
    · exact List.mem_of_mem_take h
    · exact h
  have h2 := h1 _ h
  have h3 : t ∈ ts.filter fun t => isTrue (evalP s t ce.predicate) := by
    split at h2
    · exact h2
    · exact mem_sortBy.mp h2
  simpa using h3

def computedEdgeOf (ce : ComputedEdge) (ns nt : NodeMapping) (s t : Row α) : GEdge α :=
  ⟨ce.relationship, ns.key.map s ++ nt.key.map t, ce.sourceLabel, ce.targetLabel, ns.key.map s,
    nt.key.map t, ce.properties.map fun p => (p.1, evalP s t p.2)⟩

def computedEdges (m : Mapping) (db : Tables α) (ce : ComputedEdge) : List (GEdge α) :=
  (m.nodes.filter (·.label == ce.sourceLabel)).flatMap fun ns => (db ns.table).flatMap fun s =>
    (m.nodes.filter (·.label == ce.targetLabel)).flatMap fun nt =>
      (rankTargets ce s (db nt.table)).map (computedEdgeOf ce ns nt s)

def graphOf (m : Mapping) (db : Tables α) : PGraph α :=
  ⟨m.nodes.flatMap fun nm => (db nm.table).map (nodeOf nm),
   (m.edges.flatMap fun em => (db em.table).map (edgeOf em)) ++ m.computed.flatMap (computedEdges m db)⟩

end

/-- Identity comparison: equal arity and every component non-NULL and equal. -/
def keyEq [DecidableEq α] (a b : List (Option α)) : Bool :=
  a.length == b.length && (a.zip b).all fun p => match p with
    | (some x, some y) => decide (x = y)
    | _ => false

/-- Primary-key discipline for the mapped tables. -/
def ValidDb (m : Mapping) (db : Tables α) : Prop :=
  (∀ nm ∈ m.nodes, (∀ row ∈ db nm.table, ∀ c ∈ nm.key, (row c).isSome) ∧
    (db nm.table).Pairwise fun r s => nm.key.map r ≠ nm.key.map s) ∧
  (∀ em ∈ m.edges, (∀ row ∈ db em.table, ∀ c ∈ em.id, (row c).isSome) ∧
    (db em.table).Pairwise fun r s => em.id.map r ≠ em.id.map s)

end CypherLean
