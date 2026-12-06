import CypherLean.Sparql.Term

/-!
# SPARQL 1.1 query syntax

The abstract syntax produced by the parser. Prefixed names and relative IRIs
are already resolved; blank nodes in query patterns are already replaced by
hidden variables (named `_:label`), which `SELECT *` never projects.
-/

namespace CypherLean.Sparql

/-- A position in a triple pattern: a variable or an RDF term. -/
inductive PTerm where
  | var (name : String)
  | term (t : Term)
  deriving BEq, Inhabited, Repr

def PTerm.vars : PTerm → List String | .var v => [v] | .term _ => []

inductive Path where
  | iri (i : String)
  | inv (p : Path)
  | seq (a b : Path)
  | alt (a b : Path)
  | zeroOrMore (p : Path)
  | oneOrMore (p : Path)
  | zeroOrOne (p : Path)
  /-- Negated property set: forward IRIs, inverse IRIs. -/
  | nps (fwd : List String) (bwd : List String)
  deriving BEq, Inhabited, Repr

inductive Predicate where
  | var (name : String)
  | path (p : Path)
  deriving BEq, Inhabited, Repr

structure TriplePath where
  s : PTerm
  p : Predicate
  o : PTerm
  deriving BEq, Inhabited, Repr

inductive CmpOp where | eq | ne | lt | gt | le | ge
  deriving BEq, Inhabited, Repr
inductive ArithOp where | add | sub | mul | div
  deriving BEq, Inhabited, Repr

mutual
inductive Expr where
  | var (name : String)
  | term (t : Term)
  | or (a b : Expr)
  | and (a b : Expr)
  | not (a : Expr)
  | cmp (op : CmpOp) (a b : Expr)
  | arith (op : ArithOp) (a b : Expr)
  | neg (a : Expr)
  | plus (a : Expr)
  | inList (e : Expr) (list : List Expr) (negated : Bool)
  /-- Built-in call, by upper-case name. -/
  | call (name : String) (args : List Expr)
  /-- IRI function call: casts and extension functions. -/
  | fn (iri : String) (args : List Expr)
  | exists (p : Pattern) (negated : Bool)
  /-- Aggregate: name, DISTINCT, argument (`none` for `COUNT(*)`), separator. -/
  | agg (name : String) (distinct : Bool) (arg : Option Expr) (sep : Option String)
  deriving Inhabited, Repr

inductive Elem where
  | triples (ts : List TriplePath)
  | filter (e : Expr)
  | optional (p : Pattern)
  | minus (p : Pattern)
  | union (ps : List Pattern)
  | graph (g : PTerm) (p : Pattern)
  | service (endpoint : PTerm) (silent : Bool) (p : Pattern)
  | bind (e : Expr) (v : String)
  | values (vars : List String) (rows : List (List (Option Term)))
  | group (p : Pattern)
  deriving Inhabited, Repr

inductive Pattern where
  | group (elems : List Elem)
  | sub (q : Query)
  deriving Inhabited, Repr

inductive Projection where
  | star
  | items (xs : List (String × Option Expr))
  deriving Inhabited, Repr

inductive Form where
  | select (proj : Projection) (distinct reduced : Bool)
  | ask
  | construct (template : List (PTerm × PTerm × PTerm))
  | describe (targets : List PTerm) (star : Bool)
  deriving Inhabited, Repr

structure Query where
  form : Form
  base : String := ""
  fromGraphs : List String := []
  fromNamed : List String := []
  where_ : Pattern
  groupBy : List (Expr × Option String) := []
  having : List Expr := []
  orderBy : List (Bool × Expr) := []
  limit : Option Nat := none
  offset : Option Nat := none
  values : Option (List String × List (List (Option Term))) := none
  deriving Inhabited, Repr
end

/-! ## SPARQL 1.1 Update syntax -/

inductive GraphRef where
  | default
  | named
  | all
  | graph (iri : String)
  deriving BEq, Inhabited, Repr

structure QuadPattern where
  dflt : List (PTerm × PTerm × PTerm) := []
  named : List (PTerm × List (PTerm × PTerm × PTerm)) := []
  deriving BEq, Inhabited, Repr

inductive UpdateOp where
  | insertData (quads : QuadPattern)
  | deleteData (quads : QuadPattern)
  | deleteWhere (quads : QuadPattern)
  | modify (withGraph : Option String) (delete : Option QuadPattern) (insert : Option QuadPattern)
      (usingDefault : List String) (usingNamed : List String) (where_ : Pattern)
  | load (silent : Bool) (src : String) (into : Option String)
  | clear (silent : Bool) (target : GraphRef)
  | drop (silent : Bool) (target : GraphRef)
  | create (silent : Bool) (iri : String)
  | add (silent : Bool) (src dst : GraphRef)
  | move (silent : Bool) (src dst : GraphRef)
  | copy (silent : Bool) (src dst : GraphRef)
  deriving Inhabited, Repr

structure UpdateRequest where
  base : String := ""
  ops : List UpdateOp := []
  deriving Inhabited, Repr

end CypherLean.Sparql
