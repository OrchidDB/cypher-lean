
/-!
# openCypher 9 syntax (read-only)

A faithful abstract syntax for the read-only part of the openCypher 9 grammar.
It is what the parser produces, before any normalization: `IN`, `XOR`, `%`,
`^`, indexing, slicing, chained comparisons and simple `CASE` are kept as
written, so every desugaring happens in the Lean elaborator, where it is
covered by `elaboration_correct`.

The only information the parser adds is each projection item's column name,
which openCypher defines as the item's source text when there is no alias.

Extensions beyond openCypher 9 that OrchidDB's parser accepts are marked.
-/

namespace CypherLean.Cypher

open Lean

inductive Literal where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | float (f : Float)
  | string (s : String)
  deriving Repr, Inhabited

/-- Relationship direction as drawn: `<-[]-`, `-[]->`, or `-[]-` / `<-[]->`. -/
inductive Direction where
  | left | right | both
  deriving Repr, DecidableEq, Inhabited

/-- `*`, `*n`, `*n..`, `*..m`, `*n..m`. `*` alone has neither bound. -/
structure Range where
  min : Option Nat
  max : Option Nat
  deriving Repr, DecidableEq, Inhabited

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq, Inhabited

inductive ArithOp where
  | add | sub | mul | div | mod | pow
  deriving Repr, DecidableEq, Inhabited

inductive StrOp where
  | startsWith | endsWith | contains
  /-- `=~`, an OrchidDB extension (not in openCypher 9). -/
  | regex
  deriving Repr, DecidableEq, Inhabited

inductive Quantifier where
  | all | any | none | single
  deriving Repr, DecidableEq, Inhabited

inductive SortDir where
  | asc | desc
  deriving Repr, DecidableEq, Inhabited

mutual

inductive Expr where
  | lit (l : Literal)
  | param (name : String)
  | var (name : String)
  | list (items : List Expr)
  | map (entries : List (String × Expr))
  | prop (target : Expr) (key : String)
  /-- `e:L1:L2` -/
  | hasLabels (target : Expr) (labels : List String)
  /-- `e[i]` -/
  | index (target idx : Expr)
  /-- `e[lo..hi]`, either bound optional. -/
  | slice (target : Expr) (lo hi : Option Expr)
  | not (e : Expr)
  | neg (e : Expr)
  | pos (e : Expr)
  | and (a b : Expr)
  | or (a b : Expr)
  | xor (a b : Expr)
  /-- `a < b <= c`: openCypher chains comparisons, `a < b AND b <= c` with `b`
  evaluated once. -/
  | cmp (first : Expr) (rest : List (CmpOp × Expr))
  | arith (op : ArithOp) (a b : Expr)
  | inList (elem list : Expr)
  | strPred (op : StrOp) (a b : Expr)
  | isNull (e : Expr)
  | isNotNull (e : Expr)
  /-- `CASE e WHEN v THEN r … ELSE d END` -/
  | caseSimple (scrutinee : Expr) (arms : List (Expr × Expr)) (otherwise : Option Expr)
  /-- `CASE WHEN c THEN r … ELSE d END` -/
  | caseGeneric (arms : List (Expr × Expr)) (otherwise : Option Expr)
  | countStar
  | fn (name : String) (distinct : Bool) (args : List Expr)
  /-- `[v IN coll WHERE p | e]` -/
  | listComp (v : String) (coll : Expr) (pred : Option Expr) (proj : Option Expr)
  /-- `ALL(v IN coll WHERE p)` and friends. -/
  | quant (q : Quantifier) (v : String) (coll : Expr) (pred : Expr)
  /-- `[p = (a)-->(b) WHERE c | e]` -/
  | patternComp (pathVar : Option String) (pattern : PatternElem) (pred : Option Expr) (proj : Expr)
  /-- A relationship pattern used as a predicate: `(a)-->(b)`. -/
  | patternPred (pattern : PatternElem)
  /-- `EXISTS { … }` -/
  | exists (body : ExistsBody)
  /-- `reduce(acc = init, v IN coll | step)`, an OrchidDB extension. -/
  | reduce (acc : String) (init : Expr) (v : String) (coll : Expr) (step : Expr)

inductive NodePat where
  | mk (var : Option String) (labels : List String) (props : Option Expr)

inductive RelPat where
  /-- `range = none` is a single hop. -/
  | mk (var : Option String) (types : List String) (range : Option Range) (dir : Direction)
      (props : Option Expr)

inductive PatternElem where
  | mk (start : NodePat) (chain : List (RelPat × NodePat))

inductive PatternPart where
  | mk (pathVar : Option String) (elem : PatternElem)

inductive ExistsBody where
  | pattern (parts : List PatternPart) (pred : Option Expr)
  | query (q : Query)

/-- A projection item: expression and column name (the alias, or the source
text when there is none), and whether the alias was written. -/
inductive Item where
  | mk (e : Expr) (name : String) (explicit : Bool)

inductive Projection where
  | mk (distinct : Bool) (star : Bool) (items : List Item) (order : List (Expr × SortDir))
      (skip limit : Option Expr)

inductive SetItem where
  | property (binding key : String) (value : Expr)
  | properties (binding : String) (replace : Bool) (value : Expr)
  | labels (binding : String) (labels : List String)

inductive RemoveItem where
  | property (binding key : String)
  | labels (binding : String) (labels : List String)

inductive Clause where
  | «match» (optional : Bool) (pattern : List PatternPart) (pred : Option Expr)
  | unwind (e : Expr) (v : String)
  /-- `CALL p(args) YIELD f AS v, … WHERE c`; `args = none` is implicit arguments,
  `yields = none` is `YIELD *` or no `YIELD`. -/
  | call (proc : String) (args : Option (List Expr)) (yields : Option (List (String × String)))
      (pred : Option Expr)
  | «with» (proj : Projection) (pred : Option Expr)
  | «return» (proj : Projection)
  | merge (pattern : PatternPart) (onCreate onMatch : List SetItem)
  | set (items : List SetItem)
  | remove (items : List RemoveItem)
  /-- `CREATE pattern`. Used by fixtures and mixed update scenarios. -/
  | create (pattern : List PatternPart)
  /-- `DELETE exprs`. Used by fixtures and mixed update scenarios. -/
  | delete (exprs : List Expr) (detach : Bool)

/-- `q₁ UNION [ALL] q₂ …`; openCypher forbids mixing `UNION` and `UNION ALL`. -/
inductive Query where
  | mk (first : List Clause) (rest : List (Bool × List Clause))

end

def Clause.isUpdating : Clause → Bool
  | .create .. | .merge .. | .set .. | .remove .. | .delete .. => true
  | _ => false

def Query.isUpdating : Query → Bool
  | .mk first rest => first.any Clause.isUpdating || rest.any (·.2.any Clause.isUpdating)

instance : Inhabited Expr := ⟨.lit .null⟩
instance : Inhabited Query := ⟨.mk [] []⟩

end CypherLean.Cypher
