import CypherLean.Gremlin.Value

/-!
# Gremlin traversal syntax

The canonical gremlin-language (`Gremlin.g4`) text is a chain of method calls.
The AST keeps that shape: a traversal is a sequence of steps, each a name with
arguments. Steps are interpreted by name in `Semantics`, so the parser does not
need to know every step's signature.

Arguments are literals, parameters (`xx1`), collections, enum constants
(`T.label`, bare `desc`), calls (`P.gt(1)`, `datetime('..')`,
`Cardinality.set(..)`, `new SubgraphStrategy(..)`) and anonymous traversals
(`__.out()` or bare `out()`). A bare call chain such as `gt(1).and(lt(5))` is
parsed as an anonymous traversal; the evaluator reads it as a predicate where
one is expected.
-/

namespace CypherLean.Gremlin

mutual
inductive Arg where
  | lit (v : Value)
  | var (name : String)
  | list (xs : Array Arg)
  | set (xs : Array Arg)
  | map (kvs : Array (Arg × Arg))
  /-- `T.label` is `enum "T" "label"`; a bare `desc` is `enum "" "desc"`. -/
  | enum (ty : String) (name : String)
  /-- `P.gt(1)` is `call "P.gt" #[1]`; `p.and(q)` is `call "and" #[p, q]`. -/
  | call (name : String) (args : Array Arg)
  /-- `new SubgraphStrategy(vertices: ...)` -/
  | strategy (name : String) (config : Array (String × Arg))
  | trav (steps : Array Step)

inductive Step where
  | mk (name : String) (args : Array Arg)
end

instance : Inhabited Arg := ⟨.lit .null⟩
instance : Inhabited Step := ⟨.mk "" #[]⟩

def Step.name : Step → String
  | .mk n _ => n

def Step.args : Step → Array Arg
  | .mk _ a => a

/-- A whole traversal: the steps after `g.` (source steps included). -/
structure Traversal where
  steps : Array Step
  deriving Inhabited

end CypherLean.Gremlin
