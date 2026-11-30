import Lean

/-!
# OrchidDB Graph IR mirror

A field-for-field mirror of the subset of `orchiddb::ir::plan::Node` and
`orchiddb::ir::expr::IrExpr` that Rust hands to Lean. Rust only serializes
values of these types; it makes no planning decisions. Every field that
affects meaning (direction, length, path modes, policies, ...) is carried, and
Lean decides whether a value lies inside the supported fragment.

Constructor and field names follow the Rust names in lowerCamelCase.
`src/graphir.rs` produces exactly this JSON encoding. Variants of the Rust
enums that are not mirrored here are rejected by that encoder by name.
-/

open Lean

namespace CypherLean.GraphIR

inductive LabelExpr where
  | any
  | anyOf (labels : List String)
  | allOf (labels : List String)
  | not (inner : LabelExpr)
  deriving ToJson, FromJson, Repr, DecidableEq

inductive Direction where
  | out | inbound | both
  deriving ToJson, FromJson, Repr, DecidableEq

inductive TargetMode where
  | bindNew | replaceCurrent | replaceCurrentAndBindLabel | existing | bindNewOrReplaceCurrent
  deriving ToJson, FromJson, Repr, DecidableEq

structure Length where
  min : Nat
  max : Option Nat
  deriving ToJson, FromJson, Repr, DecidableEq

inductive PathMode where
  | none | walk | trail | simple | acyclic | traverserHistory
  deriving ToJson, FromJson, Repr, DecidableEq

inductive MatchMode where
  | none | differentRelationships | repeatableElements | providerDefined
  deriving ToJson, FromJson, Repr, DecidableEq

inductive PathMaterialization where
  | none | endpointsOnly | nodesAndRelationships | visitedEdgesAndVertices | verticesOnly
  deriving ToJson, FromJson, Repr, DecidableEq

inductive PathUpdate where
  | none | appendTargetVertex | appendEdgeAndTargetVertex
  deriving ToJson, FromJson, Repr, DecidableEq

inductive PropertyMissing where
  | nullOnMissing | dropUnproductive | unbound | error | providerDefined
  deriving ToJson, FromJson, Repr, DecidableEq

/-- `Lit`. Floats carry their IEEE-754 bit pattern so that equality is exact.
Engine `Scalar` literals are not mirrored. -/
inductive Lit where
  | null
  | bool (value : Bool)
  | int (value : Int)
  | float (bits : Nat)
  | string (value : String)
  deriving ToJson, FromJson, Repr, DecidableEq

inductive BinaryOp where
  | eq | neq | lt | lte | gt | gte | add | sub | mul | div | and | or
  deriving ToJson, FromJson, Repr, DecidableEq

inductive StringOp where
  | startsWith | endsWith | contains
  deriving ToJson, FromJson, Repr, DecidableEq

/-- `IrExpr`, restricted to the variants that occur in the supported slice
plus `call`, through which the Cypher planner emits comparisons such as
`cypher_eq`. -/
inductive Expr where
  | lit (value : Lit)
  | binding (name : String)
  | property (binding : String) (name : String) (policy : PropertyMissing)
  | binary (op : BinaryOp) (lhs rhs : Expr)
  | stringPredicate (op : StringOp) (target pattern : Expr)
  | not (inner : Expr)
  | isNull (inner : Expr)
  | isNotNull (inner : Expr)
  | call (name : String) (args : List Expr)
  | list (items : List Expr)
  | caseWhen (arms : List (Expr × Expr)) (otherwise : Option Expr)
  deriving ToJson, FromJson, Repr

structure ProjectionItem where
  alias : String
  expr : Expr
  deriving ToJson, FromJson, Repr

inductive ProjectMode where
  | preserveVisible | replaceScope | replaceCurrent
  deriving ToJson, FromJson, Repr, DecidableEq

inductive ProjectErrorPolicy where
  | propagateError | unboundOnExpressionError
  deriving ToJson, FromJson, Repr, DecidableEq

inductive ApplyKind where
  | inner | optional | semi | anti | scalar
  deriving ToJson, FromJson, Repr, DecidableEq

inductive OptionalMissing where
  | null | unbound
  deriving ToJson, FromJson, Repr, DecidableEq

inductive DistinctMode where
  | row | traverser | solution
  deriving ToJson, FromJson, Repr, DecidableEq

inductive DistinctBulk where
  | notApplicable | resetToOne | preserve
  deriving ToJson, FromJson, Repr, DecidableEq

inductive SortDir where
  | asc | desc
  deriving ToJson, FromJson, Repr, DecidableEq

inductive NullsOrder where
  | first | last | providerDefined
  deriving ToJson, FromJson, Repr, DecidableEq

structure SortKey where
  expr : Expr
  dir : SortDir
  nulls : NullsOrder
  deriving ToJson, FromJson, Repr

inductive AggKind where
  | engineFunction | countRows | countBulk | countDistinct | countIf | sum | avg | min | max
  | sumOrZero | avgOrZero | avgOrNull | minOrNull | maxOrNull | stDev | stDevP
  | percentileCont | percentileDisc | collectRows | collectNonNull | collectTraversers
  /-- Internal reduction of a list lambda, including NULL projections. -/
  | collectList
  deriving ToJson, FromJson, Repr, DecidableEq

structure AggCall where
  kind : AggKind
  alias : String
  arg : Option Expr
  distinct : Bool
  deriving ToJson, FromJson, Repr

inductive QuantifierKind where
  | all | any | none | single
  deriving ToJson, FromJson, Repr, DecidableEq

inductive UnionAlign where
  | byPosition | byVariableName
  deriving ToJson, FromJson, Repr, DecidableEq

inductive ResultForm where
  | rowSet | traverserStream | rdfGraph | boolean
  deriving ToJson, FromJson, Repr, DecidableEq

/-- The fields of `Node::GraphExpand` other than its input. -/
structure ExpandSpec where
  graph : String
  source : String
  target : String
  targetMode : TargetMode
  targetLabels : LabelExpr
  relBinding : Option String
  relTypes : LabelExpr
  dir : Direction
  length : Length
  history : Option String
  path : Option String
  pathMode : PathMode
  matchMode : MatchMode
  pathMaterialization : PathMaterialization
  pathUpdate : PathUpdate
  deriving ToJson, FromJson, Repr

inductive Node where
  | graphReturn (fields : List String) (resultForm : ResultForm) (input : Node)
  | graphNodeScan (graph : String) (binding : String) (labels : LabelExpr)
  | graphOneRow
  | graphCorrelate (bindings : List String)
  | graphExpand (spec : ExpandSpec) (input : Node)
  | graphFilter (condition : Expr) (input : Node)
  | graphProject (mode : ProjectMode) (items : List ProjectionItem)
      (errorPolicy : ProjectErrorPolicy) (input : Node)
  | graphApply (kind : ApplyKind) (correlation : List String) (outputs : List String)
      (optionalMissing : OptionalMissing) (left right : Node)
  | graphDistinct (keys : List String) (mode : DistinctMode) (bulk : DistinctBulk) (input : Node)
  | graphSort (keys : List SortKey) (input : Node)
  | graphSlice (offset : Nat) (fetch : Option Nat) (tail : Option Nat) (input : Node)
  | graphAggregate (group : List ProjectionItem) (aggs : List AggCall) (fields : List String) (input : Node)
  | graphCollect (value : Expr) (distinct : Bool) (order : List SortKey) (alias : String) (input : Node)
  | graphUnwind (inputExpr : Expr) (bind : String) (outer : Bool) (input : Node)
  | graphQuantifier (kind : QuantifierKind) (itemBinding : String) (inputExpr : Expr) (predicate : Expr)
      (output : String) (input : Node)
  | graphUnion (all : Bool) (align : UnionAlign) (left right : Node)
  deriving ToJson, FromJson, Repr

inductive Language where
  | cypher | gql | sparql | gremlin
  deriving ToJson, FromJson, Repr, DecidableEq

inductive Multiplicity where
  | bag | bulkAwareBag | set
  deriving ToJson, FromJson, Repr, DecidableEq

/-- The `GraphPlanPolicy` fields that change row semantics in this fragment. -/
structure Policy where
  language : Language
  resultForm : ResultForm
  multiplicity : Multiplicity
  propertyMissing : PropertyMissing
  optionalMissing : OptionalMissing
  deriving ToJson, FromJson, Repr

structure Plan where
  policy : Policy
  root : Node
  deriving ToJson, FromJson, Repr

end CypherLean.GraphIR
