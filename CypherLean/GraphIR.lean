import CypherLean.WireValue

/-!
# Graph IR wire format

The Lean frontend emits this plan representation directly. External plans
use the same lowerCamelCase JSON encoding. Constructors represent the
fragment the Lean lowerer can check and compile.
-/

namespace CypherLean.GraphIR

inductive LabelExpr where
  | any
  | anyOf (labels : List String)
  | allOf (labels : List String)
  | not (inner : LabelExpr)
  deriving Repr, DecidableEq

private partial def encodeLabelExpr : LabelExpr → WireValue
  | .any => .str "any"
  | .anyOf field0 =>
      WireValue.tag "anyOf" [("labels", toWire field0)]
  | .allOf field0 =>
      WireValue.tag "allOf" [("labels", toWire field0)]
  | .not field0 =>
      WireValue.tag "not" [("inner", encodeLabelExpr field0)]

instance : ToWire LabelExpr := ⟨encodeLabelExpr⟩

private partial def decodeLabelExpr (value : WireValue) : Except String LabelExpr := do
  let (tag, fields) ← value.tagged?
  match tag with
  | "any" => pure .any
  | "anyOf" => pure (.anyOf (← fields.getObjValAs? _ "labels"))
  | "allOf" => pure (.allOf (← fields.getObjValAs? _ "labels"))
  | "not" => pure (.not (← decodeLabelExpr (← fields.getObjVal? "inner")))
  | other => throw s!"unknown LabelExpr constructor {other}"

instance : FromWire LabelExpr := ⟨decodeLabelExpr⟩

inductive Direction where
  | out | inbound | both
  deriving Repr, DecidableEq

wire_enum Direction [out, inbound, both]

inductive TargetMode where
  | bindNew | replaceCurrent | replaceCurrentAndBindLabel | existing | bindNewOrReplaceCurrent
  deriving Repr, DecidableEq

wire_enum TargetMode [bindNew, replaceCurrent, replaceCurrentAndBindLabel, existing, bindNewOrReplaceCurrent]

structure Length where
  min : Nat
  max : Option Nat
  deriving Repr, DecidableEq

wire_struct Length [min, max]

inductive PathMode where
  | none | walk | trail | simple | acyclic | traverserHistory
  deriving Repr, DecidableEq

wire_enum PathMode [none, walk, trail, simple, acyclic, traverserHistory]

inductive MatchMode where
  | none | differentRelationships | repeatableElements | providerDefined
  deriving Repr, DecidableEq

wire_enum MatchMode [none, differentRelationships, repeatableElements, providerDefined]

inductive PathMaterialization where
  | none | endpointsOnly | nodesAndRelationships | visitedEdgesAndVertices | verticesOnly
  deriving Repr, DecidableEq

wire_enum PathMaterialization [none, endpointsOnly, nodesAndRelationships, visitedEdgesAndVertices, verticesOnly]

inductive PathUpdate where
  | none | appendTargetVertex | appendEdgeAndTargetVertex
  deriving Repr, DecidableEq

wire_enum PathUpdate [none, appendTargetVertex, appendEdgeAndTargetVertex]

inductive PropertyMissing where
  | nullOnMissing | dropUnproductive | unbound | error | providerDefined
  deriving Repr, DecidableEq

wire_enum PropertyMissing [nullOnMissing, dropUnproductive, unbound, error, providerDefined]

/-- `Lit`. Floats carry their IEEE-754 bit pattern so that equality is exact.
Engine `Scalar` literals are not mirrored. -/
inductive Lit where
  | null
  | bool (value : Bool)
  | int (value : Int)
  | float (bits : Nat)
  | string (value : String)
  deriving Repr, DecidableEq

instance : ToWire Lit where
  toWire
    | .null => .str "null"
    | .bool field0 =>
      WireValue.tag "bool" [("value", toWire field0)]
    | .int field0 =>
      WireValue.tag "int" [("value", toWire field0)]
    | .float field0 =>
      WireValue.tag "float" [("bits", toWire field0)]
    | .string field0 =>
      WireValue.tag "string" [("value", toWire field0)]

instance : FromWire Lit where
  fromWire? value := do
    let (tag, fields) ← value.tagged?
    match tag with
    | "null" => pure .null
    | "bool" => pure (.bool (← fields.getObjValAs? _ "value"))
    | "int" => pure (.int (← fields.getObjValAs? _ "value"))
    | "float" => pure (.float (← fields.getObjValAs? _ "bits"))
    | "string" => pure (.string (← fields.getObjValAs? _ "value"))
    | other => throw s!"unknown Lit constructor {other}"

inductive BinaryOp where
  | eq | neq | lt | lte | gt | gte | add | sub | mul | div | and | or
  deriving Repr, DecidableEq

wire_enum BinaryOp [eq, neq, lt, lte, gt, gte, add, sub, mul, div, and, or]

inductive StringOp where
  | startsWith | endsWith | contains
  deriving Repr, DecidableEq

wire_enum StringOp [startsWith, endsWith, contains]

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
  deriving Repr

private partial def encodeExpr : Expr → WireValue
  | .lit field0 =>
      WireValue.tag "lit" [("value", toWire field0)]
  | .binding field0 =>
      WireValue.tag "binding" [("name", toWire field0)]
  | .property field0 field1 field2 =>
      WireValue.tag "property" [("binding", toWire field0), ("name", toWire field1), ("policy", toWire field2)]
  | .binary field0 field1 field2 =>
      WireValue.tag "binary" [("op", toWire field0), ("lhs", encodeExpr field1), ("rhs", encodeExpr field2)]
  | .stringPredicate field0 field1 field2 =>
      WireValue.tag "stringPredicate" [("op", toWire field0),
        ("target", encodeExpr field1),
        ("pattern", encodeExpr field2)]
  | .not field0 =>
      WireValue.tag "not" [("inner", encodeExpr field0)]
  | .isNull field0 =>
      WireValue.tag "isNull" [("inner", encodeExpr field0)]
  | .isNotNull field0 =>
      WireValue.tag "isNotNull" [("inner", encodeExpr field0)]
  | .call field0 field1 =>
      WireValue.tag "call" [("name", toWire field0), ("args", (WireValue.encodeList encodeExpr) field1)]
  | .list field0 =>
      WireValue.tag "list" [("items", (WireValue.encodeList encodeExpr) field0)]
  | .caseWhen field0 field1 =>
      WireValue.tag "caseWhen" [("arms", (WireValue.encodeList (WireValue.encodePair encodeExpr encodeExpr)) field0),
        ("otherwise", (WireValue.encodeOpt encodeExpr) field1)]

instance : ToWire Expr := ⟨encodeExpr⟩

private partial def decodeExpr (value : WireValue) : Except String Expr := do
  let (tag, fields) ← value.tagged?
  match tag with
  | "lit" => pure (.lit (← fields.getObjValAs? _ "value"))
  | "binding" => pure (.binding (← fields.getObjValAs? _ "name"))
  | "property" => pure (.property
      (← fields.getObjValAs? _ "binding")
      (← fields.getObjValAs? _ "name")
      (← fields.getObjValAs? _ "policy"))
  | "binary" => pure (.binary
      (← fields.getObjValAs? _ "op")
      (← decodeExpr (← fields.getObjVal? "lhs"))
      (← decodeExpr (← fields.getObjVal? "rhs")))
  | "stringPredicate" => pure (.stringPredicate
      (← fields.getObjValAs? _ "op")
      (← decodeExpr (← fields.getObjVal? "target"))
      (← decodeExpr (← fields.getObjVal? "pattern")))
  | "not" => pure (.not (← decodeExpr (← fields.getObjVal? "inner")))
  | "isNull" => pure (.isNull (← decodeExpr (← fields.getObjVal? "inner")))
  | "isNotNull" => pure (.isNotNull (← decodeExpr (← fields.getObjVal? "inner")))
  | "call" => pure (.call
      (← fields.getObjValAs? _ "name")
      (← (WireValue.decodeList decodeExpr) (← fields.getObjVal? "args")))
  | "list" => pure (.list (← (WireValue.decodeList decodeExpr) (← fields.getObjVal? "items")))
  | "caseWhen" => pure (.caseWhen
      (← (WireValue.decodeList (WireValue.decodePair decodeExpr decodeExpr)) (← fields.getObjVal? "arms"))
      (← (WireValue.decodeOpt decodeExpr) (← fields.getObjVal? "otherwise")))
  | other => throw s!"unknown Expr constructor {other}"

instance : FromWire Expr := ⟨decodeExpr⟩

structure ProjectionItem where
  alias : String
  expr : Expr
  deriving Repr

wire_struct ProjectionItem [alias, expr]

inductive ProjectMode where
  | preserveVisible | replaceScope | replaceCurrent
  deriving Repr, DecidableEq

wire_enum ProjectMode [preserveVisible, replaceScope, replaceCurrent]

inductive ProjectErrorPolicy where
  | propagateError | unboundOnExpressionError
  deriving Repr, DecidableEq

wire_enum ProjectErrorPolicy [propagateError, unboundOnExpressionError]

inductive ApplyKind where
  | inner | optional | semi | anti | scalar
  deriving Repr, DecidableEq

wire_enum ApplyKind [inner, optional, semi, anti, scalar]

inductive OptionalMissing where
  | null | unbound
  deriving Repr, DecidableEq

wire_enum OptionalMissing [null, unbound]

inductive DistinctMode where
  | row | traverser | solution
  deriving Repr, DecidableEq

wire_enum DistinctMode [row, traverser, solution]

inductive DistinctBulk where
  | notApplicable | resetToOne | preserve
  deriving Repr, DecidableEq

wire_enum DistinctBulk [notApplicable, resetToOne, preserve]

inductive SortDir where
  | asc | desc
  deriving Repr, DecidableEq

wire_enum SortDir [asc, desc]

inductive NullsOrder where
  | first | last | providerDefined
  deriving Repr, DecidableEq

wire_enum NullsOrder [first, last, providerDefined]

structure SortKey where
  expr : Expr
  dir : SortDir
  nulls : NullsOrder
  deriving Repr

wire_struct SortKey [expr, dir, nulls]

inductive AggKind where
  | engineFunction | countRows | countBulk | countDistinct | countIf | sum | avg | min | max
  | sumOrZero | avgOrZero | avgOrNull | minOrNull | maxOrNull | stDev | stDevP
  | percentileCont | percentileDisc | collectRows | collectNonNull | collectTraversers
  /-- Internal reduction of a list lambda, including NULL projections. -/
  | collectList
  deriving Repr, DecidableEq

wire_enum AggKind [engineFunction, countRows, countBulk, countDistinct, countIf, sum, avg, min, max, sumOrZero, avgOrZero, avgOrNull, minOrNull, maxOrNull, stDev, stDevP, percentileCont, percentileDisc, collectRows, collectNonNull, collectTraversers, collectList]

structure AggCall where
  kind : AggKind
  alias : String
  arg : Option Expr
  distinct : Bool
  deriving Repr

wire_struct AggCall [kind, alias, arg, distinct]

inductive QuantifierKind where
  | all | any | none | single
  deriving Repr, DecidableEq

wire_enum QuantifierKind [all, any, none, single]

inductive UnionAlign where
  | byPosition | byVariableName
  deriving Repr, DecidableEq

wire_enum UnionAlign [byPosition, byVariableName]

inductive ResultForm where
  | rowSet | traverserStream | rdfGraph | boolean
  deriving Repr, DecidableEq

wire_enum ResultForm [rowSet, traverserStream, rdfGraph, boolean]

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
  deriving Repr

wire_struct ExpandSpec [graph, source, target, targetMode, targetLabels, relBinding, relTypes, dir, length, history, path, pathMode, matchMode, pathMaterialization, pathUpdate]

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
  deriving Repr

private partial def encodeNode : Node → WireValue
  | .graphReturn field0 field1 field2 =>
      WireValue.tag "graphReturn" [("fields", toWire field0),
        ("resultForm", toWire field1),
        ("input", encodeNode field2)]
  | .graphNodeScan field0 field1 field2 =>
      WireValue.tag "graphNodeScan" [("graph", toWire field0), ("binding", toWire field1), ("labels", toWire field2)]
  | .graphOneRow => .str "graphOneRow"
  | .graphCorrelate field0 =>
      WireValue.tag "graphCorrelate" [("bindings", toWire field0)]
  | .graphExpand field0 field1 =>
      WireValue.tag "graphExpand" [("spec", toWire field0), ("input", encodeNode field1)]
  | .graphFilter field0 field1 =>
      WireValue.tag "graphFilter" [("condition", toWire field0), ("input", encodeNode field1)]
  | .graphProject field0 field1 field2 field3 =>
      WireValue.tag "graphProject" [("mode", toWire field0),
        ("items", toWire field1),
        ("errorPolicy", toWire field2),
        ("input", encodeNode field3)]
  | .graphApply field0 field1 field2 field3 field4 field5 =>
      WireValue.tag "graphApply" [("kind", toWire field0),
        ("correlation", toWire field1),
        ("outputs", toWire field2),
        ("optionalMissing", toWire field3),
        ("left", encodeNode field4),
        ("right", encodeNode field5)]
  | .graphDistinct field0 field1 field2 field3 =>
      WireValue.tag "graphDistinct" [("keys", toWire field0),
        ("mode", toWire field1),
        ("bulk", toWire field2),
        ("input", encodeNode field3)]
  | .graphSort field0 field1 =>
      WireValue.tag "graphSort" [("keys", toWire field0), ("input", encodeNode field1)]
  | .graphSlice field0 field1 field2 field3 =>
      WireValue.tag "graphSlice" [("offset", toWire field0),
        ("fetch", toWire field1),
        ("tail", toWire field2),
        ("input", encodeNode field3)]
  | .graphAggregate field0 field1 field2 field3 =>
      WireValue.tag "graphAggregate" [("group", toWire field0),
        ("aggs", toWire field1),
        ("fields", toWire field2),
        ("input", encodeNode field3)]
  | .graphCollect field0 field1 field2 field3 field4 =>
      WireValue.tag "graphCollect" [("value", toWire field0),
        ("distinct", toWire field1),
        ("order", toWire field2),
        ("alias", toWire field3),
        ("input", encodeNode field4)]
  | .graphUnwind field0 field1 field2 field3 =>
      WireValue.tag "graphUnwind" [("inputExpr", toWire field0),
        ("bind", toWire field1),
        ("outer", toWire field2),
        ("input", encodeNode field3)]
  | .graphQuantifier field0 field1 field2 field3 field4 field5 =>
      WireValue.tag "graphQuantifier" [("kind", toWire field0),
        ("itemBinding", toWire field1),
        ("inputExpr", toWire field2),
        ("predicate", toWire field3),
        ("output", toWire field4),
        ("input", encodeNode field5)]
  | .graphUnion field0 field1 field2 field3 =>
      WireValue.tag "graphUnion" [("all", toWire field0),
        ("align", toWire field1),
        ("left", encodeNode field2),
        ("right", encodeNode field3)]

instance : ToWire Node := ⟨encodeNode⟩

private partial def decodeNode (value : WireValue) : Except String Node := do
  let (tag, fields) ← value.tagged?
  match tag with
  | "graphReturn" => pure (.graphReturn
      (← fields.getObjValAs? _ "fields")
      (← fields.getObjValAs? _ "resultForm")
      (← decodeNode (← fields.getObjVal? "input")))
  | "graphNodeScan" => pure (.graphNodeScan
      (← fields.getObjValAs? _ "graph")
      (← fields.getObjValAs? _ "binding")
      (← fields.getObjValAs? _ "labels"))
  | "graphOneRow" => pure .graphOneRow
  | "graphCorrelate" => pure (.graphCorrelate (← fields.getObjValAs? _ "bindings"))
  | "graphExpand" => pure (.graphExpand (← fields.getObjValAs? _ "spec") (← decodeNode (← fields.getObjVal? "input")))
  | "graphFilter" => pure (.graphFilter
      (← fields.getObjValAs? _ "condition")
      (← decodeNode (← fields.getObjVal? "input")))
  | "graphProject" => pure (.graphProject
      (← fields.getObjValAs? _ "mode")
      (← fields.getObjValAs? _ "items")
      (← fields.getObjValAs? _ "errorPolicy")
      (← decodeNode (← fields.getObjVal? "input")))
  | "graphApply" => pure (.graphApply
      (← fields.getObjValAs? _ "kind")
      (← fields.getObjValAs? _ "correlation")
      (← fields.getObjValAs? _ "outputs")
      (← fields.getObjValAs? _ "optionalMissing")
      (← decodeNode (← fields.getObjVal? "left"))
      (← decodeNode (← fields.getObjVal? "right")))
  | "graphDistinct" => pure (.graphDistinct
      (← fields.getObjValAs? _ "keys")
      (← fields.getObjValAs? _ "mode")
      (← fields.getObjValAs? _ "bulk")
      (← decodeNode (← fields.getObjVal? "input")))
  | "graphSort" => pure (.graphSort (← fields.getObjValAs? _ "keys") (← decodeNode (← fields.getObjVal? "input")))
  | "graphSlice" => pure (.graphSlice
      (← fields.getObjValAs? _ "offset")
      (← fields.getObjValAs? _ "fetch")
      (← fields.getObjValAs? _ "tail")
      (← decodeNode (← fields.getObjVal? "input")))
  | "graphAggregate" => pure (.graphAggregate
      (← fields.getObjValAs? _ "group")
      (← fields.getObjValAs? _ "aggs")
      (← fields.getObjValAs? _ "fields")
      (← decodeNode (← fields.getObjVal? "input")))
  | "graphCollect" => pure (.graphCollect
      (← fields.getObjValAs? _ "value")
      (← fields.getObjValAs? _ "distinct")
      (← fields.getObjValAs? _ "order")
      (← fields.getObjValAs? _ "alias")
      (← decodeNode (← fields.getObjVal? "input")))
  | "graphUnwind" => pure (.graphUnwind
      (← fields.getObjValAs? _ "inputExpr")
      (← fields.getObjValAs? _ "bind")
      (← fields.getObjValAs? _ "outer")
      (← decodeNode (← fields.getObjVal? "input")))
  | "graphQuantifier" => pure (.graphQuantifier
      (← fields.getObjValAs? _ "kind")
      (← fields.getObjValAs? _ "itemBinding")
      (← fields.getObjValAs? _ "inputExpr")
      (← fields.getObjValAs? _ "predicate")
      (← fields.getObjValAs? _ "output")
      (← decodeNode (← fields.getObjVal? "input")))
  | "graphUnion" => pure (.graphUnion
      (← fields.getObjValAs? _ "all")
      (← fields.getObjValAs? _ "align")
      (← decodeNode (← fields.getObjVal? "left"))
      (← decodeNode (← fields.getObjVal? "right")))
  | other => throw s!"unknown Node constructor {other}"

instance : FromWire Node := ⟨decodeNode⟩

inductive Language where
  | cypher | gql | sparql | gremlin
  deriving Repr, DecidableEq

wire_enum Language [cypher, gql, sparql, gremlin]

inductive Multiplicity where
  | bag | bulkAwareBag | set
  deriving Repr, DecidableEq

wire_enum Multiplicity [bag, bulkAwareBag, set]

/-- The `GraphPlanPolicy` fields that change row semantics in this fragment. -/
structure Policy where
  language : Language
  resultForm : ResultForm
  multiplicity : Multiplicity
  propertyMissing : PropertyMissing
  optionalMissing : OptionalMissing
  deriving Repr

wire_struct Policy [language, resultForm, multiplicity, propertyMissing, optionalMissing]

structure Plan where
  policy : Policy
  root : Node
  deriving Repr

wire_struct Plan [policy, root]

end CypherLean.GraphIR
