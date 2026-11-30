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

instance : ToWire Direction where
  toWire
    | .out => .str "out"
    | .inbound => .str "inbound"
    | .both => .str "both"

instance : FromWire Direction where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "out" => pure .out
    | "inbound" => pure .inbound
    | "both" => pure .both
    | other => throw s!"unknown Direction constructor {other}"

inductive TargetMode where
  | bindNew | replaceCurrent | replaceCurrentAndBindLabel | existing | bindNewOrReplaceCurrent
  deriving Repr, DecidableEq

instance : ToWire TargetMode where
  toWire
    | .bindNew => .str "bindNew"
    | .replaceCurrent => .str "replaceCurrent"
    | .replaceCurrentAndBindLabel => .str "replaceCurrentAndBindLabel"
    | .existing => .str "existing"
    | .bindNewOrReplaceCurrent => .str "bindNewOrReplaceCurrent"

instance : FromWire TargetMode where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "bindNew" => pure .bindNew
    | "replaceCurrent" => pure .replaceCurrent
    | "replaceCurrentAndBindLabel" => pure .replaceCurrentAndBindLabel
    | "existing" => pure .existing
    | "bindNewOrReplaceCurrent" => pure .bindNewOrReplaceCurrent
    | other => throw s!"unknown TargetMode constructor {other}"

structure Length where
  min : Nat
  max : Option Nat
  deriving Repr, DecidableEq

instance : ToWire Length where
  toWire value := WireValue.mkObj
    [("min", toWire value.min), ("max", toWire value.max)]

instance : FromWire Length where
  fromWire? value := do
    pure ⟨← value.getObjValAs? _ "min", ← value.getObjValAs? _ "max"⟩

inductive PathMode where
  | none | walk | trail | simple | acyclic | traverserHistory
  deriving Repr, DecidableEq

instance : ToWire PathMode where
  toWire
    | .none => .str "none"
    | .walk => .str "walk"
    | .trail => .str "trail"
    | .simple => .str "simple"
    | .acyclic => .str "acyclic"
    | .traverserHistory => .str "traverserHistory"

instance : FromWire PathMode where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "none" => pure .none
    | "walk" => pure .walk
    | "trail" => pure .trail
    | "simple" => pure .simple
    | "acyclic" => pure .acyclic
    | "traverserHistory" => pure .traverserHistory
    | other => throw s!"unknown PathMode constructor {other}"

inductive MatchMode where
  | none | differentRelationships | repeatableElements | providerDefined
  deriving Repr, DecidableEq

instance : ToWire MatchMode where
  toWire
    | .none => .str "none"
    | .differentRelationships => .str "differentRelationships"
    | .repeatableElements => .str "repeatableElements"
    | .providerDefined => .str "providerDefined"

instance : FromWire MatchMode where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "none" => pure .none
    | "differentRelationships" => pure .differentRelationships
    | "repeatableElements" => pure .repeatableElements
    | "providerDefined" => pure .providerDefined
    | other => throw s!"unknown MatchMode constructor {other}"

inductive PathMaterialization where
  | none | endpointsOnly | nodesAndRelationships | visitedEdgesAndVertices | verticesOnly
  deriving Repr, DecidableEq

instance : ToWire PathMaterialization where
  toWire
    | .none => .str "none"
    | .endpointsOnly => .str "endpointsOnly"
    | .nodesAndRelationships => .str "nodesAndRelationships"
    | .visitedEdgesAndVertices => .str "visitedEdgesAndVertices"
    | .verticesOnly => .str "verticesOnly"

instance : FromWire PathMaterialization where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "none" => pure .none
    | "endpointsOnly" => pure .endpointsOnly
    | "nodesAndRelationships" => pure .nodesAndRelationships
    | "visitedEdgesAndVertices" => pure .visitedEdgesAndVertices
    | "verticesOnly" => pure .verticesOnly
    | other => throw s!"unknown PathMaterialization constructor {other}"

inductive PathUpdate where
  | none | appendTargetVertex | appendEdgeAndTargetVertex
  deriving Repr, DecidableEq

instance : ToWire PathUpdate where
  toWire
    | .none => .str "none"
    | .appendTargetVertex => .str "appendTargetVertex"
    | .appendEdgeAndTargetVertex => .str "appendEdgeAndTargetVertex"

instance : FromWire PathUpdate where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "none" => pure .none
    | "appendTargetVertex" => pure .appendTargetVertex
    | "appendEdgeAndTargetVertex" => pure .appendEdgeAndTargetVertex
    | other => throw s!"unknown PathUpdate constructor {other}"

inductive PropertyMissing where
  | nullOnMissing | dropUnproductive | unbound | error | providerDefined
  deriving Repr, DecidableEq

instance : ToWire PropertyMissing where
  toWire
    | .nullOnMissing => .str "nullOnMissing"
    | .dropUnproductive => .str "dropUnproductive"
    | .unbound => .str "unbound"
    | .error => .str "error"
    | .providerDefined => .str "providerDefined"

instance : FromWire PropertyMissing where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "nullOnMissing" => pure .nullOnMissing
    | "dropUnproductive" => pure .dropUnproductive
    | "unbound" => pure .unbound
    | "error" => pure .error
    | "providerDefined" => pure .providerDefined
    | other => throw s!"unknown PropertyMissing constructor {other}"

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

instance : ToWire BinaryOp where
  toWire
    | .eq => .str "eq"
    | .neq => .str "neq"
    | .lt => .str "lt"
    | .lte => .str "lte"
    | .gt => .str "gt"
    | .gte => .str "gte"
    | .add => .str "add"
    | .sub => .str "sub"
    | .mul => .str "mul"
    | .div => .str "div"
    | .and => .str "and"
    | .or => .str "or"

instance : FromWire BinaryOp where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "eq" => pure .eq
    | "neq" => pure .neq
    | "lt" => pure .lt
    | "lte" => pure .lte
    | "gt" => pure .gt
    | "gte" => pure .gte
    | "add" => pure .add
    | "sub" => pure .sub
    | "mul" => pure .mul
    | "div" => pure .div
    | "and" => pure .and
    | "or" => pure .or
    | other => throw s!"unknown BinaryOp constructor {other}"

inductive StringOp where
  | startsWith | endsWith | contains
  deriving Repr, DecidableEq

instance : ToWire StringOp where
  toWire
    | .startsWith => .str "startsWith"
    | .endsWith => .str "endsWith"
    | .contains => .str "contains"

instance : FromWire StringOp where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "startsWith" => pure .startsWith
    | "endsWith" => pure .endsWith
    | "contains" => pure .contains
    | other => throw s!"unknown StringOp constructor {other}"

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

instance : ToWire ProjectionItem where
  toWire value := WireValue.mkObj
    [("alias", toWire value.alias), ("expr", toWire value.expr)]

instance : FromWire ProjectionItem where
  fromWire? value := do
    pure ⟨← value.getObjValAs? _ "alias", ← value.getObjValAs? _ "expr"⟩

inductive ProjectMode where
  | preserveVisible | replaceScope | replaceCurrent
  deriving Repr, DecidableEq

instance : ToWire ProjectMode where
  toWire
    | .preserveVisible => .str "preserveVisible"
    | .replaceScope => .str "replaceScope"
    | .replaceCurrent => .str "replaceCurrent"

instance : FromWire ProjectMode where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "preserveVisible" => pure .preserveVisible
    | "replaceScope" => pure .replaceScope
    | "replaceCurrent" => pure .replaceCurrent
    | other => throw s!"unknown ProjectMode constructor {other}"

inductive ProjectErrorPolicy where
  | propagateError | unboundOnExpressionError
  deriving Repr, DecidableEq

instance : ToWire ProjectErrorPolicy where
  toWire
    | .propagateError => .str "propagateError"
    | .unboundOnExpressionError => .str "unboundOnExpressionError"

instance : FromWire ProjectErrorPolicy where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "propagateError" => pure .propagateError
    | "unboundOnExpressionError" => pure .unboundOnExpressionError
    | other => throw s!"unknown ProjectErrorPolicy constructor {other}"

inductive ApplyKind where
  | inner | optional | semi | anti | scalar
  deriving Repr, DecidableEq

instance : ToWire ApplyKind where
  toWire
    | .inner => .str "inner"
    | .optional => .str "optional"
    | .semi => .str "semi"
    | .anti => .str "anti"
    | .scalar => .str "scalar"

instance : FromWire ApplyKind where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "inner" => pure .inner
    | "optional" => pure .optional
    | "semi" => pure .semi
    | "anti" => pure .anti
    | "scalar" => pure .scalar
    | other => throw s!"unknown ApplyKind constructor {other}"

inductive OptionalMissing where
  | null | unbound
  deriving Repr, DecidableEq

instance : ToWire OptionalMissing where
  toWire
    | .null => .str "null"
    | .unbound => .str "unbound"

instance : FromWire OptionalMissing where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "null" => pure .null
    | "unbound" => pure .unbound
    | other => throw s!"unknown OptionalMissing constructor {other}"

inductive DistinctMode where
  | row | traverser | solution
  deriving Repr, DecidableEq

instance : ToWire DistinctMode where
  toWire
    | .row => .str "row"
    | .traverser => .str "traverser"
    | .solution => .str "solution"

instance : FromWire DistinctMode where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "row" => pure .row
    | "traverser" => pure .traverser
    | "solution" => pure .solution
    | other => throw s!"unknown DistinctMode constructor {other}"

inductive DistinctBulk where
  | notApplicable | resetToOne | preserve
  deriving Repr, DecidableEq

instance : ToWire DistinctBulk where
  toWire
    | .notApplicable => .str "notApplicable"
    | .resetToOne => .str "resetToOne"
    | .preserve => .str "preserve"

instance : FromWire DistinctBulk where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "notApplicable" => pure .notApplicable
    | "resetToOne" => pure .resetToOne
    | "preserve" => pure .preserve
    | other => throw s!"unknown DistinctBulk constructor {other}"

inductive SortDir where
  | asc | desc
  deriving Repr, DecidableEq

instance : ToWire SortDir where
  toWire
    | .asc => .str "asc"
    | .desc => .str "desc"

instance : FromWire SortDir where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "asc" => pure .asc
    | "desc" => pure .desc
    | other => throw s!"unknown SortDir constructor {other}"

inductive NullsOrder where
  | first | last | providerDefined
  deriving Repr, DecidableEq

instance : ToWire NullsOrder where
  toWire
    | .first => .str "first"
    | .last => .str "last"
    | .providerDefined => .str "providerDefined"

instance : FromWire NullsOrder where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "first" => pure .first
    | "last" => pure .last
    | "providerDefined" => pure .providerDefined
    | other => throw s!"unknown NullsOrder constructor {other}"

structure SortKey where
  expr : Expr
  dir : SortDir
  nulls : NullsOrder
  deriving Repr

instance : ToWire SortKey where
  toWire value := WireValue.mkObj
    [("expr", toWire value.expr), ("dir", toWire value.dir), ("nulls", toWire value.nulls)]

instance : FromWire SortKey where
  fromWire? value := do
    pure ⟨← value.getObjValAs? _ "expr", ← value.getObjValAs? _ "dir", ← value.getObjValAs? _ "nulls"⟩

inductive AggKind where
  | engineFunction | countRows | countBulk | countDistinct | countIf | sum | avg | min | max
  | sumOrZero | avgOrZero | avgOrNull | minOrNull | maxOrNull | stDev | stDevP
  | percentileCont | percentileDisc | collectRows | collectNonNull | collectTraversers
  /-- Internal reduction of a list lambda, including NULL projections. -/
  | collectList
  deriving Repr, DecidableEq

instance : ToWire AggKind where
  toWire
    | .engineFunction => .str "engineFunction"
    | .countRows => .str "countRows"
    | .countBulk => .str "countBulk"
    | .countDistinct => .str "countDistinct"
    | .countIf => .str "countIf"
    | .sum => .str "sum"
    | .avg => .str "avg"
    | .min => .str "min"
    | .max => .str "max"
    | .sumOrZero => .str "sumOrZero"
    | .avgOrZero => .str "avgOrZero"
    | .avgOrNull => .str "avgOrNull"
    | .minOrNull => .str "minOrNull"
    | .maxOrNull => .str "maxOrNull"
    | .stDev => .str "stDev"
    | .stDevP => .str "stDevP"
    | .percentileCont => .str "percentileCont"
    | .percentileDisc => .str "percentileDisc"
    | .collectRows => .str "collectRows"
    | .collectNonNull => .str "collectNonNull"
    | .collectTraversers => .str "collectTraversers"
    | .collectList => .str "collectList"

instance : FromWire AggKind where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "engineFunction" => pure .engineFunction
    | "countRows" => pure .countRows
    | "countBulk" => pure .countBulk
    | "countDistinct" => pure .countDistinct
    | "countIf" => pure .countIf
    | "sum" => pure .sum
    | "avg" => pure .avg
    | "min" => pure .min
    | "max" => pure .max
    | "sumOrZero" => pure .sumOrZero
    | "avgOrZero" => pure .avgOrZero
    | "avgOrNull" => pure .avgOrNull
    | "minOrNull" => pure .minOrNull
    | "maxOrNull" => pure .maxOrNull
    | "stDev" => pure .stDev
    | "stDevP" => pure .stDevP
    | "percentileCont" => pure .percentileCont
    | "percentileDisc" => pure .percentileDisc
    | "collectRows" => pure .collectRows
    | "collectNonNull" => pure .collectNonNull
    | "collectTraversers" => pure .collectTraversers
    | "collectList" => pure .collectList
    | other => throw s!"unknown AggKind constructor {other}"

structure AggCall where
  kind : AggKind
  alias : String
  arg : Option Expr
  distinct : Bool
  deriving Repr

instance : ToWire AggCall where
  toWire value := WireValue.mkObj
    [("kind", toWire value.kind),
      ("alias", toWire value.alias),
      ("arg", toWire value.arg),
      ("distinct", toWire value.distinct)]

instance : FromWire AggCall where
  fromWire? value := do
    pure ⟨← value.getObjValAs? _ "kind",
      ← value.getObjValAs? _ "alias",
      ← value.getObjValAs? _ "arg",
      ← value.getObjValAs? _ "distinct"⟩

inductive QuantifierKind where
  | all | any | none | single
  deriving Repr, DecidableEq

instance : ToWire QuantifierKind where
  toWire
    | .all => .str "all"
    | .any => .str "any"
    | .none => .str "none"
    | .single => .str "single"

instance : FromWire QuantifierKind where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "all" => pure .all
    | "any" => pure .any
    | "none" => pure .none
    | "single" => pure .single
    | other => throw s!"unknown QuantifierKind constructor {other}"

inductive UnionAlign where
  | byPosition | byVariableName
  deriving Repr, DecidableEq

instance : ToWire UnionAlign where
  toWire
    | .byPosition => .str "byPosition"
    | .byVariableName => .str "byVariableName"

instance : FromWire UnionAlign where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "byPosition" => pure .byPosition
    | "byVariableName" => pure .byVariableName
    | other => throw s!"unknown UnionAlign constructor {other}"

inductive ResultForm where
  | rowSet | traverserStream | rdfGraph | boolean
  deriving Repr, DecidableEq

instance : ToWire ResultForm where
  toWire
    | .rowSet => .str "rowSet"
    | .traverserStream => .str "traverserStream"
    | .rdfGraph => .str "rdfGraph"
    | .boolean => .str "boolean"

instance : FromWire ResultForm where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "rowSet" => pure .rowSet
    | "traverserStream" => pure .traverserStream
    | "rdfGraph" => pure .rdfGraph
    | "boolean" => pure .boolean
    | other => throw s!"unknown ResultForm constructor {other}"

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

instance : ToWire ExpandSpec where
  toWire value := WireValue.mkObj
    [("graph", toWire value.graph),
      ("source", toWire value.source),
      ("target", toWire value.target),
      ("targetMode", toWire value.targetMode),
      ("targetLabels", toWire value.targetLabels),
      ("relBinding", toWire value.relBinding),
      ("relTypes", toWire value.relTypes),
      ("dir", toWire value.dir),
      ("length", toWire value.length),
      ("history", toWire value.history),
      ("path", toWire value.path),
      ("pathMode", toWire value.pathMode),
      ("matchMode", toWire value.matchMode),
      ("pathMaterialization", toWire value.pathMaterialization),
      ("pathUpdate", toWire value.pathUpdate)]

instance : FromWire ExpandSpec where
  fromWire? value := do
    pure ⟨← value.getObjValAs? _ "graph",
      ← value.getObjValAs? _ "source",
      ← value.getObjValAs? _ "target",
      ← value.getObjValAs? _ "targetMode",
      ← value.getObjValAs? _ "targetLabels",
      ← value.getObjValAs? _ "relBinding",
      ← value.getObjValAs? _ "relTypes",
      ← value.getObjValAs? _ "dir",
      ← value.getObjValAs? _ "length",
      ← value.getObjValAs? _ "history",
      ← value.getObjValAs? _ "path",
      ← value.getObjValAs? _ "pathMode",
      ← value.getObjValAs? _ "matchMode",
      ← value.getObjValAs? _ "pathMaterialization",
      ← value.getObjValAs? _ "pathUpdate"⟩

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

instance : ToWire Language where
  toWire
    | .cypher => .str "cypher"
    | .gql => .str "gql"
    | .sparql => .str "sparql"
    | .gremlin => .str "gremlin"

instance : FromWire Language where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "cypher" => pure .cypher
    | "gql" => pure .gql
    | "sparql" => pure .sparql
    | "gremlin" => pure .gremlin
    | other => throw s!"unknown Language constructor {other}"

inductive Multiplicity where
  | bag | bulkAwareBag | set
  deriving Repr, DecidableEq

instance : ToWire Multiplicity where
  toWire
    | .bag => .str "bag"
    | .bulkAwareBag => .str "bulkAwareBag"
    | .set => .str "set"

instance : FromWire Multiplicity where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "bag" => pure .bag
    | "bulkAwareBag" => pure .bulkAwareBag
    | "set" => pure .set
    | other => throw s!"unknown Multiplicity constructor {other}"

/-- The `GraphPlanPolicy` fields that change row semantics in this fragment. -/
structure Policy where
  language : Language
  resultForm : ResultForm
  multiplicity : Multiplicity
  propertyMissing : PropertyMissing
  optionalMissing : OptionalMissing
  deriving Repr

instance : ToWire Policy where
  toWire value := WireValue.mkObj
    [("language", toWire value.language),
      ("resultForm", toWire value.resultForm),
      ("multiplicity", toWire value.multiplicity),
      ("propertyMissing", toWire value.propertyMissing),
      ("optionalMissing", toWire value.optionalMissing)]

instance : FromWire Policy where
  fromWire? value := do
    pure ⟨← value.getObjValAs? _ "language",
      ← value.getObjValAs? _ "resultForm",
      ← value.getObjValAs? _ "multiplicity",
      ← value.getObjValAs? _ "propertyMissing",
      ← value.getObjValAs? _ "optionalMissing"⟩

structure Plan where
  policy : Policy
  root : Node
  deriving Repr

instance : ToWire Plan where
  toWire value := WireValue.mkObj
    [("policy", toWire value.policy), ("root", toWire value.root)]

instance : FromWire Plan where
  fromWire? value := do
    pure ⟨← value.getObjValAs? _ "policy", ← value.getObjValAs? _ "root"⟩

end CypherLean.GraphIR
