import CypherLean.Mapping

/-!
# Graph IR semantics

A compositional evaluator for the mirrored Graph IR over a property graph.
It is the specification: it knows nothing about SQL, tables or aliases. It
returns `none` for values outside the modeled fragment, so no theorem claims
anything about an unmodeled operator.

Each operator follows the Rust contract in `orchiddb/src/ir/plan.rs`:
* `GraphApply` evaluates its right side once per left row, seeded through
  `GraphCorrelate` with only the correlated bindings. `Inner` and
  `Optional` copy the right side's `outputs` onto the left row (`Optional`
  null-extends them when the right side is empty); `Semi`/`Anti` keep the
  left row when the right side is non-empty/empty; `Scalar` requires exactly
  one right row.
* `GraphExpand` is a single hop, outgoing or incoming, to a fresh or an
  already-bound target; a history binding forbids reusing a relationship
  (Cypher relationship uniqueness within a pattern).
* `GraphAggregate` groups by the group items in order of first appearance;
  with no group items it produces exactly one row, even for empty input.
* `GraphSort` is a stable sort; `GraphSlice` skips and limits.
-/

namespace CypherLean

open GraphIR

inductive GVal (α : Type) where
  | null
  | node (n : GNode α)
  | edge (e : GEdge α)
  | scalar (a : α)
  | path (es : List (GEdge α))
  | gpath (start : GNode α) (steps : List (GEdge α × GNode α))
  | list (xs : List (GVal α))
  | map (entries : List (String × GVal α))

section GValDecEq
variable {α : Type} [DecidableEq α]

mutual
def GVal.decEq : (a b : GVal α) → Decidable (a = b)
  | .null, .null => .isTrue rfl
  | .node a, .node b =>
    match _root_.decEq a b with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (GVal.node.inj e)
  | .edge a, .edge b =>
    match _root_.decEq a b with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (GVal.edge.inj e)
  | .scalar a, .scalar b =>
    match _root_.decEq a b with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (GVal.scalar.inj e)
  | .path a, .path b =>
    match _root_.decEq a b with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (GVal.path.inj e)
  | .gpath s1 t1, .gpath s2 t2 =>
    match _root_.decEq s1 s2, _root_.decEq t1 t2 with
    | .isTrue h1, .isTrue h2 => .isTrue (h1 ▸ h2 ▸ rfl)
    | .isFalse h, _ => .isFalse fun e => h (GVal.gpath.inj e).1
    | _, .isFalse h => .isFalse fun e => h (GVal.gpath.inj e).2
  | .list xs, .list ys =>
    match GVal.decEqList xs ys with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (GVal.list.inj e)
  | .map xs, .map ys =>
    match GVal.decEqEntries xs ys with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (GVal.map.inj e)
  | .null, .node _ | .null, .edge _ | .null, .scalar _ | .null, .path _ | .null, .gpath _ _ | .null, .list _ | .null, .map _
  | .node _, .null | .node _, .edge _ | .node _, .scalar _ | .node _, .path _ | .node _, .gpath _ _ | .node _, .list _ | .node _, .map _
  | .edge _, .null | .edge _, .node _ | .edge _, .scalar _ | .edge _, .path _ | .edge _, .gpath _ _ | .edge _, .list _ | .edge _, .map _
  | .scalar _, .null | .scalar _, .node _ | .scalar _, .edge _ | .scalar _, .path _ | .scalar _, .gpath _ _ | .scalar _, .list _ | .scalar _, .map _
  | .path _, .null | .path _, .node _ | .path _, .edge _ | .path _, .scalar _ | .path _, .gpath _ _ | .path _, .list _ | .path _, .map _
  | .gpath _ _, .null | .gpath _ _, .node _ | .gpath _ _, .edge _ | .gpath _ _, .scalar _ | .gpath _ _, .path _ | .gpath _ _, .list _ | .gpath _ _, .map _
  | .list _, .null | .list _, .node _ | .list _, .edge _ | .list _, .scalar _ | .list _, .path _ | .list _, .gpath _ _ | .list _, .map _
  | .map _, .null | .map _, .node _ | .map _, .edge _ | .map _, .scalar _ | .map _, .path _ | .map _, .gpath _ _ | .map _, .list _ =>
    .isFalse (by intro h; cases h)

def GVal.decEqList : (xs ys : List (GVal α)) → Decidable (xs = ys)
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse (by intro h; cases h)
  | _ :: _, [] => .isFalse (by intro h; cases h)
  | x :: xs, y :: ys =>
    match GVal.decEq x y, GVal.decEqList xs ys with
    | .isTrue h1, .isTrue h2 => .isTrue (h1 ▸ h2 ▸ rfl)
    | .isFalse h, _ => .isFalse fun e => h (List.cons.inj e).1
    | _, .isFalse h => .isFalse fun e => h (List.cons.inj e).2

def GVal.decEqEntries : (xs ys : List (String × GVal α)) → Decidable (xs = ys)
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse (by intro h; cases h)
  | _ :: _, [] => .isFalse (by intro h; cases h)
  | (k1, v1) :: xs, (k2, v2) :: ys =>
    match _root_.decEq k1 k2, GVal.decEq v1 v2, GVal.decEqEntries xs ys with
    | .isTrue hk, .isTrue hv, .isTrue ht => .isTrue (hk ▸ hv ▸ ht ▸ rfl)
    | .isFalse h, _, _ => .isFalse fun e => h (Prod.mk.inj (List.cons.inj e).1).1
    | _, .isFalse h, _ => .isFalse fun e => h (Prod.mk.inj (List.cons.inj e).1).2
    | _, _, .isFalse h => .isFalse fun e => h (List.cons.inj e).2
end

instance : DecidableEq (GVal α) := GVal.decEq
end GValDecEq

/-- A binding row. Unbound names read as `null`. -/
abbrev BRow (α : Type) := String → GVal α

def emptyRow : BRow α := fun _ => .null

def setB (r : BRow α) (b : String) (v : GVal α) : BRow α :=
  fun x => if x = b then v else r x

def restrict (r : BRow α) (names : List String) : BRow α :=
  fun x => if x ∈ names then r x else .null

def merge (l r : BRow α) (outs : List String) : BRow α :=
  fun x => if x ∈ outs then r x else l x

def cellOf : GVal α → Option α
  | .scalar a => some a
  | _ => none

def ofCell : Option α → GVal α
  | some a => .scalar a
  | none => .null

theorem ofCell_inj (a b : Option α) (h : ofCell a = ofCell b) : a = b := by
  cases a <;> cases b <;> simp_all [ofCell]

def GVal.isNull : GVal α → Bool
  | .null => true
  | _ => false

/-- Single-label nodes: `AllOf [L]` and `AnyOf [L]` both mean label `L`. -/
def labelMatch : LabelExpr → String → Bool
  | .any, _ => true
  | .anyOf ls, l => ls.contains l
  | .allOf ls, l => ls.all (· == l)
  | .not e, l => !labelMatch e l

section
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Comparison of graph values: `=`/`<>` compare any non-NULL values
(identity for nodes and relationships), ordering compares scalars. -/
def cmpG (op : CmpOp) : GVal α → GVal α → GVal α
  | .null, _ => .null
  | _, .null => .null
  | .scalar x, .scalar y => ofCell (cmpVal op x y)
  | x, y => match op with
    | .eq => .scalar (Scalar.ofBool (decide (x = y)))
    | .ne => .scalar (Scalar.ofBool (!decide (x = y)))
    | _ => .null

def cmpOfCall : String → Option CmpOp
  | "cypher_eq" => some .eq
  | "cypher_neq" => some .ne
  | "cypher_lt" => some .lt
  | "cypher_lte" => some .le
  | "cypher_gt" => some .gt
  | "cypher_gte" => some .ge
  | _ => none

inductive CallKind where
  | cmp (op : CmpOp)
  | orderKey
  | size
  | abs
  | mod
  | fn (name : String)

/-- The planner's built-in functions by name and arity. -/
def callKind (name : String) (arity : Nat) : Option CallKind :=
  match cmpOfCall name with
  | some op => if arity = 2 then some (.cmp op) else none
  | none =>
    if name = "cypher_has_label" then none
    else if name = "cypher_order_key" ∧ arity = 1 then some .orderKey
    else if name = "size" ∧ arity = 1 then some .size
    else
    let lo := name.toLower
    if lo = "cypher_order_key" ∧ arity = 1 then some .orderKey
    else if lo = "size" ∧ arity = 1 then some .size
    else if lo = "abs" ∧ arity = 1 then some .abs
    else if lo = "mod" ∧ arity = 2 then some .mod
    else if (lo = "pi" ∨ lo = "e" ∨ lo = "rand") ∧ arity = 0 then some (.fn lo)
    else if (lo = "tolower" ∨ lo = "toupper" ∨ lo = "trim" ∨ lo = "ltrim" ∨
        lo = "rtrim" ∨ lo = "reverse" ∨ lo = "ceil" ∨ lo = "floor" ∨
        lo = "round" ∨ lo = "sign" ∨ lo = "sqrt" ∨ lo = "exp" ∨ lo = "log" ∨
        lo = "log10" ∨ lo = "sin" ∨ lo = "cos" ∨ lo = "tan" ∨ lo = "cot" ∨
        lo = "asin" ∨ lo = "acos" ∨ lo = "atan" ∨ lo = "degrees" ∨ lo = "radians" ∨
        lo = "haversin" ∨ lo = "isnan" ∨ lo = "negate" ∨ lo = "head" ∨ lo = "last" ∨
        lo = "tail" ∨ lo = "isempty" ∨
        lo = "cypher_convert.tostring" ∨ lo = "cypher_convert.tointeger" ∨
        lo = "cypher_convert.tofloat" ∨ lo = "cypher_convert.toboolean") ∧ arity = 1 then
      some (.fn lo)
    else if (lo = "left" ∨ lo = "right" ∨ lo = "split" ∨ lo = "regex_match" ∨ lo = "regexp_full_match" ∨
        lo = "atan2" ∨ lo = "pow" ∨ lo = "power" ∨ lo = "round" ∨
        lo = "cypher_range" ∨ lo = "cypher_subscript" ∨ lo = "cypher_in" ∨ lo = "cypher_xor") ∧ arity = 2 then
      some (.fn lo)
    else if (lo = "replace" ∨ lo = "cypher_range" ∨ lo = "cypher_slice") ∧ arity = 3 then some (.fn lo)
    else if lo = "substring" ∧ (arity = 2 ∨ arity = 3) then some (.fn lo)
    else if lo = "cypher_coalesce" ∧ arity ≥ 1 then some (.fn lo)
    else if lo.startsWith "cypher_temporal." then some (.fn lo)
    else if !lo.startsWith "cypher_" then some (.fn lo)
    else none

def cmpOfBinary : BinaryOp → Option CmpOp
  | .eq => some .eq
  | .neq => some .ne
  | .lt => some .lt
  | .lte => some .le
  | .gt => some .gt
  | .gte => some .ge
  | _ => none

def arithOfBinary : BinaryOp → Option ArithOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | _ => none

def readProp (v : GVal α) (name : String) : GVal α :=
  match v with
  | .node n => ofCell (lookupProp n.props name)
  | .edge e => ofCell (lookupProp e.props name)
  | .scalar a => ofCell (Scalar.evalFn "property" [some a, Scalar.ofLit (.string name)])
  | _ => .null

abbrev Den (α : Type) := BRow α → GVal α

mutual
/-- Denotation of an expression, or `none` outside the modeled fragment. -/
def denote : Expr → Option (Den α)
  | .lit l => some fun _ => ofCell (Scalar.ofLit l)
  | .binding b => some fun r => r b
  | .property b name .nullOnMissing => some fun r => readProp (r b) name
  | .property _ _ _ => none
  | .call name args => do
    let fs ← denoteAll args
    match callKind name fs.length, fs with
    | some (.cmp op), [f, g] => pure fun r => cmpG op (f r) (g r)
    | some .orderKey, [f] => pure f
    | some .size, [f] => pure fun r => ofCell (sizeCell (cellOf (f r)))
    | some .abs, [f] => pure fun r => ofCell ((cellOf (f r)).bind Scalar.abs)
    | some .mod, [f, g] => pure fun r => ofCell (arithCell .mod (cellOf (f r)) (cellOf (g r)))
    | some (.fn fnName), fs => pure fun r => ofCell (Scalar.evalFn fnName (fs.map fun f => cellOf (f r)))
    | _, _ =>
      match name, args, fs with
      | "cypher_has_label", [_, .lit (.string lbl)], [f, _] =>
        pure fun r => match f r with
          | .node n => .scalar (Scalar.ofBool (n.hasLabel lbl))
          | _ => .null
      | _, _, _ => none
  | .binary op a b => do
    let f ← denote a; let g ← denote b
    match cmpOfBinary op, arithOfBinary op, op with
    | some c, _, _ => pure fun r => cmpG c (f r) (g r)
    | _, some ar, _ => pure fun r => ofCell (arithCell ar (cellOf (f r)) (cellOf (g r)))
    | _, _, .and => pure fun r => ofCell (andCell (cellOf (f r)) (cellOf (g r)))
    | _, _, .or => pure fun r => ofCell (orCell (cellOf (f r)) (cellOf (g r)))
    | _, _, _ => none
  | .stringPredicate op a b => do
    let f ← denote a; let g ← denote b
    let s := match op with | .startsWith => "startsWith" | .endsWith => "endsWith" | .contains => "contains"
    pure fun r => ofCell (strPredCell s (cellOf (f r)) (cellOf (g r)))
  | .not a => do let f ← denote a; pure fun r => ofCell (notCell (cellOf (f r)))
  | .isNull a => do let f ← denote a; pure fun r => ofCell (some (Scalar.ofBool (f r).isNull))
  | .isNotNull a => do let f ← denote a; pure fun r => ofCell (some (Scalar.ofBool !(f r).isNull))
  | .caseWhen arms d => do
    let fs ← denoteArms arms
    let g ← denoteOpt d
    pure fun r => ofCell (caseCell (fs.map fun p => (cellOf (p.1 r), cellOf (p.2 r))) (cellOf (g r)))
  | .list xs => do
    let fs ← denoteAll xs
    pure fun x => .scalar (Scalar.nullableList (fs.map fun f => cellOf (f x)))

def denoteAll : List Expr → Option (List (Den α))
  | [] => some []
  | e :: es => do let f ← denote e; let fs ← denoteAll es; pure (f :: fs)

def denoteOpt : Option Expr → Option (Den α)
  | some e => denote e
  | none => some fun _ => .null

def denoteArms : List (Expr × Expr) → Option (List (Den α × Den α))
  | [] => some []
  | (c, v) :: rest => do
    let f ← denote c; let g ← denote v; let fs ← denoteArms rest
    pure ((f, g) :: fs)
end

def truthG (v : GVal α) : Option Bool := truthOf (cellOf v)

def singleHop (s : ExpandSpec) : Bool := s.length == ⟨1, some 1⟩

def expandSupported (s : ExpandSpec) : Bool :=
  (s.dir == .out || s.dir == .inbound) && s.path.isNone && s.pathMaterialization == .none &&
  s.pathUpdate == .none &&
  if singleHop s then s.targetMode == .bindNew || s.targetMode == .existing
  else s.targetMode == .bindNew && s.relBinding.isNone &&
    (s.length.max.all (s.length.min ≤ ·))

/-- The near and far endpoint identities of an edge for a traversal direction. -/
def ends (dir : Direction) (e : GEdge α) : (String × List (Option α)) × (String × List (Option α)) :=
  match dir with
  | .inbound => ((e.dstLabel, e.dst), (e.srcLabel, e.src))
  | _ => ((e.srcLabel, e.src), (e.dstLabel, e.dst))

def historyOf (r : BRow α) : Option String → List (GEdge α)
  | some h => match r h with
    | .path es => es
    | _ => []
  | none => []

/-- One hop from the node bound to `source`. -/
def expandRow (G : PGraph α) (s : ExpandSpec) (r : BRow α) : List (BRow α) :=
  match r s.source with
  | .node n => G.edges.flatMap fun e =>
      let hist := historyOf r s.history
      if labelMatch s.relTypes e.type && (ends s.dir e).1.1 == n.label &&
          keyEq n.key (ends s.dir e).1.2 && !hist.contains e then
        let r1 := match s.relBinding with
          | some b => setB r b (.edge e)
          | none => r
        let r2 := match s.history with
          | some h => setB r1 h (.path (hist ++ [e]))
          | none => r1
        let far := (ends s.dir e).2
        if s.targetMode = .existing then
          match r s.target with
          | .node t =>
            if t.label == far.1 && nodeLabelMatch s.targetLabels t && keyEq far.2 t.key then [r2] else []
          | _ => []
        else
          (G.nodes.filter fun t => t.label == far.1 && nodeLabelMatch s.targetLabels t &&
            keyEq far.2 t.key).map fun t => setB r2 s.target (.node t)
      else []
  | _ => []

/-- `G` without self-loops (relationships whose two endpoints are one node). -/
def dropLoops (G : PGraph α) : PGraph α :=
  ⟨G.nodes, G.edges.filter fun e => !(e.srcLabel == e.dstLabel && keyEq e.src e.dst)⟩

/-- An undirected hop `(a)-[r]-(b)`: every relationship in its outgoing
orientation, then every relationship except self-loops in its incoming
orientation, so a self-loop is traversed once. The bound relationship is the
relationship itself in both orientations. -/
def expandBoth (G : PGraph α) (s : ExpandSpec) (r : BRow α) : List (BRow α) :=
  expandRow G { s with dir := .out } r ++ expandRow (dropLoops G) { s with dir := .inbound } r

def expandBothSupported (s : ExpandSpec) : Bool :=
  s.dir == .both && singleHop s && s.path.isNone && s.pathMaterialization == .none &&
  s.pathUpdate == .none && (s.targetMode == .bindNew || s.targetMode == .existing)

/-- Undirected walks of exactly `k` steps from node `n` through existing nodes,
using distinct relationships not in `used`; self-loops are traversed once per step. -/
def walksFromBoth (G : PGraph α) (s : ExpandSpec) : Nat → GNode α → List (GEdge α) →
    List (List (GEdge α) × GNode α)
  | 0, n, _ => [([], n)]
  | k + 1, n, used =>
      G.edges.flatMap (fun e =>
        if labelMatch s.relTypes e.type && e.srcLabel == n.label &&
            keyEq n.key e.src && !used.contains e then
          (G.nodes.filter fun x => x.label == e.dstLabel && keyEq e.dst x.key).flatMap
            fun x => (walksFromBoth G s k x (used ++ [e])).map fun w => (e :: w.1, w.2)
        else []) ++
      (dropLoops G).edges.flatMap (fun e =>
        if labelMatch s.relTypes e.type && e.dstLabel == n.label &&
            keyEq n.key e.dst && !used.contains e then
          (G.nodes.filter fun x => x.label == e.srcLabel && keyEq e.src x.key).flatMap
            fun x => (walksFromBoth G s k x (used ++ [e])).map fun w => (e :: w.1, w.2)
        else [])

/-- A bounded undirected variable-length hop `*min..max`. -/
def expandBothVar (G : PGraph α) (s : ExpandSpec) (r : BRow α) : List (BRow α) :=
  match r s.source, s.length.max with
  | .node n, some mx =>
    let hist := historyOf r s.history
    (List.range' s.length.min (mx + 1 - s.length.min)).flatMap fun k =>
      ((walksFromBoth G s k n hist).filter fun w => nodeLabelMatch s.targetLabels w.2).map fun w =>
        let r1 := match s.history with
          | some h => setB r h (.path (hist ++ w.1))
          | none => r
        setB r1 s.target (.node w.2)
  | _, _ => []

def expandBothVarSupported (s : ExpandSpec) : Bool :=
  s.dir == .both && !singleHop s && s.relBinding.isNone && s.path.isNone &&
  s.pathMaterialization == .none && s.pathUpdate == .none && s.targetMode == .bindNew &&
  s.length.max.isSome

/-- Walks of exactly `k` steps from node `n` through existing nodes, using
distinct relationships that are not in `used`. -/
def walksFrom (G : PGraph α) (s : ExpandSpec) : Nat → GNode α → List (GEdge α) →
    List (List (GEdge α) × GNode α)
  | 0, n, _ => [([], n)]
  | k + 1, n, used => G.edges.flatMap fun e =>
      if labelMatch s.relTypes e.type && (ends s.dir e).1.1 == n.label &&
          keyEq n.key (ends s.dir e).1.2 && !used.contains e then
        (G.nodes.filter fun x => x.label == (ends s.dir e).2.1 && keyEq (ends s.dir e).2.2 x.key).flatMap
          fun x => (walksFrom G s k x (used ++ [e])).map fun w => (e :: w.1, w.2)
      else []

/-- Unbounded variable-length trails `*min..`: trails of length `k` for
`min ≤ k ≤ G.edges.length` (since a trail cannot repeat any edge, no trail
exceeds `G.edges.length`). -/
def expandUnbounded (G : PGraph α) (s : ExpandSpec) (r : BRow α) : List (BRow α) :=
  match r s.source with
  | .node n =>
    let hist := historyOf r s.history
    let maxLen := G.edges.length
    (List.range' s.length.min (maxLen + 1 - s.length.min)).flatMap fun k =>
      ((walksFrom G s k n hist).filter fun w => nodeLabelMatch s.targetLabels w.2).map fun w =>
        let r1 := match s.history with
          | some h => setB r h (.path (hist ++ w.1))
          | none => r
        setB r1 s.target (.node w.2)
  | _ => []

/-- A variable-length hop `*min..max` or unbounded `*min..`: walks of each length in turn. -/
def expandVar (G : PGraph α) (s : ExpandSpec) (r : BRow α) : List (BRow α) :=
  match r s.source, s.length.max with
  | .node n, some mx =>
    let hist := historyOf r s.history
    (List.range' s.length.min (mx + 1 - s.length.min)).flatMap fun k =>
      ((walksFrom G s k n hist).filter fun w => nodeLabelMatch s.targetLabels w.2).map fun w =>
        let r1 := match s.history with
          | some h => setB r h (.path (hist ++ w.1))
          | none => r
        setB r1 s.target (.node w.2)
  | .node _, none => expandUnbounded G s r
  | _, _ => []

def applyRows (kind : ApplyKind) (l : BRow α) (outs : List String) (rs : List (BRow α)) :
    Option (List (BRow α)) :=
  match kind with
  | .inner => some (rs.map (merge l · outs))
  | .optional => some (if rs.isEmpty then [merge l emptyRow outs] else rs.map (merge l · outs))
  | .semi => some (if rs.isEmpty then [] else [l])
  | .anti => some (if rs.isEmpty then [l] else [])
  | .scalar => match rs with
    | [x] => some [merge l x outs]
    | _ => none

def projectRow (fs : List (String × Den α)) (r : BRow α) : BRow α :=
  fun b => match fs.find? (·.1 == b) with
    | some (_, f) => f r
    | none => .null

/-- An aggregate call over the rows of one group. -/
def aggG (kind : AggKind) (distinct : Bool) (arg : Option (Den α)) (rows : List (BRow α)) :
    Option (GVal α) :=
  match kind, arg with
  | .countRows, none => if distinct then none else some (.scalar (Scalar.ofNat rows.length))
  | .countRows, some f =>
    let vs := (rows.map f).filter (!·.isNull)
    some (.scalar (Scalar.ofNat (if distinct then (uniqueBy id vs).length else vs.length)))
  | .countDistinct, some f =>
    some (.scalar (Scalar.ofNat (uniqueBy id ((rows.map f).filter (!·.isNull))).length))
  | .sumOrZero, some f => if distinct then none else some (ofCell (aggCells .sum (rows.map (cellOf ∘ f))))
  | .avgOrNull, some f => if distinct then none else some (ofCell (aggCells .avg (rows.map (cellOf ∘ f))))
  | .minOrNull, some f => if distinct then none else some (ofCell (aggCells .min (rows.map (cellOf ∘ f))))
  | .maxOrNull, some f => if distinct then none else some (ofCell (aggCells .max (rows.map (cellOf ∘ f))))
  | .collectList, some f =>
    if distinct then none else some (ofCell (aggCells .collectList (rows.map (cellOf ∘ f))))
  | .collectNonNull, some f =>
    some (ofCell (aggCells (if distinct then .collectDistinct else .collect) (rows.map (cellOf ∘ f))))
  | _, _ => none

def denoteAggs : List AggCall → Option (List (String × AggKind × Bool × Option (Den α)))
  | [] => some []
  | a :: as => do
    let f ← match a.arg with
      | some e => (denote e).map some
      | none => some none
    let rest ← denoteAggs as
    pure ((a.alias, a.kind, a.distinct, f) :: rest)

def groupRow (gs : List (String × Den α)) (rep : BRow α) (vals : List (String × GVal α)) : BRow α :=
  fun b => match vals.find? (·.1 == b) with
    | some (_, v) => v
    | none => match gs.find? (·.1 == b) with
      | some (_, f) => f rep
      | none => .null

def aggregateRows (gs : List (String × Den α)) (as : List (String × AggKind × Bool × Option (Den α)))
    (rows : List (BRow α)) : Option (List (BRow α)) :=
  let groups := if gs.isEmpty then [rows] else groupBy (fun x => gs.map (·.2 x)) rows
  groups.mapM fun g => do
    let vals ← as.mapM fun a => (aggG a.2.1 a.2.2.1 a.2.2.2 g).map (a.1, ·)
    pure (groupRow gs (g.headD emptyRow) vals)

/-- Exactly one true predicate. An unknown can affect the answer unless
two definite matches already rule it out. -/
def singleTruth : List (Option Bool) → Option Bool
  | [] => some false
  | b :: bs => or3 (and3 b (not3 (bs.foldr or3 (some false))))
      (and3 (not3 b) (singleTruth bs))

def quantify (kind : QuantifierKind) (truths : List (Option Bool)) : Option (Option Bool) :=
  match kind with
  | .all => some (truths.foldr and3 (some true))
  | .any => some (truths.foldr or3 (some false))
  | .none => some (not3 (truths.foldr or3 (some false)))
  | .single => some (singleTruth truths)

/-- A quantified array is NULL when its input is NULL. Otherwise decisive
matches take precedence over unknown predicate values. -/
def arrayTruth (kind : QuantifierKind) (xs : List (Option Bool)) : Option Bool :=
  let hits := xs.filter (· == some true)
  let hasNull := xs.contains none
  match kind with
  | .all => if xs.contains (some false) then some false else if hasNull then none else some true
  | .any => if !hits.isEmpty then some true else if hasNull then none else some false
  | .none => if !hits.isEmpty then some false else if hasNull then none else some true
  | .single => if !(hits.drop 1).isEmpty then some false else if hasNull then none else some (!hits.isEmpty)

def sortKeys (ks : List (Den α × SortDir × NullsOrder)) (rows : List (BRow α)) : List (BRow α) :=
  sortBy (fun x y => cmpKeys (ks.map fun k => (k.2.1, k.2.2)) (ks.map fun k => cellOf (k.1 x))
    (ks.map fun k => cellOf (k.1 y)) == .lt) rows

def denoteSortKeys : List SortKey → Option (List (Den α × SortDir × NullsOrder))
  | [] => some []
  | k :: ks => do let f ← denote k.expr; let rest ← denoteSortKeys ks; pure ((f, k.dir, k.nulls) :: rest)

def eval (G : PGraph α) : Node → BRow α → Option (List (BRow α))
  | .graphOneRow, _ => some [emptyRow]
  | .graphCorrelate _, r => some [r]
  | .graphNodeScan _ b ls, _ =>
      some ((G.nodes.filter fun n => nodeLabelMatch ls n).map fun n => setB emptyRow b (.node n))
  | .graphExpand s input, r =>
      if expandSupported s then
        (eval G input r).map (·.flatMap (if singleHop s then expandRow G s else expandVar G s))
      else if expandBothSupported s then (eval G input r).map (·.flatMap (expandBoth G s))
      else if expandBothVarSupported s then (eval G input r).map (·.flatMap (expandBothVar G s))
      else none
  | .graphFilter c input, r => do
      let f ← denote c
      let rows ← eval G input r
      pure (rows.filter fun x => truthG (f x) == some true)
  | .graphProject mode items ep input, r =>
      if mode = .replaceScope ∧ ep = .propagateError then do
        let fs ← items.mapM fun it => (denote it.expr).map (it.alias, ·)
        let rows ← eval G input r
        pure (rows.map (projectRow fs))
      else none
  | .graphApply kind corr outs om left right, r =>
      if om = .null then do
        let ls ← eval G left r
        let parts ← ls.mapM fun l => do
          let rs ← eval G right (restrict l corr)
          applyRows kind l outs rs
        pure parts.flatten
      else none
  | .graphDistinct keys mode _ input, r =>
      if mode = .row then (eval G input r).map (uniqueBy fun x => keys.map x) else none
  | .graphSort keys input, r => do
      let ks ← denoteSortKeys keys
      let rows ← eval G input r
      pure (sortKeys ks rows)
  | .graphSlice offset fetch tail input, r =>
      if tail.isNone then
        (eval G input r).map fun rows => match fetch with
          | some n => (rows.drop offset).take n
          | none => rows.drop offset
      else none
  | .graphAggregate group aggs _ input, r => do
      let gs ← group.mapM fun it => (denote it.expr).map (it.alias, ·)
      let as ← denoteAggs aggs
      let rows ← eval G input r
      aggregateRows gs as rows
  | .graphCollect value distinct order alias input, r =>
      if order.isEmpty then do
        let f ← denote value
        let rows ← eval G input r
        let cells := rows.map (cellOf ∘ f)
        let cells := if distinct then uniqueBy id cells else cells
        pure [setB r alias (ofCell (aggCells .collectList cells))]
      else none
  | .graphUnwind (.list xs) b outer input, r => do
    let fs ← denoteAll xs
    let rows ← eval G input r
    pure (rows.flatMap fun x =>
      if outer && fs.isEmpty then [setB x b .null] else fs.map fun f => setB x b (f x))
  | .graphUnwind e b false input, r => do
    let f ← denote e
    let rows ← eval G input r
    pure (rows.flatMap fun x => ((cellOf (f x)).toList.flatMap Scalar.elements).map
      (fun v => setB x b (ofCell v)))
  | .graphUnwind .., _ => none
  | .graphQuantifier kind item (.list items) pred output input, r => do
      let fs ← denoteAll items
      let p ← denote pred
      let rows ← eval G input r
      rows.mapM fun x => do
        let res ← quantify kind (fs.map fun f => truthG (p (setB x item (f x))))
        pure (setB x output (ofCell (boolCell res)))
  | .graphQuantifier kind item inputExpr pred output input, r => do
    let f ← denote inputExpr
    let p ← denote pred
    let rows ← eval G input r
    pure (rows.map fun x =>
      let res := (cellOf (f x)).bind fun a =>
        arrayTruth kind ((Scalar.elements a).map fun c => truthG (p (setB x item (ofCell c))))
      setB x output (ofCell (boolCell res)))
  | .graphReturn _ _ _, _ => none
  | .graphUnion _ _ _ _, _ => none
  | .tableScan .., _ | .streamDedup .., _ | .streamTemporalJoin .., _
  | .streamIntervalJoin .., _ | .streamJoin .., _ | .streamWindowAgg .., _
  | .streamTopN .., _ | .streamMatchRecognize .., _ => none

def policySupported (p : Policy) : Bool :=
  p.language == .cypher && p.resultForm == .rowSet && p.multiplicity == .bag &&
  p.propertyMissing == .nullOnMissing && p.optionalMissing == .null

def runReturn (G : PGraph α) : Node → Option (List String × List (List (String × GVal α)))
  | .graphReturn fields .rowSet input =>
      (eval G input emptyRow).map fun rows => (fields, rows.map fun x => fields.map fun f => (f, x f))
  | _ => none

/-- Positional UNION ALL retains the names of its leftmost RETURN. -/
def runQuery (G : PGraph α) : Node → Option (List String × List (List (String × GVal α)))
  | .graphUnion all .byPosition l r => do
    let (fl, a) ← runQuery G l
    let (fr, b) ← runQuery G r
    if fl.length = fr.length then
      let rows := a ++ b.map fun row => fl.zip (row.map (·.2))
      pure (fl, if all then rows else uniqueBy id rows)
    else none
  | root => runReturn G root

def run (G : PGraph α) (p : Plan) : Option (List (List (String × GVal α))) :=
  if policySupported p.policy then (runQuery G p.root).map (·.2) else none

end

end CypherLean
