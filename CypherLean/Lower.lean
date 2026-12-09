import CypherLean.GraphSemantics
import CypherLean.Output
import CypherLean.Sql.Traverse

/-!
# Graph IR → SQL IR

The production lowerer. It is compositional: every Graph IR operator extends
a fragment of the SELECT being built (FROM items, WHERE conjuncts, and the
place of each graph binding), so arbitrary chains of hops, filters, applies,
projections and aggregations lower without special cases.

All planning decisions are made here:
* a label or relationship type names exactly one mapping;
* a hop joins its edge table and, for a fresh target, the target table, with
  key equalities in `WHERE`; relationship uniqueness compares edge ids;
* `OPTIONAL MATCH` becomes `LEFT JOIN (…) ON …` holding the optional part's
  conditions; `EXISTS`/`NOT EXISTS` become correlated subqueries;
* pattern comprehensions become correlated `array_agg` subqueries;
* aggregation (and `WITH` over it) becomes a `GROUP BY` derived table;
* `RETURN`, `DISTINCT`, `ORDER BY`, `SKIP`/`LIMIT`, `UNION ALL` form the final query.
-/

namespace CypherLean

open GraphIR

/-- The mapping a relationship comes from. -/
inductive RelMapping where
  | table (em : EdgeMapping)
  | computed (ce : ComputedEdge)
  deriving DecidableEq

/-- Where a graph binding lives in SQL. `pre` prefixes column names of a
binding stored inside a derived table. -/
inductive Slot where
  | node (lvl pos : Nat) (nm : NodeMapping) (pre : String)
  /-- A relationship: its property reads and its identity. -/
  | rel (r : RelMapping) (props : List (String × Sql.Expr)) (id : List Sql.Expr)
  | val (e : Sql.Expr)
  /-- Relationships already traversed in this pattern: mapping and identity. -/
  | path (edges : List (RelMapping × List Sql.Expr))
  /-- A binding the lowerer does not track; any use fails to lower. -/
  | untracked

abbrev Ctx := List (String × Slot)

def ctxLookup (ctx : Ctx) (b : String) : Except String Slot :=
  match ctx.find? (·.1 == b) with
  | some (_, v) => .ok v
  | none => .error s!"unbound variable {b}"

structure Frag where
  froms : List Sql.From
  conds : List Sql.Expr
  ctx : Ctx

export Sql (width width_append)

def Slot.scoped (k w : Nat) : Slot → Bool
  | .node l p _ _ => l != k || p < w
  | .rel _ props id => Sql.exprsScoped k w k (props.map (·.2)) && Sql.exprsScoped k w k id
  | .val e => e.scoped k w k
  | .path es => es.all fun p => Sql.exprsScoped k w k p.2
  | .untracked => true

/-- Everything `F` refers to at level `k` lies below position `w`, so it keeps
its meaning when more FROM items are appended. -/
def Frag.scoped (k w : Nat) (F : Frag) : Bool :=
  Sql.exprsScoped k w k F.conds && F.ctx.all fun p => p.2.scoped k w

def eqCols (l₁ p₁ : Nat) (pre₁ : String) (c₁ : List String) (l₂ p₂ : Nat) (pre₂ : String)
    (c₂ : List String) : List Sql.Expr :=
  (c₁.zip c₂).map fun p => .cmp .eq (.col l₁ p₁ (pre₁ ++ p.1)) (.col l₂ p₂ (pre₂ ++ p.2))

def conjE : List Sql.Expr → Sql.Expr
  | [] => .lit (.bool true)
  | [e] => e
  | e :: es => .and e (conjE es)

/-- `p₁ AND (p₂ AND … TRUE)`: three-valued conjunction of every element. -/
def andAll (ps : List Sql.Expr) : Sql.Expr := ps.foldr (fun p acc => .and p acc) (.lit (.bool true))

/-- `p₁ OR (p₂ OR … FALSE)`. -/
def orAll (ps : List Sql.Expr) : Sql.Expr := ps.foldr (fun p acc => .or p acc) (.lit (.bool false))

def disjE : List Sql.Expr → Sql.Expr
  | [] => .lit (.bool false)
  | [e] => e
  | e :: es => .or e (disjE es)

/-! ## Expressions -/

def propCol (props : List (String × String)) (name : String) (what : String) : Except String String := do
  let p ← findUnique props (·.1 == name) s!"property {what}.{name}"
  pure p.2

def eqExprs (a b : List Sql.Expr) : List Sql.Expr := (a.zip b).map fun p => .cmp .eq p.1 p.2

/-- `a = b` / `a <> b` on two node bindings. Nodes of one mapping are equal
exactly when their keys are (keys are unique and non-NULL in a valid
database); nodes of different labels are never equal. A NULL binding (all key
columns NULL) gives NULL. -/
def nodeCmpSql (op : CmpOp) (nm₁ nm₂ : NodeMapping) (k₁ k₂ : List Sql.Expr) : Except String Sql.Expr :=
  if op = .eq ∨ op = .ne then
    if nm₁ = nm₂ then do
      ensure (!nm₁.key.isEmpty) "node mapping without key"
      let e := conjE (eqExprs k₁ k₂)
      pure (if op = .eq then e else .not e)
    else if nm₁.label ≠ nm₂.label then
      match k₁, k₂ with
      | a :: _, b :: _ => pure (.caseWhen [(.or (.isNull a) (.isNull b), .lit .null)] (.lit (.bool (op = .ne))))
      | _, _ => throw "node mapping without key"
    else throw "two node mappings share a label"
  else throw "only = and <> compare nodes"

/-- Comparison calls whose two arguments are node bindings. -/
def nodeCmp (ctx : Ctx) (name : String) (args : List Expr) : Option (Except String Sql.Expr) :=
  match cmpOfCall name, args with
  | some op, [.binding x, .binding y] =>
    match ctxLookup ctx x, ctxLookup ctx y with
    | .ok (.node l₁ p₁ nm₁ pre₁), .ok (.node l₂ p₂ nm₂ pre₂) =>
      some (nodeCmpSql op nm₁ nm₂ (nm₁.key.map fun c => .col l₁ p₁ (pre₁ ++ c))
        (nm₂.key.map fun c => .col l₂ p₂ (pre₂ ++ c)))
    | _, _ => none
  | _, _ => none

/-- SQL predicate testing whether a node row of `nm` has label `lbl`. -/
def singleLabelSql (nm : NodeMapping) (lvl pos : Nat) (pre : String) (lbl : String) : Sql.Expr :=
  if lbl == nm.label then .lit (.bool true)
  else match nm.subtypes with
    | none => .lit (.bool false)
    | some sub =>
      disjE ((sub.values.filter (·.1 == lbl)).map fun (_, val) =>
        .cmp .eq (.col lvl pos (pre ++ sub.column)) (.lit (.string val)))

/-- SQL predicate testing whether a node row of `nm` satisfies `LabelExpr`. -/
def labelExprSql (nm : NodeMapping) (lvl pos : Nat) (pre : String) : LabelExpr → Sql.Expr
  | .any => .lit (.bool true)
  | .anyOf ls => disjE (ls.map (singleLabelSql nm lvl pos pre))
  | .allOf ls => conjE (ls.map (singleLabelSql nm lvl pos pre))
  | .not l => .caseWhen [(labelExprSql nm lvl pos pre l, .lit (.bool false))] (.lit (.bool true))

/-- Extra SQL filter conditions needed to enforce `ls` on a node of `nm`.
Returns `[]` whenever `nm` has no subtypes (so mappings without subtypes emit identical SQL). -/
def labelConds (nm : NodeMapping) (lvl pos : Nat) (pre : String) (ls : LabelExpr) : List Sql.Expr :=
  if nm.subtypes.isNone then []
  else match labelExprSql nm lvl pos pre ls with
    | .lit (.bool true) => []
    | e => [e]

/-- `cypher_has_label(v, 'L')` on a node binding. Returns NULL when the node is NULL. -/
def hasLabelExpr (ctx : Ctx) (name : String) (args : List Expr) : Option (Except String Sql.Expr) :=
  match name, args with
  | "cypher_has_label", [.binding b, .lit (.string lbl)] =>
    some do
      match ← ctxLookup ctx b with
      | .node l p nm pre =>
        match nm.key with
        | c :: _ =>
          pure (.caseWhen [(.isNull (.col l p (pre ++ c)), .lit .null),
            (singleLabelSql nm l p pre lbl, .lit (.bool true))] (.lit (.bool false)))
        | [] => throw "node mapping without key"
      | _ => throw s!"{b} is not a node"
  | _, _ => none

mutual
/-- A scalar-valued expression. -/
def lowerExpr (ctx : Ctx) : Expr → Except String Sql.Expr
  | .lit l => .ok (.lit l)
  | .binding b => do
    match ← ctxLookup ctx b with
    | .val e => pure e
    | _ => throw s!"{b} is not a scalar value"
  | .property b name .nullOnMissing => do
    match ← ctxLookup ctx b with
    | .node l p nm pre =>
      if (nm.properties.filter (·.1 == name)).isEmpty then pure (.lit .null)
      else do
        let c ← propCol nm.properties name nm.label
        pure (.col l p (pre ++ c))
    | .rel _ props _ => do let p ← findUnique props (·.1 == name) s!"relationship property {name}"; pure p.2
    | .val e =>
      pure (.caseWhen [(.isNull e, .lit .null)] (.fn "property" [e, .lit (.string name)]))
    | _ => throw s!"{b} has no properties"
  | .property _ _ _ => .error "only NullOnMissing property reads are supported"
  | .call name args => match hasLabelExpr ctx name args with
    | some r => r
    | none => match nodeCmp ctx name args with
      | some r => r
      | none => do
        let xs ← lowerAll ctx args
        match callKind name xs.length, xs with
        | some (.cmp op), [a, b] => pure (.cmp op a b)
        | some .orderKey, [a] => pure a
        | some .size, [a] => pure (.size a)
        | some .abs, [a] => pure (.abs a)
        | some .mod, [a, b] => pure (.arith .mod a b)
        | some (.fn fnName), xs => pure (.fn fnName xs)
        | _, _ => throw s!"unsupported function {name}"
  | .binary op a b => do
    let x ← lowerExpr ctx a; let y ← lowerExpr ctx b
    match cmpOfBinary op, arithOfBinary op, op with
    | some c, _, _ => pure (.cmp c x y)
    | _, some ar, _ => pure (.arith ar x y)
    | _, _, .and => pure (.and x y)
    | _, _, .or => pure (.or x y)
    | _, _, _ => throw "unsupported operator"
  | .stringPredicate op a b => do
    let x ← lowerExpr ctx a; let y ← lowerExpr ctx b
    pure (.strPred op x y)
  | .not a => do let x ← lowerExpr ctx a; pure (.not x)
  | .isNull a => do let x ← lowerPresence ctx a; pure (.isNull x)
  | .isNotNull a => do let x ← lowerPresence ctx a; pure (.isNotNull x)
  | .caseWhen arms d => do
    let xs ← lowerArms ctx arms
    let y ← lowerOpt ctx d
    pure (.caseWhen xs y)
  | .list xs => do pure (.array (← lowerAll ctx xs))

/-- For `IS [NOT] NULL`: a node or relationship binding is present when its
key (or id) is; otherwise the scalar itself. -/
def lowerPresence (ctx : Ctx) : Expr → Except String Sql.Expr
  | .binding b => do
    match ← ctxLookup ctx b with
    | .node l p nm pre => match nm.key with
      | c :: _ => pure (.col l p (pre ++ c))
      | [] => throw "node mapping without key"
    | .rel _ _ id => match id with
      | c :: _ => pure c
      | [] => throw "relationship without id"
    | .val e => pure e
    | _ => throw s!"{b} cannot be tested for NULL"
  | e => lowerExpr ctx e

def lowerAll (ctx : Ctx) : List Expr → Except String (List Sql.Expr)
  | [] => .ok []
  | e :: es => do let x ← lowerExpr ctx e; let xs ← lowerAll ctx es; pure (x :: xs)

def lowerOpt (ctx : Ctx) : Option Expr → Except String Sql.Expr
  | some e => lowerExpr ctx e
  | none => .ok (.lit .null)

def lowerArms (ctx : Ctx) : List (Expr × Expr) → Except String (List (Sql.Expr × Sql.Expr))
  | [] => .ok []
  | (c, v) :: rest => do
    let x ← lowerExpr ctx c; let y ← lowerExpr ctx v; let xs ← lowerArms ctx rest
    pure ((x, y) :: xs)
end

/-! ## Hops -/

def subtypeCols (nm : NodeMapping) : List String :=
  match nm.subtypes with
  | none => []
  | some sub => [sub.column]

def nodeCols (nm : NodeMapping) : List String :=
  uniqueBy id (nm.key ++ nm.properties.map (·.2) ++ subtypeCols nm)

def nearFar (dir : Direction) (em : EdgeMapping) : (String × List String) × (String × List String) :=
  match dir with
  | .inbound => ((em.targetLabel, em.targetKey), (em.sourceLabel, em.sourceKey))
  | _ => ((em.sourceLabel, em.sourceKey), (em.targetLabel, em.targetKey))

def checkKeys (left right : List String) (what : String) : Except String Unit := do
  ensure (!left.isEmpty && left.length == right.length) s!"key arity mismatch at {what}"

def historyEdges (ctx : Ctx) : Option String → Except String (List (RelMapping × List Sql.Expr))
  | none => .ok []
  | some h => match ctx.find? (·.1 == h) with
    | some (_, .path es) => .ok es
    | some _ => .error s!"{h} is not a relationship history"
    | none => .ok []

/-- `NOT (e₁.id = e₂.id)` for each earlier relationship of the same mapping;
relationships of different mappings are always distinct. -/
def distinctFrom (r : RelMapping) (id : List Sql.Expr) (prior : List (RelMapping × List Sql.Expr)) :
    List Sql.Expr :=
  (prior.filter fun p => p.1 == r).map fun p => .not (conjE (eqExprs id p.2))

def nodeKey (lvl pos : Nat) (nm : NodeMapping) (pre : String) : List Sql.Expr :=
  nm.key.map fun c => .col lvl pos (pre ++ c)

def cols (lvl pos : Nat) (pre : String) (cs : List String) : List Sql.Expr :=
  cs.map fun c => .col lvl pos (pre ++ c)

mutual
/-- A computed-relationship expression with each side read from SQL. -/
def lowerP (src tgt : String → Sql.Expr) : PExpr → Sql.Expr
  | .col .source c => src c
  | .col .target c => tgt c
  | .lit l => .lit l
  | .cmp op a b => .cmp op (lowerP src tgt a) (lowerP src tgt b)
  | .arith op a b => .arith op (lowerP src tgt a) (lowerP src tgt b)
  | .abs a => .abs (lowerP src tgt a)
  | .and a b => .and (lowerP src tgt a) (lowerP src tgt b)
  | .or a b => .or (lowerP src tgt a) (lowerP src tgt b)
  | .not a => .not (lowerP src tgt a)
  | .fn name args => .fn name.toLower (lowerPList src tgt args)

def lowerPList (src tgt : String → Sql.Expr) : List PExpr → List Sql.Expr
  | [] => []
  | e :: es => lowerP src tgt e :: lowerPList src tgt es
end

mutual
/-- The endpoint columns a computed-relationship expression reads on one side. -/
def PExpr.reads (side : Side) : PExpr → List String
  | .col s c => if s = side then [c] else []
  | .lit _ => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b => a.reads side ++ b.reads side
  | .abs a | .not a => a.reads side
  | .fn _ args => PExpr.readsList side args

def PExpr.readsList (side : Side) : List PExpr → List String
  | [] => []
  | e :: es => e.reads side ++ PExpr.readsList side es
end

def ComputedEdge.exprs (ce : ComputedEdge) : List PExpr :=
  ce.predicate :: ce.properties.map (·.2) ++ ce.orderBy.map (·.1)

/-- Every column read on `side` is a column of that endpoint's node. -/
def readsWithin (ce : ComputedEdge) (side : Side) (nm : NodeMapping) : Bool :=
  ce.exprs.all fun p => (p.reads side).all (· ∈ nodeCols nm)

def RelMapping.ends : RelMapping → (String × String)
  | .table em => (em.sourceLabel, em.targetLabel)
  | .computed ce => (ce.sourceLabel, ce.targetLabel)

def RelMapping.type : RelMapping → String
  | .table em => em.relationship
  | .computed ce => ce.relationship

def nearFarLabels (dir : Direction) (r : RelMapping) : String × String :=
  match dir with
  | .inbound => (r.ends.2, r.ends.1)
  | _ => (r.ends.1, r.ends.2)

/-- Every relationship mapping, table-backed then computed. -/
def relList (m : Mapping) : List RelMapping := m.edges.map .table ++ m.computed.map .computed

def okRel (m : Mapping) (s : ExpandSpec) (nearLabel : String) (r : RelMapping) : Bool :=
  labelMatch s.relTypes r.type && (nearFarLabels s.dir r).1 == nearLabel &&
    m.nodes.any (fun nm => nm.label == (nearFarLabels s.dir r).2 && nm.canMatch s.targetLabels)

/-- The one mapping (table-backed or computed) a hop can traverse. -/
def relMapping (m : Mapping) (s : ExpandSpec) (nearLabel : String) : Except String RelMapping :=
  match (relList m).filter (okRel m s nearLabel) with
  | [r] => .ok r
  | [] => .error s!"missing relationship mapping from {nearLabel}"
  | _ => .error s!"ambiguous relationship mapping from {nearLabel}"

/-- Where the hop lands: an existing node slot, or a fresh node table. -/
def farNode (m : Mapping) (F : Frag) (s : ExpandSpec) (farLabel : String) (lvl pos : Nat) :
    Except String (Option (Nat × Nat × NodeMapping × String)) := do
  if s.targetMode = .existing then
    match ← ctxLookup F.ctx s.target with
    | .node l p nm pre => do
      ensure (nm.label == farLabel) s!"{s.target} cannot be an endpoint of this relationship"
      pure (some (l, p, nm, pre))
    | _ => throw s!"{s.target} is not a node"
  else
    let nm ← findUnique m.nodes (fun nm => nm.label == farLabel) s!"node mapping for {farLabel}"
    pure (some (lvl, pos, nm, ""))

def bindHop (s : ExpandSpec) (ctx : Ctx) (prior : List (RelMapping × List Sql.Expr))
    (r : RelMapping) (props : List (String × Sql.Expr)) (id : List Sql.Expr) : Ctx :=
  let ctx := match s.relBinding with
    | some b => (b, .rel r props id) :: ctx
    | none => ctx
  match s.history with
  | some h => (h, .path (prior ++ [(r, id)])) :: ctx
  | none => ctx

def lowerSingleHop (m : Mapping) (lvl base : Nat) (F : Frag) (s : ExpandSpec)
    (sl sp : Nat) (snm : NodeMapping) (spre : String) : Except String Frag := do
  let r ← relMapping m s snm.label
  let farLabel := (nearFarLabels s.dir r).2
  let prior ← historyEdges F.ctx s.history
  let srcKey := nodeKey sl sp snm spre
  let fresh := s.targetMode != .existing
  match r with
  | .table em => do
    let (near, far) := match s.dir with
      | .inbound => (em.targetKey, em.sourceKey)
      | _ => (em.sourceKey, em.targetKey)
    let e := base + width F.froms
    let some (tl, tp, tnm, tpre) ← farNode m F s farLabel lvl (e + 1) | throw "no target"
    checkKeys snm.key near "relationship source"
    checkKeys far tnm.key "relationship target"
    ensure (em.properties.map (·.1)).Nodup "duplicate relationship property"
    let id := cols lvl e "" em.id
    let conds := eqExprs srcKey (cols lvl e "" near) ++ distinctFrom r id prior ++
      eqExprs (cols lvl e "" far) (nodeKey tl tp tnm tpre) ++ labelConds tnm tl tp tpre s.targetLabels
    let ctx := bindHop s F.ctx prior r (em.properties.map fun p => (p.1, .col lvl e p.2)) id
    pure ⟨F.froms ++ [.item (.table em.table)] ++ (if fresh then [.item (.table tnm.table)] else []),
      F.conds ++ conds, if fresh then (s.target, .node tl tp tnm tpre) :: ctx else ctx⟩
  | .computed ce => do
    let srcSide (sc tc : String → Sql.Expr) := if s.dir = .inbound then (tc, sc) else (sc, tc)
    ensure (ce.properties.map (·.1)).Nodup "duplicate relationship property"
    ensure (!snm.key.isEmpty) "relationship source needs a key"
    if ce.orderBy.isEmpty && ce.limit.isNone then do
      let f := base + width F.froms
      let some (tl, tp, tnm, tpre) ← farNode m F s farLabel lvl f | throw "no target"
      ensure (!tnm.key.isEmpty) "relationship target needs a key"
      let (sNm, tNm) := if s.dir = .inbound then (tnm, snm) else (snm, tnm)
      ensure (readsWithin ce .source sNm && readsWithin ce .target tNm)
        "computed relationship reads a column outside its endpoints' mappings"
      let (a, b) := srcSide (fun c => .col sl sp (spre ++ c)) (fun c => .col tl tp (tpre ++ c))
      let id := if s.dir = .inbound then nodeKey tl tp tnm tpre ++ srcKey else srcKey ++ nodeKey tl tp tnm tpre
      -- a computed property reads NULL when the relationship is absent (null-extended)
      let present := conjE (id.map Sql.Expr.isNotNull)
      let ctx := bindHop s F.ctx prior r
        (ce.properties.map fun p => (p.1, .caseWhen [(present, lowerP a b p.2)] (.lit .null))) id
      -- both endpoints exist (a NULL endpoint has no relationships)
      pure ⟨F.froms ++ (if fresh then [.item (.table tnm.table)] else []),
        F.conds ++ (id.map Sql.Expr.isNotNull ++ [lowerP a b ce.predicate]) ++ distinctFrom r id prior ++
          labelConds tnm tl tp tpre s.targetLabels,
        if fresh then (s.target, .node tl tp tnm tpre) :: ctx else ctx⟩
    else do
      ensure (fresh && s.dir == .out) "ranked relationships are only supported outgoing to a fresh target"
      ensure (readsWithin ce .source snm) "computed relationship reads a column outside its source mapping"
      let tnm ← findUnique m.nodes (fun nm => nm.label == farLabel) s!"node mapping for {farLabel}"
      ensure tnm.subtypes.isNone "ranked relationships do not support subtype target labels"
      let f := base + width F.froms
      let tcol (c : String) : Sql.Expr := .col (lvl + 1) 0 c
      let scol (c : String) : Sql.Expr := .col sl sp (spre ++ c)
      let tcols := nodeCols tnm
      let items := tcols.map (fun c => (tcol c, "t." ++ c)) ++
        ce.properties.map (fun p => (lowerP scol tcol p.2, "e." ++ p.1)) ++
        (ce.orderBy.zip (List.range ce.orderBy.length)).map fun p => (lowerP scol tcol p.1.1, s!"k{p.2}")
      let ord := (List.range ce.orderBy.length).zip ce.orderBy |>.map fun p =>
        (tcols.length + ce.properties.length + p.1, p.2.2, NullsOrder.last)
      ensure (items.map (·.2)).Nodup "duplicate column in ranked relationship"
      let q := Sql.Select.mk false items [.item (.table tnm.table)] [lowerP scol tcol ce.predicate]
        none ord 0 ce.limit
      let id := srcKey ++ nodeKey lvl f tnm "t."
      let ctx := bindHop s F.ctx prior r (ce.properties.map fun p => (p.1, .col lvl f ("e." ++ p.1))) id
      pure ⟨F.froms ++ [.item (.lateral q)], F.conds ++ (srcKey.map Sql.Expr.isNotNull ++ distinctFrom r id prior),
        (s.target, .node lvl f tnm "t.") :: ctx⟩

mutual
/-- Columns only from levels below `n`, no subqueries, no aggregates: the value
does not change when deeper levels are pushed. -/
def Sql.Expr.levelsBelow (n : Nat) : Sql.Expr → Bool
  | .col l _ _ => l < n
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => a.levelsBelow n && b.levelsBelow n
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => a.levelsBelow n
  | .caseWhen arms d => levelsBelowArms n arms && d.levelsBelow n
  | .array xs | .fn _ xs => belowValues n xs
  | _ => false
def belowValues (n : Nat) : List Sql.Expr → Bool
  | [] => true
  | x :: xs => x.levelsBelow n && belowValues n xs
def levelsBelowArms (n : Nat) : List (Sql.Expr × Sql.Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.levelsBelow n && v.levelsBelow n && levelsBelowArms n rest
end

/-- Conditions of one step of a walk at query level `l`: the relationship row
(position 0) leaves the node in slot `(sl, sp, nm, pre)`, the node row
(position 1) is its far end, and the relationship is not one already used. -/
def walkConds (em : EdgeMapping) (near far : List String) (tnm : NodeMapping) (l sl sp : Nat) (nm : NodeMapping)
    (pre : String) (prior : List (RelMapping × List Sql.Expr)) : List Sql.Expr :=
  eqExprs (nodeKey sl sp nm pre) (cols l 0 "" near) ++ eqExprs (cols l 0 "" far) (nodeKey l 1 tnm "") ++
    distinctFrom (.table em) (cols l 0 "" em.id) prior

/-- Walks of `k + 1` steps as a query at level `l`: the first step, then the rest
of the walk in a LATERAL subquery. Returns the last node as `t.<column>`. -/
def walkQ (em : EdgeMapping) (near far : List String) (tnm : NodeMapping) :
    Nat → Nat → Nat → Nat → NodeMapping → String → List (RelMapping × List Sql.Expr) → Sql.Select
  | 0, l, sl, sp, nm, pre, prior =>
    .mk false ((nodeCols tnm).map fun c => (.col l 1 c, "t." ++ c))
      [.item (.table em.table), .item (.table tnm.table)] (walkConds em near far tnm l sl sp nm pre prior)
      none [] 0 none
  | k + 1, l, sl, sp, nm, pre, prior =>
    .mk false ((nodeCols tnm).map fun c => (.col l 2 ("t." ++ c), "t." ++ c))
      [.item (.table em.table), .item (.table tnm.table),
        .item (.lateral (walkQ em near far tnm k (l + 1) l 1 tnm "" (prior ++ [(.table em, cols l 0 "" em.id)])))]
      (walkConds em near far tnm l sl sp nm pre prior) none [] 0 none

/-- A zero-step walk exposes the source itself. A null-extended binding
has no source node and therefore contributes no walk. -/
def walkLength (em : EdgeMapping) (near far : List String) (tnm : NodeMapping) (k l sl sp : Nat)
    (nm : NodeMapping) (pre : String) (prior : List (RelMapping × List Sql.Expr)) : Sql.Select :=
  match k with
  | 0 => .mk false ((nodeCols tnm).map fun c => (.col sl sp (pre ++ c), "t." ++ c))
      [] [.isNotNull (.col sl sp (pre ++ nm.key.headD ""))] none [] 0 none
  | k+1 => walkQ em near far tnm k l sl sp nm pre prior

/-- Empty walk with the target table's column names and types. -/
def emptyWalk (tnm : NodeMapping) (lvl : Nat) : Sql.Select :=
  .mk false ((nodeCols tnm).map fun c => (.col lvl 0 c, "t." ++ c))
    [.item (.table tnm.table)] [.lit (.bool false)] none [] 0 none

/-- Lower variable-length trails, clipping disjoint-label trails to depth one. -/
def lowerVarHop (m : Mapping) (lvl base : Nat) (F : Frag) (s : ExpandSpec)
    (sl sp : Nat) (snm : NodeMapping) (spre : String) : Except String Frag := do
  let .table em ← relMapping m s snm.label | throw "variable-length hops need a table relationship"
  ensure (decide ((relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em]))
    "a variable-length hop's relationship type must name exactly one mapping"
  let (nearL, farL) := nearFarLabels s.dir (.table em)
  let (near, far) := match s.dir with
    | .inbound => (em.targetKey, em.sourceKey)
    | _ => (em.sourceKey, em.targetKey)
  let tnm ← findUnique m.nodes (fun nm => nm.label == farL) s!"node mapping for {farL}"
  checkKeys far tnm.key "relationship target"
  checkKeys snm.key near "relationship source"
  let prior ← historyEdges F.ctx s.history
  ensure (prior.all fun p => p.2.all (·.levelsBelow (lvl + 1)))
    "relationship history must come from enclosing rows"
  ensure (sl ≤ lvl) "internal: hop source below its query level"
  let f := base + width F.froms
  let ctx := match s.history with
    | some h => (h, Slot.untracked) :: F.ctx
    | none => F.ctx
  if nearL == farL then
    ensure (s.length.min != 0 || snm == tnm) "a zero-length branch needs the source and target node mapping to agree"
    checkKeys near tnm.key "relationship source"
    match s.length.max with
    | some mx => do
      let lengths := List.range' s.length.min (mx + 1 - s.length.min)
      let names := (nodeCols tnm).map ("t." ++ ·)
      let q ← match lengths.map (fun k => walkLength em near far tnm k (lvl + 1) sl sp snm spre prior) with
        | [] => throw "empty length range"
        | c :: cs => pure (cs.foldl (fun acc x => Sql.Select.unionAll names acc x) c)
      pure ⟨F.froms ++ [.item (.lateral q)], F.conds ++ labelConds tnm lvl f "t." s.targetLabels,
        (s.target, .node lvl f tnm "t.") :: ctx⟩
    | none => do
      ensure (!em.id.isEmpty) "unbounded variable-length hops require a relationship id"
      let srcKey := nodeKey sl sp snm spre
      let srcCols := (nodeCols tnm).map fun c => ("t." ++ c, Sql.Expr.col sl sp (spre ++ c))
      let priorIds := (prior.filter fun p => p.1 == .table em).map (·.2)
      let item := Sql.Item.recTrail em.table near far em.id tnm.table tnm.key (nodeCols tnm)
        s.length.min srcKey srcCols priorIds []
      pure ⟨F.froms ++ [.item item], F.conds ++ labelConds tnm lvl f "t." s.targetLabels,
        (s.target, .node lvl f tnm "t.") :: ctx⟩
  else
    ensure (s.length.min != 0 || !snm.canMatch s.targetLabels)
      "a zero-length branch needs the source and target node mapping to agree"
    let item := if s.length.min ≤ 1 && s.length.max.all (1 ≤ ·) then
      .lateral (walkLength em near far tnm 1 (lvl + 1) sl sp snm spre prior)
    else .derived (emptyWalk tnm lvl)
    pure ⟨F.froms ++ [.item item], F.conds ++ labelConds tnm lvl f "t." s.targetLabels,
      (s.target, .node lvl f tnm "t.") :: ctx⟩

def lowerExpandOne (m : Mapping) (lvl base : Nat) (F : Frag) (s : ExpandSpec) : Except String Frag := do
  ensure (expandSupported s) "unsupported expansion (direction, path value, or length)"
  ensure (F.scoped lvl (base + width F.froms)) "internal: fragment refers past its FROM items"
  ensure (m.nodes.map (·.label)).Nodup "two node mappings share a label"
  match ← ctxLookup F.ctx s.source with
  | .node sl sp snm spre =>
    if singleHop s then lowerSingleHop m lvl base F s sl sp snm spre
    else lowerVarHop m lvl base F s sl sp snm spre
  | _ => throw s!"{s.source} is not a node"

/-! ## Undirected hops -/

/-- Identity and property columns an undirected edge row carries, as `i.<c>`. -/
def bothCarried (em : EdgeMapping) : List String := uniqueBy id (em.id ++ em.properties.map (·.2))

def bothNames (em : EdgeMapping) : List String :=
  em.sourceKey ++ em.targetKey ++ (bothCarried em).map ("i." ++ ·)

/-- One orientation of a relationship table: `near` columns under the source
key names, `far` columns under the target key names. -/
def bothBranch (em : EdgeMapping) (lvl : Nat) (near far : List String) (filter : List Sql.Expr) : Sql.Select :=
  .mk false ((near.zip em.sourceKey).map (fun p => (.col lvl 0 p.1, p.2)) ++
      (far.zip em.targetKey).map (fun p => (.col lvl 0 p.1, p.2)) ++
      (bothCarried em).map fun c => (.col lvl 0 c, "i." ++ c))
    [.item (.table em.table)] filter none [] 0 none

/-- `TRUE` unless the relationship is a self-loop (`source key = target key`). -/
def notLoop (em : EdgeMapping) (lvl : Nat) : Sql.Expr :=
  .caseWhen [(conjE (eqExprs (cols lvl 0 "" em.sourceKey) (cols lvl 0 "" em.targetKey)), .lit (.bool false))]
    (.lit (.bool true))

/-- Both orientations of a relationship table; self-loops appear once. -/
def bothEdges (em : EdgeMapping) (lvl : Nat) : Sql.Select :=
  .unionAll (bothNames em) (bothBranch em lvl em.sourceKey em.targetKey [])
    (bothBranch em lvl em.targetKey em.sourceKey [notLoop em lvl])

/-- `(a)-[r:R]-(b)` over a table relationship between nodes of one label: an
outgoing hop over `bothEdges`, whose rows carry the relationship's identity. -/
def lowerBothHop (m : Mapping) (lvl base : Nat) (F : Frag) (s : ExpandSpec) : Except String Frag := do
  ensure (F.scoped lvl (base + width F.froms)) "internal: fragment refers past its FROM items"
  ensure (m.nodes.map (·.label)).Nodup "two node mappings share a label"
  match ← ctxLookup F.ctx s.source with
  | .node sl sp snm spre => do
    let .table em ← relMapping m { s with dir := .out } snm.label
      | throw "undirected hops need a table relationship"
    let r₂ ← relMapping m { s with dir := .inbound } snm.label
    ensure (decide (r₂ = .table em)) "an undirected hop must name one relationship mapping"
    ensure (em.sourceLabel == em.targetLabel) "undirected hops need a relationship between nodes of one label"
    ensure (bothNames em).Nodup "undirected hop: relationship columns collide"
    ensure (em.sourceKey.length == em.targetKey.length) "key arity mismatch at undirected relationship"
    let prior ← historyEdges F.ctx s.history
    let e := base + width F.froms
    let some (tl, tp, tnm, tpre) ← farNode m F s em.targetLabel lvl (e + 1) | throw "no target"
    checkKeys snm.key em.sourceKey "relationship source"
    checkKeys em.targetKey tnm.key "relationship target"
    ensure (em.properties.map (·.1)).Nodup "duplicate relationship property"
    let id := cols lvl e "i." em.id
    let conds := eqExprs (nodeKey sl sp snm spre) (cols lvl e "" em.sourceKey) ++ distinctFrom (.table em) id prior ++
      eqExprs (cols lvl e "" em.targetKey) (nodeKey tl tp tnm tpre) ++ labelConds tnm tl tp tpre s.targetLabels
    let ctx := bindHop s F.ctx prior (.table em) (em.properties.map fun p => (p.1, .col lvl e ("i." ++ p.2))) id
    let fresh := s.targetMode != .existing
    pure ⟨F.froms ++ [.item (.derived (bothEdges em lvl))] ++ (if fresh then [.item (.table tnm.table)] else []),
      F.conds ++ conds, if fresh then (s.target, .node tl tp tnm tpre) :: ctx else ctx⟩
  | _ => throw s!"{s.source} is not a node"

/-- A functional first hop from the scanned node row, followed by a
self-label recursive mapping. The first edge's key is the source primary key. -/
def splitTrailShape (s : ExpandSpec) (nm : NodeMapping) (first tail : EdgeMapping) : Bool :=
  let a := nearFarLabels s.dir (.table first)
  let b := nearFarLabels s.dir (.table tail)
  let near := if s.dir = .inbound then first.targetKey else first.sourceKey
  a.1 == nm.label && a.2 != nm.label && b.1 == a.2 && b.2 == a.2 &&
    first.table == nm.table && near == nm.key && first.relationship != tail.relationship &&
    labelMatch s.targetLabels a.2 && !labelMatch s.targetLabels nm.label

def splitTrailMappings (m : Mapping) (s : ExpandSpec) (nm : NodeMapping) :
    Option (EdgeMapping × EdgeMapping) :=
  match (relList m).filter (fun r => labelMatch s.relTypes r.type) with
  | [.table a, .table b] =>
    if splitTrailShape s nm a b then some (a, b)
    else if splitTrailShape s nm b a then some (b, a)
    else none
  | _ => none

def splitTrailSpecs (s : ExpandSpec) (first tail : EdgeMapping) : ExpandSpec × ExpandSpec :=
  ({ s with relTypes := .anyOf [first.relationship], length := ⟨1, some 1⟩ },
   { s with source := s.target, relTypes := .anyOf [tail.relationship], length := ⟨0, none⟩ })

def splitTrail (m : Mapping) (s : ExpandSpec) (nm : NodeMapping) :
    Option (ExpandSpec × ExpandSpec) := do
  let .anyOf (_ :: _ :: _) := s.relTypes | none
  if expandSupported s && s.length.max.isNone && s.length.min ≤ 1 &&
      s.history.all (· != s.target) && nm.subtypes.isNone then
    let (first, tail) ← splitTrailMappings m s nm
    let [tnm] := m.nodes.filter (fun n => n.label == (nearFarLabels s.dir (.table first)).2) | none
    if tnm.subtypes.isNone then pure (splitTrailSpecs s first tail) else none
  else none

/-- Conditions of one undirected walk step at query level `l`. -/
def bothWalkConds (em : EdgeMapping) (tnm : NodeMapping) (l sl sp : Nat) (nm : NodeMapping)
    (pre : String) (prior : List (RelMapping × List Sql.Expr)) : List Sql.Expr :=
  eqExprs (nodeKey sl sp nm pre) (cols l 0 "" em.sourceKey) ++
    eqExprs (cols l 0 "" em.targetKey) (nodeKey l 1 tnm "") ++
    distinctFrom (.table em) (cols l 0 "i." em.id) prior

/-- Undirected walks of `k + 1` steps over `bothEdges` at query level `l`. -/
def bothWalkQ (em : EdgeMapping) (tnm : NodeMapping) :
    Nat → Nat → Nat → Nat → NodeMapping → String → List (RelMapping × List Sql.Expr) → Sql.Select
  | 0, l, sl, sp, nm, pre, prior =>
    .mk false ((nodeCols tnm).map fun c => (.col l 1 c, "t." ++ c))
      [.item (.derived (bothEdges em l)), .item (.table tnm.table)]
      (bothWalkConds em tnm l sl sp nm pre prior) none [] 0 none
  | k + 1, l, sl, sp, nm, pre, prior =>
    .mk false ((nodeCols tnm).map fun c => (.col l 2 ("t." ++ c), "t." ++ c))
      [.item (.derived (bothEdges em l)), .item (.table tnm.table),
        .item (.lateral (bothWalkQ em tnm k (l + 1) l 1 tnm "" (prior ++ [(.table em, cols l 0 "i." em.id)])))]
      (bothWalkConds em tnm l sl sp nm pre prior) none [] 0 none

def bothWalkLength (em : EdgeMapping) (tnm : NodeMapping) (k l sl sp : Nat)
    (nm : NodeMapping) (pre : String) (prior : List (RelMapping × List Sql.Expr)) : Sql.Select :=
  match k with
  | 0 => .mk false ((nodeCols tnm).map fun c => (.col sl sp (pre ++ c), "t." ++ c))
      [] [.isNotNull (.col sl sp (pre ++ nm.key.headD ""))] none [] 0 none
  | k + 1 => bothWalkQ em tnm k l sl sp nm pre prior

/-- Lower a bounded undirected variable-length hop `(a)-[:R*min..max]-(b)`
over a self-label table relationship. -/
def lowerBothVarHop (m : Mapping) (lvl base : Nat) (F : Frag) (s : ExpandSpec) : Except String Frag := do
  ensure (F.scoped lvl (base + width F.froms)) "internal: fragment refers past its FROM items"
  ensure (m.nodes.map (·.label)).Nodup "two node mappings share a label"
  match ← ctxLookup F.ctx s.source with
  | .node sl sp snm spre => do
    let .table em ← relMapping m { s with dir := .out } snm.label
      | throw "undirected variable-length hops need a table relationship"
    let r₂ ← relMapping m { s with dir := .inbound } snm.label
    ensure (decide (r₂ = .table em)) "an undirected hop must name one relationship mapping"
    ensure (decide ((relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em]))
      "a variable-length hop's relationship type must name exactly one mapping"
    ensure (em.sourceLabel == em.targetLabel) "undirected hops need a relationship between nodes of one label"
    ensure (bothNames em).Nodup "undirected hop: relationship columns collide"
    ensure (em.sourceKey.length == em.targetKey.length) "key arity mismatch at undirected relationship"
    let tnm ← findUnique m.nodes (fun nm => nm.label == em.targetLabel) s!"node mapping for {em.targetLabel}"
    checkKeys em.targetKey tnm.key "relationship target"
    checkKeys snm.key em.sourceKey "relationship source"
    checkKeys em.sourceKey tnm.key "relationship source"
    ensure (s.length.min != 0 || snm == tnm) "a zero-length branch needs the source and target node mapping to agree"
    let prior ← historyEdges F.ctx s.history
    ensure (prior.all fun p => p.2.all (·.levelsBelow (lvl + 1)))
      "relationship history must come from enclosing rows"
    ensure (sl ≤ lvl) "internal: hop source below its query level"
    let f := base + width F.froms
    let ctx := match s.history with
      | some h => (h, Slot.untracked) :: F.ctx
      | none => F.ctx
    match s.length.max with
    | some mx => do
      let lengths := List.range' s.length.min (mx + 1 - s.length.min)
      let names := (nodeCols tnm).map ("t." ++ ·)
      let q ← match lengths.map (fun k => bothWalkLength em tnm k (lvl + 1) sl sp snm spre prior) with
        | [] => throw "empty length range"
        | c :: cs => pure (cs.foldl (Sql.Select.unionAll names) c)
      pure ⟨F.froms ++ [.item (.lateral q)], F.conds ++ labelConds tnm lvl f "t." s.targetLabels,
        (s.target, .node lvl f tnm "t.") :: ctx⟩
    | none => throw "unbounded undirected variable-length hops are not supported"
  | _ => throw s!"{s.source} is not a node"

/-- Split a schema-forced functional prefix from an unbounded recursive tail. -/
def lowerExpand (m : Mapping) (lvl base : Nat) (F : Frag) (s : ExpandSpec) : Except String Frag :=
  if expandBothSupported s then lowerBothHop m lvl base F s
  else if expandBothVarSupported s then lowerBothVarHop m lvl base F s
  else if singleHop s then lowerExpandOne m lvl base F s
  else
    match ctxLookup F.ctx s.source with
    | .ok (.node _ _ nm _) =>
      match splitTrail m s nm with
      | some (first, tail) => do
        let next ← lowerExpandOne m lvl base F first
        lowerExpandOne m lvl base next tail
      | none => lowerExpandOne m lvl base F s
    | _ => lowerExpandOne m lvl base F s

/-! ## Aggregation -/

def keyCol (slot : Slot) : Except String Sql.Expr :=
  match slot with
  | .node l p nm pre => match nm.key with
    | [c] => .ok (.col l p (pre ++ c))
    | c :: c2 :: cs =>
      let cols := (c :: c2 :: cs).map fun k => Sql.Expr.col l p (pre ++ k)
      .ok (.caseWhen [(.isNotNull (.col l p (pre ++ c)), .array cols)] (.lit .null))
    | [] => .error "counting nodes requires a key"
  | .rel (.table _) _ id => match id with
    | [c] => .ok c
    | c :: c2 :: cs => .ok (.caseWhen [(.isNotNull c, .array (c :: c2 :: cs))] (.lit .null))
    | [] => .error "counting relationships requires an id"
  | .rel (.computed _) _ _ => .error "counting computed relationships is not supported"
  | .val e => .ok e
  | _ => .error "this binding cannot be aggregated"

def countable (kind : AggKind) : Bool := kind == .countRows || kind == .countDistinct

/-- The SQL argument of an aggregate: `count` of a node or relationship counts
its key or id (present exactly when the element is); other aggregates need a
scalar. -/
def aggArg (ctx : Ctx) (kind : AggKind) : Option Expr → Except String (Option Sql.Expr)
  | none => pure none
  | some (.binding b) => do
    let s ← ctxLookup ctx b
    match s with
    | .val e => pure (some e)
    | s => if countable kind then (keyCol s).map some else throw s!"{b} is not a scalar"
  | some e => (lowerExpr ctx e).map some

def lowerAgg (ctx : Ctx) (a : AggCall) : Except String Sql.Expr := do
  let arg ← aggArg ctx a.kind a.arg
  match a.kind, a.distinct, arg with
  | .countRows, false, none => pure .countStar
  | .countRows, false, some x => pure (.agg .count x)
  | .countRows, true, some x => pure (.agg .countDistinct x)
  | .countDistinct, _, some x => pure (.agg .countDistinct x)
  | .sumOrZero, false, some x => pure (.agg .sum x)
  | .avgOrNull, false, some x => pure (.agg .avg x)
  | .minOrNull, false, some x => pure (.agg .min x)
  | .maxOrNull, false, some x => pure (.agg .max x)
  | .collectList, false, some x => pure (.agg .collectList x)
  | .collectNonNull, false, some x => pure (.agg .collect x)
  | .collectNonNull, true, some x => pure (.agg .collectDistinct x)
  | _, _, _ => throw s!"unsupported aggregate for {a.alias}"

/-- Columns and key expressions for one group item of a derived GROUP BY table. -/
def groupItem (ctx : Ctx) (it : ProjectionItem) :
    Except String (List (Sql.Expr × String) × List Sql.Expr × (Nat → Nat → Slot)) := do
  match it.expr with
  | .binding b => match ← ctxLookup ctx b with
    | .node l p nm pre => do
      ensure (!nm.key.isEmpty) "grouping by a node needs its key"
      let cols := nodeCols nm
      let es := cols.map fun c => (Sql.Expr.col l p (pre ++ c), it.alias ++ "." ++ c)
      pure (es, es.map (·.1), fun lvl pos => .node lvl pos nm (it.alias ++ "."))
    | .val e => pure ([(e, it.alias)], [e], fun lvl pos => .val (.col lvl pos it.alias))
    | _ => throw s!"cannot group by {b}"
  | e => do
    let x ← lowerExpr ctx e
    pure ([(x, it.alias)], [x], fun lvl pos => .val (.col lvl pos it.alias))

/-! ## Operators -/

def corrCtx (ctx : Ctx) (corr : List String) : Ctx := ctx.filter fun p => p.1 ∈ corr

def projSlot (ctx : Ctx) (it : ProjectionItem) : Except String (String × Slot) :=
  match it.expr with
  | .binding b => do let s ← ctxLookup ctx b; pure (it.alias, s)
  | e => do let x ← lowerExpr ctx e; pure (it.alias, Slot.val x)

mutual
/-- Reads NULL whenever the FROM positions of level `k` from `w` on are NULL. -/
def Sql.Expr.strict (k w : Nat) : Sql.Expr → Bool
  | .col l p _ => l == k && w ≤ p
  | .cmp _ a b | .arith _ a b | .strPred _ a b => a.strict k w || b.strict k w
  | .abs a | .size a => a.strict k w
  | .caseWhen [(c, _)] (.lit .null) => c.nullFalse k w
  | _ => false

/-- Not true whenever those positions are NULL. -/
def Sql.Expr.nullFalse (k w : Nat) : Sql.Expr → Bool
  | .isNotNull a => a.strict k w
  | .and a b => a.nullFalse k w || b.nullFalse k w
  | .cmp _ a b | .strPred _ a b => a.strict k w || b.strict k w
  | _ => false
end

/-- An output of an OPTIONAL MATCH reads NULL when the match is absent. -/
def Slot.strict (k w : Nat) : Slot → Bool
  | .node l p _ _ => l == k && w ≤ p
  | .rel _ props id => props.all (·.2.strict k w) && id.all (·.strict k w) && !id.isEmpty
  | .val e => e.strict k w
  | .path _ => false
  | .untracked => true


def Slot.levelsBelow (n : Nat) : Slot → Bool
  | .node l .. => l < n
  | .untracked => true
  | .rel _ props id => props.all (·.2.levelsBelow n) && id.all (·.levelsBelow n)
  | .val e => e.levelsBelow n
  | .path es => es.all fun p => p.2.all (·.levelsBelow n)

def untrackPaths (ctx : Ctx) : Ctx := ctx.map fun p => match p.2 with
  | .path _ => (p.1, Slot.untracked)
  | _ => p

/-- Outputs of an apply replace the left row's slots for those names. -/
def mergeCtx (l r : Ctx) (outs : List String) : Ctx :=
  (r.filter fun p => p.1 ∈ outs) ++ (l.filter fun p => p.1 ∉ outs)

def asItems : List Sql.From → Except String (List Sql.Item)
  | [] => .ok []
  | .item i :: rest => do let is ← asItems rest; pure (i :: is)
  | .leftJoin _ _ :: _ => .error "nested OPTIONAL MATCH is not supported"

mutual
/-- No aggregate outside a subquery: the value ignores the GROUP BY context. -/
def Sql.Expr.noAgg : Sql.Expr → Bool
  | .countStar | .agg .. => false
  | .col .. | .lit _ | .exists _ | .sub _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => a.noAgg && b.noAgg
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => a.noAgg
  | .caseWhen arms d => noAggArms arms && d.noAgg
  | .array xs | .fn _ xs => noAggValues xs
def noAggValues : List Sql.Expr → Bool
  | [] => true
  | x :: xs => x.noAgg && noAggValues xs
def noAggArms : List (Sql.Expr × Sql.Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.noAgg && v.noAgg && noAggArms rest
end

def singleSql : List Sql.Expr → Sql.Expr
  | [] => .lit (.bool false)
  | p :: ps => .or (.and p (.not (orAll ps))) (.and (.not p) (singleSql ps))

def quantSql (kind : QuantifierKind) (ps : List Sql.Expr) : Except String Sql.Expr :=
  match kind with
  | .all => pure (andAll ps)
  | .any => pure (orAll ps)
  | .none => pure (.not (orAll ps))
  | .single => pure (singleSql ps)

def sortBinding : Expr → Option String
  | .call "cypher_order_key" [.binding b] => some b
  | .binding b => some b
  | _ => none

def indexOf (b : String) : List String → Option Nat
  | [] => none
  | x :: xs => if x = b then some 0 else (indexOf b xs).map (· + 1)

def ordinal (fields : List String) (k : SortKey) : Except String (Nat × SortDir × NullsOrder) :=
  match sortBinding k.expr with
  | none => .error "ORDER BY must name a returned column"
  | some b =>
    match indexOf b fields with
    | some i => do
      ensure (k.nulls != .providerDefined) "ORDER BY needs an explicit NULL placement"
      pure (i, k.dir, k.nulls)
    | none => .error s!"ORDER BY {b} is not a returned column"

def lowerSortKeysLoop (ctx : Ctx) (fields : List String) (base : Nat) :
    List SortKey → Except String (List (Sql.Expr × String) × List (Nat × SortDir × NullsOrder))
  | [] => pure ([], [])
  | k :: ks => do
    ensure (k.nulls != .providerDefined) "ORDER BY needs an explicit NULL placement"
    match sortBinding k.expr with
    | some b =>
      match indexOf b fields with
      | some i =>
        let (extra, rest) ← lowerSortKeysLoop ctx fields base ks
        pure (extra, (i, k.dir, k.nulls) :: rest)
      | none =>
        let e ← lowerExpr ctx k.expr
        ensure e.noAgg "ORDER BY expression must not aggregate"
        let nm := "__ord_" ++ toString base
        ensure (nm ∉ fields) "ORDER BY internal column collision"
        let (extra, rest) ← lowerSortKeysLoop ctx fields (base + 1) ks
        pure ((e, nm) :: extra, (base, k.dir, k.nulls) :: rest)
    | none =>
      let e ← lowerExpr ctx k.expr
      ensure e.noAgg "ORDER BY expression must not aggregate"
      let nm := "__ord_" ++ toString base
      ensure (nm ∉ fields) "ORDER BY internal column collision"
      let (extra, rest) ← lowerSortKeysLoop ctx fields (base + 1) ks
      pure ((e, nm) :: extra, (base, k.dir, k.nulls) :: rest)

def returnItem (ctx : Ctx) (f : String) : Except String (Sql.Expr × String) := do
  match ← ctxLookup ctx f with
  | .val e => do
    ensure e.noAgg "returned value must not aggregate"
    pure (e, f)
  | _ => throw s!"returning graph element {f} is not supported"

/-- Materialize the currently visible scalar bindings at a WITH boundary. -/
def stageCtx (lvl : Nat) (fields : List String) (pos : Nat := 0) : Ctx :=
  fields.map fun name => (name, .val (.col lvl pos name))

def stageFrag (lvl : Nat) (F : Frag) (fields : List String) (items : List (Sql.Expr × String))
    (distinct : Bool) (ord : List (Nat × SortDir × NullsOrder)) (off : Nat) (lim : Option Nat) : Frag :=
  let q := Sql.Select.mk distinct items F.froms F.conds none ord off lim
  ⟨[.item (.derived q)], [], stageCtx lvl fields⟩

def stageSlot (ctx : Ctx) (f : String) :
    Except String (List (Sql.Expr × String) × (Nat → Nat → Slot)) := do
  match ← ctxLookup ctx f with
  | .val e => do
    ensure e.noAgg "returned value must not aggregate"
    pure ([(e, f)], fun lvl pos => .val (.col lvl pos f))
  | .node l p nm pre => do
    ensure (!nm.key.isEmpty) "staging a node needs its key"
    let cs := nodeCols nm
    pure (cs.map fun c => (.col l p (pre ++ c), f ++ "." ++ c),
      fun lvl pos => .node lvl pos nm (f ++ "."))
  | _ => throw s!"returning graph element {f} is not supported"

def lowerStage (lvl base : Nat) (F : Frag) (distinct : Option (List String))
    (keys : List SortKey) (off : Nat) (lim : Option Nat) : Except String Frag := do
  ensure (base == 0) "WITH modifiers need a separate query level"
  let fields := F.ctx.map Prod.fst
  ensure fields.Nodup "duplicate WITH column"
  ensure (distinct.all (· == fields)) "WITH DISTINCT must cover the projected bindings"
  match fields.mapM (returnItem F.ctx) with
  | .ok items =>
    match distinct with
    | none =>
      let (extra, ord) ← lowerSortKeysLoop F.ctx fields fields.length keys
      pure (stageFrag lvl F fields (items ++ extra) false ord off lim)
    | some _ =>
      match keys.mapM (ordinal fields) with
      | .ok ord => pure (stageFrag lvl F fields items true ord off lim)
      | .error _ =>
        let qDist := Sql.Select.mk true items F.froms F.conds none [] 0 none
        let ctx' := stageCtx lvl fields
        let (extra, ord) ← lowerSortKeysLoop ctx' fields fields.length keys
        let baseItems := fields.map fun f => (.col lvl 0 f, f)
        let q := Sql.Select.mk false (baseItems ++ extra) [.item (.derived qDist)] [] none ord off lim
        pure ⟨[.item (.derived q)], [], stageCtx lvl fields⟩
  | .error _ =>
    let staged ← fields.mapM (stageSlot F.ctx)
    let items := staged.flatMap Prod.fst
    let names := items.map Prod.snd
    ensure names.Nodup "duplicate staged column"
    let outCtx : Ctx := (fields.zip (staged.map Prod.snd)).map fun p => (p.1, p.2 lvl 0)
    match distinct with
    | none =>
      let (extra, ord) ← lowerSortKeysLoop F.ctx [] items.length keys
      ensure (extra.all fun p => p.2 ∉ names) "ORDER BY internal column collision"
      let q := Sql.Select.mk false (items ++ extra) F.froms F.conds none ord off lim
      pure ⟨[.item (.derived q)], [], outCtx⟩
    | some _ =>
      match keys with
      | [] =>
        let q := Sql.Select.mk true items F.froms F.conds none [] off lim
        pure ⟨[.item (.derived q)], [], outCtx⟩
      | _ =>
        let qDist := Sql.Select.mk true items F.froms F.conds none [] 0 none
        let (extra, ord) ← lowerSortKeysLoop outCtx [] items.length keys
        ensure (extra.all fun p => p.2 ∉ names) "ORDER BY internal column collision"
        let baseItems := names.map fun n => (.col lvl 0 n, n)
        let q := Sql.Select.mk false (baseItems ++ extra) [.item (.derived qDist)] [] none ord off lim
        pure ⟨[.item (.derived q)], [], outCtx⟩

/-- Operators whose successful evaluation always returns exactly one row. -/
def GraphIR.Node.singleRow : Node → Bool
  | .graphOneRow | .graphCorrelate _ | .graphAggregate [] .. => true
  | .graphProject _ _ _ child => child.singleRow
  | .graphApply .scalar _ _ _ left _ => left.singleRow
  | _ => false

def scalarFrag (lvl base : Nat) (outs : List String) (L R : Frag) (items : List (Sql.Expr × String)) : Frag :=
  let q := Sql.Select.mk false items R.froms R.conds none [] 0 none
  ⟨L.froms ++ [.item (.lateral q)], L.conds, mergeCtx L.ctx (stageCtx lvl outs (base + width L.froms)) outs⟩

/-- Each list expression contributes one row, including a NULL element. -/
def unwindQuery (b : String) (outer : Bool) : List Sql.Expr → Sql.Query
  | [] => .mk false [(.lit .null, b)] [] [] none [] 0 (if outer then none else some 0)
  | [e] => .mk false [(e, b)] [] [] none [] 0 none
  | e :: f :: rest => .unionAll [b] (.mk false [(e, b)] [] [] none [] 0 none)
      (unwindQuery b outer (f :: rest))

/-- Inspect the qualifying array elements. OFFSET 1 witnesses a second
match for single(), without requiring a total order among the matches. -/
def arrayWitness (a condition : Sql.Expr) (skip : Nat := 0) : Sql.Expr :=
  .exists (.mk false [(.lit (.int 1), "one")] [.item (.unnest a)] [condition] none [] skip none)

def arrayQuantSql (kind : QuantifierKind) (a p : Sql.Expr) : Sql.Expr :=
  let t := Sql.Expr.lit (.bool true)
  let f := Sql.Expr.lit (.bool false)
  let u := Sql.Expr.lit .null
  let unknown := arrayWitness a (.caseWhen [(p, f), (.not p, f)] t)
  let onNull := (Sql.Expr.isNull a, u)
  match kind with
  | .all => .caseWhen [onNull, (arrayWitness a (.not p), f), (unknown, u)] t
  | .any => .caseWhen [onNull, (arrayWitness a p, t), (unknown, u)] f
  | .none => .caseWhen [onNull, (arrayWitness a p, f), (unknown, u)] t
  | .single => .caseWhen [onNull, (arrayWitness a p 1, f), (unknown, u)] (arrayWitness a p)

def lower (m : Mapping) (lvl base : Nat) (octx : Ctx) : Node → Except String Frag
  | .graphOneRow => .ok ⟨[], [], []⟩
  | .graphCorrelate _ => .ok ⟨[], [], octx⟩
  | .graphNodeScan _ b ls => do
    let nm ← findUnique m.nodes (fun nm => nm.canMatch ls) s!"node mapping for {b}"
    pure ⟨[.item (.table nm.table)], labelConds nm lvl base "" ls, [(b, .node lvl base nm "")]⟩
  | .graphExpand s input => do
    let F ← lower m lvl base octx input
    lowerExpand m lvl base F s
  | .graphFilter c input => do
    let F ← lower m lvl base octx input
    let x ← lowerExpr F.ctx c
    pure ⟨F.froms, F.conds ++ [x], F.ctx⟩
  | .graphProject mode items ep input => do
    ensure (mode == .replaceScope && ep == .propagateError) "only RETURN/WITH projections are supported"
    let F ← lower m lvl base octx input
    let slots ← items.mapM (projSlot F.ctx)
    pure ⟨F.froms, F.conds, slots⟩
  | .graphApply kind corr outs om left right => do
    ensure (om == .null) "OPTIONAL MATCH must null-extend"
    let L ← lower m lvl base octx left
    ensure (L.scoped lvl (base + width L.froms)) "internal: fragment refers past its FROM items"
    let rctx := corrCtx L.ctx corr
    match kind with
    | .inner => do
      let R ← lower m lvl (base + width L.froms) rctx right
      pure ⟨L.froms ++ R.froms, L.conds ++ R.conds, mergeCtx L.ctx R.ctx outs⟩
    | .optional => do
      let R ← lower m lvl (base + width L.froms) rctx right
      let items ← asItems R.froms
      ensure (!items.isEmpty) "OPTIONAL MATCH must match at least one table"
      let rctx := untrackPaths R.ctx
      ensure ((rctx.filter fun p => p.1 ∈ outs).all fun p => p.2.strict lvl (base + width L.froms))
        "OPTIONAL MATCH outputs must come from the optional part"
      pure ⟨L.froms ++ [.leftJoin items (conjE R.conds)], L.conds, mergeCtx L.ctx rctx outs⟩
    | .semi | .anti => do
      ensure (rctx.all (·.2.levelsBelow (lvl + 1))) "correlated subquery inputs must be plain values"
      let R ← lower m (lvl + 1) 0 rctx right
      let q := Sql.Select.mk false [(.lit (.int 1), "one")] R.froms R.conds none [] 0 none
      let c := if kind = .semi then Sql.Expr.exists q else .not (.exists q)
      pure ⟨L.froms, L.conds ++ [c], L.ctx⟩
    | .scalar => match hright : right with
      | .graphCollect value false [] alias inner => do
        ensure (outs == [alias]) "a pattern comprehension outputs its list"
        ensure (rctx.all (·.2.levelsBelow (lvl + 1))) "correlated subquery inputs must be plain values"
        let R ← lower m (lvl + 1) 0 rctx inner
        let v ← lowerExpr R.ctx value
        let q := Sql.Select.mk false [(.agg .collectList v, alias)] R.froms R.conds (some []) [] 0 none
        pure ⟨L.froms, L.conds, (alias, .val (.sub q)) :: L.ctx⟩
      | _ => do
        ensure right.singleRow "scalar subquery must produce exactly one row"
        ensure (rctx.all (·.2.levelsBelow (lvl + 1))) "correlated subquery inputs must be plain values"
        let R ← lower m (lvl + 1) 0 rctx right
        let items ← outs.mapM (returnItem R.ctx)
        pure (scalarFrag lvl base outs L R items)
  | .graphAggregate group aggs _ input => do
    ensure (base == 0) "aggregation needs a separate query level"
    let F ← lower m lvl 0 octx input
    let gs ← group.mapM (groupItem F.ctx)
    let as ← aggs.mapM fun a => do let x ← lowerAgg F.ctx a; pure (x, a.alias)
    let items := (gs.map (·.1)).flatten ++ as
    ensure (items.map (·.2)).Nodup "duplicate column in aggregation"
    ensure ((group.map (·.alias)) ++ aggs.map (·.alias)).Nodup "duplicate name in aggregation"
    ensure (gs.all fun g => !g.2.1.isEmpty && g.2.1.all Sql.Expr.noAgg) "empty or aggregating group key"
    let q := Sql.Select.mk false items F.froms F.conds (some (gs.map (·.2.1)).flatten) [] 0 none
    let slots := (group.zip gs).map (fun p => (p.1.alias, p.2.2.2 lvl 0)) ++
      aggs.map fun a => (a.alias, Slot.val (.col lvl 0 a.alias))
    pure ⟨[.item (.derived q)], [], slots⟩
  | .graphQuantifier kind item (.list xs) pred output input => do
    let F ← lower m lvl base octx input
    let vs ← lowerAll F.ctx xs
    let _ ← lowerExpr ((item, .val (.lit .null)) :: F.ctx) pred
    let ps ← vs.mapM fun v => lowerExpr ((item, .val v) :: F.ctx) pred
    let r ← quantSql kind ps
    pure ⟨F.froms, F.conds, (output, .val r) :: F.ctx⟩
  | .graphQuantifier kind item e pred output input => do
    let F ← lower m lvl base octx input
    let a ← lowerExpr F.ctx e
    ensure (a.levelsBelow (lvl+1)) "quantifier inputs must be plain values"
    let fctx := F.ctx.map fun p => if p.2.levelsBelow (lvl+1) then p else (p.1, .untracked)
    let p ← lowerExpr ((item, .val (.col (lvl+1) 0 "value")) :: fctx) pred
    pure ⟨F.froms, F.conds, (output, .val (arrayQuantSql kind a p)) :: F.ctx⟩
  | .graphDistinct fields .row _ input => do
    lowerStage lvl base (← lower m lvl base octx input) (some fields) [] 0 none
  | .graphDistinct .. => .error "expected row DISTINCT"
  | .graphSort keys input => do
    lowerStage lvl base (← lower m lvl base octx input) none keys 0 none
  | .graphSlice off lim none input => do
    match _hinput : input with
    | .graphSort keys child =>
      lowerStage lvl base (← lower m lvl base octx child) none keys off lim
    | _ => lowerStage lvl base (← lower m lvl base octx input) none [] off lim
  | .graphSlice .. => .error "tail slicing is not supported"
  | .graphUnwind (.list xs) b outer input => do
    let F ← lower m lvl base octx input
    ensure (F.scoped lvl (base + width F.froms)) "UNWIND input scope is invalid"
    let vs ← lowerAll F.ctx xs
    ensure (vs.all fun e => e.levelsBelow (lvl + 1) && e.noAgg) "UNWIND requires scalar list elements"
    let q := unwindQuery b outer vs
    pure ⟨F.froms ++ [.item (.lateral q)], F.conds, (b, .val (.col lvl (base + width F.froms) b)) :: F.ctx⟩
  | .graphUnwind e b false input => do
    let F ← lower m lvl base octx input
    ensure (F.scoped lvl (base + width F.froms)) "UNWIND input scope is invalid"
    let v ← lowerExpr F.ctx e
    pure ⟨F.froms ++ [.item (.unnest v)], F.conds, (b, .val (.col lvl (base + width F.froms) "value")) :: F.ctx⟩
  | .graphUnwind .. => .error "outer UNWIND requires an explicit list"
  | .graphCollect .. => .error "collect() is only supported in pattern comprehensions"
  | .graphReturn .. => .error "nested RETURN"
  | .graphUnion .. => .error "UNION is only supported at the top level"
  | .tableScan .. | .streamDedup .. | .streamTemporalJoin .. | .streamIntervalJoin ..
  | .streamJoin .. | .streamWindowAgg .. | .streamTopN .. | .streamMatchRecognize .. =>
      .error "streaming/table operator requires lowerUnified"

termination_by n => sizeOf n
decreasing_by all_goals simp_all +arith <;> omega

/-! ## Returned rows -/

def peelSlice : Node → Nat × Option Nat × Node
  | .graphSlice off lim none n => (off, lim, n)
  | n => (0, none, n)

def peelSort : Node → List SortKey × Node
  | .graphSort ks n => (ks, n)
  | n => ([], n)

def peelDistinct : Node → Option (List String) × Node
  | .graphDistinct ks .row _ n => (some ks, n)
  | n => (none, n)


/-- `RETURN` with optional `DISTINCT`, `ORDER BY` and `SKIP`/`LIMIT`. -/
def lowerReturn (m : Mapping) : Node → Except String Sql.Select
  | .graphReturn fields .rowSet input => do
    let (off, lim, n1) := peelSlice input
    let (keys, n2) := peelSort n1
    let (distinct, n3) := peelDistinct n2
    ensure (distinct.all (· == fields)) "DISTINCT must cover the returned columns"
    ensure fields.Nodup "duplicate returned column"
    let F ← lower m 0 0 [] n3
    let items ← fields.mapM (returnItem F.ctx)
    match keys.mapM (ordinal fields) with
    | .ok ord => pure (.mk distinct.isSome items F.froms F.conds none ord off lim)
    | .error _ =>
      let wrap (q : Sql.Select) : Sql.Select :=
        .mk false (fields.map fun f => (.col 0 0 f, f)) [.item (.derived q)] [] none [] 0 none
      match distinct with
      | none =>
        let (extra, ord) ← lowerSortKeysLoop F.ctx fields fields.length keys
        pure (wrap (.mk false (items ++ extra) F.froms F.conds none ord off lim))
      | some _ =>
        let qDist := Sql.Select.mk true items F.froms F.conds none [] 0 none
        let ctx' := stageCtx 0 fields
        let (extra, ord) ← lowerSortKeysLoop ctx' fields fields.length keys
        let baseItems := fields.map fun f => (.col 0 0 f, f)
        pure (wrap (.mk false (baseItems ++ extra) [.item (.derived qDist)] [] none ord off lim))
  | _ => .error "expected a RowSet GraphReturn"

/-- Expose the positional union through its left branch's column names. -/
def unionResult (all : Bool) (names : List String) (a b : Sql.Query) : Sql.Query :=
  let q := Sql.Select.unionAll names a b
  if all then q else
    .mk true (names.map fun n => (.col 0 0 n, n)) [.item (.derived q)] [] none [] 0 none

/-- Carry column names through the union tree, including branches with no rows. -/
def lowerQuery (m : Mapping) : Node → Except String (List String × Sql.Query)
  | .graphUnion all .byPosition l r => do
    let (fl, a) ← lowerQuery m l
    let (fr, b) ← lowerQuery m r
    ensure (fl.length == fr.length) "UNION sides must return the same number of columns"
    ensure fl.Nodup "duplicate UNION output name"
    pure (fl, unionResult all fl a b)
  | root@(.graphReturn fields .rowSet _) => do
    let q ← lowerReturn m root
    pure (fields, q)
  | _ => .error "expected a RowSet GraphReturn or positional UNION"

/-- `lowerPlan` without the PostgreSQL output check, for renderers that type and
check the SQL IR themselves (`Sql.renderPortable`). -/
def lowerPlanUnchecked (m : Mapping) (p : Plan) : Except String Sql.Query := do
  ensure (policySupported p.policy) "the plan policy must be Cypher row-set bag semantics"
  let (_, q) ← lowerQuery m p.root
  pure q

def lowerPlan (m : Mapping) (p : Plan) : Except String Sql.Query := do
  ensure (policySupported p.policy) "the plan policy must be Cypher row-set bag semantics"
  let (_, q) ← lowerQuery m p.root
  Sql.checkOutput m q
  pure q

end CypherLean
