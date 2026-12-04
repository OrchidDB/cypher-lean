import CypherLean.Cypher.Functions

/-!
# openCypher 9 read-only semantics

A denotational semantics in the style of Francis et al., *Cypher: An Evolving
Query Language for Property Graphs* (SIGMOD 2018): every clause maps a table
of binding rows to a table of binding rows, starting from the table with one
empty row. It is written independently of the Graph IR, so it can serve as the
specification for `elaboration_correct`.

Choices the standard leaves to implementations, fixed here:
* row order: graph iteration order (nodes and relationships in list order),
  `ORDER BY` is a stable sort, grouping is in order of first appearance;
* evaluation is strict: both operands of `AND`/`OR` are evaluated, so an error
  in either is an error;
* an undirected self-loop matches once;
* `RETURN *` / `WITH *` keep the existing columns in binding order.
-/

namespace CypherLean.Cypher

open Value

abbrev Row := List (String × Value)

/-- Read-only procedures: name and optional arguments (`none` = implicit params) to rows, `none` if unknown. -/
abbrev Procs := String → Option (List Value) → Option (Result (List Row))

structure Env where
  G : Graph
  params : List (String × Value)
  procs : Procs

def Row.bindV (r : Row) (x : String) (v : Value) : Row := (r.filter (·.1 != x)) ++ [(x, v)]

def Row.has (r : Row) (x : String) : Bool := r.any (·.1 == x)

/-! ## Static helpers -/

def NodePat.var? : NodePat → Option String
  | .mk v _ _ => v

def RelPat.var? : RelPat → Option String
  | .mk v _ _ _ _ => v

/-- Variables a pattern introduces, in order. -/
def PatternPart.vars : PatternPart → List String
  | .mk pv (.mk start chain) =>
    pv.toList ++ start.var?.toList ++ chain.flatMap (fun (rp, np) => rp.var?.toList ++ np.var?.toList)

mutual
/-- Does an expression contain an aggregate outside any nested subquery? -/
def Expr.hasAgg : Expr → Bool
  | .countStar => true
  | .fn name _ args => isAggregateName name || Expr.anyAgg args
  | .list xs => Expr.anyAgg xs
  | .map es => Expr.anyAggEntries es
  | .prop t _ | .hasLabels t _ | .not t | .neg t | .pos t | .isNull t | .isNotNull t => t.hasAgg
  | .index a b | .and a b | .or a b | .xor a b | .arith _ a b | .inList a b | .strPred _ a b =>
    a.hasAgg || b.hasAgg
  | .slice t lo hi => t.hasAgg || Expr.optAgg lo || Expr.optAgg hi
  | .cmp a rest => a.hasAgg || Expr.anyAggCmp rest
  | .caseSimple s arms d => s.hasAgg || Expr.anyAggArms arms || Expr.optAgg d
  | .caseGeneric arms d => Expr.anyAggArms arms || Expr.optAgg d
  | .listComp _ c p e => c.hasAgg || Expr.optAgg p || Expr.optAgg e
  | .quant _ _ c p => c.hasAgg || p.hasAgg
  | .reduce _ i _ c s => i.hasAgg || c.hasAgg || s.hasAgg
  | .patternComp _ _ p e => Expr.optAgg p || e.hasAgg
  | .lit _ | .param _ | .var _ | .patternPred _ | .exists _ => false

def Expr.optAgg : Option Expr → Bool
  | some e => e.hasAgg
  | none => false

def Expr.anyAgg : List Expr → Bool
  | [] => false
  | e :: es => e.hasAgg || Expr.anyAgg es

def Expr.anyAggEntries : List (String × Expr) → Bool
  | [] => false
  | (_, e) :: es => e.hasAgg || Expr.anyAggEntries es

def Expr.anyAggArms : List (Expr × Expr) → Bool
  | [] => false
  | (a, b) :: es => a.hasAgg || b.hasAgg || Expr.anyAggArms es

def Expr.anyAggCmp : List (CmpOp × Expr) → Bool
  | [] => false
  | (_, e) :: es => e.hasAgg || Expr.anyAggCmp es
end

/-! ## Pure helpers for matching -/

/-- Does a property map satisfy a pattern's `{k: v, …}`? -/
def propsMatch (props : List (String × Value)) : Value → Result Bool
  | .map es => .ok (es.all fun (k, v) => eq3 (lookupProp props k) v == some true)
  | .null => .ok true
  | v => .error s!"pattern properties must be a map, got {v.typeName}"

def labelsMatch (want have_ : List String) : Bool := want.all (have_.contains ·)

/-- One step from node `cur` over relationship `e` in direction `dir`: the node
reached, if any. -/
def stepOver (dir : Direction) (cur : Nat) (e : RelRec) : List Nat :=
  match dir with
  | .right => if e.src == cur then [e.dst] else []
  | .left => if e.dst == cur then [e.src] else []
  | .both => (if e.src == cur then [e.dst] else []) ++ (if e.dst == cur && e.src != cur then [e.src] else [])

/-- Single steps from `cur` over relationships satisfying `ok` and not in `used`. -/
def steps (G : Graph) (ok : RelRec → Bool) (dir : Direction) (cur : Nat) (used : List Nat) :
    List (Nat × Nat) :=
  G.rels.flatMap fun e =>
    if ok e && !used.contains e.id then (stepOver dir cur e).map (e.id, ·) else []

/-- An undirected step is a bag union of outgoing and incoming steps.
A loop is included on the outgoing side only. -/
theorem steps_both_perm (G : Graph) (ok : RelRec → Bool) (cur : Nat) (used : List Nat) :
    (steps G ok .both cur used).Perm
      (steps G ok .right cur used ++
        steps G (fun e => ok e && e.src != cur) .left cur used) := by
  let outgoing := fun e : RelRec =>
    if ok e && !used.contains e.id then (stepOver .right cur e).map (e.id, ·) else []
  let incoming := fun e : RelRec =>
    if (ok e && e.src != cur) && !used.contains e.id then
      (stepOver .left cur e).map (e.id, ·) else []
  have hstep (e : RelRec) :
      (if ok e && !used.contains e.id then (stepOver .both cur e).map (e.id, ·) else []) =
        outgoing e ++ incoming e := by
    cases ho : ok e <;> by_cases hu : e.id ∈ used <;>
      by_cases hs : e.src = cur <;> by_cases hd : e.dst = cur <;>
      simp [outgoing, incoming, stepOver, ho, hu, hs, hd, bne]
  change (G.rels.flatMap _).Perm (G.rels.flatMap outgoing ++ G.rels.flatMap incoming)
  rw [show (G.rels.flatMap _) =
      G.rels.flatMap (fun e => outgoing e ++ incoming e) from
        congrArg (fun f => G.rels.flatMap f) (funext hstep)]
  induction G.rels with
  | nil => exact .nil
  | cons e rest ih =>
    simp only [List.flatMap_cons]
    apply List.Perm.trans (ih.append_left (outgoing e ++ incoming e))
    simpa only [List.append_assoc] using
      (((List.perm_append_comm : (incoming e ++ rest.flatMap outgoing).Perm (rest.flatMap outgoing ++ incoming e))).append_right
        (rest.flatMap incoming)).append_left (outgoing e)

/-- Trails of length at most `fuel` from `cur`: steps, end node, used relationships. -/
def trails (G : Graph) (ok : RelRec → Bool) (dir : Direction) :
    Nat → Nat → List Nat → List (List (Nat × Nat) × Nat × List Nat)
  | 0, cur, used => [([], cur, used)]
  | f + 1, cur, used =>
    ([], cur, used) :: (steps G ok dir cur used).flatMap fun (rid, nxt) =>
      (trails G ok dir f nxt (rid :: used)).map fun (st, e, u) => ((rid, nxt) :: st, e, u)

def relOk (types : List String) (pm : Value) (e : RelRec) : Bool :=
  (types.isEmpty || types.contains e.type) &&
  (match propsMatch e.props pm with | .ok b => b | .error _ => false)

def mkPath (start : Nat) (steps : List (Nat × Nat)) : Value := .path start steps

/-- Keep the first of each equivalence class, in order. -/
def distinctBy (eqv : α → α → Bool) (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.any (eqv · x) then acc else acc ++ [x]) []

def rowEquiv (a b : Row) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) => x.1 == y.1 && equiv x.2 y.2

/-- Group by key equivalence, in order of first appearance. -/
def groupBy (keys : List (List Value × β)) : List (List Value × List β) :=
  keys.foldl (fun acc (k, b) =>
    match acc.findIdx? (fun g => equivList g.1 k) with
    | some i => acc.modify i (fun g => (g.1, g.2 ++ [b]))
    | none => acc ++ [(k, [b])]) []

def sortDirOrder (dir : SortDir) (o : Ordering) : Ordering :=
  match dir with | .asc => o | .desc => o.swap

def compareKeys : List (Value × SortDir) → List (Value × SortDir) → Ordering
  | (a, d) :: as, (b, _) :: bs => (sortDirOrder d (order a b)).then (compareKeys as bs)
  | _, _ => .eq

def nonNegInt (what : String) : Value → Result Nat
  | .int i => if i ≥ 0 then .ok i.toNat else .error s!"{what} must be non-negative"
  | v => .error s!"{what} must be an integer, got {v.typeName}"

def Item.expr : Item → Expr
  | .mk e _ _ => e

def Projection.items : Projection → List Item
  | .mk _ _ items _ _ _ => items

def itemsAgg (items : List Item) : Bool := items.any (·.expr.hasAgg)

/-! ## Aggregates -/

def sumValues (vs : List Value) : Result Value :=
  vs.foldlM (fun acc v => arith .add acc v) (.int 0)

def avgValues (vs : List Value) : Result Value := do
  if vs.isEmpty then return .null
  let fs ← vs.mapM (numArg "avg")
  return .float (fs.foldl (· + ·) 0 / Float.ofNat fs.length)

def extremum (pick : Ordering → Bool) (vs : List Value) : Value :=
  vs.foldl (fun acc v => if acc.isNull || pick (order v acc) then v else acc) .null

def stdev (pop : Bool) (vs : List Value) : Result Value := do
  let fs ← vs.mapM (numArg "stDev")
  let n := fs.length
  if n == 0 || (!pop && n == 1) then return .float 0
  let mean := fs.foldl (· + ·) 0 / Float.ofNat n
  let ss := fs.foldl (fun a x => a + (x - mean) * (x - mean)) 0
  return .float (Float.sqrt (ss / Float.ofNat (if pop then n else n - 1)))

def percentile (cont : Bool) (vs : List Value) (p : Float) : Result Value := do
  if p < 0 || p > 1 then throw "percentile must be in [0, 1]"
  let sorted := vs.mergeSort (fun a b => order a b != .gt)
  let n := sorted.length
  if n == 0 then return .null
  if cont then
    let fs ← sorted.mapM (numArg "percentileCont")
    let pos := p * Float.ofNat (n - 1)
    let lo := pos.floor
    let i := lo.toUInt64.toNat
    let a := fs.getD i 0
    let b := fs.getD (i + 1) a
    return .float (a + (b - a) * (pos - lo))
  else
    let i := if p == 0 then 0 else ((p * Float.ofNat n).ceil.toUInt64.toNat - 1)
    return sorted.getD i .null

/-- An aggregate over the argument lists of a group's rows. Nulls are skipped
(except by `count(*)`, handled by the caller). -/
def aggregate (name : String) (distinct : Bool) (argss : List (List Value)) : Result Value := do
  let firsts := argss.map (·.headD .null)
  let vs0 := firsts.filter (!·.isNull)
  let vs := if distinct then distinctBy equiv vs0 else vs0
  match name with
  | "count" => return .int vs.length
  | "sum" => sumValues vs
  | "avg" => avgValues vs
  | "min" => return extremum (· == .lt) vs
  | "max" => return extremum (· == .gt) vs
  | "collect" => return .list vs
  | "stdev" => stdev false vs
  | "stdevp" => stdev true vs
  | "percentilecont" | "percentiledisc" =>
    let p := match argss.head? with
      | some [_, .float f] => f
      | some [_, .int i] => Float.ofInt i
      | _ => 0.5
    let pairs := (argss.filter fun as => !(as.headD .null).isNull).map (·.headD .null)
    percentile (name == "percentilecont") (if distinct then distinctBy equiv pairs else pairs) p
  | n => throw s!"unknown aggregate {n}"

def applyDistinct (distinct : Bool) (rows : List (Row × Row × Option (List Row))) :
    List (Row × Row × Option (List Row)) :=
  if distinct then distinctBy (fun a b => rowEquiv a.1 b.1) rows else rows

def applyWindow (sk : Nat) (lim : Option Nat) (rows : List (Row × Row × Option (List Row))) :
    List (Row × Row) :=
  let w := rows.drop sk
  let w := match lim with | some n => w.take n | none => w
  w.map fun p => (p.1, p.2.1)

/-- Cypher membership over a list or a null list. -/
def inListValue {m : Type → Type} [Monad m] [MonadExceptOf Err m]
    (needle haystack : Value) : m Value :=
  match haystack with
  | .null => pure .null
  | .list xs => pure (ofTruth (listMembership needle xs))
  | v => throw s!"IN expects a list, got {v.typeName}"

/-! ## Evaluation -/

/-- Effects used by the evaluator. The denotation rejects random draws unless
the caller supplies a generator. Both modes use the same evaluation rules. -/
class EvalEffects (m : Type → Type) where
  ofResult : Result α → m α
  randomValue : m Value

@[default_instance]
instance : EvalEffects Result where
  ofResult := id
  randomValue := .error "rand() requires a random generator"

abbrev RandomEval := StateT StdGen Result

instance : EvalEffects RandomEval where
  ofResult := fun result => fun gen => result.map (·, gen)
  randomValue := fun gen =>
    let (bits, next) := randNat gen 0 (2^53 - 1)
    .ok (.float (Float.ofNat bits / 9007199254740992.0), next)

section
variable {m : Type → Type} [Monad m] [MonadExceptOf Err m] [EvalEffects m]

private abbrev ofResult (result : Result α) : m α := EvalEffects.ofResult result


mutual

def evalE (E : Env) (grp : Option (List Row)) (r : Row) : Expr → m Value
  | .lit l => ofResult (ofLiteral l)
  | .param n => match E.params.lookup n with
    | some v => pure v
    | none => throw s!"parameter ${n} not given"
  | .var x => match r.lookup x with
    | some v => pure v
    | none => throw s!"variable {x} not defined"
  | .list xs => do return .list (← evalEs E grp r xs)
  | .map es => do return mkMap (← evalEntries E grp r es)
  | .prop t k => do ofResult (propOf E.G (← evalE E grp r t) k)
  | .hasLabels t ls => do
    match ← evalE E grp r t with
    | .null => return .null
    | .node i => return .bool (labelsMatch ls (((E.G.node? i).map (·.labels)).getD []))
    -- `r:T` on a relationship tests its type
    | .rel i => return .bool (labelsMatch ls (((E.G.rel? i).map ([·.type])).getD []))
    | v => throw s!"cannot test labels of {v.typeName}"
  | .index t i => do
    let v ← evalE E grp r t
    let k ← evalE E grp r i
    match v, k with
    | .null, _ | _, .null => return .null
    | .list xs, .int n =>
      let len : Int := xs.length
      let j := if n < 0 then n + len else n
      return if 0 ≤ j ∧ j < len then xs.getD j.toNat .null else .null
    | .map es, .string s => return lookupProp es s
    | .node _, .string s | .rel _, .string s => ofResult (propOf E.G v s)
    | _, _ => throw s!"cannot index {v.typeName} by {k.typeName}"
  | .slice t lo hi => do
    let v ← evalE E grp r t
    let a ← evalOpt E grp r lo
    let b ← evalOpt E grp r hi
    match v with
    | .null => return .null
    | .list xs =>
      let len : Int := xs.length
      let norm : Int → Int := fun n => max 0 (min len (if n < 0 then n + len else n))
      match a.getD (.int 0), b.getD (.int len) with
      | .null, _ | _, .null => return .null
      | .int x, .int y =>
        let x' := norm x
        let y' := norm y
        return .list ((xs.drop x'.toNat).take (y' - x').toNat)
      | _, _ => throw "slice bounds must be integers"
    | _ => throw s!"cannot slice {v.typeName}"
  | .not e => do return ofTruth (not3 (← ofResult (truth (← evalE E grp r e))))
  | .neg e => do ofResult (Value.neg (← evalE E grp r e))
  | .pos e => do
    let v ← evalE E grp r e
    if v.isNumber || v.isNull then return v else throw s!"cannot apply unary + to {v.typeName}"
  | .and a b => do
    let x ← ofResult (truth (← evalE E grp r a)); let y ← ofResult (truth (← evalE E grp r b))
    return ofTruth (and3 x y)
  | .or a b => do
    let x ← ofResult (truth (← evalE E grp r a)); let y ← ofResult (truth (← evalE E grp r b))
    return ofTruth (or3 x y)
  | .xor a b => do
    let x ← ofResult (truth (← evalE E grp r a)); let y ← ofResult (truth (← evalE E grp r b))
    return ofTruth (xor3 x y)
  | .cmp a rest => do
    let v ← evalE E grp r a
    return ofTruth (← evalChain E grp r v (some true) rest)
  | .arith op a b => do ofResult (arith op (← evalE E grp r a) (← evalE E grp r b))
  | .inList a b => do
    let x ← evalE E grp r a
    let xs ← evalE E grp r b
    inListValue x xs
  | .strPred op a b => do
    let x ← evalE E grp r a
    let y ← evalE E grp r b
    match x, y with
    | .string s, .string t => match op with
      | .startsWith => return .bool (t.isPrefixOf s)
      | .endsWith => return .bool (String.mk t.toList.reverse |>.isPrefixOf (String.mk s.toList.reverse))
      | .contains => return .bool (strContains s t)
      | .regex => throw "regular expressions are not modeled"
    | _, _ => return .null
  | .isNull e => do return .bool (← evalE E grp r e).isNull
  | .isNotNull e => do return .bool !(← evalE E grp r e).isNull
  | .caseSimple s arms d => do
    let v ← evalE E grp r s
    match ← evalSimpleArms E grp r v arms with
    | some res => return res
    | none => return (← evalOpt E grp r d).getD .null
  | .caseGeneric arms d => do
    match ← evalGenericArms E grp r arms with
    | some res => return res
    | none => return (← evalOpt E grp r d).getD .null
  | .countStar => match grp with
    | some rows => pure (.int rows.length)
    | none => throw "count(*) outside an aggregating projection"
  | .fn name distinct args =>
    let n := name.toLower
    if isAggregateName n then
      match grp with
      | some rows => do
        let argss ← rows.mapM fun row => evalEs E none row args
        ofResult (aggregate n distinct argss)
      | none => throw s!"aggregate {name} outside an aggregating projection"
    else if n == "rand" && args.isEmpty then EvalEffects.randomValue
    else do ofResult (callFn E.G n (← evalEs E grp r args))
  | .listComp v coll pred proj => do
    match ← evalE E grp r coll with
    | .null => return .null
    | .list xs =>
      let kept ← xs.filterM fun x => do
        match pred with
        | none => pure true
        | some p => pure ((← ofResult (truth (← evalE E grp (r.bindV v x) p))) == some true)
      match proj with
      | none => return .list kept
      | some e => return .list (← kept.mapM fun x => evalE E grp (r.bindV v x) e)
    | w => throw s!"list comprehension over {w.typeName}"
  | .quant q v coll pred => do
    match ← evalE E grp r coll with
    | .null => return .null
    | .list xs =>
      let ts ← xs.mapM fun x => do ofResult (truth (← evalE E grp (r.bindV v x) pred))
      let nTrue := (ts.filter (· == some true)).length
      let anyNull := ts.contains none
      return ofTruth <| match q with
        | .all => if ts.contains (some false) then some false else if anyNull then none else some true
        | .any => if nTrue > 0 then some true else if anyNull then none else some false
        | .none => if nTrue > 0 then some false else if anyNull then none else some true
        | .single => if nTrue > 1 then some false else if anyNull then none else some (nTrue == 1)
    | w => throw s!"quantifier over {w.typeName}"
  | .patternComp pv pat pred proj => do
    let ms ← matchElem E r [] pat
    let rows := ms.map fun (row, _, start, st) =>
      match pv with | some p => row.bindV p (mkPath start st) | none => row
    let kept ← rows.filterM fun row => do
      match pred with
      | none => pure true
      | some p => pure ((← ofResult (truth (← evalE E grp row p))) == some true)
    return .list (← kept.mapM fun row => evalE E grp row proj)
  | .patternPred pat => do return .bool !(← matchElem E r [] pat).isEmpty
  | .exists body => do return .bool (← evalExists E r body)
  | .reduce acc init v coll step => do
    let a0 ← evalE E grp r init
    match ← evalE E grp r coll with
    | .null => return .null
    | .list xs => xs.foldlM (fun a x => evalE E grp ((r.bindV acc a).bindV v x) step) a0
    | w => throw s!"reduce over {w.typeName}"

def evalOpt (E : Env) (grp : Option (List Row)) (r : Row) : Option Expr → m (Option Value)
  | none => pure none
  | some e => do return some (← evalE E grp r e)

def evalEs (E : Env) (grp : Option (List Row)) (r : Row) : List Expr → m (List Value)
  | [] => pure []
  | e :: es => do return (← evalE E grp r e) :: (← evalEs E grp r es)

def evalEntries (E : Env) (grp : Option (List Row)) (r : Row) :
    List (String × Expr) → m (List (String × Value))
  | [] => pure []
  | (k, e) :: es => do return (k, ← evalE E grp r e) :: (← evalEntries E grp r es)

def evalChain (E : Env) (grp : Option (List Row)) (r : Row) (prev : Value) (acc : Truth) :
    List (CmpOp × Expr) → m Truth
  | [] => pure acc
  | (op, e) :: rest => do
    let v ← evalE E grp r e
    evalChain E grp r v (and3 acc (cmpOp op prev v)) rest

/-- The first arm whose value equals `v`; `none` falls through to `ELSE`. -/
def evalSimpleArms (E : Env) (grp : Option (List Row)) (r : Row) (v : Value) :
    List (Expr × Expr) → m (Option Value)
  | [] => pure none
  | (w, res) :: arms => do
    if eq3 v (← evalE E grp r w) == some true then return some (← evalE E grp r res)
    else evalSimpleArms E grp r v arms

/-- The first arm whose condition is true. -/
def evalGenericArms (E : Env) (grp : Option (List Row)) (r : Row) :
    List (Expr × Expr) → m (Option Value)
  | [] => pure none
  | (c, res) :: arms => do
    if (← ofResult (truth (← evalE E grp r c))) == some true then return some (← evalE E grp r res)
    else evalGenericArms E grp r arms

/-- Candidates for a node pattern: the row with the node bound, and its id. -/
def matchNode (E : Env) (r : Row) : NodePat → m (List (Row × Nat))
  | .mk v ls pm => do
    let want ← (evalOpt E none r pm)
    let ok : NodeRec → m Bool := fun n => do
      if !labelsMatch ls n.labels then return false
      ofResult (propsMatch n.props (want.getD .null))
    match v.bind (r.lookup ·) with
    | some (.node i) =>
      match E.G.node? i with
      | some n => return if ← ok n then [(r, i)] else []
      | none => return []
    | some .null => return []
    | some w => throw s!"variable bound to {w.typeName}, used as a node"
    | none =>
      let ns ← E.G.nodes.filterM ok
      return ns.map fun n => (match v with | some x => r.bindV x (.node n.id) | none => r, n.id)

/-- The relationship part of a chain step: rows with the relationship bound,
used relationships, steps taken, node reached. -/
def matchRel (E : Env) (r : Row) (used : List Nat) (cur : Nat) :
    RelPat → m (List (Row × List Nat × List (Nat × Nat) × Nat))
  | .mk v types range dir pm => do
    let want := (← evalOpt E none r pm).getD .null
    let ok := relOk types want
    match range with
    | none =>
      let ss := steps E.G ok dir cur used
      let ss := match v.bind (r.lookup ·) with
        | some (.rel i) => ss.filter (fun (p : Nat × Nat) => p.1 == i)
        | some _ => []
        | none => ss
      return ss.map fun (rid, nxt) =>
        (match v with | some x => r.bindV x (.rel rid) | none => r, rid :: used, [(rid, nxt)], nxt)
    | some ⟨lo, hi⟩ =>
      let lo := lo.getD 1
      let ts := trails E.G ok dir E.G.rels.length cur used
      let ts := ts.filter fun (t : List (Nat × Nat) × Nat × List Nat) =>
        lo ≤ t.1.length && (hi.all (t.1.length ≤ ·))
      let bindList : List (Nat × Nat) → Value := fun st => .list (st.map fun p => .rel p.1)
      let ts := match v.bind (r.lookup ·) with
        | some w => ts.filter fun (t : List (Nat × Nat) × Nat × List Nat) => equiv w (bindList t.1)
        | none => ts
      return ts.map fun (st, nxt, u) =>
        (match v with | some x => r.bindV x (bindList st) | none => r, u, st, nxt)

def matchChain (E : Env) (r : Row) (used : List Nat) (cur : Nat) :
    List (RelPat × NodePat) → m (List (Row × List Nat × List (Nat × Nat)))
  | [] => pure [(r, used, [])]
  | (rp, np) :: rest => do
    let rs ← matchRel E r used cur rp
    let out ← rs.mapM fun (r1, u1, st1, nxt) => do
      let ns ← matchNode E r1 np
      let ns := ns.filter (·.2 == nxt)
      let more ← ns.mapM fun (r2, _) => matchChain E r2 u1 nxt rest
      return more.flatten.map fun (r3, u3, st3) => (r3, u3, st1 ++ st3)
    return out.flatten

/-- Matches of one pattern element: row, used relationships, start node, steps. -/
def matchElem (E : Env) (r : Row) (used : List Nat) :
    PatternElem → m (List (Row × List Nat × Nat × List (Nat × Nat)))
  | .mk start chain => do
    let ss ← matchNode E r start
    let out ← ss.mapM fun (r1, s) => do
      let cs ← matchChain E r1 used s chain
      return cs.map fun (r2, u, st) => (r2, u, s, st)
    return out.flatten

/-- Matches of a comma-separated pattern; relationships are unique across it. -/
def matchParts (E : Env) (r : Row) (used : List Nat) :
    List PatternPart → m (List (Row × List Nat))
  | [] => pure [(r, used)]
  | .mk pv elem :: rest => do
    let ms ← matchElem E r used elem
    let out ← ms.mapM fun (r1, u, s, st) => do
      let r2 := match pv with | some p => r1.bindV p (mkPath s st) | none => r1
      matchParts E r2 u rest
    return out.flatten

def evalExists (E : Env) (r : Row) : ExistsBody → m Bool
  | .pattern parts pred => do
    let ms ← matchParts E r [] parts
    let kept ← ms.filterM fun (row, _) => do
      match pred with
      | none => pure true
      | some p => pure ((← ofResult (truth (← evalE E none row p))) == some true)
    return !kept.isEmpty
  | .query q => do return !(← evalQuery E [r] q).isEmpty

def evalItems (E : Env) (grp : Option (List Row)) (r : Row) : List Item → m Row
  | [] => pure []
  | .mk e name _ :: rest => do return (name, ← evalE E grp r e) :: (← evalItems E grp r rest)

def groupKeys (E : Env) (r : Row) : List Item → m (List Value)
  | [] => pure []
  | .mk e _ _ :: rest => do
    let k ← if e.hasAgg then pure [] else do pure [← evalE E none r e]
    return k ++ (← groupKeys E r rest)

/-- Use the values that formed the group for the non-aggregate items. -/
def evalGroupedItems (E : Env) (rows : List Row) (rep : Row) (keys : List Value) :
    List Item → m Row
  | [] => pure []
  | .mk e name _ :: rest => do
    if e.hasAgg then
      return (name, ← evalE E (some rows) rep e) :: (← evalGroupedItems E rows rep keys rest)
    else
      match keys with
      | key :: keys => return (name, key) :: (← evalGroupedItems E rows rep keys rest)
      | [] => throw "missing grouping key"

def sortKeys (E : Env) (grp : Option (List Row)) (r : Row) :
    List (Expr × SortDir) → m (List (Value × SortDir))
  | [] => pure []
  | (e, d) :: rest => do return (← evalE E grp r e, d) :: (← sortKeys E grp r rest)

def evalSkip (E : Env) : Option Expr → m Nat
  | none => pure 0
  | some e => do ofResult (nonNegInt "SKIP" (← evalE E none [] e))

def evalLimit (E : Env) : Option Expr → m (Option Nat)
  | none => pure none
  | some e => do pure (some (← ofResult (nonNegInt "LIMIT" (← evalE E none [] e))))

/-- `WITH`/`RETURN` projection body: each output row, with the row it came
from (a `WITH … WHERE` sees both). -/
def evalProjection (E : Env) (t : List Row) : Projection → m (List (Row × Row))
  | .mk distinct star items order skip limit => do
    let projected : List (Row × Row × Option (List Row)) ←
      if itemsAgg items then do
        let keyed ← t.mapM fun r => do return (← groupKeys E r items, r)
        let groups := groupBy keyed
        let groups := if groups.isEmpty && (items.all (·.expr.hasAgg))
          then [([], [])] else groups
        groups.mapM fun (keys, rows) => do
          let rep := rows.headD []
          let out ← evalGroupedItems E rows rep keys items
          return ((if star then rep else []) ++ out, rep, some rows)
      else
        t.mapM fun r => do
          let out ← evalItems E none r items
          return ((if star then r.filter (fun p => !out.any (·.1 == p.1)) else []) ++ out, r, none)
    let projected := applyDistinct distinct projected
    let sorted ← match order with
      | [] => pure projected
      | _ => do
        let keyed ← projected.mapM fun p => do return (← sortKeys E p.2.2 (p.1 ++ p.2.1) order, p)
        pure ((keyed.mergeSort fun a b => compareKeys a.1 b.1 != .gt).map (·.2))
    let sk ← evalSkip E skip
    let lim ← evalLimit E limit
    return applyWindow sk lim sorted

def evalClause (E : Env) (t : List Row) : Clause → m (List Row)
  | .match optional parts pred => do
    let out ← t.mapM fun r => do
      let ms ← matchParts E r [] parts
      let kept ← ms.filterM fun (row, _) => do
        match pred with
        | none => pure true
        | some p => pure ((← ofResult (truth (← evalE E none row p))) == some true)
      if optional && kept.isEmpty then
        let fresh := (parts.flatMap PatternPart.vars).filter (!r.has ·)
        return [fresh.foldl (fun row x => row.bindV x .null) r]
      else return kept.map (·.1)
    return out.flatten
  | .unwind e v => do
    let out ← t.mapM fun r => do
      match ← evalE E none r e with
      | .null => pure []
      | .list xs => pure (xs.map (r.bindV v))
      | x => pure [r.bindV v x]
    return out.flatten
  | .call proc args yields pred => do
    let out ← t.mapM fun r => do
      let vs ← match args with
        | some as => pure (some (← evalEs E none r as))
        | none => pure none
      match E.procs proc.toLower vs with
      | none => throw s!"unknown procedure {proc}"
      | some res => do
        let rows ← ofResult res
        let rows := rows.map fun out => match yields with
          | none => out.foldl (fun acc (k, v) => acc.bindV k v) r
          | some ys => ys.foldl (fun acc (f, a) => acc.bindV a (lookupProp out f)) r
        rows.filterM fun row => do
          match pred with
          | none => pure true
          | some p => pure ((← ofResult (truth (← evalE E none row p))) == some true)
    return out.flatten
  | .with proj pred => do
    let rows ← evalProjection E t proj
    let kept ← rows.filterM fun (out, src) => do
      match pred with
      | none => pure true
      | some p => pure ((← ofResult (truth (← evalE E none (out ++ src) p))) == some true)
    return kept.map (·.1)
  | .return proj => do return (← evalProjection E t proj).map (·.1)
  | .merge .. => throw "MERGE is not part of the read-only semantics"
  | .set _ => throw "SET is not part of the read-only semantics"
  | .remove _ => throw "REMOVE is not part of the read-only semantics"
  | .create _ => throw "CREATE is not part of the read-only semantics"
  | .delete .. => throw "DELETE is not part of the read-only semantics"

def evalClauses (E : Env) (t : List Row) : List Clause → m (List Row)
  | [] => pure t
  | c :: cs => do evalClauses E (← evalClause E t c) cs

def evalUnions (E : Env) (input : List Row) (acc : List Row) :
    List (Bool × List Clause) → m (List Row)
  | [] => pure acc
  | (all, cs) :: rest => do
    let rows ← evalClauses E input cs
    let acc := if all then acc ++ rows else distinctBy rowEquiv (acc ++ rows)
    evalUnions E input acc rest

def evalQuery (E : Env) (input : List Row) : Query → m (List Row)
  | .mk first rest => do
    let rows ← evalClauses E input first
    let rows := if rest.any (!·.1) then distinctBy rowEquiv rows else rows
    evalUnions E input rows rest

end

/-- A grouped function call evaluates each argument list in its source row. -/
theorem evalE_groupFunction (E : Env) (r : Row) (rows : List Row)
    (name : String) (distinct : Bool) (args : List Expr)
    (h : isAggregateName name.toLower = true) :
    evalE E (some rows) r (.fn name distinct args) = (do
      let argss ← rows.mapM fun row => evalEs E none row args
      ofResult (aggregate name.toLower distinct argss)) := by
  change (if isAggregateName name.toLower then (do
      let argss ← rows.mapM fun row => evalEs E none row args
      ofResult (aggregate name.toLower distinct argss))
    else if name.toLower == "rand" && args.isEmpty then EvalEffects.randomValue
    else do ofResult (callFn E.G name.toLower (← evalEs E (some rows) r args))) = _
  rw [if_pos h]


end

/-- Simplification of `evalProjection` for non-aggregating, non-star,
non-distinct, unordered projections. -/
theorem evalProjection_plain (E : Env) (t : List Row) (items : List Item)
    (skip limit : Option Expr) (hnoAgg : itemsAgg items = false) :
    evalProjection E t (.mk false false items [] skip limit) =
      (do
        let projected ← t.mapM fun r => do
          let out ← evalItems E none r items
          return (out, r, (none : Option (List Row)))
        let sk ← evalSkip E skip
        let lim ← evalLimit E limit
        return applyWindow sk lim projected) := by
  rw [evalProjection, hnoAgg]
  simp only [Bool.false_eq_true, if_false, List.nil_append, applyDistinct,
    bind, Except.bind, pure, Except.pure]

/-- A singleton projection still evaluates its sort key before returning the row. -/
theorem evalProjection_order_single (E : Env) (r : Row) (items : List Item)
    (key : Expr) (dir : SortDir) (hnoAgg : itemsAgg items = false) :
    evalProjection E [r] (.mk false false items [(key, dir)] none none) =
      (do
        let out ← evalItems E none r items
        let _ ← sortKeys E none (out ++ r) [(key, dir)]
        pure [(out, r)]) := by
  rw [evalProjection, hnoAgg]
  simp only [Bool.false_eq_true, if_false, List.nil_append, applyDistinct,
    List.mapM_cons, List.mapM_nil, evalSkip, evalLimit, applyWindow]
  cases hi : evalItems E none r items with
  | error e => simp [hi, bind, Except.bind, pure, Except.pure]
  | ok out =>
    cases hs : sortKeys E none (out ++ r) [(key, dir)] <;>
      simp [hi, hs, bind, Except.bind, pure, Except.pure]

/-- The result of a query: its rows, each with the columns in `RETURN` order. -/
def run (E : Env) (q : Query) : Result (List Row) := evalQuery E [[]] q

/-- Execute the read-only semantics with an explicit, query-local random stream. -/
def runWithRandom (E : Env) (gen : StdGen) (q : Query) : Result (List Row) :=
  (evalQuery (m := RandomEval) E [[]] q gen).map Prod.fst

end CypherLean.Cypher
