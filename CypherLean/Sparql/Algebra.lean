import CypherLean.Sparql.Syntax

/-!
# Translation to the SPARQL algebra (section 18.2)

Group graph patterns become Join/LeftJoin/Minus/Filter/Extend trees with
filters scoped to their group and `OPTIONAL { P FILTER(F) }` turned into
`LeftJoin(G, P, F)`. Property paths whose top level is a link, an inverse
link or a sequence become triple patterns (sequences through hidden
variables); the rest stay path operators. The solution modifiers follow
section 18.2.4. Static checks required by the grammar notes (variable scope
of BIND and SELECT expressions, grouping) are done here too.
-/

namespace CypherLean.Sparql

inductive Alg where
  | bgp (ts : List (PTerm × PTerm × PTerm))
  | path (s : PTerm) (p : Path) (o : PTerm)
  | join (a b : Alg)
  | leftJoin (a b : Alg) (e : Option Expr)
  | filter (es : List Expr) (a : Alg)
  | union (a b : Alg)
  | minus (a b : Alg)
  | graph (g : PTerm) (a : Alg)
  | service (endpoint : PTerm) (silent : Bool) (a : Alg)
  | extend (a : Alg) (v : String) (e : Expr)
  | table (vars : List String) (rows : List (List (Option Term)))
  /-- Group by keys (expression and optional alias), computing aggregates into hidden variables. -/
  | group (keys : List (Expr × Option String)) (aggs : List (String × Expr)) (a : Alg)
  | orderBy (a : Alg) (conds : List (Bool × Expr))
  | project (a : Alg) (vars : List String)
  | distinct (a : Alg)
  | reduced (a : Alg)
  | slice (a : Alg) (offset : Nat) (limit : Option Nat)
  deriving Inhabited, Repr

def isHidden (v : String) : Bool := v.startsWith "_:"

structure TState where
  fresh : Nat := 0
  aggs : List (String × Expr) := []

abbrev TM := StateT TState (Except String)

def freshVar : TM String := do
  let s ← get
  set { s with fresh := s.fresh + 1 }
  return s!"_:path{s.fresh}"

def joinAlg (a b : Alg) : Alg :=
  match a with
  | .bgp [] => b
  | _ => match a, b with
    | .bgp xs, .bgp ys => .bgp (xs ++ ys)
    | _, _ => .join a b

/-- Variables in scope of an algebra expression (section 18.2.1). -/
partial def Alg.scope : Alg → List String
  | .bgp ts => (ts.foldl (fun acc (s, p, o) => acc ++ s.vars ++ p.vars ++ o.vars) []).eraseDups
  | .path s _ o => (s.vars ++ o.vars).eraseDups
  | .join a b | .leftJoin a b _ | .union a b => (a.scope ++ b.scope).eraseDups
  | .minus a _ => a.scope
  | .filter _ a | .orderBy a _ | .distinct a | .reduced a | .slice a _ _ => a.scope
  | .graph g a => (g.vars ++ a.scope).eraseDups
  | .service _ _ a => a.scope
  | .extend a v _ => (a.scope ++ [v]).eraseDups
  | .table vs _ => vs
  | .group keys aggs _ =>
    (keys.filterMap (fun (e, alias) => match alias, e with
      | some v, _ => some v | none, .var v => some v | _, _ => none)) ++ aggs.map (·.1)
  | .project _ vs => vs

mutual
partial def Expr.hasAgg : Expr → Bool
  | .agg .. => true
  | .or a b | .and a b | .cmp _ a b | .arith _ a b => a.hasAgg || b.hasAgg
  | .not a | .neg a | .plus a => a.hasAgg
  | .inList e l _ => e.hasAgg || l.any Expr.hasAgg
  | .call _ args | .fn _ args => args.any Expr.hasAgg
  | _ => false
end

/-- Variables an expression mentions outside of EXISTS and aggregates. -/
partial def Expr.freeVars : Expr → List String
  | .var v => [v]
  | .or a b | .and a b | .cmp _ a b | .arith _ a b => a.freeVars ++ b.freeVars
  | .not a | .neg a | .plus a => a.freeVars
  | .inList e l _ => e.freeVars ++ l.foldl (fun acc x => acc ++ x.freeVars) []
  | .call _ args | .fn _ args => args.foldl (fun acc x => acc ++ x.freeVars) []
  | _ => []

/-- Replace aggregates by hidden variables, recording them. -/
partial def liftAggs (e : Expr) : TM Expr := do
  match e with
  | .agg name distinct arg sep =>
    if let some a := arg then
      if a.hasAgg then throw "nested aggregate"
    let s ← get
    let v := s!"_:agg{s.aggs.length}"
    set { s with aggs := s.aggs ++ [(v, Expr.agg name distinct arg sep)] }
    return .var v
  | .or a b => return .or (← liftAggs a) (← liftAggs b)
  | .and a b => return .and (← liftAggs a) (← liftAggs b)
  | .cmp op a b => return .cmp op (← liftAggs a) (← liftAggs b)
  | .arith op a b => return .arith op (← liftAggs a) (← liftAggs b)
  | .not a => return .not (← liftAggs a)
  | .neg a => return .neg (← liftAggs a)
  | .plus a => return .plus (← liftAggs a)
  | .inList x l n => return .inList (← liftAggs x) (← l.mapM liftAggs) n
  | .call f args => return .call f (← args.mapM liftAggs)
  | .fn f args => return .fn f (← args.mapM liftAggs)
  | _ => return e

partial def translatePath (s : PTerm) (p : Path) (o : PTerm) : TM (List Alg) := do
  match p with
  | .iri i => return [.bgp [(s, .term (.iri i), o)]]
  | .inv (.iri i) => return [.bgp [(o, .term (.iri i), s)]]
  | .seq a b =>
    let v ← freshVar
    return (← translatePath s a (.var v)) ++ (← translatePath (.var v) b o)
  | _ => return [.path s p o]

def translateTriples (ts : List TriplePath) : TM Alg := do
  let mut acc : Alg := .bgp []
  for t in ts do
    let parts ← match t.p with
      | .var v => pure [Alg.bgp [(t.s, .var v, t.o)]]
      | .path p => translatePath t.s p t.o
    for part in parts do acc := joinAlg acc part
  return acc

mutual
partial def translatePattern (p : Pattern) : TM Alg := do
  match p with
  | .sub q => translateQuery q
  | .group elems => translateGroup elems

partial def translateGroup (elems : List Elem) : TM Alg := do
  let mut g : Alg := .bgp []
  let mut filters : List Expr := []
  for e in elems do
    match e with
    | .filter x =>
      if x.hasAgg then throw "aggregate in FILTER"
      filters := filters ++ [x]
    | .optional p =>
      let direct := match p with
        | .group es => es.any (fun e => match e with | .filter _ => true | _ => false)
        | _ => false
      match ← translatePattern p with
      | .filter fs a =>
        if !direct then g := .leftJoin g (.filter fs a) none else
        let cond := fs.foldl (fun acc f => match acc with | none => some f | some c => some (.and c f)) none
        g := .leftJoin g a cond
      | a => g := .leftJoin g a none
    | .minus p => g := .minus g (← translatePattern p)
    | .bind x v =>
      if x.hasAgg then throw "aggregate in BIND"
      if g.scope.contains v then throw s!"BIND variable ?{v} already in scope"
      g := .extend g v x
    | .triples ts => g := joinAlg g (← translateTriples ts)
    | .union ps =>
      let mut u : Option Alg := none
      for p in ps do
        let a ← translatePattern p
        u := some (match u with | none => a | some x => .union x a)
      g := joinAlg g (u.getD (.bgp []))
    | .graph n p => g := joinAlg g (.graph n (← translatePattern p))
    | .service ep silent p => g := joinAlg g (.service ep silent (← translatePattern p))
    | .values vs rows => g := joinAlg g (.table vs rows)
    | .group p => g := joinAlg g (← translatePattern p)
  if filters.isEmpty then return g
  return .filter filters g

partial def translateQuery (q : Query) : TM Alg := do
  let saved := (← get).aggs
  modify fun s => { s with aggs := [] }
  let mut x ← translatePattern q.where_
  let whereScope := x.scope
  let (items, distinct, reduced, isSelect) := match q.form with
    | .select (.items xs) d r => (some xs, d, r, true)
    | .select .star d r => (none, d, r, true)
    | _ => (none, false, false, false)
  -- lift aggregates out of SELECT, HAVING and ORDER BY
  let items ← match items with
    | some xs => some <$> xs.mapM fun (v, e) => do
        match e with
        | some e => pure (v, some (← liftAggs e))
        | none => pure (v, none)
    | none => pure none
  let having ← q.having.mapM liftAggs
  let orderBy ← q.orderBy.mapM fun (asc, e) => do pure (asc, ← liftAggs e)
  for (e, _) in q.groupBy do
    if e.hasAgg then throw "aggregate in GROUP BY"
  let aggs := (← get).aggs
  let grouped := !q.groupBy.isEmpty || !aggs.isEmpty
  if grouped then
    if isSelect && items.isNone then throw "SELECT * not allowed with GROUP BY"
    x := .group q.groupBy aggs x
    -- only grouped variables may be projected
    let groupVars := x.scope
    if let some xs := items then
      let mut avail := groupVars
      for (v, e) in xs do
        match e with
        | none => unless avail.contains v do throw s!"variable ?{v} is not grouped"
        | some e =>
          for fv in e.freeVars do
            unless avail.contains fv do throw s!"variable ?{fv} is not grouped"
          avail := avail ++ [v]
  unless having.isEmpty do x := .filter having x
  if let some (vs, rows) := q.values then x := joinAlg x (.table vs rows)
  let mut projVars : List String := []
  match items with
  | some xs =>
    let mut seen : List String := []
    for (v, e) in xs do
      match e with
      | some e =>
        if seen.contains v || (!grouped && whereScope.contains v) then
          throw s!"variable ?{v} already in scope"
        x := .extend x v e
      | none => pure ()
      seen := seen ++ [v]
    projVars := xs.map (·.1)
  | none => projVars := (x.scope.filter (!isHidden ·))
  unless orderBy.isEmpty do x := .orderBy x orderBy
  if isSelect then x := .project x projVars
  if distinct then x := .distinct x
  if reduced then x := .reduced x
  if q.limit.isSome || q.offset.isSome then x := .slice x (q.offset.getD 0) q.limit
  modify fun s => { s with aggs := saved }
  return x
end

def translate (q : Query) : Except String Alg :=
  (translateQuery q).run' {}

end CypherLean.Sparql
