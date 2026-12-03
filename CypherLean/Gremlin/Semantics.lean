import CypherLean.Gremlin.Core

/-!
# A traverser-based evaluator for Gremlin

Each step maps the array of live traversers to a new array (breadth-first,
fully materialised). For pipelines of map/flatMap/filter steps this gives the
same results, in the same order, as TinkerPop's lazy depth-first iteration;
barriers (`order`, `dedup`, `fold`, `group`, ...) behave identically. Where the
two strategies differ observably (lazy side effects read back mid-stream,
`repeat` emit order) we follow the breadth-first reading.

Modulators (`as`, `by`, `option`, `with`, `from`/`to`, `times`/`until`/`emit`)
are attached to their step by `compile` before evaluation.
-/

namespace CypherLean.Gremlin

structure CStep where
  name : String
  args : Array Arg
  mods : Array Step := #[]
  pre : Array Step := #[]
  labels : Array String := #[]
  deriving Inhabited

def CStep.bys (c : CStep) : Array Step := c.mods.filter (·.name == "by")
def CStep.mod? (c : CStep) (n : String) : Option Step := c.mods.find? (·.name == n)

private def labelArgs (args : Array Arg) : Array String :=
  args.filterMap fun | .lit (.str x) => some x | _ => none

/-- Attach modulators to the steps they modulate. -/
def compile (steps : Array Step) : Array CStep := Id.run do
  let mut out : Array CStep := #[]
  let mut pending : Array Step := #[]
  for s in steps do
    match s.name with
    | "as" =>
      if out.isEmpty then out := out.push { name := "as", args := #[], labels := labelArgs s.args }
      else out := out.modify (out.size - 1) fun c => { c with labels := c.labels ++ labelArgs s.args }
    | "until" | "emit" | "times" =>
      match out.back? with
      | some c => if c.name == "repeat" then
                    out := out.modify (out.size - 1) fun c => { c with mods := c.mods.push s }
                  else pending := pending.push s
      | none => pending := pending.push s
    | "by" | "option" | "with" | "from" | "to" | "read" | "write" =>
      if out.isEmpty then out := out.push { name := "identity", args := #[], mods := #[s] }
      else out := out.modify (out.size - 1) fun c => { c with mods := c.mods.push s }
    | n =>
      if n == "repeat" then
        out := out.push { name := n, args := s.args, pre := pending }
        pending := #[]
      else out := out.push { name := n, args := s.args }
  return out

def concatMapM (xs : Array α) (f : α → M (Array β)) : M (Array β) := do
  let mut out := #[]
  for x in xs do out := out ++ (← f x)
  return out

def expand (ts : Array Traverser) : Array Value := Id.run do
  let mut out := #[]
  for t in ts do
    for _ in [0:t.bulk] do out := out.push t.obj
  return out

def asList? : Value → Option (Array Value)
  | .list xs | .set xs => some xs
  | .path os => some (os.map (·.1))
  | _ => none

def isReducer (n : String) : Bool :=
  ["count", "sum", "min", "max", "mean", "fold", "groupCount", "group", "tree", "cap"].contains n

def predNames : List String :=
  ["eq", "neq", "lt", "lte", "gt", "gte", "inside", "outside", "between", "within", "without",
   "not", "containing", "notContaining", "startingWith", "notStartingWith", "endingWith",
   "notEndingWith", "regex", "notRegex"]

def opApply (op : String) (a b : Value) : M Value := do
  let liftN (r : Except String Num) : M Value := do
    match r with
    | .ok n => return .num n
    | .error e => throw e
  match op, a, b with
  | "sum", .num x, .num y => liftN (x.add y)
  | "minus", .num x, .num y => liftN (x.sub y)
  | "mult", .num x, .num y => liftN (x.mul y)
  | "div", .num x, .num y => liftN (x.div y)
  | "min", .num x, .num y => return if (x.compare y) == some .gt then .num y else .num x
  | "max", .num x, .num y => return if (x.compare y) == some .lt then .num y else .num x
  | "assign", _, y => return y
  | "and", .bool x, .bool y => return .bool (x && y)
  | "or", .bool x, .bool y => return .bool (x || y)
  | "addAll", .list x, y => return .list (x ++ ((asList? y).getD #[y]))
  | "addAll", .set x, y => return .set (((asList? y).getD #[y]).foldl Value.setInsert x)
  | "addAll", .map x, .map y => return .map (y.foldl (fun m (k, v) => Value.mapPut m k v) x)
  | "sum", .null, y | "minus", .null, y => return y
  | op, a, b => throw s!"operator {op} cannot be applied to {a.javaString} and {b.javaString}"

/-! ## Arguments -/

mutual

partial def argVal (a : Arg) : M Value := do
  match a with
  | .lit v => return v
  | .var n => lookupParam n
  | .list xs => return .list (← xs.mapM argVal)
  | .set xs => return .set ((← xs.mapM argVal).foldl Value.setInsert #[])
  | .map kvs => return .map (← kvs.mapM fun (k, v) => return (← argVal k, ← argVal v))
  | .enum ty n => return mkToken ty n
  | .call "datetime" #[s] => match ← argVal s with
    | .str s => match parseDateTime s with
      | .ok ms => return .date ms
      | .error e => throw e
    | _ => throw "datetime() requires a string"
  | .call "datetime" #[] => return .date 0
  | .call n args =>
    if n.startsWith "Cardinality." then
      match args[0]? with
      | some x => argVal x
      | none => return .null
    else match ← argPred? a with
      | some p => return .pred p
      | none => throw s!"unsupported call {n}"
  | .strategy n _ => return .str n
  | .trav _ => throw "a traversal is not a value here"

/-- Read an argument as a predicate, if it denotes one. -/
partial def argPred? (a : Arg) : M (Option Pred) := do
  match a with
  | .lit (.pred p) => return some p
  | .var n => match ← lookupParam n with
    | .pred p => return some p
    | _ => return none
  | .call n args =>
    let short := (n.splitOn ".").getLast!
    if n == "and" || n == "or" then
      let some p ← argPred? args[0]! | return none
      let some q ← argPred? args[1]! | return none
      return some (if n == "and" then .and p q else .or p q)
    if n == "negate" then
      let some p ← argPred? args[0]! | return none
      return some (.not p)
    if n.startsWith "P." || n.startsWith "TextP." then
      return some (← mkPred short args)
    return none
  | .trav steps =>
    match steps[0]? with
    | some (Step.mk n args) =>
      if !predNames.contains n then return none
      let mut p ← mkPred n args
      for s in steps.extract 1 steps.size do
        let some q ← argPred? (s.args[0]!) | return none
        p := if s.name == "and" then .and p q else .or p q
      return some p
    | none => return none
  | _ => return none

partial def mkPred (n : String) (args : Array Arg) : M Pred := do
  let vals ← args.mapM fun x => do
    match ← argPred? x with
    | some p => return .pred p
    | none => argVal x
  let flat := vals.foldl (fun acc v => match v with
    | .list xs => acc ++ xs
    | v => acc.push v) #[]
  let one : M Value := match vals[0]? with
    | some v => pure v
    | none => throw s!"P.{n} requires an argument"
  match n with
  | "eq" | "neq" | "lt" | "lte" | "gt" | "gte" => return .cmp n (← one)
  | "within" => return .within flat
  | "without" => return .without flat
  | "between" => return .between vals[0]! vals[1]!
  | "inside" => return .inside vals[0]! vals[1]!
  | "outside" => return .outside vals[0]! vals[1]!
  | "not" => match ← one with
    | .pred p => return .not p
    | v => return .not (.cmp "eq" v)
  | "containing" | "notContaining" | "startingWith" | "notStartingWith" | "endingWith"
  | "notEndingWith" | "regex" | "notRegex" => return .text n (← one)
  | _ => throw s!"unknown predicate {n}"

end

def argStr (a : Arg) : M String := do
  match ← argVal a with
  | .str s => return s
  | v => throw s!"expected a string, got {v.javaString}"

def argNat (a : Arg) : M Int := do
  match ← argVal a with
  | .num (.int _ v) => return v
  | .num n => return n.toRat.1 / Int.ofNat n.toRat.2
  | v => throw s!"expected an integer, got {v.javaString}"

def travOf? : Arg → Option (Array Step)
  | .trav s => some s
  | _ => none

def isScope (a : Arg) (n : String) : Bool :=
  match a with
  | .enum ty m => (ty == "Scope" || (ty == "" && enumType m == "Scope")) && m == n
  | _ => false

/-- Split off a leading `Scope` argument. -/
def scopeArgs (args : Array Arg) : Bool × Array Arg :=
  match args[0]? with
  | some a => if isScope a "local" then (true, args.extract 1 args.size)
              else if isScope a "global" then (false, args.extract 1 args.size)
              else (false, args)
  | none => (false, args)

/-! ## Strategies and visibility -/

def vertexIdxOf (v : Value) : M Nat := do
  match v with
  | .vertex id => match (← graph).vertexIdx? id with
    | some i => return i
    | none => throw s!"vertex {id.javaString} does not exist"
  | _ => throw s!"expected a vertex, got {v.javaString}"

def edgeIdxOf (v : Value) : M Nat := do
  match v with
  | .edge id => match (← graph).edgeIdx? id with
    | some i => return i
    | none => throw s!"edge {id.javaString} does not exist"
  | _ => throw s!"expected an edge, got {v.javaString}"

def partitionOk (props : Array (String × Value)) : M Bool := do
  match (← get).partition with
  | none => return true
  | some (k, reads) => return props.any fun (k', v) => k == k' && reads.any (Value.javaEq v)

/-- Path segment of a `p[..]` value. -/
def pathValue (os : Array (Value × Array String)) : Value := .path os

namespace MathExpr

def mathFuncs : List String :=
  ["abs", "acos", "asin", "atan", "cbrt", "ceil", "cos", "cosh", "exp", "floor", "log",
   "log10", "log2", "sin", "sinh", "sqrt", "tan", "tanh", "signum"]

mutual
-- recursive descent: expr := term (('+'|'-') term)* ; term := unary (('*'|'/'|'%') unary)* ;
-- unary := '-' unary | power ; power := atom ('^' unary)?
partial def parseExpr (toks : Array String) (env : Array (String × Float)) (k : Nat) (fuel : Nat) : Except String (Float × Nat) := do
  if fuel == 0 then throw "math() expression too deep"
  let (a, k) ← parseTerm toks env k (fuel - 1)
  let mut acc := a
  let mut k := k
  while toks[k]? == some "+" || toks[k]? == some "-" do
    let op := toks[k]!
    let (b, k') ← parseTerm toks env (k + 1) (fuel - 1)
    acc := if op == "+" then acc + b else acc - b
    k := k'
  return (acc, k)
partial def parseTerm (toks : Array String) (env : Array (String × Float)) (k : Nat) (fuel : Nat) : Except String (Float × Nat) := do
  if fuel == 0 then throw "math() expression too deep"
  let (a, k) ← parseUnary toks env k (fuel - 1)
  let mut acc := a
  let mut k := k
  while toks[k]? == some "*" || toks[k]? == some "/" || toks[k]? == some "%" do
    let op := toks[k]!
    let (b, k') ← parseUnary toks env (k + 1) (fuel - 1)
    acc := if op == "*" then acc * b else if op == "/" then acc / b
      else acc - b * (if acc / b < 0 then (acc / b).ceil else (acc / b).floor)
    k := k'
  return (acc, k)
partial def parseUnary (toks : Array String) (env : Array (String × Float)) (k : Nat) (fuel : Nat) : Except String (Float × Nat) := do
  if fuel == 0 then throw "math() expression too deep"
  if toks[k]? == some "-" then
    let (a, k) ← parseUnary toks env (k + 1) (fuel - 1)
    return (-a, k)
  if toks[k]? == some "+" then return ← parseUnary toks env (k + 1) (fuel - 1)
  let (a, k) ← parseAtom toks env k (fuel - 1)
  if toks[k]? == some "^" then
    let (b, k) ← parseUnary toks env (k + 1) (fuel - 1)
    return (a ^ b, k)
  return (a, k)
partial def parseAtom (toks : Array String) (env : Array (String × Float)) (k : Nat) (fuel : Nat) : Except String (Float × Nat) := do
  if fuel == 0 then throw "math() expression too deep"
  let some tk := toks[k]? | throw "math() unexpected end of expression"
  if tk == "(" then
    let (a, k) ← parseExpr toks env (k + 1) (fuel - 1)
    unless toks[k]? == some ")" do throw "math() expected ')'"
    return (a, k + 1)
  if tk.front.isDigit || tk.front == '.' then
    let (m, e) := match tk.toLower.splitOn "e" with
      | [m, e] => (m, (if e.startsWith "-" then -1 else 1) * Int.ofNat ((e.dropWhile (fun c => c == '-' || c == '+')).toNat!))
      | _ => (tk, 0)
    let (w, f) := match m.splitOn "." with
      | [w, f] => (w, f)
      | _ => (m, "")
    return (FloatBits.ofDecimal false (w ++ f).toNat! (e - Int.ofNat f.length), k + 1)
  if toks[k+1]? == some "(" && mathFuncs.contains tk then
    let (a, k) ← parseExpr toks env (k + 2) (fuel - 1)
    unless toks[k]? == some ")" do throw "math() expected ')'"
    let r := match tk with
      | "abs" => a.abs | "acos" => a.acos | "asin" => a.asin | "atan" => a.atan
      | "cbrt" => a.cbrt | "ceil" => a.ceil | "cos" => a.cos | "cosh" => a.cosh
      | "exp" => a.exp | "floor" => a.floor | "log" => a.log | "log10" => a.log10
      | "log2" => a.log2 | "sin" => a.sin | "sinh" => a.sinh | "sqrt" => a.sqrt
      | "tan" => a.tan | "tanh" => a.tanh
      | _ => if a > 0 then 1 else if a < 0 then -1 else 0
    return (r, k + 1)
  if tk == "pi" || tk == "π" then return (3.141592653589793, k + 1)
  if tk == "e" then return (2.718281828459045, k + 1)
  match env.find? (·.1 == tk) with
  | some (_, x) => return (x, k + 1)
  | none => throw s!"math() unknown variable {tk}"
end

end MathExpr

/-! ## Evaluation -/

mutual

/-- Run steps over traversers; `start` marks the beginning of a root/`g.` traversal. -/
partial def runSteps (cs : Array CStep) (ts : Array Traverser) (start : Bool) : M (Array Traverser) := do
  let mut ts := ts
  let mut start := start
  for c in cs do
    if start && ["withSideEffect", "withSack", "withStrategies", "withoutStrategies", "withBulk",
                 "withPath", "with", "withComputer"].contains c.name then
      configure c
      continue
    ts ← applyStep c ts start
    start := false
    if !c.labels.isEmpty then ts := ts.map (·.addLabels c.labels)
    burn (ts.size + 1)
  return ts

partial def run (steps : Array Step) (t : Traverser) : M (Array Traverser) :=
  runSteps (compile steps) #[t] false

partial def runMany (steps : Array Step) (ts : Array Traverser) : M (Array Traverser) :=
  runSteps (compile steps) ts false

partial def firstOf (steps : Array Step) (t : Traverser) : M (Option Value) := do
  return (← run steps t)[0]?.map (·.obj)

/-- Filter test: a predicate on the object, or a traversal that must produce something. -/
partial def testArg (a : Arg) (t : Traverser) : M Bool := do
  match ← argPred? a with
  | some p => return p.holds t.obj
  | none => match a with
    | .trav steps => return !(← run steps t).isEmpty
    | _ => return Value.eqC t.obj (← argVal a)

partial def configure (c : CStep) : M Unit := do
  match c.name with
  | "withSideEffect" =>
    let k ← argStr c.args[0]!
    let v ← match c.args[1]? with
      | some (Arg.trav steps) => do pure ((← firstOf steps (Traverser.fresh .null)).getD .null)
      | some a => argVal a
      | none => pure .null
    setSideEffect k v
    if let some op := c.args[2]? then
      match ← argVal op with
      | .token _ o => modify fun s => { s with seOps := s.seOps.push (k, o) }
      | _ => pure ()
  | "withSack" =>
    modify fun s => { s with sackInit := c.args[0]? }
    if let some op := c.args[1]? then
      match ← argVal op with
      | .token _ o => modify fun s => { s with sackMerge := some o }
      | _ => pure ()
  | "withStrategies" =>
    for a in c.args do
      match a with
      | .strategy "SubgraphStrategy" cfg =>
        let mut sg : Subgraph := {}
        for (k, v) in cfg do
          match k, v with
          | "vertices", .trav s => sg := { sg with vertices := some s }
          | "edges", .trav s => sg := { sg with edges := some s }
          | "vertexProperties", .trav s => sg := { sg with vertexProperties := some s }
          | "checkAdjacentVertices", .lit (.bool b) => sg := { sg with checkAdjacentVertices := b }
          | _, _ => pure ()
        modify fun s => { s with subgraph := some sg }
      | .strategy "PartitionStrategy" cfg =>
        let key := cfg.find? (·.1 == "partitionKey")
        let reads := cfg.find? (·.1 == "readPartitions")
        match key, reads with
        | some (_, k), some (_, r) =>
          let k ← argStr k
          let r ← match ← argVal r with
            | .list xs | .set xs => pure xs
            | v => pure #[v]
          modify fun s => { s with partition := some (k, r) }
        | _, _ => pure ()
      | .strategy "SeedStrategy" cfg =>
        if let some (_, v) := cfg.find? (·.1 == "seed") then
          let n ← argNat v
          modify fun s => { s with seed := some n.toNat }
      | .strategy "ProductiveByStrategy" _ => modify fun s => { s with productiveBy := true }
      | .var "ProductiveByStrategy" => modify fun s => { s with productiveBy := true }
      | .var "ReadOnlyStrategy" => modify fun s => { s with writable := false }
      | .strategy "ReadOnlyStrategy" _ => modify fun s => { s with writable := false }
      | _ => pure ()
  | _ => pure ()

-- ### Visibility under SubgraphStrategy / PartitionStrategy

partial def withoutStrategy (act : M α) : M α := do
  let s ← get
  set { s with subgraph := none, partition := none }
  let r ← act
  modify fun s' => { s' with subgraph := s.subgraph, partition := s.partition }
  return r

partial def vertexVisible (i : Nat) : M Bool := do
  let g ← graph
  let v := g.vertices[i]!
  if !(← partitionOk (v.props.map fun p => (p.key, p.value))) then return false
  match (← get).subgraph with
  | some { vertices := some f, .. } =>
    withoutStrategy do return !(← run f (Traverser.fresh (.vertex v.id))).isEmpty
  | _ => return true

partial def edgeVisible (i : Nat) : M Bool := do
  let g ← graph
  let e := g.edges[i]!
  if !(← partitionOk e.props) then return false
  let st ← get
  let adjacentOk ← match st.subgraph with
    | some sg => if sg.checkAdjacentVertices then do
                   pure ((← vertexVisible e.outV) && (← vertexVisible e.inV))
                 else pure true
    | none => if st.partition.isSome then do
                pure ((← vertexVisible e.outV) && (← vertexVisible e.inV))
              else pure true
  if !adjacentOk then return false
  match st.subgraph with
  | some { edges := some f, .. } =>
    withoutStrategy do return !(← run f (Traverser.fresh (.edge e.id))).isEmpty
  | _ => return true

partial def propsOf (v : Value) : M (Array Value) := do
  let ps ← rawProps v
  let ps := match (← get).partition with
    | some (k, _) => ps.filter (propKeyOf · != k)
    | none => ps
  match v, (← get).subgraph with
  | .vertex _, some { vertexProperties := some f, .. } =>
    ps.filterM fun p => withoutStrategy do return !(← run f (Traverser.fresh p)).isEmpty
  | _, _ => return ps

partial def propsWithKeys (v : Value) (keys : Array String) : M (Array Value) := do
  let ps ← propsOf v
  if keys.isEmpty then return ps
  -- TinkerGraph iterates the requested keys in order
  return keys.foldl (fun acc k => acc ++ ps.filter (propKeyOf · == k)) #[]

-- ### Navigation

partial def adjacent (v : Value) (dir : String) (labels : Array String) (edges : Bool) : M (Array Value) := do
  let vi ← vertexIdxOf v
  let g ← graph
  let rec pick (es : Array Nat) (out : Bool) : M (Array Value) := do
    let ordered := if labels.isEmpty then es
      else labels.foldl (fun acc l => acc ++ es.filter (fun e => (g.edges[e]!).label == l)) #[]
    let mut res := #[]
    for e in ordered do
      if !(← edgeVisible e) then continue
      let er := g.edges[e]!
      if edges then res := res.push (.edge er.id)
      else
        let other := if out then er.inV else er.outV
        if ← vertexVisible other then res := res.push (.vertex (g.vertices[other]!).id)
    return res
  let vr := g.vertices[vi]!
  match dir with
  | "OUT" => pick vr.outE true
  | "IN" => pick vr.inE false
  | _ => return (← pick vr.outE true) ++ (← pick vr.inE false)

partial def edgeLabels (args : Array Arg) : M (Array String) := do
  let mut out := #[]
  for a in args do
    match ← argVal a with
    | .str s => out := out.push s
    | .list xs => for x in xs do if let .str s := x then out := out.push s
    | _ => pure ()
  return out

-- ### Projections (`by` modulators)

partial def keyProj (k : String) (v : Value) : M (Option Value) := do
  match v with
  | .vertex _ =>
    let ps ← propsWithKeys v #[k]
    if ps.size > 1 then throw s!"Multiple properties exist for the provided key, use Vertex.properties({k})"
    return ps[0]?.map propValueOf
  | .edge _ | .vprop .. => return (← propsWithKeys v #[k])[0]?.map propValueOf
  | .map kvs => return Value.mapGet? kvs (.str k)
  | _ => throw s!"The by(\"{k}\") modulator can only be applied to a traverser that is an Element or a Map - it is being applied to [{v.javaString}] a {v.typeRank} class instead"

/-- Apply `by(args)` to a traverser; `none` when the modulator is unproductive. -/
partial def proj (args : Array Arg) (t : Traverser) : M (Option Value) := do
  match args[0]? with
  | none => return some t.obj
  | some (Arg.lit (Value.str k)) => keyProj k t.obj
  | some (Arg.trav steps) => firstOf steps t
  | some a@(.var _) => match ← argVal a with
    | .str k => keyProj k t.obj
    | .token "T" n => return some (← tokenValue n t.obj)
    | _ => return some t.obj
  | some (Arg.enum ty n) => match mkToken ty n with
    | .token "T" n => return some (← tokenValue n t.obj)
    | .token "Column" c => return columnOf c t.obj
    | _ => return some t.obj
  | some _ => return some t.obj

partial def columnOf (c : String) (v : Value) : Option Value :=
  match c, v with
  | "keys", .map kvs => some (.set (kvs.map (·.1)))
  | "values", .map kvs => some (.list (kvs.map (·.2)))
  | "keys", .entry k _ => some k
  | "values", .entry _ x => some x
  | "keys", .path os => some (.list (os.map fun (_, ls) => .set (ls.map .str)))
  | "values", .path os => some (.list (os.map (·.1)))
  | _, _ => none

partial def byProj (m : Option Step) (t : Traverser) : M (Option Value) := do
  match m with
  | none => return some t.obj
  | some s =>
    let r ← proj s.args t
    if r.isNone && (← get).productiveBy then return some .null
    return r

/-- Round-robin `by` modulator `i`. -/
partial def byAt (c : CStep) (i : Nat) : Option Step :=
  let bys := c.bys
  if bys.isEmpty then none else bys[i % bys.size]?

-- ### Scoping (`select`, `where`, `math`)

partial def popGet (pop : String) (t : Traverser) (k : String) : Option Value :=
  let hits := t.path.filter (·.2.contains k) |>.map (·.1)
  if hits.isEmpty then none
  else match pop with
    | "first" => hits[0]?
    | "all" => some (.list hits)
    | "mixed" => if hits.size == 1 then hits[0]? else some (.list hits)
    | _ => hits.back?

partial def scopeValue (pop : String) (t : Traverser) (k : String) : M (Option Value) := do
  match t.obj with
  | .map kvs => if let some v := Value.mapGet? kvs (.str k) then return some v
  | _ => pure ()
  if let some v ← sideEffect? k then return some v
  return popGet pop t k

-- ### Steps

partial def spawnSack : M (Option Value) := do
  match (← get).sackInit with
  | none => return none
  | some (Arg.trav steps) => firstOf steps (Traverser.fresh .null)
  | some a => return some (← argVal a)

partial def spawn (vs : Array Value) : M (Array Traverser) := do
  let sack ← spawnSack
  return vs.map fun v => { (Traverser.fresh v) with sack }

partial def allVertices : M (Array Value) := do
  let g ← graph
  let mut out := #[]
  for i in [0:g.vertices.size] do
    if ← vertexVisible i then out := out.push (.vertex (g.vertices[i]!).id)
  return out

partial def allEdges : M (Array Value) := do
  let g ← graph
  let mut out := #[]
  for i in [0:g.edges.size] do
    if ← edgeVisible i then out := out.push (.edge (g.edges[i]!).id)
  return out

partial def idList (args : Array Arg) : M (Array Value) := do
  let mut out := #[]
  for a in args do
    match ← argVal a with
    | .list xs | .set xs => out := out ++ xs
    | v => out := out.push v
  return out.map fun v => match v with
    | .vertex i | .edge i => i
    | v => v

partial def elementsById (vertices : Bool) (args : Array Arg) : M (Array Value) := do
  if args.isEmpty then return ← (if vertices then allVertices else allEdges)
  let ids ← idList args
  let g ← graph
  let mut out := #[]
  for id in ids do
    if vertices then
      if let some i := g.vertexIdx? id then
        if ← vertexVisible i then out := out.push (.vertex (g.vertices[i]!).id)
    else
      if let some i := g.edgeIdx? id then
        if ← edgeVisible i then out := out.push (.edge (g.edges[i]!).id)
  return out

/-- Does an element carry property `key` satisfying `test`? -/
partial def hasProp (v : Value) (key : String) (test : Value → Bool) : M Bool := do
  if !v.isElement then
    match v with
    | .map kvs => return (Value.mapGet? kvs (.str key)).any test
    | _ => return false
  return (← propsWithKeys v #[key]).any (test ∘ propValueOf)

partial def valueTest (a : Arg) : M (Value → Bool) := do
  match ← argPred? a with
  | some p => return p.holds
  | none =>
    let v ← argVal a
    return fun x => Value.eqC x v

partial def hasStep (args : Array Arg) (t : Traverser) : M Bool := do
  let v := t.obj
  match args.size with
  | 1 =>
    match args[0]! with
    | .enum ty n => match mkToken ty n with
      | .token "T" _ => return true
      | _ => return false
    | a => return (← propsWithKeys v #[← argStr a]).size > 0
  | 2 =>
    let (keyArg, valArg) := (args[0]!, args[1]!)
    -- has(key, traversal)
    if let .trav steps := valArg then
      if (← argPred? valArg).isNone then
        match keyArg with
        | .enum ty n => match mkToken ty n with
          | .token "T" tok => return !(← run steps (t.ext (← tokenValue tok v))).isEmpty
          | _ => return false
        | _ =>
          let ps ← propsWithKeys v #[← argStr keyArg]
          for p in ps do
            if !(← run steps (t.ext (propValueOf p))).isEmpty then return true
          return false
    let test ← valueTest valArg
    match keyArg with
    | .enum ty n => match mkToken ty n with
      | .token "T" "label" => return test (.str (← labelOf v))
      | .token "T" "id" => return test (← idOf v)
      | .token "T" tok => return test (← tokenValue tok v)
      | _ => return false
    | _ => hasProp v (← argStr keyArg) test
  | 3 =>
    let lbl ← argStr args[0]!
    if (← labelOf v) != lbl then return false
    hasStep #[args[1]!, args[2]!] t
  | _ => throw "unsupported has() form"

/-- `hasLabel`/`hasId`/`hasKey`/`hasValue` argument lists: a predicate or values. -/
partial def matchAny (args : Array Arg) (x : Value) : M Bool := do
  if args.size == 1 then
    if let some p ← argPred? args[0]! then return p.holds x
  let mut vals := #[]
  for a in args do
    match ← argVal a with
    | .list xs | .set xs => vals := vals ++ xs
    | .pred p => if p.holds x then return true
    | v => vals := vals.push v
  return vals.any fun v => Value.eqC x (match v with | .vertex i | .edge i => i | v => v)

/-- `values()` / `properties()` -/
partial def propsStep (values : Bool) (args : Array Arg) (t : Traverser) : M (Array Traverser) := do
  let keys ← edgeLabels args
  match t.obj with
  | .map kvs =>
    -- values(..) on a map is not defined by Gremlin; treat like select
    if values then return kvs.filterMap fun (k, v) =>
      match k with | .str s => if keys.isEmpty || keys.contains s then some (t.ext v) else none | _ => none
    else return #[]
  | v =>
    if !v.isElement then throw s!"The provided object does not have accessible properties: {v.javaString}"
    let ps ← propsWithKeys v keys
    return ps.map fun p => t.ext (if values then propValueOf p else p)

partial def valueMapStep (c : CStep) (kind : String) (t : Traverser) : M Value := do
  let v := t.obj
  let mut tokens := false
  let mut keys : Array String := #[]
  for a in c.args do
    match ← argVal a with
    | .bool b => tokens := b
    | .str s => keys := keys.push s
    | .list xs => for x in xs do if let .str s := x then keys := keys.push s
    | _ => pure ()
  let mut tokenSel : Option String := if tokens then some "all" else none
  for w in c.mods.filter (·.name == "with") do
    match w.args[0]? with
    | some a => match ← argVal a with
      | .str "~tinkerpop.valueMap.tokens" | .token "WithOptions" "tokens" =>
        match w.args[1]? with
        | some x => match ← argVal x with
          | .token "WithOptions" "ids" => tokenSel := some "ids"
          | .token "WithOptions" "labels" => tokenSel := some "labels"
          | .token "WithOptions" "none" => tokenSel := none
          | .num (.int _ 0) => tokenSel := none
          | .num (.int _ 1) => tokenSel := some "ids"
          | .num (.int _ 2) => tokenSel := some "labels"
          | _ => tokenSel := some "all"
        | none => tokenSel := some "all"
      | _ => pure ()
    | none => pure ()
  if kind == "elementMap" then tokenSel := some "all"
  let ps ← propsWithKeys v keys
  let mut out : Array (Value × Value) := #[]
  if let some sel := tokenSel then
    if v matches .vprop .. then
      if sel == "all" || sel == "ids" then out := out.push (.token "T" "id", ← idOf v)
      if sel == "all" || sel == "labels" then out := out.push (.token "T" "key", .str (propKeyOf v))
      if sel == "all" then out := out.push (.token "T" "value", propValueOf v)
    else
      if sel == "all" || sel == "ids" then out := out.push (.token "T" "id", ← idOf v)
      if sel == "all" || sel == "labels" then out := out.push (.token "T" "label", .str (← labelOf v))
  if kind == "elementMap" then
    if let .edge id := v then
      let e ← edgeRec id
      let g ← graph
      let ov := g.vertices[e.outV]!
      let iv := g.vertices[e.inV]!
      out := out.push (.token "Direction" "IN", .map #[(.token "T" "id", iv.id), (.token "T" "label", .str iv.label)])
      out := out.push (.token "Direction" "OUT", .map #[(.token "T" "id", ov.id), (.token "T" "label", .str ov.label)])
  let isVertex := v matches .vertex _
  let byMod := c.bys[0]?
  for p in ps do
    let k := Value.str (propKeyOf p)
    let item := if kind == "propertyMap" then p else propValueOf p
    if kind == "elementMap" then
      out := Value.mapPut out k item
    else if isVertex then
      match Value.mapGet? out k with
      | some (.list xs) => out := Value.mapPut out k (.list (xs.push item))
      | _ => out := out.push (k, .list #[item])
    else
      out := out.push (k, item)
  -- by() modulates the property values (lists for vertices)
  if let some b := byMod then
    let mut out2 := #[]
    for (k, x) in out do
      if k matches .str _ then
        match ← proj b.args (t.ext x) with
        | some y => out2 := out2.push (k, y)
        | none => pure ()
      else out2 := out2.push (k, x)
    out := out2
  return .map out

-- ### Collections

partial def collOf (v : Value) (step : String) : M (Array Value) := do
  match v with
  | .list xs | .set xs => return xs
  | .path os => return os.map (·.1)
  | .null => throw s!"Incoming traverser for {step} step can't be null"
  | v => throw s!"{step} step can only take an array or an Iterable type for incoming traversers, encountered {v.javaString}"

/-- An argument that is a collection: a literal, a parameter, or a traversal's first result. -/
partial def collArg (a : Arg) (t : Traverser) (step : String) : M Value := do
  let v ← match a with
    | .trav steps => do
      match ← firstOf steps t with
      | some v => pure v
      | none => pure .null
    | a => argVal a
  match v with
  | .list _ | .set _ | .map _ => return v
  | .null => throw s!"{step} step argument can't be null"
  | v => throw s!"{step} step can only take an array or an Iterable type as an argument, encountered {v.javaString}"

partial def numericReduce (name : String) (vals : Array Value) : M (Option Value) := do
  let vals := vals.filter (!· matches .null)
  if vals.isEmpty then return none
  match name with
  | "sum" =>
    let mut acc := vals[0]!
    for v in vals.extract 1 vals.size do
      match acc, v with
      | .num _, .num _ => acc ← opApply "sum" acc v
      | _, _ => throw s!"sum() requires numbers, found {v.javaString}"
    if !(acc matches .num _) then throw s!"sum() requires numbers, found {acc.javaString}"
    return some acc
  | "min" | "max" =>
    let mut best := vals[0]!
    for v in vals.extract 1 vals.size do
      match best, v with
      | .num a, .num b =>
        if a.isNaN then best := v
        else if b.isNaN then pure ()
        else match a.compare b with
          | some .gt => if name == "min" then best := v
          | some .lt => if name == "max" then best := v
          | _ => pure ()
      | _, _ =>
        match Value.cmpC best v with
        | some o => if (name == "min" && o == .gt) || (name == "max" && o == .lt) then best := v
        | none => throw s!"{name}() cannot compare {best.javaString} and {v.javaString}"
    return some best
  | "mean" =>
    let mut acc : Value := .null
    for v in vals do
      match v with
      | .num _ => acc ← if acc matches .null then pure v else opApply "sum" acc v
      | _ => throw s!"mean() requires numbers, found {v.javaString}"
    match acc with
    | .num n =>
      let cnt : Num := .int .long vals.size
      match Num.div n cnt (forceFp := true) with
      | .ok r => return some (.num r)
      | .error e => throw e
    | _ => return none
  | _ => return none

partial def rangeOf (xs : Array α) (lo hi : Int) : Array α :=
  let lo := max lo 0
  let hi := if hi < 0 then xs.size else min hi.toNat xs.size
  if lo.toNat ≥ hi then #[] else xs.extract lo.toNat hi

partial def rangeLocal (v : Value) (lo hi : Int) (unwrap : Bool) : Value :=
  match v with
  | .list xs | .set xs =>
    let r := rangeOf xs lo hi
    if unwrap && hi - lo == 1 then (if r.size == 1 then r[0]! else .list r)
    else match v with | .set _ => .set r | _ => .list r
  | .map kvs => .map (rangeOf kvs lo hi)
  | .path os => .path (rangeOf os lo hi)
  | v => v

-- ### Ordering

/-- A comparator from a `by` modulator: projection arguments and direction. -/
partial def comparators (c : CStep) : M (Array (Array Arg × String)) := do
  let mut out := #[]
  for b in c.bys do
    let mut dir := "asc"
    let mut projArgs := b.args
    if let some last := b.args.back? then
      match last with
      | .enum ty n => match mkToken ty n with
        | .token "Order" d => dir := d; projArgs := b.args.pop
        | _ => pure ()
      | .var _ => match ← argVal last with
        | .token "Order" d => dir := d; projArgs := b.args.pop
        | _ => pure ()
      | _ => pure ()
    out := out.push (projArgs, dir)
  if out.isEmpty then out := #[(#[], "asc")]
  return out

partial def sortKeyed (items : Array (α × Array Value)) (dirs : Array String) : Array α :=
  let cmp := fun (a b : α × Array Value) => Id.run do
    for i in [0:dirs.size] do
      let o := Value.orderCmp (a.2[i]!) (b.2[i]!)
      let o := if dirs[i]! == "desc" then o.swap else o
      if o != .eq then return o == .lt
    return false
  (items.toList.mergeSort (fun a b => cmp a b || !cmp b a)).toArray.map (·.1)

partial def orderTraversers (c : CStep) (ts : Array Traverser) : M (Array Traverser) := do
  let cs ← comparators c
  let mut items := #[]
  for t in ts do
    let mut keys := #[]
    let mut ok := true
    for (a, _) in cs do
      match ← proj a t with
      | some k => keys := keys.push k
      | none => ok := false
    if ok then items := items.push (t, keys)
  if cs.any (·.2 == "shuffle") then return items.map (·.1)
  return sortKeyed items (cs.map (·.2))

partial def orderLocal (c : CStep) (t : Traverser) : M Value := do
  let cs ← comparators c
  let sortVals (xs : Array Value) : M (Array Value) := do
    let mut items := #[]
    for x in xs do
      let mut keys := #[]
      for (a, _) in cs do
        match ← proj a (t.ext x) with
        | some k => keys := keys.push k
        | none => keys := keys.push .null
      items := items.push (x, keys)
    return sortKeyed items (cs.map (·.2))
  match t.obj with
  | .list xs => return .list (← sortVals xs)
  | .set xs => return .list (← sortVals xs)
  | .map kvs =>
    let sorted ← sortVals (kvs.map fun (k, v) => .entry k v)
    return .map (sorted.filterMap fun | .entry k v => some (k, v) | _ => none)
  | v => return v

-- ### Grouping

partial def groupValue (valBy : Option Step) (members : Array Traverser) : M (Option Value) := do
  match valBy with
  | none => return some (.list (expand members))
  | some b =>
    match b.args[0]? with
    | some (Arg.trav steps) =>
      let res ← runMany steps members
      let last := (compile steps).back?.map (·.name)
      if last.any isReducer then return res[0]?.map (·.obj)
      return some (.list (expand res))
    | _ =>
      let mut out := #[]
      for m in members do
        if let some v ← proj b.args m then
          for _ in [0:m.bulk] do out := out.push v
      return some (.list out)

partial def groupMap (c : CStep) (ts : Array Traverser) : M Value := do
  let keyBy := c.bys[0]?
  let valBy := c.bys[1]?
  let mut groups : Array (Value × Array Traverser) := #[]
  for t in ts do
    let some k ← byProj keyBy t | continue
    match groups.findIdx? (fun (k', _) => Value.javaEq k k') with
    | some i => groups := groups.modify i fun (k, ms) => (k, ms.push t)
    | none => groups := groups.push (k, #[t])
  let mut out := #[]
  for (k, ms) in groups do
    if let some v ← groupValue valBy ms then out := out.push (k, v)
  return .map out

partial def groupCountMap (c : CStep) (ts : Array Traverser) : M Value := do
  let keyBy := c.bys[0]?
  let mut out : Array (Value × Value) := #[]
  for t in ts do
    let some k ← byProj keyBy t | continue
    match Value.mapGet? out k with
    | some (.num (.int _ n)) => out := Value.mapPut out k (.num (.int .long (n + Int.ofNat t.bulk)))
    | _ => out := out.push (k, .num (.int .long t.bulk))
  return .map out

/-- Merge a group computed in this pass into an existing side-effect map. -/
partial def mergeMaps (old new : Value) : M Value := do
  match old, new with
  | .map a, .map b =>
    let mut out := a
    for (k, v) in b do
      match Value.mapGet? out k, v with
      | some (.list xs), .list ys => out := Value.mapPut out k (.list (xs ++ ys))
      | some (.num x), .num y => out := Value.mapPut out k (← opApply "sum" (.num x) (.num y))
      | _, _ => out := Value.mapPut out k v
    return .map out
  | _, n => return n

-- ### Sack

partial def sackStep (c : CStep) (ts : Array Traverser) : M (Array Traverser) := do
  match c.args[0]? with
  | none => return ts.map fun t => t.ext (t.sack.getD .null)
  | some a =>
    let op ← match ← argVal a with
      | .token _ o => pure o
      | _ => throw "sack() requires an operator"
    ts.mapM fun t => do
      let some v ← byProj c.bys[0]? t | return t
      let cur := t.sack.getD .null
      return { t with sack := some (← opApply op cur v) }

-- ### where / match

/-- Substitute label references in a `where(P)` predicate by their values. -/
partial def bindPred (p : Pred) (look : String → M (Option Value)) : M (Option Pred) := do
  let one (v : Value) : M (Option Value) := match v with
    | .str s => look s
    | v => pure (some v)
  match p with
  | .cmp op v => return (← one v).map (.cmp op ·)
  | .within vs => do
    let mut out := #[]
    for v in vs do
      match ← one v with
      | some x => out := out.push x
      | none => return none
    return some (.within out)
  | .without vs => do
    let mut out := #[]
    for v in vs do
      match ← one v with
      | some x => out := out.push x
      | none => return none
    return some (.without out)
  | .and a b => match ← bindPred a look, ← bindPred b look with
    | some x, some y => return some (.and x y)
    | _, _ => return none
  | .or a b => match ← bindPred a look, ← bindPred b look with
    | some x, some y => return some (.or x y)
    | _, _ => return none
  | .not a => return (← bindPred a look).map .not
  | p => return some p

/-- `where(traversal)`: a leading `as(x)` starts from `x`, a trailing `as(y)` must equal `y`. -/
partial def whereTrav (steps : Array Step) (t : Traverser) : M Bool := do
  let mut steps := steps
  let mut start := t
  if let some (Step.mk "as" #[.lit (.str x)]) := steps[0]? then
    match ← scopeValue "last" t x with
    | some v => start := { t with obj := v }
    | none => return false
    steps := steps.extract 1 steps.size
  let mut endLabel : Option String := none
  if steps.size ≥ 1 then
    if let some (Step.mk "as" #[.lit (.str y)]) := steps.back? then
      endLabel := some y
      steps := steps.pop
  let res ← run steps start
  match endLabel with
  | none => return !res.isEmpty
  | some y =>
    match ← scopeValue "last" t y with
    | some v => return res.any (Value.eqC ·.obj v)
    | none => return false

partial def whereStep (c : CStep) (t : Traverser) : M Bool := do
  let look (by_ : Option Step) (k : String) : M (Option Value) := do
    match ← scopeValue "last" t k with
    | some v => byProj by_ (t.ext v)
    | none => return none
  match c.args with
  | #[.trav steps] =>
    if let some p ← argPred? (.trav steps) then
      let some lhs ← byProj (byAt c 0) t | return false
      let some p ← bindPred p (look (byAt c 1)) | return false
      return p.holds lhs
    whereTrav steps t
  | #[a] =>
    let some p ← argPred? a | return false
    let some lhs ← byProj (byAt c 0) t | return false
    let some p ← bindPred p (look (byAt c 1)) | return false
    return p.holds lhs
  | #[k, a] =>
    let some p ← argPred? a | return false
    let some lhs ← look (byAt c 0) (← argStr k) | return false
    let some p ← bindPred p (look (byAt c 1)) | return false
    return p.holds lhs
  | _ => throw "unsupported where() form"

/-- `match()`: extend label bindings pattern by pattern. -/
partial def matchStep (c : CStep) (t : Traverser) : M (Array Traverser) := do
  let pats := c.args.filterMap travOf?
  -- each binding: the traverser carrying labelled path entries
  let startLabel (p : Array Step) : Option String :=
    match p[0]? with
    | some (Step.mk "as" #[.lit (.str x)]) => some x
    | some (Step.mk n #[.trav inner]) => if n == "not" || n == "where" then
        match inner[0]? with
        | some (Step.mk "as" #[.lit (.str x)]) => some x
        | _ => none
      else none
    | _ => none
  let bound (b : Traverser) (x : String) : Bool := (popGet "last" b x).isSome
  -- the first pattern's start label binds to the incoming object
  let mut cur : Array Traverser := #[t]
  if let some p0 := pats[0]? then
    if let some x := startLabel p0 then
      if !bound t x then cur := #[t.addLabels #[x]]
  let mut remaining := pats
  let mut guard := 0
  while !remaining.isEmpty && guard < 100 do
    guard := guard + 1
    -- pick the first pattern whose start label is bound (in all current bindings)
    let idx := remaining.findIdx? fun p => match startLabel p with
      | some x => cur.all (bound · x)
      | none => true
    let some i := idx | throw "match() patterns are not connected"
    let p := remaining[i]!
    remaining := remaining.eraseIdx! i
    let mut next := #[]
    for b in cur do
      match p[0]? with
      | some (Step.mk n #[.trav inner]) =>
        if n == "not" || n == "where" then
          let ok ← whereTrav inner b
          if (n == "where" && ok) || (n == "not" && !ok) then next := next.push b
          continue
        else pure ()
      | _ => pure ()
      let some x := startLabel p | continue
      let some sv := popGet "last" b x | continue
      let body := p.extract 1 p.size
      let (body, endLabel) := match body.back? with
        | some (Step.mk "as" #[.lit (.str y)]) => (body.pop, some y)
        | _ => (body, none)
      let res ← run body { b with obj := sv }
      match endLabel with
      | none => if !res.isEmpty then next := next.push b
      | some y =>
        match popGet "last" b y with
        | some yv => if res.any (Value.eqC ·.obj yv) then next := next.push b
        | none =>
          for r in res do
            next := next.push ({ b with path := b.path.push (r.obj, #[y]) })
    cur := next
  -- output: the bindings as a map
  return cur.map fun b =>
    let labels := b.path.foldl (fun acc (_, ls) => ls.foldl (fun a l => if a.contains l then a else a.push l) acc) #[]
    let m := labels.filterMap fun l => (popGet "last" b l).map (.str l, ·)
    { b with obj := .map m }

-- ### repeat

partial def topLoops (t : Traverser) : Nat := (t.loops.head?.map (·.2)).getD 0

partial def repeatStep (c : CStep) (ts : Array Traverser) : M (Array Traverser) := do
  let (name, bodyArg) := match c.args with
    | #[.lit (.str n), b] => (n, b)
    | #[b] => ("", b)
    | _ => ("", .trav #[])
  let some body := travOf? bodyArg | throw "The repeat()-traversal was not defined"
  let body := compile body
  let untilPre := c.pre.find? fun s => s.name == "until" || s.name == "times"
  let untilPost := c.mods.find? fun s => s.name == "until" || s.name == "times"
  let emitPre := c.pre.find? (·.name == "emit")
  let emitPost := c.mods.find? (·.name == "emit")
  let untilFirst := untilPre.isSome
  let emitFirst := emitPre.isSome
  let untilMod := untilPre <|> untilPost
  let emitMod := emitPre <|> emitPost
  let untilTest (t : Traverser) : M Bool := do
    match untilMod with
    | some (Step.mk "times" #[n]) => return topLoops t ≥ (← argNat n).toNat
    | some (Step.mk "until" #[a]) => testArg a t
    | _ => return false
  let emitTest (t : Traverser) : M Bool := do
    match emitMod with
    | some (Step.mk "emit" #[]) => return true
    | some (Step.mk "emit" #[a]) => testArg a t
    | _ => return false
  let pop (t : Traverser) : Traverser := { t with loops := t.loops.drop 1 }
  let mut out : Array Traverser := #[]
  -- RepeatStep: checks before entering the body
  let enter (frontier : Array Traverser) (out : Array Traverser) : M (Array Traverser × Array Traverser) := do
    let mut go := #[]
    let mut out := out
    for t in frontier do
      if untilFirst && (← untilTest t) then
        out := out.push (pop t)
        continue
      go := go.push t
      if emitFirst && (← emitTest t) then out := out.push (pop t)
    return (go, out)
  let init := ts.map fun t => { t with loops := (name, 0) :: t.loops }
  let (f0, o0) ← enter init out
  let mut frontier := f0
  out := o0
  let mut iter := 0
  while !frontier.isEmpty do
    iter := iter + 1
    if iter > 10000 then throw "repeat() did not terminate"
    let res ← runSteps body frontier false
    let res := res.map fun t => { t with loops := match t.loops with
      | (n, k) :: rest => (n, k + 1) :: rest
      | [] => [] }
    let mut next := #[]
    for t in res do
      if !untilFirst && (← untilTest t) then
        out := out.push (pop t)
        continue
      next := next.push t
      if !emitFirst && (← emitTest t) then out := out.push (pop t)
    if untilFirst || emitFirst then
      let (f, o) ← enter next out
      frontier := f
      out := o
    else frontier := next
  return out

-- ### choose / branch

partial def optionKey (a : Arg) : M Value := do
  match ← argPred? a with
  | some p => return .pred p
  | none => argVal a

partial def branchOn (c : CStep) (t : Traverser) (keyOf : Traverser → M (Option Value)) (any : Bool) :
    M (Array Traverser) := do
  let opts ← c.mods.filter (·.name == "option") |>.mapM fun o => do
    return (← optionKey o.args[0]!, o.args[1]?)
  let key ← keyOf t
  let matches_ := opts.filter fun (k, _) => match k, key with
    | .token "Pick" "any", _ => true
    | .token "Pick" "none", _ => false
    | .pred p, some v => p.holds v
    | k, some v => Value.eqC k v
    | _, none => false
  let chosen := if matches_.isEmpty then opts.filter fun (k, _) => k matches .token "Pick" "none" else matches_
  let chosen := if any then chosen else chosen.extract 0 1
  if chosen.isEmpty then return #[]
  concatMapM chosen fun (_, b) => match b with
    | some (Arg.trav steps) => run steps t
    | some a => do return #[t.ext (← argVal a)]
    | none => return #[t]

-- ### math

partial def mathEval (expr : String) (c : CStep) (t : Traverser) : M Value := do
  -- tokenize
  let cs := expr.toList.toArray
  let mut toks : Array String := #[]
  let mut i := 0
  while i < cs.size do
    let ch := cs[i]!
    if ch.isWhitespace then i := i + 1
    else if ch.isDigit || ch == '.' then
      let st := i
      while i < cs.size && (cs[i]!.isDigit || cs[i]! == '.') do i := i + 1
      if i < cs.size && (cs[i]! == 'e' || cs[i]! == 'E') then
        i := i + 1
        if i < cs.size && (cs[i]! == '-' || cs[i]! == '+') then i := i + 1
        while i < cs.size && cs[i]!.isDigit do i := i + 1
      toks := toks.push (String.mk (cs.extract st i).toList)
    else if ch.isAlpha || ch == '_' then
      let st := i
      while i < cs.size && (cs[i]!.isAlphanum || cs[i]! == '_') do i := i + 1
      toks := toks.push (String.mk (cs.extract st i).toList)
    else
      toks := toks.push (String.singleton ch)
      i := i + 1
  let funcs := ["abs", "acos", "asin", "atan", "cbrt", "ceil", "cos", "cosh", "exp", "floor", "log",
                "log10", "log2", "sin", "sinh", "sqrt", "tan", "tanh", "signum"]
  -- variables in order of first appearance
  let mut vars : Array String := #[]
  for (tk, j) in toks.zipIdx do
    if (tk.front.isAlpha || tk.front == '_') && !(funcs.contains tk && toks[j+1]? == some "(") &&
        !["pi", "e", "π"].contains tk && !vars.contains tk then
      vars := vars.push tk
  let mut env : Array (String × Float) := #[]
  for (v, j) in vars.zipIdx do
    let raw ← if v == "_" then pure (some t.obj) else scopeValue "last" t v
    let some raw := raw | throw s!"math() variable {v} is not bound"
    let some x ← byProj (byAt c j) (t.ext raw) | throw s!"math() by-modulator for {v} is not productive"
    match x with
    | .num n => env := env.push (v, n.toFloat)
    | x => throw s!"math() requires numbers, found {x.javaString}"
  match MathExpr.parseExpr toks env 0 1000 with
  | .ok (r, k) =>
    if k != toks.size then throw "math() unexpected trailing input"
    return .num (.double r)
  | .error e => throw e

-- ### Strings

partial def javaTrim (s : String) (left right : Bool) : String :=
  let cs := s.toList
  let ws := fun (c : Char) => c.toNat ≤ 32
  let cs := if left then cs.dropWhile ws else cs
  let cs := if right then (cs.reverse.dropWhile ws).reverse else cs
  String.mk cs

partial def strMap (local_ : Bool) (t : Traverser) (f : Value → M Value) : M Value := do
  if local_ then
    match t.obj with
    | .list xs | .set xs => return .list (← xs.mapM f)
    | v => f v
  else f t.obj

partial def stringStep (name : String) (args : Array Arg) (v : Value) : M Value := do
  match v with
  | .null => return .null
  | .str s =>
    match name with
    | "toUpper" => return .str s.toUpper
    | "toLower" => return .str s.toLower
    | "length" => return .num (.int .int s.length)
    | "trim" => return .str (javaTrim s true true)
    | "lTrim" => return .str (javaTrim s true false)
    | "rTrim" => return .str (javaTrim s false true)
    | "reverse" => return .str (String.mk s.toList.reverse)
    | "replace" =>
      let a ← argVal args[0]!
      let b ← argVal args[1]!
      match a, b with
      | .str a, .str b => return .str (if a.isEmpty then s else s.replace a b)
      | _, _ => return .str s
    | "split" =>
      match ← argVal args[0]! with
      | .str sep =>
        if sep.isEmpty then return .list (s.toList.toArray.map (.str ∘ String.singleton))
        return .list ((s.splitOn sep).toArray.map .str)
      | .null => return .list (((s.splitOn " ").filter (· != "")).toArray.map .str)
      | _ => throw "split() requires a string separator"
    | "substring" =>
      let n := s.length
      let norm := fun (i : Int) => if i < 0 then max 0 (Int.ofNat n + i) else min i (Int.ofNat n)
      let st := norm (← argNat args[0]!)
      let en ← match args[1]? with
        | some a => do pure (norm (← argNat a))
        | none => pure (Int.ofNat n)
      if en ≤ st then return .str ""
      return .str (String.mk ((s.toList.drop st.toNat).take (en - st).toNat))
    | _ => throw s!"unknown string step {name}"
  | v => throw s!"The {name}() step can only take string as argument, encountered {v.javaString}"

partial def formatStep (fmt : String) (c : CStep) (t : Traverser) : M (Option Value) := do
  let cs := fmt.toList.toArray
  let mut out := ""
  let mut i := 0
  let mut byIdx := 0
  while i < cs.size do
    if cs[i]! == '%' && cs[i+1]? == some '{' then
      let st := i + 2
      let mut j := st
      while j < cs.size && cs[j]! != '}' do j := j + 1
      let name := String.mk (cs.extract st j).toList
      let raw ← if name == "_" then pure (some t.obj) else do
        match t.obj with
        | .vertex _ | .edge _ | .vprop .. =>
          match ← keyProj name t.obj with
          | some v => pure (some v)
          | none => scopeValue "last" t name
        | .map kvs => match Value.mapGet? kvs (.str name) with
          | some v => pure (some v)
          | none => scopeValue "last" t name
        | _ => scopeValue "last" t name
      let some raw := raw | return none
      let v ← if name == "_" then do
          let r ← byProj (byAt c byIdx) (t.ext raw)
          byIdx := byIdx + 1
          pure r
        else pure (some raw)
      let some v := v | return none
      out := out ++ v.javaString
      i := j + 1
    else
      out := out.push cs[i]!
      i := i + 1
  return some (.str out)

-- ### Writes (setup mode only)

partial def requireWritable (step : String) : M Unit := do
  unless (← get).writable do
    throw s!"The provided traversal has a mutating step ({step}) and thus is not read only"

partial def endpoint (a : Arg) (t : Traverser) : M Value := do
  match a with
  | .trav steps => match ← firstOf steps t with
    | some v => return v
    | none => throw "The traversal for the edge endpoint produced no vertex"
  | a => match ← argVal a with
    | .str l => match popGet "last" t l with
      | some v => return v
      | none => throw s!"No step label {l} for the edge endpoint"
    | v@(.vertex _) => return v
    | v => return .vertex v

partial def propertyStep (c : CStep) (t : Traverser) : M Unit := do
  requireWritable "property"
  let mut args := c.args
  let mut card := "default"
  if let some a := args[0]? then
    match a with
    | .enum ty n => if mkToken ty n matches .token "Cardinality" _ then
        card := n; args := args.extract 1 args.size
    | _ => pure ()
  let k ← argVal args[0]!
  let v ← match args[1]? with
    | some (Arg.trav steps) => do pure ((← firstOf steps t).getD .null)
    | some a => argVal a
    | none => pure .null
  let mut metas : Array (String × Value) := #[]
  let mut j := 2
  while j + 1 < args.size do
    metas := metas.push (← argStr args[j]!, ← argVal args[j+1]!)
    j := j + 2
  match t.obj, k with
  | .vertex _, .token "T" "id" => throw "Property key can not be a hidden key: ~id"
  | .vertex _, .str key =>
    let vi ← vertexIdxOf t.obj
    let g ← graph
    let (id, g) := g.freshId
    let p : VProp := { id, key, value := v, meta := metas }
    let g := if card == "list" then g.addVProp vi p
      else if card == "set" && ((g.vertices[vi]!).props.any fun q => q.key == key && Value.javaEq q.value v) then g
      else if card == "set" then g.addVProp vi p
      else g.setVProp vi p
    modify fun s => { s with graph := g }
  | .edge _, .str key =>
    let ei ← edgeIdxOf t.obj
    modify fun s => { s with graph := s.graph.setEdgeProp ei key v }
  | _, _ => throw s!"property() cannot be applied to {t.obj.javaString}"

-- ### The step table

partial def applyStep (c : CStep) (ts : Array Traverser) (start : Bool) : M (Array Traverser) := do
  let perT (f : Traverser → M (Array Traverser)) : M (Array Traverser) := concatMapM ts f
  let mapT (f : Traverser → M Value) : M (Array Traverser) := ts.mapM fun t => do return t.ext (← f t)
  let filterT (f : Traverser → M Bool) : M (Array Traverser) := ts.filterM f
  let (isLocal, sargs) := scopeArgs c.args
  match c.name with
  | "identity" | "barrier" | "as" => return ts
  | "V" | "E" =>
    let els ← elementsById (c.name == "V") c.args
    if start then spawn els
    else perT fun t => return els.map t.ext
  | "inject" =>
    let vals ← c.args.mapM argVal
    let vals := if c.args.isEmpty then #[] else vals
    let fresh ← spawn vals
    return fresh ++ ts
  | "union" =>
    if start then
      concatMapM c.args fun a => match a with
        | .trav steps => runSteps (compile steps) #[] true
        | _ => return #[]
    else perT fun t => concatMapM c.args fun a => match a with
      | .trav steps => run steps t
      | _ => return #[]
  | "out" | "in" | "both" | "outE" | "inE" | "bothE" =>
    let labels ← edgeLabels c.args
    let dir := if c.name.startsWith "out" then "OUT" else if c.name.startsWith "in" then "IN" else "BOTH"
    let edges := c.name.endsWith "E"
    perT fun t => do return (← adjacent t.obj dir labels edges).map t.ext
  | "outV" | "inV" | "bothV" | "otherV" =>
    perT fun t => do
      let e ← edgeRec (← idOf t.obj)
      let g ← graph
      let ov := Value.vertex (g.vertices[e.outV]!).id
      let iv := Value.vertex (g.vertices[e.inV]!).id
      let vs := match c.name with
        | "outV" => #[ov]
        | "inV" => #[iv]
        | "bothV" => #[ov, iv]
        | _ =>
          let prev := if t.path.size ≥ 2 then some (t.path[t.path.size - 2]!).1 else none
          match prev with
          | some p => if Value.javaEq p ov then #[iv] else #[ov]
          | none => #[iv]
      let mut out := #[]
      for v in vs do
        if ← vertexVisible (← vertexIdxOf v) then out := out.push (t.ext v)
      return out
  | "has" => filterT (hasStep c.args)
  | "hasNot" => filterT fun t => do return !(← hasStep #[c.args[0]!] t)
  | "hasLabel" => filterT fun t => do
      if !(t.obj.isElement || t.obj matches .prop ..) then return false
      matchAny c.args (.str (← labelOf t.obj))
  | "hasId" => filterT fun t => do
      if !t.obj.isElement then return false
      matchAny c.args (← idOf t.obj)
  | "hasKey" => filterT fun t => do
      match t.obj with
      | .vprop _ k _ _ | .prop k _ _ => matchAny c.args (.str k)
      | _ => return false
  | "hasValue" => filterT fun t => do
      match t.obj with
      | .vprop _ _ x _ | .prop _ x _ => matchAny c.args x
      | _ => return false
  | "is" => filterT fun t => do
      match ← argPred? c.args[0]! with
      | some p => return p.holds t.obj
      | none => return Value.eqC t.obj (← argVal c.args[0]!)
  | "values" => perT (propsStep true c.args)
  | "properties" => perT (propsStep false c.args)
  | "valueMap" => mapT (valueMapStep c "valueMap")
  | "propertyMap" => mapT (valueMapStep c "propertyMap")
  | "elementMap" => mapT (valueMapStep c "elementMap")
  | "key" => mapT fun t => tokenValue "key" t.obj
  | "value" => mapT fun t => tokenValue "value" t.obj
  | "id" => mapT fun t => idOf t.obj
  | "label" => mapT fun t => do return .str (← labelOf t.obj)
  | "element" => mapT fun t => do
      match t.obj with
      | .vprop _ _ _ o | .prop _ _ o => return o
      | _ => throw "element() requires a property"
  | "constant" => mapT fun _ => argVal c.args[0]!
  | "loops" => mapT fun t => do
      match c.args[0]? with
      | some a =>
        let n ← argStr a
        return .num (.int .int ((t.loops.find? (·.1 == n)).map (·.2) |>.getD 0))
      | none => return .num (.int .int (topLoops t))
  | "path" => perT fun t => do
      let mut os := t.path
      if let some f := c.mod? "from" then
        let l ← argStr f.args[0]!
        match os.findIdx? (·.2.contains l) with
        | some i => os := os.extract i os.size
        | none => return #[]
      if let some f := c.mod? "to" then
        let l ← argStr f.args[0]!
        match os.findIdx? (·.2.contains l) with
        | some i => os := os.extract 0 (i + 1)
        | none => return #[]
      let mut out := #[]
      for (o, j) in os.zipIdx do
        match ← byProj (byAt c j) (t.ext o.1) with
        | some v => out := out.push (v, o.2)
        | none => return #[]
      return #[t.ext (.path out)]
  | "simplePath" | "cyclicPath" => filterT fun t => do
      let mut os := t.path
      if let some f := c.mod? "from" then
        let l ← argStr f.args[0]!
        if let some i := os.findIdx? (·.2.contains l) then os := os.extract i os.size
      if let some f := c.mod? "to" then
        let l ← argStr f.args[0]!
        if let some i := os.findIdx? (·.2.contains l) then os := os.extract 0 (i + 1)
      let mut vals := #[]
      for (o, j) in os.zipIdx do
        match ← byProj (byAt c j) (t.ext o.1) with
        | some v => vals := vals.push v
        | none => pure ()
      let simple := (vals.zipIdx).all fun (v, j) => !(vals.extract 0 j).any (Value.javaEq v)
      return if c.name == "simplePath" then simple else !simple
  | "select" =>
    -- select(Column), select(traversal), select(pop?, keys..)
    match c.args with
    | #[.enum ty n] =>
      match mkToken ty n with
      | .token "Column" col => perT fun t => return ((columnOf col t.obj).map t.ext).toArray
      | _ => throw "unsupported select()"
    | #[.trav steps] => perT fun t => do
        let some k ← firstOf steps t | return #[]
        let some v ← scopeValue "last" t (match k with | .str s => s | v => v.javaString) | return #[]
        match ← byProj (byAt c 0) (t.ext v) with
        | some x => return #[t.ext x]
        | none => return #[]
    | _ =>
      let (pop, keyArgs) := match c.args[0]? with
        | some (Arg.enum ty n) => match mkToken ty n with
          | .token "Pop" p => (p, c.args.extract 1 c.args.size)
          | _ => ("last", c.args)
        | _ => ("last", c.args)
      let keys ← keyArgs.mapM argStr
      perT fun t => do
        if keys.size == 1 then
          let some v ← scopeValue pop t keys[0]! | return #[]
          match ← byProj (byAt c 0) (t.ext v) with
          | some x => return #[t.ext x]
          | none => return #[]
        let mut m := #[]
        for (k, j) in keys.zipIdx do
          let some v ← scopeValue pop t k | return #[]
          let some x ← byProj (byAt c j) (t.ext v) | return #[]
          m := m.push (Value.str k, x)
        return #[t.ext (.map m)]
  | "where" => filterT (whereStep c)
  | "and" => filterT fun t => c.args.allM fun a => testArg a t
  | "or" => filterT fun t => c.args.anyM fun a => testArg a t
  | "not" => filterT fun t => do return !(← testArg c.args[0]! t)
  | "filter" => filterT fun t => testArg c.args[0]! t
  | "map" => perT fun t => do
      match ← firstOf ((travOf? c.args[0]!).getD #[]) t with
      | some v => return #[t.ext v]
      | none => return #[]
  | "flatMap" => perT fun t => do
      let res ← run ((travOf? c.args[0]!).getD #[]) t
      return res
  | "local" => perT fun t => run ((travOf? c.args[0]!).getD #[]) t
  | "sideEffect" => perT fun t => do
      let _ ← run ((travOf? c.args[0]!).getD #[]) t
      return #[t]
  | "coalesce" => perT fun t => do
      for a in c.args do
        if let .trav steps := a then
          let r ← run steps t
          if !r.isEmpty then return r
      return #[]
  | "optional" => perT fun t => do
      let r ← run ((travOf? c.args[0]!).getD #[]) t
      return if r.isEmpty then #[t] else r
  | "choose" =>
    perT fun t => do
      if c.args.size ≥ 2 then
        let cond ← testArg c.args[0]! t
        let branch := if cond then c.args[1]? else c.args[2]?
        match branch with
        | some (Arg.trav steps) => run steps t
        | some a => return #[t.ext (← argVal a)]
        | none => return #[t]
      else
        let keyOf (t : Traverser) : M (Option Value) := match c.args[0]! with
          | .trav steps => firstOf steps t
          | a => proj #[a] t
        let hasNone := c.mods.any fun o => o.name == "option" && (o.args[0]? matches some (Arg.enum _ "none"))
        let r ← branchOn c t keyOf false
        let matched := !r.isEmpty || (← do
          let key ← keyOf t
          let opts ← c.mods.filter (·.name == "option") |>.mapM fun o => optionKey o.args[0]!
          pure (opts.any fun k => match k, key with
            | .pred p, some v => p.holds v
            | .token "Pick" _, _ => false
            | k, some v => Value.eqC k v
            | _, _ => false))
        if !matched && !hasNone then return #[t]
        return r
  | "branch" => perT fun t => do
      let keyOf (t : Traverser) : M (Option Value) := match c.args[0]! with
        | .trav steps => firstOf steps t
        | a => proj #[a] t
      branchOn c t keyOf true
  | "repeat" => repeatStep c ts
  | "dedup" =>
    if isLocal then
      mapT fun t => do
        match t.obj with
        | .list xs => return .list (xs.foldl Value.setInsert #[])
        | .set xs => return .set xs
        | v => return v
    else
      let labels := labelArgs sargs
      let mut seen : Array Value := #[]
      let mut out := #[]
      for t in ts do
        let key ← if !labels.isEmpty then do
            let vs ← labels.mapM fun l => do
              match popGet "last" t l with
              | some v => byProj (byAt c 0) (t.ext v)
              | none => pure none
            if vs.any Option.isNone then pure none else pure (some (Value.list (vs.filterMap id)))
          else byProj (byAt c 0) t
        let some key := key | continue
        if seen.any (Value.javaEq key) then continue
        seen := seen.push key
        out := out.push { t with bulk := 1 }
      return out
  | "range" | "limit" | "skip" | "tail" =>
    let nums ← sargs.mapM argNat
    let (lo, hi, isTail) : Int × Int × Bool := match c.name, nums with
      | "range", #[a, b] => (a, b, false)
      | "limit", #[n] => (0, n, false)
      | "skip", #[n] => (n, -1, false)
      | "tail", #[n] => (n, 0, true)
      | "tail", #[] => (1, 0, true)
      | _, _ => (0, -1, false)
    if isLocal then
      mapT fun t => do
        if isTail then
          match t.obj with
          | .list xs | .set xs => return rangeLocal t.obj (Int.ofNat xs.size - lo) (Int.ofNat xs.size) true
          | .map kvs => return rangeLocal t.obj (Int.ofNat kvs.size - lo) (Int.ofNat kvs.size) true
          | v => return v
        return rangeLocal t.obj lo hi (c.name != "skip")
    else
      -- expand bulks so ranges count traversers
      let flat := ts.foldl (fun acc t => acc ++ (Array.replicate t.bulk { t with bulk := 1 })) #[]
      if isTail then
        let n := flat.size
        return flat.extract (n - min lo.toNat n) n
      return rangeOf flat lo hi
  | "order" =>
    if isLocal then mapT (orderLocal c)
    else orderTraversers c ts
  | "count" =>
    if isLocal then
      mapT fun t => do
        match t.obj with
        | .list xs | .set xs => return .num (.int .long xs.size)
        | .map kvs => return .num (.int .long kvs.size)
        | .path os => return .num (.int .long os.size)
        | _ => return .num (.int .long 1)
    else
      let n := ts.foldl (fun a t => a + t.bulk) (0 : Nat)
      return #[Traverser.fresh (.num (.int .long n))]
  | "sum" | "min" | "max" | "mean" =>
    if isLocal then
      perT fun t => do
        let xs := match t.obj with
          | .list xs | .set xs => xs
          | v => #[v]
        match ← numericReduce c.name xs with
        | some v => return #[t.ext v]
        | none => return #[t.ext .null]
    else
      match ← numericReduce c.name (expand ts) with
      | some v => return #[Traverser.fresh v]
      | none => return #[]
  | "fold" =>
    match c.args with
    | #[seed, op] =>
      let mut acc ← argVal seed
      let o ← match ← argVal op with
        | .token _ o => pure o
        | _ => throw "fold() requires an operator"
      for v in expand ts do acc ← opApply o acc v
      return #[Traverser.fresh acc]
    | _ => return #[Traverser.fresh (.list (expand ts))]
  | "unfold" => perT fun t => do
      match t.obj with
      | .list xs | .set xs => return xs.map t.ext
      | .map kvs => return kvs.map fun (k, v) => t.ext (.entry k v)
      | .path os => return os.map (t.ext ·.1)
      | v => return #[t.ext v]
  | "group" =>
    match sargs[0]? with
    | some k =>
      let key ← argStr k
      let m ← groupMap c ts
      let old ← sideEffect? key
      setSideEffect key (← mergeMaps (old.getD (.map #[])) m)
      return ts
    | none => return #[Traverser.fresh (← groupMap c ts)]
  | "groupCount" =>
    match sargs[0]? with
    | some k =>
      let key ← argStr k
      let m ← groupCountMap c ts
      let old ← sideEffect? key
      setSideEffect key (← mergeMaps (old.getD (.map #[])) m)
      return ts
    | none => return #[Traverser.fresh (← groupCountMap c ts)]
  | "aggregate" | "store" =>
    let key ← argStr sargs[0]!
    let op := (← get).seOps.find? (·.1 == key) |>.map (·.2)
    for t in ts do
      let some v ← byProj c.bys[0]? t | continue
      for _ in [0:t.bulk] do
        let cur := (← sideEffect? key).getD (.list #[])
        match op with
        | some o => setSideEffect key (← opApply o cur v)
        | none => match cur with
          | .list xs =>
            -- BulkSet: equal elements are kept together
            match xs.findIdx? (Value.javaEq v) with
            | some i =>
              let j := (xs.extract i xs.size).findIdx? (!Value.javaEq v ·) |>.map (· + i) |>.getD xs.size
              setSideEffect key (.list (xs.insertIdx! j v))
            | none => setSideEffect key (.list (xs.push v))
          | .set xs => setSideEffect key (.set (Value.setInsert xs v))
          | other => setSideEffect key (← opApply "addAll" other (.list #[v]))
    return ts
  | "cap" =>
    let keys ← c.args.mapM argStr
    if keys.size == 1 then
      return #[Traverser.fresh ((← sideEffect? keys[0]!).getD .null)]
    let mut m := #[]
    for k in keys do m := m.push (.str k, (← sideEffect? k).getD .null)
    return #[Traverser.fresh (.map m)]
  | "project" =>
    let keys ← c.args.mapM argStr
    perT fun t => do
      let mut m := #[]
      for (k, j) in keys.zipIdx do
        match ← byProj (byAt c j) t with
        | some v => m := m.push (Value.str k, v)
        | none => pure ()
      return #[t.ext (.map m)]
  | "math" =>
    let e ← argStr c.args[0]!
    mapT (mathEval e c)
  | "sack" => sackStep c ts
  | "index" =>
    let asMap ← c.mods.anyM fun w => do
      match w.args[1]? with
      | some a => return ((← argVal a) matches .token "WithOptions" "map")
      | none => return false
    mapT fun t => do
      let xs := match t.obj with
        | .list xs | .set xs => xs
        | .map kvs => kvs.map fun (k, v) => .entry k v
        | v => #[v]
      if asMap then return .map (xs.zipIdx.map fun (x, i) => (.num (.int .int i), x))
      return .list (xs.zipIdx.map fun (x, i) => .list #[x, .num (.int .int i)])
  | "coin" =>
    let p ← argVal c.args[0]!
    let pr := match p with | .num n => n.toFloat | _ => 0.0
    if pr ≥ 1.0 then return ts
    if pr ≤ 0.0 then return #[]
    -- deterministic pseudo-random choice
    let mut out := #[]
    let mut s := (← get).seed.getD 42
    for t in ts do
      s := (s * 1103515245 + 12345) % 2147483648
      if (Float.ofNat s) / 2147483648.0 < pr then out := out.push t
    return out
  | "sample" =>
    let n ← argNat sargs[0]!
    if isLocal then
      return ← mapT fun t => do
        match t.obj with
        | .list xs => return .list (xs.extract 0 n.toNat)
        | v => return v
    return ts.extract 0 n.toNat
  | "fail" =>
    let msg ← match c.args[0]? with
      | some a => argStr a
      | none => pure "fail() step triggered"
    if ts.isEmpty then return ts
    throw msg
  | "match" => perT (matchStep c)
  -- strings
  | "toUpper" | "toLower" | "length" | "trim" | "lTrim" | "rTrim" | "replace" | "split" | "substring" =>
    mapT fun t => strMap isLocal t (stringStep c.name sargs)
  | "reverse" => mapT fun t => do
      match t.obj with
      | .list xs => return .list xs.reverse
      | .set xs => return .list xs.reverse
      | .str s => return .str (String.mk s.toList.reverse)
      | .null => return .null
      | v => return v
  | "asString" => mapT fun t => strMap isLocal t fun v => do
      match v with
      | .null => throw "The asString() step cannot be applied to null"
      | v => return .str v.javaString
  | "concat" => perT fun t => do
      let base ← match t.obj with
        | .str s => pure s
        | .null => pure ""
        | v => throw s!"The concat() step can only take string as argument, encountered {v.javaString}"
      let mut out := base
      for a in c.args do
        match a with
        | .trav steps =>
          match ← firstOf steps t with
          | some (.str s) => out := out ++ s
          | some .null | none => pure ()
          | some v => out := out ++ v.javaString
        | a => match ← argVal a with
          | .str s => out := out ++ s
          | .null => pure ()
          | .list xs => for x in xs do if let .str s := x then out := out ++ s
          | v => out := out ++ v.javaString
      if t.obj matches .null && c.args.isEmpty then return #[t.ext .null]
      return #[t.ext (.str out)]
  | "format" =>
    let f ← argStr c.args[0]!
    perT fun t => do
      match ← formatStep f c t with
      | some v => return #[t.ext v]
      | none => return #[]
  -- list functions
  | "combine" | "difference" | "disjunct" | "intersect" | "merge" | "product" =>
    perT fun t => do
      let arg ← collArg c.args[0]! t c.name
      match t.obj, arg with
      | .map a, .map b =>
        if c.name != "merge" then throw s!"{c.name} step can only take an array or an Iterable type"
        return #[t.ext (.map (b.foldl (fun m (k, v) => Value.mapPut m k v) a))]
      | _, _ =>
        let xs ← collOf t.obj c.name
        let ys ← collOf arg c.name
        let r : Value := match c.name with
          | "combine" => .list (xs ++ ys)
          | "difference" => .set ((xs.filter fun x => !ys.any (Value.javaEq x)).foldl Value.setInsert #[])
          | "disjunct" => .set (((xs.filter fun x => !ys.any (Value.javaEq x)) ++
                                  (ys.filter fun y => !xs.any (Value.javaEq y))).foldl Value.setInsert #[])
          | "intersect" => .set ((xs.filter fun x => ys.any (Value.javaEq x)).foldl Value.setInsert #[])
          | "merge" => .set ((xs ++ ys).foldl Value.setInsert #[])
          | _ => .list (xs.foldl (fun acc x => acc ++ ys.map fun y => .list #[x, y]) #[])
        return #[t.ext r]
  | "conjoin" =>
    let sep ← argStr c.args[0]!
    perT fun t => do
      let xs ← collOf t.obj "conjoin"
      let parts := xs.filter (!· matches .null) |>.map Value.javaString
      if parts.isEmpty then return #[t.ext .null]
      return #[t.ext (.str (sep.intercalate parts.toList))]
  | "all" | "any" | "none" =>
    if c.args.isEmpty then return #[]
    let some p ← argPred? c.args[0]! | throw s!"{c.name}() requires a predicate"
    filterT fun t => do
      match t.obj with
      | .list xs | .set xs =>
        match c.name with
        | "all" => return xs.all p.holds
        | "any" => return xs.any p.holds
        | _ => return !xs.any p.holds
      | _ => return false
  -- dates
  | "asDate" => mapT fun t => do
      match t.obj with
      | .str s => match parseDateTime s with
        | .ok ms => return .date ms
        | .error _ => throw s!"Can't parse {s} as Date."
      | .num (.int _ v) => return .date v
      | .num n => return .date (n.toRat.1 / Int.ofNat n.toRat.2)
      | .date ms => return .date ms
      | v => throw s!"asDate() can only take string or number, encountered {v.javaString}"
  | "dateAdd" =>
    let unit ← match ← argVal c.args[0]! with
      | .token _ u => pure u
      | _ => throw "dateAdd() requires a DT unit"
    let n ← argNat c.args[1]!
    let ms : Int := match unit with
      | "second" => 1000 | "minute" => 60000 | "hour" => 3600000 | _ => 86400000
    mapT fun t => do
      match t.obj with
      | .date d => return .date (d + n * ms)
      | v => throw s!"dateAdd accepts Date only, encountered {v.javaString}"
  | "dateDiff" => mapT fun t => do
      let other ← match c.args[0]! with
        | .trav steps => do pure ((← firstOf steps t).getD .null)
        | a => argVal a
      match t.obj, other with
      | .date a, .date b => return .num (.int .long ((a - b) / 1000))
      | .date a, .null => return .num (.int .long (a / 1000))
      | v, _ => throw s!"dateDiff accepts Date only, encountered {v.javaString}"
  -- writes: setup only
  | "addV" =>
    requireWritable "addV"
    let mk (t : Option Traverser) : M Traverser := do
      let label ← match c.args[0]? with
        | some (Arg.trav steps) => do
          match ← firstOf steps (t.getD (Traverser.fresh .null)) with
          | some (.str s) => pure s
          | _ => pure "vertex"
        | some a => argStr a
        | none => pure "vertex"
      let g ← graph
      let (id, g) := g.freshId
      match g.addVertex id label with
      | .ok g => set { (← get) with graph := g }
      | .error e => throw e
      let v := Value.vertex id
      return match t with
        | some t => t.ext v
        | none => Traverser.fresh v
    if start then return #[← mk none]
    ts.mapM fun t => mk (some t)
  | "addE" =>
    requireWritable "addE"
    let label ← argStr c.args[0]!
    ts.mapM fun t => do
      let fromV ← match c.mod? "from" with
        | some f => endpoint f.args[0]! t
        | none => pure t.obj
      let toV ← match c.mod? "to" with
        | some f => endpoint f.args[0]! t
        | none => pure t.obj
      let g ← graph
      let (id, g) := g.freshId
      let some o := g.vertexIdx? (← idOf fromV) | throw "Out Vertex not specified"
      let some i := g.vertexIdx? (← idOf toV) | throw "In Vertex not specified"
      match g.addEdge id label o i with
      | .ok g => set { (← get) with graph := g }
      | .error e => throw e
      return t.ext (.edge id)
  | "property" =>
    for t in ts do propertyStep c t
    return ts
  | n => throw s!"unsupported step {n}()"

end

/-! ## Entry points -/

/-- Declare the side effects a traversal writes, so `cap()` sees them even if empty. -/
partial def declareSideEffects (steps : Array Step) : M Unit := do
  for s in steps do
    let (_, args) := scopeArgs s.args
    match s.name, args[0]? with
    | "aggregate", some (Arg.lit (Value.str k)) | "store", some (Arg.lit (Value.str k)) =>
      if (← sideEffect? k).isNone then setSideEffect k (.list #[])
    | "group", some (Arg.lit (Value.str k)) | "groupCount", some (Arg.lit (Value.str k)) =>
      if (← sideEffect? k).isNone then setSideEffect k (.map #[])
    | _, _ => pure ()
    for a in s.args do
      if let .trav inner := a then declareSideEffects inner

/-- Evaluate a root traversal; results with bulks expanded. -/
def evalTraversal (t : Traversal) : M (Array Value) := do
  -- withSideEffect values take precedence over the empty declarations
  let cs := compile t.steps
  let (cfg, rest) := cs.partition fun c => ["withSideEffect", "withSack", "withStrategies",
    "withoutStrategies", "withBulk", "withPath", "with", "withComputer"].contains c.name
  for c in cfg do configure c
  declareSideEffects t.steps
  let ts ← runSteps rest #[] true
  return expand ts

end CypherLean.Gremlin
