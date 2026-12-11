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
  /-- identity of a step instance inside a `repeat()` body (state across iterations) -/
  uid : Option String := none
  deriving Inhabited

def CStep.bys (c : CStep) : Array Step := c.mods.filter (·.name == "by")
def CStep.mod? (c : CStep) (n : String) : Option Step := c.mods.find? (·.name == n)

private def labelArgs (args : Array Arg) : Array String :=
  args.filterMap fun | .lit (.str x) => some x | _ => none

def Value.isPickNone : Value → Bool
  | .token "Pick" "none" => true
  | _ => false

def isPickNone : Arg → Bool
  | .enum ty n => (mkToken ty n).isPickNone
  | _ => false

def isDirArg : Arg → Bool
  | .enum ty n => (mkToken ty n).isDirection
  | _ => false

/-- Infix connectives: `a.and().b` is `and(a, b)`; `or` binds looser than `and`.
The left operand starts after the last start step (`V`, `E`, `inject`). -/
partial def infixConnectives (steps : Array Step) : Array Step :=
  let isInfix (op : String) (s : Step) : Bool := s.name == op && s.args.isEmpty
  let split (op : String) : Option (Array Step) := do
    let i ← steps.findIdx? (isInfix op)
    let starts := (steps.extract 0 i).zipIdx.filter fun (st, _) => ["V", "E", "inject"].contains st.name
    let b := match starts.back? with
      | some (_, j) => j + 1
      | none => 0
    let left := infixConnectives (steps.extract b i)
    let right := infixConnectives (steps.extract (i + 1) steps.size)
    return (steps.extract 0 b).push (Step.mk op #[.trav left, .trav right])
  match split "or" with
  | some r => r
  | none => (split "and").getD steps

/-- Attach modulators to the steps they modulate. -/
def compile (steps : Array Step) : Array CStep := Id.run do
  let steps := infixConnectives steps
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
    | "to" | "toE" | "from" =>
      let isDir : Bool := s.args[0]?.any isDirArg
      if isDir then out := out.push { name := s.name ++ "Dir", args := s.args }
      else if out.isEmpty then out := out.push { name := "identity", args := #[], mods := #[s] }
      else out := out.modify (out.size - 1) fun c => { c with mods := c.mods.push s }
    | "by" | "option" | "with" | "read" | "write" =>
      if out.isEmpty then out := out.push { name := "identity", args := #[], mods := #[s] }
      else out := out.modify (out.size - 1) fun c => { c with mods := c.mods.push s }
    | n =>
      if n == "repeat" then
        out := out.push { name := n, args := s.args, pre := pending }
        pending := #[]
      else out := out.push { name := n, args := s.args }
  -- until()/emit()/times() without a repeat()
  if !pending.isEmpty then out := out.push { name := "repeat", args := #[], pre := pending }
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

/-- Merge equal path-less traversers into one with the summed bulk. -/
def bulkMerge (ts : Array Traverser) : Array Traverser := Id.run do
  let mut out : Array Traverser := #[]
  let mut idx : Std.HashMap String Nat := {}
  for t in ts do
    let pk := ",".intercalate (t.path.map fun (o, ls) => o.hashKey ++ toString ls).toList
    let k := t.obj.hashKey ++ "|" ++ toString (t.loops.map (·.2)) ++ "|" ++ (t.sack.map Value.hashKey).getD "" ++ "|" ++ pk
    match idx.get? k with
    | some i => out := out.modify i fun u => { u with bulk := u.bulk + t.bulk }
    | none =>
      idx := idx.insert k out.size
      out := out.push t
  return out

/-- How much of the path a traversal observes: 2 = whole paths, 1 = labelled entries only, 0 = none. -/
partial def pathMode (steps : Array Step) : Nat :=
  steps.foldl (fun m s =>
    let own := if ["path", "simplePath", "cyclicPath", "otherV", "tree", "shortestPath"].contains s.name then 2
      else if ["as", "match"].contains s.name then 1 else 0
    let inner := s.args.foldl (fun m a => match a with
      | .trav inner => max m (pathMode inner)
      | .strategy _ cfg => cfg.foldl (fun m (_, x) => match x with
        | .trav inner => max m (pathMode inner)
        | _ => m) m
      | _ => m) 0
    max m (max own inner)) 0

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
      if n == "not" then
        if (← args.mapM argPred?).any Option.isNone then return none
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

/-- Java `toString`, with edges rendered as `e[id][out-label->in]`. -/
partial def toStr (v : Value) : M String := do
  match v with
  | .edge id =>
    match (← graph).edge? id with
    | some e =>
      let g ← graph
      return s!"e[{id.javaString}][{(g.vertices[e.outV]!).id.javaString}-{e.label}->{(g.vertices[e.inV]!).id.javaString}]"
    | none => return v.javaString
  | .list xs => return "[" ++ ", ".intercalate (← xs.mapM toStr).toList ++ "]"
  | .set xs => return "[" ++ ", ".intercalate (← xs.mapM toStr).toList ++ "]"
  | .map kvs => return "{" ++ ", ".intercalate (← kvs.mapM fun (k, x) => do return (← toStr k) ++ "=" ++ (← toStr x)).toList ++ "}"
  | v => return v.javaString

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
  if mathFuncs.contains tk && !(env.any (·.1 == tk)) then
    let (a, k) ← if toks[k+1]? == some "(" then do
        let (a, k) ← parseExpr toks env (k + 2) (fuel - 1)
        unless toks[k]? == some ")" do throw "math() expected ')'"
        pure (a, k)
      else do
        let (a, k) ← parseUnary toks env (k + 1) (fuel - 1)
        pure (a, k - 1)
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

private class EvalCtx where
  runSteps : Array CStep → Array Traverser → Bool → M (Array Traverser)

section WithEval
variable [EvalCtx]

partial def runMany (steps : Array Step) (ts : Array Traverser) : M (Array Traverser) := do
  modify fun st => { st with depth := st.depth + 1 }
  let r ← EvalCtx.runSteps (compile steps) ts false
  modify fun st => { st with depth := st.depth - 1 }
  return r

partial def run (steps : Array Step) (t : Traverser) : M (Array Traverser) :=
  runMany steps #[t]

partial def firstOf (steps : Array Step) (t : Traverser) : M (Option Value) := do
  return (← run steps t)[0]?.map (·.obj)

/-- Filter test: a predicate on the object, or a traversal that must produce something. -/
partial def testArg (a : Arg) (t : Traverser) : M Bool := do
  match ← argPred? a with
  | some p => return p.holds t.obj
  | none => match a with
    | .trav steps => return !(← run steps t).isEmpty
    | _ => return Value.eqC t.obj (← argVal a)

@[nospecialize, noinline] partial def configure (c : CStep) : M Unit := do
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
  | "withBulk" =>
    if let some a := c.args[0]? then
      if let .bool b ← argVal a then modify fun s => { s with bulk := b }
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
    | none => pure true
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

partial def columnOf (c : String) (v : Value) : Option Value :=
  match c, v with
  | "keys", .map kvs => some (.set (kvs.map (·.1)))
  | "values", .map kvs => some (.list (kvs.map (·.2)))
  | "keys", .entry k _ => some k
  | "values", .entry _ x => some x
  | "keys", .path os => some (.list (os.map fun (_, ls) => .set (ls.map .str)))
  | "values", .path os => some (.list (os.map (·.1)))
  | _, _ => none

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
  if let some k := args[0]? then
    if !(k matches .enum ..) && args.size ≤ 2 then
      if (← argVal k) matches .null then return false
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
      | .token "T" "id" =>
        let id ← idOf v
        if (← argPred? valArg).isNone then
          let w ← argVal valArg
          return Value.eqC id w || (!(w matches .null) && idKey id == idKey w)
        return test id
      | .token "T" tok => return test (← tokenValue tok v)
      | _ => return false
    | _ => hasProp v (← argStr keyArg) test
  | 3 =>
    let lbl ← argStr args[0]!
    if (← labelOf v) != lbl then return false
    hasStep #[args[1]!, args[2]!] t
  | _ => throw "unsupported has() form"

/-- `hasLabel`/`hasId`/`hasKey`/`hasValue` argument lists: a predicate or values. -/
partial def matchAny (args : Array Arg) (x : Value) (ids : Bool := false) : M Bool := do
  if args.size == 1 then
    if let some p ← argPred? args[0]! then return p.holds x
  let mut vals := #[]
  for a in args do
    match ← argVal a with
    | .list xs | .set xs => vals := vals ++ xs
    | .pred p => if p.holds x then return true
    | v => vals := vals.push v
  return vals.any fun v =>
    let v := match v with | .vertex i | .edge i => i | v => v
    Value.eqC x v || (ids && !(v matches .null) && idKey x == idKey v)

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
  if byMod.isSome then
    let mut out2 := #[]
    let mut j := 0
    for (k, x) in out do
      if k matches .str _ then
        let b := byAt c j
        j := j + 1
        match ← byProj b (t.ext x) with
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
  | v => throw s!"{step} step can only take an array or an Iterable type for incoming traversers, encountered {← toStr v}"

/-- An argument that is a collection: a literal, a parameter, or a traversal's first result. -/
partial def collArg (a : Arg) (t : Traverser) (step : String) (mapOk : Bool) : M Value := do
  match a with
  | .trav steps =>
    let v := (← firstOf steps t).getD .null
    match v with
    | .list _ | .set _ => return v
    | .map _ => if mapOk then return v
                else throw s!"traversal argument for {step} step must yield an iterable type, encountered {← toStr v}"
    | .null =>
      if mapOk then throw s!"{step} step expected provided argument to evaluate to a Map, encountered null"
      throw s!"traversal argument for {step} step must yield an iterable type, not null"
    | v =>
      if mapOk then throw s!"{step} step expected provided argument to evaluate to a Map, encountered {← toStr v}"
      throw s!"traversal argument for {step} step must yield an iterable type, encountered {← toStr v}"
  | a =>
    match ← argVal a with
    | v@(.list _) | v@(.set _) | v@(.map _) => return v
    | .null => throw s!"Argument provided for {step} step can't be null"
    | v => throw s!"{step} step can only take an array or an Iterable as an argument, encountered {← toStr v}"

partial def numericReduce (name : String) (vals : Array Value) (global : Bool) : M (Option Value) := do
  if vals.isEmpty then return none
  let nn := vals.filter (!· matches .null)
  if nn.isEmpty then return some .null
  for v in nn do
    unless v matches .num _ do
      if name == "sum" || name == "mean" then throw s!"{name}() requires numbers, found {v.javaString}"
  match name with
  | "sum" =>
    let mut acc : Value := if global then .num (.int .long 0) else nn[0]!
    for v in (if global then nn else nn.extract 1 nn.size) do
      acc ← opApply "sum" acc v
    return some acc
  | "min" | "max" =>
    let mut best := nn[0]!
    for v in nn.extract 1 nn.size do
      match best, v with
      | .num a, .num b =>
        let (bits, fp) := Num.commonClass a b
        let pick := if a.isNaN then b else if b.isNaN then a
          else match a.compare b with
            | some .gt => if name == "min" then b else a
            | some .lt => if name == "max" then b else a
            | _ => a
        best := .num (Num.castTo bits fp pick)
      | _, _ =>
        match Value.cmpC best v with
        | some o => if (name == "min" && o == .gt) || (name == "max" && o == .lt) then best := v
        | none => throw s!"{name}() cannot compare {best.javaString} and {v.javaString}"
    return some best
  | "mean" =>
    let mut acc : Value := nn[0]!
    for v in nn.extract 1 nn.size do acc ← opApply "sum" acc v
    match acc with
    | .num n =>
      match Num.div n (.int .long nn.size) (forceFp := true) with
      | .ok r => return some (.num r)
      | .error e => throw e
    | _ => return none
  | _ => return none

partial def rangeOf (xs : Array α) (lo hi : Int) : Array α :=
  let lo := max lo 0
  let hi := if hi < 0 then xs.size else min hi.toNat xs.size
  if lo.toNat ≥ hi then #[] else xs.extract lo.toNat hi

partial def rangeLocal (v : Value) (lo hi : Int) (unwrap : Bool) : Option Value :=
  match v with
  | .list xs | .set xs =>
    let r := rangeOf xs lo hi
    if unwrap && hi - lo == 1 then r[0]?
    else some (match v with | .set _ => .set r | _ => .list r)
  | .map kvs => some (.map (rangeOf kvs lo hi))
  | .path os => some (.path (rangeOf os lo hi))
  | v => some v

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
      | none => if (← get).productiveBy then keys := keys.push .null else ok := false
    if ok then items := items.push (t, keys)
  if cs.any (·.2 == "shuffle") then return items.map (·.1)
  return sortKeyed items (cs.map (·.2))

partial def orderLocal (c : CStep) (t : Traverser) : M Value := do
  let cs ← comparators c
  let sortVals (xs : Array Value) : M (Array Value) := do
    let mut items := #[]
    for x in xs do
      let mut keys := #[]
      let mut ok := true
      for (a, _) in cs do
        match ← proj a (t.ext x) with
        | some k => keys := keys.push k
        | none => if (← get).productiveBy then keys := keys.push .null else ok := false
      if ok then items := items.push (x, keys)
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
      -- GroupStep.doFinalReduction: the first result of the value traversal
      let res ← runMany steps members
      return res[0]?.map (·.obj)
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
  if let .map a := old then
    if let .map b := new then
      let mut out := a
      for (k, v) in b do
        let prev := Value.mapGet? out k
        if let some (.list xs) := prev then
          if let .list ys := v then
            out := Value.mapPut out k (.list (xs ++ ys))
          else out := Value.mapPut out k v
        else if let some (.num x) := prev then
          if let .num y := v then
            out := Value.mapPut out k (← opApply "sum" (.num x) (.num y))
          else out := Value.mapPut out k v
        else
          out := Value.mapPut out k v
      return .map out
  return new

-- ### Sack

partial def sackStep (c : CStep) (ts : Array Traverser) : M (Array Traverser) := do
  match c.args[0]? with
  | none => return ts.map fun t => t.ext (t.sack.getD .null)
  | some a =>
    let op ← match ← argVal a with
      | .token _ o => pure o
      | _ => throw "sack() requires an operator"
    concatMapM ts fun t => do
      let some v ← byProj c.bys[0]? t | return #[]
      let cur := t.sack.getD .null
      return #[{ t with sack := some (← opApply op cur v) }]

-- ### where / match

/-- Label references of a `where(P)` predicate, in order. -/
partial def predLabels : Pred → Array String
  | .cmp _ (.str s) => #[s]
  | .within vs | .without vs => vs.filterMap fun | .str s => some s | _ => none
  | .between (.str a) (.str b) | .inside (.str a) (.str b) | .outside (.str a) (.str b) => #[a, b]
  | .and a b | .or a b => predLabels a ++ predLabels b
  | .not a => predLabels a
  | _ => #[]

/-- Substitute label references in a `where(P)` predicate by their values. -/
partial def bindPred (p : Pred) (env : Array (String × Value)) : Option Pred :=
  let one (v : Value) : Option Value := match v with
    | .str s => (env.find? (·.1 == s)).map (·.2)
    | v => some v
  let many (vs : Array Value) : Option (Array Value) := vs.foldlM (fun acc v =>
    match one v with
    | some (.list xs) | some (.set xs) => some (acc ++ xs)
    | some x => some (acc.push x)
    | none => none) #[]
  match p with
  | .cmp op v => (one v).map (.cmp op ·)
  | .within vs => (many vs).map .within
  | .without vs => (many vs).map .without
  | .between a b => do return .between (← one a) (← one b)
  | .inside a b => do return .inside (← one a) (← one b)
  | .outside a b => do return .outside (← one a) (← one b)
  | .and a b => do return .and (← bindPred a env) (← bindPred b env)
  | .or a b => do return .or (← bindPred a env) (← bindPred b env)
  | .not a => (bindPred a env).map .not
  | p => some p

/-- `where(traversal)`: a leading `as(x)` starts from `x`, a trailing `as(y)` must equal `y`. -/
partial def whereTrav (steps : Array Step) (t : Traverser) : M Bool := do
  let steps := infixConnectives steps
  let children (args : Array Arg) : Option (Array (Array Step)) := args.mapM travOf?
  match steps with
  | #[Step.mk "and" args] => if let some cs := children args then return ← cs.allM (whereTrav · t)
  | #[Step.mk "or" args] => if let some cs := children args then return ← cs.anyM (whereTrav · t)
  | #[Step.mk "not" #[.trav inner]] => return !(← whereTrav inner t)
  | _ => pure ()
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
  let look (i : Nat) (k : String) : M (Option Value) := do
    match ← scopeValue "last" t k with
    | some v => byProj (byAt c i) (t.ext v)
    | none => return none
  -- bind the predicate's labels, by-modulators continuing round-robin from `first`
  let bindAll (p : Pred) (first : Nat) : M (Option Pred) := do
    let mut env := #[]
    for (l, i) in (predLabels p).zipIdx do
      match ← look (first + i) l with
      | some v => env := env.push (l, v)
      | none => return none
    return bindPred p env
  let viaPred (lhs : Option Value) (a : Arg) (first : Nat) : M Bool := do
    let some p ← argPred? a | return false
    let some lhs := lhs | return false
    let some p ← bindAll p first | return false
    return p.holds lhs
  match c.args with
  | #[a@(.trav steps)] =>
    if (← argPred? a).isSome then return ← viaPred (← byProj (byAt c 0) t) a 1
    whereTrav steps t
  | #[a] => viaPred (← byProj (byAt c 0) t) a 1
  | #[k, a] => viaPred (← look 0 (← argStr k)) a 1
  | _ => throw "unsupported where() form"

/-- Start label of a plain `as(x)...` match pattern. -/
partial def patStart (p : Array Step) : Option String :=
  match p[0]? with
  | some (Step.mk "as" #[.lit (.str x)]) => some x
  | _ => none

/-- End label of a plain match pattern (`...as(y)` with at least one step before). -/
partial def patEnd (p : Array Step) : Option String :=
  if p.size < 2 then none else match p.back? with
    | some (Step.mk "as" #[.lit (.str y)]) => some y
    | _ => none

/-- Labels a match pattern needs bound before it can run. -/
partial def patNeeds (p : Array Step) : Array String :=
  let p := infixConnectives p
  match p with
  | #[Step.mk n args] =>
    if ["and", "or", "not", "where"].contains n then
      args.foldl (fun acc a => match a with
        | .trav inner => acc ++ patNeeds inner
        | .lit (.str l) => acc.push l
        | .call _ pargs => acc ++ pargs.filterMap fun | .lit (.str l) => some l | _ => none
        | _ => acc) #[]
    else (patStart p).toArray
  | p => (patStart p).toArray

/-- All labels mentioned in match patterns, in order. -/
partial def patLabels (p : Array Step) : Array String :=
  p.foldl (fun acc s =>
    let own := if s.name == "as" then labelArgs s.args else #[]
    let inner := s.args.foldl (fun acc a => match a with
      | .trav i => acc ++ patLabels i
      | _ => acc) #[]
    let all := own ++ inner
    all.foldl (fun acc l => if acc.contains l then acc else acc.push l) acc) #[]

mutual

/-- Evaluate one pattern against a binding (a traverser whose path carries the labels). -/
partial def evalPattern (p : Array Step) (b : Traverser) : M (Array Traverser) := do
  let p := infixConnectives p
  match p with
  | #[Step.mk "and" args] =>
    if let some cs := args.mapM travOf? then return ← matchAll cs b
  | #[Step.mk "or" args] =>
    if let some cs := args.mapM travOf? then
      for ch in cs do
        if !(← evalPattern ch b).isEmpty then return #[b]
      return #[]
  | #[Step.mk "not" #[.trav inner]] =>
    return if (← evalPattern inner b).isEmpty then #[b] else #[]
  | #[Step.mk "where" _] =>
    return if ← whereStep { name := "where", args := p[0]!.args } b then #[b] else #[]
  | _ => pure ()
  let start := patStart p
  let body := if start.isSome then p.extract 1 p.size else p
  let sv ← match start with
    | some x => pure (popGet "last" b x)
    | none => pure (some b.obj)
  let some sv := sv | return #[]
  let b' : Traverser := { b with obj := sv }
  match patEnd p with
  | some y =>
    match popGet "last" b y with
    | some yv =>
      let res ← run body.pop b'
      return if res.any (Value.eqC ·.obj yv) then #[b] else #[]
    | none =>
      -- reducing steps start fresh paths: keep the bindings made so far
      let res ← run body b'
      return res.map fun r =>
        let keepsPrefix := r.path.size ≥ b.path.size &&
          (b.path.zip r.path).all fun (x, y) => Value.javaEq x.1 y.1 && x.2 == y.2
        { r with path := if keepsPrefix then r.path else b.path ++ r.path.filter (!·.2.isEmpty) }
  | none =>
    let res ← run body b'
    return if res.isEmpty then #[] else #[b]

/-- Evaluate patterns in dependency order (each when its labels are bound). -/
partial def matchAll (pats : Array (Array Step)) (b : Traverser) : M (Array Traverser) := do
  let mut cur : Array Traverser := #[b]
  let mut remaining := pats
  while !remaining.isEmpty do
    let some probe := cur[0]? | return #[]
    let ready := remaining.findIdx? fun p => (patNeeds p).all fun l => (popGet "last" probe l).isSome
    let i := ready.getD 0
    let p := remaining[i]!
    remaining := remaining.eraseIdx! i
    cur ← concatMapM cur (evalPattern p)
  return cur

end

/-- `match()`: bind the start label to the incoming object, then solve the patterns. -/
partial def matchStep (c : CStep) (t : Traverser) : M (Array Traverser) := do
  let pats := c.args.filterMap travOf?
  let starts := pats.filterMap patStart
  let ends := pats.filterMap patEnd
  let startLabel := (starts.find? (!ends.contains ·)) <|> starts[0]?
  let t := match startLabel with
    | some x => if (popGet "last" t x).isSome then t else t.addLabels #[x]
    | none => t
  let labels := pats.foldl (fun acc p => (patLabels p).foldl (fun a l => if a.contains l then a else a.push l) acc) #[]
  let res ← matchAll pats t
  return res.map fun r =>
    let m := labels.filterMap fun l => (popGet "last" r l).map (.str l, ·)
    { r with obj := .map m, path := r.path.push (.map m, #[]) }

-- ### repeat

partial def topLoops (t : Traverser) : Nat := (t.loops.head?.map (·.2)).getD 0

partial def repeatStep (c : CStep) (ts : Array Traverser) : M (Array Traverser) := do
  let (name, bodyArg) := match c.args with
    | #[.lit (.str n), b] => (n, b)
    | #[b] => ("", b)
    | _ => ("", .lit .null)
  let some body := travOf? bodyArg | throw "The repeat()-traversal was not defined"
  let base := (← get).counter
  modify fun st => { st with counter := st.counter + 1 }
  let body := (compile body).mapIdx fun i c => { c with uid := some s!"{base}:{i}" }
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
    let res ← EvalCtx.runSteps body frontier false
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

/-- Does a branch traversal contain a global barrier (so all traversers must enter it together)? -/
partial def isGlobalBranch (steps : Array Step) : Bool :=
  (compile steps).any fun c =>
    let (loc, _) := scopeArgs c.args
    !loc && ["count", "sum", "min", "max", "mean", "fold", "order", "dedup", "group", "groupCount",
             "aggregate", "barrier", "cap", "tail", "range", "limit", "skip", "sample"].contains c.name

/-- Options of `choose`/`branch`: traversers are routed to matching options; options are
global children, so an option with a barrier sees all of its traversers at once. -/
partial def branchGlobal (opts : Array (Arg × Option Arg)) (ts : Array Traverser)
    (matchesOpt : Arg → Traverser → M Bool) (any : Bool) : M (Array Traverser) := do
  let runOne (b : Option Arg) (xs : Array Traverser) : M (Array Traverser) := do
    match b with
    | some (Arg.trav steps) => runMany steps xs
    | some a => do let v ← argVal a; return xs.map (·.ext v)
    | none => return xs
  let isGlobal := opts.map fun (_, b) => match b with
    | some (Arg.trav steps) => isGlobalBranch steps
    | _ => false
  let isNone (k : Arg) : Bool := isPickNone k
  let mut buckets : Array (Array Traverser) := opts.map fun _ => #[]
  let mut out := #[]
  for t in ts do
    let mut chosen := #[]
    for (k, i) in (opts.map (·.1)).zipIdx do
      if !isNone k && (← matchesOpt k t) then chosen := chosen.push i
    if chosen.isEmpty then
      chosen := (opts.map (·.1)).zipIdx.filterMap fun (k, i) => if isNone k then some i else none
    if !any then chosen := chosen.extract 0 1
    for i in chosen do
      if isGlobal[i]! then buckets := buckets.modify i (·.push t)
      else out := out ++ (← runOne (opts[i]!).2 #[t])
  for (b, i) in buckets.zipIdx do
    if !b.isEmpty then out := out ++ (← runOne (opts[i]!).2 b)
  return out

partial def optionMatcher (keyOf : Traverser → M (Option Value)) (k : Arg) (t : Traverser) : M Bool := do
  if let .trav steps := k then
    if (← argPred? k).isNone then return !(← run steps t).isEmpty
  let kv ← optionKey k
  let key ← keyOf t
  match kv, key with
  | .token "Pick" "any", _ => return true
  | .token "Pick" "none", _ => return false
  | .pred p, some v => return p.holds v
  | k, some v => return Value.eqC k v
  | _, none => return false

-- ### math

partial def mathEval (expr : String) (c : CStep) (t : Traverser) : M (Option Value) := do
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
    if (tk.front.isAlpha || tk.front == '_') && !funcs.contains tk &&
        !["pi", "e", "π"].contains tk && !vars.contains tk then
      vars := vars.push tk
  let mut env : Array (String × Float) := #[]
  for (v, j) in vars.zipIdx do
    let raw ← if v == "_" then pure (some t.obj) else scopeValue "last" t v
    let some raw := raw | throw s!"math() variable {v} is not bound"
    let some x ← byProj (byAt c j) (t.ext raw) | return none
    match x with
    | .num n => env := env.push (v, n.toFloat)
    | x => throw s!"math() requires numbers, found {x.javaString}"
  match MathExpr.parseExpr toks env 0 1000 with
  | .ok (r, k) =>
    if k != toks.size then throw "math() unexpected trailing input"
    return some (.num (.double r))
  | .error e => throw e

-- ### Strings

partial def javaTrim (s : String) (left right : Bool) : String :=
  let cs := s.toList
  let ws := fun (c : Char) => c.toNat ≤ 32 || c.isWhitespace || c == '\u3000' || c == '\u00a0'

  let cs := if left then cs.dropWhile ws else cs
  let cs := if right then (cs.reverse.dropWhile ws).reverse else cs
  String.mk cs

partial def strMap (local_ : Bool) (t : Traverser) (f : Value → M Value) (name : String := "") : M Value := do
  let checked (v : Value) : M Value := do
    match v with
    | .str _ | .null => f v
    | _ => if name.isEmpty then f v
           else throw s!"The {name}(local) step can only take string or list of strings, encountered {← toStr v}"
  if local_ then
    match t.obj with
    | .list xs | .set xs => return .list (← xs.mapM checked)
    | v => checked v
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
      if let .str a := a then
        if let .str b := b then
          return .str (if a.isEmpty then s else s.replace a b)
      return .str s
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
  | v => throw s!"The {name}() step can only take string as argument, encountered {← toStr v}"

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

-- ### with() configuration of a step

partial def withOpts (c : CStep) (t : Traverser) (evalTrav : Bool := true) : M (Array (String × Arg × Value)) := do
  let mut out := #[]
  for w in c.mods.filter (·.name == "with") do
    let k ← match w.args[0]? with
      | some a => do
        match ← argVal a with
        | .str s => pure s
        | v => pure v.javaString
      | none => pure ""
    let raw := w.args[1]?.getD (.lit (.bool true))
    let v ← match raw with
      | .trav steps => if evalTrav then do pure ((← firstOf steps t).getD .null) else pure .null
      | a => argVal a
    out := out.push (k, raw, v)
  return out

-- ### Services (TinkerGraph's call() registry) and graph algorithms

partial def callStep (c : CStep) (ts : Array Traverser) (start : Bool) : M (Array Traverser) := do
  let services : Array String := #["tinker.search", "tinker.degree.centrality"]
  let name ← match c.args[0]? with
    | some a => argStr a
    | none => pure "--list"
  let params (t : Traverser) : M (Array (Value × Value)) := do
    let mut m : Array (Value × Value) := #[]
    for a in c.args.extract 1 c.args.size do
      match a with
      | .trav steps =>
        if let some (.map kvs) ← firstOf steps t then m := kvs.foldl (fun m (k, v) => Value.mapPut m k v) m
      | a =>
        if let .map kvs ← argVal a then m := kvs.foldl (fun m (k, v) => Value.mapPut m k v) m
    for (k, _, v) in ← withOpts c t do m := Value.mapPut m (.str k) v
    return m
  let inputs := if start then #[Traverser.fresh .null] else ts
  concatMapM inputs fun t => do
    let m ← params t
    let get (k : String) := Value.mapGet? m (.str k)
    match name with
    | "--list" =>
      let names := match get "service" with
        | some (.str s) => services.filter (· == s)
        | _ => services
      return names.map fun n => Traverser.fresh (.str n)
    | "tinker.search" =>
      let some (.str q) := get "search" | return #[]
      let ty := match get "type" with
        | some (.str s) => s
        | _ => ""
      let contains (v : Value) : Bool := match v with
        | .str x => (x.splitOn q).length > 1
        | _ => false
      let g ← graph
      let mut out := #[]
      if ty == "" || ty == "Vertex" then
        for v in g.vertices do
          for p in v.props do
            if contains p.value then out := out.push (Traverser.fresh (vpropValue v.id p))
      if ty == "" || ty == "Edge" then
        for e in g.edges do
          for (k, x) in e.props do
            if contains x then out := out.push (Traverser.fresh (.prop k x (.edge e.id)))
      if ty == "" || ty == "VertexProperty" then
        for v in g.vertices do
          for p in v.props do
            for (k, x) in p.meta do
              if contains x then out := out.push (Traverser.fresh (.prop k x (vpropValue v.id p)))
      return out
    | "tinker.degree.centrality" =>
      let dir := match get "direction" with
        | some (.token _ d) => d
        | _ => "IN"
      let n := (← adjacent t.obj dir #[] true).size
      return #[t.ext (.num (.int .long n))]
    | n => throw s!"The service {n} is not registered"

/-- Neighbouring (edge, vertex) pairs for graph algorithms: a direction or an edge traversal. -/
partial def algoEdges (edgeSpec : Option Arg) (v : Value) : M (Array (Value × Value)) := do
  let g ← graph
  let es ← match edgeSpec with
    | some (Arg.trav steps) => do pure ((← run steps (Traverser.fresh v)).map (·.obj))
    | some a => do
      match ← argVal a with
      | .token _ d => adjacent v d #[] true
      | _ => adjacent v "BOTH" #[] true
    | none => adjacent v "BOTH" #[] true
  let vid ← idOf v
  let mut out := #[]
  for e in es do
    let er ← edgeRec (← idOf e)
    let ov := (g.vertices[er.outV]!).id
    let iv := (g.vertices[er.inV]!).id
    let other := if Value.javaEq ov vid then iv else ov
    out := out.push (e, .vertex other)
  return out

partial def shortestPathStep (c : CStep) (ts : Array Traverser) : M (Array Traverser) := do
  let opts ← withOpts c (Traverser.fresh .null) false
  let opt (k : String) := opts.find? (·.1 == "~tinkerpop.shortestPath." ++ k)
  let includeEdges := match opt "includeEdges" with
    | some (_, _, .bool b) => b
    | _ => false
  let edgeSpec := (opt "edges").map (·.2.1)
  let target := (opt "target").map (·.2.1)
  let distance := (opt "distance").map (·.2.1)
  let maxDist : Option Float := match opt "maxDistance" with
    | some (_, _, .num n) => some n.toFloat
    | _ => none
  let g ← graph
  let all ← allVertices
  let mut targets : Array Value := #[]
  for v in all do
    match target with
    | some (Arg.trav steps) => if !(← run steps (Traverser.fresh v)).isEmpty then targets := targets.push v
    | _ => targets := targets.push v
  let weight (e : Value) : M Float := do
    match distance with
    | none => return 1.0
    | some (Arg.trav steps) =>
      match ← firstOf steps (Traverser.fresh e) with
      | some (.num n) => return n.toFloat
      | _ => return 1.0
    | some a =>
      let k ← argStr a
      match ← keyProj k e with
      | some (.num n) => return n.toFloat
      | _ => return 1.0
  let mut out := #[]
  for t in ts do
    let src := t.obj
    -- Dijkstra with all equal-cost predecessors
    let mut dist : Std.HashMap String Float := ({} : Std.HashMap String Float).insert src.hashKey 0.0
    let mut preds : Std.HashMap String (Array (Value × Value)) := {}
    let mut vals : Std.HashMap String Value := ({} : Std.HashMap String Value).insert src.hashKey src
    let mut done : Std.HashSet String := {}
    let mut frontier : Array Value := #[src]
    while !frontier.isEmpty do
      -- pick the closest unfinished vertex (first in discovery order on ties)
      let mut best := frontier[0]!
      let mut bi := 0
      for (v, i) in frontier.zipIdx do
        if (dist.getD v.hashKey 0.0) < (dist.getD best.hashKey 0.0) then
          best := v
          bi := i
      frontier := frontier.eraseIdx! bi
      if done.contains best.hashKey then continue
      done := done.insert best.hashKey
      let d := dist.getD best.hashKey 0.0
      for (e, nb) in ← algoEdges edgeSpec best do
        let nd := d + (← weight e)
        if let some m := maxDist then
          if nd > m then continue
        let k := nb.hashKey
        match dist.get? k with
        | some od =>
          if nd < od then
            dist := dist.insert k nd
            preds := preds.insert k #[(e, best)]
            frontier := frontier.push nb
          else if nd == od && !done.contains k then
            preds := preds.insert k ((preds.getD k #[]).push (e, best))
        | none =>
          dist := dist.insert k nd
          preds := preds.insert k #[(e, best)]
          vals := vals.insert k nb
          frontier := frontier.push nb
    -- enumerate the shortest paths to each target
    let rec paths (v : Value) (fuel : Nat) : M (Array (Array Value)) := do
      if fuel == 0 then return #[]
      if Value.javaEq v src then return #[#[v]]
      let mut res := #[]
      for (e, p) in preds.getD v.hashKey #[] do
        for pre in ← paths p (fuel - 1) do
          res := res.push (if includeEdges then pre ++ #[e, v] else pre.push v)
      return res
    for tv in targets do
      if dist.contains tv.hashKey then
        for p in ← paths tv g.vertices.size do
          out := out.push (t.ext (.path (p.map (·, #[]))))
  return out

partial def connectedComponentStep (c : CStep) (ts : Array Traverser) : M (Array Traverser) := do
  let opts ← withOpts c (Traverser.fresh .null) false
  let opt (k : String) := opts.find? (·.1 == "~tinkerpop.connectedComponent." ++ k)
  let edgeSpec := (opt "edges").map (·.2.1)
  let prop := match opt "propertyName" with
    | some (_, _, .str s) => s
    | _ => "gremlin.connectedComponentVertexProgram.component"
  let g ← graph
  -- label propagation: the component is the least vertex id (as a string)
  let mut comp : Array String := g.vertices.map (·.id.javaString)
  let mut changed := true
  let mut rounds := 0
  while changed && rounds < g.vertices.size + 1 do
    changed := false
    rounds := rounds + 1
    for i in [0:g.vertices.size] do
      for (_, nb) in ← algoEdges edgeSpec (.vertex (g.vertices[i]!).id) do
        let j ← vertexIdxOf nb
        if comp[j]! < comp[i]! then
          comp := comp.set! i comp[j]!
          changed := true
        else if comp[i]! < comp[j]! then
          comp := comp.set! j comp[i]!
          changed := true
  -- the computed property is visible to the rest of the traversal
  let mut g' := g
  for i in [0:g.vertices.size] do
    let (id, g2) := g'.freshId
    g' := g2.setVProp i { id, key := prop, value := .str comp[i]! }
  modify fun s => { s with graph := g' }
  return ts

-- ### Writes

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

partial def setVertexProp (vi : Nat) (card : String) (key : String) (v : Value)
    (metas : Array (String × Value) := #[]) : M Unit := do
  let g ← graph
  let (id, g) := g.freshId
  let p : VProp := { id, key, value := v, meta := metas }
  let g :=
    if card == "list" then g.addVProp vi p
    else if card == "set" then
      match (g.vertices[vi]!).props.findIdx? (fun q => q.key == key && Value.javaEq q.value v) with
      | some pi =>
        metas.foldl (fun g' (mk, mv) => g'.setMetaProp vi pi mk mv) g
      | none => g.addVProp vi p
    else g.setVProp vi p
  modify fun s => { s with graph := g }

partial def applyPropKV (obj : Value) (card : String) (k v : Value)
    (metas : Array (String × Value) := #[]) : M Unit := do
  match obj with
  | .vertex _ =>
    match k with
    | .token "T" "id" => throw "Property key can not be a hidden key: ~id"
    | .token "T" "label" => throw "Property key can not be a hidden key: ~label"
    | .str key =>
      let vi ← vertexIdxOf obj
      setVertexProp vi card key v metas
    | .null => throw "Property key can not be null"
    | _ => throw s!"property() cannot be applied to {obj.javaString}"
  | .edge _ =>
    match k with
    | .token "T" "id" => throw "Property key can not be a hidden key: ~id"
    | .token "T" "label" => throw "Property key can not be a hidden key: ~label"
    | .str key =>
      let ei ← edgeIdxOf obj
      modify fun s => { s with graph := s.graph.setEdgeProp ei key v }
    | .null => throw "Property key can not be null"
    | _ => throw s!"property() cannot be applied to {obj.javaString}"
  | .vprop pid _ _ _ =>
    match k with
    | .str key =>
      let g ← graph
      let some (vi, pi) := g.vpIndex.get? (idKey pid) | throw "Vertex property not found"
      modify fun s => { s with graph := s.graph.setMetaProp vi pi key v }
    | .null => throw "Property key can not be null"
    | _ => throw s!"property() cannot be applied to {obj.javaString}"
  | _ =>
    if k matches .null then throw "Property key can not be null"
    throw s!"property() cannot be applied to {obj.javaString}"

partial def propertyStep (c : CStep) (t : Traverser) : M Unit := do
  requireWritable "property"
  let mut args := c.args
  let mut card := "default"
  if let some a := args[0]? then
    match a with
    | .enum ty n => if mkToken ty n matches .token "Cardinality" _ then
        card := n; args := args.extract 1 args.size
    | _ => pure ()
  if args.isEmpty then return
  if args.size == 1 then
    -- property(Map) or property(Cardinality, Map)
    let mv ← match args[0]! with
      | .trav steps => do pure ((← firstOf steps t).getD .null)
      | a => argVal a
    match mv with
    | .null => return
    | .map kvs =>
      for (k, v) in kvs do
        applyPropKV t.obj card k v
      return
    | _ => throw s!"property() expects a map or key/value, got {mv.javaString}"
  let k ← match args[0]! with
    | .trav steps => do pure ((← firstOf steps t).getD .null)
    | a => argVal a
  let v ← match args[1]? with
    | some (Arg.trav steps) => do pure ((← firstOf steps t).getD .null)
    | some a => argVal a
    | none => pure .null
  let mut metas : Array (String × Value) := #[]
  let mut j := 2
  while j + 1 < args.size do
    metas := metas.push (← argStr args[j]!, ← argVal args[j+1]!)
    j := j + 2
  applyPropKV t.obj card k v metas

partial def dropStep (ts : Array Traverser) : M (Array Traverser) := do
  requireWritable "drop"
  for t in ts do
    let g ← graph
    match t.obj with
    | .vertex id =>
      if let some vi := g.vertexIdx? id then
        modify fun s => { s with graph := s.graph.dropVertex vi }
    | .edge id =>
      if let some ei := g.edgeIdx? id then
        modify fun s => { s with graph := s.graph.dropEdge ei }
    | .vprop pid _ _ _ =>
      if let some (vi, pi) := g.vpIndex.get? (idKey pid) then
        modify fun s => { s with graph := s.graph.dropVProp vi pi }
    | .prop key _ (.edge eid) =>
      if let some ei := g.edgeIdx? eid then
        modify fun s => { s with graph := s.graph.dropEdgeProp ei key }
    | .prop key _ (.vprop pid _ _ _) =>
      if let some (vi, pi) := g.vpIndex.get? (idKey pid) then
        modify fun s => { s with graph := s.graph.dropMetaProp vi pi key }
    | _ => pure ()
  return #[]

/-- Resolve a `mergeV` / `mergeE` criteria or option argument to a map of key-value pairs. -/
partial def evalMergeMap (a? : Option Arg) (t : Traverser) : M (Array (Value × Value)) := do
  match a? with
  | none => return #[]
  | some (.trav steps) =>
    match ← firstOf steps t with
    | none | some .null => return #[]
    | some (.map kvs) => return kvs
    | some v => throw s!"merge expected a Map, got {v.javaString}"
  | some a =>
    match ← argVal a with
    | .null => return #[]
    | .map kvs => return kvs
    | v => throw s!"merge expected a Map, got {v.javaString}"

/-- Find an `option(Merge.<name>, ...)` modulator on a merge step. -/
partial def findMergeOption (c : CStep) (name : String) : M (Option (Arg × String)) := do
  for m in c.mods do
    if m.name == "option" && m.args.size ≥ 2 then
      let tok ← argVal m.args[0]!
      if tok matches .token "Merge" _ then
        let .token _ n := tok | continue
        if n == name then
          let card ← match (m.args[2]? : Option Arg) with
            | some (Arg.enum ty cn) =>
              if mkToken ty cn matches .token "Cardinality" _ then pure cn else pure "default"
            | _ => pure "default"
          return some (m.args[1]!, card)
  return none

partial def mergeVertexMatches (v : VertexRec) (kvs : Array (Value × Value)) : Bool :=
  kvs.all fun (k, val) =>
    match k with
    | .token "T" "id" => idKey v.id == idKey val
    | .token "T" "label" => match val with | .str l => v.label == l | _ => false
    | .str key => v.props.any fun p => p.key == key && Value.javaEq p.value val
    | _ => false

partial def mergeVStep (c : CStep) (ts : Array Traverser) (start : Bool) : M (Array Traverser) := do
  requireWritable "mergeV"
  let onCreateOpt ← findMergeOption c "onCreate"
  let onMatchOpt ← findMergeOption c "onMatch"
  let handle (tOpt : Option Traverser) : M (Array Traverser) := do
    let t := tOpt.getD (Traverser.fresh .null)
    let search ← match c.args[0]? with
      | some a => evalMergeMap (some a) t
      | none =>
        match t.obj with
        | .map kvs => pure kvs
        | _ => pure #[]
    let g ← graph
    let matched := g.vertices.filter fun v => mergeVertexMatches v search
    if !matched.isEmpty then
      let mut out := #[]
      for v in matched do
        let vObj := Value.vertex v.id
        if let some (omArg, card) := onMatchOpt then
          let omKvs ← evalMergeMap (some omArg) (t.ext vObj)
          for (k, val) in omKvs do
            match k with
            | .token "T" "id" => throw "onMatch cannot update T.id"
            | .token "T" "label" => throw "onMatch cannot update T.label"
            | _ => applyPropKV vObj card k val
        out := out.push (match tOpt with | some t0 => t0.ext vObj | none => Traverser.fresh vObj)
      return out
    else
      let ocKvs ← match onCreateOpt with
        | some (ocArg, _) => evalMergeMap (some ocArg) t
        | none => pure #[]
      -- Combine search + onCreate (onCreate overrides/extends search)
      let mut combined := search
      for (k, val) in ocKvs do
        combined := (combined.filter fun (k0, _) => !Value.javaEq k0 k).push (k, val)
      let g ← graph
      let (id, g) ← match combined.find? (fun (k, _) => k matches .token "T" "id") with
        | some (_, idv) => pure (idv, g)
        | none => pure g.freshId
      let label ← match combined.find? (fun (k, _) => k matches .token "T" "label") with
        | some (_, .str l) => pure l
        | some (_, _) => throw "T.label must be a String"
        | none => pure "vertex"
      match g.addVertex id label with
      | .ok g' => modify fun s => { s with graph := g' }
      | .error e => throw e
      let vObj := Value.vertex id
      let card := (onCreateOpt.map Prod.snd).getD "default"
      for (k, val) in combined do
        match k with
        | .token "T" "id" | .token "T" "label" => pure ()
        | _ => applyPropKV vObj card k val
      return #[match tOpt with | some t0 => t0.ext vObj | none => Traverser.fresh vObj]
  if start then handle none
  else concatMapM ts fun t => handle (some t)

partial def mergeEdgeMatches (g : Graph) (e : EdgeRec) (kvs : Array (Value × Value)) : Bool :=
  kvs.all fun (k, val) =>
    match k with
    | .token "T" "id" => idKey e.id == idKey val
    | .token "T" "label" => match val with | .str l => e.label == l | _ => false
    | .token "Direction" "OUT" =>
      match g.vertices[e.outV]? with
      | some v => idKey v.id == idKey (match val with | .vertex vid => vid | x => x)
      | none => false
    | .token "Direction" "IN" =>
      match g.vertices[e.inV]? with
      | some v => idKey v.id == idKey (match val with | .vertex vid => vid | x => x)
      | none => false
    | .str key => e.props.any fun (pk, pv) => pk == key && Value.javaEq pv val
    | _ => false

partial def resolveMergeEndpoint (dirTok : String) (optName : String) (c : CStep)
    (combined : Array (Value × Value)) (t : Traverser) : M Nat := do
  let fromMap := combined.find? fun (k, _) => k matches .token "Direction" _ && (match k with | .token _ d => d == dirTok | _ => false)
  let vVal ← match fromMap with
    | some (_, .token "Merge" _) =>
      match ← findMergeOption c optName with
      | some (arg, _) => endpoint arg t
      | none => throw s!"Missing {optName} endpoint for mergeE"
    | some (_, v) => pure (match v with | .vertex _ => v | id => .vertex id)
    | none =>
      match ← findMergeOption c optName with
      | some (arg, _) => endpoint arg t
      | none =>
        match t.obj with
        | .vertex _ => pure t.obj
        | _ => throw s!"Out/In Vertex not specified for mergeE ({optName})"
  let g ← graph
  let some vi := g.vertexIdx? (← idOf vVal) | throw s!"Vertex not found for mergeE ({optName})"
  return vi

partial def mergeEStep (c : CStep) (ts : Array Traverser) (start : Bool) : M (Array Traverser) := do
  requireWritable "mergeE"
  let onCreateOpt ← findMergeOption c "onCreate"
  let onMatchOpt ← findMergeOption c "onMatch"
  let handle (tOpt : Option Traverser) : M (Array Traverser) := do
    let t := tOpt.getD (Traverser.fresh .null)
    let search ← match c.args[0]? with
      | some a => evalMergeMap (some a) t
      | none =>
        match t.obj with
        | .map kvs => pure kvs
        | _ => pure #[]
    -- Resolve Merge.outV / Merge.inV placeholders inside search if present
    let mut resolvedSearch : Array (Value × Value) := #[]
    for (k, val) in search do
      match k, val with
      | .token "Direction" "OUT", .token "Merge" "outV" =>
        if let some (arg, _) ← findMergeOption c "outV" then
          resolvedSearch := resolvedSearch.push (k, ← endpoint arg t)
        else resolvedSearch := resolvedSearch.push (k, val)
      | .token "Direction" "IN", .token "Merge" "inV" =>
        if let some (arg, _) ← findMergeOption c "inV" then
          resolvedSearch := resolvedSearch.push (k, ← endpoint arg t)
        else resolvedSearch := resolvedSearch.push (k, val)
      | _, _ => resolvedSearch := resolvedSearch.push (k, val)
    let g ← graph
    let matched := g.edges.filter fun e => mergeEdgeMatches g e resolvedSearch
    if !matched.isEmpty then
      let mut out := #[]
      for e in matched do
        let eObj := Value.edge e.id
        if let some (omArg, card) := onMatchOpt then
          let omKvs ← evalMergeMap (some omArg) (t.ext eObj)
          for (k, val) in omKvs do
            match k with
            | .token "T" "id" | .token "T" "label" | .token "Direction" _ =>
              throw "onMatch cannot update edge id, label, or endpoints"
            | _ => applyPropKV eObj card k val
        out := out.push (match tOpt with | some t0 => t0.ext eObj | none => Traverser.fresh eObj)
      return out
    else
      let ocKvs ← match onCreateOpt with
        | some (ocArg, _) => evalMergeMap (some ocArg) t
        | none => pure #[]
      let mut combined := resolvedSearch
      for (k, val) in ocKvs do
        combined := (combined.filter fun (k0, _) => !Value.javaEq k0 k).push (k, val)
      let outV ← resolveMergeEndpoint "OUT" "outV" c combined t
      let inV ← resolveMergeEndpoint "IN" "inV" c combined t
      let g ← graph
      let (id, g) ← match combined.find? (fun (k, _) => k matches .token "T" "id") with
        | some (_, idv) => pure (idv, g)
        | none => pure g.freshId
      let label ← match combined.find? (fun (k, _) => k matches .token "T" "label") with
        | some (_, .str l) => pure l
        | some (_, _) => throw "T.label must be a String"
        | none => pure "edge"
      match g.addEdge id label outV inV with
      | .ok g' => modify fun s => { s with graph := g' }
      | .error e => throw e
      let eObj := Value.edge id
      for (k, val) in combined do
        match k with
        | .token "T" "id" | .token "T" "label" | .token "Direction" _ => pure ()
        | _ => applyPropKV eObj "default" k val
      return #[match tOpt with | some t0 => t0.ext eObj | none => Traverser.fresh eObj]
  if start then handle none
  else concatMapM ts fun t => handle (some t)

-- ### The step table

partial def listOpStep (c : CStep) (ts : Array Traverser) : M (Array Traverser) :=
  concatMapM ts fun t => do
    if t.obj matches .null then throw s!"Incoming traverser for {c.name} step can't be null"
    let isMapIn := t.obj matches .map _
    if !isMapIn || c.name != "merge" then discard <| collOf t.obj c.name
    let arg ← collArg c.args[0]! t c.name (c.name == "merge" && isMapIn)
    if let .map a := t.obj then
      if let .map b := arg then
        return #[t.ext (.map (b.foldl (fun m (k, v) => Value.mapPut m k v) a))]
      else
        throw s!"merge step expected provided argument to evaluate to a Map, encountered {← toStr arg}"
    if arg matches .map _ then
      throw "step type mismatch: expected argument to be Iterable but got Map"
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

partial def adjNavStep (c : CStep) (ts : Array Traverser) : M (Array Traverser) := do
  let labels ← edgeLabels c.args
  let dir := if c.name.startsWith "out" then "OUT" else if c.name.startsWith "in" then "IN" else "BOTH"
  let edges := c.name.endsWith "E"
  concatMapM ts fun t => do return (← adjacent t.obj dir labels edges).map t.ext

partial def edgeEndStep (c : CStep) (ts : Array Traverser) : M (Array Traverser) :=
  concatMapM ts fun t => do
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

partial def rangeLimitStep (c : CStep) (isLocal : Bool) (sargs : Array Arg)
    (ts : Array Traverser) : M (Array Traverser) := do
  let nums ← sargs.mapM argNat
  let (lo, hi, isTail) : Int × Int × Bool := match c.name, nums with
    | "range", #[a, b] => (a, b, false)
    | "limit", #[n] => (0, n, false)
    | "skip", #[n] => (n, -1, false)
    | "tail", #[n] => (n, 0, true)
    | "tail", #[] => (1, 0, true)
    | _, _ => (0, -1, false)
  if isLocal then
    concatMapM ts fun t => do
      let r := if isTail then
          match t.obj with
          | .list xs | .set xs => rangeLocal t.obj (Int.ofNat xs.size - lo) (Int.ofNat xs.size) (lo == 1)
          | .map kvs => rangeLocal t.obj (Int.ofNat kvs.size - lo) (Int.ofNat kvs.size) false
          | v => some v
        else rangeLocal t.obj lo hi (c.name != "skip")
      return (r.map t.ext).toArray
  else
    let flat := ts.foldl (fun acc t => acc ++ (Array.replicate t.bulk { t with bulk := 1 })) #[]
    if isTail then
      let n := flat.size
      return flat.extract (n - min lo.toNat n) n
    return rangeOf flat lo hi

partial def numericStep (name : String) (isLocal : Bool) (ts : Array Traverser) : M (Array Traverser) := do
  if isLocal then
    concatMapM ts fun t => do
      let xs := match t.obj with
        | .list xs | .set xs => xs
        | v => #[v]
      match ← numericReduce name xs false with
      | some v => return #[t.ext v]
      | none => return #[]
  else
    match ← numericReduce name (expand ts) true with
    | some v => return #[Traverser.fresh v]
    | none => return #[]

partial def aggregateStep (c : CStep) (isLocal : Bool) (sargs : Array Arg)
    (ts : Array Traverser) : M (Array Traverser) := do
  let key ← argStr sargs[0]!
  let op := (← get).seOps.find? (·.1 == key) |>.map (·.2)
  if op == some "assign" && !isLocal then
    let mut vals := #[]
    for t in ts do
      if let some v ← byProj c.bys[0]? t then
        for _ in [0:t.bulk] do vals := vals.push v
    setSideEffect key (.list vals)
    return ts
  for t in ts do
    let some v ← byProj c.bys[0]? t | continue
    for _ in [0:t.bulk] do
      let cur := (← sideEffect? key).getD (.list #[])
      match op with
      | some o => setSideEffect key (← opApply o cur v)
      | none => match cur with
        | .list xs =>
          match xs.findIdx? (Value.javaEq v) with
          | some i =>
            let j := (xs.extract i xs.size).findIdx? (!Value.javaEq v ·) |>.map (· + i) |>.getD xs.size
            setSideEffect key (.list (xs.insertIdx! j v))
          | none => setSideEffect key (.list (xs.push v))
        | .set xs => setSideEffect key (.set (Value.setInsert xs v))
        | other => setSideEffect key (← opApply "addAll" other (.list #[v]))
  return ts

partial def collPredStep (c : CStep) (ts : Array Traverser) : M (Array Traverser) := do
  if c.args.isEmpty then return #[]
  let some p ← argPred? c.args[0]! | throw s!"{c.name}() requires a predicate"
  ts.filterM fun t => do
    match t.obj with
    | .list xs | .set xs =>
      match c.name with
      | "all" => return xs.all p.holds
      | "any" => return xs.any p.holds
      | _ => return !xs.any p.holds
    | _ => return false

@[nospecialize, noinline] partial def applyStepExtra (c : CStep) (ts : Array Traverser) (start : Bool) : M (Array Traverser) := do
  let perT (f : Traverser → M (Array Traverser)) : M (Array Traverser) := concatMapM ts f
  let mapT (f : Traverser → M Value) : M (Array Traverser) := ts.mapM fun t => do return t.ext (← f t)
  let (isLocal, sargs) := scopeArgs c.args
  if ["toUpper", "toLower", "length", "trim", "lTrim", "rTrim", "replace", "split", "substring"].contains c.name then
    return ← mapT fun t => strMap isLocal t (stringStep c.name sargs) c.name
  match c.name with
  | "reverse" => mapT fun t => do
      match t.obj with
      | .list xs => return .list xs.reverse
      | .set xs => return .list xs.reverse
      | .path os => return .list (os.map (·.1)).reverse
      | .str s => return .str (String.mk s.toList.reverse)
      | .null => return .null
      | v => return v
  | "asString" => mapT fun t => strMap isLocal t fun v => do
      match v with
      | .null => return .null
      | v => return .str (← toStr v)
  | "concat" => perT fun t => do
      let base ← match t.obj with
        | .str s => pure s
        | .null => pure ""
        | v => throw s!"String concat() can only take string as argument, encountered {← toStr v}"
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
    listOpStep c ts
  | "conjoin" =>
    let sep ← argStr c.args[0]!
    perT fun t => do
      let xs ← collOf t.obj "conjoin"
      let parts := xs.filter (!· matches .null) |>.map Value.javaString
      return #[t.ext (.str (sep.intercalate parts.toList))]
  | "all" | "any" | "none" =>
    collPredStep c ts
  -- dates
  | "asDate" => mapT fun t => do
      match t.obj with
      | .str s => match parseDateTime s with
        | .ok ms => return .date ms
        | .error _ => throw s!"Can't parse {s} as Date."
      | .num (.int _ v) => return .date v
      | .num n =>
        if n.toRat.2 != 1 then throw s!"Can't parse {n.toJavaString} as Date."
        return .date n.toRat.1
      | .date ms => return .date ms
      | v => throw s!"Can't parse {← toStr v} as Date."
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
      if let .date a := t.obj then
        match other with
        | .date b => return .num (.int .long ((a - b) / 1000))
        | .null => return .num (.int .long (a / 1000))
        | _ => throw s!"dateDiff accepts Date only, encountered {t.obj.javaString}"
      else
        throw s!"dateDiff accepts Date only, encountered {t.obj.javaString}"
  -- writes
  | "addV" =>
    requireWritable "addV"
    let mk (t : Option Traverser) : M (Array Traverser) := do
      let label ← match c.args[0]? with
        | some (Arg.trav steps) => do
          match ← firstOf steps (t.getD (Traverser.fresh .null)) with
          | some (.str s) => pure s
          | some .null => pure "vertex"
          | none => return #[]
          | some v => throw s!"addV() label must be a string, got {v.javaString}"
        | some a =>
          match ← argVal a with
          | .str s => pure s
          | .null => pure "vertex"
          | v => throw s!"addV() label must be a string, got {v.javaString}"
        | none => pure "vertex"
      let n := match t with | some t0 => t0.bulk | none => 1
      let mut out := #[]
      for _ in [0:n] do
        let g ← graph
        let (id, g) := g.freshId
        match g.addVertex id label with
        | .ok g => set { (← get) with graph := g }
        | .error e => throw e
        let v := Value.vertex id
        out := out.push (match t with
          | some t0 => { t0.ext v with bulk := 1 }
          | none => Traverser.fresh v)
      return out
    if start then mk none
    else concatMapM ts fun t => mk (some t)
  | "addE" =>
    requireWritable "addE"
    let mkE (t : Option Traverser) : M (Array Traverser) := do
      let t0 := t.getD (Traverser.fresh .null)
      let label ← match c.args[0]? with
        | some (Arg.trav steps) => do
          match ← firstOf steps t0 with
          | some (.str s) => pure s
          | none => return #[]
          | some v => throw s!"addE() label must be a string, got {v.javaString}"
        | some a => argStr a
        | none => throw "addE() requires an edge label"
      let fromV ← match c.mod? "from" with
        | some f => endpoint f.args[0]! t0
        | none => pure t0.obj
      let toV ← match c.mod? "to" with
        | some f => endpoint f.args[0]! t0
        | none => pure t0.obj
      let n := match t with | some t0 => t0.bulk | none => 1
      let mut out := #[]
      for _ in [0:n] do
        let g ← graph
        let (id, g) := g.freshId
        let some o := g.vertexIdx? (← idOf fromV) | throw "Out Vertex not specified"
        let some i := g.vertexIdx? (← idOf toV) | throw "In Vertex not specified"
        match g.addEdge id label o i with
        | .ok g => set { (← get) with graph := g }
        | .error e => throw e
        out := out.push (match t with
          | some t0 => { t0.ext (.edge id) with bulk := 1 }
          | none => Traverser.fresh (.edge id))
      return out
    if start then mkE none
    else concatMapM ts fun t => mkE (some t)
  | "property" =>
    for t in ts do propertyStep c t
    return ts
  | "drop" => dropStep ts
  | "mergeV" => mergeVStep c ts start
  | "mergeE" => mergeEStep c ts start
  | "call" => callStep c ts start
  | "shortestPath" => shortestPathStep c ts
  | "connectedComponent" => connectedComponentStep c ts
  | n => throw s!"unsupported step {n}()"


@[nospecialize, noinline] partial def applyStepFlow (c : CStep) (ts : Array Traverser) (start : Bool) : M (Array Traverser) := do
  let perT (f : Traverser → M (Array Traverser)) : M (Array Traverser) := concatMapM ts f
  let mapT (f : Traverser → M Value) : M (Array Traverser) := ts.mapM fun t => do return t.ext (← f t)
  let filterT (f : Traverser → M Bool) : M (Array Traverser) := ts.filterM f
  let (isLocal, sargs) := scopeArgs c.args
  match c.name with
  | "select" =>
    -- select(Column), select(traversal), select(pop?, keys..)
    match c.args with
    | #[.enum ty n] =>
      match mkToken ty n with
      | .token "Column" col => perT fun t => return ((columnOf col t.obj).map t.ext).toArray
      | _ => throw "unsupported select()"
    | #[.trav steps] | #[.enum _ _, .trav steps] => perT fun t => do
        let pop := match c.args[0]! with
          | .enum ty n => match mkToken ty n with
            | .token "Pop" p => p
            | _ => "last"
          | _ => "last"
        let some k ← firstOf steps t | return #[]
        let v ← if let .map kvs := t.obj then
            pure (Value.mapGet? kvs k)
          else if let .str s := k then
            scopeValue pop t s
          else pure none
        let some v := v | return #[]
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
  | "not" => filterT fun t => do
      modify fun st => { st with negated := st.negated + 1 }
      let r ← tryCatch (do pure (some (← testArg c.args[0]! t))) fun e =>
        if e == "GremlinTypeError" then pure none else throw e
      modify fun st => { st with negated := st.negated - 1 }
      return match r with
        | some b => !b
        | none => false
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
    if c.args.size ≥ 2 then
      let opts : Array (Arg × Option Arg) := #[(.lit (.bool true), c.args[1]?),
        (.enum "Pick" "none", match c.args[2]? with | some a => some a | none => some (.trav #[]))]
      branchGlobal opts ts (fun k t => do
        match k with
        | .lit (.bool true) => testArg c.args[0]! t
        | _ => return false) false
    else
      let keyOf (t : Traverser) : M (Option Value) := match c.args[0]! with
        | .trav steps => firstOf steps t
        | a => proj #[a] t
      let opts := c.mods.filter (·.name == "option") |>.map fun o => (o.args[0]!, o.args[1]?)
      branchGlobal opts ts (optionMatcher keyOf) false
  | "branch" =>
    let keyOf (t : Traverser) : M (Option Value) := match c.args[0]! with
      | .trav steps => firstOf steps t
      | a => proj #[a] t
    let opts := c.mods.filter (·.name == "option") |>.map fun o => (o.args[0]!, o.args[1]?)
    branchGlobal opts ts (optionMatcher keyOf) true
  | "repeat" => repeatStep c ts
  | "dedup" =>
    if isLocal then
      mapT fun t => do
        match t.obj with
        | .list xs => return .set (xs.foldl Value.setInsert #[])
        | .set xs => return .set xs
        | v => return v
    else
      let labels := labelArgs sargs
      let st0 ← get
      let mut seen : Std.HashSet String := match c.uid with
        | some u => (st0.dedupSeen.find? (·.1 == u)).map (·.2) |>.getD {}
        | none => {}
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
        let hk := key.hashKey
        if seen.contains hk then continue
        seen := seen.insert hk
        out := out.push { t with bulk := 1 }
      if let some u := c.uid then
        modify fun st => { st with dedupSeen := (st.dedupSeen.filter (·.1 != u)).push (u, seen) }
      return out
  | "range" | "limit" | "skip" | "tail" =>
    rangeLimitStep c isLocal sargs ts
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
    numericStep c.name isLocal ts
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
    aggregateStep c isLocal sargs ts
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
    perT fun t => do return ((← mathEval e c t).map t.ext).toArray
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
    -- java.util.Random seeded by SeedStrategy (CoinStep)
    let mut rng := JavaRandom.init ((← get).seed.getD 0)
    let mut out := #[]
    for t in ts do
      let mut nb := 0
      for _ in [0:t.bulk] do
        let (d, r) := JavaRandom.nextDouble rng
        rng := r
        if pr ≥ d then nb := nb + 1
      if nb > 0 then out := out.push { t with bulk := nb }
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
  | _ => applyStepExtra c ts start

@[nospecialize, noinline] partial def applyStep (c : CStep) (ts : Array Traverser) (start : Bool) : M (Array Traverser) := do
  let perT (f : Traverser → M (Array Traverser)) : M (Array Traverser) := concatMapM ts f
  let mapT (f : Traverser → M Value) : M (Array Traverser) := ts.mapM fun t => do return t.ext (← f t)
  let filterT (f : Traverser → M Bool) : M (Array Traverser) := ts.filterM f
  match c.name with
  | "identity" | "as" => return ts
  | "barrier" =>
    let isNorm ← match c.args[0]? with
      | some a => do pure ((← argVal a) matches .token _ "normSack")
      | none => pure false
    if isNorm then
      let total := ts.foldl (fun acc t => match t.sack with
        | some (.num n) => acc + n.toFloat * Float.ofNat t.bulk
        | _ => acc) 0.0
      return ts.map fun t => match t.sack with
        | some (.num n) => { t with sack := some (.num (.double (n.toFloat / total))) }
        | _ => t
    -- traversers merge at a barrier; with a sack operator their sacks are merged
    let bulkOn := (← get).bulk
    match (← get).sackMerge with
    | none => return ts
    | some op =>
      let mut out : Array Traverser := #[]
      let mut idx : Std.HashMap String Nat := {}
      for t in ts do
        let k := t.obj.hashKey
        match idx.get? k with
        | some i =>
          let u := out[i]!
          let merged ← match u.sack, t.sack with
            | some a, some b => do pure (some (← opApply op a b))
            | a, _ => pure a
          out := out.set! i { u with sack := merged, bulk := if bulkOn then u.bulk + t.bulk else 1 }
        | none =>
          idx := idx.insert k out.size
          out := out.push t
      return out
  | "V" | "E" =>
    let els ← elementsById (c.name == "V") c.args
    if start then spawn els
    else perT fun t => return els.map t.ext
  | "inject" =>
    let vals ← c.args.mapM argVal
    let vals := if c.args.isEmpty then #[] else vals
    let fresh ← spawn vals
    if (← get).depth > 0 then return ts ++ fresh
    return fresh ++ ts
  | "union" =>
    if start then
      concatMapM c.args fun a => match a with
        | .trav steps => EvalCtx.runSteps (compile steps) #[] true
        | _ => return #[]
    else
      let branches := c.args.filterMap travOf?
      -- per traverser (branch-major), except branches with barriers, which see all traversers
      let mut out := #[]
      for t in ts do
        for b in branches do
          if !isGlobalBranch b then out := out ++ (← run b t)
      for b in branches do
        if isGlobalBranch b then out := out ++ (← runMany b ts)
      return out
  | "out" | "in" | "both" | "outE" | "inE" | "bothE" =>
    adjNavStep c ts
  | "toDir" | "toEDir" =>
    let dir := match ← argVal c.args[0]! with
      | .token _ d => d
      | _ => "OUT"
    let labels ← edgeLabels (c.args.extract 1 c.args.size)
    perT fun t => do return (← adjacent t.obj dir labels (c.name == "toEDir")).map t.ext
  | "outV" | "inV" | "bothV" | "otherV" =>
    edgeEndStep c ts
  | "has" => filterT (hasStep c.args)
  | "hasNot" => filterT fun t => do return !(← hasStep #[c.args[0]!] t)
  | "hasLabel" => filterT fun t => do
      if !(t.obj.isElement || t.obj matches .prop ..) then return false
      matchAny c.args (.str (← labelOf t.obj))
  | "hasId" => filterT fun t => do
      if !t.obj.isElement then return false
      matchAny c.args (← idOf t.obj) (ids := true)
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
      | some p => match p.test t.obj with
        | some b => return b
        | none => if (← get).negated > 0 then throw "GremlinTypeError" else return false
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
        | none => return false
      let simple := (vals.zipIdx).all fun (v, j) => !(vals.extract 0 j).any (Value.javaEq v)
      return if c.name == "simplePath" then simple else !simple
  | _ => applyStepFlow c ts start

end WithEval

/-- Run steps over traversers; `start` marks the beginning of a root/`g.` traversal. -/
partial def runSteps (cs : Array CStep) (ts : Array Traverser) (start : Bool) : M (Array Traverser) :=
  letI : EvalCtx := ⟨runSteps⟩
  do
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
    let mode := (← get).pathMode
    if mode < 2 then
      -- only labelled path entries are observable
      ts := ts.map fun t => { t with path := t.path.filter (!·.2.isEmpty) }
      if ts.size > 1000 then ts := bulkMerge ts
    burn (ts.size + 1)
  return ts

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
def evalTraversal (t : Traversal) : M (Array Value) :=
  letI : EvalCtx := ⟨runSteps⟩
  do
  -- withSideEffect values take precedence over the empty declarations
  let cs := compile t.steps
  let (cfg, rest) := cs.partition fun c => ["withSideEffect", "withSack", "withStrategies",
    "withoutStrategies", "withBulk", "withPath", "with", "withComputer"].contains c.name
  for c in cfg do configure c
  declareSideEffects t.steps
  modify fun st => { st with pathMode := pathMode t.steps }
  let ts ← runSteps rest #[] true
  return expand ts

end CypherLean.Gremlin
