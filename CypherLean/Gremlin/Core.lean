import CypherLean.Gremlin.Syntax
import CypherLean.Gremlin.Graph
import Std.Data.HashSet

/-!
# Evaluator state, predicates and element access

Shared machinery for `Semantics`: traversers, the evaluation monad, the
ternary predicate logic of TinkerPop 3.6+ (`P`/`TextP` over comparability), and
reading labels and properties of elements from the graph.
-/

namespace CypherLean.Gremlin

/-- A traverser: the current object with its bulk, path, loop counters and sack. -/
structure Traverser where
  obj : Value
  bulk : Nat := 1
  path : Array (Value × Array String) := #[]
  loops : List (String × Nat) := []
  sack : Option Value := none
  deriving Inhabited

namespace Traverser

def ext (t : Traverser) (v : Value) : Traverser :=
  { t with obj := v, path := t.path.push (v, #[]) }

def addLabels (t : Traverser) (ls : Array String) : Traverser :=
  if ls.isEmpty then t
  else match t.path.back? with
    | some (o, _) =>
      if Value.javaEq o t.obj then
        { t with path := t.path.modify (t.path.size - 1) (fun (o, l) => (o, l ++ ls)) }
      else { t with path := t.path.push (t.obj, ls) }
    | none => { t with path := #[(t.obj, ls)] }

/-- A fresh traverser for a reducing step's result. -/
def fresh (v : Value) : Traverser := { obj := v, path := #[(v, #[])] }

end Traverser

/-- `SubgraphStrategy` filters, as anonymous traversals. -/
structure Subgraph where
  vertices : Option (Array Step) := none
  edges : Option (Array Step) := none
  vertexProperties : Option (Array Step) := none
  checkAdjacentVertices : Bool := true
  deriving Inhabited

structure St where
  graph : Graph
  params : Array (String × Value) := #[]
  /-- side-effect values, and their reducing operators (`withSideEffect(k, v, op)`) -/
  sideEffects : Array (String × Value) := #[]
  seOps : Array (String × String) := #[]
  sackInit : Option Arg := none
  sackMerge : Option String := none
  writable : Bool := false
  subgraph : Option Subgraph := none
  partition : Option (String × Array Value) := none
  productiveBy : Bool := false
  seed : Option Nat := none
  fuel : Nat := 2000000
  counter : Nat := 0
  dedupSeen : Array (String × Std.HashSet String) := #[]
  /-- nesting depth of child traversals (0 at the root) -/
  depth : Nat := 0
  /-- whether traversers must carry paths (otherwise equal traversers are bulked) -/
  pathMode : Nat := 2
  /-- inside `not()`: comparison errors propagate instead of filtering -/
  negated : Nat := 0
  bulk : Bool := true
  deriving Inhabited

abbrev M := StateT St (Except String)

def burn (n : Nat := 1) : M Unit := do
  let s ← get
  if s.fuel < n then throw "evaluation limit exceeded"
  set { s with fuel := s.fuel - n }

/-! ## java.util.Random (for `SeedStrategy`) -/

def JavaRandom.mask : Nat := 2 ^ 48 - 1

def JavaRandom.init (seed : Nat) : Nat := (seed ^^^ 0x5DEECE66D) &&& JavaRandom.mask

def JavaRandom.next (s : Nat) (bits : Nat) : Nat × Nat :=
  let s := (s * 0x5DEECE66D + 0xB) &&& JavaRandom.mask
  (s >>> (48 - bits), s)

def JavaRandom.nextDouble (s : Nat) : Float × Nat :=
  let (a, s) := JavaRandom.next s 26
  let (b, s) := JavaRandom.next s 27
  (Float.ofNat ((a <<< 27) + b) / 9007199254740992.0, s)

/-! ## Enums -/

/-- The enum type of a bare constant. -/
def enumType (name : String) : String :=
  match name with
  | "label" | "id" | "key" | "value" => "T"
  | "asc" | "desc" | "shuffle" | "incr" | "decr" => "Order"
  | "local" | "global" => "Scope"
  | "keys" | "values" => "Column"
  | "first" | "last" | "all" | "mixed" => "Pop"
  | "IN" | "OUT" | "BOTH" | "from_" | "to" => "Direction"
  | "normSack" => "Barrier"
  | "sum" | "minus" | "mult" | "div" | "min" | "max" | "addAll" | "assign" | "and" | "or" => "Operator"
  | "single" | "list" | "set" => "Cardinality"
  | "onCreate" | "onMatch" | "outV" | "inV" => "Merge"
  | "tokens" | "ids" | "labels" | "indexer" | "array" | "map" => "WithOptions"
  | "second" | "minute" | "hour" | "day" => "DT"
  | "none" | "any" => "Pick"
  | _ => ""

def mkToken (ty name : String) : Value :=
  let ty := if ty == "" then enumType name else ty
  let name := match ty, name with
    | "Direction", "from_" => "OUT"
    | "Direction", "to" => "IN"
    | "Order", "incr" => "asc"
    | "Order", "decr" => "desc"
    | _, n => n
  .token ty name

def Value.isDirection : Value → Bool
  | .token "Direction" _ => true
  | _ => false

/-! ## Predicates -/

def tand : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def tor : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def cmpTest (op : String) (v a : Value) : Option Bool :=
  match op with
  | "eq" => some (Value.eqC v a)
  | "neq" => some (!Value.eqC v a)
  | _ =>
    -- NaN and nulls: only eq/neq are defined, except null ≤ null
    match Value.cmpC v a with
    | none => none
    | some o =>
      let isNaN := fun (x : Value) => match x with | .num n => n.isNaN | _ => false
      if isNaN v || isNaN a then none
      else if (v matches .null) || (a matches .null) then
        if (v matches .null) && (a matches .null) then
          some (op == "lte" || op == "gte") else none
      else match op with
        | "lt" => some (o == .lt)
        | "lte" => some (o != .gt)
        | "gt" => some (o == .gt)
        | "gte" => some (o != .lt)
        | _ => none

/-- A tiny regular-expression matcher (Java `find` semantics) for `TextP.regex`. -/
partial def regexFind (pat : String) (s : String) : Bool :=
  let t := s.toList.toArray
  let alts := pat.splitOn "|"
  alts.any fun alt =>
    let anchored := alt.startsWith "^"
    let body := if anchored then alt.drop 1 else alt
    let starts := if anchored then [0] else List.range (t.size + 1)
    starts.any fun st => regexFind.matchAlt body t st
where
  matchAlt (body : String) (t : Array Char) (st : Nat) : Bool :=
    let p := body.toList.toArray
    let rec go (pi ti : Nat) : Bool :=
      if pi ≥ p.size then true
      else if p[pi]! == '$' && pi + 1 == p.size then ti == t.size
      else
        let (atomEnd, test) : Nat × (Char → Bool) :=
          if p[pi]! == '\\' && pi + 1 < p.size then
            let c := p[pi+1]!
            (pi + 2, match c with
              | 'd' => Char.isDigit | 'w' => fun x => x.isAlphanum || x == '_'
              | 's' => Char.isWhitespace | 'D' => fun x => !x.isDigit
              | 'W' => fun x => !(x.isAlphanum || x == '_') | 'S' => fun x => !x.isWhitespace
              | c => (· == c))
          else if p[pi]! == '[' then
            let rec close (j : Nat) : Nat := if j ≥ p.size || p[j]! == ']' then j else close (j + 1)
            let j := close (pi + 1)
            let neg := p[pi+1]? == some '^'
            let body := (p.extract (if neg then pi + 2 else pi + 1) j).toList
            let rec inSet (cs : List Char) (x : Char) : Bool :=
              match cs with
              | a :: '-' :: b :: rest => (a ≤ x && x ≤ b) || inSet rest x
              | a :: rest => a == x || inSet rest x
              | [] => false
            (j + 1, fun x => if neg then !inSet body x else inSet body x)
          else if p[pi]! == '.' then (pi + 1, fun _ => true)
          else let c := p[pi]!; (pi + 1, (· == c))
        let q := p[atomEnd]?
        if q == some '*' || q == some '+' then
          let minRep := if q == some '+' then 1 else 0
          let rec count (j : Nat) : Nat := if j < t.size && test t[j]! then count (j + 1) else j
          let maxEnd := count ti
          let rec tryFrom (e : Nat) : Bool :=
            if e < ti + minRep then false
            else if go (atomEnd + 1) e then true
            else if e == ti then false else tryFrom (e - 1)
          tryFrom maxEnd
        else if q == some '?' then
          (ti < t.size && test t[ti]! && go (atomEnd + 1) (ti + 1)) || go (atomEnd + 1) ti
        else
          ti < t.size && test t[ti]! && go atomEnd (ti + 1)
    go 0 st

def textTest (op : String) (v a : Value) : Option Bool :=
  match v, a with
  | .str s, .str x =>
    match op with
    | "containing" => some ((s.splitOn x).length > 1 || x.isEmpty)
    | "notContaining" => some !((s.splitOn x).length > 1 || x.isEmpty)
    | "startingWith" => some (s.startsWith x)
    | "notStartingWith" => some !(s.startsWith x)
    | "endingWith" => some (s.endsWith x)
    | "notEndingWith" => some !(s.endsWith x)
    | "regex" => some (regexFind x s)
    | "notRegex" => some !(regexFind x s)
    | _ => none
  | _, _ => none

partial def Pred.test (p : Pred) (v : Value) : Option Bool :=
  match p with
  | .cmp op a => cmpTest op v a
  | .within vs => some (vs.any (Value.eqC v))
  | .without vs => some !(vs.any (Value.eqC v))
  | .between a b => tand (cmpTest "gte" v a) (cmpTest "lt" v b)
  | .inside a b => tand (cmpTest "gt" v a) (cmpTest "lt" v b)
  | .outside a b => tor (cmpTest "lt" v a) (cmpTest "gt" v b)
  | .text op a => textTest op v a
  | .and a b => tand (a.test v) (b.test v)
  | .or a b => tor (a.test v) (b.test v)
  | .not a => (a.test v).map (!·)

def Pred.holds (p : Pred) (v : Value) : Bool := (p.test v).getD false

/-! ## Element access -/

def graph : M Graph := return (← get).graph

def vertexRec (id : Value) : M VertexRec := do
  match (← graph).vertex? id with
  | some v => return v
  | none => throw s!"vertex {id.javaString} does not exist"

def edgeRec (id : Value) : M EdgeRec := do
  match (← graph).edge? id with
  | some e => return e
  | none => throw s!"edge {id.javaString} does not exist"

def vertexAt (i : Nat) : M Value := return .vertex ((← graph).vertices[i]!).id
def edgeAt (i : Nat) : M Value := return .edge ((← graph).edges[i]!).id

def labelOf (v : Value) : M String := do
  match v with
  | .vertex id => match (← graph).vertex? id with
    | some r => return r.label
    | none => return "vertex"
  | .edge id => return (← edgeRec id).label
  | .vprop _ k _ _ => return k
  | .prop k _ _ => return k
  | _ => throw s!"The provided traverser does not map to an element: {v.javaString}"

def idOf (v : Value) : M Value := do
  match v with
  | .vertex id | .edge id | .vprop id .. => return id
  | _ => throw s!"The provided traverser does not map to an element: {v.javaString}"

def vpropValue (vid : Value) (p : VProp) : Value := .vprop p.id p.key p.value (.vertex vid)

/-- All properties of an element, unfiltered by strategies. -/
def rawProps (v : Value) : M (Array Value) := do
  match v with
  | .vertex id => match (← graph).vertex? id with
    | some r => return r.props.map (vpropValue id)
    | none => return #[]
  | .edge id => return (← edgeRec id).props.map fun (k, x) => .prop k x v
  | .vprop id _ _ _ => match (← graph).vprop? id with
    | some p => return p.meta.map fun (k, x) => .prop k x v
    | none => return #[]
  | _ => return #[]

def propValueOf : Value → Value
  | .vprop _ _ x _ | .prop _ x _ => x
  | v => v

def propKeyOf : Value → String
  | .vprop _ k _ _ | .prop k _ _ => k
  | _ => ""

/-- The token projection `T.id` / `T.label` / `T.key` / `T.value`. -/
def tokenValue (name : String) (v : Value) : M Value := do
  match name with
  | "id" => idOf v
  | "label" => return .str (← labelOf v)
  | "key" => match v with
    | .vprop _ k _ _ | .prop k _ _ => return .str k
    | .entry k _ => return k
    | _ => throw "T.key requires a property"
  | "value" => match v with
    | .vprop _ _ x _ | .prop _ x _ => return x
    | .entry _ x => return x
    | _ => throw "T.value requires a property"
  | _ => throw s!"unknown token {name}"

def lookupParam (n : String) : M Value := do
  match (← get).params.find? (·.1 == n) with
  | some (_, v) => return v
  | none => throw s!"unbound parameter {n}"

def sideEffect? (k : String) : M (Option Value) := do
  return ((← get).sideEffects.find? (·.1 == k)).map (·.2)

def setSideEffect (k : String) (v : Value) : M Unit :=
  modify fun s => { s with sideEffects :=
    match s.sideEffects.findIdx? (·.1 == k) with
    | some i => s.sideEffects.set! i (k, v)
    | none => s.sideEffects.push (k, v) }

/-! ## Dates -/

def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := (if y ≥ 0 then y else y - 399) / 400
  let yoe := y - era * 400
  let mp := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Parse an ISO-8601 date-time (`2023-08-02T00:00:00Z`, offsets, optional time). -/
def parseDateTime (s : String) : Except String Int := do
  let s := s.trim
  let (datePart, rest) := match s.splitOn "T" with
    | [d, r] => (d, r)
    | _ => (s, "")
  let nums := fun (x : String) => (x.splitOn "-").filterMap String.toInt?
  let ymd := nums datePart
  let [y, mo, d] := ymd | throw s!"Can't parse {s} as a date"
  -- offset
  let (timePart, offsetMin) : String × Int :=
    if rest.endsWith "Z" then (rest.dropRight 1, 0)
    else
      let idx := rest.toList.findIdx? (fun c => c == '+' || c == '-')
      match idx with
      | some i =>
        let tp := String.mk (rest.toList.take i)
        let off := String.mk (rest.toList.drop i)
        let sign : Int := if off.startsWith "-" then -1 else 1
        let hm := (off.drop 1).splitOn ":"
        let h := (hm.headD "0").toInt?.getD 0
        let mi := (hm.getD 1 "0").toInt?.getD 0
        (tp, sign * (h * 60 + mi))
      | none => (rest, 0)
  let tparts := if timePart.isEmpty then [] else timePart.splitOn ":"
  let hh := (tparts.headD "0").toInt?.getD 0
  let mm := (tparts.getD 1 "0").toInt?.getD 0
  let secText := tparts.getD 2 "0"
  let (sec, ms) := match secText.splitOn "." with
    | [a, b] => (a.toInt?.getD 0, ((b ++ "000").take 3).toInt?.getD 0)
    | _ => (secText.toInt?.getD 0, 0)
  let days := daysFromCivil y mo d
  return ((days * 86400 + hh * 3600 + mm * 60 + sec - offsetMin * 60) * 1000 + ms)

end CypherLean.Gremlin
