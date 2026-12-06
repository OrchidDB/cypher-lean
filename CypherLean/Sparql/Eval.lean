import Std.Data.HashSet
import Std.Data.HashMap
import CypherLean.Sparql.Algebra
import CypherLean.Sparql.Functions

/-!
# Evaluation of the SPARQL algebra (section 18.5)

Multiset semantics over an RDF dataset. Solutions are association lists from
variable names to terms; multisets are arrays of solutions. Expression errors
are `none`. Non-deterministic functions (RAND, UUID, STRUUID, BNODE) draw on a
seeded generator in the evaluation state; NOW is fixed per query.
-/

namespace CypherLean.Sparql

open Functions

abbrev Triple := Term × Term × Term
abbrev Graph := Array Triple

structure Dataset where
  dflt : Graph := #[]
  named : List (String × Graph) := []
  deriving Inhabited

abbrev Sol := List (String × Term)

def Sol.get? (μ : Sol) (v : String) : Option Term := μ.lookup v

def Sol.compatible (a b : Sol) : Bool :=
  a.all fun (v, t) => match b.lookup v with | some u => u == t | none => true

def Sol.merge (a b : Sol) : Sol := a ++ b.filter (fun (v, _) => (a.lookup v).isNone)

def Sol.key (μ : Sol) : List (String × Term) := μ.mergeSort (fun a b => a.1 ≤ b.1)

structure Ctx where
  ds : Dataset
  active : Graph
  /-- Bindings of an enclosing EXISTS, substituted into patterns. -/
  outer : Sol := []
  base : String := ""
  now : Term

structure EState where
  counter : Nat := 0
  seed : UInt64 := 0x2545F4914F6CDD1D
  row : Nat := 0
  memo : List ((Nat × String) × Term) := []

abbrev EM := StateT EState (Except String)

def nextRandom : EM UInt64 := do
  let s ← get
  let x := s.seed
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  set { s with seed := x }
  return x

def freshCounter : EM Nat := do
  let s ← get
  set { s with counter := s.counter + 1 }
  return s.counter

def uuidString : EM String := do
  let a ← nextRandom
  let b ← nextRandom
  let hex := fun (x : UInt64) (n : Nat) => (List.range n).reverse.foldl (fun acc i =>
    acc.push ("0123456789abcdef".toList[((x >>> (4 * i).toUInt64) &&& 15).toNat]!)) ""
  let h1 := hex a 16
  let h2 := hex b 16
  let variant := "89ab".toList[(b >>> 62).toNat % 4]!
  return (h1.take 8) ++ "-" ++ (h1.drop 8).take 4 ++ "-4" ++ (h1.drop 13).take 3 ++ "-" ++
    String.singleton variant ++ (h2.take 3) ++ "-" ++ (h2.drop 4).take 12

/-! ## Graph matching -/

def matchPT (pt : PTerm) (t : Term) (μ : Sol) : Option Sol :=
  match pt with
  | .term u => if u == t then some μ else none
  | .var v => match μ.lookup v with
    | some u => if u == t then some μ else none
    | none => some ((v, t) :: μ)

def resolvePT (μ : Sol) : PTerm → Option Term
  | .term t => some t
  | .var v => μ.lookup v

def evalBgp (g : Graph) (ts : List (PTerm × PTerm × PTerm)) (seed : Sol) : Array Sol := Id.run do
  let mut sols : Array Sol := #[seed]
  for (s, p, o) in ts do
    let mut next : Array Sol := #[]
    for μ in sols do
      let s' := resolvePT μ s
      let p' := resolvePT μ p
      let o' := resolvePT μ o
      for (ts, tp, to) in g do
        if (s'.all (· == ts)) && (p'.all (· == tp)) && (o'.all (· == to)) then
          if let some μ1 := matchPT s ts μ then
            if let some μ2 := matchPT p tp μ1 then
              if let some μ3 := matchPT o to μ2 then
                next := next.push μ3
    sols := next
  return sols

def graphNodes (g : Graph) : Array Term := Id.run do
  let mut seen : Std.HashSet Term := {}
  let mut out := #[]
  for (s, _, o) in g do
    for n in [s, o] do
      unless seen.contains n do
        seen := seen.insert n
        out := out.push n
  return out

def dedupTerms (xs : Array Term) : Array Term := Id.run do
  let mut seen : Std.HashSet Term := {}
  let mut out := #[]
  for x in xs do
    unless seen.contains x do
      seen := seen.insert x
      out := out.push x
  return out

/-- Triples of a graph indexed by subject and by object, for path evaluation. -/
structure GIdx where
  out : Std.HashMap Term (Array Triple) := {}
  inn : Std.HashMap Term (Array Triple) := {}

def GIdx.ofGraph (g : Graph) : GIdx :=
  g.foldl (fun idx t =>
    { out := idx.out.insert t.1 ((idx.out.getD t.1 #[]).push t)
      inn := idx.inn.insert t.2.2 ((idx.inn.getD t.2.2 #[]).push t) }) {}

/-- Nodes reachable from `x` along path `p` (backwards when `inv`), as a multiset. -/
partial def reach (g : GIdx) (p : Path) (x : Term) (inv : Bool) : Array Term :=
  let outs := g.out.getD x #[]
  let ins := g.inn.getD x #[]
  match p with
  | .iri i =>
    if inv then ins.filterMap fun (s, q, _) => if q == .iri i then some s else none
    else outs.filterMap fun (_, q, o) => if q == .iri i then some o else none
  | .inv q => reach g q x (!inv)
  | .seq a b =>
    let (first, second) := if inv then (b, a) else (a, b)
    (reach g first x inv).foldl (fun acc y => acc ++ reach g second y inv) #[]
  | .alt a b => reach g a x inv ++ reach g b x inv
  | .zeroOrOne q => dedupTerms (#[x] ++ reach g q x inv)
  | .zeroOrMore q => closure g q #[x] inv
  | .oneOrMore q => closure g q (dedupTerms (reach g q x inv)) inv
  | .nps fwd bwd =>
    let notIn := fun (l : List String) (t : Term) => match t with
      | .iri i => !l.contains i | _ => true
    let forward := if !fwd.isEmpty || bwd.isEmpty then
        (if inv then ins.filterMap fun (s, q, _) => if notIn fwd q then some s else none
         else outs.filterMap fun (_, q, o) => if notIn fwd q then some o else none)
      else #[]
    let backward := if !bwd.isEmpty then
        (if inv then outs.filterMap fun (_, q, o) => if notIn bwd q then some o else none
         else ins.filterMap fun (s, q, _) => if notIn bwd q then some s else none)
      else #[]
    forward ++ backward
where
  closure (g : GIdx) (q : Path) (start : Array Term) (inv : Bool) : Array Term := Id.run do
    let mut seen : Std.HashSet Term := {}
    let mut out := #[]
    let mut todo := start.toList
    while !todo.isEmpty do
      match todo with
      | [] => break
      | y :: rest =>
        todo := rest
        if seen.contains y then continue
        seen := seen.insert y
        out := out.push y
        todo := (reach g q y inv).toList ++ todo
    return out

def evalPath (graph : Graph) (s : PTerm) (p : Path) (o : PTerm) (seed : Sol) : Array Sol := Id.run do
  let g := GIdx.ofGraph graph
  let sT := resolvePT seed s
  let oT := resolvePT seed o
  let mut pairs : Array (Term × Term) := #[]
  match sT, oT with
  | some x, _ =>
    for y in reach g p x false do
      if oT.all (· == y) then pairs := pairs.push (x, y)
  | none, some y =>
    for x in reach g p y true do pairs := pairs.push (x, y)
  | none, none =>
    for x in graphNodes graph do
      for y in reach g p x false do pairs := pairs.push (x, y)
  let mut out := #[]
  for (x, y) in pairs do
    if let some μ := matchPT s x seed then
      if let some μ' := matchPT o y μ then out := out.push μ'
  return out

/-! ## Expressions -/

def numTerm (n : Num) : Term := n.toTerm

def dtValue (t : Term) : Option DateTime :=
  match t.val? with | some (.dateTime d) => some d | some (.date d) => some d | _ => none

/-- Pure built-in functions over evaluated arguments. -/
def builtin (name : String) (args : List Term) (base : String) : Option Term :=
  match name, args with
  | "STR", [.iri i] => some (.str i)
  | "STR", [.lit lex _ _] => some (.str lex)
  | "LANG", [.lit _ _ l] => some (.str l)
  | "DATATYPE", [t] => t.datatype?.map .iri
  | "LANGMATCHES", [a, b] => do
    let (x, xl) ← strArg a
    let (y, yl) ← strArg b
    guard (xl.isEmpty && yl.isEmpty)
    some (Term.bool (langMatches x y))
  | "IRI", [.iri i] => some (.iri i)
  | "IRI", [t] => do
    let (s, l) ← strArg t
    guard l.isEmpty
    some (.iri (Iri.resolve base s))
  | "ABS", [t] | "CEIL", [t] | "FLOOR", [t] | "ROUND", [t] => do
    some (numFn name (← t.num?)).toTerm
  | "STRLEN", [t] => do let (s, _) ← strArg t; some (Term.int s.length)
  | "UCASE", [t] => do let (s, l) ← strArg t; some (mapStr t (String.map upperChar s) l)
  | "LCASE", [t] => do let (s, l) ← strArg t; some (mapStr t (String.map lowerChar s) l)
  | "ENCODE_FOR_URI", [t] => do let (s, _) ← strArg t; some (.str (encodeForUri s))
  | "CONTAINS", [a, b] => strPred a b fun x y => (findSub x.toList y.toList).isSome
  | "STRSTARTS", [a, b] => strPred a b fun x y => x.startsWith y
  | "STRENDS", [a, b] => strPred a b fun x y => x.endsWith y
  | "STRBEFORE", [a, b] => do
    let x ← strArg a
    let y ← strArg b
    guard (compatible x y)
    match findSub x.1.toList y.1.toList with
    | some i => some (if y.1.isEmpty && false then .str "" else mapStr a (x.1.take i) x.2)
    | none => some (.str "")
  | "STRAFTER", [a, b] => do
    let x ← strArg a
    let y ← strArg b
    guard (compatible x y)
    match findSub x.1.toList y.1.toList with
    | some i => some (mapStr a (x.1.drop (i + y.1.length)) x.2)
    | none => some (.str "")
  | "CONCAT", ts => do
    let parts ← ts.mapM strArg
    let s := String.join (parts.map (·.1))
    match parts with
    | (_, l) :: rest => if !l.isEmpty && rest.all (fun p => langEq p.2 l) then some (.langStr s l) else some (.str s)
    | [] => some (.str "")
  | "SUBSTR", t :: start :: rest => do
    let (s, l) ← strArg t
    let st ← start.num?
    let len ← match rest with
      | [n] => some (some (← n.num?).toFloat)
      | _ => some none
    some (mapStr t (substr s st.toFloat len) l)
  | "YEAR", [t] => do let d ← dtValue t; some (Term.int d.year)
  | "MONTH", [t] => do let d ← dtValue t; some (Term.int d.month)
  | "DAY", [t] => do let d ← dtValue t; some (Term.int d.day)
  | "HOURS", [t] => do let d ← dtValue t; some (Term.int d.hour)
  | "MINUTES", [t] => do let d ← dtValue t; some (Term.int d.minute)
  | "SECONDS", [t] => do let d ← dtValue t; some (Num.dec d.second).toTerm
  | "TIMEZONE", [t] => do
    let d ← dtValue t
    let tz ← d.tz
    some (.lit (tzDuration tz) xsdDayTimeDuration "")
  | "TZ", [t] => do let d ← dtValue t; some (.str (tzString d.tz))
  | "MD5", [t] => hashFn t Hash.md5
  | "SHA1", [t] => hashFn t Hash.sha1
  | "SHA256", [t] => hashFn t Hash.sha256
  | "SHA384", [t] => hashFn t Hash.sha384
  | "SHA512", [t] => hashFn t Hash.sha512
  | "STRLANG", [a, b] => do
    let (s, l) ← strArg a
    guard l.isEmpty
    let (tag, tl) ← strArg b
    guard (tl.isEmpty && !tag.isEmpty)
    some (.langStr s tag)
  | "STRDT", [a, .iri dt] => do
    let (s, l) ← strArg a
    guard l.isEmpty
    some (.lit s dt "")
  | "SAMETERM", [a, b] => some (Term.bool (sameTerm a b))
  | "ISIRI", [t] => some (Term.bool t.isIri)
  | "ISBLANK", [t] => some (Term.bool t.isBnode)
  | "ISLITERAL", [t] => some (Term.bool t.isLit)
  | "ISNUMERIC", [t] => some (Term.bool t.isNumeric)
  | "REGEX", t :: pat :: rest => do
    let (s, _) ← strArg t
    let (p, pl) ← strArg pat
    guard pl.isEmpty
    let flags ← match rest with
      | [f] => do let (fs, fl) ← strArg f; guard fl.isEmpty; some fs
      | _ => some ""
    match Regex.isMatch p flags s with
    | .ok b => some (Term.bool b)
    | .error _ => none
  | "REPLACE", t :: pat :: rep :: rest => do
    let (s, l) ← strArg t
    let (p, pl) ← strArg pat
    let (r, rl) ← strArg rep
    guard (pl.isEmpty && rl.isEmpty)
    let flags ← match rest with
      | [f] => do let (fs, fl) ← strArg f; guard fl.isEmpty; some fs
      | _ => some ""
    match Regex.replace s p r flags with
    | .ok out => some (mapStr t out l)
    | .error _ => none
  | _, _ => none
where
  /-- A string result with the language tag or datatype of the first argument. -/
  mapStr (_t : Term) (s lang : String) : Term := mkStr s lang
  strPred (a b : Term) (f : String → String → Bool) : Option Term := do
    let x ← strArg a
    let y ← strArg b
    guard (compatible x y)
    some (Term.bool (f x.1 y.1))
  hashFn (t : Term) (h : ByteArray → String) : Option Term := do
    let (s, l) ← strArg t
    guard l.isEmpty
    some (.str (h s.toUTF8))

def arith (op : ArithOp) (a b : Term) : Option Term := do
  let x ← a.num?
  let y ← b.num?
  let r ← match op with
    | .add => x.add y | .sub => x.sub y | .mul => x.mul y | .div => x.div y
  some r.toTerm

def compareTerms (op : CmpOp) (a b : Term) : Option Bool :=
  match op with
  | .eq => eq a b
  | .ne => (eq a b).map (!·)
  | .lt => lessThan a b
  | .gt => lessThan b a
  | .le => lessEq a b
  | .ge => lessEq b a

def aggKey (t : Option Term) : String := toString (repr t)

mutual
partial def evalE (ctx : Ctx) (μ : Sol) (e : Expr) : EM (Option Term) := do
  match e with
  | .var v => return (μ.lookup v).orElse fun _ => ctx.outer.lookup v
  | .term t => return some t
  | .or a b =>
    let x := (← evalE ctx μ a).bind ebv
    let y := (← evalE ctx μ b).bind ebv
    return match x, y with
      | some true, _ | _, some true => some (Term.bool true)
      | some false, some false => some (Term.bool false)
      | _, _ => none
  | .and a b =>
    let x := (← evalE ctx μ a).bind ebv
    let y := (← evalE ctx μ b).bind ebv
    return match x, y with
      | some false, _ | _, some false => some (Term.bool false)
      | some true, some true => some (Term.bool true)
      | _, _ => none
  | .not a => return ((← evalE ctx μ a).bind ebv).map (Term.bool ∘ (!·))
  | .cmp op a b =>
    let some x ← evalE ctx μ a | return none
    let some y ← evalE ctx μ b | return none
    return (compareTerms op x y).map Term.bool
  | .arith op a b =>
    let some x ← evalE ctx μ a | return none
    let some y ← evalE ctx μ b | return none
    return arith op x y
  | .neg a =>
    let v ← evalE ctx μ a
    return (v.bind Term.num?).map fun n => n.neg.toTerm
  | .plus a =>
    let v ← evalE ctx μ a
    return (v.bind Term.num?).map Num.toTerm
  | .inList x l negated =>
    let some v ← evalE ctx μ x | return none
    let mut sawError := false
    for item in l do
      match ← evalE ctx μ item with
      | some w =>
        match eq v w with
        | some true => return some (Term.bool !negated)
        | some false => pure ()
        | none => sawError := true
      | none => sawError := true
    return if sawError then none else some (Term.bool negated)
  | .exists p negated =>
    let alg ← match (translatePattern p).run' { fresh := 1000000 } with
      | .ok a => pure a
      | .error err => throw err
    let outer := μ.filter (fun (v, _) => !isHidden v) ++ ctx.outer
    let rows ← evalAlg { ctx with outer } alg
    return some (Term.bool (rows.isEmpty == negated))
  | .agg .. => return none
  | .fn iri args =>
    if castable.contains iri then
      match args with
      | [a] =>
        let some v ← evalE ctx μ a | return none
        return castTo iri v
      | _ => return none
    return none
  | .call name args =>
    match name, args with
    | "BOUND", [.var v] => return some (Term.bool ((μ.lookup v).isSome || (ctx.outer.lookup v).isSome))
    | "BOUND", _ => return some (Term.bool true)
    | "IF", [c, a, b] =>
      match (← evalE ctx μ c).bind ebv with
      | some true => evalE ctx μ a
      | some false => evalE ctx μ b
      | none => return none
    | "COALESCE", xs =>
      for x in xs do
        if let some v ← evalE ctx μ x then return some v
      return none
    | "RAND", [] =>
      let r ← nextRandom
      let f := (Float.ofNat (r >>> 11).toNat) / 9007199254740992.0
      return some (.lit (floatCanonical f) xsdDouble "")
    | "NOW", [] => return some ctx.now
    | "UUID", [] => return some (.iri ("urn:uuid:" ++ (← uuidString)))
    | "STRUUID", [] => return some (.str (← uuidString))
    | "BNODE", [] => return some (.bnode s!"fresh{← freshCounter}")
    | "BNODE", [a] =>
      let some v ← evalE ctx μ a | return none
      let some (s, l) := strArg v | return none
      unless l.isEmpty do return none
      let st ← get
      match st.memo.lookup (st.row, s) with
      | some b => return some b
      | none =>
        let b := Term.bnode s!"fresh{st.counter}"
        set { st with counter := st.counter + 1, memo := ((st.row, s), b) :: st.memo }
        return some b
    | _, _ =>
      let mut vals := []
      for a in args do
        let some v ← evalE ctx μ a | return none
        vals := vals ++ [v]
      return builtin name vals ctx.base

partial def evalAgg (ctx : Ctx) (members : Array Sol) (agg : Expr) : EM (Option Term) := do
  let .agg name distinct arg sep := agg | return none
  let some argE := arg | do
    -- COUNT(*)
    let n := if distinct then (members.toList.map Sol.key).eraseDups.length else members.size
    return some (Term.int n)
  let mut vals : Array (Option Term) := #[]
  for μ in members do
    vals := vals.push (← evalE ctx μ argE)
  if distinct then
    let mut seen : Std.HashSet String := {}
    let mut out := #[]
    for v in vals do
      let k := aggKey v
      unless seen.contains k do
        seen := seen.insert k
        out := out.push v
    vals := out
  match name with
  | "COUNT" => return some (Term.int (vals.filter Option.isSome).size)
  | "SUM" =>
    let mut acc : Num := .int 0
    for v in vals do
      let some n := v.bind Term.num? | return none
      let some r := acc.add n | return none
      acc := r
    return some acc.toTerm
  | "AVG" =>
    if vals.isEmpty then return some (Term.int 0)
    let mut acc : Num := .int 0
    for v in vals do
      let some n := v.bind Term.num? | return none
      let some r := acc.add n | return none
      acc := r
    return (acc.div (.int vals.size)).map Num.toTerm
  | "MIN" | "MAX" =>
    let xs := vals.filterMap id
    if xs.isEmpty then return none
    let pick := fun (a b : Term) =>
      let o := orderCmp (some a) (some b)
      if name == "MIN" then (if o == .gt then b else a) else (if o == .lt then b else a)
    return some (xs.foldl pick xs[0]!)
  | "SAMPLE" => return (vals.filterMap id)[0]?
  | "GROUP_CONCAT" =>
    let mut parts : List String := []
    for v in vals do
      match v with
      | some (.lit lex _ _) => parts := parts ++ [lex]
      | some (.iri i) => parts := parts ++ [i]
      | _ => return none
    return some (.str ((sep.getD " ").intercalate parts))
  | _ => return none

partial def evalAlg (ctx : Ctx) (a : Alg) : EM (Array Sol) := do
  match a with
  | .bgp ts => return evalBgp ctx.active ts ctx.outer
  | .path s p o => return evalPath ctx.active s p o ctx.outer
  | .join x y =>
    let l ← evalAlg ctx x
    let r ← evalAlg ctx y
    let mut out := #[]
    for μ1 in l do
      for μ2 in r do
        if μ1.compatible μ2 then out := out.push (μ1.merge μ2)
    return out
  | .leftJoin x y cond =>
    let l ← evalAlg ctx x
    let r ← evalAlg ctx y
    let mut out := #[]
    for μ1 in l do
      let mut matched := false
      for μ2 in r do
        if μ1.compatible μ2 then
          let μ := μ1.merge μ2
          let ok ← match cond with
            | none => pure true
            | some c => pure (((← evalE ctx μ c).bind ebv) == some true)
          if ok then
            matched := true
            out := out.push μ
      unless matched do out := out.push μ1
    return out
  | .filter es x =>
    let rows ← evalAlg ctx x
    let mut out := #[]
    for μ in rows do
      let mut keep := true
      for e in es do
        if ((← evalE ctx μ e).bind ebv) != some true then
          keep := false
          break
      if keep then out := out.push μ
    return out
  | .union x y => return (← evalAlg ctx x) ++ (← evalAlg ctx y)
  | .minus x y =>
    let l ← evalAlg ctx x
    let r ← evalAlg ctx y
    let outerVars := ctx.outer.map (·.1)
    return l.filter fun μ1 => !r.any fun μ2 =>
      μ1.compatible μ2 && μ1.any (fun (v, _) => !outerVars.contains v && (μ2.lookup v).isSome)
  | .graph g x =>
    match resolvePT ctx.outer g with
    | some (.iri i) =>
      match ctx.ds.named.lookup i with
      | some gr => evalAlg { ctx with active := gr } x
      | none => return #[]
    | some _ => return #[]
    | none =>
      let .var v := g | return #[]
      let mut out := #[]
      for (name, gr) in ctx.ds.named do
        let rows ← evalAlg { ctx with active := gr } x
        for μ in rows do
          match μ.lookup v with
          | some t => if t == .iri name then out := out.push μ
          | none => out := out.push ((v, .iri name) :: μ)
      return out
  | .service .. => throw "SERVICE is not supported"
  | .extend .. =>
    -- a chain of extensions is evaluated per solution, so BNODE(str) is stable across it
    let rec chain : Alg → Alg × List (String × Expr)
      | .extend y w f => let (b, es) := chain y; (b, es ++ [(w, f)])
      | other => (other, [])
    let (base, exts) := chain a
    let rows ← evalAlg ctx base
    let mut out := #[]
    for μ0 in rows do
      modify fun s => { s with row := s.row + 1, memo := [] }
      let mut μ := μ0
      for (v, e) in exts do
        match ← evalE ctx μ e with
        | some t => μ := (v, t) :: μ.filter (·.1 != v)
        | none => pure ()
      out := out.push μ
    return out
  | .table vs rows =>
    let sols := rows.toArray.map fun row =>
      (vs.zip row).filterMap fun (v, t) => t.map (v, ·)
    -- substitute enclosing EXISTS bindings
    return sols.filter (fun μ => μ.compatible ctx.outer)
  | .group keys aggs x =>
    let rows ← evalAlg ctx x
    let mut groups : Array (List (Option Term) × Array Sol) := #[]
    for μ in rows do
      let mut k := []
      for (e, _) in keys do k := k ++ [← evalE ctx μ e]
      match groups.findIdx? (·.1 == k) with
      | some i => groups := groups.modify i fun (kk, ms) => (kk, ms.push μ)
      | none => groups := groups.push (k, #[μ])
    if groups.isEmpty && keys.isEmpty then groups := #[([], #[])]
    let mut out := #[]
    for (k, members) in groups do
      let mut μ : Sol := []
      for ((e, alias), val) in keys.zip k do
        let name := match alias, e with
          | some v, _ => some v | none, .var v => some v | _, _ => none
        if let (some n, some t) := (name, val) then μ := μ ++ [(n, t)]
      for (v, agg) in aggs do
        if let some t ← evalAgg ctx members agg then μ := μ ++ [(v, t)]
      out := out.push μ
    return out
  | .orderBy x conds =>
    let rows ← evalAlg ctx x
    let mut keyed : Array (List (Option Term) × Sol) := #[]
    for μ in rows do
      let mut k := []
      for (_, e) in conds do k := k ++ [← evalE ctx μ e]
      keyed := keyed.push (k, μ)
    let dirs := conds.map (·.1)
    let lt := fun (a b : List (Option Term) × Sol) => Id.run do
      for ((x, y), asc) in (a.1.zip b.1).zip dirs do
        match orderCmp x y with
        | .eq => pure ()
        | .lt => return asc
        | .gt => return !asc
      return false
    return (keyed.toList.mergeSort (fun a b => !(lt b a))).toArray.map (·.2)
  | .project x vs =>
    let rows ← evalAlg ctx x
    return rows.map fun μ => vs.filterMap fun v => (μ.lookup v).map (v, ·)
  | .distinct x | .reduced x =>
    let rows ← evalAlg ctx x
    let mut seen : Std.HashSet (List (String × Term)) := {}
    let mut out := #[]
    for μ in rows do
      let k := μ.key
      unless seen.contains k do
        seen := seen.insert k
        out := out.push μ
    return out
  | .slice x off lim =>
    let rows ← evalAlg ctx x
    let rows := rows.extract off rows.size
    return match lim with | some n => rows.extract 0 n | none => rows
end

/-! ## Query forms -/

inductive QueryResult where
  | select (vars : List String) (rows : Array Sol)
  | ask (b : Bool)
  | graph (triples : Array Triple)

def projectedVars (q : Query) (alg : Alg) : List String :=
  match q.form with
  | .select (.items xs) _ _ => xs.map (·.1)
  | _ => alg.scope.filter (!isHidden ·)

def dedupTriples (ts : Array Triple) : Array Triple := Id.run do
  let mut seen : Std.HashSet Triple := {}
  let mut out := #[]
  for t in ts do
    unless seen.contains t do
      seen := seen.insert t
      out := out.push t
  return out

def instantiate (tmpl : List (PTerm × PTerm × PTerm)) (rows : Array Sol) : Array Triple := Id.run do
  let mut out := #[]
  let mut i := 0
  for μ in rows do
    for (s, p, o) in tmpl do
      let inst := fun (pt : PTerm) => match pt with
        | .var v => μ.lookup v
        | .term (.bnode l) => some (Term.bnode s!"c{i}_{l}")
        | .term t => some t
      match inst s, inst p, inst o with
      | some s', some p'@(.iri _), some o' =>
        if !s'.isLit then out := out.push (s', p', o')
      | _, _, _ => pure ()
    i := i + 1
  return dedupTriples out

/-- DESCRIBE: triples with the resource as subject, following blank-node objects. -/
partial def describe (g : Graph) (resources : List Term) : Array Triple := Id.run do
  let mut out := #[]
  let mut done : List Term := []
  let mut todo := resources
  while !todo.isEmpty do
    match todo with
    | [] => break
    | r :: rest =>
      todo := rest
      if done.contains r then continue
      done := r :: done
      for (s, p, o) in g do
        if s == r then
          out := out.push (s, p, o)
          if o.isBnode then todo := todo ++ [o]
  return dedupTriples out

def runQuery (q : Query) (ds : Dataset) (now : Term) (seed : UInt64 := 0x2545F4914F6CDD1D) :
    Except String QueryResult := do
  let alg ← translate q
  let ctx : Ctx := { ds, active := ds.dflt, base := q.base, now }
  let rows ← (evalAlg ctx alg).run' { seed := if seed == 0 then 1 else seed }
  match q.form with
  | .select .. => return .select (projectedVars q alg) rows
  | .ask => return .ask !rows.isEmpty
  | .construct tmpl => return .graph (instantiate tmpl rows)
  | .describe targets star =>
    let mut rs : List Term := []
    let vars := if star then alg.scope.filter (!isHidden ·) else []
    for t in targets do
      match t with
      | .term x => rs := rs ++ [x]
      | .var v => rs := rs ++ (rows.toList.filterMap (·.lookup v))
    for v in vars do rs := rs ++ (rows.toList.filterMap (·.lookup v))
    return .graph (describe ds.dflt rs.eraseDups)

/-! ## SPARQL 1.1 Update evaluation -/

def Dataset.getGraph (ds : Dataset) : GraphRef → Option Graph
  | .default => some ds.dflt
  | .graph i => ds.named.lookup i
  | _ => none

def Dataset.setGraph (ds : Dataset) (iri? : Option String) (g : Graph) : Dataset :=
  let g := dedupTriples g
  match iri? with
  | none => { ds with dflt := g }
  | some i =>
    if ds.named.any (·.1 == i) then
      { ds with named := ds.named.map fun (k, old) => if k == i then (k, g) else (k, old) }
    else
      { ds with named := ds.named ++ [(i, g)] }

def Dataset.addToGraph (ds : Dataset) (iri? : Option String) (ts : Array Triple) : Dataset :=
  if ts.isEmpty then ds
  else
    let cur := match iri? with
      | none => ds.dflt
      | some i => (ds.named.lookup i).getD #[]
    ds.setGraph iri? (cur ++ ts)

def Dataset.delFromGraph (ds : Dataset) (iri? : Option String) (ts : Array Triple) : Dataset :=
  if ts.isEmpty then ds
  else
    match iri? with
    | none => { ds with dflt := ds.dflt.filter (!ts.contains ·) }
    | some i =>
      if ds.named.any (·.1 == i) then
        { ds with named := ds.named.map fun (k, g) =>
            if k == i then (k, g.filter (!ts.contains ·)) else (k, g) }
      else ds

def Dataset.dropGraph (ds : Dataset) (iri : String) : Dataset :=
  { ds with named := ds.named.filter (·.1 != iri) }

private def instantiateWithPrefix (pfx : String) (tmpl : List (PTerm × PTerm × PTerm))
    (μ : Sol) (rowIdx : Nat) : Array Triple := Id.run do
  let mut out := #[]
  for (s, p, o) in tmpl do
    let inst := fun (pt : PTerm) => match pt with
      | .var v => μ.lookup v
      | .term (.bnode l) => some (Term.bnode s!"{pfx}_{rowIdx}_{l}")
      | .term t => some t
    match inst s, inst p, inst o with
    | some s', some p'@(.iri _), some o' =>
      if !s'.isLit then out := out.push (s', p', o')
    | _, _, _ => pure ()
  return dedupTriples out

private def quadToPattern (qp : QuadPattern) : Pattern :=
  let toTP (t : PTerm × PTerm × PTerm) : TriplePath :=
    ⟨t.1, (match t.2.1 with | .var v => .var v | .term (.iri i) => .path (.iri i) | _ => .path (.iri "")), t.2.2⟩
  let elems : List Elem :=
    (if qp.dflt.isEmpty then [] else [.triples (qp.dflt.map toTP)]) ++
    (qp.named.map fun (g, ts) => .graph g (.group [.triples (ts.map toTP)]))
  .group elems

private def applyDeleteQuads (ds : Dataset) (withGraph : Option String)
    (dq : QuadPattern) (rows : Array Sol) : Dataset := Id.run do
  let mut ds := ds
  let mut dfltDel : Array Triple := #[]
  for μ in rows do
    dfltDel := dfltDel ++ instantiateWithPrefix "d" dq.dflt μ 0
  ds := ds.delFromGraph withGraph (dedupTriples dfltDel)
  for (gPT, ts) in dq.named do
    for μ in rows do
      if let some (.iri gIri) := resolvePT μ gPT then
        ds := ds.delFromGraph (some gIri) (instantiateWithPrefix "d" ts μ 0)
  return ds

private def applyInsertQuads (ds : Dataset) (withGraph : Option String)
    (iq : QuadPattern) (rows : Array Sol) (opIdx : Nat) : Dataset := Id.run do
  let mut ds := ds
  let mut rowIdx := 0
  for μ in rows do
    let pfx := s!"u{opIdx}"
    let dfltIns := instantiateWithPrefix pfx iq.dflt μ rowIdx
    ds := ds.addToGraph withGraph dfltIns
    for (gPT, ts) in iq.named do
      if let some (.iri gIri) := resolvePT μ gPT then
        let gIns := instantiateWithPrefix pfx ts μ rowIdx
        ds := ds.addToGraph (some gIri) gIns
    rowIdx := rowIdx + 1
  return ds

def runUpdateOp (op : UpdateOp) (ds : Dataset) (pool : List (String × Graph))
    (base : String) (now : Term) (seed : UInt64) (opIdx : Nat) : Except String Dataset := do
  match op with
  | .insertData quads =>
    return applyInsertQuads ds none quads #[[]] opIdx
  | .deleteData quads =>
    return applyDeleteQuads ds none quads #[[]]
  | .deleteWhere quads =>
    let pat := quadToPattern quads
    let q : Query := { form := .select .star false false, base, where_ := pat }
    let alg ← translate q
    let ctx : Ctx := { ds, active := ds.dflt, base, now }
    let rows ← (evalAlg ctx alg).run' { seed := if seed == 0 then 1 else seed }
    return applyDeleteQuads ds none quads rows
  | .modify withGraph del ins usingD usingN where_ =>
    let evalDs : Dataset :=
      if !usingD.isEmpty || !usingN.isEmpty then
        { dflt := dedupTriples (usingD.foldl (fun acc i => acc ++ (ds.named.lookup i).getD #[]) #[])
          named := usingN.eraseDups.filterMap fun i => (ds.named.lookup i).map (i, ·) }
      else if let some w := withGraph then
        { dflt := (ds.named.lookup w).getD #[], named := ds.named }
      else ds
    let q : Query := { form := .select .star false false, base, where_ }
    let alg ← translate q
    let ctx : Ctx := { ds := evalDs, active := evalDs.dflt, base, now }
    let rows ← (evalAlg ctx alg).run' { seed := if seed == 0 then 1 else seed }
    let ds := match del with
      | some dq => applyDeleteQuads ds withGraph dq rows
      | none => ds
    let ds := match ins with
      | some iq => applyInsertQuads ds withGraph iq rows opIdx
      | none => ds
    return ds
  | .load silent src into =>
    match pool.lookup src with
    | some g => return ds.addToGraph into g
    | none => if silent then return ds else throw s!"LOAD: source graph not found: {src}"
  | .clear silent target =>
    match target with
    | .default => return { ds with dflt := #[] }
    | .named => return { ds with named := ds.named.map fun (k, _) => (k, #[]) }
    | .all => return { dflt := #[], named := ds.named.map fun (k, _) => (k, #[]) }
    | .graph i =>
      if ds.named.any (·.1 == i) then return ds.setGraph (some i) #[]
      else if silent then return ds
      else throw s!"CLEAR: graph does not exist: {i}"
  | .drop silent target =>
    match target with
    | .default => return { ds with dflt := #[] }
    | .named => return { ds with named := [] }
    | .all => return { dflt := #[], named := [] }
    | .graph i =>
      if ds.named.any (·.1 == i) then return ds.dropGraph i
      else if silent then return ds
      else throw s!"DROP: graph does not exist: {i}"
  | .create silent iri =>
    if ds.named.any (·.1 == iri) then
      if silent then return ds else throw s!"CREATE: graph already exists: {iri}"
    else return ds.setGraph (some iri) #[]
  | .add silent src dst =>
    if src == dst then return ds
    match ds.getGraph src with
    | none => if silent then return ds else throw "ADD: source graph does not exist"
    | some g =>
      let dstIri := match dst with | .graph i => some i | _ => none
      return ds.addToGraph dstIri g
  | .copy silent src dst =>
    if src == dst then return ds
    match ds.getGraph src with
    | none => if silent then return ds else throw "COPY: source graph does not exist"
    | some g =>
      match dst with
      | .default => return { ds with dflt := dedupTriples g }
      | .graph i =>
        if g.isEmpty then return ds.dropGraph i
        else return ds.setGraph (some i) g
      | _ => return ds
  | .move silent src dst =>
    if src == dst then return ds
    match ds.getGraph src with
    | none => if silent then return ds else throw "MOVE: source graph does not exist"
    | some g =>
      let ds := match dst with
        | .default => { ds with dflt := dedupTriples g }
        | .graph i =>
          if g.isEmpty then ds.dropGraph i
          else ds.setGraph (some i) g
        | _ => ds
      match src with
      | .default => return { ds with dflt := #[] }
      | .graph i => return ds.dropGraph i
      | _ => return ds

def runUpdate (req : UpdateRequest) (ds : Dataset) (pool : List (String × Graph) := [])
    (now : Term := Term.lit "2000-01-01T00:00:00Z" xsdDateTime "")
    (seed : UInt64 := 0x2545F4914F6CDD1D) : Except String Dataset := do
  let mut ds := ds
  let mut idx := 0
  for op in req.ops do
    ds ← runUpdateOp op ds pool req.base now seed idx
    idx := idx + 1
  return ds

end CypherLean.Sparql
