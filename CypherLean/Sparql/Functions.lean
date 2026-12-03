import CypherLean.Sparql.Term
import CypherLean.Sparql.Regex
import CypherLean.Sparql.Hash
import CypherLean.Sparql.Iri

/-!
# Operators and the SPARQL 1.1 function library (section 17)

Every function returns `none` for an expression error. Functions that need
solution state (BOUND, EXISTS, BNODE, RAND, ...) live in the evaluator.
-/

namespace CypherLean.Sparql.Functions

open CypherLean.Sparql

/-! ## Effective boolean value and comparisons -/

def ebv (t : Term) : Option Bool :=
  match t with
  | .lit lex dt lang =>
    if !lang.isEmpty || dt == rdfLangString then some (!lex.isEmpty)
    else if dt == xsdString then some (!lex.isEmpty)
    else if dt == xsdBoolean then some ((parseBool lex).getD false)
    else if isNumericDt dt then
      match parseNum lex dt with
      | some n => some (!(n.isZero || n.isNaN))
      | none => some false
    else none
  | _ => none

def langEq (a b : String) : Bool := a.toLower == b.toLower

def sameTerm (a b : Term) : Bool :=
  match a, b with
  | .lit l1 d1 g1, .lit l2 d2 g2 => l1 == l2 && d1 == d2 && langEq g1 g2
  | _, _ => a == b

/-- Outcome of a typed comparison. -/
inductive Cmp where
  | ord (o : Ordering)
  /-- Comparable types but unordered values (NaN). -/
  | unordered
  /-- Comparable types, indeterminate result (date/times with and without timezone). -/
  | error
  /-- No typed comparison between these terms. -/
  | incomparable

/-- XPath comparison of date/times where at most one has a timezone. -/
def dateCmp (x y : DateTime) : Cmp :=
  if x.tz.isSome == y.tz.isSome then .ord (x.instant.cmp y.instant)
  else
    -- the value without a timezone lies somewhere in [-14:00, +14:00]
    let range := fun (d : DateTime) => ({ d with tz := some 840 }.instant, { d with tz := some (-840) }.instant)
    if x.tz.isNone then
      let (lo, hi) := range x
      let t := y.instant
      if hi.cmp t == .lt then .ord .lt else if lo.cmp t == .gt then .ord .gt else .error
    else
      let (lo, hi) := range y
      let t := x.instant
      if t.cmp lo == .lt then .ord .lt else if t.cmp hi == .gt then .ord .gt else .error

/-- Typed comparison where defined: numerics, strings, booleans, date/times. -/
def valueCmp (a b : Term) : Cmp :=
  match a.val?, b.val? with
  | some (.num x), some (.num y) => match x.cmp y with | some o => .ord o | none => .unordered
  | some (.str x), some (.str y) => .ord (compare x y)
  | some (.bool x), some (.bool y) => .ord (compare x.toNat y.toNat)
  | some (.dateTime x), some (.dateTime y) => dateCmp x y
  | some (.date x), some (.date y) => dateCmp x y
  | _, _ => .incomparable

/-- The `=` operator. -/
def eq (a b : Term) : Option Bool :=
  match valueCmp a b with
  | .unordered => some false
  | .ord o => some (o == .eq)
  | .error => none
  | .incomparable =>
    if sameTerm a b then some true
    else match a, b with
      | .lit _ da ga, .lit _ db gb =>
        -- distinct literals: false only when both are well-formed values of known types,
        -- or when exactly one is language-tagged (its value space is disjoint from the rest)
        let known := fun (t : Term) (dt : String) => isKnownDt dt && t.val?.isSome
        if ga.isEmpty != gb.isEmpty then some false
        else if known a da && known b db then
          match a.val?, b.val? with
          | some (.lang x lx), some (.lang y ly) => some (x == y && langEq lx ly)
          | _, _ => some false
        else none
      | _, _ => some false

def lessThan (a b : Term) : Option Bool :=
  match valueCmp a b with
  | .ord o => some (o == .lt)
  | .unordered => some false
  | _ => none

def lessEq (a b : Term) : Option Bool :=
  match valueCmp a b with
  | .ord o => some (o != .gt)
  | .unordered => some false
  | _ => none

def lexCmp : List String → List String → Ordering
  | a :: as, b :: bs => match compare a b with | .eq => lexCmp as bs | o => o
  | _, _ => .eq

/-- ORDER BY order on possibly-unbound terms (section 15.1). -/
def orderCmp : Option Term → Option Term → Ordering
  | none, none => .eq
  | none, _ => .lt
  | _, none => .gt
  | some a, some b =>
    let kind : Term → Nat := fun t => match t with
      | .bnode _ => 0 | .iri _ => 1 | .lit .. => 2
    if kind a != kind b then compare (kind a) (kind b) else
    match a, b with
    | .bnode x, .bnode y => compare x y
    | .iri x, .iri y => compare x y
    | .lit la da ga, .lit lb db gb =>
      let rank : Term → Nat := fun t => match t.val? with
        | some (.num _) => 0 | some (.str _) => 1 | some (.lang ..) => 2 | some (.bool _) => 3
        | some (.dateTime _) => 4 | some (.date _) => 5 | none => 6
      if rank a != rank b then compare (rank a) (rank b) else
      match valueCmp a b with
      | .ord o => if o != .eq then o else lexCmp [la, da, ga] [lb, db, gb]
      | _ => lexCmp [la, da, ga] [lb, db, gb]
    | _, _ => .eq

/-! ## Strings -/

/-- A string literal argument: lexical form and language tag ("" for none). -/
def strArg (t : Term) : Option (String × String) :=
  match t with
  | .lit lex dt lang =>
    if !lang.isEmpty then some (lex, lang)
    else if dt == xsdString then some (lex, "") else none
  | _ => none

/-- Argument compatibility (section 17.4.3.1.1). -/
def compatible (a b : String × String) : Bool :=
  b.2.isEmpty || langEq a.2 b.2

def mkStr (s lang : String) : Term := if lang.isEmpty then .str s else .langStr s lang

def lowerChar (c : Char) : Char :=
  let n := c.toNat
  if c.isUpper then c.toLower
  else if (0xC0 ≤ n && n ≤ 0xDE && n != 0xD7) then Char.ofNat (n + 32)
  else if 0x391 ≤ n && n ≤ 0x3A9 && n != 0x3A2 then Char.ofNat (n + 32)
  else if 0x410 ≤ n && n ≤ 0x42F then Char.ofNat (n + 32)
  else if 0x400 ≤ n && n ≤ 0x40F then Char.ofNat (n + 80)
  else c

def upperChar (c : Char) : Char :=
  let n := c.toNat
  if c.isLower then c.toUpper
  else if (0xE0 ≤ n && n ≤ 0xFE && n != 0xF7) then Char.ofNat (n - 32)
  else if 0x3B1 ≤ n && n ≤ 0x3C9 && n != 0x3C2 then Char.ofNat (n - 32)
  else if 0x430 ≤ n && n ≤ 0x44F then Char.ofNat (n - 32)
  else if 0x450 ≤ n && n ≤ 0x45F then Char.ofNat (n - 80)
  else c

def isUnreserved (c : Char) : Bool := c.isAlphanum && c.toNat < 128 || c == '-' || c == '_' || c == '.' || c == '~'

def encodeForUri (s : String) : String :=
  s.toList.foldl (fun acc c =>
    if isUnreserved c then acc.push c
    else (String.singleton c).toUTF8.foldl (fun acc b => acc ++ "%" ++ (Hash.hexByte b).toUpper) acc) ""

/-- Find `needle` in `hay`; index in characters. -/
def findSub (hay needle : List Char) : Option Nat := Id.run do
  let n := needle.length
  let mut i := 0
  let mut rest := hay
  while rest.length ≥ n do
    if rest.take n == needle then return some i
    rest := rest.drop 1
    i := i + 1
  return none

/-- XPath fn:round: half toward positive infinity. -/
def xround (f : Float) : Float := (f + 0.5).floor

def substr (s : String) (start : Float) (len : Option Float) : String :=
  let cs := s.toList
  let st := xround start
  let en : Float := match len with | some l => st + xround l | none => 1.0 / 0.0
  if st.isNaN || en.isNaN then "" else
  let idx := (List.range cs.length).filter fun i =>
    let p := Float.ofNat (i + 1)
    st ≤ p && p < en
  String.mk (idx.map fun i => cs[i]!)

def langMatches (tag range : String) : Bool :=
  if range == "*" then !tag.isEmpty
  else
    let t := tag.toLower
    let r := range.toLower
    t == r || t.startsWith (r ++ "-")

/-! ## Numerics -/

def numFn (name : String) (n : Num) : Num :=
  match name, n with
  | "ABS", .int i => .int i.natAbs
  | "ABS", .dec d => .dec ⟨d.m.natAbs, d.s⟩
  | "ABS", .flt f => .flt f.abs
  | "ABS", .dbl f => .dbl f.abs
  | "CEIL", .dec d => .dec ⟨d.ceilInt, 0⟩
  | "CEIL", .flt f => .flt f.ceil
  | "CEIL", .dbl f => .dbl f.ceil
  | "FLOOR", .dec d => .dec ⟨d.floorInt, 0⟩
  | "FLOOR", .flt f => .flt f.floor
  | "FLOOR", .dbl f => .dbl f.floor
  | "ROUND", .dec d => .dec ⟨(d.add ⟨5, 1⟩).floorInt, 0⟩
  | "ROUND", .flt f => .flt (xround f)
  | "ROUND", .dbl f => .dbl (xround f)
  | _, n => n

/-! ## Casts (section 17.5) -/

/-- XPath cast of a float/double to a string. -/
def floatToString (f : Float) (single : Bool) : String :=
  if f.isNaN || f.isInf then floatCanonical f single
  else if f == 0 then (if (f.toBits >>> 63) == 1 then "-0" else "0")
  else if 1e-6 ≤ f.abs && f.abs < 1e6 then
    let s := (floatToDec f single).toString
    if s.endsWith ".0" then s.dropRight 2 else s
  else floatCanonical f single

def dateStr (d : DateTime) : String :=
  let ys := toString d.year.natAbs
  let ys := if ys.length < 4 then String.mk (List.replicate (4 - ys.length) '0') ++ ys else ys
  (if d.year < 0 then "-" else "") ++ ys ++ "-" ++ pad2 d.month ++ "-" ++ pad2 d.day

def collapseWs (s : String) : String := s.trim

def castTo (dt : String) (t : Term) : Option Term :=
  let simple : Option String := match t with
    | .lit lex d lang => if lang.isEmpty && d == xsdString then some lex else none
    | _ => none
  if dt == xsdString then
    match t with
    | .iri i => some (.str i)
    | .lit lex d lang =>
      if !lang.isEmpty then none
      else match parseNum lex d with
        | some n => match n with
          | .int i => some (.str (toString i))
          | .dec x =>
            let s := x.toString
            some (.str (if s.endsWith ".0" then s.dropRight 2 else s))
          | .flt f => some (.str (floatToString f true))
          | .dbl f => some (.str (floatToString f false))
        | none => match parseBool lex, d == xsdBoolean with
          | some b, true => some (.str (if b then "true" else "false"))
          | _, _ => some (.str lex)
    | _ => none
  else match t with
  | .lit lex d lang =>
    if !lang.isEmpty then none else
    let v := t.val?
    if (isKnownDt d) && v.isNone && d != xsdString then none else
    if dt == xsdBoolean then
      match simple, v with
      | some s, _ => (parseBool (collapseWs s)).map Term.bool
      | _, some (.bool b) => some (Term.bool b)
      | _, some (.num n) => some (Term.bool !(n.isZero || n.isNaN))
      | _, _ => none
    else if dt == xsdDouble || dt == xsdFloat then
      let single := dt == xsdFloat
      let mk := fun (f : Float) => some (Num.toTerm (if single then .flt (roundToFloat32 f) else .dbl f))
      match simple, v with
      | some s, _ => (parseDoubleLex (collapseWs s)).bind mk
      | _, some (.bool b) => mk (if b then 1.0 else 0.0)
      | _, some (.num n) => mk n.toFloat
      | _, _ => none
    else if dt == xsdDecimal then
      match simple, v with
      | some s, _ =>
        let s := collapseWs s
        if s.any (fun c => c == 'e' || c == 'E') then none
        else (parseDecLex s).map (Num.toTerm ∘ .dec)
      | _, some (.bool b) => some (Num.toTerm (.dec ⟨if b then 1 else 0, 0⟩))
      | _, some (.num n) =>
        match n with
        | .flt f | .dbl f => if f.isNaN || f.isInf then none else some (Num.toTerm (.dec n.toDec))
        | _ => some (Num.toTerm (.dec n.toDec))
      | _, _ => none
    else if let some (lo, hi) := integerType? dt then
      let inRange := fun (i : Int) =>
        (lo.map (fun l => decide (l ≤ i))).getD true && (hi.map (fun h => decide (i ≤ h))).getD true
      let mk := fun (i : Int) => if inRange i then some (Term.lit (toString i) dt "") else none
      match simple, v with
      | some s, _ => (parseIntLex (collapseWs s)).bind mk
      | _, some (.bool b) => mk (if b then 1 else 0)
      | _, some (.num n) =>
        match n with
        | .int i => mk i
        | .dec x => mk (x.m.tdiv (Dec.pow10 x.s))
        | .flt f | .dbl f =>
          if f.isNaN || f.isInf then none else
          let x := floatToDec f
          mk (x.m.tdiv (Dec.pow10 x.s))
      | _, _ => none
    else if dt == xsdDateTime then
      match simple, v with
      | some s, _ => if (parseDateTime (collapseWs s)).isSome then some (.lit (collapseWs s) xsdDateTime "") else none
      | _, some (.dateTime _) => some (.lit lex xsdDateTime "")
      | _, some (.date d) => some (.lit (dateStr d ++ "T00:00:00" ++ tzString d.tz) xsdDateTime "")
      | _, _ => none
    else if dt == xsdDate then
      match simple, v with
      | some s, _ => if (parseDate (collapseWs s)).isSome then some (.lit (collapseWs s) xsdDate "") else none
      | _, some (.date _) => some (.lit lex xsdDate "")
      | _, some (.dateTime d) => some (.lit (dateStr d ++ tzString d.tz) xsdDate "")
      | _, _ => none
    else none
  | _ => none

def castable : List String :=
  [xsdString, xsdBoolean, xsdDouble, xsdFloat, xsdDecimal, xsdDateTime, xsdDate] ++
    integerTypes.map (xsd ·.1)

end CypherLean.Sparql.Functions
