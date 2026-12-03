/-!
# RDF terms and XSD values

RDF terms as SPARQL sees them: IRIs, blank nodes and literals (lexical form,
datatype IRI, language tag). Simple literals are `xsd:string` literals, as in
RDF 1.1. Typed views of literals (numerics with type promotion, booleans,
strings, date/times) are computed on demand; a literal whose lexical form is
not valid for its datatype has no typed view (it is "ill-formed").
-/

namespace CypherLean.Sparql

def xsdNs := "http://www.w3.org/2001/XMLSchema#"
def rdfNs := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def xsd (s : String) : String := xsdNs ++ s
def xsdString := xsd "string"
def xsdBoolean := xsd "boolean"
def xsdInteger := xsd "integer"
def xsdDecimal := xsd "decimal"
def xsdFloat := xsd "float"
def xsdDouble := xsd "double"
def xsdDateTime := xsd "dateTime"
def xsdDate := xsd "date"
def xsdDayTimeDuration := xsd "dayTimeDuration"
def rdfLangString := rdfNs ++ "langString"

inductive Term where
  | iri (value : String)
  | bnode (label : String)
  | lit (lex : String) (dt : String) (lang : String)
  deriving Repr, Inhabited

/-- Term equality; language tags compare case-insensitively. -/
def Term.beq : Term → Term → Bool
  | .iri a, .iri b => a == b
  | .bnode a, .bnode b => a == b
  | .lit l1 d1 g1, .lit l2 d2 g2 => l1 == l2 && d1 == d2 && g1.toLower == g2.toLower
  | _, _ => false

instance : BEq Term := ⟨Term.beq⟩

instance : Hashable Term where
  hash
    | .iri a => mixHash 1 (hash a)
    | .bnode a => mixHash 2 (hash a)
    | .lit l d g => mixHash 3 (mixHash (hash l) (mixHash (hash d) (hash g.toLower)))

namespace Term
def str (s : String) : Term := .lit s xsdString ""
def langStr (s l : String) : Term := .lit s rdfLangString l
def int (n : Int) : Term := .lit (toString n) xsdInteger ""
def bool (b : Bool) : Term := .lit (if b then "true" else "false") xsdBoolean ""
def isLit : Term → Bool | .lit .. => true | _ => false
def isIri : Term → Bool | .iri _ => true | _ => false
def isBnode : Term → Bool | .bnode _ => true | _ => false
end Term

/-! ## Decimal arithmetic: `m * 10^-s`, exact. -/

structure Dec where
  m : Int
  s : Nat
  deriving Inhabited, Repr

namespace Dec
def pow10 (n : Nat) : Int := (10 : Int) ^ n

partial def normalize (d : Dec) : Dec :=
  if d.s > 0 && d.m % 10 == 0 then normalize ⟨d.m / 10, d.s - 1⟩ else d

def ofInt (i : Int) : Dec := ⟨i, 0⟩
def align (a b : Dec) : Int × Int × Nat :=
  let s := max a.s b.s
  (a.m * pow10 (s - a.s), b.m * pow10 (s - b.s), s)
def add (a b : Dec) : Dec := let (x, y, s) := align a b; normalize ⟨x + y, s⟩
def sub (a b : Dec) : Dec := let (x, y, s) := align a b; normalize ⟨x - y, s⟩
def mul (a b : Dec) : Dec := normalize ⟨a.m * b.m, a.s + b.s⟩
def neg (a : Dec) : Dec := ⟨-a.m, a.s⟩
def cmp (a b : Dec) : Ordering := let (x, y, _) := align a b; compare x y
def isZero (a : Dec) : Bool := a.m == 0
/-- Division with 24 fractional digits, truncated toward zero. -/
def div (a b : Dec) : Option Dec :=
  if b.m == 0 then none else
  let p := 24
  let num := a.m * pow10 (b.s + p)
  let den := b.m * pow10 a.s
  some (normalize ⟨num.tdiv den, p⟩)

/-- Floor toward negative infinity of the value, as an integer. -/
def floorInt (a : Dec) : Int := a.m.fdiv (pow10 a.s)
def ceilInt (a : Dec) : Int := -((-a.m).fdiv (pow10 a.s))

def toString (d : Dec) : String :=
  let d := normalize d
  let neg := d.m < 0
  let digits := Nat.repr d.m.natAbs
  let body :=
    if d.s == 0 then digits ++ ".0"
    else
      let digits := if digits.length ≤ d.s then String.mk (List.replicate (d.s + 1 - digits.length) '0') ++ digits else digits
      let k := digits.length - d.s
      String.mk (digits.toList.take k) ++ "." ++ String.mk (digits.toList.drop k)
  (if neg then "-" else "") ++ body

def toFloat (d : Dec) : Float :=
  let f := Float.ofScientific d.m.natAbs true d.s
  if d.m < 0 then -f else f
end Dec

/-! ## Lexical parsing helpers -/

def allDigits (cs : List Char) : Bool := !cs.isEmpty && cs.all Char.isDigit

def stripSign (s : String) : Bool × String :=
  if s.startsWith "-" then (true, s.drop 1)
  else if s.startsWith "+" then (false, s.drop 1) else (false, s)

def parseIntLex (s : String) : Option Int :=
  let (neg, body) := stripSign s
  if allDigits body.toList then
    let n := body.toNat!
    some (if neg then -(n : Int) else n)
  else none

def parseDecLex (s : String) : Option Dec :=
  let (neg, body) := stripSign s
  match body.splitOn "." with
  | [w] => if allDigits w.toList then some ⟨(if neg then -1 else 1) * w.toNat!, 0⟩ else none
  | [w, f] =>
    if (w.isEmpty && f.isEmpty) || !(w.toList.all Char.isDigit) || !(f.toList.all Char.isDigit) then none
    else
      let n := (w ++ f).toNat!
      some (Dec.normalize ⟨(if neg then -1 else 1) * n, f.length⟩)
  | _ => none

/-- Exact scientific form of a double lexical: mantissa digits and base-10 exponent. -/
def parseSci (s : String) : Option (Bool × Nat × Int) := do
  let (neg, body) := stripSign s
  let lower := body.toLower
  let (mant, ex) ← match lower.splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m, e] => do let e ← parseIntLex e; some (m, e)
    | _ => none
  let d ← parseDecLex mant
  some (neg, d.m.natAbs, ex - d.s)

def floatOfSci (neg : Bool) (m : Nat) (e : Int) : Float :=
  let f := if e ≥ 0 then Float.ofScientific (m * 10 ^ e.toNat) false 0
    else Float.ofScientific m true (-e).toNat
  if neg then -f else f

def parseDoubleLex (s : String) : Option Float :=
  match s with
  | "INF" | "+INF" => some (1.0 / 0.0)
  | "-INF" => some (-1.0 / 0.0)
  | "NaN" => some (0.0 / 0.0)
  | _ =>
    if s.any (fun c => c.isAlpha && c != 'e' && c != 'E') then none
    else (parseSci s).map fun (neg, m, e) => floatOfSci neg m e

def roundToFloat32 (f : Float) : Float := f.toFloat32.toFloat

/-- Exact dyadic decomposition of a finite double: `|f| = m * 2^e`. -/
def floatParts (f : Float) : Nat × Int :=
  let bits := f.toBits.toNat
  let expBits := (bits >>> 52) % 2048
  let frac := bits % (2 ^ 52)
  if expBits == 0 then (frac, -1074) else (frac + 2 ^ 52, (expBits : Int) - 1075)

/-- Round `num/den` (positive) to the nearest integer, ties to even. -/
def roundDiv (num den : Nat) : Nat :=
  let q := num / den
  let r := num % den
  if 2 * r > den then q + 1 else if 2 * r < den then q else if q % 2 == 0 then q else q + 1

def numDigits (n : Nat) : Nat := (toString n).length

/-- Shortest decimal digits `d` and exponent `k` with `|f| ≈ d * 10^k` that round-trip. -/
def shortestDigits (f : Float) (single : Bool) : Nat × Int := Id.run do
  let f := f.abs
  let (m, e) := floatParts f
  let (num, den) : Nat × Nat := if e ≥ 0 then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)
  -- decimal exponent estimate: value in [10^k, 10^(k+1))
  let k : Int := (numDigits (num / den) : Int) - 1
  let k := if num / den == 0 then
      -- value < 1: count leading zeros
      Id.run do
        let mut kk : Int := -1
        let mut scaled := num * 10
        while scaled / den == 0 do
          scaled := scaled * 10
          kk := kk - 1
        pure kk
    else k
  for n in [1:18] do
    let shift : Int := (n : Int) - 1 - k
    let (sn, sd) := if shift ≥ 0 then (num * 10 ^ shift.toNat, den) else (num, den * 10 ^ (-shift).toNat)
    let d := roundDiv sn sd
    let ex : Int := -shift
    let back := floatOfSci false d ex
    let ok := if single then back.toFloat32.toBits == f.toFloat32.toBits else back.toBits == f.toBits
    if ok then
      -- strip trailing zeros
      let mut d := d
      let mut ex := ex
      while d > 0 && d % 10 == 0 do
        d := d / 10
        ex := ex + 1
      return (d, ex)
  return (roundDiv num den, 0)

/-- Canonical XSD lexical form of a double (or float): `1.5E2`, `INF`, `NaN`. -/
def floatCanonical (f : Float) (single := false) : String :=
  if f.isNaN then "NaN"
  else if f.isInf then (if f > 0 then "INF" else "-INF")
  else
    let neg := f < 0 || (f == 0 && (f.toBits >>> 63) == 1)
    let sign := if neg then "-" else ""
    if f == 0 then sign ++ "0.0E0" else
    let (d, ex) := shortestDigits f single
    let ds := toString d
    let n := ds.length
    let first := String.mk (ds.toList.take 1)
    let rest := String.mk (ds.toList.drop 1)
    let rest := if rest.isEmpty then "0" else rest
    let exp : Int := ex + (n : Int) - 1
    sign ++ first ++ "." ++ rest ++ "E" ++ toString exp

/-- Exact decimal of a finite double (via its shortest round-trip digits). -/
def floatToDec (f : Float) (single := false) : Dec :=
  if f == 0 then ⟨0, 0⟩ else
  let (d, ex) := shortestDigits f single
  let m : Int := if f < 0 then -(d : Int) else d
  if ex ≥ 0 then ⟨m * Dec.pow10 ex.toNat, 0⟩ else Dec.normalize ⟨m, (-ex).toNat⟩

/-! ## Numerics with type promotion -/

inductive Num where
  | int (v : Int)
  | dec (v : Dec)
  | flt (v : Float)
  | dbl (v : Float)
  deriving Inhabited

namespace Num
def rank : Num → Nat | .int _ => 0 | .dec _ => 1 | .flt _ => 2 | .dbl _ => 3
def toDec : Num → Dec
  | .int i => ⟨i, 0⟩ | .dec d => d | .flt f => floatToDec f true | .dbl f => floatToDec f
def toFloat : Num → Float
  | .int i => if i < 0 then -(Float.ofNat i.natAbs) else Float.ofNat i.natAbs
  | .dec d => d.toFloat | .flt f => f | .dbl f => f
def promote (n : Num) (r : Nat) : Num :=
  match r with
  | 0 => n
  | 1 => .dec n.toDec
  | 2 => .flt (roundToFloat32 n.toFloat)
  | _ => .dbl n.toFloat

def toTerm : Num → Term
  | .int i => .lit (toString i) xsdInteger ""
  | .dec d => .lit d.toString xsdDecimal ""
  | .flt f => .lit (floatCanonical f true) xsdFloat ""
  | .dbl f => .lit (floatCanonical f) xsdDouble ""

def binop (a b : Num) (fi : Int → Int → Option Num) (fd : Dec → Dec → Option Num)
    (ff : Float → Float → Float) : Option Num :=
  let r := max a.rank b.rank
  match a.promote r, b.promote r with
  | .int x, .int y => fi x y
  | .dec x, .dec y => fd x y
  | .flt x, .flt y => some (.flt (roundToFloat32 (ff x y)))
  | .dbl x, .dbl y => some (.dbl (ff x y))
  | _, _ => none

def add (a b : Num) : Option Num := binop a b (fun x y => some (.int (x + y))) (fun x y => some (.dec (x.add y))) (· + ·)
def sub (a b : Num) : Option Num := binop a b (fun x y => some (.int (x - y))) (fun x y => some (.dec (x.sub y))) (· - ·)
def mul (a b : Num) : Option Num := binop a b (fun x y => some (.int (x * y))) (fun x y => some (.dec (x.mul y))) (· * ·)
def div (a b : Num) : Option Num :=
  binop a b (fun x y => (Dec.div ⟨x, 0⟩ ⟨y, 0⟩).map .dec) (fun x y => (x.div y).map .dec) (· / ·)
def neg : Num → Num
  | .int i => .int (-i) | .dec d => .dec d.neg | .flt f => .flt (-f) | .dbl f => .dbl (-f)

def isNaN : Num → Bool | .flt f | .dbl f => f.isNaN | _ => false
/-- Numeric comparison; `none` when unordered (NaN). -/
def cmp (a b : Num) : Option Ordering :=
  let r := max a.rank b.rank
  match a.promote r, b.promote r with
  | .int x, .int y => some (compare x y)
  | .dec x, .dec y => some (x.cmp y)
  | .flt x, .flt y | .dbl x, .dbl y =>
    if x.isNaN || y.isNaN then none
    else if x < y then some .lt else if x == y then some .eq else some .gt
  | _, _ => none
def isZero : Num → Bool
  | .int i => i == 0 | .dec d => d.m == 0 | .flt f | .dbl f => f == 0
end Num

def integerTypes : List (String × Option Int × Option Int) := [
  ("integer", none, none), ("nonPositiveInteger", none, some 0), ("negativeInteger", none, some (-1)),
  ("long", some (-9223372036854775808), some 9223372036854775807),
  ("int", some (-2147483648), some 2147483647), ("short", some (-32768), some 32767),
  ("byte", some (-128), some 127), ("nonNegativeInteger", some 0, none),
  ("unsignedLong", some 0, some 18446744073709551615), ("unsignedInt", some 0, some 4294967295),
  ("unsignedShort", some 0, some 65535), ("unsignedByte", some 0, some 255),
  ("positiveInteger", some 1, none)]

def integerType? (dt : String) : Option (Option Int × Option Int) :=
  if dt.startsWith xsdNs then
    (integerTypes.find? (·.1 == dt.drop xsdNs.length)).map (·.2)
  else none

def isNumericDt (dt : String) : Bool :=
  dt == xsdDecimal || dt == xsdFloat || dt == xsdDouble || (integerType? dt).isSome

def trimWs (s : String) : String := s.trim

def parseNum (lex dt : String) : Option Num :=
  if let some (lo, hi) := integerType? dt then do
    let i ← parseIntLex lex
    if let some l := lo then guard (l ≤ i)
    if let some h := hi then guard (i ≤ h)
    some (.int i)
  else if dt == xsdDecimal then (parseDecLex lex).map .dec
  else if dt == xsdDouble then (parseDoubleLex lex).map .dbl
  else if dt == xsdFloat then (parseDoubleLex lex).map (.flt ∘ roundToFloat32)
  else none

/-! ## Date and time -/

structure DateTime where
  year : Int
  month : Nat
  day : Nat
  hour : Nat := 0
  minute : Nat := 0
  second : Dec := ⟨0, 0⟩
  tz : Option Int := none
  deriving Inhabited

def twoDigits? (s : String) : Option Nat :=
  if s.length == 2 && allDigits s.toList then some s.toNat! else none

def parseTz (s : String) : Option (Option Int) :=
  if s.isEmpty then some none
  else if s == "Z" then some (some 0)
  else if s.length == 6 && (s.get 0 == '+' || s.get 0 == '-') && s.get ⟨3⟩ == ':' then do
    let h ← twoDigits? (s.extract ⟨1⟩ ⟨3⟩)
    let m ← twoDigits? (s.extract ⟨4⟩ ⟨6⟩)
    guard (h ≤ 14 && m < 60)
    let v : Int := (h * 60 + m : Nat)
    some (some (if s.get 0 == '-' then -v else v))
  else none

def daysInMonth (y : Int) (m : Nat) : Nat :=
  match m with
  | 2 => if (y % 4 == 0 && y % 100 != 0) || y % 400 == 0 then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Parse the date part `YYYY-MM-DD`, returning the rest. -/
def parseDatePart (s : String) : Option (Int × Nat × Nat × String) := do
  let (neg, body) := if s.startsWith "-" then (true, s.drop 1) else (false, s)
  let yearDigits := body.takeWhile Char.isDigit
  guard (yearDigits.length ≥ 4)
  let rest := body.drop yearDigits.length
  guard (rest.startsWith "-")
  let mo ← twoDigits? ((rest.drop 1).take 2)
  guard ((rest.drop 3).startsWith "-")
  let d ← twoDigits? ((rest.drop 4).take 2)
  let y : Int := if neg then -(yearDigits.toNat! : Int) else yearDigits.toNat!
  guard (1 ≤ mo && mo ≤ 12 && 1 ≤ d && d ≤ daysInMonth y mo)
  some (y, mo, d, rest.drop 6)

def parseDateTime (s : String) : Option DateTime := do
  let (y, mo, d, rest) ← parseDatePart s
  guard (rest.startsWith "T")
  let rest := rest.drop 1
  let h ← twoDigits? (rest.take 2)
  guard ((rest.drop 2).startsWith ":")
  let mi ← twoDigits? ((rest.drop 3).take 2)
  guard ((rest.drop 5).startsWith ":")
  let rest := rest.drop 6
  let secText := rest.takeWhile (fun c => c.isDigit || c == '.')
  guard (secText.length ≥ 2 && (secText.take 2).all Char.isDigit && (secText.length == 2 || (secText.get ⟨2⟩ == '.' && secText.length > 3)))
  let sec ← parseDecLex secText
  let tz ← parseTz (rest.drop secText.length)
  guard (mi < 60 && (h < 24 || (h == 24 && mi == 0 && sec.m == 0)))
  guard (sec.cmp ⟨60, 0⟩ == .lt)
  some { year := y, month := mo, day := d, hour := h, minute := mi, second := sec, tz }

def parseDate (s : String) : Option DateTime := do
  let (y, mo, d, rest) ← parseDatePart s
  let tz ← parseTz rest
  some { year := y, month := mo, day := d, tz }

/-- Days since 1970-01-01 (proleptic Gregorian). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y.fdiv 400
  let yoe := y - era * 400
  let mp : Int := ((m : Int) + 9) % 12
  let doy := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Seconds on the UTC timeline (local times are treated as UTC). -/
def DateTime.instant (d : DateTime) : Dec :=
  let days := daysFromCivil d.year d.month d.day
  let secs : Int := days * 86400 + (d.hour : Int) * 3600 + (d.minute : Int) * 60 - (d.tz.getD 0) * 60
  Dec.add ⟨secs, 0⟩ d.second

def pad2 (n : Nat) : String := if n < 10 then s!"0{n}" else toString n

def tzString : Option Int → String
  | none => ""
  | some 0 => "Z"
  | some m =>
    let a := m.natAbs
    (if m < 0 then "-" else "+") ++ pad2 (a / 60) ++ ":" ++ pad2 (a % 60)

/-- `xsd:dayTimeDuration` lexical form of a timezone offset. -/
def tzDuration (m : Int) : String :=
  if m == 0 then "PT0S" else
  let a := m.natAbs
  let h := a / 60
  let mi := a % 60
  (if m < 0 then "-" else "") ++ "PT" ++ (if h > 0 then s!"{h}H" else "") ++ (if mi > 0 then s!"{mi}M" else "")

/-! ## Typed views of literals -/

def isKnownDt (dt : String) : Bool :=
  dt == xsdString || dt == xsdBoolean || dt == xsdDateTime || dt == xsdDate || isNumericDt dt || dt == rdfLangString

def parseBool (lex : String) : Option Bool :=
  match lex with
  | "true" | "1" => some true
  | "false" | "0" => some false
  | _ => none

inductive Val where
  | num (n : Num)
  | str (s : String)
  | lang (s : String) (l : String)
  | bool (b : Bool)
  | dateTime (d : DateTime)
  | date (d : DateTime)
  deriving Inhabited

def Term.val? : Term → Option Val
  | .lit lex dt lang =>
    if dt == xsdString then some (.str lex)
    else if dt == rdfLangString || !lang.isEmpty then some (.lang lex lang)
    else if dt == xsdBoolean then (parseBool lex).map .bool
    else if dt == xsdDateTime then (parseDateTime lex).map .dateTime
    else if dt == xsdDate then (parseDate lex).map .date
    else (parseNum lex dt).map .num
  | _ => none

def Term.num? (t : Term) : Option Num :=
  match t.val? with | some (.num n) => some n | _ => none

def Term.isNumeric (t : Term) : Bool := t.num?.isSome

/-- The datatype IRI of a literal (`rdf:langString` for language-tagged ones). -/
def Term.datatype? : Term → Option String
  | .lit _ dt lang => some (if lang.isEmpty then dt else rdfLangString)
  | _ => none

end CypherLean.Sparql
