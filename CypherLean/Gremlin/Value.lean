/-!
# Gremlin values

The value domain of the Gremlin traversal language as TinkerPop's Java reference
implementation exposes it: numbers keep their Java type (`Byte`, `Short`,
`Integer`, `Long`, `BigInteger`, `Float`, `Double`, `BigDecimal`), collections
keep insertion order, and graph elements are references by id (their labels and
properties live in the graph).

Three relations are used on values, following TinkerPop 3.7's
`GremlinValueComparator`:

* **comparability** (`P.eq`, `P.lt`, ...): numbers compare by value across types;
  `NaN` is incomparable; other types compare only with themselves; a comparison
  across types is an error, which a filter treats as false;
* **orderability** (`order()`): a total order across all types;
* **Java equality** (`dedup()`, map keys, `group()`): `equals`/`hashCode`, so
  `1` (Integer) and `1L` (Long) are distinct.
-/

namespace CypherLean.Gremlin

/-- The integral Java number types, ordered by width. -/
inductive IntKind where
  | byte | short | int | long | big
  deriving BEq, Repr, Inhabited, DecidableEq

def IntKind.bits : IntKind → Nat
  | .byte => 8 | .short => 16 | .int => 32 | .long => 64 | .big => 128

def IntKind.tag : IntKind → String
  | .byte => "b" | .short => "s" | .int => "i" | .long => "l" | .big => "n"

/-- Java numbers. Floats are stored as doubles already rounded to single precision. -/
inductive Num where
  | int (k : IntKind) (v : Int)
  | float (v : Float)
  | double (v : Float)
  /-- `unscaled × 10^-scale` -/
  | dec (unscaled : Int) (scale : Int)
  deriving Repr, Inhabited

mutual
/-- A Gremlin predicate (`P` / `TextP`). -/
inductive Pred where
  | cmp (op : String) (v : Value)
  | within (vs : Array Value)
  | without (vs : Array Value)
  | between (a b : Value) | inside (a b : Value) | outside (a b : Value)
  | text (op : String) (arg : Value)
  | and (a b : Pred) | or (a b : Pred) | not (a : Pred)

inductive Value where
  | null
  | bool (b : Bool)
  | num (n : Num)
  | str (s : String)
  | list (xs : Array Value)
  | set (xs : Array Value)
  | map (kvs : Array (Value × Value))
  /-- `Map.Entry`, produced by unfolding a map. -/
  | entry (k v : Value)
  | vertex (id : Value)
  | edge (id : Value)
  /-- A vertex property: its id, key, value and owning vertex id. -/
  | vprop (id : Value) (key : String) (value : Value) (owner : Value)
  /-- A property of an edge (owner `.edge id`) or a meta-property (owner `.vprop ..`). -/
  | prop (key : String) (value : Value) (owner : Value)
  /-- A path: objects with their step labels. -/
  | path (objs : Array (Value × Array String))
  /-- Enum constants: `T.label`, `Direction.OUT`, `Merge.onCreate`, ... -/
  | token (kind : String) (name : String)
  /-- `java.util.Date`, milliseconds since the epoch. -/
  | date (millis : Int)
  | pred (p : Pred)
end

instance : Inhabited Value := ⟨.null⟩
instance : Inhabited Pred := ⟨.cmp "eq" .null⟩

/-! ## Exact floating-point conversions -/

namespace FloatBits

def isNaN (x : Float) : Bool := x != x

def nat2Float (q : Nat) : Float := Float.ofNat q

/-- The double nearest to `num / den` (round half to even); `num, den > 0`. -/
def ofRatio (num den : Nat) : Float := Id.run do
  if num == 0 then return 0.0
  let scaled (k : Int) : Nat × Nat :=
    let s := (52 : Int) - k
    if s ≥ 0 then (num * 2 ^ s.toNat, den) else (num, den * 2 ^ (-s).toNat)
  -- find k with 2^52 ≤ num * 2^(52-k) / den < 2^53
  let mut k : Int := (Int.ofNat num.log2) - (Int.ofNat den.log2)
  for _ in [0:4] do
    let (n, d) := scaled k
    let q := n / d
    if q < 2 ^ 52 then k := k - 1
    else if q ≥ 2 ^ 53 then k := k + 1
    else break
  if k > 1023 then return (1.0 / 0.0)
  -- subnormals keep the minimum exponent
  if k < -1022 then k := -1022
  let (n, d) := scaled k
  let mut q := n / d
  let r := n % d
  if 2 * r > d || (2 * r == d && q % 2 == 1) then q := q + 1
  return (nat2Float q).scaleB (k - 52)

/-- Exact rational form of a finite double: `(negative, num, den)`. -/
def toRatio (x : Float) : Bool × Nat × Nat :=
  let bits := x.toBits.toNat
  let neg := bits >>> 63 == 1
  let e := (bits >>> 52) &&& 0x7ff
  let m := bits &&& (2 ^ 52 - 1)
  let (m, e) : Nat × Int := if e == 0 then (m, -1074) else (m + 2 ^ 52, Int.ofNat e - 1075)
  if e ≥ 0 then (neg, m * 2 ^ e.toNat, 1) else (neg, m, 2 ^ (-e).toNat)

def ofDecimal (neg : Bool) (digits : Nat) (exp10 : Int) : Float :=
  let v := if exp10 ≥ 0 then ofRatio (digits * 10 ^ exp10.toNat) 1 else ofRatio digits (10 ^ (-exp10).toNat)
  if neg then -v else v

/-- Shortest decimal digits `(digits, exp10)` with `digits × 10^exp10` rounding back to `x`. -/
def shortest (x : Float) (single : Bool) : Nat × Int := Id.run do
  let (_, num, den) := toRatio x
  if num == 0 then return (0, 0)
  let ax := x.abs
  let mut fallback : Nat × Int := (0, 0)
  for p in [1:18] do
    -- estimate decimal exponent k: 10^k ≤ |x| < 10^(k+1)
    let mut k : Int := (Int.ofNat num.log2 - Int.ofNat den.log2) * 30103 / 100000
    for _ in [0:4] do
      let s := (Int.ofNat p) - 1 - k
      let (n, d) := if s ≥ 0 then (num * 10 ^ s.toNat, den) else (num, den * 10 ^ (-s).toNat)
      let q := n / d
      if q ≥ 10 ^ p then k := k + 1
      else if q < 10 ^ (p - 1) then k := k - 1
      else break
    let s := (Int.ofNat p) - 1 - k
    let (n, d) := if s ≥ 0 then (num * 10 ^ s.toNat, den) else (num, den * 10 ^ (-s).toNat)
    let mut q := n / d
    let r := n % d
    if 2 * r > d || (2 * r == d && q % 2 == 1) then q := q + 1
    let back := ofDecimal false q (-s)
    let ok := if single then back.toFloat32.toFloat == ax else back == ax
    fallback := (q, -s)
    if ok then return (q, -s)
  return fallback

/-- Java's `Double.toString` / `Float.toString` (shortest round-trip digits). -/
def javaString (x : Float) (single : Bool := false) : String := Id.run do
  if isNaN x then return "NaN"
  if x == (1.0 / 0.0 : Float) then return "Infinity"
  if x == (-1.0 / 0.0 : Float) then return "-Infinity"
  let neg := x < 0 || (x == 0 && (1.0 / x) < 0)
  let sign := if neg then "-" else ""
  if x == 0 then return sign ++ "0.0"
  let (q, e) := shortest x single
  let ds := toString q
  let n := ds.length
  -- value = 0.ds × 10^(e + n)
  let point : Int := e + Int.ofNat n   -- digits before the decimal point
  let sci := x.abs ≥ 1.0e7 || x.abs < 1.0e-3
  if !sci then
    if point ≤ 0 then
      return sign ++ "0." ++ String.mk (List.replicate (-point).toNat '0') ++ ds
    else if point.toNat ≥ n then
      return sign ++ ds ++ String.mk (List.replicate (point.toNat - n) '0') ++ ".0"
    else
      return sign ++ (ds.take point.toNat) ++ "." ++ (ds.drop point.toNat)
  else
    let mant := if n == 1 then ds ++ ".0" else (ds.take 1) ++ "." ++ (ds.drop 1)
    return sign ++ mant ++ "E" ++ toString (point - 1)

end FloatBits

/-! ## Numbers -/

namespace Num

def toFloat : Num → Float
  | .int _ v => Float.ofInt v
  | .float v | .double v => v
  | .dec u s => if s ≥ 0 then FloatBits.ofDecimal (u < 0) u.natAbs (-s) else Float.ofInt (u * 10 ^ s.natAbs)

def isNaN : Num → Bool
  | .float v | .double v => FloatBits.isNaN v
  | _ => false

def isFloating : Num → Bool
  | .float _ | .double _ => true
  | _ => false

def f32 (x : Float) : Float := x.toFloat32.toFloat

/-- Wrap an integer into the range of a Java integral type. -/
def wrap (k : IntKind) (v : Int) : Int :=
  match k with
  | .big => v
  | k =>
    let m : Int := 2 ^ k.bits
    let h : Int := 2 ^ (k.bits - 1)
    let r := (v + h) % m
    let r := if r < 0 then r + m else r
    r - h

/-- Exact rational form `(num, den)` with `den > 0`, for finite numbers. -/
def toRat : Num → Int × Nat
  | .int _ v => (v, 1)
  | .float v | .double v =>
    let (neg, n, d) := FloatBits.toRatio v
    (if neg then -Int.ofNat n else Int.ofNat n, d)
  | .dec u s => if s ≥ 0 then (u, 10 ^ s.toNat) else (u * 10 ^ s.natAbs, 1)

def isInf : Num → Bool
  | .float v | .double v => v.isInf
  | _ => false

/-- Value comparison across number types; `none` when NaN is involved. -/
def compare (a b : Num) : Option Ordering :=
  if a.isNaN || b.isNaN then none
  else
    if a.isInf || b.isInf then
      let x := a.toFloat; let y := b.toFloat
      some (if x < y then .lt else if x == y then .eq else .gt)
    else
      let (an, ad) := a.toRat
      let (bn, bd) := b.toRat
      let l := an * Int.ofNat bd
      let r := bn * Int.ofNat ad
      some (if l < r then .lt else if l == r then .eq else .gt)

/-- `Double.compare`-style total order (NaN greatest), used by orderability. -/
def totalCompare (a b : Num) : Ordering :=
  match a.isNaN, b.isNaN with
  | true, true => .eq
  | true, false => .gt
  | false, true => .lt
  | false, false => (compare a b).getD .eq

/-- Java `equals`: same class and same value. -/
def javaEq : Num → Num → Bool
  | .int k a, .int k' b => k == k' && a == b
  | .float a, .float b => a.toBits == b.toBits || (FloatBits.isNaN a && FloatBits.isNaN b)
  | .double a, .double b => a.toBits == b.toBits || (FloatBits.isNaN a && FloatBits.isNaN b)
  | .dec u s, .dec u' s' => u == u' && s == s'
  | _, _ => false

/-- The common class of `NumberHelper.getHighestCommonNumberClass`: (bits, floating). -/
def classOf : Num → Nat × Bool
  | .int k _ => (k.bits, false)
  | .float _ => (32, true)
  | .double _ => (64, true)
  | .dec _ _ => (128, true)

def ofInt (bits : Nat) (v : Int) : Num :=
  let k := if bits ≤ 8 then IntKind.byte else if bits ≤ 16 then .short else if bits ≤ 32 then .int
    else if bits ≤ 64 then .long else .big
  .int k (wrap k v)

def toDec : Num → Int × Int
  | .dec u s => (u, s)
  | .int _ v => (v, 0)
  | .float v => let (q, e) := FloatBits.shortest v true; ((if v < 0 then -1 else 1) * Int.ofNat q, -e)
  | .double v => let (q, e) := FloatBits.shortest v false; ((if v < 0 then -1 else 1) * Int.ofNat q, -e)

def normDec (u : Int) (s : Int) : Num := .dec u s

def binop (forceFp : Bool) (a b : Num)
    (onInt : Int → Int → Int) (onFloat : Float → Float → Float)
    (onDec : (Int × Int) → (Int × Int) → Except String (Int × Int)) : Except String Num := do
  let (ba, fa) := a.classOf
  let (bb, fb) := b.classOf
  let bits := max (max ba bb) 8
  let fp := forceFp || fa || fb
  if fp then
    if bits ≤ 32 then return .float (f32 (onFloat (f32 a.toFloat) (f32 b.toFloat)))
    if bits ≤ 64 then return .double (onFloat a.toFloat b.toFloat)
    let (u, s) ← onDec a.toDec b.toDec
    return .dec u s
  else
    match a, b with
    | .int _ x, .int _ y => return ofInt bits (onInt x y)
    | _, _ => return ofInt bits (onInt a.toRat.1 b.toRat.1)

/-- Convert to the class described by `(bits, floating)`. -/
def castTo (bits : Nat) (fp : Bool) (n : Num) : Num :=
  if fp then
    if bits ≤ 32 then .float (f32 n.toFloat)
    else if bits ≤ 64 then .double n.toFloat
    else let (u, s) := n.toDec; .dec u s
  else ofInt bits n.toRat.1

/-- `NumberHelper`'s common class of two numbers. -/
def commonClass (a b : Num) : Nat × Bool :=
  let (ba, fa) := a.classOf
  let (bb, fb) := b.classOf
  (max (max ba bb) 8, fa || fb)

def decAlign (a b : Int × Int) : Int × Int × Int :=
  let s := max a.2 b.2
  (a.1 * 10 ^ (s - a.2).toNat, b.1 * 10 ^ (s - b.2).toNat, s)

def add (a b : Num) : Except String Num :=
  binop false a b (· + ·) (· + ·) (fun x y => let (p, q, s) := decAlign x y; pure (p + q, s))

def sub (a b : Num) : Except String Num :=
  binop false a b (· - ·) (· - ·) (fun x y => let (p, q, s) := decAlign x y; pure (p - q, s))

def mul (a b : Num) : Except String Num :=
  binop false a b (· * ·) (· * ·) (fun x y => pure (x.1 * y.1, x.2 + y.2))

/-- Java division: integral types truncate, and dividing an integer by zero fails. -/
def div (a b : Num) (forceFp : Bool := false) : Except String Num := do
  let (_, fa) := a.classOf
  let (_, fb) := b.classOf
  if !(forceFp || fa || fb) && b.toRat.1 == 0 then throw "Division by zero"
  binop forceFp a b (fun x y => x.tdiv y) (· / ·) (fun x y => do
    if y.1 == 0 then throw "Division by zero"
    -- BigDecimal division with 34 significant digits (MathContext.DECIMAL128-like)
    let scale : Int := 34
    let (p, q, _) := decAlign x y
    let n := p * 10 ^ scale.toNat
    let r := n.tdiv q
    pure (r, scale))

def neg : Num → Num
  | .int k v => .int k (wrap k (-v))
  | .float v => .float (-v)
  | .double v => .double (-v)
  | .dec u s => .dec (-u) s

def toJavaString : Num → String
  | .int _ v => toString v
  | .float v => FloatBits.javaString v true
  | .double v => FloatBits.javaString v
  | .dec u s =>
    if s ≤ 0 then toString (u * 10 ^ s.natAbs)
    else
      let neg := u < 0
      let ds := toString u.natAbs
      let ds := if ds.length ≤ s.toNat then String.mk (List.replicate (s.toNat + 1 - ds.length) '0') ++ ds else ds
      let cut := ds.length - s.toNat
      (if neg then "-" else "") ++ ds.take cut ++ "." ++ ds.drop cut

end Num

/-! ## Values -/

namespace Value

def int (v : Int) : Value := .num (.int .int v)
def long (v : Int) : Value := .num (.int .long v)
def double (v : Float) : Value := .num (.double v)

def typeRank : Value → Nat
  | .null => 0 | .bool _ => 1 | .num _ => 2 | .date _ => 3 | .str _ => 4
  | .vertex _ => 6 | .edge _ => 7 | .vprop .. => 8 | .prop .. => 9 | .path _ => 10
  | .set _ => 11 | .list _ => 12 | .map _ => 13 | .entry .. => 13 | .token .. => 4 | .pred _ => 15

def isElement : Value → Bool
  | .vertex _ | .edge _ | .vprop .. => true
  | _ => false

def elementId? : Value → Option Value
  | .vertex i | .edge i | .vprop i .. => some i
  | _ => none

mutual
/-- Java `equals`. -/
partial def javaEq : Value → Value → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a.javaEq b
  | .str a, .str b => a == b
  | .date a, .date b => a == b
  | .list a, .list b => a.size == b.size && (a.zip b).all (fun (x, y) => javaEq x y)
  | .set a, .set b => a.size == b.size && a.all (fun x => b.any (javaEq x))
  | .map a, .map b => a.size == b.size && a.all (fun (k, v) => b.any (fun (k', v') => javaEq k k' && javaEq v v'))
  | .entry k v, .entry k' v' => javaEq k k' && javaEq v v'
  | .vertex a, .vertex b => javaEq a b
  | .edge a, .edge b => javaEq a b
  | .vprop a .., .vprop b .. => javaEq a b
  | .prop k v _, .prop k' v' _ => k == k' && javaEq v v'
  | .path a, .path b => a.size == b.size && (a.zip b).all (fun (x, y) => javaEq x.1 y.1)
  | .token k n, .token k' n' => k == k' && n == n'
  | _, _ => false
end

/-- Comparability `eq` (P.eq): numbers by value, NaN never equal. -/
partial def eqC : Value → Value → Bool
  | .num a, .num b => a.compare b == some .eq
  | .list a, .list b => a.size == b.size && (a.zip b).all (fun (x, y) => eqC x y)
  | .set a, .set b => a.size == b.size && a.all (fun x => b.any (eqC x))
  | .map a, .map b => a.size == b.size && a.all (fun (k, v) => b.any (fun (k', v') => eqC k k' && eqC v v'))
  | .path a, .path b => a.size == b.size && (a.zip b).all (fun (x, y) => eqC x.1 y.1)
  | .entry k v, .entry k' v' => eqC k k' && eqC v v'
  | a, b => javaEq a b

def cmpStr (a b : String) : Ordering :=
  -- Java String.compareTo compares UTF-16 code units; code points agree outside surrogates
  compareOfLessAndEq a b

/-- Comparability ordering (P.lt etc.); `none` when the values are not comparable. -/
partial def cmpC : Value → Value → Option Ordering
  | .num a, .num b => a.compare b
  | .str a, .str b => some (cmpStr a b)
  | .bool a, .bool b => some (compareOfLessAndEq (if a then 1 else 0 : Nat) (if b then 1 else 0))
  | .date a, .date b => some (compareOfLessAndEq a b)
  | .null, .null => some .eq
  | .list a, .list b => Id.run do
    for (x, y) in a.zip b do
      match cmpC x y with
      | some .eq => pure ()
      | r => return r
    return some (compareOfLessAndEq a.size b.size)
  | a@(.vertex _), b@(.vertex _) | a@(.edge _), b@(.edge _) | a@(.vprop ..), b@(.vprop ..) =>
    if javaEq a b then some .eq else none
  | a, b => if javaEq a b then some .eq else none

mutual
/-- Orderability: the total order `order()` uses. -/
partial def orderCmp (a b : Value) : Ordering :=
  let ra := a.typeRank
  let rb := b.typeRank
  if ra != rb then compareOfLessAndEq ra rb
  else match a, b with
  | .bool x, .bool y => compareOfLessAndEq (if x then 1 else 0 : Nat) (if y then 1 else 0)
  | .num x, .num y => x.totalCompare y
  | .date x, .date y => compareOfLessAndEq x y
  | .str x, .str y | .str x, .token _ y | .token _ x, .str y => cmpStr x y
  | .vertex x, .vertex y | .edge x, .edge y => orderCmp x y
  | .vprop x .., .vprop y .. => orderCmp x y
  | .prop k v _, .prop k' v' _ => match cmpStr k k' with
    | .eq => orderCmp v v'
    | o => o
  | .path x, .path y => seqCmp (x.map (·.1)) (y.map (·.1))
  | .list x, .list y | .set x, .set y => seqCmp x y
  | .map x, .map y =>
    let sx := x.qsort (fun p q => orderCmp p.1 q.1 == .lt)
    let sy := y.qsort (fun p q => orderCmp p.1 q.1 == .lt)
    seqCmp (sx.map (fun (k, v) => Value.list #[k, v])) (sy.map (fun (k, v) => Value.list #[k, v]))
  | .token _ x, .token _ y => cmpStr x y
  | .entry k v, .entry k' v' => match orderCmp k k' with
    | .eq => orderCmp v v'
    | o => o
  | .entry k v, .map y => orderCmp (.map #[(k, v)]) (.map y)
  | .map x, .entry k v => orderCmp (.map x) (.map #[(k, v)])
  | _, _ => .eq

partial def seqCmp (x y : Array Value) : Ordering := Id.run do
  for (p, q) in x.zip y do
    match orderCmp p q with
    | .eq => pure ()
    | o => return o
  return compareOfLessAndEq x.size y.size
end

/-- `toString` of a value, as Java renders it (used by `asString`, `concat`, ...). -/
partial def javaString : Value → String
  | .null => "null"
  | .bool b => toString b
  | .num n => n.toJavaString
  | .str s => s
  | .list xs => "[" ++ ", ".intercalate (xs.map javaString).toList ++ "]"
  | .set xs => "[" ++ ", ".intercalate (xs.map javaString).toList ++ "]"
  | .map kvs => "{" ++ ", ".intercalate (kvs.map (fun (k, v) => javaString k ++ "=" ++ javaString v)).toList ++ "}"
  | .entry k v => javaString k ++ "=" ++ javaString v
  | .vertex i => "v[" ++ javaString i ++ "]"
  | .edge i => "e[" ++ javaString i ++ "]"
  | .vprop _ k v _ => "vp[" ++ k ++ "->" ++ javaString v ++ "]"
  | .prop k v _ => "p[" ++ k ++ "->" ++ javaString v ++ "]"
  | .path os => "path[" ++ ", ".intercalate (os.map (fun o => javaString o.1)).toList ++ "]"
  | .token _ n => n
  | .date ms => toString ms
  | .pred _ => "P"

/-- A string key that is equal exactly when values are Java-equal (for hashing). -/
partial def hashKey : Value → String
  | .null => "N"
  | .bool b => s!"B{b}"
  | .num (.int k v) => s!"I{k.tag}{v}"
  | .num (.float v) => if FloatBits.isNaN v then "FNaN" else s!"F{v.toBits}"
  | .num (.double v) => if FloatBits.isNaN v then "DNaN" else s!"D{v.toBits}"
  | .num (.dec u s) => s!"M{u}e{s}"
  | .str s => "S" ++ s
  | .list xs => "L[" ++ ",".intercalate (xs.map hashKey).toList ++ "]"
  | .set xs => "Z[" ++ ",".intercalate ((xs.map hashKey).qsort (· < ·)).toList ++ "]"
  | .map kvs => "M{" ++ ",".intercalate ((kvs.map fun (k, v) => hashKey k ++ ":" ++ hashKey v).qsort (· < ·)).toList ++ "}"
  | .entry k v => "E" ++ hashKey k ++ "=" ++ hashKey v
  | .vertex i => "V" ++ hashKey i
  | .edge i => "G" ++ hashKey i
  | .vprop i .. => "Q" ++ hashKey i
  | .prop k v _ => "P" ++ k ++ "=" ++ hashKey v
  | .path os => "H[" ++ ",".intercalate (os.map (hashKey ·.1)).toList ++ "]"
  | .token k n => "T" ++ k ++ "." ++ n
  | .date ms => s!"A{ms}"
  | .pred _ => "?"

/-- Insertion into a list-backed set under Java equality. -/
def setInsert (xs : Array Value) (x : Value) : Array Value :=
  if xs.any (javaEq x) then xs else xs.push x

def mapGet? (kvs : Array (Value × Value)) (k : Value) : Option Value :=
  (kvs.find? (fun (k', _) => javaEq k k')).map (·.2)

def mapPut (kvs : Array (Value × Value)) (k v : Value) : Array (Value × Value) :=
  match kvs.findIdx? (fun (k', _) => javaEq k k') with
  | some i => kvs.set! i (k, v)
  | none => kvs.push (k, v)

end Value

end CypherLean.Gremlin
