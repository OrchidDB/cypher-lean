import CypherLean.Cypher.Syntax
import CypherLean.Cypher.Temporal

/-!
# openCypher values and their primitive operations

The value domain of openCypher 9 (without temporal and spatial types, which
come later), and the four relations the language uses on it:

* **equality** `=`: three-valued; `null` when either side is null, or when a
  list/map comparison reaches a null without first finding a difference;
* **comparability** `<`: defined within numbers, strings, booleans and lists;
  `null` otherwise;
* **orderability**: the total order `ORDER BY` uses, across all types;
* **equivalence**: what `DISTINCT`, grouping and `UNION` use; like equality
  but `null ≡ null` and `NaN ≡ NaN`.

Integers are 64-bit; overflow is an error, as in openCypher. Floats are IEEE
doubles (Lean's `Float`).

Nodes and relationships are values by identity: they carry an id into the
graph, and reading their labels or properties needs the graph.
-/

namespace CypherLean.Cypher

inductive Value where
  | null
  | bool (b : Bool)
  | int (i : Int)
  | float (f : Float)
  | string (s : String)
  | list (xs : List Value)
  | map (entries : List (String × Value))
  | node (id : Nat)
  | rel (id : Nat)
  /-- A path: its start node, then each relationship with the node it reaches. -/
  | path (start : Nat) (steps : List (Nat × Nat))
  | date (d : CypherDate)
  | localTime (t : CypherLocalTime)
  | time (t : CypherTime)
  | localDateTime (dt : CypherLocalDateTime)
  | dateTime (dt : CypherDateTime)
  | duration (d : CypherDuration)
  deriving Repr, Inhabited

/-- A runtime error, carried through evaluation. -/
abbrev Err := String

abbrev Result (α : Type) := Except Err α

namespace Value

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

/-- Integer results must fit in 64 bits. -/
def checkInt (i : Int) : Result Value :=
  if int64Min ≤ i ∧ i ≤ int64Max then .ok (.int i) else .error "integer overflow"

def ofLiteral : Literal → Result Value
  | .null => .ok .null
  | .bool b => .ok (.bool b)
  | .int i => checkInt i
  | .float f => .ok (.float f)
  | .string s => .ok (.string s)

def isNull : Value → Bool
  | .null => true
  | _ => false

def typeName : Value → String
  | .null => "NULL" | .bool _ => "BOOLEAN" | .int _ => "INTEGER" | .float _ => "FLOAT"
  | .string _ => "STRING" | .list _ => "LIST" | .map _ => "MAP" | .node _ => "NODE"
  | .rel _ => "RELATIONSHIP" | .path _ _ => "PATH"
  | .date _ => "DATE" | .localTime _ => "LOCAL_TIME" | .time _ => "TIME"
  | .localDateTime _ => "LOCAL_DATETIME" | .dateTime _ => "DATETIME"
  | .duration _ => "DURATION"

/-! ## Three-valued logic -/

/-- Kleene truth values as Cypher represents them: `true`, `false`, `null`. -/
abbrev Truth := Option Bool

def ofTruth : Truth → Value
  | some b => .bool b
  | none => .null

/-- A value read as a truth value. Anything other than a boolean or null is a
type error. -/
def truth : Value → Result Truth
  | .bool b => .ok (some b)
  | .null => .ok none
  | v => .error s!"expected BOOLEAN, got {v.typeName}"

def and3 : Truth → Truth → Truth
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def or3 : Truth → Truth → Truth
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def xor3 : Truth → Truth → Truth
  | some a, some b => some (a != b)
  | _, _ => none

def not3 : Truth → Truth := Option.map (!·)

/-! ## Numbers -/

def isNumber : Value → Bool
  | .int _ | .float _ => true
  | _ => false

def posInf : Float := 1.0 / 0.0

def toFloat? : Value → Option Float
  | .int i => some (Float.ofInt i)
  | .float f => some f
  | _ => none

/-- Numeric comparison of an integer and a float, exact for integers that a
double cannot represent. -/
def cmpIntFloat (i : Int) (f : Float) : Option Ordering :=
  if f.isNaN then none
  else if f == Value.posInf then some .lt
  else if f == -Value.posInf then some .gt
  else
    let fi := f.floor
    -- `fi` is an integer-valued double; compare `i` with it, then the fraction.
    let n : Int := if fi < 0 then -((-fi).toUInt64.toNat : Int) else (fi.toUInt64.toNat : Int)
    if i < n then some .lt
    else if i > n then some .gt
    else if f > fi then some .lt
    else some .eq

def cmpFloat (a b : Float) : Option Ordering :=
  if a.isNaN || b.isNaN then none
  else if a < b then some .lt else if a > b then some .gt else some .eq

def cmpNum : Value → Value → Option Ordering
  | .int a, .int b => some (compare a b)
  | .float a, .float b => cmpFloat a b
  | .int a, .float b => cmpIntFloat a b
  | .float a, .int b => (cmpIntFloat b a).map Ordering.swap
  | _, _ => none

/-! ## Equality -/

mutual
/-- Cypher `=`. -/
def eq3 : Value → Value → Truth
  | .null, _ | _, .null => none
  | .bool a, .bool b => some (a == b)
  | .string a, .string b => some (a == b)
  | .node a, .node b => some (a == b)
  | .rel a, .rel b => some (a == b)
  | .path s₁ t₁, .path s₂ t₂ => some (s₁ == s₂ && t₁ == t₂)
  | .date a, .date b => some (a == b)
  | .localTime a, .localTime b => some (a == b)
  | .time a, .time b => some (a == b)
  | .localDateTime a, .localDateTime b => some (a == b)
  | .dateTime a, .dateTime b => some (Temporal.cmpDateTime a b == .eq)
  | .duration a, .duration b => some (a == b)
  | .list xs, .list ys => if xs.length == ys.length then eqList xs ys else some false
  | .map xs, .map ys => eqMap xs ys ys
  | a, b =>
    if a.isNumber && b.isNumber then (cmpNum a b).map (· == .eq) |>.orElse fun _ =>
      -- NaN is not equal to anything
      some false
    else some false

/-- Elementwise: a difference wins over a null. -/
def eqList : List Value → List Value → Truth
  | [], [] => some true
  | x :: xs, y :: ys => match eq3 x y, eqList xs ys with
    | some false, _ | _, some false => some false
    | some true, r => r
    | none, _ => none
  | _, _ => some false

/-- Maps are equal when they have the same keys and equal values. -/
def eqMap : List (String × Value) → List (String × Value) → List (String × Value) → Truth
  | [], _, all => if all.isEmpty then some true else some false
  | (k, v) :: rest, ys, all =>
    match ys.find? (·.1 == k) with
    | none => some false
    | some (_, w) =>
      let all' := all.filter (·.1 != k)
      match eq3 v w, eqMap rest ys all' with
      | some false, _ | _, some false => some false
      | some true, r => r
      | none, _ => none
end

/-! ## Comparability -/

mutual
/-- Cypher `<`, `<=`, `>`, `>=` comparison: `none` when the values are not
comparable or a null is reached. -/
def cmp3 : Value → Value → Option Ordering
  | .null, _ | _, .null => none
  | .bool a, .bool b => some (compare a.toNat b.toNat)
  | .string a, .string b => some (compare a b)
  | .date a, .date b => some (Temporal.cmpDate a b)
  | .localTime a, .localTime b => some (Temporal.cmpLocalTime a b)
  | .time a, .time b => some (Temporal.cmpTime a b)
  | .localDateTime a, .localDateTime b => some (Temporal.cmpLocalDateTime a b)
  | .dateTime a, .dateTime b => some (Temporal.cmpDateTime a b)
  | .list xs, .list ys => cmpList xs ys
  | a, b => cmpNum a b

def cmpList : List Value → List Value → Option Ordering
  | [], [] => some .eq
  | [], _ :: _ => some .lt
  | _ :: _, [] => some .gt
  | x :: xs, y :: ys => match cmp3 x y with
    | some .eq => cmpList xs ys
    | r => r
end

def isNaN : Value → Bool
  | .float f => f.isNaN
  | _ => false

def cmpOp (op : CmpOp) (a b : Value) : Truth :=
  -- A NaN compares false with every number, and is unequal to it.
  if (a.isNaN && b.isNumber) || (b.isNaN && a.isNumber) then
    some (op == .ne)
  else
  match op with
  | .eq => eq3 a b
  | .ne => not3 (eq3 a b)
  | .lt => (cmp3 a b).map (· == .lt)
  | .le => (cmp3 a b).map (· != .gt)
  | .gt => (cmp3 a b).map (· == .gt)
  | .ge => (cmp3 a b).map (· != .lt)

/-! ## Orderability (ORDER BY) -/

/-- Type rank in the global sort order:
`MAP < NODE < RELATIONSHIP < LIST < PATH < STRING < BOOLEAN < NUMBER < NULL`. -/
def rank : Value → Nat
  | .map _ => 0 | .node _ => 1 | .rel _ => 2 | .list _ => 3 | .path _ _ => 4
  | .string _ => 5 | .bool _ => 6 | .int _ | .float _ => 7
  | .duration _ => 8 | .date _ => 9 | .localTime _ => 10 | .time _ => 11
  | .localDateTime _ => 12 | .dateTime _ => 13 | .null => 14

/-- Numbers in ORDER BY: NaN is the greatest number. -/
def orderNum (a b : Value) : Ordering :=
  let nanA := match a with | .float f => f.isNaN | _ => false
  let nanB := match b with | .float f => f.isNaN | _ => false
  match nanA, nanB with
  | true, true => .eq
  | true, false => .gt
  | false, true => .lt
  | false, false => (cmpNum a b).getD .eq

def compareStrs : List String → List String → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => (compare x y).then (compareStrs xs ys)

mutual
/-- The total order of ORDER BY (ascending). -/
def order : Value → Value → Ordering
  | .bool x, .bool y => compare x.toNat y.toNat
  | .string x, .string y => compare x y
  | .node x, .node y => compare x y
  | .rel x, .rel y => compare x y
  | .list xs, .list ys => orderList xs ys
  | .map xs, .map ys => (compareStrs (xs.map (·.1)) (ys.map (·.1))).then (orderEntries xs ys)
  | .path s₁ t₁, .path s₂ t₂ =>
    (compare s₁ s₂).then (compareStrs (t₁.map (toString ·.1)) (t₂.map (toString ·.1)))
  | .date x, .date y => Temporal.cmpDate x y
  | .localTime x, .localTime y => Temporal.cmpLocalTime x y
  | .time x, .time y => Temporal.orderTime x y
  | .localDateTime x, .localDateTime y => Temporal.cmpLocalDateTime x y
  | .dateTime x, .dateTime y => Temporal.orderDateTime x y
  | .duration x, .duration y => Temporal.orderDuration x y
  | a, b => if a.rank != b.rank then compare a.rank b.rank
    else if a.isNumber then orderNum a b else .eq

def orderList : List Value → List Value → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => (order x y).then (orderList xs ys)

def orderEntries : List (String × Value) → List (String × Value) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | (_, x) :: xs, (_, y) :: ys => (order x y).then (orderEntries xs ys)
end

/-- Cypher membership gives a match precedence over an unknown comparison. -/
def listMembership (x : Value) (xs : List Value) : Truth :=
  let comparisons := xs.map (eq3 x)
  if comparisons.contains (some true) then some true
  else if comparisons.contains none then none else some false

/-! ## Equivalence (DISTINCT, grouping) -/

mutual
def equiv : Value → Value → Bool
  | .null, .null => true
  | .float a, .float b => (a.isNaN && b.isNaN) || a == b
  | .list xs, .list ys => equivList xs ys
  | .map xs, .map ys =>
    xs.length == ys.length && equivEntries xs ys
  | a, b => eq3 a b == some true

def equivList : List Value → List Value → Bool
  | [], [] => true
  | x :: xs, y :: ys => equiv x y && equivList xs ys
  | _, _ => false

def equivEntries : List (String × Value) → List (String × Value) → Bool
  | [], _ => true
  | (k, v) :: rest, ys => match ys.find? (·.1 == k) with
    | some (_, w) => equiv v w && equivEntries rest ys
    | none => false
end

/-! ## Arithmetic -/

/-- Integer division truncates toward zero, as in openCypher. -/
def intDiv (a b : Int) : Int := Int.tdiv a b
def intMod (a b : Int) : Int := Int.tmod a b

def floatOp (op : ArithOp) (a b : Float) : Float :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b | .div => a / b
  | .mod => a - b * (a / b).toInt64.toFloat  -- truncated remainder
  | .pow => a ^ b

def arith (op : ArithOp) : Value → Value → Result Value
  | .null, _ | _, .null => .ok .null
  | .int a, .int b => match op with
    | .add => checkInt (a + b)
    | .sub => checkInt (a - b)
    | .mul => checkInt (a * b)
    | .div => if b = 0 then .error "division by zero" else checkInt (intDiv a b)
    | .mod => if b = 0 then .error "division by zero" else checkInt (intMod a b)
    | .pow => .ok (.float (Float.ofInt a ^ Float.ofInt b))
  | .string a, .string b => if op = .add then .ok (.string (a ++ b)) else .error "type error"
  | .string a, .int b => if op = .add then .ok (.string (a ++ toString b)) else .error "type error"
  | .int a, .string b => if op = .add then .ok (.string (toString a ++ b)) else .error "type error"
  | .list xs, .list ys => if op = .add then .ok (.list (xs ++ ys)) else .error "type error"
  | .list xs, y => if op = .add then .ok (.list (xs ++ [y])) else .error "type error"
  | x, .list ys => if op = .add then .ok (.list (x :: ys)) else .error "type error"
  | .date d, .duration dur =>
    match op with
    | .add => .ok (.date (Temporal.addDurationDate d dur))
    | .sub => .ok (.date (Temporal.subDurationDate d dur))
    | _ => .error "type error"
  | .localTime t, .duration dur =>
    match op with
    | .add => .ok (.localTime (Temporal.addDurationLocalTime t dur))
    | .sub => .ok (.localTime (Temporal.subDurationLocalTime t dur))
    | _ => .error "type error"
  | .time t, .duration dur =>
    match op with
    | .add => .ok (.time (Temporal.addDurationTime t dur))
    | .sub => .ok (.time (Temporal.subDurationTime t dur))
    | _ => .error "type error"
  | .localDateTime dt, .duration dur =>
    match op with
    | .add => .ok (.localDateTime (Temporal.addDurationLocalDateTime dt dur))
    | .sub => .ok (.localDateTime (Temporal.subDurationLocalDateTime dt dur))
    | _ => .error "type error"
  | .dateTime dt, .duration dur =>
    match op with
    | .add => .ok (.dateTime (Temporal.addDurationDateTime dt dur))
    | .sub => .ok (.dateTime (Temporal.subDurationDateTime dt dur))
    | _ => .error "type error"
  | .duration dur, .date d => if op = .add then .ok (.date (Temporal.addDurationDate d dur)) else .error "type error"
  | .duration dur, .localTime t => if op = .add then .ok (.localTime (Temporal.addDurationLocalTime t dur)) else .error "type error"
  | .duration dur, .time t => if op = .add then .ok (.time (Temporal.addDurationTime t dur)) else .error "type error"
  | .duration dur, .localDateTime dt => if op = .add then .ok (.localDateTime (Temporal.addDurationLocalDateTime dt dur)) else .error "type error"
  | .duration dur, .dateTime dt => if op = .add then .ok (.dateTime (Temporal.addDurationDateTime dt dur)) else .error "type error"
  | .duration a, .duration b =>
    match op with
    | .add => .ok (.duration (Temporal.addDuration a b))
    | .sub => .ok (.duration (Temporal.subDuration a b))
    | _ => .error "type error"
  | .duration d, .int k =>
    match op with
    | .mul => .ok (.duration (Temporal.mulDurationInt d k))
    | .div => if k == 0 then .error "division by zero" else .ok (.duration (Temporal.scaleDurationFloat d (1.0 / Float.ofInt k)))
    | _ => .error "type error"
  | .int k, .duration d =>
    match op with
    | .mul => .ok (.duration (Temporal.mulDurationInt d k))
    | _ => .error "type error"
  | .duration d, .float f =>
    match op with
    | .mul => .ok (.duration (Temporal.scaleDurationFloat d f))
    | .div => if f == 0.0 then .error "division by zero" else .ok (.duration (Temporal.scaleDurationFloat d (1.0 / f)))
    | _ => .error "type error"
  | .float f, .duration d =>
    match op with
    | .mul => .ok (.duration (Temporal.scaleDurationFloat d f))
    | _ => .error "type error"
  | a, b => match a.toFloat?, b.toFloat? with
    | some x, some y => .ok (.float (floatOp op x y))
    | _, _ => .error s!"cannot apply arithmetic to {a.typeName} and {b.typeName}"

def neg : Value → Result Value
  | .null => .ok .null
  | .int i => checkInt (-i)
  | .float f => .ok (.float (-f))
  | .duration d => .ok (.duration ⟨-d.months, -d.days, -d.seconds, -d.nanoseconds⟩)
  | v => .error s!"cannot negate {v.typeName}"

end Value

end CypherLean.Cypher
