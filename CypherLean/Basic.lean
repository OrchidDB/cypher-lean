import CypherLean.GraphIR

/-!
# Shared scalar semantics

Both the Graph IR semantics and the SQL IR semantics are parametric in a
scalar domain `α`. They share exactly the primitives in `Scalar` and the
generic list algorithms in this file (stable sort, grouping, DISTINCT).
Everything else is defined twice, once per language, and related only by
proofs.

Trusted assumption: for the column types in the supported PostgreSQL
fragment, PostgreSQL and Cypher agree on these primitives: literal values,
`=`, `<`, ORDER BY order, `+ - * /`, `count`, `sum` (0 when empty), `avg`,
`min`, `max`, list construction (`collect`/`array_agg`) and `size`/
`cardinality`. Text uses a deterministic collation.
-/

namespace CypherLean

open GraphIR

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq

instance : ToWire CmpOp where
  toWire
    | .eq => .str "eq"
    | .ne => .str "ne"
    | .lt => .str "lt"
    | .le => .str "le"
    | .gt => .str "gt"
    | .ge => .str "ge"

instance : FromWire CmpOp where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "eq" => pure .eq
    | "ne" => pure .ne
    | "lt" => pure .lt
    | "le" => pure .le
    | "gt" => pure .gt
    | "ge" => pure .ge
    | other => throw s!"unknown CmpOp constructor {other}"

inductive ArithOp where
  | add | sub | mul | div | mod | pow
  deriving Repr, DecidableEq

instance : ToWire ArithOp where
  toWire
    | .add => .str "add"
    | .sub => .str "sub"
    | .mul => .str "mul"
    | .div => .str "div"
    | .mod => .str "mod"
    | .pow => .str "pow"

instance : FromWire ArithOp where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "add" => pure .add
    | "sub" => pure .sub
    | "mul" => pure .mul
    | "div" => pure .div
    | "mod" => pure .mod
    | "pow" => pure .pow
    | other => throw s!"unknown ArithOp constructor {other}"

inductive AggFn where
  | countStar | count | countDistinct | sum | avg | min | max | collect | collectDistinct | collectList
  deriving Repr, DecidableEq

instance : ToWire AggFn where
  toWire
    | .countStar => .str "countStar"
    | .count => .str "count"
    | .countDistinct => .str "countDistinct"
    | .sum => .str "sum"
    | .avg => .str "avg"
    | .min => .str "min"
    | .max => .str "max"
    | .collect => .str "collect"
    | .collectDistinct => .str "collectDistinct"
    | .collectList => .str "collectList"

instance : FromWire AggFn where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "countStar" => pure .countStar
    | "count" => pure .count
    | "countDistinct" => pure .countDistinct
    | "sum" => pure .sum
    | "avg" => pure .avg
    | "min" => pure .min
    | "max" => pure .max
    | "collect" => pure .collect
    | "collectDistinct" => pure .collectDistinct
    | "collectList" => pure .collectList
    | other => throw s!"unknown AggFn constructor {other}"

class Scalar (α : Type) where
  ofLit : Lit → Option α
  ofBool : Bool → α
  truth : α → Option Bool
  ofNat : Nat → α
  /-- Comparison for `<` and friends; `none` when incomparable (NULL). -/
  compare : α → α → Option Ordering
  /-- Total order used by ORDER BY. -/
  order : α → α → Ordering
  arith : ArithOp → α → α → Option α
  /-- `sum` of the non-NULL values; zero when there are none. -/
  sum : List α → α
  avg : List α → Option α
  min : List α → Option α
  max : List α → Option α
  mkList : List α → α
  /-- Elements of a PostgreSQL array in storage order, retaining null elements. -/
  nullableList : List (Option α) → α
  elements : α → List (Option α)
  size : α → Option α
  abs : α → Option α
  /-- Cypher three-valued equality on non-NULL scalars. -/
  cypherEq : α → α → Option Bool
  /-- Cypher equivalence used by DISTINCT, grouping, and UNION. -/
  equiv : α → α → Bool
  /-- Unary negation. -/
  neg : α → Option α
  /-- String predicate (`startsWith`, `endsWith`, `contains`). -/
  strPred : String → α → α → Option Bool
  /-- Scalar function evaluation (`toLower`, `date`, `duration`, etc.). -/
  evalFn : String → List (Option α) → Option α
  truth_ofBool : ∀ b, truth (ofBool b) = some b
  ofLit_null : ofLit .null = none
  ofLit_bool : ∀ b, ofLit (.bool b) = some (ofBool b)
  /-- The SQL literal `0` is the count of an empty group. -/
  ofLit_zero : ofLit (.int 0) = some (ofNat 0)
  /-- Constructing a SQL array preserves its elements. -/
  nullableList_inj : ∀ xs ys, nullableList xs = nullableList ys → xs = ys

def uniqueBy [DecidableEq β] (f : γ → β) : List γ → List γ
  | [] => []
  | x :: xs => if xs.any (fun y => decide (f y = f x)) then uniqueBy f xs else x :: uniqueBy f xs

theorem mem_uniqueBy_id [DecidableEq β] {x : β} : ∀ {l : List β}, x ∈ uniqueBy id l ↔ x ∈ l
  | [] => by simp [uniqueBy]
  | y :: ys => by
    simp only [uniqueBy]
    split
    · rename_i h
      rw [mem_uniqueBy_id]
      simp only [List.any_eq_true, id, decide_eq_true_eq] at h
      obtain ⟨z, hz, rfl⟩ := h
      constructor
      · exact List.mem_cons_of_mem _
      · intro hx; rcases List.mem_cons.mp hx with rfl | hx
        · exact hz
        · exact hx
    · simp [mem_uniqueBy_id]

/-- `Forall2 R xs ys`: the lists have the same length and related elements
at each position. -/
inductive Forall2 (R : β → γ → Prop) : List β → List γ → Prop where
  | nil : Forall2 R [] []
  | cons {x y xs ys} : R x y → Forall2 R xs ys → Forall2 R (x :: xs) (y :: ys)

section
variable {α : Type} [Scalar α] [DecidableEq α]

/-! ## Three-valued logic over nullable cells -/

def truthOf (c : Option α) : Option Bool := c.bind Scalar.truth

def boolCell (b : Option Bool) : Option α := b.map Scalar.ofBool

def isTrue (c : Option α) : Bool := truthOf c == some true

omit [DecidableEq α] in
theorem isTrue_ofBool (b : Bool) : isTrue (some (Scalar.ofBool b : α)) = b := by
  simp [isTrue, truthOf, Scalar.truth_ofBool]

def not3 : Option Bool → Option Bool
  | some b => some (!b)
  | none => none

def and3 : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def or3 : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def cmpVal (op : CmpOp) (x y : α) : Option α :=
  match op with
  | .eq => some (Scalar.ofBool (decide (x = y)))
  | .ne => some (Scalar.ofBool (!decide (x = y)))
  | .lt => (Scalar.compare x y).map fun o => Scalar.ofBool (o == .lt)
  | .le => (Scalar.compare x y).map fun o => Scalar.ofBool (o != .gt)
  | .gt => (Scalar.compare x y).map fun o => Scalar.ofBool (o == .gt)
  | .ge => (Scalar.compare x y).map fun o => Scalar.ofBool (o != .lt)

def cmpCell (op : CmpOp) : Option α → Option α → Option α
  | some x, some y => cmpVal op x y
  | _, _ => none

theorem isTrue_cmpCell_eq_iff (a b : Option α) :
    isTrue (cmpCell .eq a b) = true ↔ ∃ x, a = some x ∧ b = some x := by
  cases a <;> cases b <;> simp [cmpCell, cmpVal, isTrue, truthOf, Scalar.truth_ofBool, eq_comm]

def cypherEqCell : Option α → Option α → Option α
  | some x, some y => (Scalar.cypherEq x y).map Scalar.ofBool
  | _, _ => none

def cypherNeqCell : Option α → Option α → Option α
  | some x, some y => (Scalar.cypherEq x y).map fun b => Scalar.ofBool (!b)
  | _, _ => none

def negCell : Option α → Option α
  | some x => Scalar.neg x
  | none => none

def strPredCell (op : String) : Option α → Option α → Option α
  | some x, some y => (Scalar.strPred op x y).map Scalar.ofBool
  | _, _ => none

def xor3 : Option Bool → Option Bool → Option Bool
  | some a, some b => some (a != b)
  | _, _ => none

def xorCell (a b : Option α) : Option α := boolCell (xor3 (truthOf a) (truthOf b))

def arithCell (op : ArithOp) : Option α → Option α → Option α
  | some x, some y => Scalar.arith op x y
  | _, _ => none

def andCell (a b : Option α) : Option α := boolCell (and3 (truthOf a) (truthOf b))
def orCell (a b : Option α) : Option α := boolCell (or3 (truthOf a) (truthOf b))
def notCell (a : Option α) : Option α := boolCell (not3 (truthOf a))

def sizeCell : Option α → Option α
  | some x => Scalar.size x
  | none => none

/-- `CASE WHEN c₁ THEN v₁ … ELSE d END`: the first arm whose condition is true. -/
def caseCell : List (Option α × Option α) → Option α → Option α
  | [], d => d
  | (c, v) :: arms, d => if isTrue c then v else caseCell arms d

/-! ## Aggregates over nullable cells -/

/-- One aggregate over the cells of a group. `countStar` counts rows. -/
def aggCells (fn : AggFn) (cells : List (Option α)) : Option α :=
  let vals := cells.filterMap id
  match fn with
  | .countStar => some (Scalar.ofNat cells.length)
  | .count => some (Scalar.ofNat vals.length)
  | .countDistinct => some (Scalar.ofNat (uniqueBy id vals).length)
  | .sum => some (Scalar.sum vals)
  | .avg => Scalar.avg vals
  | .min => Scalar.min vals
  | .max => Scalar.max vals
  | .collectList => some (Scalar.nullableList cells)
  | .collect => some (Scalar.mkList vals)
  | .collectDistinct => some (Scalar.mkList (uniqueBy id vals))

/-! ## ORDER BY -/

/-- Compare two nullable cells under a direction and NULL placement. -/
def cmpKey (dir : SortDir) (nulls : NullsOrder) : Option α → Option α → Ordering
  | none, none => .eq
  | none, some _ => if nulls = .first then .lt else .gt
  | some _, none => if nulls = .first then .gt else .lt
  | some x, some y => match dir with
    | .asc => Scalar.order x y
    | .desc => Scalar.order y x

def cmpKeys : List (SortDir × NullsOrder) → List (Option α) → List (Option α) → Ordering
  | (d, n) :: ks, x :: xs, y :: ys =>
    match cmpKey d n x y with
    | .eq => cmpKeys ks xs ys
    | o => o
  | _, _, _ => .eq

end

/-- Insert `x` before the first element it strictly precedes. -/
def insertBy (lt : γ → γ → Bool) (x : γ) : List γ → List γ
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

/-- Stable insertion sort: elements are inserted left to right, each after the
elements it does not strictly precede, so ties keep their input order. Both
semantics sort with this function. -/
def sortBy (lt : γ → γ → Bool) (l : List γ) : List γ := l.foldl (fun acc x => insertBy lt x acc) []

theorem mem_insertBy {lt : γ → γ → Bool} {x y : γ} : ∀ {l : List γ}, y ∈ insertBy lt x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insertBy]
  | z :: zs => by
    simp only [insertBy]
    split
    · simp
    · simp only [List.mem_cons, mem_insertBy]; constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem mem_foldl_insertBy {lt : γ → γ → Bool} {y : γ} :
    ∀ {l acc : List γ}, y ∈ l.foldl (fun acc x => insertBy lt x acc) acc ↔ y ∈ acc ∨ y ∈ l
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, mem_foldl_insertBy, mem_insertBy, List.mem_cons]
    constructor
    · rintro ((h | h) | h) <;> simp [h]
    · rintro (h | h | h) <;> simp [h]

theorem mem_sortBy {lt : γ → γ → Bool} {y : γ} {l : List γ} : y ∈ sortBy lt l ↔ y ∈ l := by
  simp [sortBy, mem_foldl_insertBy]

theorem insertBy_never (x : γ) : ∀ l : List γ, insertBy (fun _ _ => false) x l = l ++ [x]
  | [] => rfl
  | y :: ys => by simp [insertBy, insertBy_never x ys]

theorem sortBy_never (l : List γ) : sortBy (fun _ _ => false) l = l := by
  suffices ∀ acc, l.foldl (fun acc x => insertBy (fun _ _ => false) x acc) acc = acc ++ l by
    simpa [sortBy] using this []
  induction l with
  | nil => simp
  | cons x xs ih => intro acc; rw [List.foldl_cons, insertBy_never, ih]; simp

/-- Group by key: groups in order of first appearance, rows in input order. -/
def groupBy [DecidableEq β] (key : γ → β) : List γ → List (List γ)
  | [] => []
  | x :: xs =>
    (x :: xs.filter (fun y => decide (key y = key x))) ::
      groupBy key (xs.filter fun y => !decide (key y = key x))
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (by simp))

/-! ## Except helpers -/

def ensure (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

def findUnique (items : List α) (keeps : α → Bool) (description : String) : Except String α :=
  match items.filter keeps with
  | [item] => .ok item
  | [] => .error s!"missing {description}"
  | _ => .error s!"ambiguous {description}"

theorem bind_ok {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pure_ok {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

theorem ensure_ok {c : Bool} {m : String} {u : Unit} : ensure c m = .ok u ↔ c = true := by
  cases c <;> simp [ensure]

theorem findUnique_filter {items : List α} {keeps : α → Bool} {d : String} {x : α}
    (h : findUnique items keeps d = .ok x) : items.filter keeps = [x] := by
  unfold findUnique at h
  split at h <;> simp_all

theorem flatMap_unique {l : List α} {p : α → Bool} {x : α} {f : α → List β}
    (hu : l.filter p = [x]) (hz : ∀ y ∈ l, p y = false → f y = []) :
    l.flatMap f = f x := by
  induction l with
  | nil => simp at hu
  | cons y ys ih =>
    by_cases hy : p y = true
    · rw [List.filter_cons_of_pos hy] at hu
      obtain ⟨rfl, hrest⟩ := List.cons.inj hu
      have hnil : ys.flatMap f = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro z hz'
        apply hz z (List.mem_cons_of_mem _ hz')
        rw [List.filter_eq_nil_iff] at hrest
        simpa using hrest z hz'
      rw [List.flatMap_cons, hnil, List.append_nil]
    · rw [List.filter_cons_of_neg hy] at hu
      have hfy : f y = [] := hz y (by simp) (by simpa using hy)
      rw [List.flatMap_cons, hfy, List.nil_append]
      exact ih hu (fun z hz' => hz z (List.mem_cons_of_mem _ hz'))

/-- Physical column types supported by the PostgreSQL fragment. -/
inductive Ty where
  | int64 | text | boolean | double | date | timestamp | decimal12_2 | jsonb
  | list (elem : Ty)
  deriving Repr, DecidableEq

private partial def encodeTy : Ty → WireValue
  | .int64 => .str "int64"
  | .text => .str "text"
  | .boolean => .str "boolean"
  | .double => .str "double"
  | .date => .str "date"
  | .timestamp => .str "timestamp"
  | .decimal12_2 => .str "decimal12_2"
  | .jsonb => .str "jsonb"
  | .list field0 =>
      WireValue.tag "list" [("elem", encodeTy field0)]

instance : ToWire Ty := ⟨encodeTy⟩

private partial def decodeTy (value : WireValue) : Except String Ty := do
  let (tag, fields) ← value.tagged?
  match tag with
  | "int64" => pure .int64
  | "text" => pure .text
  | "boolean" => pure .boolean
  | "double" => pure .double
  | "date" => pure .date
  | "timestamp" => pure .timestamp
  | "decimal12_2" => pure .decimal12_2
  | "jsonb" => pure .jsonb
  | "list" => pure (.list (← decodeTy (← fields.getObjVal? "elem")))
  | other => throw s!"unknown Ty constructor {other}"

instance : FromWire Ty := ⟨decodeTy⟩

end CypherLean
