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

wire_enum CmpOp [eq, ne, lt, le, gt, ge]

inductive ArithOp where
  | add | sub | mul | div | mod | pow
  deriving Repr, DecidableEq

wire_enum ArithOp [add, sub, mul, div, mod, pow]

inductive AggFn where
  | countStar | count | countDistinct | sum | avg | min | max | collect | collectDistinct | collectList
  deriving Repr, DecidableEq

wire_enum AggFn [countStar, count, countDistinct, sum, avg, min, max, collect, collectDistinct, collectList]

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
  /-- The SQL literal `1` is the count of a singleton group. -/
  ofLit_one : ofLit (.int 1) = some (ofNat 1)
  /-- Integer literals always evaluate to a non-NULL scalar. -/
  ofLit_int_isSome : ∀ i, (ofLit (.int i)).isSome = true
  /-- String literals always evaluate to a non-NULL scalar. -/
  ofLit_string_isSome : ∀ s, (ofLit (.string s)).isSome = true
  /-- Distinct integer literals do not evaluate to the same scalar. -/
  ofLit_int_inj : ∀ i₁ i₂ x, ofLit (.int i₁) = some x → ofLit (.int i₂) = some x → i₁ = i₂
  /-- Distinct string literals do not evaluate to the same scalar. -/
  ofLit_string_inj : ∀ s₁ s₂ x, ofLit (.string s₁) = some x → ofLit (.string s₂) = some x → s₁ = s₂
  /-- Constructing a SQL array preserves its elements. -/
  nullableList_inj : ∀ xs ys, nullableList xs = nullableList ys → xs = ys
  /-- Natural-number counts compare against zero as `eq` for `0` and `gt` for `n + 1`. -/
  compare_ofNat_zero : ∀ n : Nat, compare (ofNat n) (ofNat 0) = some (if n = 0 then .eq else .gt)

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

theorem uniqueBy_id_nodup [DecidableEq β] : ∀ l : List β, (uniqueBy id l).Nodup
  | [] => .nil
  | x :: xs => by
    simp only [uniqueBy]
    split
    · exact uniqueBy_id_nodup xs
    · rename_i h
      refine List.nodup_cons.mpr ⟨fun hx => h ?_, uniqueBy_id_nodup xs⟩
      simp only [List.any_eq_true, id, decide_eq_true_eq]
      exact ⟨x, mem_uniqueBy_id.mp hx, rfl⟩

theorem findSome?_some {β γ : Type} {f : β → Option γ} {y : γ} :
    ∀ {xs : List β}, xs.findSome? f = some y → ∃ x ∈ xs, f x = some y
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.findSome?_cons] at h
    cases hf : f x with
    | none =>
      rw [hf] at h
      obtain ⟨z, hz, hfz⟩ := findSome?_some h
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
    | some z =>
      rw [hf] at h
      cases h
      exact ⟨x, List.mem_cons_self .., hf⟩

theorem getElem?_mid_ne {β : Type} (pre suf : List β) (x y : β) (q : Nat) (h : q ≠ pre.length) :
    (pre ++ [x] ++ suf)[q]? = (pre ++ [y] ++ suf)[q]? := by
  by_cases hlt : q < pre.length
  · rw [List.append_assoc, List.append_assoc,
      List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · have hle : pre.length ≤ q := by omega
    rw [List.append_assoc, List.append_assoc,
      List.getElem?_append_right hle, List.getElem?_append_right hle]
    cases hd : q - pre.length with
    | zero => omega
    | succ m => rfl

/-- `Forall2 R xs ys`: the lists have the same length and related elements
at each position. -/
inductive Forall2 (R : β → γ → Prop) : List β → List γ → Prop where
  | nil : Forall2 R [] []
  | cons {x y xs ys} : R x y → Forall2 R xs ys → Forall2 R (x :: xs) (y :: ys)

theorem flatMap_congr' {l : List β} {f g : β → List γ} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem pairwise_unique {R : β → β → Prop} : ∀ {l : List β}, l.Pairwise R → ∀ {x y}, x ∈ l → y ∈ l →
    ¬R x y → ¬R y x → x = y
  | [], _, _, _, hx, _, _, _ => by simp at hx
  | z :: zs, h, x, y, hx, hy, hxy, hyx => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (h.1 y hy') hxy
    · exact absurd (h.1 x hx') hyx
    · exact pairwise_unique h.2 hx' hy' hxy hyx

theorem Forall2.length {R : β → γ → Prop} : ∀ {xs ys}, Forall2 R xs ys → xs.length = ys.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) (Forall2.length h)

theorem Forall2.map_eq {R : β → γ → Prop} {f : β → δ} {g : γ → δ} (hr : ∀ x y, R x y → f x = g y) :
    ∀ {xs ys}, Forall2 R xs ys → xs.map f = ys.map g
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [List.map_cons, hr _ _ h, Forall2.map_eq hr hs]

theorem Forall2.refl_of_mem {R : β → β → Prop} :
    ∀ (xs : List β), (∀ x ∈ xs, R x x) → Forall2 R xs xs
  | [], _ => .nil
  | x :: xs, h => .cons (h x (List.mem_cons_self ..))
      (Forall2.refl_of_mem xs fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem Forall2.append {R : β → γ → Prop} : ∀ {a b c d}, Forall2 R a b → Forall2 R c d → Forall2 R (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (Forall2.append h2 h)

theorem Forall2.of_map {R : β → γ → Prop} {f : δ → β} {g : δ → γ} :
    ∀ {l : List δ}, (∀ x ∈ l, R (f x) (g x)) → Forall2 R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: xs, h => .cons (h x (by simp)) (Forall2.of_map fun y hy => h y (by simp [hy]))

theorem Forall2.flatMap_same {R : β → γ → Prop} {f : δ → List β} {g : δ → List γ} :
    ∀ {l : List δ}, (∀ x ∈ l, Forall2 R (f x) (g x)) → Forall2 R (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact Forall2.append (h x (by simp)) (Forall2.flatMap_same fun y hy => h y (by simp [hy]))

theorem Forall2.filter {R : β → γ → Prop} {p : β → Bool} {q : γ → Bool}
    (hpq : ∀ x y, R x y → p x = q y) {xs ys} (h : Forall2 R xs ys) : Forall2 R (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    simp only [List.filter_cons, hpq _ _ hr]
    split
    · exact .cons hr ih
    · exact ih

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

theorem cmpCell_eq_comm (a b : Option α) : cmpCell .eq a b = cmpCell .eq b a := by
  cases a <;> cases b <;> simp [cmpCell, cmpVal, eq_comm]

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

private theorem Forall2.insertBy_eq {R : β → γ → Prop} {lt₁ : β → β → Bool} {lt₂ : γ → γ → Bool}
    (hlt : ∀ a₁ a₂ b₁ b₂, R a₁ a₂ → R b₁ b₂ → lt₁ a₁ b₁ = lt₂ a₂ b₂)
    {x₁ : β} {x₂ : γ} (hx : R x₁ x₂) :
    ∀ {xs : List β} {ys : List γ}, Forall2 R xs ys →
      Forall2 R (insertBy lt₁ x₁ xs) (insertBy lt₂ x₂ ys)
  | _, _, .nil => .cons hx .nil
  | _, _, .cons hxy htail => by
    simp only [insertBy, hlt _ _ _ _ hx hxy]
    split
    · exact .cons hx (.cons hxy htail)
    · exact .cons hxy (Forall2.insertBy_eq hlt hx htail)

theorem Forall2.sortBy_eq {R : β → γ → Prop} {lt₁ : β → β → Bool} {lt₂ : γ → γ → Bool}
    (hlt : ∀ a₁ a₂ b₁ b₂, R a₁ a₂ → R b₁ b₂ → lt₁ a₁ b₁ = lt₂ a₂ b₂)
    {xs : List β} {ys : List γ} (h : Forall2 R xs ys) :
    Forall2 R (sortBy lt₁ xs) (sortBy lt₂ ys) := by
  have aux : ∀ {xs : List β} {ys : List γ} {acc₁ : List β} {acc₂ : List γ},
      Forall2 R xs ys → Forall2 R acc₁ acc₂ →
      Forall2 R (xs.foldl (fun a x => insertBy lt₁ x a) acc₁)
        (ys.foldl (fun a x => insertBy lt₂ x a) acc₂) := by
    intro xs ys acc₁ acc₂ hxy hacc
    induction hxy generalizing acc₁ acc₂ with
    | nil => exact hacc
    | cons h1 _ ih =>
      simp only [List.foldl_cons]
      exact ih (Forall2.insertBy_eq hlt h1 hacc)
  exact aux h .nil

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

theorem Forall2.groupBy_eq {R : β → γ → Prop} {k₁ : β → κ} {k₂ : γ → κ} [DecidableEq κ]
    {xs : List β} {ys : List γ} (h : Forall2 R xs ys) (hk : ∀ x y, R x y → k₁ x = k₂ y) :
    Forall2 (Forall2 R) (groupBy k₁ xs) (groupBy k₂ ys) := by
  have aux : ∀ (n : Nat) (xs : List β) (ys : List γ),
      xs.length ≤ n → Forall2 R xs ys → Forall2 (Forall2 R) (groupBy k₁ xs) (groupBy k₂ ys) := by
    intro n
    induction n with
    | zero =>
      intro xs ys hlen hrel
      cases hrel with
      | nil => simp only [groupBy]; exact .nil
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs ys hlen hrel
      cases hrel with
      | nil => simp only [groupBy]; exact .nil
      | @cons x y xs' ys' hxy htail =>
        simp only [groupBy]
        have hkeq : k₁ x = k₂ y := hk x y hxy
        have hsame := htail.filter (p := fun a => decide (k₁ a = k₁ x)) (q := fun b => decide (k₂ b = k₂ y))
          (fun a b hab => by dsimp only; rw [hk a b hab, hkeq])
        have hdiff := htail.filter (p := fun a => !decide (k₁ a = k₁ x)) (q := fun b => !decide (k₂ b = k₂ y))
          (fun a b hab => by dsimp only; rw [hk a b hab, hkeq])
        have hlt : (xs'.filter (fun a => !decide (k₁ a = k₁ x))).length ≤ m := by
          have h1 := List.length_filter_le (fun a => !decide (k₁ a = k₁ x)) xs'
          simp only [List.length_cons] at hlen; omega
        exact .cons (.cons hxy hsame) (ih _ _ hlt hdiff)
  exact aux xs.length xs ys (Nat.le_refl _) h

theorem groupBy_nonempty [DecidableEq β] (key : γ → β) (xs : List γ) :
    ∀ g ∈ groupBy key xs, g ≠ [] := by
  have aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n → ∀ g ∈ groupBy key xs, g ≠ [] := by
    intro n; induction n with
    | zero =>
      intro xs hl g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x rest =>
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | hr
        · exact List.cons_ne_nil _ _
        · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)) g hr
  exact aux xs.length xs (Nat.le_refl _)

theorem groupBy_mem_subset [DecidableEq β] (key : γ → β) (xs : List γ) :
    ∀ g ∈ groupBy key xs, ∀ y ∈ g, y ∈ xs := by
  have aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n → ∀ g ∈ groupBy key xs, ∀ y ∈ g, y ∈ xs := by
    intro n; induction n with
    | zero =>
      intro xs hl g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl g hg y hy
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x rest =>
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | hr
        · rcases List.mem_cons.mp hy with rfl | hf
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (List.mem_filter.mp hf).1
        · exact List.mem_cons_of_mem x
            (List.mem_filter.mp (ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)) g hr y hy)).1
  exact aux xs.length xs (Nat.le_refl _)

theorem groupBy_map [DecidableEq κ] (f : γ → κ) (g : β → γ) (xs : List β) :
    groupBy f (xs.map g) = (groupBy (fun x => f (g x)) xs).map (List.map g) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      groupBy f (xs.map g) = (groupBy (fun x => f (g x)) xs).map (List.map g) := by
    intro n; induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [List.map_cons, groupBy]
        have hf1 : (rest.map g).filter (fun y => decide (f y = f (g x))) =
            (rest.filter (fun y => decide (f (g y) = f (g x)))).map g := by
          rw [List.filter_map]; rfl
        have hf2 : (rest.map g).filter (fun y => !decide (f y = f (g x))) =
            (rest.filter (fun y => !decide (f (g y) = f (g x)))).map g := by
          rw [List.filter_map]; rfl
        rw [hf1, hf2]
        congr 1
        exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
  exact aux xs.length xs (Nat.le_refl _)

theorem groupBy_congr_key_iff [DecidableEq κ₁] [DecidableEq κ₂]
    (k₁ : γ → κ₁) (k₂ : γ → κ₂) (xs : List γ)
    (h : ∀ x ∈ xs, ∀ y ∈ xs, k₁ x = k₁ y ↔ k₂ x = k₂ y) :
    groupBy k₁ xs = groupBy k₂ xs := by
  have aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      (∀ x ∈ xs, ∀ y ∈ xs, k₁ x = k₁ y ↔ k₂ x = k₂ y) →
      groupBy k₁ xs = groupBy k₂ xs := by
    intro n; induction n with
    | zero =>
      intro xs hl _
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl hiff
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy]
        have hf1 : rest.filter (fun y => decide (k₁ y = k₁ x)) =
            rest.filter (fun y => decide (k₂ y = k₂ x)) :=
          List.filter_congr fun y hy => by
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq]
            exact hiff y (List.mem_cons_of_mem x hy) x List.mem_cons_self
        have hf2 : rest.filter (fun y => !decide (k₁ y = k₁ x)) =
            rest.filter (fun y => !decide (k₂ y = k₂ x)) :=
          List.filter_congr fun y hy => by
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            exact not_congr (hiff y (List.mem_cons_of_mem x hy) x List.mem_cons_self)
        rw [hf1, hf2]
        congr 1
        exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
          fun a ha b hb => hiff a (List.mem_cons_of_mem x (List.mem_filter.mp ha).1)
            b (List.mem_cons_of_mem x (List.mem_filter.mp hb).1)
  exact aux xs.length xs (Nat.le_refl _) h

theorem groupBy_congr_fun [DecidableEq κ] (k₁ k₂ : γ → κ) (xs : List γ)
    (h : ∀ x ∈ xs, k₁ x = k₂ x) :
    groupBy k₁ xs = groupBy k₂ xs :=
  groupBy_congr_key_iff k₁ k₂ xs fun x hx y hy => by rw [h x hx, h y hy]

theorem groupBy_filter_of_key_det [DecidableEq κ] (key : γ → κ) (P : γ → Bool) (xs : List γ)
    (hP : ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → P x = P y) :
    groupBy key (xs.filter P) =
      (groupBy key xs).filter (fun g => match g with | [] => false | x :: _ => P x) := by
  have aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      (∀ x ∈ xs, ∀ y ∈ xs, key x = key y → P x = P y) →
      groupBy key (xs.filter P) =
        (groupBy key xs).filter (fun g => match g with | [] => false | x :: _ => P x) := by
    intro n; induction n with
    | zero =>
      intro xs hl _
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl hP'
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [List.filter_cons, groupBy]
        have hlen_rem : (rest.filter fun y => !decide (key y = key x)).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
        have hP_rem : ∀ a ∈ rest.filter (fun y => !decide (key y = key x)),
            ∀ b ∈ rest.filter (fun y => !decide (key y = key x)), key a = key b → P a = P b :=
          fun a ha b hb => hP' a (List.mem_cons_of_mem x (List.mem_filter.mp ha).1)
            b (List.mem_cons_of_mem x (List.mem_filter.mp hb).1)
        by_cases hPx : P x = true
        · simp only [hPx, ↓reduceIte, groupBy]
          have hsame : (rest.filter P).filter (fun y => decide (key y = key x)) =
              rest.filter (fun y => decide (key y = key x)) := by
            rw [List.filter_filter]
            apply List.filter_congr; intro y hy
            cases hdec : decide (key y = key x) with
            | false => simp
            | true =>
              have heq := of_decide_eq_true hdec
              have hPy := hP' y (List.mem_cons_of_mem x hy) x List.mem_cons_self heq
              simp [hPy, hPx]
          have hdiff : (rest.filter P).filter (fun y => !decide (key y = key x)) =
              (rest.filter (fun y => !decide (key y = key x))).filter P := by
            rw [List.filter_filter, List.filter_filter]
            apply List.filter_congr; intro y _
            exact Bool.and_comm _ _
          rw [hsame, hdiff]
          congr 1
          exact ih _ hlen_rem hP_rem
        · have hPxF : P x = false := Bool.eq_false_iff.mpr hPx
          simp only [hPxF, Bool.false_eq_true, ↓reduceIte]
          have hdrop : rest.filter P = (rest.filter (fun y => !decide (key y = key x))).filter P := by
            rw [List.filter_filter]
            apply List.filter_congr; intro y hy
            cases hPy : P y with
            | false => simp
            | true =>
              have hne : key y ≠ key x := fun heq => by
                have := hP' y (List.mem_cons_of_mem x hy) x List.mem_cons_self heq
                rw [hPy, hPxF] at this; cases this
              simp [hne]
          rw [hdrop]
          exact ih _ hlen_rem hP_rem
  exact aux xs.length xs (Nat.le_refl _) hP

theorem flatMap_congr_left {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem flatMap_perm {l₁ l₂ : List α} (g : α → List β)
    (hp : l₁.Perm l₂) : (l₁.flatMap g).Perm (l₂.flatMap g) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih => exact List.Perm.append_left (g x) ih
  | swap x y _ =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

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

theorem flatMap_filter' (l : List β) (p : β → Bool) (f : β → List γ) :
    (l.filter p).flatMap f = l.flatMap fun x => if p x then f x else [] := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [List.filter_cons, h, ih]

theorem all_congr_mem {β : Type} {l : List β} {f g : β → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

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
