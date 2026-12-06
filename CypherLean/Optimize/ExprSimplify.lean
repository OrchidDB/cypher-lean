import CypherLean.Sql.Traverse

/-!
# Expression Simplification Passes (`expr.const-fold`, `expr.range-merge`, `pred.reorder`)

Three verified, semantics-preserving SQL IR optimization passes:

1. **`constFold` (`expr.const-fold`):** Bottom-up closed expression constant
   folding across all `Expr` and `Select` nodes:
   - Boolean identities (`FALSE AND e → FALSE`, `e AND FALSE → FALSE`,
     `TRUE OR e → TRUE`, `e OR TRUE → TRUE`, `NOT TRUE → FALSE`,
     `NOT FALSE → TRUE`, `NOT NULL → NULL`, and `TRUE AND e → e` /
     `e AND TRUE → e` / `FALSE OR e → e` / `e OR FALSE → e` whenever `e` is
     boolean-valued or in a predicate position such as `WHERE`, `LEFT JOIN ON`,
     or `CASE WHEN` condition).
   - Null checks on literals and guaranteed non-null expressions
     (`NULL IS NULL → TRUE`, `NULL IS NOT NULL → FALSE`, guaranteed non-null
     `IS NULL → FALSE`, `IS NOT NULL → TRUE`).
   - Literal comparisons (`=`, `<>` on `.bool`, null propagation on `cmp`,
     `arith`, `strPred`, `size`, `abs`).
   - `CASE WHEN` arm folding (empty arms, leading `TRUE`, dropping `FALSE`/`NULL` arms).

2. **`rangeMerge` (`expr.range-merge`):** Verified `WHERE` conjunct simplification
   and conflict/subsumption merging:
   - Flattens top-level `.and` conjuncts and drops `.lit (.bool true)`.
   - Detects contradictions (`FALSE`, `NULL`, `e <> e`, conflicting literal
     equalities `e = v₁ ∧ e = v₂` for bool/int/string literals, `a = b ∧ a <> b`,
     `a < b ∧ a > b`, `a < b ∧ a >= b`, `a > b ∧ a <= b`, `e IS NULL ∧ e IS NOT NULL`,
     `e IS NULL ∧ cmp op e _`, `c ∧ NOT c`) and collapses the filter list to
     `[.lit (.bool false)]`.
   - Deduplicates syntactically identical conjuncts and eliminates subsumed
     bounds (`a < b ∧ a <= b → a < b`, `a > b ∧ a >= b → a > b`,
     `a = b ∧ b = a → a = b`, `a <> b ∧ b <> a → a <> b`,
     `a op b ∧ a IS NOT NULL → a op b`).

3. **`reorderPredicatesWith` / `reorderPredicates` (`pred.reorder`):**
   Selectivity-sorted `WHERE` conjunct reordering via stable insertion sort
   (`sortBy`), proved sound for *any* scoring function via `List.Perm`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared Scalar & Syntactic Equality Helpers -/

section ScalarHelpers
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem ofBool_inj {a b : Bool} (h : (Scalar.ofBool a : α) = Scalar.ofBool b) : a = b := by
  have ht := congrArg (Scalar.truth (α := α)) h
  rw [Scalar.truth_ofBool, Scalar.truth_ofBool] at ht
  exact Option.some.inj ht

omit [DecidableEq α] in
private theorem isTrue_boolCell_truthOf (x : Option α) :
    isTrue (boolCell (α := α) (truthOf x)) = isTrue x := by
  unfold isTrue boolCell truthOf
  cases hx : x.bind Scalar.truth with
  | none => rfl
  | some b => simp [Scalar.truth_ofBool]

omit [DecidableEq α] in
private theorem isTrue_andCell (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell boolCell truthOf
  cases ha : a.bind Scalar.truth with
  | none =>
    cases hb : b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases hb : b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]

omit [DecidableEq α] in
private theorem andCell_false_left (x : Option α) :
    andCell (some (Scalar.ofBool false)) x = some (Scalar.ofBool false) := by
  simp [andCell, boolCell, truthOf, Scalar.truth_ofBool, and3]

omit [DecidableEq α] in
private theorem andCell_false_right (x : Option α) :
    andCell x (some (Scalar.ofBool false)) = some (Scalar.ofBool false) := by
  unfold andCell boolCell truthOf
  cases x.bind Scalar.truth with
  | none => simp [Scalar.truth_ofBool, and3]
  | some b => cases b <;> simp [Scalar.truth_ofBool, and3]

omit [DecidableEq α] in
private theorem orCell_true_left (x : Option α) :
    orCell (some (Scalar.ofBool true)) x = some (Scalar.ofBool true) := by
  simp [orCell, boolCell, truthOf, Scalar.truth_ofBool, or3]

omit [DecidableEq α] in
private theorem orCell_true_right (x : Option α) :
    orCell x (some (Scalar.ofBool true)) = some (Scalar.ofBool true) := by
  unfold orCell boolCell truthOf
  cases x.bind Scalar.truth with
  | none => simp [Scalar.truth_ofBool, or3]
  | some b => cases b <;> simp [Scalar.truth_ofBool, or3]

omit [DecidableEq α] in
private theorem andCell_true_left (x : Option α) :
    andCell (some (Scalar.ofBool true)) x = boolCell (truthOf x) := by
  unfold andCell boolCell truthOf
  cases x.bind Scalar.truth with
  | none => simp [Scalar.truth_ofBool, and3]
  | some b => cases b <;> simp [Scalar.truth_ofBool, and3]

omit [DecidableEq α] in
private theorem andCell_true_right (x : Option α) :
    andCell x (some (Scalar.ofBool true)) = boolCell (truthOf x) := by
  unfold andCell boolCell truthOf
  cases x.bind Scalar.truth with
  | none => simp [Scalar.truth_ofBool, and3]
  | some b => cases b <;> simp [Scalar.truth_ofBool, and3]

omit [DecidableEq α] in
private theorem orCell_false_left (x : Option α) :
    orCell (some (Scalar.ofBool false)) x = boolCell (truthOf x) := by
  unfold orCell boolCell truthOf
  cases x.bind Scalar.truth with
  | none => simp [Scalar.truth_ofBool, or3]
  | some b => cases b <;> simp [Scalar.truth_ofBool, or3]

omit [DecidableEq α] in
private theorem orCell_false_right (x : Option α) :
    orCell x (some (Scalar.ofBool false)) = boolCell (truthOf x) := by
  unfold orCell boolCell truthOf
  cases x.bind Scalar.truth with
  | none => simp [Scalar.truth_ofBool, or3]
  | some b => cases b <;> simp [Scalar.truth_ofBool, or3]

omit [DecidableEq α] in
private theorem boolCell_truthOf_of_isBool {x : Option α}
    (h : x = none ∨ ∃ b, x = some (Scalar.ofBool b)) :
    boolCell (truthOf x) = x := by
  rcases h with rfl | ⟨b, rfl⟩
  · rfl
  · simp [boolCell, truthOf, Scalar.truth_ofBool]

end ScalarHelpers

mutual
/-- Conservative syntactic equality on `Expr` (returns `false` for subqueries
`.exists` / `.sub` to avoid mutual recursion through `Select`). -/
def exprSynEq (a b : Expr) : Bool :=
  match a with
  | .col l1 p1 c1 => match b with | .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2 | _ => false
  | .lit v1 => match b with | .lit v2 => v1 == v2 | _ => false
  | .countStar => match b with | .countStar => true | _ => false
  | .cmp o1 a1 b1 => match b with | .cmp o2 a2 b2 => o1 == o2 && exprSynEq a1 a2 && exprSynEq b1 b2 | _ => false
  | .arith o1 a1 b1 => match b with | .arith o2 a2 b2 => o1 == o2 && exprSynEq a1 a2 && exprSynEq b1 b2 | _ => false
  | .and a1 b1 => match b with | .and a2 b2 => exprSynEq a1 a2 && exprSynEq b1 b2 | _ => false
  | .or a1 b1 => match b with | .or a2 b2 => exprSynEq a1 a2 && exprSynEq b1 b2 | _ => false
  | .not a1 => match b with | .not a2 => exprSynEq a1 a2 | _ => false
  | .isNull a1 => match b with | .isNull a2 => exprSynEq a1 a2 | _ => false
  | .isNotNull a1 => match b with | .isNotNull a2 => exprSynEq a1 a2 | _ => false
  | .size a1 => match b with | .size a2 => exprSynEq a1 a2 | _ => false
  | .abs a1 => match b with | .abs a2 => exprSynEq a1 a2 | _ => false
  | .strPred o1 a1 b1 => match b with | .strPred o2 a2 b2 => o1 == o2 && exprSynEq a1 a2 && exprSynEq b1 b2 | _ => false
  | .fn n1 xs1 => match b with | .fn n2 xs2 => n1 == n2 && exprsSynEq xs1 xs2 | _ => false
  | .agg f1 a1 => match b with | .agg f2 a2 => f1 == f2 && exprSynEq a1 a2 | _ => false
  | .caseWhen arms1 d1 => match b with | .caseWhen arms2 d2 => armsSynEq arms1 arms2 && exprSynEq d1 d2 | _ => false
  | .array xs1 => match b with | .array xs2 => exprsSynEq xs1 xs2 | _ => false
  | .exists _ | .sub _ => false

def exprsSynEq : List Expr → List Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => exprSynEq x y && exprsSynEq xs ys
  | _, _ => false

def armsSynEq : List (Expr × Expr) → List (Expr × Expr) → Bool
  | [], [] => true
  | (c1, v1) :: r1, (c2, v2) :: r2 => exprSynEq c1 c2 && exprSynEq v1 v2 && armsSynEq r1 r2
  | _, _ => false
end

mutual
theorem exprSynEq_eq : ∀ (a b : Expr), exprSynEq a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> first
    | rfl
    | (simp only [exprSynEq] at h; cases h)
    | (simp only [exprSynEq, Bool.and_eq_true, beq_iff_eq] at h
       try (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl)
       try (rw [h])
       try (obtain ⟨⟨rfl, ha⟩, hb⟩ := h; rw [exprSynEq_eq _ _ ha, exprSynEq_eq _ _ hb])
       try (obtain ⟨ha, hb⟩ := h; rw [exprSynEq_eq _ _ ha, exprSynEq_eq _ _ hb])
       try (obtain ⟨ha, hb⟩ := h; rw [armsSynEq_eq _ _ ha, exprSynEq_eq _ _ hb])
       try (obtain ⟨rfl, ha⟩ := h; rw [exprSynEq_eq _ _ ha])
       try (obtain ⟨rfl, hxs⟩ := h; rw [exprsSynEq_eq _ _ hxs])
       try (rw [exprSynEq_eq _ _ h])
       try (rw [exprsSynEq_eq _ _ h]))

theorem exprsSynEq_eq : ∀ (xs ys : List Expr), exprsSynEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [exprsSynEq, Bool.and_eq_true] at h
    rw [exprSynEq_eq x y h.1, exprsSynEq_eq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

theorem armsSynEq_eq : ∀ (xs ys : List (Expr × Expr)), armsSynEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (c1, v1) :: r1, (c2, v2) :: r2, h => by
    simp only [armsSynEq, Bool.and_eq_true] at h
    rw [exprSynEq_eq c1 c2 h.1.1, exprSynEq_eq v1 v2 h.1.2, armsSynEq_eq r1 r2 h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h
end

/-! ## Pass 1: Constant Folding (`expr.const-fold`) -/

/-- Expressions guaranteed to evaluate to `none` or `some (Scalar.ofBool b)`. -/
def Expr.isBoolValued : Expr → Bool
  | .lit (.bool _) | .lit .null
  | .cmp _ _ _ | .and _ _ | .or _ _ | .not _
  | .isNull _ | .isNotNull _ | .strPred _ _ _ | .exists _ => true
  | _ => false

/-- Expressions guaranteed to evaluate to `some _` under every `Scalar` instance. -/
def Expr.isAlwaysNonNull : Expr → Bool
  | .lit (.bool _) | .lit (.int _) | .lit (.string _)
  | .isNull _ | .isNotNull _ | .exists _ | .countStar | .array _ => true
  | _ => false

theorem evalExpr_isBoolValued {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (e : Expr)
    (hb : e.isBoolValued = true) :
    evalExpr db S grp e = none ∨ ∃ b, evalExpr db S grp e = some (Scalar.ofBool b) := by
  cases e with
  | lit v =>
    cases v with
    | bool b => exact .inr ⟨b, by simp [evalExpr, Scalar.ofLit_bool]⟩
    | null => exact .inl (by simp [evalExpr, Scalar.ofLit_null])
    | int _ | float _ | string _ => cases hb
  | cmp op a b =>
    simp only [evalExpr]
    cases evalExpr db S grp a with
    | none => exact .inl rfl
    | some x =>
      cases evalExpr db S grp b with
      | none => exact .inl rfl
      | some y =>
        cases op <;> simp only [cmpCell, cmpVal]
        · exact .inr ⟨_, rfl⟩
        · exact .inr ⟨_, rfl⟩
        · cases Scalar.compare x y with
          | none => exact .inl rfl
          | some _ => exact .inr ⟨_, rfl⟩
        · cases Scalar.compare x y with
          | none => exact .inl rfl
          | some _ => exact .inr ⟨_, rfl⟩
        · cases Scalar.compare x y with
          | none => exact .inl rfl
          | some _ => exact .inr ⟨_, rfl⟩
        · cases Scalar.compare x y with
          | none => exact .inl rfl
          | some _ => exact .inr ⟨_, rfl⟩
  | and a b =>
    simp only [evalExpr, andCell, boolCell]
    cases and3 (truthOf (evalExpr db S grp a)) (truthOf (evalExpr db S grp b)) with
    | none => exact .inl rfl
    | some v => exact .inr ⟨v, rfl⟩
  | or a b =>
    simp only [evalExpr, orCell, boolCell]
    cases or3 (truthOf (evalExpr db S grp a)) (truthOf (evalExpr db S grp b)) with
    | none => exact .inl rfl
    | some v => exact .inr ⟨v, rfl⟩
  | not a =>
    simp only [evalExpr, notCell, boolCell]
    cases not3 (truthOf (evalExpr db S grp a)) with
    | none => exact .inl rfl
    | some v => exact .inr ⟨v, rfl⟩
  | isNull _ => exact .inr ⟨_, rfl⟩
  | isNotNull _ => exact .inr ⟨_, rfl⟩
  | strPred op a b =>
    simp only [evalExpr]
    cases evalExpr db S grp a with
    | none => exact .inl rfl
    | some x =>
      cases evalExpr db S grp b with
      | none => exact .inl rfl
      | some y =>
        cases op <;> simp only [strPredCell]
        · cases hs : Scalar.strPred "startsWith" x y with
          | none => exact .inl (by simp [hs])
          | some v => exact .inr ⟨v, by simp [hs]⟩
        · cases hs : Scalar.strPred "endsWith" x y with
          | none => exact .inl (by simp [hs])
          | some v => exact .inr ⟨v, by simp [hs]⟩
        · cases hs : Scalar.strPred "contains" x y with
          | none => exact .inl (by simp [hs])
          | some v => exact .inr ⟨v, by simp [hs]⟩
  | «exists» _ => exact .inr ⟨_, rfl⟩
  | _ => cases hb

theorem evalExpr_isAlwaysNonNull {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (e : Expr)
    (hn : e.isAlwaysNonNull = true) :
    (evalExpr db S grp e).isSome = true := by
  cases e with
  | lit v =>
    cases v with
    | bool b => simp [evalExpr, Scalar.ofLit_bool]
    | int i => simp [evalExpr, Scalar.ofLit_int_isSome]
    | string s => simp [evalExpr, Scalar.ofLit_string_isSome]
    | null | float _ => cases hn
  | isNull _ | isNotNull _ | «exists» _ | countStar | array _ => simp [evalExpr]
  | _ => cases hn

/-- Local constant-folding step on an `and` whose children are already folded. -/
def foldAnd (a b : Expr) : Expr :=
  match a, b with
  | .lit (.bool false), _ => .lit (.bool false)
  | _, .lit (.bool false) => .lit (.bool false)
  | .lit (.bool true), e => if e.isBoolValued then e else .and (.lit (.bool true)) e
  | e, .lit (.bool true) => if e.isBoolValued then e else .and e (.lit (.bool true))
  | .lit .null, .lit .null => .lit .null
  | _, _ => .and a b

/-- Local constant-folding step on an `or` whose children are already folded. -/
def foldOr (a b : Expr) : Expr :=
  match a, b with
  | .lit (.bool true), _ => .lit (.bool true)
  | _, .lit (.bool true) => .lit (.bool true)
  | .lit (.bool false), e => if e.isBoolValued then e else .or (.lit (.bool false)) e
  | e, .lit (.bool false) => if e.isBoolValued then e else .or e (.lit (.bool false))
  | .lit .null, .lit .null => .lit .null
  | _, _ => .or a b

/-- Local constant-folding step on `not`. -/
def foldNot : Expr → Expr
  | .lit (.bool b) => .lit (.bool (!b))
  | .lit .null => .lit .null
  | .cmp .eq a b => .cmp .ne a b
  | .cmp .ne a b => .cmp .eq a b
  | e => .not e

/-- Local constant-folding step on `isNull`. -/
def foldIsNull : Expr → Expr
  | .lit .null => .lit (.bool true)
  | .cmp .eq a b =>
    if b.isAlwaysNonNull then .isNull a
    else if a.isAlwaysNonNull then .isNull b
    else .isNull (.cmp .eq a b)
  | .cmp .ne a b =>
    if b.isAlwaysNonNull then .isNull a
    else if a.isAlwaysNonNull then .isNull b
    else .isNull (.cmp .ne a b)
  | e => if e.isAlwaysNonNull then .lit (.bool false) else .isNull e

/-- Local constant-folding step on `isNotNull`. -/
def foldIsNotNull : Expr → Expr
  | .lit .null => .lit (.bool false)
  | e => if e.isAlwaysNonNull then .lit (.bool true) else .isNotNull e

/-- Local constant-folding step on `cmp`. -/
def foldCmp (op : CmpOp) (a b : Expr) : Expr :=
  match a, b with
  | .lit .null, _ => .lit .null
  | _, .lit .null => .lit .null
  | .lit (.bool x), .lit (.bool y) =>
    match op with
    | .eq => .lit (.bool (x == y))
    | .ne => .lit (.bool (x != y))
    | _ => .cmp op a b
  | _, _ => .cmp op a b

/-- Local constant-folding step on `arith`. -/
def foldArith (op : ArithOp) (a b : Expr) : Expr :=
  match a, b with
  | .lit .null, _ => .lit .null
  | _, .lit .null => .lit .null
  | _, _ => .arith op a b

/-- Local constant-folding step on `strPred`. -/
def foldStrPred (op : StringOp) (a b : Expr) : Expr :=
  match a, b with
  | .lit .null, _ => .lit .null
  | _, .lit .null => .lit .null
  | _, _ => .strPred op a b

/-- Local constant-folding step on `size`. -/
def foldSize : Expr → Expr
  | .lit .null => .lit .null
  | e => .size e

/-- Local constant-folding step on `abs`. -/
def foldAbs : Expr → Expr
  | .lit .null => .lit .null
  | e => .abs e

/-- Local constant-folding step on `CASE WHEN` arms. -/
def foldCaseWhen : List (Expr × Expr) → Expr → Expr
  | [], d => d
  | (.lit (.bool true), v) :: _, _ => v
  | (.lit (.bool false), _) :: rest, d => foldCaseWhen rest d
  | (.lit .null, _) :: rest, d => foldCaseWhen rest d
  | (c, v) :: rest, d =>
    match foldCaseWhen rest d with
    | .caseWhen rest' d' => .caseWhen ((c, v) :: rest') d'
    | d' => .caseWhen [(c, v)] d'

/-- Predicate-position simplification (preserves `isTrue (evalExpr ...)` even when
the child is not syntactically known to be boolean-valued, e.g. `TRUE AND col`). -/
def foldPred : Expr → Expr
  | .and a b =>
    if exprSynEq a (.lit (.bool true)) then foldPred b
    else if exprSynEq b (.lit (.bool true)) then foldPred a
    else .and a b
  | .or a b =>
    if exprSynEq a (.lit (.bool false)) then foldPred b
    else if exprSynEq b (.lit (.bool false)) then foldPred a
    else .or a b
  | e => e

section FoldStepSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalExpr_foldAnd (db : Tables α) (S : Stack α) (grp : List (Level α)) (a b : Expr) :
    evalExpr db S grp (foldAnd a b) = evalExpr db S grp (.and a b) := by
  unfold foldAnd
  split
  · simp [evalExpr, Scalar.ofLit_bool, andCell_false_left]
  · simp [evalExpr, Scalar.ofLit_bool, andCell_false_right]
  · split
    · rename_i hb
      simp only [evalExpr, Scalar.ofLit_bool, andCell_true_left]
      exact (boolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp b hb)).symm
    · rfl
  · split
    · rename_i hb
      simp only [evalExpr, Scalar.ofLit_bool, andCell_true_right]
      exact (boolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp a hb)).symm
    · rfl
  · simp [evalExpr, Scalar.ofLit_null, andCell, boolCell, truthOf, and3]
  · rfl

private theorem evalExpr_foldOr (db : Tables α) (S : Stack α) (grp : List (Level α)) (a b : Expr) :
    evalExpr db S grp (foldOr a b) = evalExpr db S grp (.or a b) := by
  unfold foldOr
  split
  · simp [evalExpr, Scalar.ofLit_bool, orCell_true_left]
  · simp [evalExpr, Scalar.ofLit_bool, orCell_true_right]
  · split
    · rename_i hb
      simp only [evalExpr, Scalar.ofLit_bool, orCell_false_left]
      exact (boolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp b hb)).symm
    · rfl
  · split
    · rename_i hb
      simp only [evalExpr, Scalar.ofLit_bool, orCell_false_right]
      exact (boolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp a hb)).symm
    · rfl
  · simp [evalExpr, Scalar.ofLit_null, orCell, boolCell, truthOf, or3]
  · rfl

private theorem evalExpr_foldNot (db : Tables α) (S : Stack α) (grp : List (Level α)) (a : Expr) :
    evalExpr db S grp (foldNot a) = evalExpr db S grp (.not a) := by
  cases a with
  | lit v =>
    cases v with
    | bool b => simp [foldNot, evalExpr, Scalar.ofLit_bool, notCell, boolCell, truthOf, Scalar.truth_ofBool, not3]
    | null => simp [foldNot, evalExpr, Scalar.ofLit_null, notCell, boolCell, truthOf, not3]
    | int _ | float _ | string _ => rfl
  | cmp op x y =>
    cases op <;> try rfl
    · simp only [foldNot, evalExpr, notCell, cmpCell]
      cases evalExpr db S grp x <;> cases evalExpr db S grp y <;>
        simp [cmpVal, boolCell, truthOf, not3, Scalar.truth_ofBool]
    · simp only [foldNot, evalExpr, notCell, cmpCell]
      cases evalExpr db S grp x <;> cases evalExpr db S grp y <;>
        simp [cmpVal, boolCell, truthOf, not3, Scalar.truth_ofBool]
  | _ => rfl

private theorem evalExpr_foldIsNull (db : Tables α) (S : Stack α) (grp : List (Level α)) (a : Expr) :
    evalExpr db S grp (foldIsNull a) = evalExpr db S grp (.isNull a) := by
  unfold foldIsNull
  split
  · simp [evalExpr, Scalar.ofLit_null, Scalar.ofLit_bool]
  · rename_i x y
    split
    · rename_i hy
      have hsy := evalExpr_isAlwaysNonNull db S grp y hy
      simp only [evalExpr, cmpCell]
      cases he : evalExpr db S grp y with
      | none => rw [he] at hsy; simp at hsy
      | some _ => cases evalExpr db S grp x <;> simp [cmpVal]
    · split
      · rename_i hx
        have hsx := evalExpr_isAlwaysNonNull db S grp x hx
        simp only [evalExpr, cmpCell]
        cases he : evalExpr db S grp x with
        | none => rw [he] at hsx; simp at hsx
        | some _ => cases evalExpr db S grp y <;> simp [cmpVal]
      · rfl
  · rename_i x y
    split
    · rename_i hy
      have hsy := evalExpr_isAlwaysNonNull db S grp y hy
      simp only [evalExpr, cmpCell]
      cases he : evalExpr db S grp y with
      | none => rw [he] at hsy; simp at hsy
      | some _ => cases evalExpr db S grp x <;> simp [cmpVal]
    · split
      · rename_i hx
        have hsx := evalExpr_isAlwaysNonNull db S grp x hx
        simp only [evalExpr, cmpCell]
        cases he : evalExpr db S grp x with
        | none => rw [he] at hsx; simp at hsx
        | some _ => cases evalExpr db S grp y <;> simp [cmpVal]
      · rfl
  · split
    · rename_i hn
      have hs := evalExpr_isAlwaysNonNull db S grp a hn
      simp only [evalExpr, Scalar.ofLit_bool]
      cases he : evalExpr db S grp a with
      | none => rw [he] at hs; simp at hs
      | some _ => rfl
    · rfl

private theorem evalExpr_foldIsNotNull (db : Tables α) (S : Stack α) (grp : List (Level α)) (a : Expr) :
    evalExpr db S grp (foldIsNotNull a) = evalExpr db S grp (.isNotNull a) := by
  unfold foldIsNotNull
  split
  · simp [evalExpr, Scalar.ofLit_null, Scalar.ofLit_bool]
  · split
    · rename_i hn
      have hs := evalExpr_isAlwaysNonNull db S grp a hn
      simp only [evalExpr, Scalar.ofLit_bool]
      cases he : evalExpr db S grp a with
      | none => rw [he] at hs; simp at hs
      | some _ => rfl
    · rfl

private theorem evalExpr_foldCmp (db : Tables α) (S : Stack α) (grp : List (Level α))
    (op : CmpOp) (a b : Expr) :
    evalExpr db S grp (foldCmp op a b) = evalExpr db S grp (.cmp op a b) := by
  unfold foldCmp
  split
  · simp [evalExpr, Scalar.ofLit_null, cmpCell]
  · simp [evalExpr, Scalar.ofLit_null, cmpCell]
  · rename_i x y
    cases op with
    | eq =>
      simp only [evalExpr, Scalar.ofLit_bool, cmpCell, cmpVal]
      congr 2
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : (Scalar.ofBool x : α) ≠ Scalar.ofBool y := fun h => hxy (ofBool_inj h)
        simp [hxy, hne]
    | ne =>
      simp only [evalExpr, Scalar.ofLit_bool, cmpCell, cmpVal]
      congr 2
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : (Scalar.ofBool x : α) ≠ Scalar.ofBool y := fun h => hxy (ofBool_inj h)
        simp [hxy, hne]
    | lt | le | gt | ge => rfl
  · rfl

private theorem evalExpr_foldArith (db : Tables α) (S : Stack α) (grp : List (Level α))
    (op : ArithOp) (a b : Expr) :
    evalExpr db S grp (foldArith op a b) = evalExpr db S grp (.arith op a b) := by
  unfold foldArith
  split
  · simp [evalExpr, Scalar.ofLit_null, arithCell]
  · simp [evalExpr, Scalar.ofLit_null, arithCell]
  · rfl

private theorem evalExpr_foldStrPred (db : Tables α) (S : Stack α) (grp : List (Level α))
    (op : StringOp) (a b : Expr) :
    evalExpr db S grp (foldStrPred op a b) = evalExpr db S grp (.strPred op a b) := by
  unfold foldStrPred
  split
  · simp [evalExpr, Scalar.ofLit_null, strPredCell]
  · simp [evalExpr, Scalar.ofLit_null, strPredCell]
  · rfl

private theorem evalExpr_foldSize (db : Tables α) (S : Stack α) (grp : List (Level α)) (a : Expr) :
    evalExpr db S grp (foldSize a) = evalExpr db S grp (.size a) := by
  cases a with
  | lit v => cases v <;> simp [foldSize, evalExpr, Scalar.ofLit_null, sizeCell]
  | _ => rfl

private theorem evalExpr_foldAbs (db : Tables α) (S : Stack α) (grp : List (Level α)) (a : Expr) :
    evalExpr db S grp (foldAbs a) = evalExpr db S grp (.abs a) := by
  cases a with
  | lit v => cases v <;> simp [foldAbs, evalExpr, Scalar.ofLit_null]
  | _ => rfl

private theorem evalExpr_foldCaseWhen (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (arms : List (Expr × Expr)) (d : Expr),
      evalExpr db S grp (foldCaseWhen arms d) = evalExpr db S grp (.caseWhen arms d)
  | [], d => rfl
  | (.lit (.bool true), v) :: rest, d => by
    simp [foldCaseWhen, evalExpr, evalArms, caseCell, Scalar.ofLit_bool, isTrue_ofBool]
  | (.lit (.bool false), v) :: rest, d => by
    simp only [foldCaseWhen, evalExpr, evalArms, caseCell, Scalar.ofLit_bool, isTrue_ofBool,
      Bool.false_eq_true, ↓reduceIte]
    exact evalExpr_foldCaseWhen db S grp rest d
  | (.lit .null, v) :: rest, d => by
    simp only [foldCaseWhen, evalExpr, evalArms, caseCell, Scalar.ofLit_null, isTrue, truthOf,
      Option.bind_none, reduceCtorEq, ↓reduceIte]
    exact evalExpr_foldCaseWhen db S grp rest d
  | (c, v) :: rest, d => by
    have hstep :
        evalExpr db S grp
          (match foldCaseWhen rest d with
            | .caseWhen rest' d' => Expr.caseWhen ((c, v) :: rest') d'
            | d' => Expr.caseWhen [(c, v)] d') =
        if isTrue (evalExpr db S grp c) then evalExpr db S grp v
        else evalExpr db S grp (foldCaseWhen rest d) := by
      cases hfc : foldCaseWhen rest d <;> simp [evalExpr, evalArms, caseCell]
    cases c with
    | lit litv =>
      cases litv with
      | bool b =>
        cases b
        · simp only [foldCaseWhen, evalExpr, evalArms, caseCell, Scalar.ofLit_bool, isTrue_ofBool,
            Bool.false_eq_true, ↓reduceIte]
          exact evalExpr_foldCaseWhen db S grp rest d
        · simp [foldCaseWhen, evalExpr, evalArms, caseCell, Scalar.ofLit_bool, isTrue_ofBool]
      | null =>
        simp only [foldCaseWhen, evalExpr, evalArms, caseCell, Scalar.ofLit_null, isTrue, truthOf,
          Option.bind_none, reduceCtorEq, ↓reduceIte]
        exact evalExpr_foldCaseWhen db S grp rest d
      | int _ | float _ | string _ =>
        simp only [foldCaseWhen]
        rw [hstep, evalExpr_foldCaseWhen db S grp rest d]
        rfl
    | _ =>
      simp only [foldCaseWhen]
      rw [hstep, evalExpr_foldCaseWhen db S grp rest d]
      rfl

private theorem isTrue_evalExpr_foldPred (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, isTrue (evalExpr db S grp (foldPred e)) = isTrue (evalExpr db S grp e)
  | .and a b => by
    simp only [foldPred]
    split
    · rename_i ha
      rw [isTrue_evalExpr_foldPred db S grp b, exprSynEq_eq a _ ha]
      simp [evalExpr, Scalar.ofLit_bool, andCell_true_left, isTrue_boolCell_truthOf]
    · split
      · rename_i hb
        rw [isTrue_evalExpr_foldPred db S grp a, exprSynEq_eq b _ hb]
        simp [evalExpr, Scalar.ofLit_bool, andCell_true_right, isTrue_boolCell_truthOf]
      · rfl
  | .or a b => by
    simp only [foldPred]
    split
    · rename_i ha
      rw [isTrue_evalExpr_foldPred db S grp b, exprSynEq_eq a _ ha]
      simp [evalExpr, Scalar.ofLit_bool, orCell_false_left, isTrue_boolCell_truthOf]
    · split
      · rename_i hb
        rw [isTrue_evalExpr_foldPred db S grp a, exprSynEq_eq b _ hb]
        simp [evalExpr, Scalar.ofLit_bool, orCell_false_right, isTrue_boolCell_truthOf]
      · rfl
  | .col .. | .lit _ | .cmp .. | .arith .. | .not _ | .isNull _ | .isNotNull _
  | .caseWhen .. | .size _ | .abs _ | .strPred .. | .fn .. | .countStar | .agg ..
  | .exists _ | .sub _ | .array _ => rfl

end FoldStepSound

mutual
/-- Bottom-up constant folding over `Expr`. -/
def Expr.constFold : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => foldCmp op a.constFold b.constFold
  | .arith op a b => foldArith op a.constFold b.constFold
  | .and a b => foldAnd a.constFold b.constFold
  | .or a b => foldOr a.constFold b.constFold
  | .not a => foldNot a.constFold
  | .isNull a => foldIsNull a.constFold
  | .isNotNull a => foldIsNotNull a.constFold
  | .caseWhen arms d => foldCaseWhen (armsConstFold arms) d.constFold
  | .size a => foldSize a.constFold
  | .abs a => foldAbs a.constFold
  | .strPred op a b => foldStrPred op a.constFold b.constFold
  | .fn name xs => .fn name (exprsConstFold xs)
  | .agg fn a => .agg fn a.constFold
  | .exists q => .exists q.constFold
  | .sub q => .sub q.constFold
  | .array xs => .array (exprsConstFold xs)

def armsConstFold : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (foldPred c.constFold, v.constFold) :: armsConstFold rest

def exprsConstFold : List Expr → List Expr
  | [] => []
  | e :: rest => e.constFold :: exprsConstFold rest

def predsConstFold : List Expr → List Expr
  | [] => []
  | e :: rest => foldPred e.constFold :: predsConstFold rest

def exprListsConstFold : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => exprsConstFold xs :: exprListsConstFold rest

def namedExprsConstFold : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, e.constFold) :: namedExprsConstFold rest

def keyFiltersConstFold : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, e.constFold) :: keyFiltersConstFold rest

def itemsConstFold : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (e.constFold, n) :: itemsConstFold rest

def Item.constFold : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => .derived q.constFold
  | .lateral q => .lateral q.constFold
  | .unnest e => .unnest e.constFold
  | .reach et near far tt tk sk => .reach et near far tt tk (exprsConstFold sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (exprsConstFold sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (exprsConstFold sk) (namedExprsConstFold sc)
      (exprListsConstFold prior) (keyFiltersConstFold kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail seed.constFold et near far eid tt tk tc md (keyFiltersConstFold kf)

def itemListConstFold : List Item → List Item
  | [] => []
  | i :: rest => i.constFold :: itemListConstFold rest

def fromsConstFold : List From → List From
  | [] => []
  | .item i :: rest => .item i.constFold :: fromsConstFold rest
  | .leftJoin is on :: rest =>
    .leftJoin (itemListConstFold is) (foldPred on.constFold) :: fromsConstFold rest

def optExprsConstFold : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (exprsConstFold ks)

/-- Bottom-up constant folding over `Select`. -/
def Select.constFold : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (itemsConstFold items) (fromsConstFold froms) (predsConstFold filter)
      (optExprsConstFold grp) ord off lim
  | .unionAll names a b => .unionAll names a.constFold b.constFold
end

/-- `expr.const-fold`: bottom-up closed expression constant folding on `Query`. -/
def constFold (q : Query) : Query := q.constFold

private theorem itemsConstFold_names :
    ∀ its : List (Expr × String), (itemsConstFold its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [itemsConstFold, itemsConstFold_names rest]

private theorem itemListConstFold_map_nullRow {α : Type} :
    ∀ is : List Item, (itemListConstFold is).map (fun _ => nullRow (α := α)) = is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: rest => by simp [itemListConstFold, itemListConstFold_map_nullRow rest]

theorem constFold_outputNames : ∀ q : Query, (constFold q).outputNames = q.outputNames
  | .mk .. => by simp [constFold, Select.constFold, Select.outputNames, itemsConstFold_names]
  | .unionAll .. => by simp [constFold, Select.constFold, Select.outputNames]

section ConstFoldSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
theorem evalExpr_constFold (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp e.constFold = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => rfl
  | .cmp op a b => by
    simp only [Expr.constFold, evalExpr_foldCmp, evalExpr,
      evalExpr_constFold db S grp a, evalExpr_constFold db S grp b]
  | .arith op a b => by
    simp only [Expr.constFold, evalExpr_foldArith, evalExpr,
      evalExpr_constFold db S grp a, evalExpr_constFold db S grp b]
  | .and a b => by
    simp only [Expr.constFold, evalExpr_foldAnd, evalExpr,
      evalExpr_constFold db S grp a, evalExpr_constFold db S grp b]
  | .or a b => by
    simp only [Expr.constFold, evalExpr_foldOr, evalExpr,
      evalExpr_constFold db S grp a, evalExpr_constFold db S grp b]
  | .not a => by
    simp only [Expr.constFold, evalExpr_foldNot, evalExpr, evalExpr_constFold db S grp a]
  | .isNull a => by
    simp only [Expr.constFold, evalExpr_foldIsNull, evalExpr, evalExpr_constFold db S grp a]
  | .isNotNull a => by
    simp only [Expr.constFold, evalExpr_foldIsNotNull, evalExpr, evalExpr_constFold db S grp a]
  | .caseWhen arms d => by
    simp only [Expr.constFold, evalExpr_foldCaseWhen, evalExpr, evalExpr_constFold db S grp d]
    exact caseCell_armsConstFold db S grp arms (evalExpr db S grp d)
  | .size a => by
    simp only [Expr.constFold, evalExpr_foldSize, evalExpr, evalExpr_constFold db S grp a]
  | .abs a => by
    simp only [Expr.constFold, evalExpr_foldAbs, evalExpr, evalExpr_constFold db S grp a]
  | .strPred op a b => by
    simp only [Expr.constFold, evalExpr_foldStrPred, evalExpr,
      evalExpr_constFold db S grp a, evalExpr_constFold db S grp b]
  | .fn name xs => by
    simp only [Expr.constFold, evalExpr, evalValues_constFold db S grp xs]
  | .agg fn a => by
    simp only [Expr.constFold, evalExpr]
    congr 1
    apply List.map_congr_left; intro lv _
    exact evalExpr_constFold db (S.dropLast ++ [lv]) [] a
  | .exists q => by
    simp only [Expr.constFold, evalExpr, evalSelect_constFold db S q]
  | .sub q => by
    simp only [Expr.constFold, evalExpr, evalSelect_constFold db S q]
  | .array xs => by
    simp only [Expr.constFold, evalExpr, evalValues_constFold db S grp xs]

theorem caseCell_armsConstFold (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (arms : List (Expr × Expr)) (d : Option α),
      caseCell (evalArms db S grp (armsConstFold arms)) d = caseCell (evalArms db S grp arms) d
  | [], _ => rfl
  | (c, v) :: rest, d => by
    simp only [armsConstFold, evalArms, caseCell,
      isTrue_evalExpr_foldPred db S grp c.constFold,
      evalExpr_constFold db S grp c,
      evalExpr_constFold db S grp v,
      caseCell_armsConstFold db S grp rest d]

theorem evalValues_constFold (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (exprsConstFold xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [exprsConstFold, evalValues, evalExpr_constFold db S grp e, evalValues_constFold db S grp rest]

theorem holdsAll_predsConstFold (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (predsConstFold fs) = holdsAll db S fs
  | [] => rfl
  | e :: rest => by
    simp only [predsConstFold, holdsAll, isTrue_evalExpr_foldPred db S [] e.constFold,
      evalExpr_constFold db S [] e, holdsAll_predsConstFold db S rest]

theorem evalValueLists_constFold (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr), evalValueLists db S grp (exprListsConstFold xss) = evalValueLists db S grp xss
  | [] => rfl
  | xs :: rest => by
    simp only [exprListsConstFold, evalValueLists, evalValues_constFold db S grp xs,
      evalValueLists_constFold db S grp rest]

theorem evalNamedExprs_constFold (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr), evalNamedExprs db S grp (namedExprsConstFold xs) = evalNamedExprs db S grp xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [namedExprsConstFold, evalNamedExprs, evalExpr_constFold db S grp e,
      evalNamedExprs_constFold db S grp rest]

theorem evalKeyFilters_constFold (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ kf : List (Nat × Expr), evalKeyFilters db S grp (keyFiltersConstFold kf) = evalKeyFilters db S grp kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [keyFiltersConstFold, evalKeyFilters, evalExpr_constFold db S grp e,
      evalKeyFilters_constFold db S grp rest]

theorem evalItems_constFold (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ its : List (Expr × String), evalItems db S grp (itemsConstFold its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [itemsConstFold, evalItems, evalExpr_constFold db S grp e, evalItems_constFold db S grp rest]

theorem evalItem_constFold (db : Tables α) (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur it.constFold = evalItem db S cur it
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp only [Item.constFold, evalItem, evalSelect_constFold db S q]
  | .lateral q => by simp only [Item.constFold, evalItem, evalSelect_constFold db (S ++ [cur]) q]
  | .unnest e => by simp only [Item.constFold, evalItem, evalExpr_constFold db (S ++ [cur]) [] e]
  | .reach et near far tt tk sk => by
    simp only [Item.constFold, evalItem, evalValues_constFold db (S ++ [cur]) [] sk]
  | .minDepthReach et near far tt tk sk => by
    simp only [Item.constFold, evalItem, evalValues_constFold db (S ++ [cur]) [] sk]
  | .recTrail et near far eid tt tk tc md sk sc prior kf => by
    simp only [Item.constFold, evalItem,
      evalValues_constFold db (S ++ [cur]) [] sk,
      evalNamedExprs_constFold db (S ++ [cur]) [] sc,
      evalValueLists_constFold db (S ++ [cur]) [] prior,
      evalKeyFilters_constFold db (S ++ [cur]) [] kf]
  | .magicRecTrail seed et near far eid tt tk tc md kf => by
    simp only [Item.constFold, evalItem,
      evalSelect_constFold db S seed,
      evalKeyFilters_constFold db S [] kf]

theorem crossItems_constFold (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (itemListConstFold is) acc = crossItems db S is acc
  | [], _ => rfl
  | i :: rest, acc => by
    simp only [itemListConstFold, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv i.constFold).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_constFold db S lv i]
    rw [hstep]
    exact crossItems_constFold db S rest _

theorem evalFroms_constFold (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (fromsConstFold fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [fromsConstFold, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv i.constFold).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_constFold db S lv i]
    rw [hstep]
    exact evalFroms_constFold db S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [fromsConstFold, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S (itemListConstFold is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (foldPred on.constFold))
          if ms.isEmpty then [lv ++ (itemListConstFold is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_constFold db S is [lv], itemListConstFold_map_nullRow]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (foldPred on.constFold))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => by
          rw [isTrue_evalExpr_foldPred, evalExpr_constFold]
      rw [hfilt]
    rw [hstep]
    exact evalFroms_constFold db S rest _

theorem evalSelect_constFold (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S q.constFold = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    rw [Select.constFold]
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_constFold db S froms [[]]]
      exact List.filter_congr fun cur _ => holdsAll_predsConstFold db (S ++ [cur]) filter
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [optExprsConstFold, exprsConstFold]
          have hkeys : (fun cur => evalKeys db (S ++ [cur]) (k.constFold :: exprsConstFold ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact evalValues_constFold db (S ++ [cur]) [] (k :: ks')
          rw [hkeys]
    · intro pr
      exact evalItems_constFold db (S ++ [pr.1]) pr.2 items
  | .unionAll names a b => by
    simp only [Select.constFold, evalSelect, evalSelect_constFold db S a, evalSelect_constFold db S b]
end

theorem constFold_sound (db : Tables α) (q : Query) :
    evalQuery db (constFold q) = evalQuery db q :=
  evalSelect_constFold db [] q

end ConstFoldSound

/-! ## Pass 2: Range/Conflict Merging & Conjunct Simplification (`expr.range-merge`) -/

/-- Flatten nested `.and` and drop `.lit (.bool true)` onto an accumulator. -/
def flattenAndAcc : Expr → List Expr → List Expr
  | .lit (.bool true), acc => acc
  | .and a b, acc => flattenAndAcc a (flattenAndAcc b acc)
  | c, acc => c :: acc

/-- Flatten a `WHERE` filter list. -/
def flattenFilters : List Expr → List Expr
  | [] => []
  | c :: rest => flattenAndAcc c (flattenFilters rest)

/-- Single conjunct that is guaranteed to never be `isTrue`. -/
def isAlwaysFalsePred : Expr → Bool
  | .lit (.bool false) => true
  | .lit .null => true
  | .cmp _ (.lit .null) _ => true
  | .cmp _ _ (.lit .null) => true
  | .cmp .ne a b => exprSynEq a b
  | _ => false

/-- Two literals whose `Scalar.ofLit` values can never be equal (using `ofBool_inj`,
`ofLit_int_inj`, and `ofLit_string_inj`). -/
def rangeLitsConflict : Lit → Lit → Bool
  | .bool a, .bool b => a != b
  | .int a, .int b => a != b
  | .string a, .string b => a != b
  | _, _ => false

/-- Extract `(e, v)` from `e = lit v` or `lit v = e`. -/
def asEqLit : Expr → Option (Expr × Lit)
  | .cmp .eq e (.lit v) => some (e, v)
  | .cmp .eq (.lit v) e => some (e, v)
  | _ => none

/-- Extract `(e, v)` from `e <> lit v` or `lit v <> e`. -/
def asNeLit : Expr → Option (Expr × Lit)
  | .cmp .ne e (.lit v) => some (e, v)
  | .cmp .ne (.lit v) e => some (e, v)
  | _ => none

/-- Directed pairwise contradiction check: `c₁` and `c₂` cannot both be `isTrue`. -/
def contradictsDirected (c₁ c₂ : Expr) : Bool :=
  (match asEqLit c₁, asEqLit c₂ with
   | some (e₁, v₁), some (e₂, v₂) => exprSynEq e₁ e₂ && rangeLitsConflict v₁ v₂
   | _, _ => false) ||
  (match c₁, c₂ with
   | .cmp .eq a₁ b₁, .cmp .ne a₂ b₂ =>
     (exprSynEq a₁ a₂ && exprSynEq b₁ b₂) || (exprSynEq a₁ b₂ && exprSynEq b₁ a₂)
   | .cmp .lt a₁ b₁, .cmp .gt a₂ b₂ => exprSynEq a₁ a₂ && exprSynEq b₁ b₂
   | .cmp .lt a₁ b₁, .cmp .ge a₂ b₂ => exprSynEq a₁ a₂ && exprSynEq b₁ b₂
   | .cmp .gt a₁ b₁, .cmp .le a₂ b₂ => exprSynEq a₁ a₂ && exprSynEq b₁ b₂
   | .isNull a₁, .isNotNull a₂ => exprSynEq a₁ a₂
   | .isNull a₁, .cmp _ x y => exprSynEq a₁ x || exprSynEq a₁ y
   | e₁, .not e₂ => exprSynEq e₁ e₂
   | _, _ => false)

/-- Symmetric pairwise contradiction check. -/
def contradicts (c₁ c₂ : Expr) : Bool :=
  contradictsDirected c₁ c₂ || contradictsDirected c₂ c₁

/-- Does the list contain an always-false conjunct or a contradicting pair? -/
def rangeHasContradiction : List Expr → Bool
  | [] => false
  | c :: rest => isAlwaysFalsePred c || rest.any (contradicts c) || rangeHasContradiction rest

/-- Atomic subsumption check: whenever `strong` is `isTrue`, `weak` is also `isTrue`. -/
def subsumesAtom (strong weak : Expr) : Bool :=
  exprSynEq strong weak ||
  (match asEqLit strong, asNeLit weak with
   | some (e₁, v₁), some (e₂, v₂) => exprSynEq e₁ e₂ && rangeLitsConflict v₁ v₂
   | _, _ => false) ||
  match strong, weak with
  | .cmp .lt a₁ b₁, .cmp .le a₂ b₂ => exprSynEq a₁ a₂ && exprSynEq b₁ b₂
  | .cmp .gt a₁ b₁, .cmp .ge a₂ b₂ => exprSynEq a₁ a₂ && exprSynEq b₁ b₂
  | .cmp .eq a₁ b₁, .cmp .eq a₂ b₂ => exprSynEq a₁ b₂ && exprSynEq b₁ a₂
  | .cmp .ne a₁ b₁, .cmp .ne a₂ b₂ => exprSynEq a₁ b₂ && exprSynEq b₁ a₂
  | .cmp _ a₁ b₁, .isNotNull e => exprSynEq a₁ e || exprSynEq b₁ e
  | _, _ => false

/-- Subsumption into a disjunction on the right: `strong → w₁ ∨ w₂`. -/
def subsumesOrRight (strong : Expr) : Expr → Bool
  | .or w₁ w₂ => subsumesOrRight strong w₁ || subsumesOrRight strong w₂
  | w => subsumesAtom strong w

/-- Subsumption check: whenever `strong` is `isTrue`, `weak` is also `isTrue`. -/
def subsumes : Expr → Expr → Bool
  | .or s₁ s₂, w => exprSynEq (.or s₁ s₂) w || (subsumes s₁ w && subsumes s₂ w)
  | s, w => subsumesOrRight s w

/-- Fuel-bounded helper for removing duplicate and subsumed conjuncts. -/
def pruneSubsumedAux : Nat → List Expr → List Expr
  | 0, fs => fs
  | _ + 1, [] => []
  | fuel + 1, c :: rest =>
    let rest' := rest.filter (fun w => !subsumes c w)
    if rest'.any (fun s => subsumes s c) then
      pruneSubsumedAux fuel rest'
    else
      c :: pruneSubsumedAux fuel rest'

/-- Remove duplicate and subsumed conjuncts while preserving semantics. -/
def pruneSubsumed (fs : List Expr) : List Expr :=
  pruneSubsumedAux fs.length fs

/-- Full `WHERE` filter simplification for `rangeMerge`. -/
def rangeMergeFilters (fs : List Expr) : List Expr :=
  let flat := flattenFilters fs
  if rangeHasContradiction flat then [.lit (.bool false)]
  else pruneSubsumed flat

def rangeMergeSelect : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (rangeMergeFilters filter) grp ord off lim
  | .unionAll names a b => .unionAll names a b

/-- `expr.range-merge`: bottom-up `WHERE` conjunct simplification and conflict/range merging. -/
def rangeMerge (q : Query) : Query :=
  q.transformBottomUp (fun _ i => i) (fun _ s => rangeMergeSelect s) 0

private theorem rangeMergeSelect_outputNames : ∀ s : Select, (rangeMergeSelect s).outputNames = s.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem rangeMerge_outputNames (q : Query) : (rangeMerge q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => rangeMergeSelect_outputNames s) 0 q

section RangeMergeSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem holdsAll_flattenAndAcc (db : Tables α) (S : Stack α) :
    ∀ (c : Expr) (acc : List Expr),
      holdsAll db S (flattenAndAcc c acc) = holdsAll db S (c :: acc)
  | .lit (.bool true), acc => by
    simp [flattenAndAcc, holdsAll, evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
  | .and a b, acc => by
    simp only [flattenAndAcc]
    rw [holdsAll_flattenAndAcc db S a]
    simp only [holdsAll, evalExpr, isTrue_andCell, Bool.and_assoc]
    rw [holdsAll_flattenAndAcc db S b]
    rfl
  | .lit (.bool false), _ | .lit (.int _), _ | .lit (.float _), _ | .lit (.string _), _ | .lit .null, _
  | .col .., _ | .cmp .., _ | .arith .., _ | .or .., _
  | .not _, _ | .isNull _, _ | .isNotNull _, _ | .caseWhen .., _
  | .array _, _ | .size _, _ | .abs _, _ | .strPred .., _ | .fn .., _ | .countStar, _ | .agg .., _
  | .exists _, _ | .sub _, _ => rfl

private theorem holdsAll_flattenFilters (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (flattenFilters fs) = holdsAll db S fs
  | [] => rfl
  | c :: rest => by
    simp only [flattenFilters, holdsAll_flattenAndAcc]
    simp only [holdsAll, holdsAll_flattenFilters db S rest]

private theorem isAlwaysFalsePred_sound (db : Tables α) (S : Stack α) (c : Expr)
    (h : isAlwaysFalsePred c = true) :
    isTrue (evalExpr db S [] c) = false := by
  unfold isAlwaysFalsePred at h
  split at h
  · simp [evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
  · simp [evalExpr, Scalar.ofLit_null, isTrue, truthOf]
  · simp [evalExpr, Scalar.ofLit_null, cmpCell, isTrue, truthOf]
  · simp [evalExpr, Scalar.ofLit_null, cmpCell, isTrue, truthOf]
  · rename_i a b _ _
    have heq := exprSynEq_eq a b h
    rw [heq]
    simp only [evalExpr]
    cases evalExpr db S [] b with
    | none => rfl
    | some x => simp [cmpCell, cmpVal, isTrue_ofBool]
  · cases h

private theorem rangeLitsConflict_sound {v₁ v₂ : Lit} (h : rangeLitsConflict v₁ v₂ = true) {x : α}
    (h₁ : Scalar.ofLit v₁ = some x) (h₂ : Scalar.ofLit v₂ = some x) : False := by
  cases v₁ <;> cases v₂ <;> simp only [rangeLitsConflict] at h <;> try cases h
  · simp only [bne_iff_ne] at h
    rw [Scalar.ofLit_bool] at h₁ h₂
    exact h (ofBool_inj ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))
  · simp only [bne_iff_ne] at h
    exact h (Scalar.ofLit_int_inj _ _ x h₁ h₂)
  · simp only [bne_iff_ne] at h
    exact h (Scalar.ofLit_string_inj _ _ x h₁ h₂)

private theorem asEqLit_sound (db : Tables α) (S : Stack α) {c e : Expr} {v : Lit}
    (h : asEqLit c = some (e, v)) (ht : isTrue (evalExpr db S [] c) = true) :
    ∃ x, evalExpr db S [] e = some x ∧ Scalar.ofLit v = some x := by
  unfold asEqLit at h
  split at h
  · cases h
    simp only [evalExpr] at ht
    exact (isTrue_cmpCell_eq_iff _ _).mp ht
  · cases h
    simp only [evalExpr] at ht
    obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht
    exact ⟨x, hx2, hx1⟩
  · cases h

private theorem isTrue_cmpCell_some {op : CmpOp} {a b : Option α}
    (h : isTrue (cmpCell op a b) = true) : ∃ x y, a = some x ∧ b = some y := by
  cases a with
  | none => simp [cmpCell, isTrue, truthOf] at h
  | some x =>
    cases b with
    | none => simp [cmpCell, isTrue, truthOf] at h
    | some y => exact ⟨x, y, rfl, rfl⟩

private theorem contradictsDirected_sound (db : Tables α) (S : Stack α) {c₁ c₂ : Expr}
    (hc : contradictsDirected c₁ c₂ = true)
    (h₁ : isTrue (evalExpr db S [] c₁) = true)
    (h₂ : isTrue (evalExpr db S [] c₂) = true) : False := by
  unfold contradictsDirected at hc
  rcases Bool.or_eq_true_iff.mp hc with hlit | hpat
  · cases he1 : asEqLit c₁ with
    | none => simp [he1] at hlit
    | some p1 =>
      cases he2 : asEqLit c₂ with
      | none => simp [he1, he2] at hlit
      | some p2 =>
        simp only [he1, he2, Bool.and_eq_true] at hlit
        have heq := exprSynEq_eq p1.1 p2.1 hlit.1
        obtain ⟨x₁, hx₁, hv₁⟩ := asEqLit_sound db S he1 h₁
        obtain ⟨x₂, hx₂, hv₂⟩ := asEqLit_sound db S he2 h₂
        rw [heq] at hx₁
        have hxx : x₁ = x₂ := Option.some.inj (hx₁.symm.trans hx₂)
        subst hxx
        exact rangeLitsConflict_sound hlit.2 hv₁ hv₂
  · split at hpat
    · -- eq vs ne
      rename_i a1 b1 a2 b2
      rcases Bool.or_eq_true_iff.mp hpat with hsame | hswap
      · rcases Bool.and_eq_true_iff.mp hsame with ⟨ha, hb⟩
        rw [exprSynEq_eq a1 a2 ha, exprSynEq_eq b1 b2 hb] at h₁
        simp only [evalExpr] at h₁ h₂
        obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some h₁
        rw [hx, hy] at h₁ h₂
        simp [cmpCell, cmpVal, isTrue_ofBool] at h₁ h₂
        exact h₂ h₁
      · rcases Bool.and_eq_true_iff.mp hswap with ⟨ha, hb⟩
        rw [exprSynEq_eq a1 b2 ha, exprSynEq_eq b1 a2 hb] at h₁
        simp only [evalExpr] at h₁ h₂
        obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some h₁
        rw [hx, hy] at h₁ h₂
        simp [cmpCell, cmpVal, isTrue_ofBool] at h₁ h₂
        exact h₂ h₁.symm
    · -- lt vs gt
      rename_i a1 b1 a2 b2
      rcases Bool.and_eq_true_iff.mp hpat with ⟨ha, hb⟩
      rw [exprSynEq_eq a1 a2 ha, exprSynEq_eq b1 b2 hb] at h₁
      simp only [evalExpr] at h₁ h₂
      obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some h₁
      rw [hx, hy] at h₁ h₂
      simp only [cmpCell, cmpVal] at h₁ h₂
      cases ho : Scalar.compare x y with
      | none => rw [ho] at h₁; simp [isTrue, truthOf] at h₁
      | some o => rw [ho] at h₁ h₂; cases o <;> simp [isTrue_ofBool] at h₁ h₂
    · -- lt vs ge
      rename_i a1 b1 a2 b2
      rcases Bool.and_eq_true_iff.mp hpat with ⟨ha, hb⟩
      rw [exprSynEq_eq a1 a2 ha, exprSynEq_eq b1 b2 hb] at h₁
      simp only [evalExpr] at h₁ h₂
      obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some h₁
      rw [hx, hy] at h₁ h₂
      simp only [cmpCell, cmpVal] at h₁ h₂
      cases ho : Scalar.compare x y with
      | none => rw [ho] at h₁; simp [isTrue, truthOf] at h₁
      | some o => rw [ho] at h₁ h₂; cases o <;> simp [isTrue_ofBool] at h₁ h₂
    · -- gt vs le
      rename_i a1 b1 a2 b2
      rcases Bool.and_eq_true_iff.mp hpat with ⟨ha, hb⟩
      rw [exprSynEq_eq a1 a2 ha, exprSynEq_eq b1 b2 hb] at h₁
      simp only [evalExpr] at h₁ h₂
      obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some h₁
      rw [hx, hy] at h₁ h₂
      simp only [cmpCell, cmpVal] at h₁ h₂
      cases ho : Scalar.compare x y with
      | none => rw [ho] at h₁; simp [isTrue, truthOf] at h₁
      | some o => rw [ho] at h₁ h₂; cases o <;> simp [isTrue_ofBool] at h₁ h₂
    · -- isNull vs isNotNull
      rename_i a1 a2
      rw [exprSynEq_eq a1 a2 hpat] at h₁
      simp only [evalExpr, isTrue_ofBool] at h₁ h₂
      cases hv : evalExpr db S [] a2 <;> simp [hv] at h₁ h₂
    · -- isNull vs cmp
      rename_i a1 op x y
      simp only [evalExpr, isTrue_ofBool] at h₁
      rcases Bool.or_eq_true_iff.mp hpat with hx | hy
      · rw [exprSynEq_eq a1 x hx] at h₁
        cases hv : evalExpr db S [] x with
        | none => simp [evalExpr, hv, cmpCell, isTrue, truthOf] at h₂
        | some _ => simp [hv] at h₁
      · rw [exprSynEq_eq a1 y hy] at h₁
        cases hv : evalExpr db S [] y with
        | none => simp [evalExpr, hv, cmpCell, isTrue, truthOf] at h₂
        | some _ => simp [hv] at h₁
    · -- e₁ vs .not e₂
      rename_i e2
      rw [exprSynEq_eq c₁ e2 hpat] at h₁
      simp only [evalExpr, notCell, boolCell, isTrue, truthOf] at h₁ h₂
      cases ht : (evalExpr db S [] e2).bind Scalar.truth with
      | none => rw [ht] at h₁; cases h₁
      | some b =>
        rw [ht] at h₁ h₂
        cases b
        · cases h₁
        · simp [not3, Scalar.truth_ofBool] at h₂
    · cases hpat

private theorem contradicts_sound (db : Tables α) (S : Stack α) {c₁ c₂ : Expr}
    (hc : contradicts c₁ c₂ = true)
    (h₁ : isTrue (evalExpr db S [] c₁) = true)
    (h₂ : isTrue (evalExpr db S [] c₂) = true) : False := by
  rcases Bool.or_eq_true_iff.mp hc with h | h
  · exact contradictsDirected_sound db S h h₁ h₂
  · exact contradictsDirected_sound db S h h₂ h₁

private theorem rangeHasContradiction_sound (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, rangeHasContradiction fs = true → holdsAll db S fs = false
  | [], h => by cases h
  | c :: rest, h => by
    simp only [rangeHasContradiction, Bool.or_eq_true] at h
    rcases h with (hf | hany) | hrest
    · simp [holdsAll, isAlwaysFalsePred_sound db S c hf]
    · simp only [List.any_eq_true] at hany
      obtain ⟨c₂, hmem, hcon⟩ := hany
      cases hres : holdsAll db S (c :: rest) with
      | false => rfl
      | true =>
        simp only [holdsAll, Bool.and_eq_true, holdsAll_all, List.all_eq_true] at hres
        exact absurd (contradicts_sound db S hcon hres.1 (hres.2 c₂ hmem)) id
    · simp [holdsAll, rangeHasContradiction_sound db S rest hrest]

private theorem isTrue_orCell_l (a b : Option α) (ha : isTrue a = true) :
    isTrue (orCell a b) = true := by
  simp only [isTrue] at ha ⊢
  simp only [orCell, boolCell]
  rw [show truthOf a = some true from by simpa using ha]
  cases truthOf b <;> simp [or3, truthOf, Scalar.truth_ofBool]

private theorem isTrue_orCell_r (a b : Option α) (hb : isTrue b = true) :
    isTrue (orCell a b) = true := by
  simp only [isTrue] at hb ⊢
  simp only [orCell, boolCell]
  rw [show truthOf b = some true from by simpa using hb]
  cases truthOf a with
  | none => simp [or3, truthOf, Scalar.truth_ofBool]
  | some v => cases v <;> simp [or3, truthOf, Scalar.truth_ofBool]

private theorem isTrue_orCell_mp (a b : Option α) (h : isTrue (orCell a b) = true) :
    isTrue a = true ∨ isTrue b = true := by
  simp only [isTrue] at h ⊢
  simp only [orCell, boolCell] at h
  cases ha : truthOf a with
  | none =>
    rw [ha] at h
    cases hb : truthOf b with
    | none => rw [hb] at h; simp [or3, truthOf] at h
    | some vb =>
      rw [hb] at h
      cases vb with
      | false => simp [or3, truthOf, Scalar.truth_ofBool] at h
      | true => exact .inr (by simpa using hb)
  | some va =>
    rw [ha] at h
    cases va with
    | true => exact .inl (by simpa using ha)
    | false =>
      cases hb : truthOf b with
      | none => rw [hb] at h; simp [or3, truthOf] at h
      | some vb =>
        rw [hb] at h
        cases vb with
        | false => simp [or3, truthOf, Scalar.truth_ofBool] at h
        | true => exact .inr (by simpa using hb)

private theorem rangeLitsConflict_isSome_right {v₁ v₂ : Lit} (hc : rangeLitsConflict v₁ v₂ = true) :
    (Scalar.ofLit (α := α) v₂).isSome = true := by
  cases v₁ <;> cases v₂ <;> simp [rangeLitsConflict] at hc
  · simp [Scalar.ofLit_bool]
  · exact Scalar.ofLit_int_isSome _
  · exact Scalar.ofLit_string_isSome _

private theorem rangeLitsConflict_ne {v₁ v₂ : Lit} {x y : α}
    (hc : rangeLitsConflict v₁ v₂ = true)
    (h₁ : Scalar.ofLit v₁ = some x) (h₂ : Scalar.ofLit v₂ = some y) : x ≠ y := by
  intro heq; subst heq
  cases v₁ <;> cases v₂ <;> simp [rangeLitsConflict] at hc
  · rw [Scalar.ofLit_bool] at h₁ h₂
    exact hc (ofBool_inj (Option.some.inj (h₁.trans h₂.symm)))
  · exact hc (Scalar.ofLit_int_inj _ _ _ h₁ h₂)
  · exact hc (Scalar.ofLit_string_inj _ _ _ h₁ h₂)

private theorem isTrue_asEqLit {db : Tables α} {S : Stack α} {c e : Expr} {v : Lit}
    (has : asEqLit c = some (e, v)) (h : isTrue (evalExpr db S [] c) = true) :
    ∃ x, evalExpr db S [] e = some x ∧ Scalar.ofLit v = some x := by
  cases c with
  | cmp op a b =>
    cases op <;> try (simp [asEqLit] at has)
    cases b with
    | lit vb =>
      simp only [asEqLit, Option.some.injEq, Prod.mk.injEq] at has
      obtain ⟨rfl, rfl⟩ := has
      simp only [evalExpr] at h
      obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some h
      rw [hx, hy] at h
      simp [cmpCell, cmpVal, isTrue_ofBool] at h
      subst h
      exact ⟨x, hx, hy⟩
    | _ =>
      cases a with
      | lit va =>
        simp only [asEqLit, Option.some.injEq, Prod.mk.injEq] at has
        obtain ⟨rfl, rfl⟩ := has
        simp only [evalExpr] at h
        obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some h
        rw [hx, hy] at h
        simp [cmpCell, cmpVal, isTrue_ofBool] at h
        subst h
        exact ⟨x, hy, hx⟩
      | _ => simp [asEqLit] at has
  | _ => simp [asEqLit] at has

private theorem isTrue_of_asNeLit {db : Tables α} {S : Stack α} {c e : Expr} {v : Lit} {x y : α}
    (has : asNeLit c = some (e, v))
    (he : evalExpr db S [] e = some x) (hv : Scalar.ofLit v = some y) (hne : x ≠ y) :
    isTrue (evalExpr db S [] c) = true := by
  cases c with
  | cmp op a b =>
    cases op <;> try (simp [asNeLit] at has)
    cases b with
    | lit vb =>
      simp only [asNeLit, Option.some.injEq, Prod.mk.injEq] at has
      obtain ⟨rfl, rfl⟩ := has
      simp [evalExpr, he, hv, cmpCell, cmpVal, isTrue_ofBool, hne]
    | _ =>
      cases a with
      | lit va =>
        simp only [asNeLit, Option.some.injEq, Prod.mk.injEq] at has
        obtain ⟨rfl, rfl⟩ := has
        change isTrue (cmpCell .ne (Scalar.ofLit va) (evalExpr db S [] _)) = true
        rw [he, hv]
        simp [cmpCell, cmpVal, isTrue_ofBool, Ne.symm hne]
      | _ => simp [asNeLit] at has
  | _ => simp [asNeLit] at has

private theorem subsumesAtom_sound (db : Tables α) (S : Stack α) {s w : Expr}
    (h : subsumesAtom s w = true) (hs : isTrue (evalExpr db S [] s) = true) :
    isTrue (evalExpr db S [] w) = true := by
  unfold subsumesAtom at h
  rcases Bool.or_eq_true_iff.mp h with h12 | hpat
  · rcases Bool.or_eq_true_iff.mp h12 with heq | hne
    · rw [← exprSynEq_eq s w heq]; exact hs
    · cases h1 : asEqLit s with
      | none => rw [h1] at hne; cases hne
      | some p1 =>
        cases h2 : asNeLit w with
        | none => rw [h1, h2] at hne; cases hne
        | some p2 =>
          rw [h1, h2] at hne
          rcases Bool.and_eq_true_iff.mp hne with ⟨he, hc⟩
          obtain ⟨x, hx, hv1⟩ := isTrue_asEqLit h1 hs
          rw [exprSynEq_eq p1.1 p2.1 he] at hx
          have hsome := rangeLitsConflict_isSome_right (α := α) hc
          cases hv2 : Scalar.ofLit (α := α) p2.2 with
          | none => rw [hv2] at hsome; cases hsome
          | some y =>
            exact isTrue_of_asNeLit h2 hx hv2 (rangeLitsConflict_ne hc hv1 hv2)
  · split at hpat
    · -- lt subsumes le
      rename_i a1 b1 a2 b2
      rcases Bool.and_eq_true_iff.mp hpat with ⟨ha, hb⟩
      rw [exprSynEq_eq a1 a2 ha, exprSynEq_eq b1 b2 hb] at hs
      simp only [evalExpr] at hs ⊢
      obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some hs
      rw [hx, hy] at hs ⊢
      simp only [cmpCell, cmpVal] at hs ⊢
      cases ho : Scalar.compare x y with
      | none => rw [ho] at hs; simp [isTrue, truthOf] at hs
      | some o => rw [ho] at hs; cases o <;> simp [isTrue_ofBool] at hs ⊢
    · -- gt subsumes ge
      rename_i a1 b1 a2 b2
      rcases Bool.and_eq_true_iff.mp hpat with ⟨ha, hb⟩
      rw [exprSynEq_eq a1 a2 ha, exprSynEq_eq b1 b2 hb] at hs
      simp only [evalExpr] at hs ⊢
      obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some hs
      rw [hx, hy] at hs ⊢
      simp only [cmpCell, cmpVal] at hs ⊢
      cases ho : Scalar.compare x y with
      | none => rw [ho] at hs; simp [isTrue, truthOf] at hs
      | some o => rw [ho] at hs; cases o <;> simp [isTrue_ofBool] at hs ⊢
    · -- eq symmetric
      rename_i a1 b1 a2 b2
      rcases Bool.and_eq_true_iff.mp hpat with ⟨ha, hb⟩
      rw [exprSynEq_eq a1 b2 ha, exprSynEq_eq b1 a2 hb] at hs
      simp only [evalExpr] at hs ⊢
      rw [cmpCell_eq_comm]; exact hs
    · -- ne symmetric
      rename_i a1 b1 a2 b2
      rcases Bool.and_eq_true_iff.mp hpat with ⟨ha, hb⟩
      rw [exprSynEq_eq a1 b2 ha, exprSynEq_eq b1 a2 hb] at hs
      simp only [evalExpr] at hs ⊢
      obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some hs
      rw [hx, hy] at hs ⊢
      simp [cmpCell, cmpVal, isTrue_ofBool] at hs ⊢
      exact Ne.symm hs
    · -- cmp subsumes isNotNull
      rename_i op a1 b1 e
      simp only [evalExpr] at hs ⊢
      obtain ⟨x, y, hx, hy⟩ := isTrue_cmpCell_some hs
      rcases Bool.or_eq_true_iff.mp hpat with ha | hb
      · rw [exprSynEq_eq a1 e ha] at hx
        simp [hx, isTrue_ofBool]
      · rw [exprSynEq_eq b1 e hb] at hy
        simp [hy, isTrue_ofBool]
    · cases hpat

private theorem subsumesOrRight_sound (db : Tables α) (S : Stack α) (s : Expr) :
    ∀ w : Expr, subsumesOrRight s w = true → isTrue (evalExpr db S [] s) = true →
      isTrue (evalExpr db S [] w) = true
  | .or w₁ w₂, h, hs => by
    simp only [subsumesOrRight, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with h₁ | h₂
    · exact isTrue_orCell_l _ _ (subsumesOrRight_sound db S s w₁ h₁ hs)
    · exact isTrue_orCell_r _ _ (subsumesOrRight_sound db S s w₂ h₂ hs)
  | .col .., h, hs | .lit _, h, hs | .cmp .., h, hs | .arith .., h, hs
  | .and .., h, hs | .not _, h, hs | .isNull _, h, hs | .isNotNull _, h, hs
  | .caseWhen .., h, hs | .size _, h, hs | .abs _, h, hs | .strPred .., h, hs
  | .fn .., h, hs | .countStar, h, hs | .agg .., h, hs | .exists _, h, hs
  | .sub _, h, hs | .array _, h, hs =>
    subsumesAtom_sound db S h hs

private theorem subsumes_sound (db : Tables α) (S : Stack α) :
    ∀ {s w : Expr}, subsumes s w = true → isTrue (evalExpr db S [] s) = true →
      isTrue (evalExpr db S [] w) = true
  | .or s₁ s₂, w, h, hs => by
    simp only [subsumes, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with heq | ⟨h₁, h₂⟩
    · rw [← exprSynEq_eq (.or s₁ s₂) w heq]; exact hs
    · simp only [evalExpr] at hs
      rcases isTrue_orCell_mp _ _ hs with hs₁ | hs₂
      · exact subsumes_sound db S h₁ hs₁
      · exact subsumes_sound db S h₂ hs₂
  | .col .., _, h, hs | .lit _, _, h, hs | .cmp .., _, h, hs | .arith .., _, h, hs
  | .and .., _, h, hs | .not _, _, h, hs | .isNull _, _, h, hs | .isNotNull _, _, h, hs
  | .caseWhen .., _, h, hs | .size _, _, h, hs | .abs _, _, h, hs | .strPred .., _, h, hs
  | .fn .., _, h, hs | .countStar, _, h, hs | .agg .., _, h, hs | .exists _, _, h, hs
  | .sub _, _, h, hs | .array _, _, h, hs =>
    subsumesOrRight_sound db S _ _ h hs

private theorem holdsAll_filter_subsumed (db : Tables α) (S : Stack α) (c : Expr) (rest : List Expr) :
    holdsAll db S (c :: rest.filter (fun w => !subsumes c w)) = holdsAll db S (c :: rest) := by
  simp only [holdsAll, holdsAll_all]
  cases hc : isTrue (evalExpr db S [] c) with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_filter, Bool.not_eq_true']
    constructor
    · intro h w hw
      by_cases hsub : subsumes c w = true
      · exact subsumes_sound db S hsub hc
      · exact h w ⟨hw, Bool.eq_false_iff.mpr hsub⟩
    · intro h w ⟨hw, _⟩
      exact h w hw

private theorem holdsAll_pruneSubsumedAux (db : Tables α) (S : Stack α) :
    ∀ (fuel : Nat) (fs : List Expr), holdsAll db S (pruneSubsumedAux fuel fs) = holdsAll db S fs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, c :: rest => by
    simp only [pruneSubsumedAux]
    split
    · rename_i hany
      rw [holdsAll_pruneSubsumedAux db S fuel, ← holdsAll_filter_subsumed db S c rest]
      simp only [List.any_eq_true] at hany
      obtain ⟨s, hs_mem, hs_sub⟩ := hany
      cases hrest : holdsAll db S (rest.filter (fun w => !subsumes c w)) with
      | false => simp [holdsAll, hrest]
      | true =>
        have hs_true : isTrue (evalExpr db S [] s) = true := by
          rw [holdsAll_all, List.all_eq_true] at hrest
          exact hrest s hs_mem
        simp [holdsAll, hrest, subsumes_sound db S hs_sub hs_true]
    · simp only [holdsAll, holdsAll_pruneSubsumedAux db S fuel]
      exact holdsAll_filter_subsumed db S c rest

private theorem holdsAll_pruneSubsumed (db : Tables α) (S : Stack α) (fs : List Expr) :
    holdsAll db S (pruneSubsumed fs) = holdsAll db S fs :=
  holdsAll_pruneSubsumedAux db S fs.length fs

theorem holdsAll_rangeMergeFilters (db : Tables α) (S : Stack α) (fs : List Expr) :
    holdsAll db S (rangeMergeFilters fs) = holdsAll db S fs := by
  simp only [rangeMergeFilters]
  split
  · rename_i hcon
    rw [← holdsAll_flattenFilters db S fs, rangeHasContradiction_sound db S _ hcon]
    simp [holdsAll, evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
  · rw [holdsAll_pruneSubsumed, holdsAll_flattenFilters]

private theorem evalSelect_rangeMergeSelect (db : Tables α) (S : Stack α) (s : Select) :
    evalSelect db S (rangeMergeSelect s) = evalSelect db S s := by
  cases s with
  | mk d items froms filter grp ord off lim =>
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ (fun _ => rfl) (fun _ => rfl)
    exact List.filter_congr fun cur _ => holdsAll_rangeMergeFilters db (S ++ [cur]) filter
  | unionAll _ _ _ => rfl

theorem rangeMerge_sound (db : Tables α) (q : Query) :
    evalQuery db (rangeMerge q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S s => evalSelect_rangeMergeSelect db S s) [] q

end RangeMergeSound

/-! ## Pass 3: Selectivity-Sorted Predicate Reordering (`pred.reorder`) -/

mutual
/-- Does `e` contain a subquery (`.exists` or `.sub`)? -/
def Expr.hasSubquery : Expr → Bool
  | .exists _ | .sub _ => true
  | .col .. | .lit _ | .countStar => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.hasSubquery || b.hasSubquery
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => a.hasSubquery
  | .caseWhen arms d => armsHasSubquery arms || d.hasSubquery
  | .fn _ xs | .array xs => exprsHasSubquery xs

def armsHasSubquery : List (Expr × Expr) → Bool
  | [] => false
  | (c, v) :: rest => c.hasSubquery || v.hasSubquery || armsHasSubquery rest

def exprsHasSubquery : List Expr → Bool
  | [] => false
  | e :: rest => e.hasSubquery || exprsHasSubquery rest
end

/-- Default structural selectivity score for `WHERE` conjuncts (lower = evaluated earlier). -/
def defaultPredScore (_lvl : Nat) (_froms : List From) : Expr → Nat
  | .lit (.bool false) | .lit .null => 0
  | .cmp .eq (.col _ _ _) (.lit _) | .cmp .eq (.lit _) (.col _ _ _) => 10
  | .cmp .eq (.col _ _ _) (.col _ _ _) => 20
  | .cmp .lt (.col _ _ _) (.lit _) | .cmp .le (.col _ _ _) (.lit _)
  | .cmp .gt (.col _ _ _) (.lit _) | .cmp .ge (.col _ _ _) (.lit _)
  | .cmp .lt (.lit _) (.col _ _ _) | .cmp .le (.lit _) (.col _ _ _)
  | .cmp .gt (.lit _) (.col _ _ _) | .cmp .ge (.lit _) (.col _ _ _) => 30
  | .isNull (.col _ _ _) => 35
  | .isNotNull (.col _ _ _) => 40
  | .strPred _ _ _ => 50
  | .exists _ | .sub _ => 90
  | e => if e.hasSubquery then 90 else 60

def reorderPredicatesSelect (score : Nat → List From → Expr → Nat) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let f := score lvl froms
    .mk d items froms (sortBy (fun a b => f a < f b) filter) grp ord off lim
  | .unionAll names a b => .unionAll names a b

/-- `pred.reorder` parameterized by an arbitrary selectivity scoring function. -/
def reorderPredicatesWith (score : Nat → List From → Expr → Nat) (q : Query) : Query :=
  q.transformBottomUp (fun _ i => i) (reorderPredicatesSelect score) 0

/-- `pred.reorder`: selectivity-sorted `WHERE` conjunct reordering using `defaultPredScore`. -/
def reorderPredicates (q : Query) : Query :=
  reorderPredicatesWith defaultPredScore q

private theorem reorderPredicatesSelect_outputNames (score : Nat → List From → Expr → Nat) (lvl : Nat) :
    ∀ s : Select, (reorderPredicatesSelect score lvl s).outputNames = s.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem reorderPredicatesWith_outputNames (score : Nat → List From → Expr → Nat) (q : Query) :
    (reorderPredicatesWith score q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (reorderPredicatesSelect_outputNames score) 0 q

theorem reorderPredicates_outputNames (q : Query) :
    (reorderPredicates q).outputNames = q.outputNames :=
  reorderPredicatesWith_outputNames defaultPredScore q

section ReorderSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem insertBy_perm {γ : Type} (lt : γ → γ → Bool) (x : γ) :
    ∀ xs : List γ, (insertBy lt x xs).Perm (x :: xs)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (insertBy_perm lt x ys)).trans (List.Perm.swap x y ys)

private theorem sortBy_perm {γ : Type} (lt : γ → γ → Bool) (xs : List γ) :
    (sortBy lt xs).Perm xs := by
  unfold sortBy
  suffices ∀ (acc l : List γ), (l.foldl (fun a x => insertBy lt x a) acc).Perm (l ++ acc) by
    simpa using this [] xs
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.cons_append]
    exact (ih _).trans ((List.Perm.append_left xs (insertBy_perm lt x acc)).trans List.perm_middle)

theorem holdsAll_perm (db : Tables α) (S : Stack α) {fs gs : List Expr} (h : fs.Perm gs) :
    holdsAll db S fs = holdsAll db S gs := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [holdsAll, ih]
  | swap x y l =>
    simp only [holdsAll]
    rw [← Bool.and_assoc, Bool.and_comm (isTrue (evalExpr db S [] y)), Bool.and_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem evalSelect_reorderPredicatesSelect (db : Tables α) (S : Stack α)
    (score : Nat → List From → Expr → Nat) (s : Select) :
    evalSelect db S (reorderPredicatesSelect score S.length s) = evalSelect db S s := by
  cases s with
  | mk d items froms filter grp ord off lim =>
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ (fun _ => rfl) (fun _ => rfl)
    exact List.filter_congr fun cur _ =>
      holdsAll_perm db (S ++ [cur]) (sortBy_perm _ filter)
  | unionAll _ _ _ => rfl

theorem reorderPredicatesWith_sound (score : Nat → List From → Expr → Nat)
    (db : Tables α) (q : Query) :
    evalQuery db (reorderPredicatesWith score q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S s => evalSelect_reorderPredicatesSelect db S score s) [] q

theorem reorderPredicates_sound (db : Tables α) (q : Query) :
    evalQuery db (reorderPredicates q) = evalQuery db q :=
  reorderPredicatesWith_sound defaultPredScore db q

end ReorderSound

end CypherLean.Sql
