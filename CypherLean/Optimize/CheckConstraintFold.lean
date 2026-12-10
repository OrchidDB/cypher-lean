import CypherLean.Optimize.NotNullFold
import CypherLean.Optimize.ExprSimplify
import CypherLean.Optimize.BoolNullSimplify

/-!
# Schema-Aware `CHECK` Constraint & Range Folding (`expr.check-constraint-fold`)

Uses declarative `CHECK` constraints harvested from SQL `CREATE TABLE` DDL
(`Mapping.Table.checkConstraints`) together with `NOT NULL` column constraints
(`NotNullDb`) to fold and simplify `WHERE` predicates (including range queries)
on guaranteed inner base tables:

- **Arbitrary integer range subsumption (tautology elimination)**:
  When `CHECK (amount > 0)` holds on a `NOT NULL` column, `WHERE amount >= -10 AND amount <= 100`
  (or `WHERE amount BETWEEN -10 AND 100`) simplifies to `WHERE amount <= 100` because
  `amount > 0` implies `amount >= -10` (and `amount <> -5`, `amount > -1`, etc.).
- **Arbitrary integer range contradiction**:
  When `CHECK (amount > 0)` holds on a `NOT NULL` column, `WHERE amount <= 0` or
  `WHERE amount BETWEEN -50 AND -1` or `WHERE amount = -10` folds to `FALSE`
  (and `emptyPrune` collapses the query to `WHERE FALSE LIMIT 0`).
- **General subsumption and contradiction**:
  Also handles `CHECK (status <> 'deleted')` and `CHECK (status IN (...))` via
  `subsumes` and `contradicts`.

Main theorems (zero `sorry`):
- `checkConstraintFold_sound`: exact preservation of `evalQuery db` (rows,
  multiplicities, and order) on every database satisfying `RangeOrderLaws α`,
  `NotNullDb m db`, and `CheckDb m db`.
- `checkConstraintFold_outputNames`: output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

def checkOpToCmpOp : CheckOp → CmpOp
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge

/-- Lower a single-column `CheckConstraint` to a `Sql.Expr` at `(lvl, pos)`. -/
def checkToSqlExpr (lvl pos : Nat) : CheckConstraint → Expr
  | .intCmp c op v => .cmp (checkOpToCmpOp op) (.col lvl pos c) (.lit (.int v))
  | .strNeq c v => .cmp .ne (.col lvl pos c) (.lit (.string v))
  | .strIn _ [] => .lit (.bool false)
  | .strIn c (v :: vs) =>
    vs.foldl (fun acc w => .or acc (.cmp .eq (.col lvl pos c) (.lit (.string w))))
      (.cmp .eq (.col lvl pos c) (.lit (.string v)))

/-- Database-level `CHECK` constraint invariant: for every table `tm ∈ m.tables`,
every row `r ∈ db tm.name`, and every `c ∈ tm.checkConstraints`, whenever the
constrained column is non-NULL (SQL `CHECK` allows `NULL`), the check predicate
holds on `r`. -/
def CheckDb {α : Type} [Scalar α] [DecidableEq α] (m : Mapping) (db : Tables α) : Prop :=
  ∀ tm ∈ m.tables, ∀ r ∈ db tm.name, ∀ c ∈ tm.checkConstraints,
    (r c.col).isSome = true →
    isTrue (evalExpr db [[r]] [] (checkToSqlExpr 0 0 c)) = true

/-- Extract `(x, op, c)` from an integer literal comparison `x op c` (or `c = x` / `c <> x`). -/
def asIntBound : Expr → Option (Expr × CmpOp × Int)
  | .cmp op x (.lit (.int c)) => some (x, op, c)
  | .cmp .eq (.lit (.int c)) x => some (x, .eq, c)
  | .cmp .ne (.lit (.int c)) x => some (x, .ne, c)
  | _ => none

/-- Decidable check: does `x op1 c1` imply `x op2 c2` for integer constants `c1, c2`? -/
def intRangeSubsumes : CmpOp → Int → CmpOp → Int → Bool
  | .gt, c1, .gt, c2 => decide (c1 ≥ c2)
  | .gt, c1, .ge, c2 => decide (c1 ≥ c2)
  | .gt, c1, .ne, c2 => decide (c1 ≥ c2)
  | .ge, c1, .gt, c2 => decide (c1 > c2)
  | .ge, c1, .ge, c2 => decide (c1 ≥ c2)
  | .ge, c1, .ne, c2 => decide (c1 > c2)
  | .lt, c1, .lt, c2 => decide (c1 ≤ c2)
  | .lt, c1, .le, c2 => decide (c1 ≤ c2)
  | .lt, c1, .ne, c2 => decide (c1 ≤ c2)
  | .le, c1, .lt, c2 => decide (c1 < c2)
  | .le, c1, .le, c2 => decide (c1 ≤ c2)
  | .le, c1, .ne, c2 => decide (c1 < c2)
  | .eq, c1, .gt, c2 => decide (c1 > c2)
  | .eq, c1, .ge, c2 => decide (c1 ≥ c2)
  | .eq, c1, .lt, c2 => decide (c1 < c2)
  | .eq, c1, .le, c2 => decide (c1 ≤ c2)
  | .eq, c1, .ne, c2 => decide (c1 ≠ c2)
  | .eq, c1, .eq, c2 => decide (c1 = c2)
  | .ne, c1, .ne, c2 => decide (c1 = c2)
  | _, _, _, _ => false

/-- Decidable check: does `x op1 c1` contradict `x op2 c2` for integer constants `c1, c2`? -/
def intRangeContradicts : CmpOp → Int → CmpOp → Int → Bool
  | .gt, c1, .lt, c2 => decide (c2 ≤ c1)
  | .gt, c1, .le, c2 => decide (c2 ≤ c1)
  | .gt, c1, .eq, c2 => decide (c2 ≤ c1)
  | .ge, c1, .lt, c2 => decide (c2 ≤ c1)
  | .ge, c1, .le, c2 => decide (c2 < c1)
  | .ge, c1, .eq, c2 => decide (c2 < c1)
  | .lt, c1, .gt, c2 => decide (c1 ≤ c2)
  | .lt, c1, .ge, c2 => decide (c1 ≤ c2)
  | .lt, c1, .eq, c2 => decide (c1 ≤ c2)
  | .le, c1, .gt, c2 => decide (c1 ≤ c2)
  | .le, c1, .ge, c2 => decide (c1 < c2)
  | .le, c1, .eq, c2 => decide (c1 < c2)
  | .eq, c1, .gt, c2 => decide (c1 ≤ c2)
  | .eq, c1, .ge, c2 => decide (c1 < c2)
  | .eq, c1, .lt, c2 => decide (c1 ≥ c2)
  | .eq, c1, .le, c2 => decide (c1 > c2)
  | .eq, c1, .eq, c2 => decide (c1 ≠ c2)
  | .eq, c1, .ne, c2 => decide (c1 = c2)
  | .ne, c1, .eq, c2 => decide (c1 = c2)
  | _, _, _, _ => false

/-- Does `checkExpr` subsume `f` (either syntactically or via integer range arithmetic)? -/
def checkSubsumes (checkExpr f : Expr) : Bool :=
  subsumes checkExpr f ||
  match asIntBound checkExpr, asIntBound f with
  | some (x1, op1, c1), some (x2, op2, c2) => exprSynEq x1 x2 && intRangeSubsumes op1 c1 op2 c2
  | _, _ => false

/-- Does `checkExpr` contradict `f` (either syntactically or via integer range arithmetic)? -/
def checkContradicts (checkExpr f : Expr) : Bool :=
  contradicts checkExpr f ||
  match asIntBound checkExpr, asIntBound f with
  | some (x1, op1, c1), some (x2, op2, c2) => exprSynEq x1 x2 && intRangeContradicts op1 c1 op2 c2
  | _, _ => false

/-- Collect active `(pos, constraint)` pairs for `NOT NULL` columns of guaranteed
inner base tables in `tbls`. -/
def activeInnerChecks (m : Mapping) (tbls : List (Nat × String)) : List (Nat × CheckConstraint) :=
  tbls.flatMap fun (pos, tname) =>
    match m.tables.find? (·.name == tname) with
    | none => []
    | some tm =>
      tm.checkConstraints.filterMap fun c =>
        if isNotNullCol m tname c.col then some (pos, c) else none

/-- Fold a `WHERE` conjunct `f` (recursing through `AND`) using active `CHECK` constraints
at level `lvl`. -/
def foldCheckFilter (checks : List (Nat × CheckConstraint)) (lvl : Nat) : Expr → Expr
  | .and a b => .and (foldCheckFilter checks lvl a) (foldCheckFilter checks lvl b)
  | f =>
    if checks.any (fun (pos, c) => checkSubsumes (checkToSqlExpr lvl pos c) f) then
      .lit (.bool true)
    else if checks.any (fun (pos, c) => checkContradicts (checkToSqlExpr lvl pos c) f) then
      .lit (.bool false)
    else
      f

/-- Apply `CHECK` constraint folding to one `Select` node at nesting depth `lvl`. -/
def checkConstraintFoldSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let tbls := innerTablePositions froms 0
    let checks := activeInnerChecks m tbls
    if checks.isEmpty then .mk d items froms filter grp ord off lim
    else .mk d items froms (filter.map (foldCheckFilter checks lvl)) grp ord off lim
  | q@(.unionAll _ _ _) => q

/-- Schema-aware `CHECK` constraint & range folding across an entire `Query`. -/
def checkConstraintFold (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (checkConstraintFoldSelect m) 0

theorem checkConstraintFoldSelect_outputNames (m : Mapping) (lvl : Nat) (q : Select) :
    (checkConstraintFoldSelect m lvl q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [checkConstraintFoldSelect]
    split <;> rfl

theorem checkConstraintFold_outputNames (m : Mapping) (q : Query) :
    (checkConstraintFold m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (checkConstraintFoldSelect_outputNames m) 0 q

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem asIntBound_eval (db : Tables α) (S : Stack α) {e x : Expr} {op : CmpOp} {c : Int}
    (h : asIntBound e = some (x, op, c)) :
    isTrue (evalExpr db S [] e) = isTrue (cmpCell op (evalExpr db S [] x) (Scalar.ofLit (.int c))) := by
  unfold asIntBound at h
  split at h
  · cases h; rfl
  · cases h
    simp only [evalExpr]
    cases evalExpr db S [] x <;> cases Scalar.ofLit (α := α) (.int c) <;>
      simp [cmpCell, cmpVal, eq_comm]
  · cases h
    simp only [evalExpr]
    cases evalExpr db S [] x <;> cases Scalar.ofLit (α := α) (.int c) <;>
      simp [cmpCell, cmpVal, eq_comm]
  · cases h

private theorem isTrue_cmpVal_gt {x y : α} :
    isTrue (cmpVal .gt x y) = true ↔ Scalar.compare x y = some .gt := by
  simp only [cmpVal]
  cases hc : Scalar.compare x y with
  | none => simp [isTrue, truthOf]
  | some o => cases o <;> simp [isTrue, truthOf, Scalar.truth_ofBool]

private theorem isTrue_cmpVal_ge {x y : α} :
    isTrue (cmpVal .ge x y) = true ↔ (Scalar.compare x y = some .gt ∨ Scalar.compare x y = some .eq) := by
  simp only [cmpVal]
  cases hc : Scalar.compare x y with
  | none => simp [isTrue, truthOf]
  | some o => cases o <;> simp [isTrue, truthOf, Scalar.truth_ofBool]

private theorem isTrue_cmpVal_lt {x y : α} :
    isTrue (cmpVal .lt x y) = true ↔ Scalar.compare x y = some .lt := by
  simp only [cmpVal]
  cases hc : Scalar.compare x y with
  | none => simp [isTrue, truthOf]
  | some o => cases o <;> simp [isTrue, truthOf, Scalar.truth_ofBool]

private theorem isTrue_cmpVal_le {x y : α} :
    isTrue (cmpVal .le x y) = true ↔ (Scalar.compare x y = some .lt ∨ Scalar.compare x y = some .eq) := by
  simp only [cmpVal]
  cases hc : Scalar.compare x y with
  | none => simp [isTrue, truthOf]
  | some o => cases o <;> simp [isTrue, truthOf, Scalar.truth_ofBool]

private theorem isTrue_cmpVal_eq {x y : α} :
    isTrue (cmpVal .eq x y) = true ↔ x = y := by
  simp only [cmpVal]
  by_cases h : x = y <;> simp [h, isTrue, truthOf, Scalar.truth_ofBool]

private theorem isTrue_cmpVal_ne {x y : α} :
    isTrue (cmpVal .ne x y) = true ↔ x ≠ y := by
  simp only [cmpVal]
  by_cases h : x = y <;> simp [h, isTrue, truthOf, Scalar.truth_ofBool]

private theorem compare_int_gt {i j : Int} (h : i > j) : compare i j = .gt := by
  simp only [compare, compareOfLessAndEq]
  have h1 : ¬(i < j) := by omega
  have h2 : ¬(i = j) := by omega
  simp [h1, h2]

private theorem compare_int_ge {i j : Int} (h : i ≥ j) :
    compare i j = .gt ∨ compare i j = .eq := by
  simp only [compare, compareOfLessAndEq]
  have h1 : ¬(i < j) := by omega
  by_cases h2 : i = j <;> simp [h1, h2]

private theorem compare_int_lt {i j : Int} (h : i < j) : compare i j = .lt := by
  simp only [compare, compareOfLessAndEq, h, ↓reduceIte]

private theorem compare_int_le {i j : Int} (h : i ≤ j) :
    compare i j = .lt ∨ compare i j = .eq := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : i < j
  · simp [h1]
  · have h2 : i = j := by omega
    simp [h1, h2]

private theorem ne_of_compare_int_gt (hlaws : RangeOrderLaws α) {x y : α} {c : Int}
    (hy : Scalar.ofLit (.int c) = some y) (h : Scalar.compare x y = some .gt) : x ≠ y := by
  intro heq; subst heq
  have hrr := hlaws.compare_int c c x x hy hy
  rw [h] at hrr
  simp [compare, compareOfLessAndEq] at hrr

private theorem ne_of_compare_int_lt (hlaws : RangeOrderLaws α) {x y : α} {c : Int}
    (hy : Scalar.ofLit (.int c) = some y) (h : Scalar.compare x y = some .lt) : x ≠ y := by
  intro heq; subst heq
  have hrr := hlaws.compare_int c c x x hy hy
  rw [h] at hrr
  simp [compare, compareOfLessAndEq] at hrr

private theorem intRangeSubsumes_sound (hlaws : RangeOrderLaws α)
    {vx : Option α} {op1 op2 : CmpOp} {c1 c2 : Int}
    (hsub : intRangeSubsumes op1 c1 op2 c2 = true)
    (h1 : isTrue (cmpCell op1 vx (Scalar.ofLit (.int c1))) = true) :
    isTrue (cmpCell op2 vx (Scalar.ofLit (.int c2))) = true := by
  have hc1Some := Scalar.ofLit_int_isSome (α := α) c1
  have hc2Some := Scalar.ofLit_int_isSome (α := α) c2
  cases hvx : vx with
  | none => rw [hvx] at h1; simp [cmpCell, isTrue, truthOf] at h1
  | some x =>
    cases hvc1 : Scalar.ofLit (α := α) (.int c1) with
    | none => rw [hvc1] at hc1Some; cases hc1Some
    | some y1 =>
      cases hvc2 : Scalar.ofLit (α := α) (.int c2) with
      | none => rw [hvc2] at hc2Some; cases hc2Some
      | some y2 =>
        rw [hvx, hvc1] at h1
        simp only [cmpCell] at h1 ⊢
        have hcmp12 := hlaws.compare_int c1 c2 y1 y2 hvc1 hvc2
        cases op1 <;> cases op2 <;> simp only [intRangeSubsumes, decide_eq_true_eq] at hsub <;>
          try exact absurd hsub Bool.false_ne_true
        · -- eq, eq
          subst hsub; rw [hvc1] at hvc2; cases hvc2; exact h1
        · -- eq, ne
          rw [isTrue_cmpVal_eq] at h1; subst h1
          rw [isTrue_cmpVal_ne]; intro heq; subst heq
          exact hsub (Scalar.ofLit_int_inj _ _ _ hvc1 hvc2)
        · -- eq, lt
          rw [isTrue_cmpVal_eq] at h1; subst h1
          rw [isTrue_cmpVal_lt, hcmp12, compare_int_lt hsub]
        · -- eq, le
          rw [isTrue_cmpVal_eq] at h1; subst h1
          rw [isTrue_cmpVal_le, hcmp12]
          rcases compare_int_le hsub with h | h <;> simp [h]
        · -- eq, gt
          rw [isTrue_cmpVal_eq] at h1; subst h1
          rw [isTrue_cmpVal_gt, hcmp12, compare_int_gt hsub]
        · -- eq, ge
          rw [isTrue_cmpVal_eq] at h1; subst h1
          rw [isTrue_cmpVal_ge, hcmp12]
          rcases compare_int_ge hsub with h | h <;> simp [h]
        · -- ne, ne
          subst hsub; rw [hvc1] at hvc2; cases hvc2; exact h1
        · -- lt, ne
          rw [isTrue_cmpVal_lt] at h1
          have hlt := hlaws.compare_lt_of_lt_le x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_le hsub with h | h <;> simp [h])
          exact isTrue_cmpVal_ne.mpr (ne_of_compare_int_lt hlaws hvc2 hlt)
        · -- lt, lt
          rw [isTrue_cmpVal_lt] at h1 ⊢
          exact hlaws.compare_lt_of_lt_le x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_le hsub with h | h <;> simp [h])
        · -- lt, le
          rw [isTrue_cmpVal_lt] at h1; rw [isTrue_cmpVal_le]
          exact Or.inl (hlaws.compare_lt_of_lt_le x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_le hsub with h | h <;> simp [h]))
        · -- le, ne
          rw [isTrue_cmpVal_le] at h1
          have hlt := hlaws.compare_lt_of_le_lt x y1 y2 h1 (by rw [hcmp12, compare_int_lt hsub])
          exact isTrue_cmpVal_ne.mpr (ne_of_compare_int_lt hlaws hvc2 hlt)
        · -- le, lt
          rw [isTrue_cmpVal_le] at h1; rw [isTrue_cmpVal_lt]
          exact hlaws.compare_lt_of_le_lt x y1 y2 h1 (by rw [hcmp12, compare_int_lt hsub])
        · -- le, le
          rw [isTrue_cmpVal_le] at h1 ⊢
          exact hlaws.compare_le_of_le_le x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_le hsub with h | h <;> simp [h])
        · -- gt, ne
          rw [isTrue_cmpVal_gt] at h1
          have hgt := hlaws.compare_gt_of_gt_ge x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_ge hsub with h | h <;> simp [h])
          exact isTrue_cmpVal_ne.mpr (ne_of_compare_int_gt hlaws hvc2 hgt)
        · -- gt, gt
          rw [isTrue_cmpVal_gt] at h1 ⊢
          exact hlaws.compare_gt_of_gt_ge x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_ge hsub with h | h <;> simp [h])
        · -- gt, ge
          rw [isTrue_cmpVal_gt] at h1; rw [isTrue_cmpVal_ge]
          exact Or.inl (hlaws.compare_gt_of_gt_ge x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_ge hsub with h | h <;> simp [h]))
        · -- ge, ne
          rw [isTrue_cmpVal_ge] at h1
          have hgt := hlaws.compare_gt_of_ge_gt x y1 y2 h1 (by rw [hcmp12, compare_int_gt hsub])
          exact isTrue_cmpVal_ne.mpr (ne_of_compare_int_gt hlaws hvc2 hgt)
        · -- ge, gt
          rw [isTrue_cmpVal_ge] at h1; rw [isTrue_cmpVal_gt]
          exact hlaws.compare_gt_of_ge_gt x y1 y2 h1 (by rw [hcmp12, compare_int_gt hsub])
        · -- ge, ge
          rw [isTrue_cmpVal_ge] at h1 ⊢
          exact hlaws.compare_ge_of_ge_ge x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_ge hsub with h | h <;> simp [h])

private theorem intRangeContradicts_sound (hlaws : RangeOrderLaws α)
    {vx : Option α} {op1 op2 : CmpOp} {c1 c2 : Int}
    (hcon : intRangeContradicts op1 c1 op2 c2 = true)
    (h1 : isTrue (cmpCell op1 vx (Scalar.ofLit (.int c1))) = true)
    (h2 : isTrue (cmpCell op2 vx (Scalar.ofLit (.int c2))) = true) : False := by
  have hc1Some := Scalar.ofLit_int_isSome (α := α) c1
  have hc2Some := Scalar.ofLit_int_isSome (α := α) c2
  cases hvx : vx with
  | none => rw [hvx] at h1; simp [cmpCell, isTrue, truthOf] at h1
  | some x =>
    cases hvc1 : Scalar.ofLit (α := α) (.int c1) with
    | none => rw [hvc1] at hc1Some; cases hc1Some
    | some y1 =>
      cases hvc2 : Scalar.ofLit (α := α) (.int c2) with
      | none => rw [hvc2] at hc2Some; cases hc2Some
      | some y2 =>
        rw [hvx, hvc1] at h1; rw [hvx, hvc2] at h2
        simp only [cmpCell] at h1 h2
        have hcmp12 := hlaws.compare_int c1 c2 y1 y2 hvc1 hvc2
        cases op1 <;> cases op2 <;> simp only [intRangeContradicts, decide_eq_true_eq] at hcon <;>
          try exact absurd hcon Bool.false_ne_true
        · -- eq, eq
          rw [isTrue_cmpVal_eq] at h1 h2; subst h1; subst h2
          exact hcon (Scalar.ofLit_int_inj _ _ _ hvc1 hvc2)
        · -- eq, ne
          subst hcon; rw [hvc1] at hvc2; cases hvc2
          rw [isTrue_cmpVal_eq] at h1; rw [isTrue_cmpVal_ne] at h2; exact h2 h1
        · -- eq, lt
          rw [isTrue_cmpVal_eq] at h1; subst h1; rw [isTrue_cmpVal_lt] at h2
          rw [hcmp12] at h2
          rcases compare_int_ge hcon with h | h <;> rw [h] at h2 <;> cases h2
        · -- eq, le
          rw [isTrue_cmpVal_eq] at h1; subst h1; rw [isTrue_cmpVal_le] at h2
          rw [hcmp12, compare_int_gt hcon] at h2; rcases h2 with h | h <;> cases h
        · -- eq, gt
          rw [isTrue_cmpVal_eq] at h1; subst h1; rw [isTrue_cmpVal_gt] at h2
          rw [hcmp12] at h2
          rcases compare_int_le hcon with h | h <;> rw [h] at h2 <;> cases h2
        · -- eq, ge
          rw [isTrue_cmpVal_eq] at h1; subst h1; rw [isTrue_cmpVal_ge] at h2
          rw [hcmp12, compare_int_lt hcon] at h2; rcases h2 with h | h <;> cases h
        · -- ne, eq
          subst hcon; rw [hvc1] at hvc2; cases hvc2
          rw [isTrue_cmpVal_ne] at h1; rw [isTrue_cmpVal_eq] at h2; exact h1 h2
        · -- lt, eq
          rw [isTrue_cmpVal_lt] at h1; rw [isTrue_cmpVal_eq] at h2; subst h2
          have hlt := hlaws.compare_lt_of_lt_le x y1 x h1 (by rw [hcmp12]; rcases compare_int_le hcon with h | h <;> simp [h])
          exact ne_of_compare_int_lt hlaws hvc2 hlt rfl
        · -- lt, gt
          rw [isTrue_cmpVal_lt] at h1; rw [isTrue_cmpVal_gt] at h2
          have hlt := hlaws.compare_lt_of_lt_le x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_le hcon with h | h <;> simp [h])
          rw [hlt] at h2; cases h2
        · -- lt, ge
          rw [isTrue_cmpVal_lt] at h1; rw [isTrue_cmpVal_ge] at h2
          have hlt := hlaws.compare_lt_of_lt_le x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_le hcon with h | h <;> simp [h])
          rw [hlt] at h2; rcases h2 with h | h <;> cases h
        · -- le, eq
          rw [isTrue_cmpVal_le] at h1; rw [isTrue_cmpVal_eq] at h2; subst h2
          have hlt := hlaws.compare_lt_of_le_lt x y1 x h1 (by rw [hcmp12, compare_int_lt hcon])
          exact ne_of_compare_int_lt hlaws hvc2 hlt rfl
        · -- le, gt
          rw [isTrue_cmpVal_le] at h1; rw [isTrue_cmpVal_gt] at h2
          have hle := hlaws.compare_le_of_le_le x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_le hcon with h | h <;> simp [h])
          rcases hle with h | h <;> rw [h] at h2 <;> cases h2
        · -- le, ge
          rw [isTrue_cmpVal_le] at h1; rw [isTrue_cmpVal_ge] at h2
          have hlt := hlaws.compare_lt_of_le_lt x y1 y2 h1 (by rw [hcmp12, compare_int_lt hcon])
          rw [hlt] at h2; rcases h2 with h | h <;> cases h
        · -- gt, eq
          rw [isTrue_cmpVal_gt] at h1; rw [isTrue_cmpVal_eq] at h2; subst h2
          have hgt := hlaws.compare_gt_of_gt_ge x y1 x h1 (by rw [hcmp12]; rcases compare_int_ge hcon with h | h <;> simp [h])
          exact ne_of_compare_int_gt hlaws hvc2 hgt rfl
        · -- gt, lt
          rw [isTrue_cmpVal_gt] at h1; rw [isTrue_cmpVal_lt] at h2
          have hgt := hlaws.compare_gt_of_gt_ge x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_ge hcon with h | h <;> simp [h])
          rw [hgt] at h2; cases h2
        · -- gt, le
          rw [isTrue_cmpVal_gt] at h1; rw [isTrue_cmpVal_le] at h2
          have hgt := hlaws.compare_gt_of_gt_ge x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_ge hcon with h | h <;> simp [h])
          rw [hgt] at h2; rcases h2 with h | h <;> cases h
        · -- ge, eq
          rw [isTrue_cmpVal_ge] at h1; rw [isTrue_cmpVal_eq] at h2; subst h2
          have hgt := hlaws.compare_gt_of_ge_gt x y1 x h1 (by rw [hcmp12, compare_int_gt hcon])
          exact ne_of_compare_int_gt hlaws hvc2 hgt rfl
        · -- ge, lt
          rw [isTrue_cmpVal_ge] at h1; rw [isTrue_cmpVal_lt] at h2
          have hge := hlaws.compare_ge_of_ge_ge x y1 y2 h1 (by rw [hcmp12]; rcases compare_int_ge hcon with h | h <;> simp [h])
          rcases hge with h | h <;> rw [h] at h2 <;> cases h2
        · -- ge, le
          rw [isTrue_cmpVal_ge] at h1; rw [isTrue_cmpVal_le] at h2
          have hgt := hlaws.compare_gt_of_ge_gt x y1 y2 h1 (by rw [hcmp12, compare_int_gt hcon])
          rw [hgt] at h2; rcases h2 with h | h <;> cases h

private theorem checkSubsumes_sound (hlaws : RangeOrderLaws α) (db : Tables α) (S : Stack α)
    {s w : Expr} (h : checkSubsumes s w = true)
    (hs : isTrue (evalExpr db S [] s) = true) :
    isTrue (evalExpr db S [] w) = true := by
  unfold checkSubsumes at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact subsumes_sound db S h1 hs
  · split at h2
    · rename_i x1 op1 c1 x2 op2 c2 hs_b hw_b
      simp only [Bool.and_eq_true] at h2
      obtain ⟨heq, hsub⟩ := h2
      have hx := exprSynEq_eq x1 x2 heq
      subst hx
      rw [asIntBound_eval db S hs_b] at hs
      rw [asIntBound_eval db S hw_b]
      exact intRangeSubsumes_sound hlaws hsub hs
    · cases h2

private theorem checkContradicts_sound (hlaws : RangeOrderLaws α) (db : Tables α) (S : Stack α)
    {s w : Expr} (h : checkContradicts s w = true)
    (hs : isTrue (evalExpr db S [] s) = true)
    (hw : isTrue (evalExpr db S [] w) = true) : False := by
  unfold checkContradicts at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact contradicts_sound db S h1 hs hw
  · split at h2
    · rename_i x1 op1 c1 x2 op2 c2 hs_b hw_b
      simp only [Bool.and_eq_true] at h2
      obtain ⟨heq, hcon⟩ := h2
      have hx := exprSynEq_eq x1 x2 heq
      subst hx
      rw [asIntBound_eval db S hs_b] at hs
      rw [asIntBound_eval db S hw_b] at hw
      exact intRangeContradicts_sound hlaws hcon hs hw
    · cases h2

private theorem lookupCol_shift (S : Stack α) (lv : Level α)
    (pos : Nat) (r : Row α) (hpos : lv[pos]? = some r) (col : String) :
    lookupCol (S ++ [lv]) S.length pos col = lookupCol [[r]] 0 0 col := by
  simp [lookupCol, hpos]

private theorem evalStrInFold_shift (db : Tables α) (S : Stack α) (lv : Level α)
    (pos : Nat) (r : Row α) (hpos : lv[pos]? = some r) (col : String) :
    ∀ (vs : List String) (acc₁ acc₂ : Expr),
      evalExpr db (S ++ [lv]) [] acc₁ = evalExpr db [[r]] [] acc₂ →
      evalExpr db (S ++ [lv]) []
        (vs.foldl (fun acc w => .or acc (.cmp .eq (.col S.length pos col) (.lit (.string w)))) acc₁) =
      evalExpr db [[r]] []
        (vs.foldl (fun acc w => .or acc (.cmp .eq (.col 0 0 col) (.lit (.string w)))) acc₂)
  | [], _, _, h => h
  | w :: ws, acc₁, acc₂, h => by
    simp only [List.foldl_cons]
    apply evalStrInFold_shift db S lv pos r hpos col ws
    simp only [evalExpr, h, lookupCol_shift S lv pos r hpos col]

private theorem evalCheckToSqlExpr_shift (db : Tables α) (S : Stack α) (lv : Level α)
    (pos : Nat) (r : Row α) (hpos : lv[pos]? = some r) (c : CheckConstraint) :
    evalExpr db (S ++ [lv]) [] (checkToSqlExpr S.length pos c) =
      evalExpr db [[r]] [] (checkToSqlExpr 0 0 c) := by
  cases c with
  | intCmp col op v =>
    simp [checkToSqlExpr, evalExpr, lookupCol_shift S lv pos r hpos col]
  | strNeq col v =>
    simp [checkToSqlExpr, evalExpr, lookupCol_shift S lv pos r hpos col]
  | strIn col vals =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      simp only [checkToSqlExpr]
      apply evalStrInFold_shift db S lv pos r hpos col vs
      simp [evalExpr, lookupCol_shift S lv pos r hpos col]

private theorem activeInnerChecks_sound (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    {pos : Nat} {c : CheckConstraint}
    (hmem : (pos, c) ∈ activeInnerChecks m tbls) :
    isTrue (evalExpr db (S ++ [lv]) [] (checkToSqlExpr S.length pos c)) = true := by
  simp only [activeInnerChecks, List.mem_flatMap] at hmem
  obtain ⟨⟨p, tname⟩, hpt, hinner⟩ := hmem
  cases hfind : m.tables.find? (·.name == tname) with
  | none => rw [hfind] at hinner; cases hinner
  | some tm =>
    rw [hfind] at hinner
    have htm_mem : tm ∈ m.tables := List.mem_of_find?_eq_some hfind
    have htm_beq : (tm.name == tname) = true := List.find?_some (p := fun (x : Table) => x.name == tname) hfind
    have htm_name : tm.name = tname := beq_iff_eq.mp htm_beq
    simp only [List.mem_filterMap] at hinner
    obtain ⟨c', hc'_mem, hc'_eq⟩ := hinner
    split at hc'_eq
    · rename_i hnnCol
      injection hc'_eq with hpair
      have hpos_eq : p = pos := congrArg Prod.fst hpair
      have hc_eq : c' = c := congrArg Prod.snd hpair
      subst hpos_eq; subst hc_eq
      obtain ⟨r, hr_db, hr_pos⟩ := htbls p tname hpt
      rw [← htm_name] at hr_db
      simp only [isNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnnCol
      obtain ⟨tm2, htm2_mem, htm2_name, colSpec, hcol_mem, hcol_name, hcol_nn⟩ := hnnCol
      rw [← htm2_name] at htm_name
      have hr_db2 : r ∈ db tm2.name := by rw [← htm_name]; exact hr_db
      have hsome : (r c'.col).isSome = true := by
        rw [← hcol_name]
        exact hnn tm2 htm2_mem r hr_db2 colSpec hcol_mem hcol_nn
      rw [evalCheckToSqlExpr_shift db S lv p r hr_pos c']
      exact hchk tm htm_mem r hr_db c' hc'_mem hsome
    · cases hc'_eq

private theorem isTrue_andCell_eq (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  simp only [isTrue, andCell, and3]
  cases ha : truthOf a with
  | none => cases hb : truthOf b with
    | none => simp [boolCell, truthOf]
    | some b2 => cases b2 <;> simp [boolCell, truthOf, Scalar.truth_ofBool]
  | some b1 => cases b1 with
    | false => cases hb : truthOf b <;> simp [boolCell, truthOf, Scalar.truth_ofBool]
    | true => cases hb : truthOf b with
      | none => simp [boolCell, truthOf]
      | some b2 => cases b2 <;> simp [boolCell, truthOf, Scalar.truth_ofBool]

private theorem isTrue_foldCheckFilterAtom (hlaws : RangeOrderLaws α) (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    (f : Expr) :
    isTrue (evalExpr db (S ++ [lv]) []
      (if (activeInnerChecks m tbls).any (fun (pos, c) => checkSubsumes (checkToSqlExpr S.length pos c) f) then
        .lit (.bool true)
       else if (activeInnerChecks m tbls).any (fun (pos, c) => checkContradicts (checkToSqlExpr S.length pos c) f) then
        .lit (.bool false)
       else f)) =
      isTrue (evalExpr db (S ++ [lv]) [] f) := by
  split
  · rename_i hsub
    simp only [List.any_eq_true] at hsub
    obtain ⟨⟨pos, c⟩, hmem, hsub_ok⟩ := hsub
    have hc_true := activeInnerChecks_sound m db hnn hchk S lv tbls htbls hmem
    have hf_true := checkSubsumes_sound hlaws db (S ++ [lv]) hsub_ok hc_true
    rw [hf_true]
    simp [evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
  · split
    · rename_i hcon
      simp only [List.any_eq_true] at hcon
      obtain ⟨⟨pos, c⟩, hmem, hcon_ok⟩ := hcon
      have hc_true := activeInnerChecks_sound m db hnn hchk S lv tbls htbls hmem
      have hf_false : isTrue (evalExpr db (S ++ [lv]) [] f) = false := by
        cases h : isTrue (evalExpr db (S ++ [lv]) [] f) with
        | false => rfl
        | true => exact absurd (checkContradicts_sound hlaws db (S ++ [lv]) hcon_ok hc_true h) False.elim
      rw [hf_false]
      simp [evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
    · rfl

private theorem isTrue_foldCheckFilter (hlaws : RangeOrderLaws α) (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ f : Expr,
      isTrue (evalExpr db (S ++ [lv]) [] (foldCheckFilter (activeInnerChecks m tbls) S.length f)) =
        isTrue (evalExpr db (S ++ [lv]) [] f)
  | .and a b => by
    simp only [foldCheckFilter, evalExpr, isTrue_andCell_eq,
      isTrue_foldCheckFilter hlaws m db hnn hchk S lv tbls htbls a,
      isTrue_foldCheckFilter hlaws m db hnn hchk S lv tbls htbls b]
  | f@(.col ..) | f@(.lit _) | f@(.cmp ..) | f@(.arith ..) | f@(.or ..) | f@(.not _)
  | f@(.isNull _) | f@(.isNotNull _) | f@(.caseWhen ..) | f@(.size _) | f@(.abs _)
  | f@(.strPred ..) | f@(.fn ..) | f@.countStar | f@(.agg ..) | f@(.exists _)
  | f@(.sub _) | f@(.array _) => by
    simp only [foldCheckFilter]
    exact isTrue_foldCheckFilterAtom hlaws m db hnn hchk S lv tbls htbls _

private theorem holdsAll_map_foldCheck (hlaws : RangeOrderLaws α) (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ fs : List Expr,
      holdsAll db (S ++ [lv]) (fs.map (foldCheckFilter (activeInnerChecks m tbls) S.length)) =
        holdsAll db (S ++ [lv]) fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll,
      isTrue_foldCheckFilter hlaws m db hnn hchk S lv tbls htbls f,
      holdsAll_map_foldCheck hlaws m db hnn hchk S lv tbls htbls rest]

theorem checkConstraintFoldSelect_sound (hlaws : RangeOrderLaws α) (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (checkConstraintFoldSelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [checkConstraintFoldSelect]
    split
    · rfl
    · have htbls : ∀ lv ∈ evalFroms db S froms [[]],
          ∀ p t, (p, t) ∈ innerTablePositions froms 0 → ∃ r ∈ db t, lv[p]? = some r := by
        intro lv hlv p t hmem
        exact evalFroms_innerTablePositions db S froms 0 [] [[]]
          (by intro lv0 h0; simp at h0; subst h0; exact ⟨rfl, fun _ _ h => by cases h⟩)
          lv hlv p t hmem
      have hfilt : (evalFroms db S froms [[]]).filter
            (fun lv => holdsAll db (S ++ [lv]) (filter.map (foldCheckFilter (activeInnerChecks m (innerTablePositions froms 0)) S.length))) =
          (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
        apply List.filter_congr
        intro lv hlv
        exact holdsAll_map_foldCheck hlaws m db hnn hchk S lv (innerTablePositions froms 0) (htbls lv hlv) filter
      cases grp with
      | none =>
        unfold evalSelect
        dsimp only
        rw [hfilt]
      | some ks =>
        unfold evalSelect
        dsimp only
        rw [hfilt]

/-- **`checkConstraintFold_sound`**: schema-aware `CHECK` constraint & range folding
preserves `evalQuery db` (exact rows, multiplicities, and order) on every database
satisfying `RangeOrderLaws α`, `NotNullDb m db`, and `CheckDb m db`. -/
theorem checkConstraintFold_sound (hlaws : RangeOrderLaws α) (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db) (q : Query) :
    evalQuery db (checkConstraintFold m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (checkConstraintFoldSelect_sound hlaws m db hnn hchk) [] q

end Soundness
end CypherLean.Sql
