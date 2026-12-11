import CypherLean.Optimize.NotNullFold
import CypherLean.Optimize.BoolNullSimplify
import CypherLean.Sql.Traverse

/-!
# PostgreSQL 19 Expression Simplification Rules

Four formally verified, semantics-preserving SQL IR optimization passes corresponding to
PostgreSQL 19 planner expression simplifications:

1. **`isBoolSimplify` (`expr.is-bool-simplify`)**:
   - Simplifies `x = TRUE` / `TRUE = x` → `x` whenever `x` is syntactically boolean-valued,
   - Simplifies `IS UNKNOWN` (`__pg_is_unknown`) → `IS NULL` and
     `IS NOT UNKNOWN` (`__pg_is_not_unknown`) → `IS NOT NULL`,
   - Under `NotNullDb m db`, simplifies `col IS [NOT] TRUE / FALSE` on guaranteed `NOT NULL`
     inner base columns to `col = TRUE`, `col = FALSE`, `NOT (col = TRUE)`, `NOT (col = FALSE)`.

2. **`orToSaop` (`expr.or-to-saop`)**:
   - Collects disjunctive equality chains on the same expression (`x = c₁ OR x = c₂ OR ...`,
     with ≥ 2 distinct literal arms) and rewrites them into canonical `= ANY(ARRAY[...])`
     (`__pg_any_=`) form.
   - Proves exact `evalOrEqChain` / `evalSaopAny` equivalence and full query soundness
     (`orToSaop_sound`) under `InListFnLaws α`.

3. **`inValuesToAny` (`expr.in-values-to-any`)**:
   - Rewrites `EXISTS (SELECT ... FROM (VALUES (c₁), (c₂), ...) WHERE x = v)` in `WHERE`
     clauses into `= ANY(ARRAY[c₁, c₂, ...])` (or `x = c₁` / `FALSE` for 1 / 0 values).
   - Proves exact `evalInValues` / `evalAnyArray` equivalence and full query soundness
     (`inValuesToAny_sound`) under `InListFnLaws α`.

4. **`coalesceTruncate` (`expr.coalesce-nonnull`)**:
   - Truncates lowered `COALESCE` expressions `CASE WHEN e₁ IS NOT NULL THEN e₁ ... ELSE d END`
     at the first arm whose condition tests a guaranteed `NOT NULL` inner base column (under
     `NotNullDb m db`), dropping all subsequent arms and `d`.
   - Simplifies `ROW(c₁, ..., cₖ) IS NOT NULL → TRUE` when all components are guaranteed
     `NOT NULL`, and `ROW(c₁, ..., cₖ) IS NULL → FALSE` when any component is guaranteed
     `NOT NULL`.

Combined entry point: `exprPg19Passes`, with `exprPg19Passes_sound` and
`exprPg19Passes_outputNames`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared Helpers -/

section SharedHelpers
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem pg19_ofBool_inj {a b : Bool}
    (h : Scalar.ofBool (α := α) a = Scalar.ofBool b) : a = b := by
  have h' := congrArg Scalar.truth h
  simp only [Scalar.truth_ofBool, Option.some.injEq] at h'
  exact h'

private theorem pg19_ofBool_false_ne_true :
    Scalar.ofBool (α := α) false ≠ Scalar.ofBool true := by
  intro h
  have := pg19_ofBool_inj h
  cases this

private theorem pg19_truthOf_ofBool (b : Bool) :
    truthOf (some (Scalar.ofBool (α := α) b)) = some b := by
  simp [truthOf, Scalar.truth_ofBool]

private theorem pg19_isTrue_ofBool (b : Bool) :
    isTrue (some (Scalar.ofBool (α := α) b)) = b := by
  simp [isTrue, pg19_truthOf_ofBool]

private theorem pg19_truthOf_boolCell (b : Option Bool) :
    truthOf (boolCell (α := α) b) = b := by
  cases b <;> simp [boolCell, truthOf, Scalar.truth_ofBool]

private theorem pg19_boolCell_truthOf_of_isBool {x : Option α}
    (h : x = none ∨ ∃ b, x = some (Scalar.ofBool b)) :
    boolCell (truthOf x) = x := by
  rcases h with rfl | ⟨b, rfl⟩
  · rfl
  · simp [boolCell, truthOf, Scalar.truth_ofBool]

private theorem pg19_cmpCell_eq_isBool (a b : Option α) :
    cmpCell .eq a b = none ∨ ∃ v, cmpCell .eq a b = some (Scalar.ofBool v) := by
  cases a <;> cases b
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

private theorem pg19_cmpCell_eq_true_of_isBool {x : Option α}
    (hx : x = none ∨ ∃ b, x = some (Scalar.ofBool b)) :
    cmpCell .eq x (some (Scalar.ofBool true)) = x := by
  rcases hx with rfl | ⟨b, rfl⟩
  · rfl
  · cases b with
    | true => simp [cmpCell, cmpVal]
    | false =>
      have hne : Scalar.ofBool (α := α) false ≠ Scalar.ofBool true := pg19_ofBool_false_ne_true
      simp [cmpCell, cmpVal, hne]

private theorem pg19_isEmpty_map {β γ : Type} (f : β → γ) (xs : List β) :
    (xs.map f).isEmpty = xs.isEmpty := by
  cases xs <;> rfl

private theorem pg19_evalValues_eq_map (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp xs = xs.map (evalExpr db S grp)
  | [] => rfl
  | _ :: rest => by simp [evalValues, pg19_evalValues_eq_map db S grp rest]

private theorem pg19_isInnerNotNullCol_evalCol {m : Mapping} {db : Tables α}
    (hnn : NotNullDb m db) (S : Stack α) {lv : Level α} (ext : Stack α)
    {grp : List (Level α)} {tbls : List (Nat × String)}
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    {p : Nat} {c : String}
    (hcol : isInnerNotNullCol m tbls p c = true) :
    (evalExpr db (S ++ lv :: ext) grp (.col S.length p c)).isSome = true := by
  simp only [isInnerNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcol
  obtain ⟨⟨p', tname⟩, hmem, rfl, hnotNull⟩ := hcol
  simp only [isNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hnotNull
  obtain ⟨tm, htm, rfl, cm, hcm, rfl, hnull⟩ := hnotNull
  obtain ⟨r, hr, hget⟩ := htbls p' tm.name hmem
  have hsome := hnn tm htm r hr cm hcm hnull
  simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.bind_some, hget]
  exact hsome

private theorem pg19_innerTablePositions_sound (db : Tables α) (S : Stack α) (froms : List From) :
    ∀ lv ∈ evalFroms db S froms [[]],
      ∀ p t, (p, t) ∈ innerTablePositions froms 0 → ∃ r ∈ db t, lv[p]? = some r := by
  intro lv hlv p t hmem
  exact evalFroms_innerTablePositions db S froms 0 [] [[]]
    (by intro lv0 h0; simp at h0; subst h0; exact ⟨rfl, fun _ _ h => by cases h⟩)
    lv hlv p t hmem

end SharedHelpers

/-! ## Pass 1: Boolean Test & `= TRUE` Simplification (`expr.is-bool-simplify`) -/

/-- Semantics of PostgreSQL `IS [NOT] TRUE / FALSE / UNKNOWN` scalar test functions. -/
structure PgBoolTestLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  isUnknown : ∀ x : Option α,
    Scalar.evalFn "__pg_is_unknown" [x] = some (Scalar.ofBool x.isNone)
  isNotUnknown : ∀ x : Option α,
    Scalar.evalFn "__pg_is_not_unknown" [x] = some (Scalar.ofBool x.isSome)
  isTrue_some : ∀ v : α,
    Scalar.evalFn "__pg_is_true" [some v] = cmpCell .eq (some v) (some (Scalar.ofBool true))
  isFalse_some : ∀ v : α,
    Scalar.evalFn "__pg_is_false" [some v] = cmpCell .eq (some v) (some (Scalar.ofBool false))
  isNotTrue_some : ∀ v : α,
    Scalar.evalFn "__pg_is_not_true" [some v] =
      notCell (cmpCell .eq (some v) (some (Scalar.ofBool true)))
  isNotFalse_some : ∀ v : α,
    Scalar.evalFn "__pg_is_not_false" [some v] =
      notCell (cmpCell .eq (some v) (some (Scalar.ofBool false)))

/-- Conservative syntactic check that an expression evaluates to a 3-valued boolean
(`none` or `some (Scalar.ofBool b)`). -/
def isBoolExpr : Expr → Bool
  | .lit (.bool _) => true
  | .cmp _ _ _ => true
  | .and _ _ | .or _ _ | .not _ => true
  | .isNull _ | .isNotNull _ => true
  | .strPred _ _ _ => true
  | .exists _ => true
  | _ => false

/-- Local rewrite step for `a = b` (`x = TRUE → x` and `TRUE = x → x` when `x` is boolean). -/
def isBoolSimplifyCmpStep (op : CmpOp) (a b : Expr) : Expr :=
  match op, a, b with
  | .eq, x, .lit (.bool true) => if isBoolExpr x then x else .cmp .eq x (.lit (.bool true))
  | .eq, .lit (.bool true), x => if isBoolExpr x then x else .cmp .eq (.lit (.bool true)) x
  | _, _, _ => .cmp op a b

/-- Local rewrite step for `__pg_is_[not_]{unknown,true,false}` function calls. -/
def isBoolSimplifyFnStep (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat)
    (name : String) (args : List Expr) : Expr :=
  match name, args with
  | "__pg_is_unknown", [x] => .isNull x
  | "__pg_is_not_unknown", [x] => .isNotNull x
  | "__pg_is_true", [.col l p c] =>
    if l == lvl && isInnerNotNullCol m tbls p c then .cmp .eq (.col l p c) (.lit (.bool true))
    else .fn name [.col l p c]
  | "__pg_is_false", [.col l p c] =>
    if l == lvl && isInnerNotNullCol m tbls p c then .cmp .eq (.col l p c) (.lit (.bool false))
    else .fn name [.col l p c]
  | "__pg_is_not_true", [.col l p c] =>
    if l == lvl && isInnerNotNullCol m tbls p c then
      .not (.cmp .eq (.col l p c) (.lit (.bool true)))
    else .fn name [.col l p c]
  | "__pg_is_not_false", [.col l p c] =>
    if l == lvl && isInnerNotNullCol m tbls p c then
      .not (.cmp .eq (.col l p c) (.lit (.bool false)))
    else .fn name [.col l p c]
  | _, _ => .fn name args

mutual
/-- Simplify `x = TRUE` / `TRUE = x` (for boolean `x`), `IS [NOT] UNKNOWN`, and
(under `NotNullDb`) `IS [NOT] TRUE / FALSE` on guaranteed `NOT NULL` inner columns. -/
def isBoolSimplifyExpr (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) : Expr → Expr
  | .cmp op a b =>
    isBoolSimplifyCmpStep op (isBoolSimplifyExpr m tbls lvl a) (isBoolSimplifyExpr m tbls lvl b)
  | .fn name args =>
    isBoolSimplifyFnStep m tbls lvl name (isBoolSimplifyExprs m tbls lvl args)
  | .arith op a b => .arith op (isBoolSimplifyExpr m tbls lvl a) (isBoolSimplifyExpr m tbls lvl b)
  | .and a b => .and (isBoolSimplifyExpr m tbls lvl a) (isBoolSimplifyExpr m tbls lvl b)
  | .or a b => .or (isBoolSimplifyExpr m tbls lvl a) (isBoolSimplifyExpr m tbls lvl b)
  | .not a => .not (isBoolSimplifyExpr m tbls lvl a)
  | .isNull a => .isNull (isBoolSimplifyExpr m tbls lvl a)
  | .isNotNull a => .isNotNull (isBoolSimplifyExpr m tbls lvl a)
  | .caseWhen arms d =>
    .caseWhen (isBoolSimplifyArms m tbls lvl arms) (isBoolSimplifyExpr m tbls lvl d)
  | .size a => .size (isBoolSimplifyExpr m tbls lvl a)
  | .abs a => .abs (isBoolSimplifyExpr m tbls lvl a)
  | .strPred op a b =>
    .strPred op (isBoolSimplifyExpr m tbls lvl a) (isBoolSimplifyExpr m tbls lvl b)
  | .array xs => .array (isBoolSimplifyExprs m tbls lvl xs)
  | e@(.col ..) | e@(.lit _) | e@.countStar | e@(.agg ..) | e@(.exists _) | e@(.sub _) => e

def isBoolSimplifyExprs (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    List Expr → List Expr
  | [] => []
  | e :: rest => isBoolSimplifyExpr m tbls lvl e :: isBoolSimplifyExprs m tbls lvl rest

def isBoolSimplifyArms (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (isBoolSimplifyExpr m tbls lvl c, isBoolSimplifyExpr m tbls lvl v) ::
      isBoolSimplifyArms m tbls lvl rest
end

/-- Apply `expr.is-bool-simplify` to one `Select`. -/
def isBoolSimplifySelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let tbls := innerTablePositions froms 0
    let filter' := filter.map (isBoolSimplifyExpr m tbls lvl)
    let items' := match grp with
      | none => items.map fun (e, n) => (isBoolSimplifyExpr m tbls lvl e, n)
      | some _ => items.map fun (e, n) => (isBoolSimplifyExpr m [] lvl e, n)
    .mk d items' froms filter' grp ord off lim
  | q@(.unionAll ..) => q

/-- **`isBoolSimplify`** (`expr.is-bool-simplify`): bottom-up boolean-test and `= TRUE`
simplification across a query. -/
def isBoolSimplify (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (isBoolSimplifySelect m) 0

theorem isBoolSimplifySelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (isBoolSimplifySelect m lvl q).outputNames = q.outputNames
  | .mk _ items _ _ grp _ _ _ => by
    cases grp <;> simp [isBoolSimplifySelect, Select.outputNames, List.map_map, Function.comp_def]
  | .unionAll .. => rfl

theorem isBoolSimplify_outputNames (m : Mapping) (q : Query) :
    (isBoolSimplify m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (isBoolSimplifySelect_outputNames m) 0 q

section IsBoolSimplifySound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalExpr_isBoolExpr (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ {e : Expr}, isBoolExpr e = true →
      evalExpr db S grp e = none ∨ ∃ b, evalExpr db S grp e = some (Scalar.ofBool b)
  | .lit (.bool b), _ => Or.inr ⟨b, by simp [evalExpr, Scalar.ofLit_bool]⟩
  | .cmp op a b, _ => by
    simp only [evalExpr]
    cases evalExpr db S grp a with
    | none => exact Or.inl rfl
    | some x =>
      cases evalExpr db S grp b with
      | none => exact Or.inl rfl
      | some y =>
        cases op with
        | eq => exact Or.inr ⟨_, rfl⟩
        | ne => exact Or.inr ⟨_, rfl⟩
        | lt =>
          simp only [cmpCell, cmpVal]
          cases Scalar.compare x y with
          | none => exact Or.inl rfl
          | some _ => exact Or.inr ⟨_, rfl⟩
        | le =>
          simp only [cmpCell, cmpVal]
          cases Scalar.compare x y with
          | none => exact Or.inl rfl
          | some _ => exact Or.inr ⟨_, rfl⟩
        | gt =>
          simp only [cmpCell, cmpVal]
          cases Scalar.compare x y with
          | none => exact Or.inl rfl
          | some _ => exact Or.inr ⟨_, rfl⟩
        | ge =>
          simp only [cmpCell, cmpVal]
          cases Scalar.compare x y with
          | none => exact Or.inl rfl
          | some _ => exact Or.inr ⟨_, rfl⟩
  | .and a b, _ => by
    simp only [evalExpr, andCell]
    cases and3 (truthOf (evalExpr db S grp a)) (truthOf (evalExpr db S grp b))
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  | .or a b, _ => by
    simp only [evalExpr, orCell]
    cases or3 (truthOf (evalExpr db S grp a)) (truthOf (evalExpr db S grp b))
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  | .not a, _ => by
    simp only [evalExpr, notCell]
    cases not3 (truthOf (evalExpr db S grp a))
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩
  | .isNull _, _ => Or.inr ⟨_, rfl⟩
  | .isNotNull _, _ => Or.inr ⟨_, rfl⟩
  | .strPred op a b, _ => by
    simp only [evalExpr]
    cases evalExpr db S grp a with
    | none => exact Or.inl rfl
    | some x =>
      cases evalExpr db S grp b with
      | none => exact Or.inl rfl
      | some y =>
        cases op <;> simp only [strPredCell] <;>
          (cases Scalar.strPred _ x y with
          | none => exact Or.inl rfl
          | some b => exact Or.inr ⟨b, rfl⟩)
  | .exists _, _ => Or.inr ⟨_, rfl⟩

private theorem evalExpr_isBoolSimplifyCmpStep (db : Tables α) (S : Stack α) (grp : List (Level α))
    (op : CmpOp) (a b : Expr) :
    evalExpr db S grp (isBoolSimplifyCmpStep op a b) =
      cmpCell op (evalExpr db S grp a) (evalExpr db S grp b) := by
  unfold isBoolSimplifyCmpStep
  split
  · rename_i x
    split
    · rename_i hbool
      simp only [evalExpr, Scalar.ofLit_bool]
      exact (pg19_cmpCell_eq_true_of_isBool (evalExpr_isBoolExpr db S grp hbool)).symm
    · rfl
  · rename_i x _
    split
    · rename_i hbool
      simp only [evalExpr, Scalar.ofLit_bool]
      rw [cmpCell_eq_comm]
      exact (pg19_cmpCell_eq_true_of_isBool (evalExpr_isBoolExpr db S grp hbool)).symm
    · rfl
  · rfl

private theorem evalExpr_isBoolSimplifyFnStep (hlaws : PgBoolTestLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α))
    (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    (name : String) (args : List Expr) :
    evalExpr db (S ++ lv :: ext) grp (isBoolSimplifyFnStep m tbls S.length name args) =
      Scalar.evalFn name (evalValues db (S ++ lv :: ext) grp args) := by
  unfold isBoolSimplifyFnStep
  split
  · rename_i x
    simp only [evalExpr, evalValues, hlaws.isUnknown]
  · rename_i x
    simp only [evalExpr, evalValues, hlaws.isNotUnknown]
  · rename_i l p c
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hcol⟩ := hcond
      have hsome := pg19_isInnerNotNullCol_evalCol (grp := grp) hnn S ext htbls hcol
      cases hv : evalExpr db (S ++ lv :: ext) grp (.col S.length p c) with
      | none => rw [hv] at hsome; cases hsome
      | some v =>
        simp only [evalExpr] at hv
        simp only [evalExpr, evalValues, Scalar.ofLit_bool, hv, hlaws.isTrue_some]
    · rfl
  · rename_i l p c
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hcol⟩ := hcond
      have hsome := pg19_isInnerNotNullCol_evalCol (grp := grp) hnn S ext htbls hcol
      cases hv : evalExpr db (S ++ lv :: ext) grp (.col S.length p c) with
      | none => rw [hv] at hsome; cases hsome
      | some v =>
        simp only [evalExpr] at hv
        simp only [evalExpr, evalValues, Scalar.ofLit_bool, hv, hlaws.isFalse_some]
    · rfl
  · rename_i l p c
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hcol⟩ := hcond
      have hsome := pg19_isInnerNotNullCol_evalCol (grp := grp) hnn S ext htbls hcol
      cases hv : evalExpr db (S ++ lv :: ext) grp (.col S.length p c) with
      | none => rw [hv] at hsome; cases hsome
      | some v =>
        simp only [evalExpr] at hv
        simp only [evalExpr, evalValues, Scalar.ofLit_bool, hv, hlaws.isNotTrue_some]
    · rfl
  · rename_i l p c
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hcol⟩ := hcond
      have hsome := pg19_isInnerNotNullCol_evalCol (grp := grp) hnn S ext htbls hcol
      cases hv : evalExpr db (S ++ lv :: ext) grp (.col S.length p c) with
      | none => rw [hv] at hsome; cases hsome
      | some v =>
        simp only [evalExpr] at hv
        simp only [evalExpr, evalValues, Scalar.ofLit_bool, hv, hlaws.isNotFalse_some]
    · rfl
  · rfl

mutual
private theorem evalExpr_isBoolSimplifyExpr (hlaws : PgBoolTestLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α))
    (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ e : Expr,
      evalExpr db (S ++ lv :: ext) grp (isBoolSimplifyExpr m tbls S.length e) =
        evalExpr db (S ++ lv :: ext) grp e
  | .cmp op a b => by
    simp only [isBoolSimplifyExpr]
    rw [evalExpr_isBoolSimplifyCmpStep]
    simp only [evalExpr,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls a,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls b]
  | .fn name args => by
    simp only [isBoolSimplifyExpr]
    rw [evalExpr_isBoolSimplifyFnStep hlaws m db hnn S lv ext grp tbls htbls]
    simp only [evalExpr,
      evalValues_isBoolSimplifyExprs hlaws m db hnn S lv ext grp tbls htbls args]
  | .arith op a b => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls a,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls b]
  | .and a b => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls a,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls b]
  | .or a b => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls a,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls b]
  | .not a => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls a]
  | .isNull a => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls a]
  | .isNotNull a => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls a]
  | .caseWhen arms d => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalArms_isBoolSimplifyArms hlaws m db hnn S lv ext grp tbls htbls arms,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls d]
  | .size a => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls a]
  | .abs a => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls a]
  | .strPred op a b => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls a,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls b]
  | .array xs => by
    simp only [isBoolSimplifyExpr, evalExpr,
      evalValues_isBoolSimplifyExprs hlaws m db hnn S lv ext grp tbls htbls xs]
  | .col .. | .lit _ | .countStar | .agg .. | .exists _ | .sub _ => rfl

private theorem evalValues_isBoolSimplifyExprs (hlaws : PgBoolTestLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α))
    (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ xs : List Expr,
      evalValues db (S ++ lv :: ext) grp (isBoolSimplifyExprs m tbls S.length xs) =
        evalValues db (S ++ lv :: ext) grp xs
  | [] => rfl
  | e :: rest => by
    simp only [isBoolSimplifyExprs, evalValues,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls e,
      evalValues_isBoolSimplifyExprs hlaws m db hnn S lv ext grp tbls htbls rest]

private theorem evalArms_isBoolSimplifyArms (hlaws : PgBoolTestLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α))
    (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ arms : List (Expr × Expr),
      evalArms db (S ++ lv :: ext) grp (isBoolSimplifyArms m tbls S.length arms) =
        evalArms db (S ++ lv :: ext) grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [isBoolSimplifyArms, evalArms,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls c,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv ext grp tbls htbls v,
      evalArms_isBoolSimplifyArms hlaws m db hnn S lv ext grp tbls htbls rest]
end

private theorem holdsAll_map_isBoolSimplify (hlaws : PgBoolTestLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ fs : List Expr,
      holdsAll db (S ++ [lv]) (fs.map (isBoolSimplifyExpr m tbls S.length)) =
        holdsAll db (S ++ [lv]) fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv [] [] tbls htbls f,
      holdsAll_map_isBoolSimplify hlaws m db hnn S lv tbls htbls rest]

private theorem evalItems_map_isBoolSimplify (hlaws : PgBoolTestLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ items : List (Expr × String),
      evalItems db (S ++ [lv]) grp (items.map fun (e, n) => (isBoolSimplifyExpr m tbls S.length e, n)) =
        evalItems db (S ++ [lv]) grp items
  | [] => rfl
  | (e, n) :: rest => by
    simp only [List.map_cons, evalItems,
      evalExpr_isBoolSimplifyExpr hlaws m db hnn S lv [] grp tbls htbls e,
      evalItems_map_isBoolSimplify hlaws m db hnn S lv grp tbls htbls rest]

theorem isBoolSimplifySelect_sound (hlaws : PgBoolTestLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (isBoolSimplifySelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    have htbls := pg19_innerTablePositions_sound db S froms
    have hfilt : (evalFroms db S froms [[]]).filter
          (fun lv => holdsAll db (S ++ [lv]) (filter.map (isBoolSimplifyExpr m (innerTablePositions froms 0) S.length))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv hlv
      exact holdsAll_map_isBoolSimplify hlaws m db hnn S lv (innerTablePositions froms 0) (htbls lv hlv) filter
    cases grp with
    | none =>
      unfold isBoolSimplifySelect evalSelect
      dsimp only
      rw [hfilt]
      have hmap : (((evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter)).map
            fun lv => (lv, [lv])).map (fun p =>
              evalItems db (S ++ [p.1]) p.2 (items.map fun (e, n) => (isBoolSimplifyExpr m (innerTablePositions froms 0) S.length e, n))) =
          (((evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter)).map
            fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro lv hlv
        exact evalItems_map_isBoolSimplify hlaws m db hnn S lv [lv]
          (innerTablePositions froms 0) (htbls lv (List.mem_filter.mp hlv).1) items
      rw [hmap]
    | some ks =>
      simp only [isBoolSimplifySelect]
      apply evalSelect_mk_congr
      · exact hfilt
      · intro _; rfl
      · intro p
        exact evalItems_map_isBoolSimplify hlaws m db hnn S p.1 p.2 [] (fun _ _ h => by cases h) items

/-- **`isBoolSimplify_sound`**: `expr.is-bool-simplify` preserves `evalQuery db` under
`PgBoolTestLaws α` and `NotNullDb m db`. -/
theorem isBoolSimplify_sound (hlaws : PgBoolTestLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db) (q : Query) :
    evalQuery db (isBoolSimplify m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (isBoolSimplifySelect_sound hlaws m db hnn) [] q

end IsBoolSimplifySound

/-! ## Pass 2: `OR`-of-Equalities to ScalarArrayOp (`expr.or-to-saop`) -/

section OrToSaopSemantics
variable {α : Type} [Scalar α] [DecidableEq α]

/-- 3-valued evaluation of a non-empty disjunctive equality chain `x = c₁ OR x = c₂ OR ...`. -/
def evalOrEqChain (x : Option α) : List (Option α) → Option α
  | [] => some (Scalar.ofBool false)
  | [c] => cmpCell .eq x c
  | c :: rest => orCell (cmpCell .eq x c) (evalOrEqChain x rest)

/-- 3-valued evaluation of `x = ANY(ARRAY[c₁, c₂, ...])` (`ScalarArrayOpExpr`). -/
def evalSaopAny (x : Option α) (cs : List (Option α)) : Option α :=
  inListCell x cs

private theorem pg19_or3_false_right (a : Option Bool) : or3 a (some false) = a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

private theorem pg19_or3_false_left (a : Option Bool) : or3 (some false) a = a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

private theorem pg19_or3_assoc (a b c : Option Bool) :
    or3 (or3 a b) c = or3 a (or3 b c) := by
  cases a with
  | none =>
    cases b with
    | none => cases c with | none => rfl | some z => cases z <;> rfl
    | some y => cases y <;> cases c with | none => rfl | some z => cases z <;> rfl
  | some x =>
    cases x <;> cases b with
    | none => cases c with | none => rfl | some z => cases z <;> rfl
    | some y => cases y <;> cases c with | none => rfl | some z => cases z <;> rfl

private theorem pg19_or3_comm (a b : Option Bool) : or3 a b = or3 b a := by
  cases a with
  | none => cases b with | none => rfl | some y => cases y <;> rfl
  | some x => cases x <;> cases b with | none => rfl | some y => cases y <;> rfl

private theorem pg19_or3_idem (a : Option Bool) : or3 a a = a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

private theorem pg19_orCell_assoc (a b c : Option α) :
    orCell (orCell a b) c = orCell a (orCell b c) := by
  simp only [orCell, pg19_truthOf_boolCell, pg19_or3_assoc]

private theorem pg19_orCell_comm (a b : Option α) :
    orCell a b = orCell b a := by
  simp only [orCell, pg19_or3_comm]

private theorem pg19_orCell_false_right {a : Option α}
    (ha : a = none ∨ ∃ b, a = some (Scalar.ofBool b)) :
    orCell a (some (Scalar.ofBool false)) = a := by
  simp only [orCell, pg19_truthOf_ofBool, pg19_or3_false_right]
  exact pg19_boolCell_truthOf_of_isBool ha

private theorem pg19_orCell_false_left {a : Option α}
    (ha : a = none ∨ ∃ b, a = some (Scalar.ofBool b)) :
    orCell (some (Scalar.ofBool false)) a = a := by
  simp only [orCell, pg19_truthOf_ofBool, pg19_or3_false_left]
  exact pg19_boolCell_truthOf_of_isBool ha

private theorem pg19_inListCell_isBool (x : Option α) :
    ∀ ys : List (Option α), inListCell x ys = none ∨ ∃ b, inListCell x ys = some (Scalar.ofBool b)
  | [] => Or.inr ⟨false, rfl⟩
  | y :: ys => by
    simp only [inListCell, orCell]
    cases or3 (truthOf (cmpCell .eq x y)) (truthOf (inListCell x ys))
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl⟩

/-- Exact equivalence between `evalOrEqChain` and `evalSaopAny` (`inListCell`). -/
theorem evalOrEqChain_eq_evalSaopAny (x : Option α) :
    ∀ cs : List (Option α), evalOrEqChain x cs = evalSaopAny x cs
  | [] => rfl
  | [c] => by
    simp only [evalOrEqChain, evalSaopAny, inListCell]
    exact (pg19_orCell_false_right (pg19_cmpCell_eq_isBool x c)).symm
  | c :: c2 :: rest => by
    simp only [evalOrEqChain, evalSaopAny, inListCell]
    rw [evalOrEqChain_eq_evalSaopAny x (c2 :: rest)]
    rfl

private theorem pg19_inListCell_append (x : Option α) :
    ∀ xs ys : List (Option α),
      inListCell x (xs ++ ys) = orCell (inListCell x xs) (inListCell x ys)
  | [], ys => by
    simp only [List.nil_append, inListCell]
    exact (pg19_orCell_false_left (pg19_inListCell_isBool x ys)).symm
  | a :: xs, ys => by
    simp only [List.cons_append, inListCell, pg19_inListCell_append x xs ys, pg19_orCell_assoc]

private theorem pg19_orCell_inListCell_of_mem (x y : Option α) :
    ∀ {ys : List (Option α)}, y ∈ ys →
      orCell (cmpCell .eq x y) (inListCell x ys) = inListCell x ys
  | [], h => by cases h
  | z :: zs, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · simp only [inListCell, ← pg19_orCell_assoc]
      have hidem : orCell (cmpCell .eq x y) (cmpCell .eq x y) = cmpCell .eq x y := by
        simp only [orCell, pg19_or3_idem]
        exact pg19_boolCell_truthOf_of_isBool (pg19_cmpCell_eq_isBool x y)
      rw [hidem]
    · simp only [inListCell]
      rw [← pg19_orCell_assoc, pg19_orCell_comm (cmpCell .eq x y) (cmpCell .eq x z),
        pg19_orCell_assoc, pg19_orCell_inListCell_of_mem x y hmem]

end OrToSaopSemantics

/-- Is `e` a SQL literal expression? -/
def pg19IsLitExpr : Expr → Bool
  | .lit _ => true
  | _ => false

/-- Deduplicate expressions preserving first-occurrence order using `exprSynEq`. -/
def pg19DedupExprsAux (seen : List Expr) : List Expr → List Expr
  | [] => []
  | e :: rest =>
    if seen.any (exprSynEq e) then pg19DedupExprsAux seen rest
    else e :: pg19DedupExprsAux (e :: seen) rest

def pg19DedupExprs (xs : List Expr) : List Expr := pg19DedupExprsAux [] xs

/-- Pick the candidate common LHS expression from the leftmost equality in an `OR` chain. -/
def pg19LeftmostEqLhs : Expr → Option Expr
  | .or a _ => pg19LeftmostEqLhs a
  | .cmp .eq (.lit _) b => some b
  | .cmp .eq a _ => some a
  | _ => none

/-- If `e` is an `OR`-tree of equalities between `x` and literal constants, extract the
list of literal RHS expressions. -/
def extractLitEqOr (x : Expr) : Expr → Option (List Expr)
  | .or a b =>
    match extractLitEqOr x a, extractLitEqOr x b with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none
  | .cmp .eq a b =>
    if exprSynEq a x && pg19IsLitExpr b then some [b]
    else if exprSynEq b x && pg19IsLitExpr a then some [a]
    else none
  | _ => none

/-- Local rewrite step for `a OR b`: if it is an equality chain on one expression `x` with
≥ 2 distinct literal arms, emit `x = ANY(ARRAY[...])`. -/
def orToSaopStep (a b : Expr) : Expr :=
  let combined := Expr.or a b
  match pg19LeftmostEqLhs a with
  | some x =>
    match extractLitEqOr x combined with
    | some cs =>
      let cs' := pg19DedupExprs cs
      if cs'.length ≥ 2 then .fn "__pg_any_=" [x, .array cs']
      else combined
    | none => combined
  | none => combined

mutual
/-- Bottom-up `OR`-of-equalities to `= ANY(ARRAY[...])` rewrite on `Expr`. -/
def orToSaopExpr : Expr → Expr
  | .or a b => orToSaopStep (orToSaopExpr a) (orToSaopExpr b)
  | .cmp op a b => .cmp op (orToSaopExpr a) (orToSaopExpr b)
  | .arith op a b => .arith op (orToSaopExpr a) (orToSaopExpr b)
  | .and a b => .and (orToSaopExpr a) (orToSaopExpr b)
  | .not a => .not (orToSaopExpr a)
  | .isNull a => .isNull (orToSaopExpr a)
  | .isNotNull a => .isNotNull (orToSaopExpr a)
  | .caseWhen arms d => .caseWhen (orToSaopArms arms) (orToSaopExpr d)
  | .size a => .size (orToSaopExpr a)
  | .abs a => .abs (orToSaopExpr a)
  | .strPred op a b => .strPred op (orToSaopExpr a) (orToSaopExpr b)
  | .fn name xs => .fn name (orToSaopExprs xs)
  | .array xs => .array (orToSaopExprs xs)
  | e@(.col ..) | e@(.lit _) | e@.countStar | e@(.agg ..) | e@(.exists _) | e@(.sub _) => e

def orToSaopExprs : List Expr → List Expr
  | [] => []
  | e :: rest => orToSaopExpr e :: orToSaopExprs rest

def orToSaopArms : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (orToSaopExpr c, orToSaopExpr v) :: orToSaopArms rest
end

/-- Apply `expr.or-to-saop` to one `Select`. -/
def orToSaopSelect (_lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (items.map fun (e, n) => (orToSaopExpr e, n)) froms (filter.map orToSaopExpr)
      grp ord off lim
  | q@(.unionAll ..) => q

/-- **`orToSaop`** (`expr.or-to-saop`): rewrites disjunctive equality chains
`x = c₁ OR x = c₂ OR ...` (≥ 2 distinct literals) into `x = ANY(ARRAY[...])`. -/
def orToSaop (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) orToSaopSelect 0

theorem orToSaopSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (orToSaopSelect lvl q).outputNames = q.outputNames
  | .mk .. => by simp [orToSaopSelect, Select.outputNames, List.map_map, Function.comp_def]
  | .unionAll .. => rfl

theorem orToSaop_outputNames (q : Query) :
    (orToSaop q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ orToSaopSelect_outputNames 0 q

section OrToSaopSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem pg19_inListCell_dedupAux (db : Tables α) (S : Stack α) (grp : List (Level α))
    (vx : Option α) :
    ∀ (seen xs : List Expr),
      orCell (inListCell vx (seen.map (evalExpr db S grp)))
        (inListCell vx ((pg19DedupExprsAux seen xs).map (evalExpr db S grp))) =
      orCell (inListCell vx (seen.map (evalExpr db S grp)))
        (inListCell vx (xs.map (evalExpr db S grp)))
  | _, [] => rfl
  | seen, e :: rest => by
    simp only [pg19DedupExprsAux]
    split
    · rename_i hany
      rw [pg19_inListCell_dedupAux db S grp vx seen rest]
      simp only [List.any_eq_true] at hany
      obtain ⟨s, hs, hsyn⟩ := hany
      have heq : e = s := exprSynEq_eq e s hsyn
      subst heq
      have hmem : evalExpr db S grp e ∈ seen.map (evalExpr db S grp) :=
        List.mem_map.mpr ⟨e, hs, rfl⟩
      simp only [List.map_cons, inListCell]
      rw [← pg19_orCell_assoc,
        pg19_orCell_comm (inListCell vx (seen.map (evalExpr db S grp))) (cmpCell .eq vx (evalExpr db S grp e)),
        pg19_orCell_inListCell_of_mem vx _ hmem]
    · simp only [List.map_cons, inListCell]
      have hrec := pg19_inListCell_dedupAux db S grp vx (e :: seen) rest
      simp only [List.map_cons, inListCell] at hrec
      rw [← pg19_orCell_assoc,
        pg19_orCell_comm (inListCell vx (seen.map (evalExpr db S grp))) (cmpCell .eq vx (evalExpr db S grp e)),
        hrec,
        pg19_orCell_comm (cmpCell .eq vx (evalExpr db S grp e)) (inListCell vx (seen.map (evalExpr db S grp))),
        pg19_orCell_assoc]

private theorem pg19_inListCell_dedup (db : Tables α) (S : Stack α) (grp : List (Level α))
    (vx : Option α) (xs : List Expr) :
    inListCell vx ((pg19DedupExprs xs).map (evalExpr db S grp)) =
      inListCell vx (xs.map (evalExpr db S grp)) := by
  have h := pg19_inListCell_dedupAux db S grp vx [] xs
  simp only [List.map_nil, inListCell] at h
  rw [pg19_orCell_false_left (pg19_inListCell_isBool vx _),
    pg19_orCell_false_left (pg19_inListCell_isBool vx _)] at h
  exact h

private theorem evalExpr_extractLitEqOr (db : Tables α) (S : Stack α) (grp : List (Level α))
    (x : Expr) :
    ∀ (e : Expr) (cs : List Expr),
      extractLitEqOr x e = some cs →
      evalExpr db S grp e = inListCell (evalExpr db S grp x) (cs.map (evalExpr db S grp))
  | .or a b, cs, h => by
    simp only [extractLitEqOr] at h
    cases ha : extractLitEqOr x a with
    | none => rw [ha] at h; cases h
    | some xs =>
      cases hb : extractLitEqOr x b with
      | none => rw [ha, hb] at h; cases h
      | some ys =>
        rw [ha, hb] at h
        injection h with hcs
        subst hcs
        simp only [evalExpr, List.map_append, pg19_inListCell_append,
          evalExpr_extractLitEqOr db S grp x a xs ha,
          evalExpr_extractLitEqOr db S grp x b ys hb]
  | .cmp .eq a b, cs, h => by
    simp only [extractLitEqOr] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hax : a = x := exprSynEq_eq a x hcond.1
      subst hax
      injection h with hcs
      subst hcs
      simp only [evalExpr, List.map_cons, List.map_nil, inListCell]
      exact (pg19_orCell_false_right (pg19_cmpCell_eq_isBool _ _)).symm
    · split at h
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have hbx : b = x := exprSynEq_eq b x hcond.1
        subst hbx
        injection h with hcs
        subst hcs
        simp only [evalExpr, List.map_cons, List.map_nil, inListCell]
        rw [cmpCell_eq_comm]
        exact (pg19_orCell_false_right (pg19_cmpCell_eq_isBool _ _)).symm
      · cases h
  | .cmp .ne .., _, h | .cmp .lt .., _, h | .cmp .le .., _, h
  | .cmp .gt .., _, h | .cmp .ge .., _, h
  | .col .., _, h | .lit _, _, h | .arith .., _, h | .and .., _, h | .not _, _, h
  | .isNull _, _, h | .isNotNull _, _, h | .caseWhen .., _, h | .size _, _, h
  | .abs _, _, h | .strPred .., _, h | .fn .., _, h | .countStar, _, h
  | .agg .., _, h | .exists _, _, h | .sub _, _, h | .array _, _, h => by
    cases h

private theorem evalExpr_orToSaopStep (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (a b : Expr) :
    evalExpr db S grp (orToSaopStep a b) = orCell (evalExpr db S grp a) (evalExpr db S grp b) := by
  unfold orToSaopStep
  cases hleft : pg19LeftmostEqLhs a with
  | none => rfl
  | some x =>
    dsimp only
    cases hex : extractLitEqOr x (Expr.or a b) with
    | none => rfl
    | some cs =>
      dsimp only
      split
      · simp only [evalExpr, evalValues, pg19_evalValues_eq_map, hlaws.pgAnyEq_array]
        rw [pg19_inListCell_dedup, ← evalExpr_extractLitEqOr db S grp x (Expr.or a b) cs hex]
        rfl
      · rfl

mutual
private theorem evalExpr_orToSaopExpr (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (orToSaopExpr e) = evalExpr db S grp e
  | .or a b => by
    simp only [orToSaopExpr]
    rw [evalExpr_orToSaopStep hlaws]
    simp only [evalExpr,
      evalExpr_orToSaopExpr hlaws db S grp a,
      evalExpr_orToSaopExpr hlaws db S grp b]
  | .cmp op a b => by
    simp only [orToSaopExpr, evalExpr,
      evalExpr_orToSaopExpr hlaws db S grp a,
      evalExpr_orToSaopExpr hlaws db S grp b]
  | .arith op a b => by
    simp only [orToSaopExpr, evalExpr,
      evalExpr_orToSaopExpr hlaws db S grp a,
      evalExpr_orToSaopExpr hlaws db S grp b]
  | .and a b => by
    simp only [orToSaopExpr, evalExpr,
      evalExpr_orToSaopExpr hlaws db S grp a,
      evalExpr_orToSaopExpr hlaws db S grp b]
  | .not a => by
    simp only [orToSaopExpr, evalExpr, evalExpr_orToSaopExpr hlaws db S grp a]
  | .isNull a => by
    simp only [orToSaopExpr, evalExpr, evalExpr_orToSaopExpr hlaws db S grp a]
  | .isNotNull a => by
    simp only [orToSaopExpr, evalExpr, evalExpr_orToSaopExpr hlaws db S grp a]
  | .caseWhen arms d => by
    simp only [orToSaopExpr, evalExpr,
      evalArms_orToSaopArms hlaws db S grp arms,
      evalExpr_orToSaopExpr hlaws db S grp d]
  | .size a => by
    simp only [orToSaopExpr, evalExpr, evalExpr_orToSaopExpr hlaws db S grp a]
  | .abs a => by
    simp only [orToSaopExpr, evalExpr, evalExpr_orToSaopExpr hlaws db S grp a]
  | .strPred op a b => by
    simp only [orToSaopExpr, evalExpr,
      evalExpr_orToSaopExpr hlaws db S grp a,
      evalExpr_orToSaopExpr hlaws db S grp b]
  | .fn name xs => by
    simp only [orToSaopExpr, evalExpr, evalValues_orToSaopExprs hlaws db S grp xs]
  | .array xs => by
    simp only [orToSaopExpr, evalExpr, evalValues_orToSaopExprs hlaws db S grp xs]
  | .col .. | .lit _ | .countStar | .agg .. | .exists _ | .sub _ => rfl

private theorem evalValues_orToSaopExprs (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (orToSaopExprs xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [orToSaopExprs, evalValues,
      evalExpr_orToSaopExpr hlaws db S grp e,
      evalValues_orToSaopExprs hlaws db S grp rest]

private theorem evalArms_orToSaopArms (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), evalArms db S grp (orToSaopArms arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [orToSaopArms, evalArms,
      evalExpr_orToSaopExpr hlaws db S grp c,
      evalExpr_orToSaopExpr hlaws db S grp v,
      evalArms_orToSaopArms hlaws db S grp rest]
end

private theorem holdsAll_map_orToSaop (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (fs.map orToSaopExpr) = holdsAll db S fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll,
      evalExpr_orToSaopExpr hlaws db S [] f,
      holdsAll_map_orToSaop hlaws db S rest]

private theorem evalItems_map_orToSaop (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ items : List (Expr × String),
      evalItems db S grp (items.map fun (e, n) => (orToSaopExpr e, n)) = evalItems db S grp items
  | [] => rfl
  | (e, n) :: rest => by
    simp only [List.map_cons, evalItems,
      evalExpr_orToSaopExpr hlaws db S grp e,
      evalItems_map_orToSaop hlaws db S grp rest]

theorem orToSaopSelect_sound (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (orToSaopSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [orToSaopSelect]
    apply evalSelect_mk_congr
    · apply List.filter_congr
      intro lv _
      exact holdsAll_map_orToSaop hlaws db (S ++ [lv]) filter
    · intro _; rfl
    · intro p
      exact evalItems_map_orToSaop hlaws db (S ++ [p.1]) p.2 items

/-- **`orToSaop_sound`**: `expr.or-to-saop` preserves `evalQuery db` under `InListFnLaws α`. -/
theorem orToSaop_sound (hlaws : InListFnLaws α) (db : Tables α) (q : Query) :
    evalQuery db (orToSaop q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (orToSaopSelect_sound hlaws db) [] q

end OrToSaopSound

/-! ## Pass 3: `IN (VALUES ...)` / `EXISTS (VALUES ...)` to `= ANY(ARRAY[...])` (`expr.in-values-to-any`) -/

section InValuesSemantics
variable {α : Type} [Scalar α] [DecidableEq α]

/-- 3-valued evaluation of `x IN (VALUES (c₁), (c₂), ...)`. -/
def evalInValues (x : Option α) (vs : List (Option α)) : Option α :=
  inListCell x vs

/-- 3-valued evaluation of `x = ANY(ARRAY[c₁, c₂, ...])`. -/
def evalAnyArray (x : Option α) (vs : List (Option α)) : Option α :=
  inListCell x vs

/-- Exact equivalence between `evalInValues` and `evalAnyArray`. -/
theorem evalInValues_eq_evalAnyArray (x : Option α) (vs : List (Option α)) :
    evalInValues x vs = evalAnyArray x vs := rfl

private theorem pg19_isTrue_orCell (a b : Option α) :
    isTrue (orCell a b) = (isTrue a || isTrue b) := by
  simp only [isTrue, orCell, pg19_truthOf_boolCell]
  cases truthOf a with
  | none =>
    cases truthOf b with
    | none => rfl
    | some y => cases y <;> rfl
  | some x =>
    cases x <;> cases truthOf b with
    | none => rfl
    | some y => cases y <;> rfl

/-- In a `WHERE` filter (`isTrue`), `x = ANY(ARRAY[v₁, ..., vₙ])` holds iff
`EXISTS (SELECT 1 FROM (VALUES (v₁), ..., (vₙ)) WHERE x = v)`. -/
theorem isTrue_evalAnyArray_iff_any (x : Option α) :
    ∀ vs : List (Option α),
      isTrue (evalAnyArray x vs) = vs.any (fun v => isTrue (cmpCell .eq x v))
  | [] => by simp [evalAnyArray, inListCell, pg19_isTrue_ofBool]
  | v :: vs => by
    simp only [evalAnyArray, inListCell, pg19_isTrue_orCell, List.any_cons]
    rw [← isTrue_evalAnyArray_iff_any x vs]
    rfl

end InValuesSemantics

/-- Extract `(colName, lits)` from a lowered constant 1-column `VALUES` query
(either a single constant `SELECT c AS colName` or a `UNION ALL` tree of them). -/
def extractValuesLits : Select → Option (String × List GraphIR.Lit)
  | .mk false [(.lit c, colName)] [] [] none [] 0 none => some (colName, [c])
  | .unionAll [colName] a b =>
    match extractValuesLits a, extractValuesLits b with
    | some (_, cs1), some (_, cs2) => some (colName, cs1 ++ cs2)
    | _, _ => none
  | _ => none

/-- Build `x = ANY(ARRAY[c₁, c₂, ...])` (or `FALSE` / `x = c₁` for 0 / 1 literals). -/
def mkAnyLitExpr (x : Expr) : List GraphIR.Lit → Expr
  | [] => .lit (.bool false)
  | [lit] => .cmp .eq x (.lit lit)
  | cs => .fn "__pg_any_=" [x, .array (cs.map .lit)]

/-- Match an equality predicate `x = col(lvl + 1, 0, colName)` or its symmetric form,
where `x` only references enclosing levels `< lvl + 1`. -/
def matchValuesEqPred (lvl : Nat) (colName : String) : Expr → Option Expr
  | .cmp .eq x (.col l 0 c) =>
    if l == lvl + 1 && c == colName && x.allCols none (fun lx _ _ => lx < lvl + 1) 0 then
      some x
    else
      match x with
      | .col l' 0 c' =>
        if l' == lvl + 1 && c' == colName &&
            (Expr.col l 0 c).allCols none (fun lx _ _ => lx < lvl + 1) 0 then
          some (.col l 0 c)
        else none
      | _ => none
  | .cmp .eq (.col l 0 c) x =>
    if l == lvl + 1 && c == colName && x.allCols none (fun lx _ _ => lx < lvl + 1) 0 then
      some x
    else none
  | _ => none

/-- Rewrite one `WHERE` conjunct `EXISTS (SELECT ... FROM (VALUES ...) WHERE x = v)`
into `x = ANY(ARRAY[c₁, c₂, ...])` (or `x = c₁` / `FALSE` for 1 / 0 values). -/
def inValuesToAnyFilter (lvl : Nat) : Expr → Expr
  | e@(.exists (.mk false _ [.item (.derived valuesQ)] [pred] none [] 0 none)) =>
    match extractValuesLits valuesQ with
    | some (colName, cs) =>
      match matchValuesEqPred lvl colName pred with
      | some x => mkAnyLitExpr x cs
      | none => e
    | none => e
  | e => e

/-- Apply `expr.in-values-to-any` to one `Select`. -/
def inValuesToAnySelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter.map (inValuesToAnyFilter lvl)) grp ord off lim
  | q@(.unionAll ..) => q

/-- **`inValuesToAny`** (`expr.in-values-to-any`): rewrites constant
`EXISTS (SELECT ... FROM (VALUES ...) WHERE x = v)` filters into `= ANY(ARRAY[...])`. -/
def inValuesToAny (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) inValuesToAnySelect 0

theorem inValuesToAnySelect_outputNames (lvl : Nat) :
    ∀ q : Select, (inValuesToAnySelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem inValuesToAny_outputNames (q : Query) :
    (inValuesToAny q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ inValuesToAnySelect_outputNames 0 q

section InValuesToAnySound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalSelect_extractValuesLits (db : Tables α) (S : Stack α) :
    ∀ (q : Select) (colName : String) (cs : List GraphIR.Lit),
      extractValuesLits q = some (colName, cs) →
      evalSelect db S q = cs.map (fun c => [(colName, Scalar.ofLit c)])
  | .mk d items froms filter grp ord off lim, colName', cs, h => by
    cases d with
    | true => simp [extractValuesLits] at h
    | false =>
      cases items with
      | nil => simp [extractValuesLits] at h
      | cons it rest =>
        cases rest with
        | cons _ _ => simp [extractValuesLits] at h
        | nil =>
          obtain ⟨e, colName⟩ := it
          cases e with
          | lit c =>
            cases froms with
            | cons _ _ => simp [extractValuesLits] at h
            | nil =>
              cases filter with
              | cons _ _ => simp [extractValuesLits] at h
              | nil =>
                cases grp with
                | some _ => simp [extractValuesLits] at h
                | none =>
                  cases ord with
                  | cons _ _ => simp [extractValuesLits] at h
                  | nil =>
                    cases off with
                    | succ _ => simp [extractValuesLits] at h
                    | zero =>
                      cases lim with
                      | some _ => simp [extractValuesLits] at h
                      | none =>
                        simp only [extractValuesLits, Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        simp [evalSelect, evalFroms, holdsAll, evalItems, evalExpr, orderRows_nil, window]
          | _ => simp [extractValuesLits] at h
  | .unionAll names a b, colName', cs, h => by
    cases names with
    | nil => simp [extractValuesLits] at h
    | cons colName rest =>
      cases rest with
      | cons _ _ => simp [extractValuesLits] at h
      | nil =>
        simp only [extractValuesLits] at h
        cases ha : extractValuesLits a with
        | none => rw [ha] at h; cases h
        | some pa =>
          cases hb : extractValuesLits b with
          | none => rw [ha, hb] at h; cases h
          | some pb =>
            rw [ha, hb] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hea := evalSelect_extractValuesLits db S a pa.1 pa.2 ha
            have heb := evalSelect_extractValuesLits db S b pb.1 pb.2 hb
            simp only [evalSelect, hea, heb, List.map_map, Function.comp_def, List.map_cons,
              List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.map_append]

private theorem evalExpr_prefix_congr (db : Tables α) (T : Stack α) (lv' : Level α)
    (x : Expr) (hx : x.allCols none (fun lx _ _ => lx < T.length) 0 = true) :
    evalExpr db (T ++ [lv']) [] x = evalExpr db T [] x := by
  let R : Nat → Stack α → Stack α → Prop :=
    fun _ S1 S2 => T.length ≤ S1.length ∧ T.length ≤ S2.length ∧ ∀ l < T.length, S2[l]? = S1[l]?
  refine evalExpr_allCols_congr (stop := none) (p := fun lx _ _ => lx < T.length) (R := R)
    ?_ ?_ ?_ ?_ Forall2.nil x hx
  · intro _ S1 S2 lv ⟨h1, h2, hget⟩
    refine ⟨by simp; omega, by simp; omega, fun l hl => ?_⟩
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact hget l hl
  · intro _ _ _ _ h; cases h
  · intro _ S1 S2 l pos c ⟨_, _, hget⟩ hp
    have hl : l < T.length := of_decide_eq_true hp
    simp only [lookupCol, hget l hl]
  · refine ⟨Nat.le_refl _, by simp, fun l hl => ?_⟩
    rw [List.getElem?_append_left hl]

private theorem isTrue_mkAnyLitExpr_eq_any (hlaws : InListFnLaws α)
    (db : Tables α) (T : Stack α) (x : Expr) (cs : List GraphIR.Lit) :
    isTrue (evalExpr db T [] (mkAnyLitExpr x cs)) =
      cs.any (fun c => isTrue (cmpCell .eq (evalExpr db T [] x) (Scalar.ofLit c))) := by
  cases cs with
  | nil => simp [mkAnyLitExpr, evalExpr, Scalar.ofLit_bool, pg19_isTrue_ofBool]
  | cons c rest =>
    cases rest with
    | nil => simp [mkAnyLitExpr, evalExpr]
    | cons c2 rest' =>
      simp only [mkAnyLitExpr, evalExpr, evalValues, pg19_evalValues_eq_map, List.map_map,
        Function.comp_def, hlaws.pgAnyEq_array]
      have h := isTrue_evalAnyArray_iff_any (evalExpr db T [] x)
        ((c :: c2 :: rest').map (fun l => evalExpr db T [] (.lit l)))
      simpa [evalAnyArray, evalExpr, List.any_map, Function.comp_def] using h

private theorem isTrue_exists_values_eq_any (db : Tables α) (T : Stack α)
    (items : List (Expr × String)) (valuesQ : Select) (colName : String) (cs : List GraphIR.Lit)
    (hvals : extractValuesLits valuesQ = some (colName, cs))
    (x : Expr)
    (pred : Expr)
    (hpred : ∀ lv' : Level α,
      evalExpr db (T ++ [lv']) [] pred =
        cmpCell .eq (evalExpr db T [] x) (lookupCol (T ++ [lv']) T.length 0 colName)) :
    isTrue (evalExpr db T []
      (.exists (.mk false items [.item (.derived valuesQ)] [pred] none [] 0 none))) =
    cs.any (fun c => isTrue (cmpCell .eq (evalExpr db T [] x) (Scalar.ofLit c))) := by
  have hsel := evalSelect_extractValuesLits db T valuesQ colName cs hvals
  simp only [evalExpr, pg19_isTrue_ofBool]
  simp only [evalSelect, evalFroms, evalItem, hsel, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.nil_append, List.map_map, Function.comp_def, orderRows_nil, window,
    List.drop_zero, Bool.false_eq_true, ↓reduceIte, pg19_isEmpty_map]
  have hfilt : ((cs.map fun c => [lookupCell [(colName, Scalar.ofLit c)]]).filter
        (fun lv' => holdsAll db (T ++ [lv']) [pred])).isEmpty =
      !(cs.any fun c => isTrue (cmpCell .eq (evalExpr db T [] x) (Scalar.ofLit c))) := by
    clear hvals hsel
    rw [List.filter_map, pg19_isEmpty_map]
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.filter_cons, List.any_cons, Function.comp_def, holdsAll, Bool.and_true] at ih ⊢
      have hlkp : lookupCol (T ++ [[lookupCell [(colName, Scalar.ofLit c)]]]) T.length 0 colName =
          Scalar.ofLit c := by
        simp [lookupCol, lookupCell]
      rw [hpred, hlkp]
      cases isTrue (cmpCell .eq (evalExpr db T [] x) (Scalar.ofLit c)) <;> simp [ih]
  rw [hfilt, Bool.not_not]

private theorem matchValuesEqPred_sound (db : Tables α) (T : Stack α) (lvl : Nat)
    (hlen : T.length = lvl + 1) (colName : String) (pred x : Expr)
    (hmatch : matchValuesEqPred lvl colName pred = some x) :
    ∀ lv' : Level α,
      evalExpr db (T ++ [lv']) [] pred =
        cmpCell .eq (evalExpr db T [] x) (lookupCol (T ++ [lv']) T.length 0 colName) := by
  intro lv'
  unfold matchValuesEqPred at hmatch
  split at hmatch
  · rename_i lhs l c
    split at hmatch
    · rename_i hcond
      injection hmatch with hxeq
      subst hxeq
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, rfl⟩, hx⟩ := hcond
      have hx' : lhs.allCols none (fun lx _ _ => lx < T.length) 0 = true := by simpa [hlen] using hx
      simp only [evalExpr, evalExpr_prefix_congr db T lv' lhs hx', hlen]
    · split at hmatch
      · rename_i l' c'
        split at hmatch
        · rename_i hcond2
          injection hmatch with hxeq
          subst hxeq
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
          obtain ⟨⟨rfl, rfl⟩, hx2⟩ := hcond2
          have hx2' : (Expr.col l 0 c).allCols none (fun lx _ _ => lx < T.length) 0 = true := by
            simpa [hlen] using hx2
          have hcongr := evalExpr_prefix_congr db T lv' (.col l 0 c) hx2'
          simp only [evalExpr] at hcongr
          simp only [evalExpr, hcongr, hlen, cmpCell_eq_comm]
        · cases hmatch
      · cases hmatch
  · rename_i l c rhs _
    split at hmatch
    · rename_i hcond
      injection hmatch with hxeq
      subst hxeq
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, rfl⟩, hx⟩ := hcond
      have hx' : rhs.allCols none (fun lx _ _ => lx < T.length) 0 = true := by simpa [hlen] using hx
      simp only [evalExpr, evalExpr_prefix_congr db T lv' rhs hx', hlen, cmpCell_eq_comm]
    · cases hmatch
  · cases hmatch

private theorem isTrue_inValuesToAnyFilter (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) (lv : Level α) (f : Expr) :
    isTrue (evalExpr db (S ++ [lv]) [] (inValuesToAnyFilter S.length f)) =
      isTrue (evalExpr db (S ++ [lv]) [] f) := by
  unfold inValuesToAnyFilter
  split
  · rename_i items valuesQ pred
    cases hvals : extractValuesLits valuesQ with
    | none => rfl
    | some p =>
      obtain ⟨colName, cs⟩ := p
      dsimp only
      cases hmatch : matchValuesEqPred S.length colName pred with
      | none => rfl
      | some x =>
        dsimp only
        have hlen : (S ++ [lv]).length = S.length + 1 := by simp
        rw [isTrue_mkAnyLitExpr_eq_any hlaws db (S ++ [lv]) x cs]
        symm
        exact isTrue_exists_values_eq_any db (S ++ [lv]) items valuesQ colName cs hvals x pred
          (matchValuesEqPred_sound db (S ++ [lv]) S.length hlen colName pred x hmatch)
  · rfl

private theorem holdsAll_map_inValuesToAny (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) (lv : Level α) :
    ∀ fs : List Expr,
      holdsAll db (S ++ [lv]) (fs.map (inValuesToAnyFilter S.length)) =
        holdsAll db (S ++ [lv]) fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll,
      isTrue_inValuesToAnyFilter hlaws db S lv f,
      holdsAll_map_inValuesToAny hlaws db S lv rest]

theorem inValuesToAnySelect_sound (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (inValuesToAnySelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [inValuesToAnySelect]
    apply evalSelect_mk_congr
    · apply List.filter_congr
      intro lv _
      exact holdsAll_map_inValuesToAny hlaws db S lv filter
    · intro _; rfl
    · intro _; rfl

/-- **`inValuesToAny_sound`**: `expr.in-values-to-any` preserves `evalQuery db` under
`InListFnLaws α`. -/
theorem inValuesToAny_sound (hlaws : InListFnLaws α) (db : Tables α) (q : Query) :
    evalQuery db (inValuesToAny q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (inValuesToAnySelect_sound hlaws db) [] q

end InValuesToAnySound

/-! ## Pass 4: `COALESCE` Truncation & `ROW(...) IS [NOT] NULL` Folding (`expr.coalesce-nonnull`) -/

/-- Semantics of PostgreSQL `ROW(c₁, ..., cₖ)` (`__pg_row`) under null tests:
a row constructor with at least one non-null field is non-null. -/
structure PgRowNullLaws (α : Type) [Scalar α] : Prop where
  pgRow_isSome_of_any : ∀ vs : List (Option α),
    (∃ v ∈ vs, v.isSome = true) → (Scalar.evalFn "__pg_row" vs).isSome = true

/-- Exact SQL-standard `ROW(c₁, ..., cₖ) IS NOT NULL`: true iff all fields are non-null. -/
def sqlRowIsNotNull {β : Type} (vs : List (Option β)) : Bool :=
  vs.all Option.isSome

/-- Exact SQL-standard `ROW(c₁, ..., cₖ) IS NULL`: true iff all fields are null. -/
def sqlRowIsNull {β : Type} (vs : List (Option β)) : Bool :=
  vs.all Option.isNone

theorem sqlRowIsNotNull_of_all_isSome {β : Type} {vs : List (Option β)}
    (h : ∀ v ∈ vs, v.isSome = true) : sqlRowIsNotNull vs = true :=
  List.all_eq_true.mpr h

theorem sqlRowIsNull_of_any_isSome {β : Type} {vs : List (Option β)}
    (h : ∃ v ∈ vs, v.isSome = true) : sqlRowIsNull vs = false := by
  obtain ⟨v, hv, hsome⟩ := h
  simp only [sqlRowIsNull, List.all_eq_false]
  refine ⟨v, hv, ?_⟩
  cases v with
  | none => cases hsome
  | some _ => simp

/-- Is `e` a guaranteed `NOT NULL` inner base column at level `lvl`? -/
def isGuaranteedNotNullCol (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) : Expr → Bool
  | .col l p c => l == lvl && isInnerNotNullCol m tbls p c
  | _ => false

/-- Truncate a lowered `COALESCE` `CASE WHEN` chain at the first arm whose condition is
`col IS NOT NULL` for a guaranteed `NOT NULL` inner base column, dropping all subsequent
arms and the `ELSE` default. -/
def truncateCoalesceCase (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    List (Expr × Expr) → Expr → Expr
  | [], d => d
  | (.isNotNull (.col l p c), v) :: rest, d =>
    if l == lvl && isInnerNotNullCol m tbls p c then v
    else
      match truncateCoalesceCase m tbls lvl rest d with
      | .caseWhen arms' d' => .caseWhen ((.isNotNull (.col l p c), v) :: arms') d'
      | d' => .caseWhen [(.isNotNull (.col l p c), v)] d'
  | (cond, v) :: rest, d =>
    match truncateCoalesceCase m tbls lvl rest d with
    | .caseWhen arms' d' => .caseWhen ((cond, v) :: arms') d'
    | d' => .caseWhen [(cond, v)] d'

/-- Local rewrite step for `a IS NOT NULL`: folds `ROW(c₁, ..., cₖ) IS NOT NULL → TRUE`
when all components are guaranteed `NOT NULL` inner base columns. -/
def coalesceTruncateIsNotNullStep (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    Expr → Expr
  | .fn "__pg_row" xs =>
    if !xs.isEmpty && xs.all (isGuaranteedNotNullCol m tbls lvl) then .lit (.bool true)
    else .isNotNull (.fn "__pg_row" xs)
  | a => .isNotNull a

/-- Local rewrite step for `a IS NULL`: folds `ROW(c₁, ..., cₖ) IS NULL → FALSE`
when any component is a guaranteed `NOT NULL` inner base column. -/
def coalesceTruncateIsNullStep (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    Expr → Expr
  | .fn "__pg_row" xs =>
    if xs.any (isGuaranteedNotNullCol m tbls lvl) then .lit (.bool false)
    else .isNull (.fn "__pg_row" xs)
  | a => .isNull a

mutual
/-- Bottom-up `COALESCE` truncation and `ROW(...) IS [NOT] NULL` folding on `Expr`. -/
def coalesceTruncateExpr (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) : Expr → Expr
  | .caseWhen arms d =>
    truncateCoalesceCase m tbls lvl
      (coalesceTruncateArms m tbls lvl arms) (coalesceTruncateExpr m tbls lvl d)
  | .isNotNull a => coalesceTruncateIsNotNullStep m tbls lvl (coalesceTruncateExpr m tbls lvl a)
  | .isNull a => coalesceTruncateIsNullStep m tbls lvl (coalesceTruncateExpr m tbls lvl a)
  | .cmp op a b =>
    .cmp op (coalesceTruncateExpr m tbls lvl a) (coalesceTruncateExpr m tbls lvl b)
  | .arith op a b =>
    .arith op (coalesceTruncateExpr m tbls lvl a) (coalesceTruncateExpr m tbls lvl b)
  | .and a b => .and (coalesceTruncateExpr m tbls lvl a) (coalesceTruncateExpr m tbls lvl b)
  | .or a b => .or (coalesceTruncateExpr m tbls lvl a) (coalesceTruncateExpr m tbls lvl b)
  | .not a => .not (coalesceTruncateExpr m tbls lvl a)
  | .size a => .size (coalesceTruncateExpr m tbls lvl a)
  | .abs a => .abs (coalesceTruncateExpr m tbls lvl a)
  | .strPred op a b =>
    .strPred op (coalesceTruncateExpr m tbls lvl a) (coalesceTruncateExpr m tbls lvl b)
  | .fn name xs => .fn name (coalesceTruncateExprs m tbls lvl xs)
  | .array xs => .array (coalesceTruncateExprs m tbls lvl xs)
  | e@(.col ..) | e@(.lit _) | e@.countStar | e@(.agg ..) | e@(.exists _) | e@(.sub _) => e

def coalesceTruncateExprs (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    List Expr → List Expr
  | [] => []
  | e :: rest => coalesceTruncateExpr m tbls lvl e :: coalesceTruncateExprs m tbls lvl rest

def coalesceTruncateArms (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (coalesceTruncateExpr m tbls lvl c, coalesceTruncateExpr m tbls lvl v) ::
      coalesceTruncateArms m tbls lvl rest
end

/-- Apply `expr.coalesce-nonnull` to one `Select`. -/
def coalesceTruncateSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let tbls := innerTablePositions froms 0
    if tbls.isEmpty then .mk d items froms filter grp ord off lim
    else
      let filter' := filter.map (coalesceTruncateExpr m tbls lvl)
      let items' := match grp with
        | none => items.map fun (e, n) => (coalesceTruncateExpr m tbls lvl e, n)
        | some _ => items
      .mk d items' froms filter' grp ord off lim
  | q@(.unionAll ..) => q

/-- **`coalesceTruncate`** (`expr.coalesce-nonnull`): truncates lowered `COALESCE`
`CASE WHEN` chains at the first guaranteed `NOT NULL` inner column and folds
`ROW(...) IS [NOT] NULL`. -/
def coalesceTruncate (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (coalesceTruncateSelect m) 0

theorem coalesceTruncateSelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (coalesceTruncateSelect m lvl q).outputNames = q.outputNames
  | .mk _ items froms _ grp _ _ _ => by
    simp only [coalesceTruncateSelect]
    split
    · rfl
    · cases grp with
      | none => simp [Select.outputNames, List.map_map, Function.comp_def]
      | some _ => rfl
  | .unionAll .. => rfl

theorem coalesceTruncate_outputNames (m : Mapping) (q : Query) :
    (coalesceTruncate m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (coalesceTruncateSelect_outputNames m) 0 q

section CoalesceTruncateSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalExpr_isGuaranteedNotNullCol {m : Mapping} {db : Tables α}
    (hnn : NotNullDb m db) (S : Stack α) {lv : Level α} (ext : Stack α)
    {grp : List (Level α)} {tbls : List (Nat × String)}
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    {e : Expr} (h : isGuaranteedNotNullCol m tbls S.length e = true) :
    (evalExpr db (S ++ lv :: ext) grp e).isSome = true := by
  cases e with
  | col l p c =>
    simp only [isGuaranteedNotNullCol, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hcol⟩ := h
    exact pg19_isInnerNotNullCol_evalCol hnn S ext htbls hcol
  | _ => cases h

private theorem evalExpr_truncateCoalesceCase (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α))
    (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ (arms : List (Expr × Expr)) (d : Expr),
      evalExpr db (S ++ lv :: ext) grp (truncateCoalesceCase m tbls S.length arms d) =
        caseCell (evalArms db (S ++ lv :: ext) grp arms) (evalExpr db (S ++ lv :: ext) grp d)
  | [], d => rfl
  | (cond, v) :: rest, d => by
    have hrec := evalExpr_truncateCoalesceCase m db hnn S lv ext grp tbls htbls rest d
    cases cond with
    | isNotNull inner =>
      cases inner with
      | col l p c =>
        simp only [truncateCoalesceCase]
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, hcol⟩ := hcond
          have hsome := pg19_isInnerNotNullCol_evalCol (grp := grp) hnn S ext htbls hcol
          simp only [evalExpr] at hsome
          simp only [evalArms, caseCell, evalExpr, hsome, pg19_isTrue_ofBool, ↓reduceIte]
        · cases htr : truncateCoalesceCase m tbls S.length rest d with
          | caseWhen arms' d' =>
            rw [htr] at hrec
            simp only [evalExpr, evalArms, caseCell] at hrec ⊢
            rw [hrec]
          | _ =>
            rw [htr] at hrec
            simp only [evalExpr, evalArms, caseCell] at hrec ⊢
            rw [hrec]
      | _ =>
        simp only [truncateCoalesceCase]
        cases htr : truncateCoalesceCase m tbls S.length rest d with
        | caseWhen arms' d' =>
          rw [htr] at hrec
          simp only [evalExpr, evalArms, caseCell] at hrec ⊢
          rw [hrec]
        | _ =>
          rw [htr] at hrec
          simp only [evalExpr, evalArms, caseCell] at hrec ⊢
          rw [hrec]
    | _ =>
      simp only [truncateCoalesceCase]
      cases htr : truncateCoalesceCase m tbls S.length rest d with
      | caseWhen arms' d' =>
        rw [htr] at hrec
        simp only [evalExpr, evalArms, caseCell] at hrec ⊢
        rw [hrec]
      | _ =>
        rw [htr] at hrec
        simp only [evalExpr, evalArms, caseCell] at hrec ⊢
        rw [hrec]

private theorem evalExpr_coalesceTruncateIsNotNullStep (hlaws : PgRowNullLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α))
    (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) (a : Expr) :
    evalExpr db (S ++ lv :: ext) grp (coalesceTruncateIsNotNullStep m tbls S.length a) =
      some (Scalar.ofBool (evalExpr db (S ++ lv :: ext) grp a).isSome) := by
  unfold coalesceTruncateIsNotNullStep
  split
  · rename_i xs
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        List.all_eq_true] at hcond
      obtain ⟨hne, hall⟩ := hcond
      cases xs with
      | nil => exact absurd rfl hne
      | cons x0 rest0 =>
        have hx0 := hall x0 (List.mem_cons_self ..)
        have hsome0 := evalExpr_isGuaranteedNotNullCol (grp := grp) hnn S ext htbls hx0
        have hany : ∃ v ∈ evalValues db (S ++ lv :: ext) grp (x0 :: rest0), v.isSome = true :=
          ⟨evalExpr db (S ++ lv :: ext) grp x0, List.mem_cons_self .., hsome0⟩
        have hrow := hlaws.pgRow_isSome_of_any _ hany
        simp only [evalExpr, Scalar.ofLit_bool, hrow]
    · rfl
  · rfl

private theorem evalExpr_coalesceTruncateIsNullStep (hlaws : PgRowNullLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α))
    (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) (a : Expr) :
    evalExpr db (S ++ lv :: ext) grp (coalesceTruncateIsNullStep m tbls S.length a) =
      some (Scalar.ofBool (evalExpr db (S ++ lv :: ext) grp a).isNone) := by
  unfold coalesceTruncateIsNullStep
  split
  · rename_i xs
    split
    · rename_i hany_expr
      simp only [List.any_eq_true] at hany_expr
      obtain ⟨x0, hx0mem, hx0nn⟩ := hany_expr
      have hsome0 := evalExpr_isGuaranteedNotNullCol (grp := grp) hnn S ext htbls hx0nn
      have hany : ∃ v ∈ evalValues db (S ++ lv :: ext) grp xs, v.isSome = true := by
        rw [pg19_evalValues_eq_map]
        exact ⟨evalExpr db (S ++ lv :: ext) grp x0, List.mem_map.mpr ⟨x0, hx0mem, rfl⟩, hsome0⟩
      have hrow := hlaws.pgRow_isSome_of_any _ hany
      have hnone : (Scalar.evalFn "__pg_row" (evalValues db (S ++ lv :: ext) grp xs)).isNone = false := by
        cases h : Scalar.evalFn "__pg_row" (evalValues db (S ++ lv :: ext) grp xs) with
        | none => rw [h] at hrow; cases hrow
        | some _ => rfl
      simp only [evalExpr, Scalar.ofLit_bool, hnone]
    · rfl
  · rfl

mutual
private theorem evalExpr_coalesceTruncateExpr (hlaws : PgRowNullLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α))
    (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ e : Expr,
      evalExpr db (S ++ lv :: ext) grp (coalesceTruncateExpr m tbls S.length e) =
        evalExpr db (S ++ lv :: ext) grp e
  | .caseWhen arms d => by
    simp only [coalesceTruncateExpr]
    rw [evalExpr_truncateCoalesceCase m db hnn S lv ext grp tbls htbls,
      evalArms_coalesceTruncateArms hlaws m db hnn S lv ext grp tbls htbls arms,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls d]
    rfl
  | .isNotNull a => by
    simp only [coalesceTruncateExpr]
    rw [evalExpr_coalesceTruncateIsNotNullStep hlaws m db hnn S lv ext grp tbls htbls,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls a]
    rfl
  | .isNull a => by
    simp only [coalesceTruncateExpr]
    rw [evalExpr_coalesceTruncateIsNullStep hlaws m db hnn S lv ext grp tbls htbls,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls a]
    rfl
  | .cmp op a b => by
    simp only [coalesceTruncateExpr, evalExpr,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls a,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls b]
  | .arith op a b => by
    simp only [coalesceTruncateExpr, evalExpr,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls a,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls b]
  | .and a b => by
    simp only [coalesceTruncateExpr, evalExpr,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls a,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls b]
  | .or a b => by
    simp only [coalesceTruncateExpr, evalExpr,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls a,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls b]
  | .not a => by
    simp only [coalesceTruncateExpr, evalExpr,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls a]
  | .size a => by
    simp only [coalesceTruncateExpr, evalExpr,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls a]
  | .abs a => by
    simp only [coalesceTruncateExpr, evalExpr,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls a]
  | .strPred op a b => by
    simp only [coalesceTruncateExpr, evalExpr,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls a,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls b]
  | .fn name xs => by
    simp only [coalesceTruncateExpr, evalExpr,
      evalValues_coalesceTruncateExprs hlaws m db hnn S lv ext grp tbls htbls xs]
  | .array xs => by
    simp only [coalesceTruncateExpr, evalExpr,
      evalValues_coalesceTruncateExprs hlaws m db hnn S lv ext grp tbls htbls xs]
  | .col .. | .lit _ | .countStar | .agg .. | .exists _ | .sub _ => rfl

private theorem evalValues_coalesceTruncateExprs (hlaws : PgRowNullLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α))
    (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ xs : List Expr,
      evalValues db (S ++ lv :: ext) grp (coalesceTruncateExprs m tbls S.length xs) =
        evalValues db (S ++ lv :: ext) grp xs
  | [] => rfl
  | e :: rest => by
    simp only [coalesceTruncateExprs, evalValues,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls e,
      evalValues_coalesceTruncateExprs hlaws m db hnn S lv ext grp tbls htbls rest]

private theorem evalArms_coalesceTruncateArms (hlaws : PgRowNullLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α))
    (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ arms : List (Expr × Expr),
      evalArms db (S ++ lv :: ext) grp (coalesceTruncateArms m tbls S.length arms) =
        evalArms db (S ++ lv :: ext) grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [coalesceTruncateArms, evalArms,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls c,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv ext grp tbls htbls v,
      evalArms_coalesceTruncateArms hlaws m db hnn S lv ext grp tbls htbls rest]
end

private theorem holdsAll_map_coalesceTruncate (hlaws : PgRowNullLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ fs : List Expr,
      holdsAll db (S ++ [lv]) (fs.map (coalesceTruncateExpr m tbls S.length)) =
        holdsAll db (S ++ [lv]) fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv [] [] tbls htbls f,
      holdsAll_map_coalesceTruncate hlaws m db hnn S lv tbls htbls rest]

private theorem evalItems_map_coalesceTruncate (hlaws : PgRowNullLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ items : List (Expr × String),
      evalItems db (S ++ [lv]) grp
        (items.map fun (e, n) => (coalesceTruncateExpr m tbls S.length e, n)) =
        evalItems db (S ++ [lv]) grp items
  | [] => rfl
  | (e, n) :: rest => by
    simp only [List.map_cons, evalItems,
      evalExpr_coalesceTruncateExpr hlaws m db hnn S lv [] grp tbls htbls e,
      evalItems_map_coalesceTruncate hlaws m db hnn S lv grp tbls htbls rest]

theorem coalesceTruncateSelect_sound (hlaws : PgRowNullLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (coalesceTruncateSelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [coalesceTruncateSelect]
    split
    · rfl
    · have htbls := pg19_innerTablePositions_sound db S froms
      have hfilt : (evalFroms db S froms [[]]).filter
            (fun lv => holdsAll db (S ++ [lv])
              (filter.map (coalesceTruncateExpr m (innerTablePositions froms 0) S.length))) =
          (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
        apply List.filter_congr
        intro lv hlv
        exact holdsAll_map_coalesceTruncate hlaws m db hnn S lv
          (innerTablePositions froms 0) (htbls lv hlv) filter
      cases grp with
      | none =>
        unfold evalSelect
        dsimp only
        rw [hfilt]
        have hmap : (((evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter)).map
              fun lv => (lv, [lv])).map (fun p =>
                evalItems db (S ++ [p.1]) p.2
                  (items.map fun (e, n) => (coalesceTruncateExpr m (innerTablePositions froms 0) S.length e, n))) =
            (((evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter)).map
              fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro lv hlv
          exact evalItems_map_coalesceTruncate hlaws m db hnn S lv [lv]
            (innerTablePositions froms 0) (htbls lv (List.mem_filter.mp hlv).1) items
        rw [hmap]
      | some ks =>
        unfold evalSelect
        dsimp only
        rw [hfilt]

/-- **`coalesceTruncate_sound`**: `expr.coalesce-nonnull` preserves `evalQuery db` under
`PgRowNullLaws α` and `NotNullDb m db`. -/
theorem coalesceTruncate_sound (hlaws : PgRowNullLaws α)
    (m : Mapping) (db : Tables α) (hnn : NotNullDb m db) (q : Query) :
    evalQuery db (coalesceTruncate m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (coalesceTruncateSelect_sound hlaws m db hnn) [] q

end CoalesceTruncateSound

/-! ## Combined Entry Point: `exprPg19Passes` -/

/-- Bundled scalar function laws for all four PostgreSQL 19 expression passes. -/
structure Pg19FnLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  boolTest : PgBoolTestLaws α
  inList : InListFnLaws α
  rowNull : PgRowNullLaws α

/-- Combined PostgreSQL 19 expression optimization pipeline:
`isBoolSimplify` → `orToSaop` → `inValuesToAny` → `coalesceTruncate`. -/
def exprPg19Passes (m : Mapping) (q : Query) : Query :=
  coalesceTruncate m (inValuesToAny (orToSaop (isBoolSimplify m q)))

theorem exprPg19Passes_outputNames (m : Mapping) (q : Query) :
    (exprPg19Passes m q).outputNames = q.outputNames := by
  simp only [exprPg19Passes, coalesceTruncate_outputNames, inValuesToAny_outputNames,
    orToSaop_outputNames, isBoolSimplify_outputNames]

theorem exprPg19Passes_sound {α : Type} [Scalar α] [DecidableEq α]
    (hlaws : Pg19FnLaws α) (m : Mapping) (db : Tables α) (hnn : NotNullDb m db) (q : Query) :
    evalQuery db (exprPg19Passes m q) = evalQuery db q := by
  simp only [exprPg19Passes,
    coalesceTruncate_sound hlaws.rowNull m db hnn,
    inValuesToAny_sound hlaws.inList db,
    orToSaop_sound hlaws.inList db,
    isBoolSimplify_sound hlaws.boolTest m db hnn]

end CypherLean.Sql
