import CypherLean.Optimize.ExprSimplify

/-!
# `CASE WHEN` and `COALESCE` Simplification (`expr.case-simplify`)

Verified, semantics-preserving SQL IR optimization pass for simplifying `CASE WHEN`
expressions (unconditionally sound over every `Scalar` instance) and `COALESCE`
function calls (sound over any `Scalar` instance whose `evalFn` satisfies the
standard first-non-null semantics).

## Rule 1: `CASE WHEN` simplification (`caseSimpCaseWhen`, `caseSimplify`)
- Flatten nested `CASE WHEN` in the `ELSE` branch:
  `CASE WHEN arms₁ ELSE (CASE WHEN arms₂ ELSE d END) END → CASE WHEN (arms₁ ++ arms₂) ELSE d END`.
- Drop any arm `(c, v)` where `c` is `.lit (.bool false)` or `.lit .null`.
- Short-circuit at the first arm `(c, v)` where `c = .lit (.bool true)`: drop all
  subsequent arms and replace the fallback `d` with `v`.
- Drop unreachable duplicate-condition arms (an earlier arm has syntactically equal
  condition `exprSynEq c c'`).
- Drop trailing arms whose result is syntactically equal (`exprSynEq v d`) to the
  fallback `d` (which in particular collapses uniform-result `CASE WHEN` to `d`).
- Collapse empty arms: `CASE WHEN [] ELSE d END → d`.

## Rule 2: `COALESCE` simplification (`caseSimpCoalesce`, `coalesceSimplify`, `caseAndCoalesceSimplify`)
Note: `Scalar.evalFn` is abstract on the `Scalar` typeclass in `Basic.lean` (no built-in
law for `"coalesce"` / `"cypher_coalesce"`), so `caseSimplify` keeps `.fn` untouched to
preserve unconditional soundness `caseSimplify_sound` for all `[Scalar α]`.
`coalesceSimplify` and `caseAndCoalesceSimplify` additionally apply:
- Drop `.lit .null` arguments (collapsing all-null `COALESCE(NULL, ...)` to `.lit .null`).
- Short-circuit after the first guaranteed-non-null argument (`Expr.isAlwaysNonNull a = true`).
- Deduplicate adjacent syntactically identical arguments (`COALESCE(x, x, ...) → COALESCE(x, ...)`).
- Collapse single-argument `COALESCE(x) → x`.
proved sound under `hCoal : ∀ xs, Scalar.evalFn fnName xs = xs.findSome? id`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Rule 1: `CASE WHEN` Simplification -/

/-- Flatten nested `CASE WHEN` expressions in the `ELSE` branch. -/
def caseSimpFlattenElse (arms : List (Expr × Expr)) : Expr → List (Expr × Expr) × Expr
  | .caseWhen arms2 d2 => caseSimpFlattenElse (arms ++ arms2) d2
  | d => (arms, d)

/-- Prune `FALSE`, `NULL`, and duplicate-condition arms, and short-circuit on the
first `TRUE` arm (replacing the fallback with its value). -/
def caseSimpPruneArms (seen : List Expr) : List (Expr × Expr) → Expr → List (Expr × Expr) × Expr
  | [], d => ([], d)
  | (.lit (.bool false), _) :: rest, d => caseSimpPruneArms seen rest d
  | (.lit .null, _) :: rest, d => caseSimpPruneArms seen rest d
  | (.lit (.bool true), v) :: _, _ => ([], v)
  | (c, v) :: rest, d =>
    if seen.any (exprSynEq c) then
      caseSimpPruneArms seen rest d
    else
      let (rest', d') := caseSimpPruneArms (c :: seen) rest d
      ((c, v) :: rest', d')

/-- Drop trailing arms whose result is syntactically equal to the fallback `d`.
When every arm's result equals `d`, all arms are dropped. -/
def caseSimpDropTrailing (d : Expr) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    match caseSimpDropTrailing d rest with
    | [] => if exprSynEq v d then [] else [(c, v)]
    | rest' => (c, v) :: rest'

/-- Local simplification step for a `CASE WHEN` whose subexpressions are already simplified. -/
def caseSimpCaseWhen (arms : List (Expr × Expr)) (d : Expr) : Expr :=
  let (flatArms, flatD) := caseSimpFlattenElse arms d
  let (prunedArms, prunedD) := caseSimpPruneArms [] flatArms flatD
  let (flatArms2, flatD2) := caseSimpFlattenElse prunedArms prunedD
  let finalArms := caseSimpDropTrailing flatD2 flatArms2
  match finalArms with
  | [] => flatD2
  | _ => .caseWhen finalArms flatD2

/-- Local expression step for `caseSimplify` (unconditionally sound over all `Scalar`). -/
def caseSimpLocal : Expr → Expr
  | .caseWhen arms d => caseSimpCaseWhen arms d
  | e => e

section CaseWhenSound
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem caseSimp_caseCell_append (xs ys : List (Option α × Option α)) (d : Option α) :
    caseCell (xs ++ ys) d = caseCell xs (caseCell ys d) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp only [List.cons_append, caseCell]
    split <;> simp [ih]

private theorem caseSimp_evalArms_append (db : Tables α) (S : Stack α) (grp : List (Level α))
    (xs ys : List (Expr × Expr)) :
    evalArms db S grp (xs ++ ys) = evalArms db S grp xs ++ evalArms db S grp ys := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨c, v⟩
    simp only [List.cons_append, evalArms, ih]

private theorem evalExpr_caseSimpFlattenElse (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (d : Expr) (arms : List (Expr × Expr)),
      let res := caseSimpFlattenElse arms d
      caseCell (evalArms db S grp res.1) (evalExpr db S grp res.2) =
        caseCell (evalArms db S grp arms) (evalExpr db S grp d)
  | .caseWhen arms2 d2, arms => by
    simp only [caseSimpFlattenElse]
    rw [evalExpr_caseSimpFlattenElse db S grp d2 (arms ++ arms2)]
    rw [caseSimp_evalArms_append, caseSimp_caseCell_append]
    rfl
  | .col .., _ | .lit _, _ | .cmp .., _ | .arith .., _ | .and .., _ | .or .., _
  | .not _, _ | .isNull _, _ | .isNotNull _, _ | .size _, _ | .abs _, _
  | .strPred .., _ | .fn .., _ | .countStar, _ | .agg .., _ | .exists _, _
  | .sub _, _ | .array _, _ => rfl

private theorem evalExpr_caseSimpPruneArms_step (db : Tables α) (S : Stack α) (grp : List (Level α))
    (seen : List Expr) (hseen : ∀ s ∈ seen, isTrue (evalExpr db S grp s) = false)
    (c v : Expr) (rest : List (Expr × Expr)) (d : Expr)
    (ihSame :
      let res := caseSimpPruneArms seen rest d
      caseCell (evalArms db S grp res.1) (evalExpr db S grp res.2) =
        caseCell (evalArms db S grp rest) (evalExpr db S grp d))
    (ihCons : isTrue (evalExpr db S grp c) = false →
      let res := caseSimpPruneArms (c :: seen) rest d
      caseCell (evalArms db S grp res.1) (evalExpr db S grp res.2) =
        caseCell (evalArms db S grp rest) (evalExpr db S grp d)) :
    let res :=
      if seen.any (exprSynEq c) then
        caseSimpPruneArms seen rest d
      else
        let (rest', d') := caseSimpPruneArms (c :: seen) rest d
        ((c, v) :: rest', d')
    caseCell (evalArms db S grp res.1) (evalExpr db S grp res.2) =
      if isTrue (evalExpr db S grp c) then evalExpr db S grp v
      else caseCell (evalArms db S grp rest) (evalExpr db S grp d) := by
  by_cases hdup : seen.any (exprSynEq c) = true
  · simp only [hdup, ↓reduceIte]
    rw [List.any_eq_true] at hdup
    obtain ⟨s, hs, heq⟩ := hdup
    have hcs : c = s := exprSynEq_eq c s heq
    have hcfalse : isTrue (evalExpr db S grp c) = false := hcs ▸ hseen s hs
    simp only [hcfalse, Bool.false_eq_true, ↓reduceIte]
    exact ihSame
  · simp only [hdup, Bool.false_eq_true, ↓reduceIte]
    simp only [evalArms, caseCell]
    cases hc : isTrue (evalExpr db S grp c)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ihCons hc
    · simp

private theorem evalExpr_caseSimpPruneArms (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (arms : List (Expr × Expr)) (seen : List Expr),
      (∀ s ∈ seen, isTrue (evalExpr db S grp s) = false) →
      ∀ (d : Expr),
        let res := caseSimpPruneArms seen arms d
        caseCell (evalArms db S grp res.1) (evalExpr db S grp res.2) =
          caseCell (evalArms db S grp arms) (evalExpr db S grp d)
  | [], _, _, _ => rfl
  | (c, v) :: rest, seen, hseen, d => by
    have ihSame := evalExpr_caseSimpPruneArms db S grp rest seen hseen d
    have ihCons : isTrue (evalExpr db S grp c) = false →
        let res := caseSimpPruneArms (c :: seen) rest d
        caseCell (evalArms db S grp res.1) (evalExpr db S grp res.2) =
          caseCell (evalArms db S grp rest) (evalExpr db S grp d) := fun hc =>
      evalExpr_caseSimpPruneArms db S grp rest (c :: seen) (fun s hs => by
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hc
        · exact hseen s hs') d
    cases c with
    | lit litv =>
      cases litv with
      | bool b =>
        cases b
        · simp only [caseSimpPruneArms, evalArms, caseCell, evalExpr, Scalar.ofLit_bool,
            isTrue_ofBool, Bool.false_eq_true, ↓reduceIte]
          exact ihSame
        · simp [caseSimpPruneArms, evalArms, caseCell, evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
      | null =>
        simp only [caseSimpPruneArms, evalArms, caseCell, evalExpr, Scalar.ofLit_null,
          isTrue, truthOf, Option.bind_none, reduceCtorEq, ↓reduceIte]
        exact ihSame
      | int _ | float _ | string _ =>
        simp only [caseSimpPruneArms, evalArms, caseCell]
        exact evalExpr_caseSimpPruneArms_step db S grp seen hseen _ v rest d ihSame ihCons
    | _ =>
      simp only [caseSimpPruneArms, evalArms, caseCell]
      exact evalExpr_caseSimpPruneArms_step db S grp seen hseen _ v rest d ihSame ihCons

private theorem evalExpr_caseSimpDropTrailing (db : Tables α) (S : Stack α) (grp : List (Level α))
    (d : Expr) :
    ∀ arms : List (Expr × Expr),
      caseCell (evalArms db S grp (caseSimpDropTrailing d arms)) (evalExpr db S grp d) =
        caseCell (evalArms db S grp arms) (evalExpr db S grp d)
  | [] => rfl
  | (c, v) :: rest => by
    have ih := evalExpr_caseSimpDropTrailing db S grp d rest
    simp only [caseSimpDropTrailing]
    cases h : caseSimpDropTrailing d rest with
    | nil =>
      rw [h] at ih
      simp only [evalArms, caseCell] at ih ⊢
      rw [← ih]
      split
      · rename_i heq
        rw [exprSynEq_eq v d heq]
        simp [evalArms, caseCell]
      · simp [evalArms, caseCell]
    | cons a as =>
      rw [h] at ih
      simp only [evalArms, caseCell] at ih ⊢
      rw [ih]

theorem evalExpr_caseSimpCaseWhen (db : Tables α) (S : Stack α) (grp : List (Level α))
    (arms : List (Expr × Expr)) (d : Expr) :
    evalExpr db S grp (caseSimpCaseWhen arms d) = evalExpr db S grp (.caseWhen arms d) := by
  unfold caseSimpCaseWhen
  have h1 := evalExpr_caseSimpFlattenElse db S grp d arms
  have h2 := evalExpr_caseSimpPruneArms db S grp (caseSimpFlattenElse arms d).1 [] (by simp)
    (caseSimpFlattenElse arms d).2
  have h3 := evalExpr_caseSimpFlattenElse db S grp
    (caseSimpPruneArms [] (caseSimpFlattenElse arms d).1 (caseSimpFlattenElse arms d).2).2
    (caseSimpPruneArms [] (caseSimpFlattenElse arms d).1 (caseSimpFlattenElse arms d).2).1
  have h4 := evalExpr_caseSimpDropTrailing db S grp
    (caseSimpFlattenElse
      (caseSimpPruneArms [] (caseSimpFlattenElse arms d).1 (caseSimpFlattenElse arms d).2).1
      (caseSimpPruneArms [] (caseSimpFlattenElse arms d).1 (caseSimpFlattenElse arms d).2).2).2
    (caseSimpFlattenElse
      (caseSimpPruneArms [] (caseSimpFlattenElse arms d).1 (caseSimpFlattenElse arms d).2).1
      (caseSimpPruneArms [] (caseSimpFlattenElse arms d).1 (caseSimpFlattenElse arms d).2).2).1
  dsimp only at h1 h2 h3 h4 ⊢
  cases hf : caseSimpDropTrailing
      (caseSimpFlattenElse
        (caseSimpPruneArms [] (caseSimpFlattenElse arms d).1 (caseSimpFlattenElse arms d).2).1
        (caseSimpPruneArms [] (caseSimpFlattenElse arms d).1 (caseSimpFlattenElse arms d).2).2).2
      (caseSimpFlattenElse
        (caseSimpPruneArms [] (caseSimpFlattenElse arms d).1 (caseSimpFlattenElse arms d).2).1
        (caseSimpPruneArms [] (caseSimpFlattenElse arms d).1 (caseSimpFlattenElse arms d).2).2).1 with
  | nil =>
    rw [hf] at h4
    simp only [evalArms, caseCell] at h4
    rw [evalExpr, ← h1, ← h2, ← h3, ← h4]
  | cons a as =>
    rw [hf] at h4
    simp only [evalExpr]
    rw [h4, h3, h2, h1]

theorem evalExpr_caseSimpLocal (db : Tables α) (S : Stack α) (grp : List (Level α)) (e : Expr) :
    evalExpr db S grp (caseSimpLocal e) = evalExpr db S grp e := by
  cases e with
  | caseWhen arms d => exact evalExpr_caseSimpCaseWhen db S grp arms d
  | _ => rfl

end CaseWhenSound

/-! ## Rule 2: `COALESCE` Simplification -/

/-- Drop `.lit .null` arguments from a `COALESCE` argument list. -/
def caseSimpCoalesceDropNulls : List Expr → List Expr
  | [] => []
  | .lit .null :: rest => caseSimpCoalesceDropNulls rest
  | e :: rest => e :: caseSimpCoalesceDropNulls rest

/-- Truncate a `COALESCE` argument list after the first guaranteed-non-null argument. -/
def caseSimpCoalesceTruncNonNull : List Expr → List Expr
  | [] => []
  | e :: rest =>
    if e.isAlwaysNonNull then [e]
    else e :: caseSimpCoalesceTruncNonNull rest

/-- Deduplicate adjacent syntactically identical arguments in a `COALESCE` argument list. -/
def caseSimpCoalesceDedupAdj : List Expr → List Expr
  | [] => []
  | [e] => [e]
  | e1 :: e2 :: rest =>
    if exprSynEq e1 e2 then caseSimpCoalesceDedupAdj (e2 :: rest)
    else e1 :: caseSimpCoalesceDedupAdj (e2 :: rest)

/-- Combined argument-list simplification for `COALESCE`. -/
def caseSimpCoalesceArgs (args : List Expr) : List Expr :=
  caseSimpCoalesceDedupAdj (caseSimpCoalesceTruncNonNull (caseSimpCoalesceDropNulls args))

/-- Local `COALESCE` simplification step for function name `fnName` (e.g. `"coalesce"`
or `"cypher_coalesce"`). -/
def caseSimpCoalesce (fnName : String) : Expr → Expr
  | .fn name args =>
    if name == fnName then
      match caseSimpCoalesceArgs args with
      | [] => .lit .null
      | [x] => x
      | args' => .fn name args'
    else .fn name args
  | e => e

section CoalesceSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalValues_caseSimpCoalesceDropNulls (db : Tables α) (S : Stack α)
    (grp : List (Level α)) :
    ∀ args : List Expr,
      (evalValues db S grp (caseSimpCoalesceDropNulls args)).findSome? id =
        (evalValues db S grp args).findSome? id
  | [] => rfl
  | e :: rest => by
    cases e with
    | lit v =>
      cases v with
      | null =>
        simp only [caseSimpCoalesceDropNulls, evalValues, evalExpr, Scalar.ofLit_null,
          List.findSome?_cons, id]
        exact evalValues_caseSimpCoalesceDropNulls db S grp rest
      | bool _ | int _ | float _ | string _ =>
        simp only [caseSimpCoalesceDropNulls, evalValues, List.findSome?_cons, id]
        cases evalExpr db S grp _ with
        | none => exact evalValues_caseSimpCoalesceDropNulls db S grp rest
        | some _ => rfl
    | _ =>
      simp only [caseSimpCoalesceDropNulls, evalValues, List.findSome?_cons, id]
      cases evalExpr db S grp _ with
      | none => exact evalValues_caseSimpCoalesceDropNulls db S grp rest
      | some _ => rfl

private theorem evalValues_caseSimpCoalesceTruncNonNull (db : Tables α) (S : Stack α)
    (grp : List (Level α)) :
    ∀ args : List Expr,
      (evalValues db S grp (caseSimpCoalesceTruncNonNull args)).findSome? id =
        (evalValues db S grp args).findSome? id
  | [] => rfl
  | e :: rest => by
    simp only [caseSimpCoalesceTruncNonNull]
    by_cases hn : e.isAlwaysNonNull = true
    · simp only [hn, ↓reduceIte, evalValues, List.findSome?_cons, id]
      have hs := evalExpr_isAlwaysNonNull db S grp e hn
      cases he : evalExpr db S grp e with
      | none => rw [he] at hs; simp at hs
      | some _ => rfl
    · simp only [hn, Bool.false_eq_true, ↓reduceIte, evalValues, List.findSome?_cons, id]
      cases evalExpr db S grp e with
      | none => exact evalValues_caseSimpCoalesceTruncNonNull db S grp rest
      | some _ => rfl

private theorem evalValues_caseSimpCoalesceDedupAdj (db : Tables α) (S : Stack α)
    (grp : List (Level α)) :
    ∀ args : List Expr,
      (evalValues db S grp (caseSimpCoalesceDedupAdj args)).findSome? id =
        (evalValues db S grp args).findSome? id
  | [] => rfl
  | [_] => rfl
  | e1 :: e2 :: rest => by
    simp only [caseSimpCoalesceDedupAdj]
    by_cases heq : exprSynEq e1 e2 = true
    · simp only [heq, ↓reduceIte]
      rw [evalValues_caseSimpCoalesceDedupAdj db S grp (e2 :: rest)]
      rw [exprSynEq_eq e1 e2 heq]
      simp only [evalValues, List.findSome?_cons, id]
      cases evalExpr db S grp e2 <;> rfl
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, evalValues, List.findSome?_cons, id]
      cases evalExpr db S grp e1 with
      | none => exact evalValues_caseSimpCoalesceDedupAdj db S grp (e2 :: rest)
      | some _ => rfl

private theorem evalValues_caseSimpCoalesceArgs (db : Tables α) (S : Stack α)
    (grp : List (Level α)) (args : List Expr) :
    (evalValues db S grp (caseSimpCoalesceArgs args)).findSome? id =
      (evalValues db S grp args).findSome? id := by
  unfold caseSimpCoalesceArgs
  rw [evalValues_caseSimpCoalesceDedupAdj, evalValues_caseSimpCoalesceTruncNonNull,
    evalValues_caseSimpCoalesceDropNulls]

theorem evalExpr_caseSimpCoalesce (db : Tables α) (S : Stack α) (grp : List (Level α))
    (fnName : String)
    (hCoal : ∀ xs : List (Option α), Scalar.evalFn fnName xs = xs.findSome? id)
    (e : Expr) :
    evalExpr db S grp (caseSimpCoalesce fnName e) = evalExpr db S grp e := by
  cases e with
  | fn name args =>
    simp only [caseSimpCoalesce]
    by_cases hnm : (name == fnName) = true
    · have hname : name = fnName := beq_iff_eq.mp hnm
      subst hname
      simp only [hnm, ↓reduceIte]
      have hargs := evalValues_caseSimpCoalesceArgs db S grp args
      cases hca : caseSimpCoalesceArgs args with
      | nil =>
        rw [hca] at hargs
        simp only [evalValues, List.findSome?_nil] at hargs
        simp [evalExpr, Scalar.ofLit_null, hCoal, ← hargs]
      | cons x rest =>
        cases rest with
        | nil =>
          rw [hca] at hargs
          simp only [evalValues, List.findSome?_cons, List.findSome?_nil, id] at hargs
          simp only [evalExpr, hCoal, ← hargs]
          cases evalExpr db S grp x <;> rfl
        | cons y ys =>
          rw [hca] at hargs
          simp only [evalExpr, hCoal, hargs]
    · simp [hnm]
  | _ => rfl

end CoalesceSound

/-! ## Bottom-Up AST Lifting -/

mutual
/-- Bottom-up expression rewrite lifted over `Expr`. -/
def Expr.caseSimpLift (onExpr : Expr → Expr) : Expr → Expr
  | .col l p c => onExpr (.col l p c)
  | .lit v => onExpr (.lit v)
  | .countStar => onExpr .countStar
  | .cmp op a b => onExpr (.cmp op (a.caseSimpLift onExpr) (b.caseSimpLift onExpr))
  | .arith op a b => onExpr (.arith op (a.caseSimpLift onExpr) (b.caseSimpLift onExpr))
  | .and a b => onExpr (.and (a.caseSimpLift onExpr) (b.caseSimpLift onExpr))
  | .or a b => onExpr (.or (a.caseSimpLift onExpr) (b.caseSimpLift onExpr))
  | .not a => onExpr (.not (a.caseSimpLift onExpr))
  | .isNull a => onExpr (.isNull (a.caseSimpLift onExpr))
  | .isNotNull a => onExpr (.isNotNull (a.caseSimpLift onExpr))
  | .caseWhen arms d => onExpr (.caseWhen (armsCaseSimpLift onExpr arms) (d.caseSimpLift onExpr))
  | .size a => onExpr (.size (a.caseSimpLift onExpr))
  | .abs a => onExpr (.abs (a.caseSimpLift onExpr))
  | .strPred op a b => onExpr (.strPred op (a.caseSimpLift onExpr) (b.caseSimpLift onExpr))
  | .fn name xs => onExpr (.fn name (exprsCaseSimpLift onExpr xs))
  | .agg fn a => onExpr (.agg fn (a.caseSimpLift onExpr))
  | .exists q => onExpr (.exists (q.caseSimpLift onExpr))
  | .sub q => onExpr (.sub (q.caseSimpLift onExpr))
  | .array xs => onExpr (.array (exprsCaseSimpLift onExpr xs))

def armsCaseSimpLift (onExpr : Expr → Expr) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (c.caseSimpLift onExpr, v.caseSimpLift onExpr) :: armsCaseSimpLift onExpr rest

def exprsCaseSimpLift (onExpr : Expr → Expr) : List Expr → List Expr
  | [] => []
  | e :: rest => e.caseSimpLift onExpr :: exprsCaseSimpLift onExpr rest

def exprListsCaseSimpLift (onExpr : Expr → Expr) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => exprsCaseSimpLift onExpr xs :: exprListsCaseSimpLift onExpr rest

def namedExprsCaseSimpLift (onExpr : Expr → Expr) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, e.caseSimpLift onExpr) :: namedExprsCaseSimpLift onExpr rest

def keyFiltersCaseSimpLift (onExpr : Expr → Expr) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, e.caseSimpLift onExpr) :: keyFiltersCaseSimpLift onExpr rest

def itemsCaseSimpLift (onExpr : Expr → Expr) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (e.caseSimpLift onExpr, n) :: itemsCaseSimpLift onExpr rest

def Item.caseSimpLift (onExpr : Expr → Expr) : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => .derived (q.caseSimpLift onExpr)
  | .lateral q => .lateral (q.caseSimpLift onExpr)
  | .unnest e => .unnest (e.caseSimpLift onExpr)
  | .reach et near far tt tk sk => .reach et near far tt tk (exprsCaseSimpLift onExpr sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (exprsCaseSimpLift onExpr sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (exprsCaseSimpLift onExpr sk) (namedExprsCaseSimpLift onExpr sc)
      (exprListsCaseSimpLift onExpr prior) (keyFiltersCaseSimpLift onExpr kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail (seed.caseSimpLift onExpr) et near far eid tt tk tc md
      (keyFiltersCaseSimpLift onExpr kf)

def itemListCaseSimpLift (onExpr : Expr → Expr) : List Item → List Item
  | [] => []
  | i :: rest => i.caseSimpLift onExpr :: itemListCaseSimpLift onExpr rest

def fromsCaseSimpLift (onExpr : Expr → Expr) : List From → List From
  | [] => []
  | .item i :: rest => .item (i.caseSimpLift onExpr) :: fromsCaseSimpLift onExpr rest
  | .leftJoin is on :: rest =>
    .leftJoin (itemListCaseSimpLift onExpr is) (on.caseSimpLift onExpr) ::
      fromsCaseSimpLift onExpr rest

def optExprsCaseSimpLift (onExpr : Expr → Expr) : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (exprsCaseSimpLift onExpr ks)

/-- Bottom-up expression rewrite lifted over `Select`. -/
def Select.caseSimpLift (onExpr : Expr → Expr) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (itemsCaseSimpLift onExpr items) (fromsCaseSimpLift onExpr froms)
      (exprsCaseSimpLift onExpr filter) (optExprsCaseSimpLift onExpr grp) ord off lim
  | .unionAll names a b => .unionAll names (a.caseSimpLift onExpr) (b.caseSimpLift onExpr)
end

private theorem itemsCaseSimpLift_names (onExpr : Expr → Expr) :
    ∀ its : List (Expr × String), (itemsCaseSimpLift onExpr its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [itemsCaseSimpLift, itemsCaseSimpLift_names onExpr rest]

private theorem itemListCaseSimpLift_map_nullRow {α : Type} (onExpr : Expr → Expr) :
    ∀ is : List Item,
      (itemListCaseSimpLift onExpr is).map (fun _ => nullRow (α := α)) =
        is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: rest => by simp [itemListCaseSimpLift, itemListCaseSimpLift_map_nullRow onExpr rest]

theorem Select.caseSimpLift_outputNames (onExpr : Expr → Expr) :
    ∀ q : Query, (q.caseSimpLift onExpr).outputNames = q.outputNames
  | .mk .. => by simp [Select.caseSimpLift, Select.outputNames, itemsCaseSimpLift_names]
  | .unionAll .. => by simp [Select.caseSimpLift, Select.outputNames]

section CaseSimpLiftSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
theorem evalExpr_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (e.caseSimpLift onExpr) = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => by simp [Expr.caseSimpLift, hon]
  | .cmp op a b => by
    simp only [Expr.caseSimpLift, hon, evalExpr,
      evalExpr_caseSimpLift hon S grp a, evalExpr_caseSimpLift hon S grp b]
  | .arith op a b => by
    simp only [Expr.caseSimpLift, hon, evalExpr,
      evalExpr_caseSimpLift hon S grp a, evalExpr_caseSimpLift hon S grp b]
  | .and a b => by
    simp only [Expr.caseSimpLift, hon, evalExpr,
      evalExpr_caseSimpLift hon S grp a, evalExpr_caseSimpLift hon S grp b]
  | .or a b => by
    simp only [Expr.caseSimpLift, hon, evalExpr,
      evalExpr_caseSimpLift hon S grp a, evalExpr_caseSimpLift hon S grp b]
  | .not a => by
    simp only [Expr.caseSimpLift, hon, evalExpr, evalExpr_caseSimpLift hon S grp a]
  | .isNull a => by
    simp only [Expr.caseSimpLift, hon, evalExpr, evalExpr_caseSimpLift hon S grp a]
  | .isNotNull a => by
    simp only [Expr.caseSimpLift, hon, evalExpr, evalExpr_caseSimpLift hon S grp a]
  | .caseWhen arms d => by
    simp only [Expr.caseSimpLift, hon, evalExpr,
      evalArms_caseSimpLift hon S grp arms, evalExpr_caseSimpLift hon S grp d]
  | .size a => by
    simp only [Expr.caseSimpLift, hon, evalExpr, evalExpr_caseSimpLift hon S grp a]
  | .abs a => by
    simp only [Expr.caseSimpLift, hon, evalExpr, evalExpr_caseSimpLift hon S grp a]
  | .strPred op a b => by
    simp only [Expr.caseSimpLift, hon, evalExpr,
      evalExpr_caseSimpLift hon S grp a, evalExpr_caseSimpLift hon S grp b]
  | .fn name xs => by
    simp only [Expr.caseSimpLift, hon, evalExpr, evalValues_caseSimpLift hon S grp xs]
  | .agg fn a => by
    simp only [Expr.caseSimpLift, hon, evalExpr]
    congr 1
    apply List.map_congr_left; intro lv _
    exact evalExpr_caseSimpLift hon (S.dropLast ++ [lv]) [] a
  | .exists q => by
    simp only [Expr.caseSimpLift, hon, evalExpr, evalSelect_caseSimpLift hon S q]
  | .sub q => by
    simp only [Expr.caseSimpLift, hon, evalExpr, evalSelect_caseSimpLift hon S q]
  | .array xs => by
    simp only [Expr.caseSimpLift, hon, evalExpr, evalValues_caseSimpLift hon S grp xs]

theorem evalArms_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr),
      evalArms db S grp (armsCaseSimpLift onExpr arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [armsCaseSimpLift, evalArms,
      evalExpr_caseSimpLift hon S grp c, evalExpr_caseSimpLift hon S grp v,
      evalArms_caseSimpLift hon S grp rest]

theorem evalValues_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr,
      evalValues db S grp (exprsCaseSimpLift onExpr xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [exprsCaseSimpLift, evalValues,
      evalExpr_caseSimpLift hon S grp e, evalValues_caseSimpLift hon S grp rest]

theorem evalValueLists_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr),
      evalValueLists db S grp (exprListsCaseSimpLift onExpr xss) = evalValueLists db S grp xss
  | [] => rfl
  | xs :: rest => by
    simp only [exprListsCaseSimpLift, evalValueLists,
      evalValues_caseSimpLift hon S grp xs, evalValueLists_caseSimpLift hon S grp rest]

theorem evalNamedExprs_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S grp (namedExprsCaseSimpLift onExpr xs) = evalNamedExprs db S grp xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [namedExprsCaseSimpLift, evalNamedExprs,
      evalExpr_caseSimpLift hon S grp e, evalNamedExprs_caseSimpLift hon S grp rest]

theorem evalKeyFilters_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S grp (keyFiltersCaseSimpLift onExpr kf) = evalKeyFilters db S grp kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [keyFiltersCaseSimpLift, evalKeyFilters,
      evalExpr_caseSimpLift hon S grp e, evalKeyFilters_caseSimpLift hon S grp rest]

theorem evalItems_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) (grp : List (Level α)) :
    ∀ its : List (Expr × String),
      evalItems db S grp (itemsCaseSimpLift onExpr its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [itemsCaseSimpLift, evalItems,
      evalExpr_caseSimpLift hon S grp e, evalItems_caseSimpLift hon S grp rest]

theorem evalItem_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur (it.caseSimpLift onExpr) = evalItem db S cur it
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp only [Item.caseSimpLift, evalItem, evalSelect_caseSimpLift hon S q]
  | .lateral q => by simp only [Item.caseSimpLift, evalItem, evalSelect_caseSimpLift hon (S ++ [cur]) q]
  | .unnest e => by simp only [Item.caseSimpLift, evalItem, evalExpr_caseSimpLift hon (S ++ [cur]) [] e]
  | .reach et near far tt tk sk => by
    simp only [Item.caseSimpLift, evalItem, evalValues_caseSimpLift hon (S ++ [cur]) [] sk]
  | .minDepthReach et near far tt tk sk => by
    simp only [Item.caseSimpLift, evalItem, evalValues_caseSimpLift hon (S ++ [cur]) [] sk]
  | .recTrail et near far eid tt tk tc md sk sc prior kf => by
    simp only [Item.caseSimpLift, evalItem,
      evalValues_caseSimpLift hon (S ++ [cur]) [] sk,
      evalNamedExprs_caseSimpLift hon (S ++ [cur]) [] sc,
      evalValueLists_caseSimpLift hon (S ++ [cur]) [] prior,
      evalKeyFilters_caseSimpLift hon (S ++ [cur]) [] kf]
  | .magicRecTrail seed et near far eid tt tk tc md kf => by
    simp only [Item.caseSimpLift, evalItem,
      evalSelect_caseSimpLift hon S seed,
      evalKeyFilters_caseSimpLift hon S [] kf]

theorem crossItems_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (itemListCaseSimpLift onExpr is) acc = crossItems db S is acc
  | [], _ => rfl
  | i :: rest, acc => by
    simp only [itemListCaseSimpLift, crossItems]
    have hstep :
        (acc.flatMap fun lv => (evalItem db S lv (i.caseSimpLift onExpr)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_caseSimpLift hon S lv i]
    rw [hstep]
    exact crossItems_caseSimpLift hon S rest _

theorem evalFroms_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (fromsCaseSimpLift onExpr fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [fromsCaseSimpLift, evalFroms]
    have hstep :
        (acc.flatMap fun lv => (evalItem db S lv (i.caseSimpLift onExpr)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_caseSimpLift hon S lv i]
    rw [hstep]
    exact evalFroms_caseSimpLift hon S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [fromsCaseSimpLift, evalFroms]
    have hstep :
        (acc.flatMap fun lv =>
          let ms := (crossItems db S (itemListCaseSimpLift onExpr is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (on.caseSimpLift onExpr))
          if ms.isEmpty then [lv ++ (itemListCaseSimpLift onExpr is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_caseSimpLift hon S is [lv], itemListCaseSimpLift_map_nullRow]
      have hfilt :
          ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (on.caseSimpLift onExpr))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => by
          rw [evalExpr_caseSimpLift hon (S ++ [lv']) [] on]
      rw [hfilt]
    rw [hstep]
    exact evalFroms_caseSimpLift hon S rest _

theorem evalSelect_caseSimpLift {db : Tables α} {onExpr : Expr → Expr}
    (hon : ∀ S grp e, evalExpr db S grp (onExpr e) = evalExpr db S grp e)
    (S : Stack α) :
    ∀ q : Select, evalSelect db S (q.caseSimpLift onExpr) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    rw [Select.caseSimpLift]
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_caseSimpLift hon S froms [[]]]
      exact List.filter_congr fun cur _ => by
        rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
          evalValues_caseSimpLift hon (S ++ [cur]) [] filter]
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [optExprsCaseSimpLift, exprsCaseSimpLift]
          have hkeys :
              (fun cur => evalKeys db (S ++ [cur]) (k.caseSimpLift onExpr :: exprsCaseSimpLift onExpr ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact evalValues_caseSimpLift hon (S ++ [cur]) [] (k :: ks')
          rw [hkeys]
    · intro pr
      exact evalItems_caseSimpLift hon (S ++ [pr.1]) pr.2 items
  | .unionAll names a b => by
    simp only [Select.caseSimpLift, evalSelect,
      evalSelect_caseSimpLift hon S a, evalSelect_caseSimpLift hon S b]
end

end CaseSimpLiftSound

/-! ## Exported Optimization Passes -/

/-- `expr.case-simplify`: bottom-up `CASE WHEN` simplification on `Query`,
unconditionally sound over every `Scalar` instance. -/
def caseSimplify (q : Query) : Query := q.caseSimpLift caseSimpLocal

theorem caseSimplify_outputNames (q : Query) : (caseSimplify q).outputNames = q.outputNames :=
  Select.caseSimpLift_outputNames caseSimpLocal q

theorem caseSimplify_sound {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) (q : Query) :
    evalQuery db (caseSimplify q) = evalQuery db q :=
  evalSelect_caseSimpLift (fun S grp e => evalExpr_caseSimpLocal db S grp e) [] q

/-- Bottom-up `COALESCE` simplification on `Query` for function name `fnName`
(default `"coalesce"`), sound whenever `Scalar.evalFn fnName` implements first-non-null. -/
def coalesceSimplify (fnName : String := "coalesce") (q : Query) : Query :=
  q.caseSimpLift (caseSimpCoalesce fnName)

theorem coalesceSimplify_outputNames (fnName : String) (q : Query) :
    (coalesceSimplify fnName q).outputNames = q.outputNames :=
  Select.caseSimpLift_outputNames (caseSimpCoalesce fnName) q

theorem coalesceSimplify_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (fnName : String)
    (hCoal : ∀ xs : List (Option α), Scalar.evalFn fnName xs = xs.findSome? id)
    (q : Query) :
    evalQuery db (coalesceSimplify fnName q) = evalQuery db q :=
  evalSelect_caseSimpLift (fun S grp e => evalExpr_caseSimpCoalesce db S grp fnName hCoal e) [] q

/-- Combined bottom-up `CASE WHEN` and `COALESCE` simplification on `Query`. -/
def caseAndCoalesceSimplify (fnName : String := "coalesce") (q : Query) : Query :=
  q.caseSimpLift (fun e => caseSimpCoalesce fnName (caseSimpLocal e))

theorem caseAndCoalesceSimplify_outputNames (fnName : String) (q : Query) :
    (caseAndCoalesceSimplify fnName q).outputNames = q.outputNames :=
  Select.caseSimpLift_outputNames (fun e => caseSimpCoalesce fnName (caseSimpLocal e)) q

theorem caseAndCoalesceSimplify_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (fnName : String)
    (hCoal : ∀ xs : List (Option α), Scalar.evalFn fnName xs = xs.findSome? id)
    (q : Query) :
    evalQuery db (caseAndCoalesceSimplify fnName q) = evalQuery db q :=
  evalSelect_caseSimpLift (fun S grp e => by
    rw [evalExpr_caseSimpCoalesce db S grp fnName hCoal, evalExpr_caseSimpLocal]) [] q

end CypherLean.Sql
