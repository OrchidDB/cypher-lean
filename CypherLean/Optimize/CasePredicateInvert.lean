import CypherLean.Optimize.DerivedFlatten
import CypherLean.Optimize.OuterToInner

/-!
# Certified `CASE`-Equality Predicate Inversion (`CasePredicateInvert`)

PostgreSQL cannot invert equality filters over `CASE` expressions such as:

```sql
WHERE (CASE
         WHEN o.kind = 'test' OR o.kind = 'broken' THEN 'not_uploaded'
         WHEN e.episode_id IS NULL THEN 'on_nas'
         WHEN e.status = 'completed' THEN 'processed'
         WHEN e.status = 'rejected' OR e.status = 'failed' THEN 'rejected'
         ELSE 'processing'
       END) = 'rejected'
```

Because the `CASE` stays opaque, Postgres cannot push `e.status IN ('rejected', 'failed')`
to an index scan on `episode`, nor can it convert `LEFT JOIN episode` to `INNER JOIN`.

This pass algebraically inverts `CASE WHEN c₁ THEN v₁ ... ELSE d END = k` (and its
symmetric `k = CASE ...`) under exact SQL three-valued logic whenever every branch
returns a literal comparable to `k` and every guard `cᵢ` is boolean-valued:
- Non-matching arms `vᵢ ≠ k` contribute `negateTruth cᵢ` as top-level `WHERE` conjuncts
  (with `negateTruth (a IS NULL) = a IS NOT NULL`, immediately exposing null-rejecting
  predicates to `outerToInner`!).
- Matching arms `vᵢ = k` contribute `cᵢ ∧ (k IS NOT NULL)`.
- On ungrouped `SELECT`s, any pure `SELECT` projection item identical to the inverted
  `CASE` expression is simplified to the constant literal `k`.

Main theorems (zero `sorry`):
- `casePredicateInvert_sound`: exact preservation of `evalQuery db` (rows,
  multiplicities, and order) on every database.
- `casePredicateInvert_outputNames`: output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Boolean-valued expressions and exact 3VL truth negation -/

/-- Expressions whose evaluation (and that of any `.and`/`.or` subterms) under any
`Scalar α` is guaranteed to be either `none` (SQL NULL) or `some (Scalar.ofBool b)`. -/
def isBoolValued : Expr → Bool
  | .lit (.bool _) => true
  | .isNull _ => true
  | .isNotNull _ => true
  | .cmp _ _ _ => true
  | .strPred _ _ _ => true
  | .not _ => true
  | .and a b => isBoolValued a && isBoolValued b
  | .or a b => isBoolValued a && isBoolValued b
  | .exists _ => true
  | _ => false

/-- Exact 3VL negation of `isTrue`: for every `isBoolValued e`,
`isTrue (evalExpr (negateTruth e)) = !(isTrue (evalExpr e))`. -/
def negateTruth : Expr → Expr
  | .isNull a => .isNotNull a
  | .isNotNull a => .isNull a
  | .or a b => .and (negateTruth a) (negateTruth b)
  | .and a b => .or (negateTruth a) (negateTruth b)
  | e => .or (.not e) (.isNull e)

/-! ## Literal equality classification -/

/-- Decides whether two literals are definitely equal (`some true`) or definitely
distinct (`some false`) under every `Scalar α` instance. -/
def litEqClass : GraphIR.Lit → GraphIR.Lit → Option Bool
  | .string s₁, .string s₂ => some (s₁ == s₂)
  | .int i₁, .int i₂ => some (i₁ == i₂)
  | .bool b₁, .bool b₂ => some (b₁ == b₂)
  | .null, _ => some false
  | _, .null => some false
  | _, _ => none

/-! ## `CASE`-equality inversion -/

private def armsValid (k : GraphIR.Lit) : List (Expr × Expr) → Bool
  | [] => true
  | (c, .lit vl) :: rest => isBoolValued c && (litEqClass vl k).isSome && armsValid k rest
  | _ => false

private def hasMatchingArm (k : GraphIR.Lit) (arms : List (Expr × Expr)) (dl : GraphIR.Lit) : Bool :=
  arms.any (fun | (_, .lit vl) => litEqClass vl k == some true | _ => false) ||
  litEqClass dl k == some true

/-- Build the inverted predicate for `CASE arms ELSE (.lit dl) END = .lit k`. -/
def invertCaseArms (k : GraphIR.Lit) (dl : GraphIR.Lit) : List (Expr × Expr) → Expr
  | [] =>
    if litEqClass dl k == some true then .isNotNull (.lit k) else .lit (.bool false)
  | (c, .lit vl) :: rest =>
    if litEqClass vl k == some true then
      if hasMatchingArm k rest dl then
        .or (.and c (.isNotNull (.lit k))) (.and (negateTruth c) (invertCaseArms k dl rest))
      else
        .and c (.isNotNull (.lit k))
    else
      if hasMatchingArm k rest dl then
        .and (negateTruth c) (invertCaseArms k dl rest)
      else
        .lit (.bool false)
  | _ :: _ => .lit (.bool false)

/-- Invert `CASE arms ELSE d END = .lit k` when all conditions are boolean-valued
and all branch results are literals decidably equal or distinct from `k`. -/
def invertCaseEq (arms : List (Expr × Expr)) (d : Expr) (k : GraphIR.Lit) : Option Expr :=
  match d with
  | .lit dl =>
    if !arms.isEmpty && armsValid k arms && (litEqClass dl k).isSome then
      some (invertCaseArms k dl arms)
    else none
  | _ => none

/-- Rewrite one `WHERE` filter conjunct, returning the replacement conjunct list
and an optional `(caseExpr, lit)` binding for projection constant substitution. -/
def invertFilterConjunct : Expr → List Expr × Option (Expr × GraphIR.Lit)
  | e@(.cmp .eq c@(.caseWhen arms d) (.lit k)) =>
    match invertCaseEq arms d k with
    | some inv => (splitAnd inv, if exprPure c then some (c, k) else none)
    | none => ([e], none)
  | e@(.cmp .eq (.lit k) c@(.caseWhen arms d)) =>
    match invertCaseEq arms d k with
    | some inv => (splitAnd inv, if exprPure c then some (c, k) else none)
    | none => ([e], none)
  | e => ([e], none)

def invertFilters : List Expr → List Expr × List (Expr × GraphIR.Lit)
  | [] => ([], [])
  | f :: fs =>
    let (f', b?) := invertFilterConjunct f
    let (fs', bs) := invertFilters fs
    (f' ++ fs', match b? with | some b => b :: bs | none => bs)

private def substCaseItem (bindings : List (Expr × GraphIR.Lit)) (item : Expr × String) :
    Expr × String :=
  match bindings.find? (fun (ce, _) => exprEq ce item.1) with
  | some (_, k) => (.lit k, item.2)
  | none => item

/-- Apply `CASE`-equality inversion to one `Select`. -/
def casePredicateInvertSelect (_lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let (filter', bindings) := invertFilters filter
    let items' := match grp with
      | none => items.map (substCaseItem bindings)
      | some _ => items
    .mk d items' froms filter' grp ord off lim
  | q@(.unionAll ..) => q

/-- Bottom-up `CASE`-equality predicate inversion across the entire query. -/
def casePredicateInvert (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) casePredicateInvertSelect 0

theorem casePredicateInvertSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (casePredicateInvertSelect lvl q).outputNames = q.outputNames
  | .mk _ items _ _ grp _ _ _ => by
    simp only [casePredicateInvertSelect, Select.outputNames]
    cases grp with
    | none =>
      simp only [List.map_map]
      congr 1; funext p; simp [substCaseItem]; split <;> rfl
    | some _ => rfl
  | .unionAll .. => rfl

theorem casePredicateInvert_outputNames (q : Query) :
    (casePredicateInvert q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ casePredicateInvertSelect_outputNames 0 q

/-! ## Semantic soundness proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem isTrue_andCell (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  simp only [andCell, isTrue]
  cases ha : truthOf a with
  | none =>
    cases hb : truthOf b with
    | none => simp [and3, boolCell, truthOf]
    | some bb => cases bb <;> simp [and3, boolCell, truthOf, Scalar.truth_ofBool]
  | some ba =>
    cases ba <;> cases hb : truthOf b with
    | none => simp [and3, boolCell, truthOf, Scalar.truth_ofBool]
    | some bb => cases bb <;> simp [and3, boolCell, truthOf, Scalar.truth_ofBool]

private theorem isTrue_orCell (a b : Option α) :
    isTrue (orCell a b) = (isTrue a || isTrue b) := by
  simp only [orCell, isTrue]
  cases ha : truthOf a with
  | none =>
    cases hb : truthOf b with
    | none => simp [or3, boolCell, truthOf]
    | some bb => cases bb <;> simp [or3, boolCell, truthOf, Scalar.truth_ofBool]
  | some ba =>
    cases ba <;> cases hb : truthOf b with
    | none => simp [or3, boolCell, truthOf, Scalar.truth_ofBool]
    | some bb => cases bb <;> simp [or3, boolCell, truthOf, Scalar.truth_ofBool]

private theorem isTrue_boolCell (b : Option Bool) :
    isTrue (boolCell b : Option α) = (b == some true) := by
  cases b with
  | none => simp [boolCell, isTrue, truthOf]
  | some v => simp [boolCell, isTrue, truthOf, Scalar.truth_ofBool]

private theorem evalExpr_isBoolValued (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e, isBoolValued e = true →
      evalExpr db S grp e = none ∨ ∃ b, evalExpr db S grp e = some (Scalar.ofBool b)
  | .lit (.bool b), _ => .inr ⟨b, by simp [evalExpr, Scalar.ofLit_bool]⟩
  | .isNull a, _ => .inr ⟨(evalExpr db S grp a).isNone, rfl⟩
  | .isNotNull a, _ => .inr ⟨(evalExpr db S grp a).isSome, rfl⟩
  | .cmp op a b, _ => by
    simp only [evalExpr]
    cases evalExpr db S grp a with
    | none => exact .inl rfl
    | some va =>
      cases evalExpr db S grp b with
      | none => exact .inl rfl
      | some vb =>
        cases op <;> simp only [cmpCell, cmpVal]
        · exact .inr ⟨_, rfl⟩
        · exact .inr ⟨_, rfl⟩
        · cases Scalar.compare va vb with | none => exact .inl rfl | some _ => exact .inr ⟨_, rfl⟩
        · cases Scalar.compare va vb with | none => exact .inl rfl | some _ => exact .inr ⟨_, rfl⟩
        · cases Scalar.compare va vb with | none => exact .inl rfl | some _ => exact .inr ⟨_, rfl⟩
        · cases Scalar.compare va vb with | none => exact .inl rfl | some _ => exact .inr ⟨_, rfl⟩
  | .strPred op a b, _ => by
    simp only [evalExpr]
    cases evalExpr db S grp a with
    | none => exact .inl rfl
    | some va =>
      cases evalExpr db S grp b with
      | none => exact .inl rfl
      | some vb =>
        simp only [strPredCell]
        cases Scalar.strPred _ va vb with | none => exact .inl rfl | some _ => exact .inr ⟨_, rfl⟩
  | .not a, _ => by
    simp only [evalExpr, notCell, boolCell]
    cases not3 (truthOf (evalExpr db S grp a)) with
    | none => exact .inl rfl
    | some b => exact .inr ⟨b, rfl⟩
  | .and a b, _ => by
    simp only [evalExpr, andCell, boolCell]
    cases and3 (truthOf (evalExpr db S grp a)) (truthOf (evalExpr db S grp b)) with
    | none => exact .inl rfl
    | some v => exact .inr ⟨v, rfl⟩
  | .or a b, _ => by
    simp only [evalExpr, orCell, boolCell]
    cases or3 (truthOf (evalExpr db S grp a)) (truthOf (evalExpr db S grp b)) with
    | none => exact .inl rfl
    | some v => exact .inr ⟨v, rfl⟩
  | .exists q, _ => .inr ⟨!(evalSelect db S q).isEmpty, rfl⟩

private theorem isTrue_or_not_isNull (db : Tables α) (S : Stack α) (grp : List (Level α))
    (e : Expr) (hb : isBoolValued e = true) :
    isTrue (evalExpr db S grp (.or (.not e) (.isNull e))) = !(isTrue (evalExpr db S grp e)) := by
  simp only [evalExpr, isTrue_orCell, notCell, isTrue_boolCell, isTrue_ofBool]
  rcases evalExpr_isBoolValued db S grp e hb with hnone | ⟨b, hsome⟩
  · simp [hnone, isTrue, truthOf, not3]
  · cases b <;> simp [hsome, isTrue, truthOf, Scalar.truth_ofBool, not3]

private theorem isTrue_negateTruth (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e, isBoolValued e = true →
      isTrue (evalExpr db S grp (negateTruth e)) = !(isTrue (evalExpr db S grp e))
  | .isNull a, _ => by
    simp only [negateTruth, evalExpr, isTrue_ofBool]
    cases evalExpr db S grp a <;> rfl
  | .isNotNull a, _ => by
    simp only [negateTruth, evalExpr, isTrue_ofBool]
    cases evalExpr db S grp a <;> rfl
  | .or a b, h => by
    simp only [isBoolValued, Bool.and_eq_true] at h
    simp only [negateTruth, evalExpr, isTrue_andCell, isTrue_orCell,
      isTrue_negateTruth db S grp a h.1, isTrue_negateTruth db S grp b h.2, Bool.not_or]
  | .and a b, h => by
    simp only [isBoolValued, Bool.and_eq_true] at h
    simp only [negateTruth, evalExpr, isTrue_orCell, isTrue_andCell,
      isTrue_negateTruth db S grp a h.1, isTrue_negateTruth db S grp b h.2, Bool.not_and]
  | .lit (.bool b), h => isTrue_or_not_isNull db S grp (.lit (.bool b)) h
  | .cmp op a b, h => isTrue_or_not_isNull db S grp (.cmp op a b) h
  | .strPred op a b, h => isTrue_or_not_isNull db S grp (.strPred op a b) h
  | .not a, h => isTrue_or_not_isNull db S grp (.not a) h
  | .exists q, h => isTrue_or_not_isNull db S grp (.exists q) h

private theorem litEqClass_true_eq {v k : GraphIR.Lit} (h : litEqClass v k = some true) :
    v = k := by
  cases v <;> cases k <;> simp [litEqClass] at h <;> subst h <;> rfl

private theorem isTrue_cmpCell_litEqClass_false {v k : GraphIR.Lit}
    (h : litEqClass v k = some false) :
    isTrue (cmpCell .eq (Scalar.ofLit v : Option α) (Scalar.ofLit k)) = false := by
  rw [Bool.eq_false_iff]
  intro ht
  obtain ⟨x, hv, hk⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht
  cases v <;> cases k <;> simp [litEqClass] at h
  · rw [Scalar.ofLit_null] at hv; cases hv
  · rw [Scalar.ofLit_null] at hv; cases hv
  · rw [Scalar.ofLit_null] at hv; cases hv
  · rw [Scalar.ofLit_null] at hv; cases hv
  · rw [Scalar.ofLit_null] at hv; cases hv
  · rw [Scalar.ofLit_null] at hk; cases hk
  · rename_i b₁ b₂
    rw [Scalar.ofLit_bool] at hv hk
    have hEq : (Scalar.ofBool b₁ : α) = Scalar.ofBool b₂ := Option.some.inj (hv.trans hk.symm)
    have ht' := congrArg Scalar.truth hEq
    simp only [Scalar.truth_ofBool] at ht'
    exact h (Option.some.inj ht')
  · rw [Scalar.ofLit_null] at hk; cases hk
  · exact h (Scalar.ofLit_int_inj _ _ x hv hk)
  · rw [Scalar.ofLit_null] at hk; cases hk
  · rw [Scalar.ofLit_null] at hk; cases hk
  · exact h (Scalar.ofLit_string_inj _ _ x hv hk)

private theorem isTrue_cmpCell_self_eq_isSome (v : Option α) :
    isTrue (cmpCell .eq v v) = v.isSome := by
  cases v <;> simp [cmpCell, cmpVal, isTrue, truthOf, Scalar.truth_ofBool]

private theorem isTrue_case_noMatch (db : Tables α) (S : Stack α) (k dl : GraphIR.Lit) :
    ∀ (arms : List (Expr × Expr)),
      armsValid k arms = true →
      (litEqClass dl k).isSome = true →
      hasMatchingArm k arms dl = false →
      isTrue (cmpCell .eq (caseCell (evalArms db S [] arms) (Scalar.ofLit dl)) (Scalar.ofLit k)) = false
  | [], _, hdl, hnom => by
    simp only [evalArms, caseCell]
    simp only [hasMatchingArm, List.any_nil, Bool.false_or, beq_eq_false_iff_ne] at hnom
    cases hc : litEqClass dl k with
    | none => simp [hc] at hdl
    | some b =>
      cases b
      · exact isTrue_cmpCell_litEqClass_false hc
      · exact absurd hc hnom
  | (c, v) :: rest, hval, hdl, hnom => by
    cases v with
    | lit vl =>
      simp only [armsValid, Bool.and_eq_true] at hval
      simp only [hasMatchingArm, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnom
      simp only [evalArms, caseCell]
      split
      · cases hc : litEqClass vl k with
        | none => simp [hc] at hval
        | some b =>
          cases b
          · exact isTrue_cmpCell_litEqClass_false hc
          · exact absurd hc hnom.1.1
      · exact isTrue_case_noMatch db S k dl rest hval.2 hdl
          (by simp [hasMatchingArm, hnom.1.2, hnom.2])
    | _ => simp [armsValid] at hval

private theorem isTrue_invertCaseArms (db : Tables α) (S : Stack α) (k dl : GraphIR.Lit) :
    ∀ (arms : List (Expr × Expr)),
      armsValid k arms = true →
      (litEqClass dl k).isSome = true →
      isTrue (evalExpr db S [] (invertCaseArms k dl arms)) =
        isTrue (cmpCell .eq (caseCell (evalArms db S [] arms) (Scalar.ofLit dl)) (Scalar.ofLit k))
  | [], _, hdl => by
    simp only [invertCaseArms, evalArms, caseCell]
    cases hc : litEqClass dl k with
    | none => simp [hc] at hdl
    | some b =>
      cases b
      · simp [evalExpr, Scalar.ofLit_bool, isTrue_ofBool, isTrue_cmpCell_litEqClass_false hc]
      · obtain rfl := litEqClass_true_eq hc
        simp [evalExpr, isTrue_ofBool, isTrue_cmpCell_self_eq_isSome]
  | (c, v) :: rest, hval, hdl => by
    cases v with
    | lit vl =>
      simp only [armsValid, Bool.and_eq_true] at hval
      have hcBool := hval.1.1
      have hvlSome := hval.1.2
      have hrestVal := hval.2
      have ih := isTrue_invertCaseArms db S k dl rest hrestVal hdl
      simp only [invertCaseArms, evalArms, caseCell]
      cases hvc : litEqClass vl k with
      | none => simp [hvc] at hvlSome
      | some b =>
        cases b
        · -- Non-matching arm: litEqClass vl k = some false
          simp only [hvc, beq_iff_eq, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
          have hfalse := isTrue_cmpCell_litEqClass_false (α := α) hvc
          cases hrem : hasMatchingArm k rest dl with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
            split
            · exact hfalse.symm
            · exact (isTrue_case_noMatch db S k dl rest hrestVal hdl hrem).symm
          | true =>
            simp only [↓reduceIte, evalExpr, isTrue_andCell, isTrue_negateTruth db S [] c hcBool, ih]
            cases ht : isTrue (evalExpr db S [] c) with
            | true => simp [hfalse]
            | false => simp
        · -- Matching arm: litEqClass vl k = some true
          obtain rfl := litEqClass_true_eq hvc
          simp only [hvc, beq_self_eq_true, ↓reduceIte]
          cases hrem : hasMatchingArm vl rest dl with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, isTrue_andCell, isTrue_ofBool]
            cases ht : isTrue (evalExpr db S [] c) with
            | true => simp [isTrue_cmpCell_self_eq_isSome]
            | false => simp [isTrue_case_noMatch db S vl dl rest hrestVal hdl hrem]
          | true =>
            simp only [↓reduceIte, evalExpr, isTrue_orCell, isTrue_andCell, isTrue_ofBool,
              isTrue_negateTruth db S [] c hcBool, ih]
            cases ht : isTrue (evalExpr db S [] c) with
            | true => simp [isTrue_cmpCell_self_eq_isSome]
            | false => simp
    | _ => simp [armsValid] at hval

private theorem isTrue_invertCaseEq (db : Tables α) (S : Stack α)
    {arms : List (Expr × Expr)} {d : Expr} {k : GraphIR.Lit} {inv : Expr}
    (h : invertCaseEq arms d k = some inv) :
    isTrue (evalExpr db S [] inv) =
      isTrue (evalExpr db S [] (.cmp .eq (.caseWhen arms d) (.lit k))) := by
  unfold invertCaseEq at h
  cases d with
  | lit dl =>
    simp only [Bool.and_eq_true] at h
    split at h
    · rename_i hcond
      cases h
      exact isTrue_invertCaseArms db S k dl arms hcond.1.2 hcond.2
    · cases h
  | _ => cases h

private theorem holdsAll_splitAnd (db : Tables α) (S : Stack α) :
    ∀ e, holdsAll db S (splitAnd e) = isTrue (evalExpr db S [] e)
  | .and a b => by
    simp only [splitAnd, holdsAll_append, holdsAll_splitAnd db S a, holdsAll_splitAnd db S b,
      evalExpr, isTrue_andCell]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .or _ _ | .not _ | .isNull _ | .isNotNull _
  | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _ | .fn _ _ | .countStar | .agg _ _
  | .exists _ | .sub _ | .array _ => by
    simp [splitAnd, holdsAll]

private theorem invertFilterConjunct_sound (db : Tables α) (S : Stack α) (f : Expr) :
    let (fs', b?) := invertFilterConjunct f
    holdsAll db S fs' = isTrue (evalExpr db S [] f) ∧
    (∀ ce k, b? = some (ce, k) →
      exprPure ce = true ∧ (holdsAll db S fs' = true → evalExpr db S [] ce = Scalar.ofLit k)) := by
  match f with
  | .cmp .eq (.caseWhen arms d) (.lit k) =>
    simp only [invertFilterConjunct]
    cases hinv : invertCaseEq arms d k with
    | none => simp [holdsAll]
    | some inv =>
      simp only [holdsAll_splitAnd, isTrue_invertCaseEq db S hinv]
      refine ⟨trivial, ?_⟩
      intro ce k' hb
      split at hb
      · rename_i hpure
        cases hb
        refine ⟨hpure, fun htrue => ?_⟩
        obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp htrue
        exact hx1.trans hx2.symm
      · cases hb
  | .cmp .eq (.lit k) (.caseWhen arms d) =>
    simp only [invertFilterConjunct]
    cases hinv : invertCaseEq arms d k with
    | none => simp [holdsAll]
    | some inv =>
      simp only [holdsAll_splitAnd, isTrue_invertCaseEq db S hinv]
      have hcomm : isTrue (evalExpr db S [] (.cmp .eq (.caseWhen arms d) (.lit k))) =
          isTrue (evalExpr db S [] (.cmp .eq (.lit k) (.caseWhen arms d))) := by
        simp only [evalExpr, cmpCell_eq_comm]
      refine ⟨hcomm, ?_⟩
      intro ce k' hb
      split at hb
      · rename_i hpure
        cases hb
        refine ⟨hpure, fun htrue => ?_⟩
        obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp htrue
        exact hx1.trans hx2.symm
      · cases hb
  | .col _ _ _ | .lit _ | .arith _ _ _ | .and _ _ | .or _ _ | .not _ | .isNull _ | .isNotNull _
  | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _ | .fn _ _ | .countStar | .agg _ _
  | .exists _ | .sub _ | .array _
  | .cmp .ne _ _ | .cmp .lt _ _ | .cmp .le _ _ | .cmp .gt _ _ | .cmp .ge _ _
  | .cmp .eq (.col _ _ _) _ | .cmp .eq (.cmp _ _ _) _ | .cmp .eq (.arith _ _ _) _
  | .cmp .eq (.and _ _) _ | .cmp .eq (.or _ _) _ | .cmp .eq (.not _) _
  | .cmp .eq (.isNull _) _ | .cmp .eq (.isNotNull _) _ | .cmp .eq (.size _) _
  | .cmp .eq (.abs _) _ | .cmp .eq (.strPred _ _ _) _ | .cmp .eq (.fn _ _) _
  | .cmp .eq .countStar _ | .cmp .eq (.agg _ _) _ | .cmp .eq (.exists _) _
  | .cmp .eq (.sub _) _ | .cmp .eq (.array _) _
  | .cmp .eq (.lit _) (.col _ _ _) | .cmp .eq (.lit _) (.lit _) | .cmp .eq (.lit _) (.cmp _ _ _)
  | .cmp .eq (.lit _) (.arith _ _ _) | .cmp .eq (.lit _) (.and _ _) | .cmp .eq (.lit _) (.or _ _)
  | .cmp .eq (.lit _) (.not _) | .cmp .eq (.lit _) (.isNull _) | .cmp .eq (.lit _) (.isNotNull _)
  | .cmp .eq (.lit _) (.size _) | .cmp .eq (.lit _) (.abs _) | .cmp .eq (.lit _) (.strPred _ _ _)
  | .cmp .eq (.lit _) (.fn _ _) | .cmp .eq (.lit _) .countStar | .cmp .eq (.lit _) (.agg _ _)
  | .cmp .eq (.lit _) (.exists _) | .cmp .eq (.lit _) (.sub _) | .cmp .eq (.lit _) (.array _)
  | .cmp .eq (.caseWhen _ _) (.col _ _ _) | .cmp .eq (.caseWhen _ _) (.cmp _ _ _)
  | .cmp .eq (.caseWhen _ _) (.arith _ _ _) | .cmp .eq (.caseWhen _ _) (.and _ _)
  | .cmp .eq (.caseWhen _ _) (.or _ _) | .cmp .eq (.caseWhen _ _) (.not _)
  | .cmp .eq (.caseWhen _ _) (.isNull _) | .cmp .eq (.caseWhen _ _) (.isNotNull _)
  | .cmp .eq (.caseWhen _ _) (.caseWhen _ _) | .cmp .eq (.caseWhen _ _) (.size _)
  | .cmp .eq (.caseWhen _ _) (.abs _) | .cmp .eq (.caseWhen _ _) (.strPred _ _ _)
  | .cmp .eq (.caseWhen _ _) (.fn _ _) | .cmp .eq (.caseWhen _ _) .countStar
  | .cmp .eq (.caseWhen _ _) (.agg _ _) | .cmp .eq (.caseWhen _ _) (.exists _)
  | .cmp .eq (.caseWhen _ _) (.sub _) | .cmp .eq (.caseWhen _ _) (.array _) =>
    simp [invertFilterConjunct, holdsAll]

private theorem invertFilters_sound (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr,
      let (fs', bs) := invertFilters fs
      holdsAll db S fs' = holdsAll db S fs ∧
      (∀ ce k, (ce, k) ∈ bs →
        exprPure ce = true ∧ (holdsAll db S fs' = true → evalExpr db S [] ce = Scalar.ofLit k))
  | [] => by simp [invertFilters, holdsAll]
  | f :: rest => by
    simp only [invertFilters]
    have hf := invertFilterConjunct_sound db S f
    have hr := invertFilters_sound db S rest
    rcases h1 : invertFilterConjunct f with ⟨f', b?⟩
    rcases h2 : invertFilters rest with ⟨rest', bs⟩
    rw [h1] at hf; rw [h2] at hr
    dsimp only at hf hr ⊢
    refine ⟨by rw [holdsAll_append, hf.1, hr.1]; rfl, ?_⟩
    intro ce k hmem
    cases b? with
    | none =>
      have ⟨hp, heq⟩ := hr.2 ce k hmem
      exact ⟨hp, fun htrue => by rw [holdsAll_append, Bool.and_eq_true] at htrue; exact heq htrue.2⟩
    | some b =>
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have ⟨hp, heq⟩ := hf.2 ce k rfl
        exact ⟨hp, fun htrue => by rw [holdsAll_append, Bool.and_eq_true] at htrue; exact heq htrue.1⟩
      · have ⟨hp, heq⟩ := hr.2 ce k hmem'
        exact ⟨hp, fun htrue => by rw [holdsAll_append, Bool.and_eq_true] at htrue; exact heq htrue.2⟩

mutual
private theorem evalExpr_pure_grp (db : Tables α) (S : Stack α) (g₁ g₂ : List (Level α)) :
    ∀ e, exprPure e = true → evalExpr db S g₁ e = evalExpr db S g₂ e
  | .col _ _ _, _ | .lit _, _ => rfl
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [exprPure, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_pure_grp db S g₁ g₂ a h.1, evalExpr_pure_grp db S g₁ g₂ b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [exprPure] at h
    simp only [evalExpr, evalExpr_pure_grp db S g₁ g₂ a h]
  | .caseWhen arms d, h => by
    simp only [exprPure, Bool.and_eq_true] at h
    simp only [evalExpr, evalArms_pure_grp db S g₁ g₂ arms h.1, evalExpr_pure_grp db S g₁ g₂ d h.2]
  | .fn _ args, h | .array args, h => by
    simp only [exprPure] at h
    simp only [evalExpr, evalValues_pure_grp db S g₁ g₂ args h]
  | .countStar, h | .agg _ _, h | .exists _, h | .sub _, h => by simp [exprPure] at h

private theorem evalValues_pure_grp (db : Tables α) (S : Stack α) (g₁ g₂ : List (Level α)) :
    ∀ es, exprsPure es = true → evalValues db S g₁ es = evalValues db S g₂ es
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsPure, Bool.and_eq_true] at h
    simp only [evalValues, evalExpr_pure_grp db S g₁ g₂ e h.1, evalValues_pure_grp db S g₁ g₂ rest h.2]

private theorem evalArms_pure_grp (db : Tables α) (S : Stack α) (g₁ g₂ : List (Level α)) :
    ∀ arms, armsPure arms = true → evalArms db S g₁ arms = evalArms db S g₂ arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [armsPure, Bool.and_eq_true] at h
    simp only [evalArms, evalExpr_pure_grp db S g₁ g₂ c h.1.1,
      evalExpr_pure_grp db S g₁ g₂ v h.1.2, evalArms_pure_grp db S g₁ g₂ rest h.2]
end

private theorem evalItems_substCaseItem (db : Tables α) (S : Stack α) (grp : List (Level α))
    (bs : List (Expr × GraphIR.Lit))
    (hbs : ∀ ce k, (ce, k) ∈ bs → exprPure ce = true ∧ evalExpr db S [] ce = Scalar.ofLit k)
    (items : List (Expr × String)) :
    evalItems db S grp (items.map (substCaseItem bs)) = evalItems db S grp items := by
  induction items with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, evalItems, ih]
    congr 1
    simp only [substCaseItem]
    cases hfind : bs.find? (fun x => exprEq x.1 p.1) with
    | none => rfl
    | some ck =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : exprEq ck.1 p.1 = true := by simpa using List.find?_some hfind
      have heq := exprEq_eq _ _ hpred
      have ⟨hpure, hval⟩ := hbs ck.1 ck.2 hmem
      simp only [evalExpr]
      rw [← heq, evalExpr_pure_grp db S grp [] ck.1 hpure, hval]

theorem casePredicateInvertSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (casePredicateInvertSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [casePredicateInvertSelect]
    have hfilt : (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (invertFilters filter).1) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv _
      exact (invertFilters_sound db (S ++ [lv]) filter).1
    cases grp with
    | none =>
      unfold evalSelect
      dsimp only
      rw [hfilt]
      have hmap : (((evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter)).map
            fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 (items.map (substCaseItem (invertFilters filter).2))) =
          (((evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter)).map
            fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro lv hlv
        have htrue : holdsAll db (S ++ [lv]) filter = true := (List.mem_filter.mp hlv).2
        have hs := invertFilters_sound db (S ++ [lv]) filter
        have htrue' : holdsAll db (S ++ [lv]) (invertFilters filter).1 = true := hs.1.trans htrue
        exact evalItems_substCaseItem db (S ++ [lv]) [lv] (invertFilters filter).2
          (fun ce k hmem => let ⟨hp, hv⟩ := hs.2 ce k hmem; ⟨hp, hv htrue'⟩) items
      rw [hmap]
    | some ks =>
      unfold evalSelect
      dsimp only
      rw [hfilt]

/-- **`casePredicateInvert_sound`**: `CASE`-equality predicate inversion preserves
`evalQuery db` (rows, multiplicities, and order) on every database. -/
theorem casePredicateInvert_sound (db : Tables α) (q : Query) :
    evalQuery db (casePredicateInvert q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (casePredicateInvertSelect_sound db) [] q

end Soundness
end CypherLean.Sql
