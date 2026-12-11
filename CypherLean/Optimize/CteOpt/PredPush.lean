import CypherLean.Optimize.CteOpt.Base

namespace CypherLean.Sql

open CypherLean

/-! ## Section 5: Pass 3 — `pred.pushdown-cte` (`pushPredIntoCte`) -/

mutual
def ctePureColPred (lvl pos : Nat) : Expr → Bool
  | .col l p _ => decide (l = lvl ∧ p = pos)
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      ctePureColPred lvl pos a && ctePureColPred lvl pos b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => ctePureColPred lvl pos a
  | .caseWhen arms e => ctePureColPredPairs lvl pos arms && ctePureColPred lvl pos e
  | .fn _ xs | .array xs => ctePureColPredList lvl pos xs
  | .countStar | .agg .. | .exists .. | .sub .. => false

def ctePureColPredList (lvl pos : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => ctePureColPred lvl pos e && ctePureColPredList lvl pos rest

def ctePureColPredPairs (lvl pos : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => ctePureColPred lvl pos c && ctePureColPred lvl pos v && ctePureColPredPairs lvl pos rest
end

mutual
def cteRetargetExpr (dstLvl dstPos : Nat) : Expr → Expr
  | .col _ _ c => .col dstLvl dstPos c
  | .lit v => .lit v
  | .cmp op a b => .cmp op (cteRetargetExpr dstLvl dstPos a) (cteRetargetExpr dstLvl dstPos b)
  | .arith op a b => .arith op (cteRetargetExpr dstLvl dstPos a) (cteRetargetExpr dstLvl dstPos b)
  | .and a b => .and (cteRetargetExpr dstLvl dstPos a) (cteRetargetExpr dstLvl dstPos b)
  | .or a b => .or (cteRetargetExpr dstLvl dstPos a) (cteRetargetExpr dstLvl dstPos b)
  | .not a => .not (cteRetargetExpr dstLvl dstPos a)
  | .isNull a => .isNull (cteRetargetExpr dstLvl dstPos a)
  | .isNotNull a => .isNotNull (cteRetargetExpr dstLvl dstPos a)
  | .caseWhen arms e => .caseWhen (cteRetargetExprPairs dstLvl dstPos arms) (cteRetargetExpr dstLvl dstPos e)
  | .size a => .size (cteRetargetExpr dstLvl dstPos a)
  | .abs a => .abs (cteRetargetExpr dstLvl dstPos a)
  | .strPred op a b => .strPred op (cteRetargetExpr dstLvl dstPos a) (cteRetargetExpr dstLvl dstPos b)
  | .fn n xs => .fn n (cteRetargetExprList dstLvl dstPos xs)
  | .countStar => .countStar
  | .agg fn a => .agg fn a
  | .exists q => .exists q
  | .sub q => .sub q
  | .array xs => .array (cteRetargetExprList dstLvl dstPos xs)

def cteRetargetExprList (dstLvl dstPos : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => cteRetargetExpr dstLvl dstPos e :: cteRetargetExprList dstLvl dstPos rest

def cteRetargetExprPairs (dstLvl dstPos : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
      (cteRetargetExpr dstLvl dstPos c, cteRetargetExpr dstLvl dstPos v) ::
      cteRetargetExprPairs dstLvl dstPos rest
end

mutual
theorem cteEvalExpr_pure_retarget {α : Type} [Scalar α] [DecidableEq α]
    (db₁ db₂ : Tables α) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α))
    (lvl pos dstLvl dstPos : Nat)
    (hrow : S₁[lvl]?.bind (·[pos]?) = S₂[dstLvl]?.bind (·[dstPos]?)) :
    ∀ e : Expr, ctePureColPred lvl pos e = true →
      evalExpr db₁ S₁ grp₁ e = evalExpr db₂ S₂ grp₂ (cteRetargetExpr dstLvl dstPos e)
  | .col l p c, h => by
    simp only [ctePureColPred, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    have hlc : ∀ (S : Stack α) (lvIdx colIdx : Nat),
        lookupCol S lvIdx colIdx c = (S[lvIdx]?.bind (·[colIdx]?)).bind (· c) := by
      intro S lvIdx colIdx
      unfold lookupCol
      cases S[lvIdx]? with
      | none => rfl
      | some lv => cases h : lv[colIdx]? <;> simp [Option.bind, h]
    simp only [cteRetargetExpr, evalExpr, hlc, hrow]
  | .lit _, _ => rfl
  | .cmp _ a b, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow a h.1,
        cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow b h.2]
  | .arith _ a b, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow a h.1,
        cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow b h.2]
  | .and a b, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow a h.1,
        cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow b h.2]
  | .or a b, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow a h.1,
        cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow b h.2]
  | .not a, h => by
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow a h]
  | .isNull a, h => by
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow a h]
  | .isNotNull a, h => by
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow a h]
  | .caseWhen arms d, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalArms_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow arms h.1,
        cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow d h.2]
  | .size a, h => by
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow a h]
  | .abs a, h => by
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow a h]
  | .strPred _ a b, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow a h.1,
        cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow b h.2]
  | .fn _ xs, h => by
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalValues_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow xs h]
  | .array xs, h => by
    simp only [cteRetargetExpr, evalExpr]
    rw [cteEvalValues_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow xs h]
  | .countStar, h | .agg .., h | .exists .., h | .sub .., h => by simp [ctePureColPred] at h

theorem cteEvalValues_pure_retarget {α : Type} [Scalar α] [DecidableEq α]
    (db₁ db₂ : Tables α) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α))
    (lvl pos dstLvl dstPos : Nat)
    (hrow : S₁[lvl]?.bind (·[pos]?) = S₂[dstLvl]?.bind (·[dstPos]?)) :
    ∀ xs : List Expr, ctePureColPredList lvl pos xs = true →
      evalValues db₁ S₁ grp₁ xs = evalValues db₂ S₂ grp₂ (cteRetargetExprList dstLvl dstPos xs)
  | [], _ => rfl
  | e :: rest, h => by
    simp only [ctePureColPredList, Bool.and_eq_true] at h
    simp only [cteRetargetExprList, evalValues]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow e h.1,
        cteEvalValues_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow rest h.2]

theorem cteEvalArms_pure_retarget {α : Type} [Scalar α] [DecidableEq α]
    (db₁ db₂ : Tables α) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α))
    (lvl pos dstLvl dstPos : Nat)
    (hrow : S₁[lvl]?.bind (·[pos]?) = S₂[dstLvl]?.bind (·[dstPos]?)) :
    ∀ arms : List (Expr × Expr), ctePureColPredPairs lvl pos arms = true →
      evalArms db₁ S₁ grp₁ arms = evalArms db₂ S₂ grp₂ (cteRetargetExprPairs dstLvl dstPos arms)
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [ctePureColPredPairs, Bool.and_eq_true] at h
    simp only [cteRetargetExprPairs, evalArms]
    rw [cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow c h.1.1,
        cteEvalExpr_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow v h.1.2,
        cteEvalArms_pure_retarget db₁ db₂ S₁ S₂ grp₁ grp₂ lvl pos dstLvl dstPos hrow rest h.2]
end

mutual
private theorem cteRetargetExpr_id (lvl pos : Nat) :
    ∀ e : Expr, ctePureColPred lvl pos e = true → cteRetargetExpr lvl pos e = e
  | .col l p c, h => by
    simp only [ctePureColPred, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | .lit _, _ => rfl
  | .cmp _ a b, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, cteRetargetExpr_id lvl pos a h.1, cteRetargetExpr_id lvl pos b h.2]
  | .arith _ a b, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, cteRetargetExpr_id lvl pos a h.1, cteRetargetExpr_id lvl pos b h.2]
  | .and a b, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, cteRetargetExpr_id lvl pos a h.1, cteRetargetExpr_id lvl pos b h.2]
  | .or a b, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, cteRetargetExpr_id lvl pos a h.1, cteRetargetExpr_id lvl pos b h.2]
  | .not a, h => by simp only [cteRetargetExpr, cteRetargetExpr_id lvl pos a h]
  | .isNull a, h => by simp only [cteRetargetExpr, cteRetargetExpr_id lvl pos a h]
  | .isNotNull a, h => by simp only [cteRetargetExpr, cteRetargetExpr_id lvl pos a h]
  | .caseWhen arms d, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, cteRetargetExprPairs_id lvl pos arms h.1, cteRetargetExpr_id lvl pos d h.2]
  | .size a, h => by simp only [cteRetargetExpr, cteRetargetExpr_id lvl pos a h]
  | .abs a, h => by simp only [cteRetargetExpr, cteRetargetExpr_id lvl pos a h]
  | .strPred _ a b, h => by
    simp only [ctePureColPred, Bool.and_eq_true] at h
    simp only [cteRetargetExpr, cteRetargetExpr_id lvl pos a h.1, cteRetargetExpr_id lvl pos b h.2]
  | .fn _ xs, h => by simp only [cteRetargetExpr, cteRetargetExprList_id lvl pos xs h]
  | .array xs, h => by simp only [cteRetargetExpr, cteRetargetExprList_id lvl pos xs h]
  | .countStar, h | .agg .., h | .exists .., h | .sub .., h => by simp [ctePureColPred] at h

private theorem cteRetargetExprList_id (lvl pos : Nat) :
    ∀ xs : List Expr, ctePureColPredList lvl pos xs = true → cteRetargetExprList lvl pos xs = xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [ctePureColPredList, Bool.and_eq_true] at h
    simp only [cteRetargetExprList, cteRetargetExpr_id lvl pos e h.1, cteRetargetExprList_id lvl pos rest h.2]

private theorem cteRetargetExprPairs_id (lvl pos : Nat) :
    ∀ arms : List (Expr × Expr), ctePureColPredPairs lvl pos arms = true → cteRetargetExprPairs lvl pos arms = arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [ctePureColPredPairs, Bool.and_eq_true] at h
    simp only [cteRetargetExprPairs, cteRetargetExpr_id lvl pos c h.1.1, cteRetargetExpr_id lvl pos v h.1.2,
               cteRetargetExprPairs_id lvl pos rest h.2]
end

mutual
private def cteNoAgg : Expr → Bool
  | .col .. | .lit .. | .exists .. | .sub .. => true
  | .countStar | .agg .. => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => cteNoAgg a && cteNoAgg b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => cteNoAgg a
  | .caseWhen arms d => cteNoAggPairs arms && cteNoAgg d
  | .fn _ xs | .array xs => cteNoAggList xs

private def cteNoAggList : List Expr → Bool
  | [] => true
  | e :: rest => cteNoAgg e && cteNoAggList rest

private def cteNoAggPairs : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => cteNoAgg c && cteNoAgg v && cteNoAggPairs rest
end

mutual
private theorem cteEvalExpr_noAgg {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, cteNoAgg e = true → evalExpr db S grp e = evalExpr db S [] e
  | .col .., _ | .lit .., _ | .exists .., _ | .sub .., _ => rfl
  | .countStar, h | .agg .., h => by simp [cteNoAgg] at h
  | .cmp _ a b, h => by
    simp only [cteNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalExpr_noAgg db S grp a h.1, cteEvalExpr_noAgg db S grp b h.2]
  | .arith _ a b, h => by
    simp only [cteNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalExpr_noAgg db S grp a h.1, cteEvalExpr_noAgg db S grp b h.2]
  | .and a b, h => by
    simp only [cteNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalExpr_noAgg db S grp a h.1, cteEvalExpr_noAgg db S grp b h.2]
  | .or a b, h => by
    simp only [cteNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalExpr_noAgg db S grp a h.1, cteEvalExpr_noAgg db S grp b h.2]
  | .not a, h => by simp only [evalExpr, cteEvalExpr_noAgg db S grp a h]
  | .isNull a, h => by simp only [evalExpr, cteEvalExpr_noAgg db S grp a h]
  | .isNotNull a, h => by simp only [evalExpr, cteEvalExpr_noAgg db S grp a h]
  | .caseWhen arms d, h => by
    simp only [cteNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalArms_noAgg db S grp arms h.1, cteEvalExpr_noAgg db S grp d h.2]
  | .size a, h => by simp only [evalExpr, cteEvalExpr_noAgg db S grp a h]
  | .abs a, h => by simp only [evalExpr, cteEvalExpr_noAgg db S grp a h]
  | .strPred _ a b, h => by
    simp only [cteNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalExpr_noAgg db S grp a h.1, cteEvalExpr_noAgg db S grp b h.2]
  | .fn _ xs, h => by simp only [evalExpr, cteEvalValues_noAgg db S grp xs h]
  | .array xs, h => by simp only [evalExpr, cteEvalValues_noAgg db S grp xs h]

private theorem cteEvalValues_noAgg {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, cteNoAggList xs = true → evalValues db S grp xs = evalValues db S [] xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [cteNoAggList, Bool.and_eq_true] at h
    simp only [evalValues, cteEvalExpr_noAgg db S grp e h.1, cteEvalValues_noAgg db S grp rest h.2]

private theorem cteEvalArms_noAgg {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), cteNoAggPairs arms = true →
      evalArms db S grp arms = evalArms db S [] arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [cteNoAggPairs, Bool.and_eq_true] at h
    simp only [evalArms, cteEvalExpr_noAgg db S grp c h.1.1, cteEvalExpr_noAgg db S grp v h.1.2,
               cteEvalArms_noAgg db S grp rest h.2]
end

mutual
/-- Substitute output column references `.col 0 0 colName` with their defining
expressions from `items` (when aggregate-free). -/
private def cteSubstItemsExpr (items : List (Expr × String)) : Expr → Option Expr
  | .col 0 0 colName =>
      match items.find? (fun p => p.2 == colName) with
      | some (e, _) => if cteNoAgg e then some e else none
      | none => none
  | .col .. => none
  | .lit v => some (.lit v)
  | .cmp op a b => do pure (.cmp op (← cteSubstItemsExpr items a) (← cteSubstItemsExpr items b))
  | .arith op a b => do pure (.arith op (← cteSubstItemsExpr items a) (← cteSubstItemsExpr items b))
  | .and a b => do pure (.and (← cteSubstItemsExpr items a) (← cteSubstItemsExpr items b))
  | .or a b => do pure (.or (← cteSubstItemsExpr items a) (← cteSubstItemsExpr items b))
  | .not a => do pure (.not (← cteSubstItemsExpr items a))
  | .isNull a => do pure (.isNull (← cteSubstItemsExpr items a))
  | .isNotNull a => do pure (.isNotNull (← cteSubstItemsExpr items a))
  | .caseWhen arms d => do pure (.caseWhen (← cteSubstItemsPairs items arms) (← cteSubstItemsExpr items d))
  | .size a => do pure (.size (← cteSubstItemsExpr items a))
  | .abs a => do pure (.abs (← cteSubstItemsExpr items a))
  | .strPred op a b => do pure (.strPred op (← cteSubstItemsExpr items a) (← cteSubstItemsExpr items b))
  | .fn n xs => do pure (.fn n (← cteSubstItemsList items xs))
  | .array xs => do pure (.array (← cteSubstItemsList items xs))
  | .countStar | .agg .. | .exists .. | .sub .. => none

private def cteSubstItemsList (items : List (Expr × String)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: rest => do pure ((← cteSubstItemsExpr items e) :: (← cteSubstItemsList items rest))

private def cteSubstItemsPairs (items : List (Expr × String)) :
    List (Expr × Expr) → Option (List (Expr × Expr))
  | [] => some []
  | (c, v) :: rest => do
      pure (((← cteSubstItemsExpr items c), (← cteSubstItemsExpr items v)) ::
            (← cteSubstItemsPairs items rest))
end

private theorem cteLookupCell_evalItems {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (lv : Level α) (colName : String) :
    ∀ (items : List (Expr × String)) (e : Expr) (nm : String),
      items.find? (fun p => p.2 == colName) = some (e, nm) →
      cteNoAgg e = true →
      lookupCell (evalItems db [lv] [lv] items) colName = evalExpr db [lv] [] e
  | [], _, _, h, _ => by simp at h
  | (e1, n1) :: rest, e, nm, h, hna => by
    simp only [List.find?_cons] at h
    cases hbeq : (n1 == colName)
    · rw [hbeq] at h
      simp only [evalItems, lookupCell, List.find?_cons, hbeq]
      exact cteLookupCell_evalItems db lv colName rest e nm h hna
    · rw [hbeq] at h
      cases h
      simp only [evalItems, lookupCell, List.find?_cons, hbeq]
      exact cteEvalExpr_noAgg db [lv] [lv] e1 hna

private theorem cteOptBind_eq_some {β γ : Type} {o : Option β} {f : β → Option γ} {y : γ} :
    (o >>= f) = some y ↔ ∃ x, o = some x ∧ f x = some y := by
  cases o with
  | none => simp
  | some x => simp

mutual
private theorem cteEvalExpr_substItems {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (items : List (Expr × String)) (lv : Level α) :
    ∀ {pred pred' : Expr},
      cteSubstItemsExpr items pred = some pred' →
      evalExpr db [[lookupCell (evalItems db [lv] [lv] items)]] [] pred = evalExpr db [lv] [] pred'
  | .col 0 0 colName, pred', h => by
    simp only [cteSubstItemsExpr] at h
    cases hf : items.find? (fun p => p.2 == colName) with
    | none => rw [hf] at h; cases h
    | some p =>
      rcases p with ⟨e, nm⟩
      rw [hf] at h
      cases hna : cteNoAgg e
      · simp [hna] at h
      · simp only [hna, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [evalExpr, lookupCol, List.getElem?_cons_zero]
        exact cteLookupCell_evalItems db lv colName items e nm hf hna
  | .col (l + 1) _ _, _, h | .col 0 (_ + 1) _, _, h => by simp [cteSubstItemsExpr] at h
  | .lit _, _, h => by simp [cteSubstItemsExpr] at h; subst h; rfl
  | .cmp op a b, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨a', ha, b', hb, rfl⟩
    simp only [evalExpr, cteEvalExpr_substItems db items lv ha, cteEvalExpr_substItems db items lv hb]
  | .arith op a b, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨a', ha, b', hb, rfl⟩
    simp only [evalExpr, cteEvalExpr_substItems db items lv ha, cteEvalExpr_substItems db items lv hb]
  | .and a b, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨a', ha, b', hb, rfl⟩
    simp only [evalExpr, cteEvalExpr_substItems db items lv ha, cteEvalExpr_substItems db items lv hb]
  | .or a b, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨a', ha, b', hb, rfl⟩
    simp only [evalExpr, cteEvalExpr_substItems db items lv ha, cteEvalExpr_substItems db items lv hb]
  | .not a, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨a', ha, rfl⟩
    simp only [evalExpr, cteEvalExpr_substItems db items lv ha]
  | .isNull a, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨a', ha, rfl⟩
    simp only [evalExpr, cteEvalExpr_substItems db items lv ha]
  | .isNotNull a, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨a', ha, rfl⟩
    simp only [evalExpr, cteEvalExpr_substItems db items lv ha]
  | .caseWhen arms d, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨arms', harms, d', hd, rfl⟩
    simp only [evalExpr, cteEvalArms_substItems db items lv harms, cteEvalExpr_substItems db items lv hd]
  | .size a, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨a', ha, rfl⟩
    simp only [evalExpr, cteEvalExpr_substItems db items lv ha]
  | .abs a, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨a', ha, rfl⟩
    simp only [evalExpr, cteEvalExpr_substItems db items lv ha]
  | .strPred op a b, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨a', ha, b', hb, rfl⟩
    simp only [evalExpr, cteEvalExpr_substItems db items lv ha, cteEvalExpr_substItems db items lv hb]
  | .fn n xs, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨xs', hxs, rfl⟩
    simp only [evalExpr, cteEvalValues_substItems db items lv hxs]
  | .array xs, _, h => by
    simp only [cteSubstItemsExpr, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨xs', hxs, rfl⟩
    simp only [evalExpr, cteEvalValues_substItems db items lv hxs]
  | .countStar, _, h | .agg .., _, h | .exists .., _, h | .sub .., _, h => by simp [cteSubstItemsExpr] at h

private theorem cteEvalValues_substItems {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (items : List (Expr × String)) (lv : Level α) :
    ∀ {xs xs' : List Expr},
      cteSubstItemsList items xs = some xs' →
      evalValues db [[lookupCell (evalItems db [lv] [lv] items)]] [] xs = evalValues db [lv] [] xs'
  | [], _, h => by simp [cteSubstItemsList] at h; subst h; rfl
  | e :: rest, _, h => by
    simp only [cteSubstItemsList, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨e', he, rest', hrest, rfl⟩
    simp only [evalValues, cteEvalExpr_substItems db items lv he, cteEvalValues_substItems db items lv hrest]

private theorem cteEvalArms_substItems {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (items : List (Expr × String)) (lv : Level α) :
    ∀ {arms arms' : List (Expr × Expr)},
      cteSubstItemsPairs items arms = some arms' →
      evalArms db [[lookupCell (evalItems db [lv] [lv] items)]] [] arms = evalArms db [lv] [] arms'
  | [], _, h => by simp [cteSubstItemsPairs] at h; subst h; rfl
  | (c, v) :: rest, _, h => by
    simp only [cteSubstItemsPairs, cteOptBind_eq_some, Option.pure_def, Option.some.injEq] at h
    rcases h with ⟨c', hc, v', hv, rest', hrest, rfl⟩
    simp only [evalArms, cteEvalExpr_substItems db items lv hc, cteEvalExpr_substItems db items lv hv,
               cteEvalArms_substItems db items lv hrest]
end

private theorem ctePushBody_rows {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (items : List (Expr × String)) (froms : List From) (filters : List Expr)
    (pred pred' : Expr) (hsub : cteSubstItemsExpr items pred = some pred') :
    (evalQuery db (.mk false items froms (filters ++ [pred']) none [] 0 none)).map lookupCell =
      ((evalQuery db (.mk false items froms filters none [] 0 none)).map lookupCell).filter
        (fun r => isTrue (evalExpr db [[r]] [] pred)) := by
  simp only [evalQuery, evalSelect, window, List.drop_zero, orderRows_nil, Bool.false_eq_true, ↓reduceIte]
  rw [List.map_map, List.map_map, List.map_map, List.map_map]
  have haux : ∀ xs : List (Level α),
      ((xs.filter fun lv => holdsAll db [lv] (filters ++ [pred'])).map
          fun lv => lookupCell (evalItems db [lv] [lv] items)) =
      ((xs.filter fun lv => holdsAll db [lv] filters).map
          fun lv => lookupCell (evalItems db [lv] [lv] items)).filter
          (fun r => isTrue (evalExpr db [[r]] [] pred)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons lv rest ih =>
      simp only [List.filter_cons]
      have hhd : holdsAll db [lv] (filters ++ [pred']) =
          (holdsAll db [lv] filters && isTrue (evalExpr db [lv] [] pred')) := by
        rw [holdsAll_append, holdsAll_single]
      rw [hhd]
      have hp : isTrue (evalExpr db [lv] [] pred') =
          isTrue (evalExpr db [[lookupCell (evalItems db [lv] [lv] items)]] [] pred) :=
        congrArg isTrue (cteEvalExpr_substItems db items lv hsub).symm
      rw [hp]
      cases holdsAll db [lv] filters <;>
        cases hpred : isTrue (evalExpr db [[lookupCell (evalItems db [lv] [lv] items)]] [] pred) <;>
        simp [ih, hpred]
  simpa only [List.nil_append] using haux (evalFroms db [] froms [[]])

/-! #### Checking that every reference to `cname` enforces `pred` -/

mutual
private def cteAllRefsEnforceExpr (cname : String) (pred : Expr) (depth : Nat) : Expr → Bool
  | .col .. | .lit .. | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteAllRefsEnforceExpr cname pred depth a && cteAllRefsEnforceExpr cname pred depth b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteAllRefsEnforceExpr cname pred depth a
  | .caseWhen arms d =>
      cteAllRefsEnforcePairs cname pred depth arms && cteAllRefsEnforceExpr cname pred depth d
  | .fn _ xs | .array xs => cteAllRefsEnforceList cname pred depth xs
  | .exists q | .sub q => cteAllRefsEnforceSelect cname pred depth q

private def cteAllRefsEnforceList (cname : String) (pred : Expr) (depth : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => cteAllRefsEnforceExpr cname pred depth e && cteAllRefsEnforceList cname pred depth rest

private def cteAllRefsEnforcePairs (cname : String) (pred : Expr) (depth : Nat) :
    List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest =>
      cteAllRefsEnforceExpr cname pred depth c && cteAllRefsEnforceExpr cname pred depth v &&
      cteAllRefsEnforcePairs cname pred depth rest

private def cteAllRefsEnforceStrExprList (cname : String) (pred : Expr) (depth : Nat) :
    List (String × Expr) → Bool
  | [] => true
  | (_, e) :: rest => cteAllRefsEnforceExpr cname pred depth e && cteAllRefsEnforceStrExprList cname pred depth rest

private def cteAllRefsEnforceNatExprList (cname : String) (pred : Expr) (depth : Nat) :
    List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest => cteAllRefsEnforceExpr cname pred depth e && cteAllRefsEnforceNatExprList cname pred depth rest

private def cteAllRefsEnforceListList (cname : String) (pred : Expr) (depth : Nat) :
    List (List Expr) → Bool
  | [] => true
  | xs :: rest => cteAllRefsEnforceList cname pred depth xs && cteAllRefsEnforceListList cname pred depth rest

private def cteAllRefsEnforceExprStrList (cname : String) (pred : Expr) (depth : Nat) :
    List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => cteAllRefsEnforceExpr cname pred depth e && cteAllRefsEnforceExprStrList cname pred depth rest

private def cteAllRefsEnforceItemNoTable (cname : String) (pred : Expr) (depth : Nat) : Item → Bool
  | .table n => n != cname
  | .derived q => cteAllRefsEnforceSelect cname pred depth q
  | .lateral q => cteAllRefsEnforceSelect cname pred (depth + 1) q
  | .unnest e => cteAllRefsEnforceExpr cname pred (depth + 1) e
  | .recTrail et _ _ _ tt _ _ _ sk sc prior kf =>
      et != cname && tt != cname &&
      cteAllRefsEnforceList cname pred (depth + 1) sk &&
      cteAllRefsEnforceStrExprList cname pred (depth + 1) sc &&
      cteAllRefsEnforceListList cname pred (depth + 1) prior &&
      cteAllRefsEnforceNatExprList cname pred (depth + 1) kf
  | .magicRecTrail seed et _ _ _ tt _ _ _ kf =>
      et != cname && tt != cname &&
      cteAllRefsEnforceSelect cname pred depth seed &&
      cteAllRefsEnforceNatExprList cname pred depth kf
  | .reach et _ _ tt _ sk | .minDepthReach et _ _ tt _ sk =>
      et != cname && tt != cname && cteAllRefsEnforceList cname pred (depth + 1) sk
  | .windowAgg tbl _ _ _ => tbl != cname

private def cteAllRefsEnforceItemListNoTable (cname : String) (pred : Expr) (depth : Nat) :
    List Item → Bool
  | [] => true
  | i :: rest =>
      cteAllRefsEnforceItemNoTable cname pred depth i &&
      cteAllRefsEnforceItemListNoTable cname pred depth rest

private def cteAllRefsEnforceFromList (cname : String) (pred : Expr) (depth pos : Nat)
    (filters : List Expr) : List From → Bool
  | [] => true
  | .item (.table n) :: rest =>
      (if n == cname then filters.any (fun fl => cteExprEq fl (cteRetargetExpr depth pos pred)) else true) &&
      cteAllRefsEnforceFromList cname pred depth (pos + 1) filters rest
  | .item i :: rest =>
      cteAllRefsEnforceItemNoTable cname pred depth i &&
      cteAllRefsEnforceFromList cname pred depth (pos + 1) filters rest
  | .leftJoin is on :: rest =>
      cteAllRefsEnforceItemListNoTable cname pred depth is &&
      cteAllRefsEnforceExpr cname pred (depth + 1) on &&
      cteAllRefsEnforceFromList cname pred depth (pos + is.length) filters rest

private def cteAllRefsEnforceSelect (cname : String) (pred : Expr) (depth : Nat) : Select → Bool
  | .mk _ items froms filter grp _ _ _ =>
      cteAllRefsEnforceExprStrList cname pred (depth + 1) items &&
      cteAllRefsEnforceFromList cname pred depth 0 filter froms &&
      cteAllRefsEnforceList cname pred (depth + 1) filter &&
      (match grp with | none => true | some ks => cteAllRefsEnforceList cname pred (depth + 1) ks)
  | .unionAll _ a b =>
      cteAllRefsEnforceSelect cname pred depth a && cteAllRefsEnforceSelect cname pred depth b
end

private def cteAllRefsEnforceTail (cname : String) (pred : Expr) : List CteDef → Query → Bool
  | [], main => cteAllRefsEnforceSelect cname pred 0 main
  | c :: rest, main =>
      cteAllRefsEnforceSelect cname pred 0 c.body &&
      (if c.name == cname then true else cteAllRefsEnforceTail cname pred rest main)

private def cteRowSatisfies {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pred : Expr) (r : Row α) : Bool :=
  isTrue (evalExpr db [[r]] [] pred)

private def cteLevelSatisfies {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pred : Expr) (ps : List Nat) (lv : Level α) : Bool :=
  ps.all fun p => match lv[p]? with | some r => cteRowSatisfies db pred r | none => false

private def cteCnamePositions (cname : String) (pos : Nat) : List From → List Nat
  | [] => []
  | .item (.table n) :: rest =>
      (if n == cname then [pos] else []) ++ cteCnamePositions cname (pos + 1) rest
  | .item _ :: rest => cteCnamePositions cname (pos + 1) rest
  | .leftJoin is _ :: rest => cteCnamePositions cname (pos + is.length) rest

private theorem cteLevelSatisfies_append {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pred : Expr) (ps : List Nat) (lv ext : Level α)
    (hbound : ∀ p ∈ ps, p < lv.length) :
    cteLevelSatisfies db pred ps (lv ++ ext) = cteLevelSatisfies db pred ps lv := by
  unfold cteLevelSatisfies
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.all_cons]
    have hp : p < lv.length := hbound p (List.mem_cons_self ..)
    rw [List.getElem?_append_left hp]
    rw [ih (fun q hq => hbound q (List.mem_cons_of_mem p hq))]

private theorem cteLevelSatisfies_filter_flatMap {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pred : Expr) (ps : List Nat)
    (acc : List (Level α)) (f : Level α → List (Level α))
    (hpref : ∀ lv ∈ acc, ∀ lv' ∈ f lv, ∃ ext, lv' = lv ++ ext)
    (hbound : ∀ lv ∈ acc, ∀ p ∈ ps, p < lv.length) :
    (acc.filter (cteLevelSatisfies db pred ps)).flatMap f =
      (acc.flatMap f).filter (cteLevelSatisfies db pred ps) := by
  induction acc with
  | nil => rfl
  | cons lv rest ih =>
    simp only [List.filter_cons, List.flatMap_cons, List.filter_append]
    have hrest := ih (fun a ha => hpref a (List.mem_cons_of_mem lv ha))
                     (fun a ha => hbound a (List.mem_cons_of_mem lv ha))
    have hfl : ∀ lv' ∈ f lv, cteLevelSatisfies db pred ps lv' = cteLevelSatisfies db pred ps lv := by
      intro lv' hlv'
      obtain ⟨ext, rfl⟩ := hpref lv (List.mem_cons_self ..) lv' hlv'
      exact cteLevelSatisfies_append db pred ps lv ext (hbound lv (List.mem_cons_self ..))
    cases hsat : cteLevelSatisfies db pred ps lv
    · simp only [Bool.false_eq_true, ↓reduceIte, hrest]
      have hempty : (f lv).filter (cteLevelSatisfies db pred ps) = [] := by
        rw [List.filter_eq_nil_iff]
        intro lv' hlv'
        rw [hfl lv' hlv', hsat]; decide
      rw [hempty, List.nil_append]
    · simp only [↓reduceIte, List.flatMap_cons, hrest]
      have hall : (f lv).filter (cteLevelSatisfies db pred ps) = f lv := by
        rw [List.filter_eq_self]
        intro lv' hlv'
        rw [hfl lv' hlv', hsat]
      rw [hall]

private theorem cteHoldsAll_mem_true {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) {fs : List Expr} {e : Expr}
    (hmem : e ∈ fs) (hh : holdsAll db S fs = true) :
    isTrue (evalExpr db S [] e) = true := by
  rw [holdsAll_all] at hh
  exact List.all_eq_true.mp hh e hmem

private theorem cteEnforcedFroms_filter_imp_sat {α : Type} [Scalar α] [DecidableEq α]
    (cname : String) (pred : Expr) (db : Tables α)
    (hpure : ctePureColPred 0 0 pred = true) (S : Stack α) (filters : List Expr) :
    ∀ (fs : List From) (pos : Nat),
      cteAllRefsEnforceFromList cname pred S.length pos filters fs = true →
      ∀ lv : Level α, holdsAll db (S ++ [lv]) filters = true →
        ∀ p ∈ cteCnamePositions cname pos fs, p < lv.length →
          (match lv[p]? with | some r => cteRowSatisfies db pred r | none => false) = true
  | [], _, _, _, _, _, hp, _ => by simp [cteCnamePositions] at hp
  | .item i :: rest, pos, h, lv, hfilt, p, hp, hplt => by
    cases i with
    | table n =>
      simp only [cteAllRefsEnforceFromList, Bool.and_eq_true] at h
      simp only [cteCnamePositions] at hp
      by_cases hnc : n == cname
      · simp only [hnc, ↓reduceIte, List.mem_append, List.mem_singleton] at hp h
        rcases hp with rfl | hrest
        · obtain ⟨fl, hflMem, hflEq⟩ := List.any_eq_true.mp h.1
          have hflEq' := cteExprEq_sound hflEq
          have hflTrue := cteHoldsAll_mem_true db (S ++ [lv]) hflMem hfilt
          rw [hflEq'] at hflTrue
          cases hlvp : lv[p]? with
          | none =>
            have : p < lv.length := hplt
            have hsome := List.getElem?_eq_getElem this
            rw [hlvp] at hsome; cases hsome
          | some r =>
            unfold cteRowSatisfies
            have hrow : ([[r]] : Stack α)[0]?.bind (·[0]?) = (S ++ [lv])[S.length]?.bind (·[p]?) := by
              simp [List.getElem?_append_right, hlvp]
            have heq := cteEvalExpr_pure_retarget db db [[r]] (S ++ [lv]) [] [] 0 0 S.length p hrow pred hpure
            simp only; rw [heq]; exact hflTrue
        · exact cteEnforcedFroms_filter_imp_sat cname pred db hpure S filters rest (pos + 1) h.2 lv hfilt p hrest hplt
      · simp only [hnc, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hp
        exact cteEnforcedFroms_filter_imp_sat cname pred db hpure S filters rest (pos + 1) h.2 lv hfilt p hp hplt
    | _ =>
      simp only [cteAllRefsEnforceFromList, Bool.and_eq_true] at h
      simp only [cteCnamePositions] at hp
      exact cteEnforcedFroms_filter_imp_sat cname pred db hpure S filters rest (pos + 1) h.2 lv hfilt p hp hplt
  | .leftJoin is on :: rest, pos, h, lv, hfilt, p, hp, hplt => by
    simp only [cteAllRefsEnforceFromList, Bool.and_eq_true] at h
    simp only [cteCnamePositions] at hp
    exact cteEnforcedFroms_filter_imp_sat cname pred db hpure S filters rest (pos + is.length) h.2 lv hfilt p hp hplt

private theorem cteCnamePositions_lt (cname : String) :
    ∀ (fs : List From) (pos p : Nat), p ∈ cteCnamePositions cname pos fs → p < pos + width fs
  | [], _, _, h => by simp [cteCnamePositions] at h
  | .item i :: rest, pos, p, h => by
    cases i with
    | table n =>
      simp only [cteCnamePositions, width, List.map_cons, List.sum_cons, From.width] at h ⊢
      by_cases hnc : n == cname
      · simp only [hnc, ↓reduceIte, List.mem_append, List.mem_singleton] at h
        rcases h with rfl | hr
        · omega
        · have := cteCnamePositions_lt cname rest (pos + 1) p hr; simp only [width] at this; omega
      · simp only [hnc, Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
        have := cteCnamePositions_lt cname rest (pos + 1) p h; simp only [width] at this; omega
    | _ =>
      simp only [cteCnamePositions, width, List.map_cons, List.sum_cons, From.width] at h ⊢
      have := cteCnamePositions_lt cname rest (pos + 1) p h; simp only [width] at this; omega
  | .leftJoin is _ :: rest, pos, p, h => by
    simp only [cteCnamePositions, width, List.map_cons, List.sum_cons, From.width] at h ⊢
    have := cteCnamePositions_lt cname rest (pos + is.length) p h; simp only [width] at this; omega

private theorem cteKept_filterTable_aux {α : Type} [Scalar α] [DecidableEq α]
    (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (S : Stack α) (froms : List From) (filter : List Expr)
    (hf : cteAllRefsEnforceFromList cname pred S.length 0 filter froms = true)
    (hfroms : evalFroms db' S froms [[]] =
      (evalFroms db S froms [[]]).filter (cteLevelSatisfies db pred (cteCnamePositions cname 0 froms)))
    (hfilt : (fun lv => holdsAll db' (S ++ [lv]) filter) = (fun lv => holdsAll db (S ++ [lv]) filter)) :
    (evalFroms db' S froms [[]]).filter (fun lv => holdsAll db' (S ++ [lv]) filter) =
      (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
  rw [hfroms, hfilt]
  have haux : ∀ xs : List (Level α), (∀ lv ∈ xs, lv.length = width froms) →
      (xs.filter (cteLevelSatisfies db pred (cteCnamePositions cname 0 froms))).filter
        (fun lv => holdsAll db (S ++ [lv]) filter) =
      xs.filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons lv rest ih =>
      simp only [List.filter_cons]
      have hrest := ih (fun a ha => hxs a (List.mem_cons_of_mem lv ha))
      cases hflLv : holdsAll db (S ++ [lv]) filter
      · cases cteLevelSatisfies db pred (cteCnamePositions cname 0 froms) lv <;> simp [hflLv, hrest]
      · have hsat : cteLevelSatisfies db pred (cteCnamePositions cname 0 froms) lv = true := by
          unfold cteLevelSatisfies
          rw [List.all_eq_true]
          intro p hp
          have hplt : p < lv.length := by
            rw [hxs lv (List.mem_cons_self ..)]
            have := cteCnamePositions_lt cname froms 0 p hp; omega
          exact cteEnforcedFroms_filter_imp_sat cname pred db hpure S filter froms 0 hf lv hflLv p hp hplt
        simp [hsat, hflLv, hrest]
  exact haux (evalFroms db S froms [[]]) (fun lv hlv => by
    have := evalFroms_width_eq db S froms 0 [[]] (fun a ha => by simp at ha; simp [ha]) lv hlv
    simpa using this)

section PushPredSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem cteEvalExpr_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (grp : List (Level α)) (e : Expr),
      (grp ≠ [] → S ≠ []) →
      cteAllRefsEnforceExpr cname pred S.length e = true →
      evalExpr db' S grp e = evalExpr db S grp e
  | _, _, .col .., _, _ => rfl
  | _, _, .lit .., _, _ => rfl
  | _, _, .countStar, _, _ => rfl
  | S, grp, .cmp op a b, hS, h => by
    simp only [cteAllRefsEnforceExpr, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp a hS h.1,
               cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp b hS h.2]
  | S, grp, .arith op a b, hS, h => by
    simp only [cteAllRefsEnforceExpr, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp a hS h.1,
               cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp b hS h.2]
  | S, grp, .and a b, hS, h => by
    simp only [cteAllRefsEnforceExpr, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp a hS h.1,
               cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp b hS h.2]
  | S, grp, .or a b, hS, h => by
    simp only [cteAllRefsEnforceExpr, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp a hS h.1,
               cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp b hS h.2]
  | S, grp, .not a, hS, h => by
    simp only [evalExpr, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp a hS h]
  | S, grp, .isNull a, hS, h => by
    simp only [evalExpr, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp a hS h]
  | S, grp, .isNotNull a, hS, h => by
    simp only [evalExpr, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp a hS h]
  | S, grp, .caseWhen arms d, hS, h => by
    simp only [cteAllRefsEnforceExpr, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalArms_filterTable cname pred db db' hpure hother hbind S grp arms hS h.1,
               cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp d hS h.2]
  | S, grp, .size a, hS, h => by
    simp only [evalExpr, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp a hS h]
  | S, grp, .abs a, hS, h => by
    simp only [evalExpr, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp a hS h]
  | S, grp, .strPred op a b, hS, h => by
    simp only [cteAllRefsEnforceExpr, Bool.and_eq_true] at h
    simp only [evalExpr, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp a hS h.1,
               cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp b hS h.2]
  | S, grp, .fn n xs, hS, h => by
    simp only [evalExpr, cteEvalValues_filterTable cname pred db db' hpure hother hbind S grp xs hS h]
  | S, grp, .agg fn a, hS, h => by
    simp only [evalExpr]
    cases grp with
    | nil => rfl
    | cons g gs =>
      have hSne : S ≠ [] := hS (by simp)
      congr 1
      apply List.map_congr_left
      intro lv _
      have hlen := cteLength_dropLast_append S lv hSne
      exact cteEvalExpr_filterTable cname pred db db' hpure hother hbind (S.dropLast ++ [lv]) [] a
        (fun hc => absurd rfl hc) (hlen ▸ h)
  | S, _, .exists q, _, h => by
    simp only [evalExpr, cteEvalSelect_filterTable cname pred db db' hpure hother hbind S q h]
  | S, _, .sub q, _, h => by
    simp only [evalExpr, cteEvalSelect_filterTable cname pred db db' hpure hother hbind S q h]
  | S, grp, .array xs, hS, h => by
    simp only [evalExpr, cteEvalValues_filterTable cname pred db db' hpure hother hbind S grp xs hS h]

private theorem cteEvalValues_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List Expr),
      (grp ≠ [] → S ≠ []) →
      cteAllRefsEnforceList cname pred S.length xs = true →
      evalValues db' S grp xs = evalValues db S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, e :: rest, hS, h => by
    simp only [cteAllRefsEnforceList, Bool.and_eq_true] at h
    simp only [evalValues, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp e hS h.1,
               cteEvalValues_filterTable cname pred db db' hpure hother hbind S grp rest hS h.2]

private theorem cteEvalValueLists_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (grp : List (Level α)) (xss : List (List Expr)),
      (grp ≠ [] → S ≠ []) →
      cteAllRefsEnforceListList cname pred S.length xss = true →
      evalValueLists db' S grp xss = evalValueLists db S grp xss
  | _, _, [], _, _ => rfl
  | S, grp, xs :: rest, hS, h => by
    simp only [cteAllRefsEnforceListList, Bool.and_eq_true] at h
    simp only [evalValueLists, cteEvalValues_filterTable cname pred db db' hpure hother hbind S grp xs hS h.1,
               cteEvalValueLists_filterTable cname pred db db' hpure hother hbind S grp rest hS h.2]

private theorem cteEvalNamedExprs_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (String × Expr)),
      (grp ≠ [] → S ≠ []) →
      cteAllRefsEnforceStrExprList cname pred S.length xs = true →
      evalNamedExprs db' S grp xs = evalNamedExprs db S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, (n, e) :: rest, hS, h => by
    simp only [cteAllRefsEnforceStrExprList, Bool.and_eq_true] at h
    simp only [evalNamedExprs, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp e hS h.1,
               cteEvalNamedExprs_filterTable cname pred db db' hpure hother hbind S grp rest hS h.2]

private theorem cteEvalKeyFilters_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (Nat × Expr)),
      (grp ≠ [] → S ≠ []) →
      cteAllRefsEnforceNatExprList cname pred S.length xs = true →
      evalKeyFilters db' S grp xs = evalKeyFilters db S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, (idx, e) :: rest, hS, h => by
    simp only [cteAllRefsEnforceNatExprList, Bool.and_eq_true] at h
    simp only [evalKeyFilters, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp e hS h.1,
               cteEvalKeyFilters_filterTable cname pred db db' hpure hother hbind S grp rest hS h.2]

private theorem cteEvalArms_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (grp : List (Level α)) (arms : List (Expr × Expr)),
      (grp ≠ [] → S ≠ []) →
      cteAllRefsEnforcePairs cname pred S.length arms = true →
      evalArms db' S grp arms = evalArms db S grp arms
  | _, _, [], _, _ => rfl
  | S, grp, (c, v) :: rest, hS, h => by
    simp only [cteAllRefsEnforcePairs, Bool.and_eq_true] at h
    simp only [evalArms, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp c hS h.1.1,
               cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp v hS h.1.2,
               cteEvalArms_filterTable cname pred db db' hpure hother hbind S grp rest hS h.2]

private theorem cteEvalItems_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (grp : List (Level α)) (items : List (Expr × String)),
      (grp ≠ [] → S ≠ []) →
      cteAllRefsEnforceExprStrList cname pred S.length items = true →
      evalItems db' S grp items = evalItems db S grp items
  | _, _, [], _, _ => rfl
  | S, grp, (e, n) :: rest, hS, h => by
    simp only [cteAllRefsEnforceExprStrList, Bool.and_eq_true] at h
    simp only [evalItems, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S grp e hS h.1,
               cteEvalItems_filterTable cname pred db db' hpure hother hbind S grp rest hS h.2]

private theorem cteEvalKeys_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (ks : List Expr),
      cteAllRefsEnforceList cname pred S.length ks = true →
      evalKeys db' S ks = evalKeys db S ks
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [cteAllRefsEnforceList, Bool.and_eq_true] at h
    simp only [evalKeys, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S [] e (fun hc => absurd rfl hc) h.1,
               cteEvalKeys_filterTable cname pred db db' hpure hother hbind S rest h.2]

private theorem cteHoldsAll_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (fs : List Expr),
      cteAllRefsEnforceList cname pred S.length fs = true →
      holdsAll db' S fs = holdsAll db S fs
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [cteAllRefsEnforceList, Bool.and_eq_true] at h
    simp only [holdsAll, cteEvalExpr_filterTable cname pred db db' hpure hother hbind S [] e (fun hc => absurd rfl hc) h.1,
               cteHoldsAll_filterTable cname pred db db' hpure hother hbind S rest h.2]

private theorem cteEvalItem_filterTable_noTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (lv : Level α) (i : Item),
      cteAllRefsEnforceItemNoTable cname pred S.length i = true →
      evalItem db' S lv i = evalItem db S lv i
  | _, _, .table n, h => by
    simp only [cteAllRefsEnforceItemNoTable, bne_iff_ne] at h
    exact hother n h
  | S, _, .derived q, h => by
    simp only [evalItem, cteEvalSelect_filterTable cname pred db db' hpure hother hbind S q h]
  | S, lv, .lateral q, h => by
    simp only [evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [cteEvalSelect_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) q (hlen ▸ h)]
  | S, lv, .unnest e, h => by
    simp only [evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [cteEvalExpr_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) [] e
      (fun hc => absurd rfl hc) (hlen ▸ h)]
  | S, lv, .recTrail et near far eid tt tk tc minD sk sc prior kf, h => by
    simp only [cteAllRefsEnforceItemNoTable, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨het, htt⟩, hsk⟩, hsc⟩, hpi⟩, hkf⟩
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalValues_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) [] sk (fun hc => absurd rfl hc) (hlen ▸ hsk),
      cteEvalNamedExprs_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) [] sc (fun hc => absurd rfl hc) (hlen ▸ hsc),
      cteEvalValueLists_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) [] prior (fun hc => absurd rfl hc) (hlen ▸ hpi),
      cteEvalKeyFilters_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) [] kf (fun hc => absurd rfl hc) (hlen ▸ hkf)]
  | S, _, .magicRecTrail seed et near far eid tt tk tc minD kf, h => by
    simp only [cteAllRefsEnforceItemNoTable, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨het, htt⟩, hs⟩, hkf⟩
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalSelect_filterTable cname pred db db' hpure hother hbind S seed hs,
      cteEvalKeyFilters_filterTable cname pred db db' hpure hother hbind S [] kf (fun hc => absurd rfl hc) hkf]
  | S, lv, .reach et near far tt tk sk, h => by
    simp only [cteAllRefsEnforceItemNoTable, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalValues_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) [] sk (fun hc => absurd rfl hc) (hlen ▸ hsk)]
  | S, lv, .minDepthReach et near far tt tk sk, h => by
    simp only [cteAllRefsEnforceItemNoTable, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalValues_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) [] sk (fun hc => absurd rfl hc) (hlen ▸ hsk)]
  | _, _, .windowAgg tbl partCols winFn winAlias, h => by
    simp only [cteAllRefsEnforceItemNoTable, bne_iff_ne] at h
    simp only [evalItem, hother tbl h]

private theorem cteCrossItems_filterTable_noTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (is : List Item) (acc : List (Level α)),
      cteAllRefsEnforceItemListNoTable cname pred S.length is = true →
      crossItems db' S is acc = crossItems db S is acc
  | _, [], _, _ => rfl
  | S, i :: rest, acc, h => by
    simp only [cteAllRefsEnforceItemListNoTable, Bool.and_eq_true] at h
    simp only [crossItems]
    have hstep : acc.flatMap (fun lv => (evalItem db' S lv i).map fun row => lv ++ [row]) =
                 acc.flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [cteEvalItem_filterTable_noTable cname pred db db' hpure hother hbind S lv i h.1]
    rw [hstep]
    exact cteCrossItems_filterTable_noTable cname pred db db' hpure hother hbind S rest _ h.2

private theorem cteEvalFroms_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (fs : List From) (pos : Nat) (filters : List Expr)
      (ps : List Nat) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = pos) →
      (∀ p ∈ ps, p < pos) →
      cteAllRefsEnforceFromList cname pred S.length pos filters fs = true →
      evalFroms db' S fs (acc.filter (cteLevelSatisfies db pred ps)) =
        (evalFroms db S fs acc).filter (cteLevelSatisfies db pred (ps ++ cteCnamePositions cname pos fs))
  | _, [], _, _, _, acc, _, _, _ => by simp [evalFroms, cteCnamePositions]
  | S, .item i :: rest, pos, filters, ps, acc, hlen, hps, h => by
    cases i with
    | table n =>
      simp only [cteAllRefsEnforceFromList, Bool.and_eq_true] at h
      simp only [evalFroms, cteCnamePositions]
      by_cases hnc : n == cname
      · have hne : n = cname := by simpa using hnc
        subst hne
        simp only [beq_self_eq_true, ↓reduceIte, evalItem, hbind]
        have hstep : (acc.filter (cteLevelSatisfies db pred ps)).flatMap
              (fun lv => ((db n).filter (cteRowSatisfies db pred)).map fun row => lv ++ [row]) =
            (acc.flatMap (fun lv => (db n).map fun row => lv ++ [row])).filter
              (cteLevelSatisfies db pred (ps ++ [pos])) := by
          have hstepAux : ∀ xs : List (Level α), (∀ lv ∈ xs, lv.length = pos) →
              (xs.filter (cteLevelSatisfies db pred ps)).flatMap
                (fun lv => ((db n).filter (cteRowSatisfies db pred)).map fun row => lv ++ [row]) =
              (xs.flatMap (fun lv => (db n).map fun row => lv ++ [row])).filter
                (cteLevelSatisfies db pred (ps ++ [pos])) := by
            intro xs hxs
            induction xs with
            | nil => rfl
            | cons lv tail ih =>
              simp only [List.filter_cons, List.flatMap_cons, List.filter_append]
              have hlvLen : lv.length = pos := hxs lv (List.mem_cons_self ..)
              have ihtail := ih (fun a ha => hxs a (List.mem_cons_of_mem lv ha))
              have hrowMap : ∀ rows : List (Row α),
                  (rows.map fun row => lv ++ [row]).filter (cteLevelSatisfies db pred (ps ++ [pos])) =
                  if cteLevelSatisfies db pred ps lv then
                    (rows.filter (cteRowSatisfies db pred)).map fun row => lv ++ [row]
                  else [] := by
                intro rows
                induction rows with
                | nil => simp
                | cons r rs ihr =>
                  simp only [List.map_cons, List.filter_cons]
                  have hsat : cteLevelSatisfies db pred (ps ++ [pos]) (lv ++ [r]) =
                      (cteLevelSatisfies db pred ps lv && cteRowSatisfies db pred r) := by
                    unfold cteLevelSatisfies
                    rw [List.all_append, List.all_cons, List.all_nil, Bool.and_true]
                    have h1 : ps.all (fun p => match (lv ++ [r])[p]? with | some row => cteRowSatisfies db pred row | none => false) =
                              ps.all (fun p => match lv[p]? with | some row => cteRowSatisfies db pred row | none => false) :=
                      cteLevelSatisfies_append db pred ps lv [r] (fun p hp => hlvLen ▸ hps p hp)
                    have h2 : (lv ++ [r])[pos]? = some r := by
                      rw [List.getElem?_append_right (by omega), hlvLen, Nat.sub_self]; rfl
                    rw [h1, h2]
                  rw [hsat]
                  cases hplv : cteLevelSatisfies db pred ps lv <;> cases hr : cteRowSatisfies db pred r <;> simp [ihr, hplv]
              cases hplv : cteLevelSatisfies db pred ps lv <;> simp [hrowMap, ihtail, hplv]
          exact hstepAux acc hlen
        rw [hstep, ← List.append_assoc]
        apply cteEvalFroms_filterTable n pred db db' hpure hother hbind S rest (pos + 1) filters (ps ++ [pos]) _
        · intro lv hlv
          obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp hlv
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
          simp [hlen a ha]
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · have := hps p hp; omega
          · simp at hp; omega
        · exact h.2
      · have hne : n ≠ cname := by simpa using hnc
        simp only [hnc, Bool.false_eq_true, ↓reduceIte, List.nil_append, evalItem, hother n hne]
        rw [cteLevelSatisfies_filter_flatMap db pred ps acc (fun lv => (db n).map fun row => lv ++ [row])
              (fun lv _ lv' hlv' => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hlv'; exact ⟨[r], rfl⟩)
              (fun lv hlv p hp => hlen lv hlv ▸ hps p hp)]
        apply cteEvalFroms_filterTable cname pred db db' hpure hother hbind S rest (pos + 1) filters ps _
        · intro lv hlv
          obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp hlv
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
          simp [hlen a ha]
        · intro p hp; have := hps p hp; omega
        · exact h.2
    | _ =>
      simp only [cteAllRefsEnforceFromList, Bool.and_eq_true] at h
      simp only [evalFroms, cteCnamePositions]
      have hitem : (fun lv => (evalItem db' S lv _).map fun row => lv ++ [row]) =
                   (fun lv => (evalItem db S lv _).map fun row => lv ++ [row]) :=
        funext fun lv => by rw [cteEvalItem_filterTable_noTable cname pred db db' hpure hother hbind S lv _ h.1]
      rw [hitem, cteLevelSatisfies_filter_flatMap db pred ps acc _
            (fun lv _ lv' hlv' => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hlv'; exact ⟨[r], rfl⟩)
            (fun lv hlv p hp => hlen lv hlv ▸ hps p hp)]
      apply cteEvalFroms_filterTable cname pred db db' hpure hother hbind S rest (pos + 1) filters ps _
      · intro lv hlv
        obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp hlv
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
        simp [hlen a ha]
      · intro p hp; have := hps p hp; omega
      · exact h.2
  | S, .leftJoin is on :: rest, pos, filters, ps, acc, hlen, hps, h => by
    simp only [cteAllRefsEnforceFromList, Bool.and_eq_true] at h
    rcases h with ⟨⟨his, hon⟩, hrest⟩
    simp only [evalFroms, cteCnamePositions]
    have hlj : (fun lv =>
        let ms := (crossItems db' S is [lv]).filter fun lv' => isTrue (evalExpr db' (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) =
      (fun lv =>
        let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      funext lv
      rw [cteCrossItems_filterTable_noTable cname pred db db' hpure hother hbind S is [lv] his]
      have hon' : (fun lv' => isTrue (evalExpr db' (S ++ [lv']) [] on)) =
                  (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        funext fun lv' => by
          have hSlen : (S ++ [lv']).length = S.length + 1 := by simp
          exact congrArg isTrue
            (cteEvalExpr_filterTable cname pred db db' hpure hother hbind (S ++ [lv']) [] on
              (fun hc => absurd rfl hc) (hSlen ▸ hon))
      rw [hon']
    rw [hlj, cteLevelSatisfies_filter_flatMap db pred ps acc _
      (fun lv _ lv' hlv' => by
        dsimp only at hlv'
        split at hlv'
        · simp at hlv'; exact ⟨_, hlv'⟩
        · obtain ⟨ext, heq, _⟩ := crossItems_prefix db S is lv lv' (List.mem_filter.mp hlv').1
          exact ⟨ext, heq⟩)
      (fun lv hlv p hp => hlen lv hlv ▸ hps p hp)]
    apply cteEvalFroms_filterTable cname pred db db' hpure hother hbind S rest (pos + is.length) filters ps _
    · intro lv hlv
      obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hlv
      dsimp only at hmem
      split at hmem
      · simp at hmem; rw [hmem, List.length_append, List.length_map, hlen a ha]
      · obtain ⟨ext, heq, hex⟩ := crossItems_prefix db S is a lv (List.mem_filter.mp hmem).1
        rw [heq, List.length_append, hlen a ha, hex]
    · intro p hp; have := hps p hp; omega
    · exact hrest

private theorem cteEvalSelect_filterTable (cname : String) (pred : Expr) (db db' : Tables α)
    (hpure : ctePureColPred 0 0 pred = true)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (db cname).filter (cteRowSatisfies db pred)) :
    ∀ (S : Stack α) (q : Select),
      cteAllRefsEnforceSelect cname pred S.length q = true →
      evalSelect db' S q = evalSelect db S q
  | S, .mk d items froms filter none ord off lim, h => by
    simp only [cteAllRefsEnforceSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
    simp only [evalSelect]
    have hkept : (evalFroms db' S froms [[]]).filter (fun lv => holdsAll db' (S ++ [lv]) filter) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) :=
      cteKept_filterTable_aux cname pred db db' hpure S froms filter hf
        (by
          have h0 := cteEvalFroms_filterTable cname pred db db' hpure hother hbind S froms 0 filter [] [[]]
            (fun lv hlv => by simp at hlv; simp [hlv])
            (fun _ hp => by cases hp) hf
          simpa [cteLevelSatisfies] using h0)
        (funext fun lv => by
          have hlen : (S ++ [lv]).length = S.length + 1 := by simp
          exact cteHoldsAll_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) filter (hlen ▸ hfl))
    rw [hkept]
    have hitems : (fun p : Level α × List (Level α) => evalItems db' (S ++ [p.1]) p.2 items) =
                  (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items) :=
      funext fun p => by
        have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
        exact cteEvalItems_filterTable cname pred db db' hpure hother hbind (S ++ [p.1]) p.2 items
          (fun _ => by simp) (hlen ▸ hi)
    rw [hitems]
  | S, .mk d items froms filter (some []) ord off lim, h => by
    simp only [cteAllRefsEnforceSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
    simp only [evalSelect]
    have hkept : (evalFroms db' S froms [[]]).filter (fun lv => holdsAll db' (S ++ [lv]) filter) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) :=
      cteKept_filterTable_aux cname pred db db' hpure S froms filter hf
        (by
          have h0 := cteEvalFroms_filterTable cname pred db db' hpure hother hbind S froms 0 filter [] [[]]
            (fun lv hlv => by simp at hlv; simp [hlv])
            (fun _ hp => by cases hp) hf
          simpa [cteLevelSatisfies] using h0)
        (funext fun lv => by
          have hlen : (S ++ [lv]).length = S.length + 1 := by simp
          exact cteHoldsAll_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) filter (hlen ▸ hfl))
    rw [hkept]
    have hitems : (fun p : Level α × List (Level α) => evalItems db' (S ++ [p.1]) p.2 items) =
                  (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items) :=
      funext fun p => by
        have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
        exact cteEvalItems_filterTable cname pred db db' hpure hother hbind (S ++ [p.1]) p.2 items
          (fun _ => by simp) (hlen ▸ hi)
    rw [hitems]
  | S, .mk d items froms filter (some (k :: ks')) ord off lim, h => by
    simp only [cteAllRefsEnforceSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, hg⟩
    simp only [evalSelect]
    have hkept : (evalFroms db' S froms [[]]).filter (fun lv => holdsAll db' (S ++ [lv]) filter) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) :=
      cteKept_filterTable_aux cname pred db db' hpure S froms filter hf
        (by
          have h0 := cteEvalFroms_filterTable cname pred db db' hpure hother hbind S froms 0 filter [] [[]]
            (fun lv hlv => by simp at hlv; simp [hlv])
            (fun _ hp => by cases hp) hf
          simpa [cteLevelSatisfies] using h0)
        (funext fun lv => by
          have hlen : (S ++ [lv]).length = S.length + 1 := by simp
          exact cteHoldsAll_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) filter (hlen ▸ hfl))
    rw [hkept]
    have hks : (fun lv => evalKeys db' (S ++ [lv]) (k :: ks')) =
               (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) :=
      funext fun lv => by
        have hlen : (S ++ [lv]).length = S.length + 1 := by simp
        exact cteEvalKeys_filterTable cname pred db db' hpure hother hbind (S ++ [lv]) (k :: ks') (hlen ▸ hg)
    have hitems : (fun p : Level α × List (Level α) => evalItems db' (S ++ [p.1]) p.2 items) =
                  (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items) :=
      funext fun p => by
        have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
        exact cteEvalItems_filterTable cname pred db db' hpure hother hbind (S ++ [p.1]) p.2 items
          (fun _ => by simp) (hlen ▸ hi)
    rw [hks, hitems]
  | S, .unionAll names a b, h => by
    simp only [cteAllRefsEnforceSelect, Bool.and_eq_true] at h
    simp only [evalSelect,
      cteEvalSelect_filterTable cname pred db db' hpure hother hbind S a h.1,
      cteEvalSelect_filterTable cname pred db db' hpure hother hbind S b h.2]
end

private theorem cteEvalCtePlan_filterTable (cname : String) (pred : Expr) (db0 : Tables α)
    (hpure : ctePureColPred 0 0 pred = true) :
    ∀ (rest : List CteDef) (main : Query) (db db' : Tables α),
      (∀ t, t ≠ cname → db' t = db t) →
      db' cname = (db cname).filter (cteRowSatisfies db0 pred) →
      cteAllRefsEnforceTail cname pred rest main = true →
      evalCtePlan db' ⟨rest, main⟩ = evalCtePlan db ⟨rest, main⟩
  | [], main, db, db', hother, hbind, h => by
    simp only [cteAllRefsEnforceTail] at h
    simp only [evalCtePlan, evalCteDefs]
    have hbind' : db' cname = (db cname).filter (cteRowSatisfies db pred) := by
      rw [hbind]
      congr 1; funext r; unfold cteRowSatisfies
      have heq := cteEvalExpr_pure_retarget db0 db [[r]] [[r]] [] [] 0 0 0 0 rfl pred hpure
      rw [cteRetargetExpr_id 0 0 pred hpure] at heq
      exact congrArg isTrue heq
    exact cteEvalSelect_filterTable cname pred db db' hpure hother hbind' [] main h
  | c :: rest, main, db, db', hother, hbind, h => by
    simp only [cteAllRefsEnforceTail, Bool.and_eq_true] at h
    rcases h with ⟨hc, hrest⟩
    have hbind' : db' cname = (db cname).filter (cteRowSatisfies db pred) := by
      rw [hbind]
      congr 1; funext r; unfold cteRowSatisfies
      have heq := cteEvalExpr_pure_retarget db0 db [[r]] [[r]] [] [] 0 0 0 0 rfl pred hpure
      rw [cteRetargetExpr_id 0 0 pred hpure] at heq
      exact congrArg isTrue heq
    have hcBody : evalQuery db' c.body = evalQuery db c.body :=
      cteEvalSelect_filterTable cname pred db db' hpure hother hbind' [] c.body hc
    simp only [evalCtePlan, evalCteDefs]
    rw [hcBody]
    by_cases hsh : c.name == cname
    · have hcEq : c.name = cname := by simpa using hsh
      have hdbEq : cteBindTable db' c.name ((evalQuery db c.body).map lookupCell) =
                   cteBindTable db c.name ((evalQuery db c.body).map lookupCell) := by
        funext t
        simp only [cteBindTable]
        split
        · rfl
        · rename_i hnt
          have hne : t ≠ cname := by rw [← hcEq]; simpa using hnt
          exact hother t hne
      rw [hdbEq]
    · have hcNe : c.name ≠ cname := by simpa using hsh
      simp only [hsh, Bool.false_eq_true, ↓reduceIte] at hrest
      exact cteEvalCtePlan_filterTable cname pred db0 hpure rest main
        (cteBindTable db c.name ((evalQuery db c.body).map lookupCell))
        (cteBindTable db' c.name ((evalQuery db c.body).map lookupCell))
        (fun t ht => by simp only [cteBindTable]; split; rfl; exact hother t ht)
        (by
          simp only [cteBindTable]
          have hcb : (cname == c.name) = false := by simp [hcNe.symm]
          rw [hcb]; exact hbind)
        hrest

end PushPredSound

/-! #### Candidate predicate collection and `pushPredIntoCte` -/

mutual
private def cteCandPredsExpr (cname : String) (depth : Nat) : Expr → List Expr
  | .col .. | .lit .. | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteCandPredsExpr cname depth a ++ cteCandPredsExpr cname depth b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteCandPredsExpr cname depth a
  | .caseWhen arms d => cteCandPredsPairs cname depth arms ++ cteCandPredsExpr cname depth d
  | .fn _ xs | .array xs => cteCandPredsList cname depth xs
  | .exists q | .sub q => cteCandPredsSelect cname depth q

private def cteCandPredsList (cname : String) (depth : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => cteCandPredsExpr cname depth e ++ cteCandPredsList cname depth rest

private def cteCandPredsPairs (cname : String) (depth : Nat) : List (Expr × Expr) → List Expr
  | [] => []
  | (c, v) :: rest => cteCandPredsExpr cname depth c ++ cteCandPredsExpr cname depth v ++ cteCandPredsPairs cname depth rest

private def cteCandPredsExprStrList (cname : String) (depth : Nat) : List (Expr × String) → List Expr
  | [] => []
  | (e, _) :: rest => cteCandPredsExpr cname depth e ++ cteCandPredsExprStrList cname depth rest

private def cteCandPredsItem (cname : String) (depth : Nat) : Item → List Expr
  | .derived q => cteCandPredsSelect cname depth q
  | .lateral q => cteCandPredsSelect cname (depth + 1) q
  | .unnest e => cteCandPredsExpr cname (depth + 1) e
  | .magicRecTrail seed .. => cteCandPredsSelect cname depth seed
  | _ => []

private def cteCandPredsItemList (cname : String) (depth : Nat) : List Item → List Expr
  | [] => []
  | i :: rest => cteCandPredsItem cname depth i ++ cteCandPredsItemList cname depth rest

private def cteCandPredsFromList (cname : String) (depth pos : Nat) (filters : List Expr) :
    List From → List Expr
  | [] => []
  | .item (.table n) :: rest =>
      let here := if n == cname then
        filters.filterMap fun fl =>
          if ctePureColPred depth pos fl then some (cteRetargetExpr 0 0 fl) else none
      else []
      here ++ cteCandPredsFromList cname depth (pos + 1) filters rest
  | .item i :: rest =>
      cteCandPredsItem cname depth i ++ cteCandPredsFromList cname depth (pos + 1) filters rest
  | .leftJoin is on :: rest =>
      cteCandPredsItemList cname depth is ++ cteCandPredsExpr cname (depth + 1) on ++
      cteCandPredsFromList cname depth (pos + is.length) filters rest

private def cteCandPredsSelect (cname : String) (depth : Nat) : Select → List Expr
  | .mk _ items froms filter grp _ _ _ =>
      cteCandPredsFromList cname depth 0 filter froms ++
      cteCandPredsExprStrList cname (depth + 1) items ++
      cteCandPredsList cname (depth + 1) filter ++
      (match grp with | none => [] | some ks => cteCandPredsList cname (depth + 1) ks)
  | .unionAll _ a b => cteCandPredsSelect cname depth a ++ cteCandPredsSelect cname depth b
end

private def cteCandPredsTail (cname : String) : List CteDef → Query → List Expr
  | [], main => cteCandPredsSelect cname 0 main
  | c :: rest, main =>
      cteCandPredsSelect cname 0 c.body ++
      (if c.name == cname then [] else cteCandPredsTail cname rest main)

private def ctePushPredIntoBody (cname : String) (body : Query) (rest : List CteDef) (main : Query) :
    Query :=
  match body with
  | .mk false items froms filters none [] 0 none =>
      let cands := cteCandPredsTail cname rest main
      match cands.findSome? fun pred =>
        if ctePureColPred 0 0 pred && cteAllRefsEnforceTail cname pred rest main then
          match cteSubstItemsExpr items pred with
          | some pred' =>
              if filters.any (cteExprEq pred') then none else some pred'
          | none => none
        else none with
      | some pred' => .mk false items froms (filters ++ [pred']) none [] 0 none
      | none => body
  | _ => body

private def ctePushPredLoop : List CteDef → Query → List CteDef
  | [], _ => []
  | c :: rest, main =>
      let body' := ctePushPredIntoBody c.name c.body rest main
      { name := c.name, body := body' } :: ctePushPredLoop rest main

/-- **`pred.pushdown-cte`**: Push predicates shared across all references to a CTE
into the CTE body's `WHERE` clause. -/
def pushPredIntoCte (p : CtePlan) : CtePlan :=
  ⟨ctePushPredLoop p.ctes p.main, p.main⟩

theorem pushPredIntoCte_outputNames (p : CtePlan) :
    (pushPredIntoCte p).outputNames = p.outputNames := rfl

private theorem cteFindSome?_eq_some {β γ : Type} {f : β → Option γ} {xs : List β} {y : γ}
    (h : xs.findSome? f = some y) : ∃ x ∈ xs, f x = some y := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.findSome?_cons] at h
    cases hfa : f a with
    | none =>
      rw [hfa] at h
      obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
    | some z =>
      rw [hfa] at h; cases h
      exact ⟨a, List.mem_cons_self .., hfa⟩

private theorem ctePushPredLoop_sound {α : Type} [Scalar α] [DecidableEq α] :
    ∀ (ctes : List CteDef) (main : Query) (db : Tables α),
      evalCtePlan db ⟨ctePushPredLoop ctes main, main⟩ = evalCtePlan db ⟨ctes, main⟩
  | [], _, _ => rfl
  | c :: rest, main, db => by
    simp only [ctePushPredLoop]
    change evalCtePlan (cteBindTable db c.name ((evalQuery db (ctePushPredIntoBody c.name c.body rest main)).map lookupCell))
        ⟨ctePushPredLoop rest main, main⟩ =
      evalCtePlan (cteBindTable db c.name ((evalQuery db c.body).map lookupCell)) ⟨rest, main⟩
    rw [ctePushPredLoop_sound rest main _]
    unfold ctePushPredIntoBody
    cases hbody : c.body with
    | unionAll _ _ _ => rfl
    | mk dist items froms filters grp ord off lim =>
      cases dist <;> cases grp <;> cases ord <;> cases off <;> cases lim
      case false.none.nil.zero.none =>
        dsimp only
        split
        · rename_i pred' hfind
          obtain ⟨pred, _, hpred⟩ := cteFindSome?_eq_some hfind
          split at hpred
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            split at hpred
            · rename_i pred'' hsub
              split at hpred
              · cases hpred
              · cases hpred
                have hrows := ctePushBody_rows db items froms filters pred pred' hsub
                exact cteEvalCtePlan_filterTable c.name pred db hcond.1 rest main
                  (cteBindTable db c.name ((evalQuery db (.mk false items froms filters none [] 0 none)).map lookupCell))
                  (cteBindTable db c.name ((evalQuery db (.mk false items froms (filters ++ [pred']) none [] 0 none)).map lookupCell))
                  (fun t ht => by simp [cteBindTable, ht])
                  (by simp [cteBindTable, hrows]; rfl)
                  hcond.2
            · cases hpred
          · cases hpred
        · rfl
      all_goals rfl

/-- **Soundness of `pred.pushdown-cte`**: `pushPredIntoCte` preserves `evalCtePlan` row-for-row. -/
theorem pushPredIntoCte_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (p : CtePlan) :
    evalCtePlan db (pushPredIntoCte p) = evalCtePlan db p :=
  ctePushPredLoop_sound p.ctes p.main db


end CypherLean.Sql
