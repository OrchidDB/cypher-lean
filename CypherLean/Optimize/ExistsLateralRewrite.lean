import CypherLean.Optimize.CountDecorrelate

/-!
# Certified `LATERAL COUNT(*) > 0` → `EXISTS` Subquery Rewrite

When Cypher `EXISTS { pattern }` appears inside a disjunction (`OR`), lowering produces a
correlated `LATERAL (SELECT g.v AS name FROM (SELECT COUNT(*) AS v FROM F WHERE conds) AS g)`
entry at the end of `FROM`, referenced only via `name > 0` in `WHERE`.

`existsLateralRewrite` rewrites any trailing `LATERAL COUNT(*)` whose alias is used exclusively
in `col 0 p name > 0` filter comparisons directly into `Expr.exists (SELECT 1 FROM F WHERE conds)`
and drops the `LATERAL` entry from `FROM`.

Main theorems:
- `existsLateralRewrite_outputNames`
- `existsLateralRewrite_sound`
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-- True when `e` is literally `col 0 p name > 0`. -/
def isTargetCountGtZero (p : Nat) (name : String) : Expr → Bool
  | .cmp .gt (.col 0 q c) (.lit (.int 0)) => q == p && c == name
  | _ => false

-- True when every occurrence of column `(0, p, _)` inside `e` is strictly of the form
-- `col 0 p name > 0` (and there are no nested subqueries referencing `(0, p, _)`).
mutual
def exprOnlyExistsGt (p : Nat) (name : String) : Expr → Bool
  | e@(.cmp _ a b) =>
    if isTargetCountGtZero p name e then true
    else exprOnlyExistsGt p name a && exprOnlyExistsGt p name b
  | .col 0 q _ => q != p
  | .col _ _ _ | .lit _ | .countStar => true
  | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    exprOnlyExistsGt p name a && exprOnlyExistsGt p name b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
    exprOnlyExistsGt p name a
  | .caseWhen arms e => armsOnlyExistsGt p name arms && exprOnlyExistsGt p name e
  | .array xs | .fn _ xs => exprsOnlyExistsGt p name xs
  | .exists q | .sub q => q.noCol 0 p

def armsOnlyExistsGt (p : Nat) (name : String) : List (Expr × Expr) → Bool
  | [] => true
  | (a, b) :: rest => exprOnlyExistsGt p name a && exprOnlyExistsGt p name b && armsOnlyExistsGt p name rest

def exprsOnlyExistsGt (p : Nat) (name : String) : List Expr → Bool
  | [] => true
  | x :: rest => exprOnlyExistsGt p name x && exprsOnlyExistsGt p name rest
end

-- Replace every `col 0 p name > 0` with `Expr.exists sub`.
mutual
def exprSubstExistsGt (p : Nat) (name : String) (sub : Select) : Expr → Expr
  | e@(.cmp op a b) =>
    if isTargetCountGtZero p name e then .exists sub
    else .cmp op (exprSubstExistsGt p name sub a) (exprSubstExistsGt p name sub b)
  | .arith op a b => .arith op (exprSubstExistsGt p name sub a) (exprSubstExistsGt p name sub b)
  | .and a b => .and (exprSubstExistsGt p name sub a) (exprSubstExistsGt p name sub b)
  | .or a b => .or (exprSubstExistsGt p name sub a) (exprSubstExistsGt p name sub b)
  | .strPred op a b => .strPred op (exprSubstExistsGt p name sub a) (exprSubstExistsGt p name sub b)
  | .not a => .not (exprSubstExistsGt p name sub a)
  | .isNull a => .isNull (exprSubstExistsGt p name sub a)
  | .isNotNull a => .isNotNull (exprSubstExistsGt p name sub a)
  | .size a => .size (exprSubstExistsGt p name sub a)
  | .abs a => .abs (exprSubstExistsGt p name sub a)
  | .agg fn a => .agg fn (exprSubstExistsGt p name sub a)
  | .caseWhen arms e => .caseWhen (armsSubstExistsGt p name sub arms) (exprSubstExistsGt p name sub e)
  | .array xs => .array (exprsSubstExistsGt p name sub xs)
  | .fn f xs => .fn f (exprsSubstExistsGt p name sub xs)
  | e => e

def armsSubstExistsGt (p : Nat) (name : String) (sub : Select) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (a, b) :: rest => (exprSubstExistsGt p name sub a, exprSubstExistsGt p name sub b) :: armsSubstExistsGt p name sub rest

def exprsSubstExistsGt (p : Nat) (name : String) (sub : Select) : List Expr → List Expr
  | [] => []
  | x :: rest => exprSubstExistsGt p name sub x :: exprsSubstExistsGt p name sub rest
end

/-- Split a non-empty `FROM` list into `(init, last)`. -/
private def splitLastFrom : List From → Option (List From × Item)
  | [] => none
  | [.item i] => some ([], i)
  | [_] => none
  | f :: rest =>
    match splitLastFrom rest with
    | some (init, i) => some (f :: init, i)
    | none => none

private theorem splitLastFrom_spec : ∀ {fs L : List From} {i : Item},
    splitLastFrom fs = some (L, i) → fs = L ++ [.item i]
  | [], _, _, h => by simp [splitLastFrom] at h
  | [.item i'], L, i, h => by simp [splitLastFrom] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | [.leftJoin _ _], _, _, h => by simp [splitLastFrom] at h
  | f :: g :: rest, L, i, h => by
    simp only [splitLastFrom] at h
    cases hsub : splitLastFrom (g :: rest) with
    | none => simp [hsub] at h
    | some res =>
      rcases res with ⟨init, i0⟩
      simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact congrArg (f :: ·) (splitLastFrom_spec hsub)

/-- One step of rewriting a trailing `LATERAL COUNT(*)` used only via `> 0` into `EXISTS`. -/
def existsLateralStep : Select → Option Select
  | .mk d items froms filter grp ord off lim =>
    match splitLastFrom froms with
    | some (L, i) =>
      match matchCountLateral i with
      | some (name, _, F, conds) =>
        let p := width L
        if items.all (fun it => it.1.noCol 0 p) &&
           grp.all (exprsNoCol 0 p) &&
           exprsOnlyExistsGt p name filter then
          let sub : Select := .mk false [(.lit (.int 1), "_")] F conds none [] 0 none
          some (.mk d items L (exprsSubstExistsGt p name sub filter) grp ord off lim)
        else none
      | none => none
    | none => none
  | .unionAll .. => none

def existsLateralLoop : Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match existsLateralStep q with
    | some q' => existsLateralLoop n q'
    | none => q

/-- Certified `LATERAL COUNT(*) > 0` → `EXISTS` rewrite across top-level `SELECT` / `UNION ALL`. -/
def existsLateralRewrite : Query → Query
  | q@(.mk _ _ froms _ _ _ _ _) => existsLateralLoop froms.length q
  | .unionAll cols a b => .unionAll cols (existsLateralRewrite a) (existsLateralRewrite b)

private theorem existsLateralStep_outputNames : ∀ {q q' : Select},
    existsLateralStep q = some q' → q'.outputNames = q.outputNames
  | .mk .., _, h => by
    simp only [existsLateralStep] at h
    split at h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
    · cases h
  | .unionAll .., _, h => by simp [existsLateralStep] at h

private theorem existsLateralLoop_outputNames : ∀ (n : Nat) (q : Select),
    (existsLateralLoop n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold existsLateralLoop
    cases h : existsLateralStep q with
    | none => rfl
    | some q' => rw [existsLateralLoop_outputNames n q', existsLateralStep_outputNames h]

theorem existsLateralRewrite_outputNames : ∀ (q : Query),
    (existsLateralRewrite q).outputNames = q.outputNames
  | .mk _ _ froms _ _ _ _ _ => existsLateralLoop_outputNames froms.length _
  | .unionAll cols a b => by simp [existsLateralRewrite, Select.outputNames]

section Soundness

variable {α : Type} [Scalar α] [DecidableEq α]

/-- Two stacks where level 0 differs only by an extra trailing row `r` at position `p`. -/
private def AppendTopRel (p : Nat) (_d : Nat) (S1 S2 : Stack α) : Prop :=
  S1 = S2 ∨ ∃ lv r tail, S1 = (lv ++ [r]) :: tail ∧ S2 = lv :: tail ∧ lv.length = p

private theorem appendTopRel_push (p d : Nat) (S1 S2 : Stack α) (lv : Level α)
    (h : AppendTopRel p d S1 S2) :
    AppendTopRel p (nextDepth none d) (S1 ++ [lv]) (S2 ++ [lv]) := by
  rcases h with rfl | ⟨lv0, r, tail, rfl, rfl, hlen⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨lv0, r, tail ++ [lv], rfl, rfl, hlen⟩

private theorem noCol_appendTop_spec (db : Tables α) (p : Nat) :
    MapColsSpec db none (noColPred 0 p) (fun l q c => .col l q c) (AppendTopRel p) where
  push d S1 S2 lv h _ := appendTopRel_push p d S1 S2 lv h
  onStop _ _ _ _ h := by cases h
  onCol _ S1 S2 _ _ l q c h _ hp := by
    have hne_pair : ¬ (l = 0 ∧ q = p) := by
      simp [noColPred] at hp
      exact fun ⟨h1, h2⟩ => hp.elim (fun h => h h1) (fun h => h h2)
    rcases h with rfl | ⟨lv0, r, tail, rfl, rfl, hlen⟩
    · rfl
    · cases l with
      | zero =>
        simp only [evalExpr, lookupCol, List.getElem?_cons_zero]
        have hne : q ≠ p := fun hq => hne_pair ⟨rfl, hq⟩
        by_cases hlt : q < lv0.length
        · rw [List.getElem?_append_left hlt]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      | succ l' => rfl

private theorem evalExpr_dropTrailing (db : Tables α) {p : Nat} {lv : Level α} {r : Row α}
    (hlen : lv.length = p) (grp1 grp2 : List (Level α)) (e : Expr) (hnc : e.noCol 0 p = true)
    (hgrp : Forall2 (fun a b => AppendTopRel p 0 [a] [b]) grp1 grp2) :
    evalExpr db [lv] grp2 e = evalExpr db [lv ++ [r]] grp1 e := by
  have hrel : AppendTopRel p 0 [lv ++ [r]] [lv] := Or.inr ⟨lv, r, [], rfl, rfl, hlen⟩
  have hspec := evalExpr_mapCols (noCol_appendTop_spec db p) hrel hgrp e hnc
  simpa [Expr.mapCols_id] using hspec

private theorem evalSelect_dropTrailing (db : Tables α) {p : Nat} {lv : Level α} {r : Row α}
    (hlen : lv.length = p) (q : Select) (hnc : q.noCol 0 p = true) :
    evalSelect db [lv] q = evalSelect db [lv ++ [r]] q := by
  have hrel : AppendTopRel p 0 [lv ++ [r]] [lv] := Or.inr ⟨lv, r, [], rfl, rfl, hlen⟩
  have hspec := evalSelect_mapCols (noCol_appendTop_spec db p) hrel q hnc
  simpa [Select.mapCols_id] using hspec

private theorem eval_countLateral_single (db : Tables α) (lv : Level α)
    {i : Item} {name innerCol : String} {F : List From} {conds : List Expr}
    (hm : matchCountLateral i = some (name, innerCol, F, conds)) :
    let rows := (evalFroms db [lv] F [[]]).filter fun lv' => holdsAll db ([lv] ++ [lv']) conds
    evalItem db [] lv i = [lookupCell [(name, some (Scalar.ofNat rows.length))]] := by
  have hi := matchCountLateral_eq hm
  subst hi
  simp [countLateral, evalItem, evalSelect, evalFroms, evalItems, evalExpr, holdsAll, window,
    orderRows_nil, lookupCol, lookupCell]

private theorem eval_exists_eq_gt_zero (db : Tables α) (lv : Level α)
    (F : List From) (conds : List Expr) :
    let rows := (evalFroms db [lv] F [[]]).filter fun lv' => holdsAll db ([lv] ++ [lv']) conds
    evalExpr db [lv] [] (.exists (.mk false [(.lit (.int 1), "_")] F conds none [] 0 none)) =
    some (Scalar.ofBool (decide (rows.length > 0))) := by
  simp only [evalExpr, evalSelect, orderRows_nil, window, List.drop_zero]
  congr 1; congr 1
  cases h : (evalFroms db [lv] F [[]]).filter fun lv' => holdsAll db ([lv] ++ [lv']) conds <;> simp

private theorem cmpVal_gt_nat_zero (n : Nat) :
    cmpCell .gt (some (Scalar.ofNat n : α)) (Scalar.ofLit (.int 0)) = some (Scalar.ofBool (decide (n > 0))) := by
  rw [Scalar.ofLit_zero]
  simp only [cmpCell, cmpVal, Scalar.compare_ofNat_zero]
  cases n with
  | zero => simp [Option.map]; rfl
  | succ _ => simp [Option.map]

private theorem isTargetCountGtZero_eq {p : Nat} {name : String} {e : Expr}
    (h : isTargetCountGtZero p name e = true) :
    e = .cmp .gt (.col 0 p name) (.lit (.int 0)) := by
  cases e with
  | cmp op a b =>
    cases op with
    | gt =>
      cases a with
      | col l q c =>
        cases l with
        | zero =>
          cases b with
          | lit lv =>
            cases lv with
            | int iv =>
              cases iv with
              | ofNat nv =>
                cases nv with
                | zero =>
                  simp [isTargetCountGtZero] at h
                  obtain ⟨rfl, rfl⟩ := h; rfl
                | succ _ => cases h
              | negSucc _ => simp [isTargetCountGtZero] at h
            | _ => simp [isTargetCountGtZero] at h
          | _ => simp [isTargetCountGtZero] at h
        | succ _ => simp [isTargetCountGtZero] at h
      | _ => simp [isTargetCountGtZero] at h
    | _ => simp [isTargetCountGtZero] at h
  | _ => simp [isTargetCountGtZero] at h

mutual
private theorem evalExpr_substExistsGt (db : Tables α) (p : Nat) (name : String)
    (lv : Level α) (F : List From) (conds : List Expr) (hlen : lv.length = p) :
    let rows := (evalFroms db [lv] F [[]]).filter fun lv' => holdsAll db ([lv] ++ [lv']) conds
    let r : Row α := lookupCell [(name, some (Scalar.ofNat rows.length))]
    let sub : Select := .mk false [(.lit (.int 1), "_")] F conds none [] 0 none
    ∀ (e : Expr), exprOnlyExistsGt p name e = true →
      evalExpr db [lv] [] (exprSubstExistsGt p name sub e) = evalExpr db [lv ++ [r]] [] e
  | .cmp op a b, hok => by
    cases ht : isTargetCountGtZero p name (.cmp op a b) with
    | true =>
      have heq := isTargetCountGtZero_eq ht
      injection heq with hop ha hb
      subst hop; subst ha; subst hb
      simp only [exprSubstExistsGt, ht, ↓reduceIte]
      rw [eval_exists_eq_gt_zero]
      simp only [evalExpr, lookupCol, List.getElem?_cons_zero]
      rw [List.getElem?_append_right (by omega), show p - lv.length = 0 by omega]
      simp only [List.getElem?_cons_zero, lookupCell, List.find?, beq_self_eq_true, ↓reduceIte]
      exact (cmpVal_gt_nat_zero (α := α) _).symm
    | false =>
      simp only [exprOnlyExistsGt, ht, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      simp only [exprSubstExistsGt, ht, Bool.false_eq_true, ↓reduceIte, evalExpr]
      rw [evalExpr_substExistsGt db p name lv F conds hlen a hok.1,
          evalExpr_substExistsGt db p name lv F conds hlen b hok.2]
  | .col 0 q c, hok => by
    simp only [exprOnlyExistsGt, bne_iff_ne] at hok
    simp only [exprSubstExistsGt, evalExpr, lookupCol, List.getElem?_cons_zero]
    by_cases hlt : q < lv.length
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  | .col (_ + 1) _ _, _ => rfl
  | .lit _, _ => rfl
  | .countStar, _ => rfl
  | .arith _ a b, hok => by
    simp only [exprOnlyExistsGt, Bool.and_eq_true] at hok
    simp only [exprSubstExistsGt, evalExpr]
    rw [evalExpr_substExistsGt db p name lv F conds hlen a hok.1,
        evalExpr_substExistsGt db p name lv F conds hlen b hok.2]
  | .and a b, hok => by
    simp only [exprOnlyExistsGt, Bool.and_eq_true] at hok
    simp only [exprSubstExistsGt, evalExpr]
    rw [evalExpr_substExistsGt db p name lv F conds hlen a hok.1,
        evalExpr_substExistsGt db p name lv F conds hlen b hok.2]
  | .or a b, hok => by
    simp only [exprOnlyExistsGt, Bool.and_eq_true] at hok
    simp only [exprSubstExistsGt, evalExpr]
    rw [evalExpr_substExistsGt db p name lv F conds hlen a hok.1,
        evalExpr_substExistsGt db p name lv F conds hlen b hok.2]
  | .strPred _ a b, hok => by
    simp only [exprOnlyExistsGt, Bool.and_eq_true] at hok
    simp only [exprSubstExistsGt, evalExpr]
    rw [evalExpr_substExistsGt db p name lv F conds hlen a hok.1,
        evalExpr_substExistsGt db p name lv F conds hlen b hok.2]
  | .not a, hok => by
    simp only [exprOnlyExistsGt] at hok; simp only [exprSubstExistsGt, evalExpr]
    rw [evalExpr_substExistsGt db p name lv F conds hlen a hok]
  | .isNull a, hok => by
    simp only [exprOnlyExistsGt] at hok; simp only [exprSubstExistsGt, evalExpr]
    rw [evalExpr_substExistsGt db p name lv F conds hlen a hok]
  | .isNotNull a, hok => by
    simp only [exprOnlyExistsGt] at hok; simp only [exprSubstExistsGt, evalExpr]
    rw [evalExpr_substExistsGt db p name lv F conds hlen a hok]
  | .size a, hok => by
    simp only [exprOnlyExistsGt] at hok; simp only [exprSubstExistsGt, evalExpr]
    rw [evalExpr_substExistsGt db p name lv F conds hlen a hok]
  | .abs a, hok => by
    simp only [exprOnlyExistsGt] at hok; simp only [exprSubstExistsGt, evalExpr]
    rw [evalExpr_substExistsGt db p name lv F conds hlen a hok]
  | .agg _ _, _ => rfl
  | .caseWhen arms e, hok => by
    simp only [exprOnlyExistsGt, Bool.and_eq_true] at hok
    simp only [exprSubstExistsGt, evalExpr]
    rw [evalArms_substExistsGt db p name lv F conds hlen arms hok.1,
        evalExpr_substExistsGt db p name lv F conds hlen e hok.2]
  | .array xs, hok => by
    simp only [exprOnlyExistsGt] at hok; simp only [exprSubstExistsGt, evalExpr]
    rw [evalValues_substExistsGt db p name lv F conds hlen xs hok]
  | .fn _ xs, hok => by
    simp only [exprOnlyExistsGt] at hok; simp only [exprSubstExistsGt, evalExpr]
    rw [evalValues_substExistsGt db p name lv F conds hlen xs hok]
  | .exists q, hok => by
    simp only [exprOnlyExistsGt] at hok; simp only [exprSubstExistsGt, evalExpr]
    rw [evalSelect_dropTrailing db hlen q hok]
  | .sub q, hok => by
    simp only [exprOnlyExistsGt] at hok; simp only [exprSubstExistsGt, evalExpr]
    rw [evalSelect_dropTrailing db hlen q hok]

private theorem evalArms_substExistsGt (db : Tables α) (p : Nat) (name : String)
    (lv : Level α) (F : List From) (conds : List Expr) (hlen : lv.length = p) :
    let rows := (evalFroms db [lv] F [[]]).filter fun lv' => holdsAll db ([lv] ++ [lv']) conds
    let r : Row α := lookupCell [(name, some (Scalar.ofNat rows.length))]
    let sub : Select := .mk false [(.lit (.int 1), "_")] F conds none [] 0 none
    ∀ (arms : List (Expr × Expr)), armsOnlyExistsGt p name arms = true →
      evalArms db [lv] [] (armsSubstExistsGt p name sub arms) = evalArms db [lv ++ [r]] [] arms
  | [], _ => rfl
  | (a, b) :: rest, hok => by
    simp only [armsOnlyExistsGt, Bool.and_eq_true] at hok
    simp only [armsSubstExistsGt, evalArms]
    rw [evalExpr_substExistsGt db p name lv F conds hlen a hok.1.1,
        evalExpr_substExistsGt db p name lv F conds hlen b hok.1.2,
        evalArms_substExistsGt db p name lv F conds hlen rest hok.2]

private theorem evalValues_substExistsGt (db : Tables α) (p : Nat) (name : String)
    (lv : Level α) (F : List From) (conds : List Expr) (hlen : lv.length = p) :
    let rows := (evalFroms db [lv] F [[]]).filter fun lv' => holdsAll db ([lv] ++ [lv']) conds
    let r : Row α := lookupCell [(name, some (Scalar.ofNat rows.length))]
    let sub : Select := .mk false [(.lit (.int 1), "_")] F conds none [] 0 none
    ∀ (xs : List Expr), exprsOnlyExistsGt p name xs = true →
      evalValues db [lv] [] (exprsSubstExistsGt p name sub xs) = evalValues db [lv ++ [r]] [] xs
  | [], _ => rfl
  | x :: rest, hok => by
    simp only [exprsOnlyExistsGt, Bool.and_eq_true] at hok
    simp only [exprsSubstExistsGt, evalValues]
    rw [evalExpr_substExistsGt db p name lv F conds hlen x hok.1,
        evalValues_substExistsGt db p name lv F conds hlen rest hok.2]
end

private theorem holdsAll_substExistsGt (db : Tables α) (p : Nat) (name : String)
    (lv : Level α) (F : List From) (conds : List Expr) (hlen : lv.length = p) :
    let rows := (evalFroms db [lv] F [[]]).filter fun lv' => holdsAll db ([lv] ++ [lv']) conds
    let r : Row α := lookupCell [(name, some (Scalar.ofNat rows.length))]
    let sub : Select := .mk false [(.lit (.int 1), "_")] F conds none [] 0 none
    ∀ (fs : List Expr), exprsOnlyExistsGt p name fs = true →
      holdsAll db [lv] (exprsSubstExistsGt p name sub fs) = holdsAll db [lv ++ [r]] fs
  | [], _ => rfl
  | f :: rest, hok => by
    simp only [exprsOnlyExistsGt, Bool.and_eq_true] at hok
    simp only [exprsSubstExistsGt, holdsAll]
    rw [evalExpr_substExistsGt db p name lv F conds hlen f hok.1,
        holdsAll_substExistsGt db p name lv F conds hlen rest hok.2]

private theorem existsLateralStep_sound (db : Tables α) :
    ∀ {q q' : Select}, existsLateralStep q = some q' →
      evalSelect db [] q' = evalSelect db [] q
  | .unionAll .., _, h => by simp [existsLateralStep] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [existsLateralStep] at h
    cases hsplit : splitLastFrom froms with
    | none => simp [hsplit] at h
    | some res =>
      rcases res with ⟨L, i⟩
      simp only [hsplit] at h
      cases hmc : matchCountLateral i with
      | none => simp [hmc] at h
      | some mc =>
        rcases mc with ⟨name, innerCol, F, conds⟩
        simp only [hmc] at h
        split at h
        · rename_i hcond
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨⟨hitems_nc, hgrp_nc⟩, hfilt_ok⟩ := hcond
          have hfs := splitLastFrom_spec hsplit
          subst hfs
          let p := width L
          let sub : Select := .mk false [(.lit (.int 1), "_")] F conds none [] 0 none
          let rowOf : Level α → Row α := fun lv =>
            let rows := (evalFroms db [lv] F [[]]).filter fun lv' => holdsAll db ([lv] ++ [lv']) conds
            lookupCell [(name, some (Scalar.ofNat rows.length))]
          have hfroms_eq : evalFroms db [] (L ++ [.item i]) [[]] =
              (evalFroms db [] L [[]]).map fun lv => lv ++ [rowOf lv] := by
            rw [evalFroms_append]
            simp only [evalFroms]
            induction (evalFroms db [] L [[]]) with
            | nil => rfl
            | cons lv rest ih =>
              simp only [List.flatMap_cons, List.map_cons, eval_countLateral_single db lv hmc]
              simp [rowOf, ih]
          have hlen_L : ∀ lv ∈ evalFroms db [] L [[]], lv.length = p := by
            intro lv hlv
            have := evalFroms_width_eq db [] L 0 [[]] (fun x hx => by simp at hx; subst hx; rfl) lv hlv
            simpa [p] using this
          have hfilt_eq :
              (evalFroms db [] (L ++ [.item i]) [[]]).filter (fun lv => holdsAll db ([] ++ [lv]) filter) =
              ((evalFroms db [] L [[]]).filter (fun lv => holdsAll db ([] ++ [lv]) (exprsSubstExistsGt p name sub filter))).map
                fun lv => lv ++ [rowOf lv] := by
            rw [hfroms_eq, List.filter_map]
            congr 1
            apply List.filter_congr
            intro lv hlv
            simp only [List.nil_append, Function.comp_apply]
            exact (holdsAll_substExistsGt db p name lv F conds (hlen_L lv hlv) filter hfilt_ok).symm
          have hrel_map : ∀ (xs : List (Level α)), (∀ lv ∈ xs, lv.length = p) →
              Forall2 (fun a b => AppendTopRel p 0 [a] [b]) (xs.map fun lv => lv ++ [rowOf lv]) xs := by
            intro xs hxs
            induction xs with
            | nil => exact .nil
            | cons lv rest ih =>
              exact .cons (Or.inr ⟨lv, rowOf lv, [], rfl, rfl, hxs lv (List.mem_cons_self ..)⟩)
                (ih fun x hx => hxs x (List.mem_cons_of_mem _ hx))
          have hevalItems_eq : ∀ (its : List (Expr × String)),
              its.all (fun it => it.1.noCol 0 p) = true →
              ∀ (lv : Level α) (g : List (Level α)),
              lv.length = p → (∀ x ∈ g, x.length = p) →
              evalItems db [lv] g its =
              evalItems db [lv ++ [rowOf lv]] (g.map fun x => x ++ [rowOf x]) its := by
            intro its hits lv g hlv hg
            induction its with
            | nil => rfl
            | cons it rest ih =>
              simp only [List.all_cons, Bool.and_eq_true] at hits
              simp only [evalItems, List.map_cons]
              rw [evalExpr_dropTrailing db (r := rowOf lv) hlv
                (g.map fun x => x ++ [rowOf x]) g it.1 hits.1 (hrel_map g hg), ih hits.2]
          let kept := (evalFroms db [] L [[]]).filter
            (fun lv => holdsAll db ([] ++ [lv]) (exprsSubstExistsGt p name sub filter))
          have hkept_len : ∀ lv ∈ kept, lv.length = p :=
            fun lv hlv => hlen_L lv (List.mem_filter.mp hlv).1
          have hpre_eq :
              (match grp with
                | none => kept.map fun lv => evalItems db ([] ++ [lv]) [lv] items
                | some [] => [evalItems db ([] ++ [kept.headD []]) kept items]
                | some ks => (groupBy (fun lv => evalKeys db ([] ++ [lv]) ks) kept).map
                    fun (g : List (Level α)) => evalItems db ([] ++ [g.headD []]) g items) =
              (match grp with
                | none => (kept.map fun lv => lv ++ [rowOf lv]).map fun lv => evalItems db ([] ++ [lv]) [lv] items
                | some [] => [evalItems db ([] ++ [(kept.map fun lv => lv ++ [rowOf lv]).headD []])
                    (kept.map fun lv => lv ++ [rowOf lv]) items]
                | some ks => (groupBy (fun lv => evalKeys db ([] ++ [lv]) ks) (kept.map fun lv => lv ++ [rowOf lv])).map
                    fun (g : List (Level α)) => evalItems db ([] ++ [g.headD []]) g items) := by
            cases grp with
            | none =>
              rw [List.map_map]
              apply List.map_congr_left
              intro lv hlv
              have hl := hkept_len lv hlv
              simpa using hevalItems_eq items hitems_nc lv [lv] hl (fun x hx => by simp at hx; subst hx; exact hl)
            | some ks =>
              cases ks with
              | nil =>
                cases hkept : kept with
                | nil => rfl
                | cons lv0 rest =>
                  have hlv0 : lv0.length = p := hkept_len lv0 (by rw [hkept]; exact List.mem_cons_self ..)
                  have hall : ∀ x ∈ lv0 :: rest, x.length = p := fun x hx => hkept_len x (by rw [hkept]; exact hx)
                  simpa using hevalItems_eq items hitems_nc lv0 (lv0 :: rest) hlv0 hall
              | cons k ks' =>
                simp only [Option.all_some] at hgrp_nc
                have hkey_eq : ∀ lv ∈ kept,
                    evalKeys db [lv ++ [rowOf lv]] (k :: ks') = evalKeys db [lv] (k :: ks') := by
                  intro lv hlv
                  have hl := hkept_len lv hlv
                  rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
                  have hrel1 : AppendTopRel p 0 [lv ++ [rowOf lv]] [lv] :=
                    Or.inr ⟨lv, rowOf lv, [], rfl, rfl, hl⟩
                  have hspec := evalValues_mapCols (noCol_appendTop_spec db p) hrel1
                    .nil (k :: ks') hgrp_nc
                  simpa [exprsMapCols_id] using hspec.symm
                have hgb := groupBy_map (fun lv => evalKeys db [lv] (k :: ks'))
                  (fun lv => lv ++ [rowOf lv]) kept
                have hcongr : groupBy (fun lv => evalKeys db [lv ++ [rowOf lv]] (k :: ks')) kept =
                    groupBy (fun lv => evalKeys db [lv] (k :: ks')) kept :=
                  groupBy_congr_fun _ _ _ hkey_eq
                simp only [List.nil_append]
                rw [hgb, hcongr, List.map_map]
                apply List.map_congr_left
                intro g hg
                have hne : g ≠ [] := groupBy_nonempty (fun lv => evalKeys db [lv] (k :: ks')) kept g hg
                have hsub : ∀ x ∈ g, x ∈ kept := fun x hx =>
                  groupBy_mem_subset (fun lv => evalKeys db [lv] (k :: ks')) kept g hg x hx
                cases g with
                | nil => exact absurd rfl hne
                | cons lv0 rest =>
                  have hlv0 : lv0.length = p := hkept_len lv0 (hsub lv0 (List.mem_cons_self ..))
                  have hall : ∀ x ∈ lv0 :: rest, x.length = p := fun x hx => hkept_len x (hsub x hx)
                  simpa using hevalItems_eq items hitems_nc lv0 (lv0 :: rest) hlv0 hall
          have hpre' :
              (match grp with
                | none => kept.map fun lv => (lv, [lv])
                | some [] => [(kept.headD [], kept)]
                | some ks => (groupBy (fun lv => evalKeys db ([] ++ [lv]) ks) kept).map fun (g : List (Level α)) => (g.headD [], g)).map
                (fun (g : Level α × List (Level α)) => evalItems db ([] ++ [g.1]) g.2 items) =
              (match grp with
                | none => (kept.map fun lv => lv ++ [rowOf lv]).map fun lv => (lv, [lv])
                | some [] => [((kept.map fun lv => lv ++ [rowOf lv]).headD [], kept.map fun lv => lv ++ [rowOf lv])]
                | some ks => (groupBy (fun lv => evalKeys db ([] ++ [lv]) ks) (kept.map fun lv => lv ++ [rowOf lv])).map fun (g : List (Level α)) => (g.headD [], g)).map
                (fun (g : Level α × List (Level α)) => evalItems db ([] ++ [g.1]) g.2 items) := by
            cases grp with
            | none =>
              dsimp only at hpre_eq
              simp only [List.map_map, Function.comp_def] at hpre_eq ⊢
              exact hpre_eq
            | some ks =>
              cases ks with
              | nil => simpa using hpre_eq
              | cons k ks' =>
                dsimp only at hpre_eq
                simp only [List.map_map, Function.comp_def] at hpre_eq ⊢
                exact hpre_eq
          unfold evalSelect
          simp only [hfilt_eq]
          exact congrArg (fun x => window off lim (orderRows ord (if d then uniqueBy id x else x))) hpre'
        · simp at h

private theorem existsLateralLoop_sound (db : Tables α) :
    ∀ (n : Nat) (q : Select), evalSelect db [] (existsLateralLoop n q) = evalSelect db [] q
  | 0, _ => rfl
  | n + 1, q => by
    unfold existsLateralLoop
    cases h : existsLateralStep q with
    | none => rfl
    | some q' => rw [existsLateralLoop_sound db n q', existsLateralStep_sound db h]

/-- **`existsLateralRewrite_sound`**: rewriting trailing `LATERAL COUNT(*) > 0` into `EXISTS`
preserves `evalQuery db` row-for-row on every database. -/
theorem existsLateralRewrite_sound (db : Tables α) :
    ∀ (q : Query), evalQuery db (existsLateralRewrite q) = evalQuery db q
  | .mk _ _ froms _ _ _ _ _ => existsLateralLoop_sound db froms.length _
  | .unionAll cols a b => by
    have ha := existsLateralRewrite_sound db a
    have hb := existsLateralRewrite_sound db b
    simp only [existsLateralRewrite, evalQuery, evalSelect] at ha hb ⊢
    rw [ha, hb]

end Soundness

end CypherLean.Sql
