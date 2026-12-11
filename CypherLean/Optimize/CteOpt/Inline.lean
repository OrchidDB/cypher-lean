import CypherLean.Optimize.CteOpt.Base

namespace CypherLean.Sql

open CypherLean

/-! ## Section 3: Pass 1 — `merge.cte-inline` (`cteInline`) -/

mutual
private def cteCountTableRefsExpr (cname : String) : Expr → Nat × Bool
  | .col .. | .lit .. | .countStar => (0, true)
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      let (c1, ok1) := cteCountTableRefsExpr cname a
      let (c2, ok2) := cteCountTableRefsExpr cname b
      (c1 + c2, ok1 && ok2)
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteCountTableRefsExpr cname a
  | .caseWhen arms e =>
      let (c1, ok1) := cteCountTableRefsExprPairList cname arms
      let (c2, ok2) := cteCountTableRefsExpr cname e
      (c1 + c2, ok1 && ok2)
  | .fn _ xs | .array xs => cteCountTableRefsExprList cname xs
  | .exists q | .sub q => cteCountTableRefsSelect cname q

private def cteCountTableRefsExprList (cname : String) : List Expr → Nat × Bool
  | [] => (0, true)
  | e :: rest =>
      let (c1, ok1) := cteCountTableRefsExpr cname e
      let (c2, ok2) := cteCountTableRefsExprList cname rest
      (c1 + c2, ok1 && ok2)

private def cteCountTableRefsExprPairList (cname : String) : List (Expr × Expr) → Nat × Bool
  | [] => (0, true)
  | (a, b) :: rest =>
      let (c1, ok1) := cteCountTableRefsExpr cname a
      let (c2, ok2) := cteCountTableRefsExpr cname b
      let (c3, ok3) := cteCountTableRefsExprPairList cname rest
      (c1 + c2 + c3, ok1 && ok2 && ok3)

private def cteCountTableRefsStrExprList (cname : String) : List (String × Expr) → Nat × Bool
  | [] => (0, true)
  | (_, e) :: rest =>
      let (c1, ok1) := cteCountTableRefsExpr cname e
      let (c2, ok2) := cteCountTableRefsStrExprList cname rest
      (c1 + c2, ok1 && ok2)

private def cteCountTableRefsNatExprList (cname : String) : List (Nat × Expr) → Nat × Bool
  | [] => (0, true)
  | (_, e) :: rest =>
      let (c1, ok1) := cteCountTableRefsExpr cname e
      let (c2, ok2) := cteCountTableRefsNatExprList cname rest
      (c1 + c2, ok1 && ok2)

private def cteCountTableRefsExprListList (cname : String) : List (List Expr) → Nat × Bool
  | [] => (0, true)
  | xs :: rest =>
      let (c1, ok1) := cteCountTableRefsExprList cname xs
      let (c2, ok2) := cteCountTableRefsExprListList cname rest
      (c1 + c2, ok1 && ok2)

private def cteCountTableRefsExprStrList (cname : String) : List (Expr × String) → Nat × Bool
  | [] => (0, true)
  | (e, _) :: rest =>
      let (c1, ok1) := cteCountTableRefsExpr cname e
      let (c2, ok2) := cteCountTableRefsExprStrList cname rest
      (c1 + c2, ok1 && ok2)

private def cteCountTableRefsItem (cname : String) : Item → Nat × Bool
  | .table n => if n == cname then (1, true) else (0, true)
  | .derived q | .lateral q => cteCountTableRefsSelect cname q
  | .unnest e => cteCountTableRefsExpr cname e
  | .recTrail et _ _ _ tt _ _ _ sk sc prior kf =>
      let (c1, ok1) := cteCountTableRefsExprList cname sk
      let (c2, ok2) := cteCountTableRefsStrExprList cname sc
      let (c3, ok3) := cteCountTableRefsExprListList cname prior
      let (c4, ok4) := cteCountTableRefsNatExprList cname kf
      (c1 + c2 + c3 + c4, et != cname && tt != cname && ok1 && ok2 && ok3 && ok4)
  | .magicRecTrail seed et _ _ _ tt _ _ _ kf =>
      let (c1, ok1) := cteCountTableRefsSelect cname seed
      let (c2, ok2) := cteCountTableRefsNatExprList cname kf
      (c1 + c2, et != cname && tt != cname && ok1 && ok2)
  | .reach et _ _ tt _ sk | .minDepthReach et _ _ tt _ sk =>
      let (c1, ok1) := cteCountTableRefsExprList cname sk
      (c1, et != cname && tt != cname && ok1)
  | .windowAgg tbl _ _ _ => (0, tbl != cname)

private def cteCountTableRefsItemList (cname : String) : List Item → Nat × Bool
  | [] => (0, true)
  | i :: rest =>
      let (c1, ok1) := cteCountTableRefsItem cname i
      let (c2, ok2) := cteCountTableRefsItemList cname rest
      (c1 + c2, ok1 && ok2)

private def cteCountTableRefsFrom (cname : String) : From → Nat × Bool
  | .item i => cteCountTableRefsItem cname i
  | .leftJoin is on =>
      let (c1, ok1) := cteCountTableRefsItemList cname is
      let (c2, ok2) := cteCountTableRefsExpr cname on
      (c1 + c2, ok1 && ok2)

private def cteCountTableRefsFromList (cname : String) : List From → Nat × Bool
  | [] => (0, true)
  | f :: rest =>
      let (c1, ok1) := cteCountTableRefsFrom cname f
      let (c2, ok2) := cteCountTableRefsFromList cname rest
      (c1 + c2, ok1 && ok2)

private def cteCountTableRefsSelect (cname : String) : Select → Nat × Bool
  | .mk _ items froms filter grp _ _ _ =>
      let (c1, ok1) := cteCountTableRefsExprStrList cname items
      let (c2, ok2) := cteCountTableRefsFromList cname froms
      let (c3, ok3) := cteCountTableRefsExprList cname filter
      let (c4, ok4) := match grp with | none => (0, true) | some ks => cteCountTableRefsExprList cname ks
      (c1 + c2 + c3 + c4, ok1 && ok2 && ok3 && ok4)
  | .unionAll _ a b =>
      let (c1, ok1) := cteCountTableRefsSelect cname a
      let (c2, ok2) := cteCountTableRefsSelect cname b
      (c1 + c2, ok1 && ok2)
end

/-- Count inlinable references to `cname` and check whether all references are inlinable
in `(rest, main)` up to the first CTE that shadows `cname`. -/
private def cteCountRefsInTail (cname : String) : List CteDef → Query → Nat × Bool
  | [], main => cteCountTableRefsSelect cname main
  | c :: rest, main =>
      let (c1, ok1) := cteCountTableRefsSelect cname c.body
      if c.name == cname then (c1, ok1)
      else
        let (c2, ok2) := cteCountRefsInTail cname rest main
        (c1 + c2, ok1 && ok2)

mutual
private def cteInlineSubstExpr (cname : String) (body : Query) (depth : Nat) : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .cmp op a b => .cmp op (cteInlineSubstExpr cname body depth a) (cteInlineSubstExpr cname body depth b)
  | .arith op a b => .arith op (cteInlineSubstExpr cname body depth a) (cteInlineSubstExpr cname body depth b)
  | .and a b => .and (cteInlineSubstExpr cname body depth a) (cteInlineSubstExpr cname body depth b)
  | .or a b => .or (cteInlineSubstExpr cname body depth a) (cteInlineSubstExpr cname body depth b)
  | .not a => .not (cteInlineSubstExpr cname body depth a)
  | .isNull a => .isNull (cteInlineSubstExpr cname body depth a)
  | .isNotNull a => .isNotNull (cteInlineSubstExpr cname body depth a)
  | .caseWhen arms e => .caseWhen (cteInlineSubstExprPairList cname body depth arms) (cteInlineSubstExpr cname body depth e)
  | .size a => .size (cteInlineSubstExpr cname body depth a)
  | .abs a => .abs (cteInlineSubstExpr cname body depth a)
  | .strPred op a b => .strPred op (cteInlineSubstExpr cname body depth a) (cteInlineSubstExpr cname body depth b)
  | .fn n xs => .fn n (cteInlineSubstExprList cname body depth xs)
  | .countStar => .countStar
  | .agg fn a => .agg fn (cteInlineSubstExpr cname body depth a)
  | .exists q => .exists (cteInlineSubstSelect cname body depth q)
  | .sub q => .sub (cteInlineSubstSelect cname body depth q)
  | .array xs => .array (cteInlineSubstExprList cname body depth xs)

private def cteInlineSubstExprList (cname : String) (body : Query) (depth : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => cteInlineSubstExpr cname body depth e :: cteInlineSubstExprList cname body depth rest

private def cteInlineSubstExprPairList (cname : String) (body : Query) (depth : Nat) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
      (cteInlineSubstExpr cname body depth c, cteInlineSubstExpr cname body depth v) ::
      cteInlineSubstExprPairList cname body depth rest

private def cteInlineSubstStrExprList (cname : String) (body : Query) (depth : Nat) :
    List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, cteInlineSubstExpr cname body depth e) :: cteInlineSubstStrExprList cname body depth rest

private def cteInlineSubstNatExprList (cname : String) (body : Query) (depth : Nat) :
    List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (n, e) :: rest => (n, cteInlineSubstExpr cname body depth e) :: cteInlineSubstNatExprList cname body depth rest

private def cteInlineSubstExprListList (cname : String) (body : Query) (depth : Nat) :
    List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => cteInlineSubstExprList cname body depth xs :: cteInlineSubstExprListList cname body depth rest

private def cteInlineSubstExprStrList (cname : String) (body : Query) (depth : Nat) :
    List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (cteInlineSubstExpr cname body depth e, n) :: cteInlineSubstExprStrList cname body depth rest

private def cteInlineSubstItem (cname : String) (body : Query) (depth : Nat) : Item → Item
  | .table n => if n == cname then .derived (cteShiftSelect depth body) else .table n
  | .derived q => .derived (cteInlineSubstSelect cname body depth q)
  | .lateral q => .lateral (cteInlineSubstSelect cname body (depth + 1) q)
  | .unnest e => .unnest (cteInlineSubstExpr cname body (depth + 1) e)
  | .recTrail et near far eid tt tk tc minD sk sc prior kf =>
      .recTrail et near far eid tt tk tc minD
        (cteInlineSubstExprList cname body (depth + 1) sk)
        (cteInlineSubstStrExprList cname body (depth + 1) sc)
        (cteInlineSubstExprListList cname body (depth + 1) prior)
        (cteInlineSubstNatExprList cname body (depth + 1) kf)
  | .magicRecTrail seed et near far eid tt tk tc minD kf =>
      .magicRecTrail (cteInlineSubstSelect cname body depth seed) et near far eid tt tk tc minD
        (cteInlineSubstNatExprList cname body depth kf)
  | .reach et near far tt tk sk =>
      .reach et near far tt tk (cteInlineSubstExprList cname body (depth + 1) sk)
  | .minDepthReach et near far tt tk sk =>
      .minDepthReach et near far tt tk (cteInlineSubstExprList cname body (depth + 1) sk)
  | .windowAgg tbl partCols winFn winAlias => .windowAgg tbl partCols winFn winAlias

private def cteInlineSubstItemList (cname : String) (body : Query) (depth : Nat) : List Item → List Item
  | [] => []
  | i :: rest => cteInlineSubstItem cname body depth i :: cteInlineSubstItemList cname body depth rest

private def cteInlineSubstFrom (cname : String) (body : Query) (depth : Nat) : From → From
  | .item i => .item (cteInlineSubstItem cname body depth i)
  | .leftJoin is on =>
      .leftJoin (cteInlineSubstItemList cname body depth is)
        (cteInlineSubstExpr cname body (depth + 1) on)

private def cteInlineSubstFromList (cname : String) (body : Query) (depth : Nat) : List From → List From
  | [] => []
  | f :: rest => cteInlineSubstFrom cname body depth f :: cteInlineSubstFromList cname body depth rest

private def cteInlineSubstSelect (cname : String) (body : Query) (depth : Nat) : Select → Select
  | .mk dist items froms filter grp ord off lim =>
      .mk dist (cteInlineSubstExprStrList cname body (depth + 1) items)
        (cteInlineSubstFromList cname body depth froms)
        (cteInlineSubstExprList cname body (depth + 1) filter)
        (match grp with | none => none | some ks => some (cteInlineSubstExprList cname body (depth + 1) ks))
        ord off lim
  | .unionAll names a b =>
      .unionAll names (cteInlineSubstSelect cname body depth a) (cteInlineSubstSelect cname body depth b)
end

private theorem cteInlineSubstSelect_outputNames (cname : String) (body : Query) (depth : Nat)
    (q : Select) : (cteInlineSubstSelect cname body depth q).outputNames = q.outputNames := by
  cases q with
  | mk dist items froms filter grp ord off lim =>
    simp only [cteInlineSubstSelect, Select.outputNames]
    induction items with
    | nil => rfl
    | cons p rest ih => simp [cteInlineSubstExprStrList, ih]
  | unionAll names a b => rfl

section InlineSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem cteEvalExpr_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (grp : List (Level α)) (e : Expr),
      (grp ≠ [] → S ≠ []) →
      (cteCountTableRefsExpr cname e).2 = true →
      evalExpr db S grp (cteInlineSubstExpr cname body S.length e) = evalExpr db' S grp e
  | _, _, .col .., _, _ => rfl
  | _, _, .lit .., _, _ => rfl
  | _, _, .countStar, _, _ => rfl
  | S, grp, .cmp op a b, hS, h => by
    simp only [cteCountTableRefsExpr] at h
    have ha : (cteCountTableRefsExpr cname a).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hb : (cteCountTableRefsExpr cname b).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp a hS ha,
        cteEvalExpr_inlineSubst cname body db db' hother hbind S grp b hS hb]
  | S, grp, .arith op a b, hS, h => by
    simp only [cteCountTableRefsExpr] at h
    have ha : (cteCountTableRefsExpr cname a).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hb : (cteCountTableRefsExpr cname b).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp a hS ha,
        cteEvalExpr_inlineSubst cname body db db' hother hbind S grp b hS hb]
  | S, grp, .and a b, hS, h => by
    simp only [cteCountTableRefsExpr] at h
    have ha : (cteCountTableRefsExpr cname a).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hb : (cteCountTableRefsExpr cname b).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp a hS ha,
        cteEvalExpr_inlineSubst cname body db db' hother hbind S grp b hS hb]
  | S, grp, .or a b, hS, h => by
    simp only [cteCountTableRefsExpr] at h
    have ha : (cteCountTableRefsExpr cname a).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hb : (cteCountTableRefsExpr cname b).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp a hS ha,
        cteEvalExpr_inlineSubst cname body db db' hother hbind S grp b hS hb]
  | S, grp, .not a, hS, h => by
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp a hS h]
  | S, grp, .isNull a, hS, h => by
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp a hS h]
  | S, grp, .isNotNull a, hS, h => by
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp a hS h]
  | S, grp, .caseWhen arms d, hS, h => by
    simp only [cteCountTableRefsExpr] at h
    have ha : (cteCountTableRefsExprPairList cname arms).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hd : (cteCountTableRefsExpr cname d).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalArms_inlineSubst cname body db db' hother hbind S grp arms hS ha,
        cteEvalExpr_inlineSubst cname body db db' hother hbind S grp d hS hd]
  | S, grp, .size a, hS, h => by
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp a hS h]
  | S, grp, .abs a, hS, h => by
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp a hS h]
  | S, grp, .strPred op a b, hS, h => by
    simp only [cteCountTableRefsExpr] at h
    have ha : (cteCountTableRefsExpr cname a).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hb : (cteCountTableRefsExpr cname b).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp a hS ha,
        cteEvalExpr_inlineSubst cname body db db' hother hbind S grp b hS hb]
  | S, grp, .fn n xs, hS, h => by
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalValues_inlineSubst cname body db db' hother hbind S grp xs hS h]
  | S, grp, .agg fn a, hS, h => by
    simp only [cteInlineSubstExpr, evalExpr]
    cases grp with
    | nil => rfl
    | cons g gs =>
      have hSne : S ≠ [] := hS (by simp)
      congr 1
      apply List.map_congr_left
      intro lv _
      have hlen := cteLength_dropLast_append S lv hSne
      rw [← hlen]
      exact cteEvalExpr_inlineSubst cname body db db' hother hbind (S.dropLast ++ [lv]) [] a
        (fun hc => absurd rfl hc) h
  | S, _, .exists q, _, h => by
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalSelect_inlineSubst cname body db db' hother hbind S q h]
  | S, _, .sub q, _, h => by
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalSelect_inlineSubst cname body db db' hother hbind S q h]
  | S, grp, .array xs, hS, h => by
    simp only [cteInlineSubstExpr, evalExpr]
    rw [cteEvalValues_inlineSubst cname body db db' hother hbind S grp xs hS h]

private theorem cteEvalValues_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List Expr),
      (grp ≠ [] → S ≠ []) →
      (cteCountTableRefsExprList cname xs).2 = true →
      evalValues db S grp (cteInlineSubstExprList cname body S.length xs) = evalValues db' S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, e :: rest, hS, h => by
    simp only [cteCountTableRefsExprList] at h
    have he : (cteCountTableRefsExpr cname e).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hr : (cteCountTableRefsExprList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExprList, evalValues]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp e hS he,
        cteEvalValues_inlineSubst cname body db db' hother hbind S grp rest hS hr]

private theorem cteEvalValueLists_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (grp : List (Level α)) (xss : List (List Expr)),
      (grp ≠ [] → S ≠ []) →
      (cteCountTableRefsExprListList cname xss).2 = true →
      evalValueLists db S grp (cteInlineSubstExprListList cname body S.length xss) =
        evalValueLists db' S grp xss
  | _, _, [], _, _ => rfl
  | S, grp, xs :: rest, hS, h => by
    simp only [cteCountTableRefsExprListList] at h
    have hxs : (cteCountTableRefsExprList cname xs).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hr : (cteCountTableRefsExprListList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExprListList, evalValueLists]
    rw [cteEvalValues_inlineSubst cname body db db' hother hbind S grp xs hS hxs,
        cteEvalValueLists_inlineSubst cname body db db' hother hbind S grp rest hS hr]

private theorem cteEvalNamedExprs_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (String × Expr)),
      (grp ≠ [] → S ≠ []) →
      (cteCountTableRefsStrExprList cname xs).2 = true →
      evalNamedExprs db S grp (cteInlineSubstStrExprList cname body S.length xs) =
        evalNamedExprs db' S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, (n, e) :: rest, hS, h => by
    simp only [cteCountTableRefsStrExprList] at h
    have he : (cteCountTableRefsExpr cname e).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hr : (cteCountTableRefsStrExprList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstStrExprList, evalNamedExprs]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp e hS he,
        cteEvalNamedExprs_inlineSubst cname body db db' hother hbind S grp rest hS hr]

private theorem cteEvalKeyFilters_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (Nat × Expr)),
      (grp ≠ [] → S ≠ []) →
      (cteCountTableRefsNatExprList cname xs).2 = true →
      evalKeyFilters db S grp (cteInlineSubstNatExprList cname body S.length xs) =
        evalKeyFilters db' S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, (idx, e) :: rest, hS, h => by
    simp only [cteCountTableRefsNatExprList] at h
    have he : (cteCountTableRefsExpr cname e).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hr : (cteCountTableRefsNatExprList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstNatExprList, evalKeyFilters]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp e hS he,
        cteEvalKeyFilters_inlineSubst cname body db db' hother hbind S grp rest hS hr]

private theorem cteEvalArms_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (grp : List (Level α)) (arms : List (Expr × Expr)),
      (grp ≠ [] → S ≠ []) →
      (cteCountTableRefsExprPairList cname arms).2 = true →
      evalArms db S grp (cteInlineSubstExprPairList cname body S.length arms) =
        evalArms db' S grp arms
  | _, _, [], _, _ => rfl
  | S, grp, (c, v) :: rest, hS, h => by
    simp only [cteCountTableRefsExprPairList] at h
    have h12 : ((cteCountTableRefsExpr cname c).2 && (cteCountTableRefsExpr cname v).2) = true :=
      by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hc : (cteCountTableRefsExpr cname c).2 = true := (Bool.and_eq_true _ _).mp h12 |>.1
    have hv : (cteCountTableRefsExpr cname v).2 = true := (Bool.and_eq_true _ _).mp h12 |>.2
    have hr : (cteCountTableRefsExprPairList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExprPairList, evalArms]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp c hS hc,
        cteEvalExpr_inlineSubst cname body db db' hother hbind S grp v hS hv,
        cteEvalArms_inlineSubst cname body db db' hother hbind S grp rest hS hr]

private theorem cteEvalItems_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (grp : List (Level α)) (items : List (Expr × String)),
      (grp ≠ [] → S ≠ []) →
      (cteCountTableRefsExprStrList cname items).2 = true →
      evalItems db S grp (cteInlineSubstExprStrList cname body S.length items) =
        evalItems db' S grp items
  | _, _, [], _, _ => rfl
  | S, grp, (e, n) :: rest, hS, h => by
    simp only [cteCountTableRefsExprStrList] at h
    have he : (cteCountTableRefsExpr cname e).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hr : (cteCountTableRefsExprStrList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExprStrList, evalItems]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S grp e hS he,
        cteEvalItems_inlineSubst cname body db db' hother hbind S grp rest hS hr]

private theorem cteEvalKeys_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (ks : List Expr),
      (cteCountTableRefsExprList cname ks).2 = true →
      evalKeys db S (cteInlineSubstExprList cname body S.length ks) = evalKeys db' S ks
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [cteCountTableRefsExprList] at h
    have he : (cteCountTableRefsExpr cname e).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hr : (cteCountTableRefsExprList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExprList, evalKeys]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S [] e (fun hc => absurd rfl hc) he,
        cteEvalKeys_inlineSubst cname body db db' hother hbind S rest hr]

private theorem cteHoldsAll_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (fs : List Expr),
      (cteCountTableRefsExprList cname fs).2 = true →
      holdsAll db S (cteInlineSubstExprList cname body S.length fs) = holdsAll db' S fs
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [cteCountTableRefsExprList] at h
    have he : (cteCountTableRefsExpr cname e).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hr : (cteCountTableRefsExprList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstExprList, holdsAll]
    rw [cteEvalExpr_inlineSubst cname body db db' hother hbind S [] e (fun hc => absurd rfl hc) he,
        cteHoldsAll_inlineSubst cname body db db' hother hbind S rest hr]

private theorem cteEvalItem_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (lv : Level α) (i : Item),
      (cteCountTableRefsItem cname i).2 = true →
      evalItem db S lv (cteInlineSubstItem cname body S.length i) = evalItem db' S lv i
  | S, lv, .unnest e, h => by
    simp only [cteInlineSubstItem, evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, cteEvalExpr_inlineSubst cname body db db' hother hbind (S ++ [lv]) [] e
      (fun hc => absurd rfl hc) h]
  | S, _, .table n, _ => by
    simp only [cteInlineSubstItem]
    by_cases hne : n == cname
    · have heq : n = cname := by simpa using hne
      subst heq
      simp only [beq_self_eq_true, ↓reduceIte, evalItem, cteEvalSelect_shift_top, hbind]
    · have hneq : n ≠ cname := by simpa using hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte, evalItem, hother n hneq]
  | S, _, .derived q, h => by
    simp only [cteInlineSubstItem, evalItem]
    rw [cteEvalSelect_inlineSubst cname body db db' hother hbind S q h]
  | S, lv, .lateral q, h => by
    simp only [cteInlineSubstItem, evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, cteEvalSelect_inlineSubst cname body db db' hother hbind (S ++ [lv]) q h]
  | S, lv, .recTrail et near far eid tt tk tc minD sk sc prior kf, h => by
    simp only [cteCountTableRefsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨het, htt⟩, hsk⟩, hsc⟩, hpi⟩, hkf⟩
    simp only [cteInlineSubstItem, evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, ← hother et het, ← hother tt htt,
        cteEvalValues_inlineSubst cname body db db' hother hbind (S ++ [lv]) [] sk (fun hc => absurd rfl hc) hsk,
        cteEvalNamedExprs_inlineSubst cname body db db' hother hbind (S ++ [lv]) [] sc (fun hc => absurd rfl hc) hsc,
        cteEvalValueLists_inlineSubst cname body db db' hother hbind (S ++ [lv]) [] prior (fun hc => absurd rfl hc) hpi,
        cteEvalKeyFilters_inlineSubst cname body db db' hother hbind (S ++ [lv]) [] kf (fun hc => absurd rfl hc) hkf]
  | S, _, .magicRecTrail seed et near far eid tt tk tc minD kf, h => by
    simp only [cteCountTableRefsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨het, htt⟩, hs⟩, hkf⟩
    simp only [cteInlineSubstItem, evalItem]
    rw [← hother et het, ← hother tt htt,
        cteEvalSelect_inlineSubst cname body db db' hother hbind S seed hs,
        cteEvalKeyFilters_inlineSubst cname body db db' hother hbind S [] kf (fun hc => absurd rfl hc) hkf]
  | S, lv, .reach et near far tt tk sk, h => by
    simp only [cteCountTableRefsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    simp only [cteInlineSubstItem, evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, ← hother et het, ← hother tt htt,
        cteEvalValues_inlineSubst cname body db db' hother hbind (S ++ [lv]) [] sk (fun hc => absurd rfl hc) hsk]
  | S, lv, .minDepthReach et near far tt tk sk, h => by
    simp only [cteCountTableRefsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    simp only [cteInlineSubstItem, evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, ← hother et het, ← hother tt htt,
        cteEvalValues_inlineSubst cname body db db' hother hbind (S ++ [lv]) [] sk (fun hc => absurd rfl hc) hsk]
  | _, _, .windowAgg tbl partCols winFn winAlias, h => by
    simp only [cteCountTableRefsItem, bne_iff_ne] at h
    simp only [cteInlineSubstItem, evalItem, hother tbl h]

private theorem cteCrossItems_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (is : List Item) (acc : List (Level α)),
      (cteCountTableRefsItemList cname is).2 = true →
      crossItems db S (cteInlineSubstItemList cname body S.length is) acc = crossItems db' S is acc
  | _, [], _, _ => rfl
  | S, i :: rest, acc, h => by
    simp only [cteCountTableRefsItemList] at h
    have hi : (cteCountTableRefsItem cname i).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hr : (cteCountTableRefsItemList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstItemList, crossItems]
    have hstep : acc.flatMap (fun lv => (evalItem db S lv (cteInlineSubstItem cname body S.length i)).map fun row => lv ++ [row]) =
                 acc.flatMap (fun lv => (evalItem db' S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [cteEvalItem_inlineSubst cname body db db' hother hbind S lv i hi]
    rw [hstep]
    exact cteCrossItems_inlineSubst cname body db db' hother hbind S rest _ hr

private theorem cteEvalFroms_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (fs : List From) (acc : List (Level α)),
      (cteCountTableRefsFromList cname fs).2 = true →
      evalFroms db S (cteInlineSubstFromList cname body S.length fs) acc = evalFroms db' S fs acc
  | _, [], _, _ => rfl
  | S, .item i :: rest, acc, h => by
    simp only [cteCountTableRefsFromList, cteCountTableRefsFrom] at h
    have hi : (cteCountTableRefsItem cname i).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have hr : (cteCountTableRefsFromList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstFromList, cteInlineSubstFrom, evalFroms]
    have hstep : acc.flatMap (fun lv => (evalItem db S lv (cteInlineSubstItem cname body S.length i)).map fun row => lv ++ [row]) =
                 acc.flatMap (fun lv => (evalItem db' S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [cteEvalItem_inlineSubst cname body db db' hother hbind S lv i hi]
    rw [hstep]
    exact cteEvalFroms_inlineSubst cname body db db' hother hbind S rest _ hr
  | S, .leftJoin is on :: rest, acc, h => by
    simp only [cteCountTableRefsFromList, cteCountTableRefsFrom] at h
    have hlj : ((cteCountTableRefsItemList cname is).2 && (cteCountTableRefsExpr cname on).2) = true :=
      by simpa using (Bool.and_eq_true _ _).mp h |>.1
    have his : (cteCountTableRefsItemList cname is).2 = true := (Bool.and_eq_true _ _).mp hlj |>.1
    have hon : (cteCountTableRefsExpr cname on).2 = true := (Bool.and_eq_true _ _).mp hlj |>.2
    have hr : (cteCountTableRefsFromList cname rest).2 = true := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp only [cteInlineSubstFromList, cteInlineSubstFrom, evalFroms]
    have hnull : ∀ xs : List Item, (cteInlineSubstItemList cname body S.length xs).map (fun _ => (nullRow : Row α)) =
                 xs.map (fun _ => (nullRow : Row α)) := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ _ ih => simp [cteInlineSubstItemList, ih]
    have hstep : (acc.flatMap fun lv =>
        let ms := (crossItems db S (cteInlineSubstItemList cname body S.length is) [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] (cteInlineSubstExpr cname body (S.length + 1) on))
        if ms.isEmpty then [lv ++ (cteInlineSubstItemList cname body S.length is).map fun _ => nullRow] else ms) =
      (acc.flatMap fun lv =>
        let ms := (crossItems db' S is [lv]).filter fun lv' => isTrue (evalExpr db' (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [cteCrossItems_inlineSubst cname body db db' hother hbind S is [lv] his, hnull is]
      have hon' : (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (cteInlineSubstExpr cname body (S.length + 1) on))) =
                  (fun lv' => isTrue (evalExpr db' (S ++ [lv']) [] on)) :=
        funext fun lv' => by
          have hlen : (S ++ [lv']).length = S.length + 1 := by simp
          rw [← hlen]
          exact congrArg isTrue
            (cteEvalExpr_inlineSubst cname body db db' hother hbind (S ++ [lv']) [] on (fun hc => absurd rfl hc) hon)
      rw [hon']
    rw [hstep]
    exact cteEvalFroms_inlineSubst cname body db db' hother hbind S rest _ hr

private theorem cteEvalSelect_inlineSubst (cname : String) (body : Query) (db db' : Tables α)
    (hother : ∀ t, t ≠ cname → db' t = db t)
    (hbind : db' cname = (evalQuery db body).map lookupCell) :
    ∀ (S : Stack α) (q : Select),
      (cteCountTableRefsSelect cname q).2 = true →
      evalSelect db S (cteInlineSubstSelect cname body S.length q) = evalSelect db' S q
  | S, .mk d items froms filter none ord off lim, h => by
    simp only [cteCountTableRefsSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
    simp only [cteInlineSubstSelect, evalSelect]
    rw [cteEvalFroms_inlineSubst cname body db db' hother hbind S froms [[]] hf]
    have hfilt : (fun lv => holdsAll db (S ++ [lv]) (cteInlineSubstExprList cname body (S.length + 1) filter)) =
                 (fun lv => holdsAll db' (S ++ [lv]) filter) :=
      funext fun lv => by
        have hlen : (S ++ [lv]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteHoldsAll_inlineSubst cname body db db' hother hbind (S ++ [lv]) filter hfl
    have hitems : (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 (cteInlineSubstExprStrList cname body (S.length + 1) items)) =
                  (fun p : Level α × List (Level α) => evalItems db' (S ++ [p.1]) p.2 items) :=
      funext fun p => by
        have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteEvalItems_inlineSubst cname body db db' hother hbind (S ++ [p.1]) p.2 items (fun _ => by simp) hi
    rw [hfilt, hitems]
  | S, .mk d items froms filter (some []) ord off lim, h => by
    simp only [cteCountTableRefsSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
    simp only [cteInlineSubstSelect, cteInlineSubstExprList, evalSelect]
    rw [cteEvalFroms_inlineSubst cname body db db' hother hbind S froms [[]] hf]
    have hfilt : (fun lv => holdsAll db (S ++ [lv]) (cteInlineSubstExprList cname body (S.length + 1) filter)) =
                 (fun lv => holdsAll db' (S ++ [lv]) filter) :=
      funext fun lv => by
        have hlen : (S ++ [lv]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteHoldsAll_inlineSubst cname body db db' hother hbind (S ++ [lv]) filter hfl
    have hitems : (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 (cteInlineSubstExprStrList cname body (S.length + 1) items)) =
                  (fun p : Level α × List (Level α) => evalItems db' (S ++ [p.1]) p.2 items) :=
      funext fun p => by
        have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteEvalItems_inlineSubst cname body db db' hother hbind (S ++ [p.1]) p.2 items (fun _ => by simp) hi
    rw [hfilt, hitems]
  | S, .mk d items froms filter (some (k :: ks')) ord off lim, h => by
    simp only [cteCountTableRefsSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, hg⟩
    simp only [cteInlineSubstSelect, cteInlineSubstExprList, evalSelect]
    rw [cteEvalFroms_inlineSubst cname body db db' hother hbind S froms [[]] hf]
    have hfilt : (fun lv => holdsAll db (S ++ [lv]) (cteInlineSubstExprList cname body (S.length + 1) filter)) =
                 (fun lv => holdsAll db' (S ++ [lv]) filter) :=
      funext fun lv => by
        have hlen : (S ++ [lv]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteHoldsAll_inlineSubst cname body db db' hother hbind (S ++ [lv]) filter hfl
    have hks : (fun lv => evalKeys db (S ++ [lv]) (cteInlineSubstExpr cname body (S.length + 1) k ::
                  cteInlineSubstExprList cname body (S.length + 1) ks')) =
               (fun lv => evalKeys db' (S ++ [lv]) (k :: ks')) :=
      funext fun lv => by
        have hlen : (S ++ [lv]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteEvalKeys_inlineSubst cname body db db' hother hbind (S ++ [lv]) (k :: ks') hg
    have hitems : (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 (cteInlineSubstExprStrList cname body (S.length + 1) items)) =
                  (fun p : Level α × List (Level α) => evalItems db' (S ++ [p.1]) p.2 items) :=
      funext fun p => by
        have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteEvalItems_inlineSubst cname body db db' hother hbind (S ++ [p.1]) p.2 items (fun _ => by simp) hi
    rw [hfilt, hks, hitems]
  | S, .unionAll names a b, h => by
    simp only [cteCountTableRefsSelect, Bool.and_eq_true] at h
    simp only [cteInlineSubstSelect, evalSelect]
    rw [cteEvalSelect_inlineSubst cname body db db' hother hbind S a h.1,
        cteEvalSelect_inlineSubst cname body db db' hother hbind S b h.2]
end

end InlineSound

/-- Substitute `cname` with `body` across `(rest, main)` up to the first CTE that shadows `cname`. -/
private def cteInlineInTail (cname : String) (body : Query) : List CteDef → Query → List CteDef × Query
  | [], main => ([], cteInlineSubstSelect cname body 0 main)
  | c :: rest, main =>
      let c' : CteDef := { name := c.name, body := cteInlineSubstSelect cname body 0 c.body }
      if c.name == cname then (c' :: rest, main)
      else
        let (rest', main') := cteInlineInTail cname body rest main
        (c' :: rest', main')

private theorem cteInlineInTail_outputNames (cname : String) (body : Query) :
    ∀ (rest : List CteDef) (main : Query),
      (cteInlineInTail cname body rest main).2.outputNames = main.outputNames
  | [], main => cteInlineSubstSelect_outputNames cname body 0 main
  | c :: rest, main => by
    simp only [cteInlineInTail]
    split
    · rfl
    · exact cteInlineInTail_outputNames cname body rest main

private theorem cteEvalCtePlan_inlineInTail {α : Type} [Scalar α] [DecidableEq α]
    (cname : String) (body : Query) (db0 : Tables α) :
    ∀ (rest : List CteDef) (main : Query) (db db' : Tables α),
      (∀ t, t ≠ cname → db' t = db t) →
      db' cname = (evalQuery db0 body).map lookupCell →
      (∀ t ∈ cteSelectTables body, db t = db0 t) →
      (rest.all fun c => !cteUsesTable c.name body) = true →
      (cteCountRefsInTail cname rest main).2 = true →
      evalCtePlan db ⟨(cteInlineInTail cname body rest main).1, (cteInlineInTail cname body rest main).2⟩ =
        evalCtePlan db' ⟨rest, main⟩
  | [], main, db, db', hother, hbind, hdb0, _, hok => by
    simp only [cteInlineInTail, evalCtePlan, evalCteDefs]
    have hbody : evalQuery db body = evalQuery db0 body :=
      cteEvalSelect_congr_db db db0 [] body hdb0
    rw [← hbody] at hbind
    exact cteEvalSelect_inlineSubst cname body db db' hother hbind [] main hok
  | c :: rest, main, db, db', hother, hbind, hdb0, hnoShadow, hok => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hnoShadow
    rcases hnoShadow with ⟨hcNotUsed, hrestNotUsed⟩
    have hbody : evalQuery db body = evalQuery db0 body :=
      cteEvalSelect_congr_db db db0 [] body hdb0
    simp only [cteInlineInTail, cteCountRefsInTail] at hok ⊢
    by_cases hsh : c.name == cname
    · have hcEq : c.name = cname := by simpa using hsh
      simp only [hsh, ↓reduceIte] at hok ⊢
      simp only [evalCtePlan, evalCteDefs]
      have hcBody : evalQuery db (cteInlineSubstSelect cname body 0 c.body) = evalQuery db' c.body :=
        cteEvalSelect_inlineSubst cname body db db' hother (hbody ▸ hbind) [] c.body hok
      rw [hcBody]
      have hdbEq : cteBindTable db c.name ((evalQuery db' c.body).map lookupCell) =
                   cteBindTable db' c.name ((evalQuery db' c.body).map lookupCell) := by
        funext t
        simp only [cteBindTable]
        split
        · rfl
        · rename_i hnt
          have hne : t ≠ cname := by rw [← hcEq]; simpa using hnt
          exact (hother t hne).symm
      rw [hdbEq]
    · have hcNe : c.name ≠ cname := by simpa using hsh
      simp only [hsh, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok ⊢
      rcases hok with ⟨hcOk, hrestOk⟩
      simp only [evalCtePlan, evalCteDefs]
      have hcBody : evalQuery db (cteInlineSubstSelect cname body 0 c.body) = evalQuery db' c.body :=
        cteEvalSelect_inlineSubst cname body db db' hother (hbody ▸ hbind) [] c.body hcOk
      rw [hcBody]
      apply cteEvalCtePlan_inlineInTail cname body db0 rest main
        (cteBindTable db c.name ((evalQuery db' c.body).map lookupCell))
        (cteBindTable db' c.name ((evalQuery db' c.body).map lookupCell))
      · intro t ht
        simp only [cteBindTable]
        split
        · rfl
        · exact hother t ht
      · simp only [cteBindTable]
        have hcb : (cname == c.name) = false := by simp [hcNe.symm]
        rw [hcb]; exact hbind
      · intro t ht
        simp only [cteBindTable]
        have htc : (t == c.name) = false := by
          cases h : (t == c.name)
          · rfl
          · exfalso
            have hteq : t = c.name := by simpa using h
            have : cteUsesTable c.name body = true := by
              rw [← hteq]; simp [cteUsesTable, ht]
            rw [this] at hcNotUsed; cases hcNotUsed
        rw [htc]; exact hdb0 t ht
      · exact hrestNotUsed
      · exact hrestOk

/-- Default inlining policy: inline CTEs referenced at most once. -/
def cteDefaultInlinePolicy (_c : CteDef) (refCount : Nat) : Bool :=
  refCount <= 1

private def cteInlineLoop (shouldInline : CteDef → Nat → Bool) :
    Nat → List CteDef → Query → List CteDef × Query
  | 0, ctes, main => (ctes, main)
  | _, [], main => ([], main)
  | fuel + 1, c :: rest, main =>
      let (refCount, allInlinable) := cteCountRefsInTail c.name rest main
      let noBodyShadow := rest.all fun c' => !cteUsesTable c'.name c.body
      if allInlinable && noBodyShadow && shouldInline c refCount then
        let (rest', main') := cteInlineInTail c.name c.body rest main
        cteInlineLoop shouldInline fuel rest' main'
      else
        let (rest', main') := cteInlineLoop shouldInline fuel rest main
        (c :: rest', main')

/-- **`merge.cte-inline`**: Inline non-recursive CTEs into `main` (and subsequent CTEs)
as `Item.derived` (with level shifting) whenever `shouldInline c refCount = true`
and inlining is safe (no non-inlinable table references and no shadowing of `c.body`'s tables). -/
def cteInline (shouldInline : CteDef → Nat → Bool) (p : CtePlan) : CtePlan :=
  let (ctes', main') := cteInlineLoop shouldInline p.ctes.length p.ctes p.main
  ⟨ctes', main'⟩

private theorem cteInlineLoop_outputNames (shouldInline : CteDef → Nat → Bool) :
    ∀ (fuel : Nat) (ctes : List CteDef) (main : Query),
      (cteInlineLoop shouldInline fuel ctes main).2.outputNames = main.outputNames
  | 0, _, _ => by simp [cteInlineLoop]
  | _ + 1, [], _ => by simp [cteInlineLoop]
  | fuel + 1, c :: rest, main => by
    simp only [cteInlineLoop]
    split
    · rw [cteInlineLoop_outputNames shouldInline fuel _ _, cteInlineInTail_outputNames]
    · exact cteInlineLoop_outputNames shouldInline fuel rest main

theorem cteInline_outputNames (shouldInline : CteDef → Nat → Bool) (p : CtePlan) :
    (cteInline shouldInline p).outputNames = p.outputNames :=
  cteInlineLoop_outputNames shouldInline p.ctes.length p.ctes p.main

private theorem cteInlineLoop_sound {α : Type} [Scalar α] [DecidableEq α]
    (shouldInline : CteDef → Nat → Bool) :
    ∀ (fuel : Nat) (ctes : List CteDef) (main : Query) (db : Tables α),
      evalCtePlan db ⟨(cteInlineLoop shouldInline fuel ctes main).1, (cteInlineLoop shouldInline fuel ctes main).2⟩ =
        evalCtePlan db ⟨ctes, main⟩
  | 0, _, _, _ => by simp [cteInlineLoop]
  | _ + 1, [], _, _ => by simp [cteInlineLoop]
  | fuel + 1, c :: rest, main, db => by
    simp only [cteInlineLoop]
    split
    · rename_i hcond
      rw [cteInlineLoop_sound shouldInline fuel _ _ db]
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨hok, hnoSh⟩, _⟩
      exact cteEvalCtePlan_inlineInTail c.name c.body db rest main db
        (cteBindTable db c.name ((evalQuery db c.body).map lookupCell))
        (fun t ht => by simp [cteBindTable, ht])
        (by simp [cteBindTable])
        (fun _ _ => rfl)
        hnoSh hok
    · change evalCtePlan (cteBindTable db c.name ((evalQuery db c.body).map lookupCell))
        ⟨(cteInlineLoop shouldInline fuel rest main).1, (cteInlineLoop shouldInline fuel rest main).2⟩ =
        evalCtePlan (cteBindTable db c.name ((evalQuery db c.body).map lookupCell)) ⟨rest, main⟩
      exact cteInlineLoop_sound shouldInline fuel rest main _

/-- **Soundness of `merge.cte-inline`**: `cteInline` preserves `evalCtePlan` row-for-row. -/
theorem cteInline_sound {α : Type} [Scalar α] [DecidableEq α]
    (shouldInline : CteDef → Nat → Bool) (p : CtePlan) (db : Tables α) :
    evalCtePlan db (cteInline shouldInline p) = evalCtePlan db p :=
  cteInlineLoop_sound shouldInline p.ctes.length p.ctes p.main db


end CypherLean.Sql
