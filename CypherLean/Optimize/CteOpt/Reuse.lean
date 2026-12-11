import CypherLean.Optimize.CteOpt.Base

namespace CypherLean.Sql

open CypherLean

/-! ## Section 4: Pass 2 — `merge.cte-reuse` (`extractSharedCtes`) -/

mutual
private def cteCollectDerivedExpr (depth : Nat) : Expr → List Select
  | .col .. | .lit .. | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteCollectDerivedExpr depth a ++ cteCollectDerivedExpr depth b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteCollectDerivedExpr depth a
  | .caseWhen arms e => cteCollectDerivedExprPairList depth arms ++ cteCollectDerivedExpr depth e
  | .fn _ xs | .array xs => cteCollectDerivedExprList depth xs
  | .exists q | .sub q => cteCollectDerivedSelect depth q

private def cteCollectDerivedExprList (depth : Nat) : List Expr → List Select
  | [] => []
  | e :: rest => cteCollectDerivedExpr depth e ++ cteCollectDerivedExprList depth rest

private def cteCollectDerivedExprPairList (depth : Nat) : List (Expr × Expr) → List Select
  | [] => []
  | (c, v) :: rest =>
      cteCollectDerivedExpr depth c ++ cteCollectDerivedExpr depth v ++
      cteCollectDerivedExprPairList depth rest

private def cteCollectDerivedStrExprList (depth : Nat) : List (String × Expr) → List Select
  | [] => []
  | (_, e) :: rest => cteCollectDerivedExpr depth e ++ cteCollectDerivedStrExprList depth rest

private def cteCollectDerivedNatExprList (depth : Nat) : List (Nat × Expr) → List Select
  | [] => []
  | (_, e) :: rest => cteCollectDerivedExpr depth e ++ cteCollectDerivedNatExprList depth rest

private def cteCollectDerivedExprListList (depth : Nat) : List (List Expr) → List Select
  | [] => []
  | xs :: rest => cteCollectDerivedExprList depth xs ++ cteCollectDerivedExprListList depth rest

private def cteCollectDerivedExprStrList (depth : Nat) : List (Expr × String) → List Select
  | [] => []
  | (e, _) :: rest => cteCollectDerivedExpr depth e ++ cteCollectDerivedExprStrList depth rest

private def cteCollectDerivedItem (depth : Nat) : Item → List Select
  | .table _ | .windowAgg .. => []
  | .derived q =>
      let inner := cteCollectDerivedSelect depth q
      if cteMinLevelGeSelect depth q then cteUnshiftSelect depth q :: inner else inner
  | .lateral q => cteCollectDerivedSelect (depth + 1) q
  | .unnest e => cteCollectDerivedExpr (depth + 1) e
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
      cteCollectDerivedExprList (depth + 1) sk ++ cteCollectDerivedStrExprList (depth + 1) sc ++
      cteCollectDerivedExprListList (depth + 1) prior ++ cteCollectDerivedNatExprList (depth + 1) kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
      cteCollectDerivedSelect depth seed ++ cteCollectDerivedNatExprList depth kf
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk =>
      cteCollectDerivedExprList (depth + 1) sk

private def cteCollectDerivedItemList (depth : Nat) : List Item → List Select
  | [] => []
  | i :: rest => cteCollectDerivedItem depth i ++ cteCollectDerivedItemList depth rest

private def cteCollectDerivedFrom (depth : Nat) : From → List Select
  | .item i => cteCollectDerivedItem depth i
  | .leftJoin is on => cteCollectDerivedItemList depth is ++ cteCollectDerivedExpr (depth + 1) on

private def cteCollectDerivedFromList (depth : Nat) : List From → List Select
  | [] => []
  | f :: rest => cteCollectDerivedFrom depth f ++ cteCollectDerivedFromList depth rest

private def cteCollectDerivedSelect (depth : Nat) : Select → List Select
  | .mk _ items froms filter grp _ _ _ =>
      cteCollectDerivedExprStrList (depth + 1) items ++
      cteCollectDerivedFromList depth froms ++
      cteCollectDerivedExprList (depth + 1) filter ++
      (match grp with | none => [] | some ks => cteCollectDerivedExprList (depth + 1) ks)
  | .unionAll _ a b => cteCollectDerivedSelect depth a ++ cteCollectDerivedSelect depth b
end

mutual
private def cteReplaceDerivedExpr (target : Select) (cteName : String) (depth : Nat) : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .cmp op a b => .cmp op (cteReplaceDerivedExpr target cteName depth a) (cteReplaceDerivedExpr target cteName depth b)
  | .arith op a b => .arith op (cteReplaceDerivedExpr target cteName depth a) (cteReplaceDerivedExpr target cteName depth b)
  | .and a b => .and (cteReplaceDerivedExpr target cteName depth a) (cteReplaceDerivedExpr target cteName depth b)
  | .or a b => .or (cteReplaceDerivedExpr target cteName depth a) (cteReplaceDerivedExpr target cteName depth b)
  | .not a => .not (cteReplaceDerivedExpr target cteName depth a)
  | .isNull a => .isNull (cteReplaceDerivedExpr target cteName depth a)
  | .isNotNull a => .isNotNull (cteReplaceDerivedExpr target cteName depth a)
  | .caseWhen arms e =>
      .caseWhen (cteReplaceDerivedExprPairList target cteName depth arms)
        (cteReplaceDerivedExpr target cteName depth e)
  | .size a => .size (cteReplaceDerivedExpr target cteName depth a)
  | .abs a => .abs (cteReplaceDerivedExpr target cteName depth a)
  | .strPred op a b => .strPred op (cteReplaceDerivedExpr target cteName depth a) (cteReplaceDerivedExpr target cteName depth b)
  | .fn n xs => .fn n (cteReplaceDerivedExprList target cteName depth xs)
  | .countStar => .countStar
  | .agg fn a => .agg fn (cteReplaceDerivedExpr target cteName depth a)
  | .exists q => .exists (cteReplaceDerivedSelect target cteName depth q)
  | .sub q => .sub (cteReplaceDerivedSelect target cteName depth q)
  | .array xs => .array (cteReplaceDerivedExprList target cteName depth xs)

private def cteReplaceDerivedExprList (target : Select) (cteName : String) (depth : Nat) :
    List Expr → List Expr
  | [] => []
  | e :: rest =>
      cteReplaceDerivedExpr target cteName depth e ::
      cteReplaceDerivedExprList target cteName depth rest

private def cteReplaceDerivedExprPairList (target : Select) (cteName : String) (depth : Nat) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
      (cteReplaceDerivedExpr target cteName depth c, cteReplaceDerivedExpr target cteName depth v) ::
      cteReplaceDerivedExprPairList target cteName depth rest

private def cteReplaceDerivedStrExprList (target : Select) (cteName : String) (depth : Nat) :
    List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest =>
      (n, cteReplaceDerivedExpr target cteName depth e) ::
      cteReplaceDerivedStrExprList target cteName depth rest

private def cteReplaceDerivedNatExprList (target : Select) (cteName : String) (depth : Nat) :
    List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (n, e) :: rest =>
      (n, cteReplaceDerivedExpr target cteName depth e) ::
      cteReplaceDerivedNatExprList target cteName depth rest

private def cteReplaceDerivedExprListList (target : Select) (cteName : String) (depth : Nat) :
    List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest =>
      cteReplaceDerivedExprList target cteName depth xs ::
      cteReplaceDerivedExprListList target cteName depth rest

private def cteReplaceDerivedExprStrList (target : Select) (cteName : String) (depth : Nat) :
    List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest =>
      (cteReplaceDerivedExpr target cteName depth e, n) ::
      cteReplaceDerivedExprStrList target cteName depth rest

private def cteReplaceDerivedItem (target : Select) (cteName : String) (depth : Nat) : Item → Item
  | .table n => .table n
  | .derived q =>
      if cteMinLevelGeSelect depth q && cteSelectEq (cteUnshiftSelect depth q) target then
        .table cteName
      else
        .derived (cteReplaceDerivedSelect target cteName depth q)
  | .lateral q => .lateral (cteReplaceDerivedSelect target cteName (depth + 1) q)
  | .unnest e => .unnest (cteReplaceDerivedExpr target cteName (depth + 1) e)
  | .recTrail et near far eid tt tk tc minD sk sc prior kf =>
      .recTrail et near far eid tt tk tc minD
        (cteReplaceDerivedExprList target cteName (depth + 1) sk)
        (cteReplaceDerivedStrExprList target cteName (depth + 1) sc)
        (cteReplaceDerivedExprListList target cteName (depth + 1) prior)
        (cteReplaceDerivedNatExprList target cteName (depth + 1) kf)
  | .magicRecTrail seed et near far eid tt tk tc minD kf =>
      .magicRecTrail (cteReplaceDerivedSelect target cteName depth seed) et near far eid tt tk tc minD
        (cteReplaceDerivedNatExprList target cteName depth kf)
  | .reach et near far tt tk sk =>
      .reach et near far tt tk (cteReplaceDerivedExprList target cteName (depth + 1) sk)
  | .minDepthReach et near far tt tk sk =>
      .minDepthReach et near far tt tk (cteReplaceDerivedExprList target cteName (depth + 1) sk)
  | .windowAgg tbl partCols winFn winAlias => .windowAgg tbl partCols winFn winAlias

private def cteReplaceDerivedItemList (target : Select) (cteName : String) (depth : Nat) :
    List Item → List Item
  | [] => []
  | i :: rest =>
      cteReplaceDerivedItem target cteName depth i ::
      cteReplaceDerivedItemList target cteName depth rest

private def cteReplaceDerivedFrom (target : Select) (cteName : String) (depth : Nat) : From → From
  | .item i => .item (cteReplaceDerivedItem target cteName depth i)
  | .leftJoin is on =>
      .leftJoin (cteReplaceDerivedItemList target cteName depth is)
        (cteReplaceDerivedExpr target cteName (depth + 1) on)

private def cteReplaceDerivedFromList (target : Select) (cteName : String) (depth : Nat) :
    List From → List From
  | [] => []
  | f :: rest =>
      cteReplaceDerivedFrom target cteName depth f ::
      cteReplaceDerivedFromList target cteName depth rest

private def cteReplaceDerivedSelect (target : Select) (cteName : String) (depth : Nat) : Select → Select
  | .mk dist items froms filter grp ord off lim =>
      .mk dist (cteReplaceDerivedExprStrList target cteName (depth + 1) items)
        (cteReplaceDerivedFromList target cteName depth froms)
        (cteReplaceDerivedExprList target cteName (depth + 1) filter)
        (match grp with | none => none | some ks => some (cteReplaceDerivedExprList target cteName (depth + 1) ks))
        ord off lim
  | .unionAll names a b =>
      .unionAll names (cteReplaceDerivedSelect target cteName depth a)
        (cteReplaceDerivedSelect target cteName depth b)
end

private theorem cteReplaceDerivedSelect_outputNames (target : Select) (cteName : String) (depth : Nat)
    (q : Select) : (cteReplaceDerivedSelect target cteName depth q).outputNames = q.outputNames := by
  cases q with
  | mk dist items froms filter grp ord off lim =>
    simp only [cteReplaceDerivedSelect, Select.outputNames]
    induction items with
    | nil => rfl
    | cons p rest ih => simp [cteReplaceDerivedExprStrList, ih]
  | unionAll names a b => rfl

section ReuseSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem cteEvalExpr_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (e : Expr),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteExprTables e →
      evalExpr (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S grp
        (cteReplaceDerivedExpr target cteName S.length e) = evalExpr db S grp e
  | _, _, .col .., _, _ => rfl
  | _, _, .lit .., _, _ => rfl
  | _, _, .countStar, _, _ => rfl
  | S, grp, .cmp op a b, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalExpr_replaceDerived target cteName db S grp a hS h.1,
        cteEvalExpr_replaceDerived target cteName db S grp b hS h.2]
  | S, grp, .arith op a b, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalExpr_replaceDerived target cteName db S grp a hS h.1,
        cteEvalExpr_replaceDerived target cteName db S grp b hS h.2]
  | S, grp, .and a b, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalExpr_replaceDerived target cteName db S grp a hS h.1,
        cteEvalExpr_replaceDerived target cteName db S grp b hS h.2]
  | S, grp, .or a b, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalExpr_replaceDerived target cteName db S grp a hS h.1,
        cteEvalExpr_replaceDerived target cteName db S grp b hS h.2]
  | S, grp, .not a, hS, h => by
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalExpr_replaceDerived target cteName db S grp a hS h]
  | S, grp, .isNull a, hS, h => by
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalExpr_replaceDerived target cteName db S grp a hS h]
  | S, grp, .isNotNull a, hS, h => by
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalExpr_replaceDerived target cteName db S grp a hS h]
  | S, grp, .caseWhen arms d, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalArms_replaceDerived target cteName db S grp arms hS h.1,
        cteEvalExpr_replaceDerived target cteName db S grp d hS h.2]
  | S, grp, .size a, hS, h => by
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalExpr_replaceDerived target cteName db S grp a hS h]
  | S, grp, .abs a, hS, h => by
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalExpr_replaceDerived target cteName db S grp a hS h]
  | S, grp, .strPred op a b, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalExpr_replaceDerived target cteName db S grp a hS h.1,
        cteEvalExpr_replaceDerived target cteName db S grp b hS h.2]
  | S, grp, .fn n xs, hS, h => by
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalValues_replaceDerived target cteName db S grp xs hS h]
  | S, grp, .agg fn a, hS, h => by
    simp only [cteReplaceDerivedExpr, evalExpr]
    cases grp with
    | nil => rfl
    | cons g gs =>
      have hSne : S ≠ [] := hS (by simp)
      congr 1
      apply List.map_congr_left
      intro lv _
      have hlen := cteLength_dropLast_append S lv hSne
      rw [← hlen]
      exact cteEvalExpr_replaceDerived target cteName db (S.dropLast ++ [lv]) [] a
        (fun hc => absurd rfl hc) h
  | S, _, .exists q, _, h => by
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalSelect_replaceDerived target cteName db S q h]
  | S, _, .sub q, _, h => by
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalSelect_replaceDerived target cteName db S q h]
  | S, grp, .array xs, hS, h => by
    simp only [cteReplaceDerivedExpr, evalExpr]
    rw [cteEvalValues_replaceDerived target cteName db S grp xs hS h]

private theorem cteEvalValues_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List Expr),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteExprListTables xs →
      evalValues (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S grp
        (cteReplaceDerivedExprList target cteName S.length xs) = evalValues db S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, e :: rest, hS, h => by
    simp only [cteExprListTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExprList, evalValues]
    rw [cteEvalExpr_replaceDerived target cteName db S grp e hS h.1,
        cteEvalValues_replaceDerived target cteName db S grp rest hS h.2]

private theorem cteEvalValueLists_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xss : List (List Expr)),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteExprListListTables xss →
      evalValueLists (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S grp
        (cteReplaceDerivedExprListList target cteName S.length xss) = evalValueLists db S grp xss
  | _, _, [], _, _ => rfl
  | S, grp, xs :: rest, hS, h => by
    simp only [cteExprListListTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExprListList, evalValueLists]
    rw [cteEvalValues_replaceDerived target cteName db S grp xs hS h.1,
        cteEvalValueLists_replaceDerived target cteName db S grp rest hS h.2]

private theorem cteEvalNamedExprs_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (String × Expr)),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteStrExprListTables xs →
      evalNamedExprs (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S grp
        (cteReplaceDerivedStrExprList target cteName S.length xs) = evalNamedExprs db S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, (n, e) :: rest, hS, h => by
    simp only [cteStrExprListTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedStrExprList, evalNamedExprs]
    rw [cteEvalExpr_replaceDerived target cteName db S grp e hS h.1,
        cteEvalNamedExprs_replaceDerived target cteName db S grp rest hS h.2]

private theorem cteEvalKeyFilters_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (Nat × Expr)),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteNatExprListTables xs →
      evalKeyFilters (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S grp
        (cteReplaceDerivedNatExprList target cteName S.length xs) = evalKeyFilters db S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, (idx, e) :: rest, hS, h => by
    simp only [cteNatExprListTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedNatExprList, evalKeyFilters]
    rw [cteEvalExpr_replaceDerived target cteName db S grp e hS h.1,
        cteEvalKeyFilters_replaceDerived target cteName db S grp rest hS h.2]

private theorem cteEvalArms_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (arms : List (Expr × Expr)),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteExprPairListTables arms →
      evalArms (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S grp
        (cteReplaceDerivedExprPairList target cteName S.length arms) = evalArms db S grp arms
  | _, _, [], _, _ => rfl
  | S, grp, (c, v) :: rest, hS, h => by
    simp only [cteExprPairListTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExprPairList, evalArms]
    rw [cteEvalExpr_replaceDerived target cteName db S grp c hS h.1.1,
        cteEvalExpr_replaceDerived target cteName db S grp v hS h.1.2,
        cteEvalArms_replaceDerived target cteName db S grp rest hS h.2]

private theorem cteEvalItems_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (items : List (Expr × String)),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteExprStrListTables items →
      evalItems (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S grp
        (cteReplaceDerivedExprStrList target cteName S.length items) = evalItems db S grp items
  | _, _, [], _, _ => rfl
  | S, grp, (e, n) :: rest, hS, h => by
    simp only [cteExprStrListTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExprStrList, evalItems]
    rw [cteEvalExpr_replaceDerived target cteName db S grp e hS h.1,
        cteEvalItems_replaceDerived target cteName db S grp rest hS h.2]

private theorem cteEvalKeys_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (ks : List Expr),
      cteName ∉ cteExprListTables ks →
      evalKeys (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S
        (cteReplaceDerivedExprList target cteName S.length ks) = evalKeys db S ks
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [cteExprListTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExprList, evalKeys]
    rw [cteEvalExpr_replaceDerived target cteName db S [] e (fun hc => absurd rfl hc) h.1,
        cteEvalKeys_replaceDerived target cteName db S rest h.2]

private theorem cteHoldsAll_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (fs : List Expr),
      cteName ∉ cteExprListTables fs →
      holdsAll (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S
        (cteReplaceDerivedExprList target cteName S.length fs) = holdsAll db S fs
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [cteExprListTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedExprList, holdsAll]
    rw [cteEvalExpr_replaceDerived target cteName db S [] e (fun hc => absurd rfl hc) h.1,
        cteHoldsAll_replaceDerived target cteName db S rest h.2]

private theorem cteEvalItem_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (lv : Level α) (i : Item),
      cteName ∉ cteItemTables i →
      evalItem (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S lv
        (cteReplaceDerivedItem target cteName S.length i) = evalItem db S lv i
  | S, lv, .unnest e, h => by
    simp only [cteReplaceDerivedItem, evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, cteEvalExpr_replaceDerived target cteName db (S ++ [lv]) [] e (fun hc => absurd rfl hc) h]
  | _, _, .table n, h => by
    simp only [cteItemTables, List.mem_singleton] at h
    have hne : (n == cteName) = false := by simp [Ne.symm h]
    simp [cteReplaceDerivedItem, evalItem, cteBindTable, hne]
  | S, _, .derived q, h => by
    simp only [cteReplaceDerivedItem]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have htarget := cteSelectEq_sound hcond.2
      simp only [evalItem, cteBindTable, beq_self_eq_true, ↓reduceIte]
      rw [← htarget, cteEvalSelect_unshift db S q hcond.1]
    · simp only [evalItem]
      rw [cteEvalSelect_replaceDerived target cteName db S q h]
  | S, lv, .lateral q, h => by
    simp only [cteReplaceDerivedItem, evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, cteEvalSelect_replaceDerived target cteName db (S ++ [lv]) q h]
  | S, lv, .recTrail et near far eid tt tk tc minD sk sc prior kf, h => by
    simp only [cteItemTables, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rcases h with ⟨⟨⟨⟨⟨het, htt⟩, hsk⟩, hsc⟩, hpi⟩, hkf⟩
    have het' : (et == cteName) = false := by simp [Ne.symm het]
    have htt' : (tt == cteName) = false := by simp [Ne.symm htt]
    simp only [cteReplaceDerivedItem, evalItem, cteBindTable, het', htt', Bool.false_eq_true, ↓reduceIte]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen,
        cteEvalValues_replaceDerived target cteName db (S ++ [lv]) [] sk (fun hc => absurd rfl hc) hsk,
        cteEvalNamedExprs_replaceDerived target cteName db (S ++ [lv]) [] sc (fun hc => absurd rfl hc) hsc,
        cteEvalValueLists_replaceDerived target cteName db (S ++ [lv]) [] prior (fun hc => absurd rfl hc) hpi,
        cteEvalKeyFilters_replaceDerived target cteName db (S ++ [lv]) [] kf (fun hc => absurd rfl hc) hkf]
  | S, _, .magicRecTrail seed et near far eid tt tk tc minD kf, h => by
    simp only [cteItemTables, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rcases h with ⟨⟨⟨het, htt⟩, hs⟩, hkf⟩
    have het' : (et == cteName) = false := by simp [Ne.symm het]
    have htt' : (tt == cteName) = false := by simp [Ne.symm htt]
    simp only [cteReplaceDerivedItem, evalItem, cteBindTable, het', htt', Bool.false_eq_true, ↓reduceIte]
    rw [cteEvalSelect_replaceDerived target cteName db S seed hs,
        cteEvalKeyFilters_replaceDerived target cteName db S [] kf (fun hc => absurd rfl hc) hkf]
  | S, lv, .reach et near far tt tk sk, h => by
    simp only [cteItemTables, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    have het' : (et == cteName) = false := by simp [Ne.symm het]
    have htt' : (tt == cteName) = false := by simp [Ne.symm htt]
    simp only [cteReplaceDerivedItem, evalItem, cteBindTable, het', htt', Bool.false_eq_true, ↓reduceIte]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, cteEvalValues_replaceDerived target cteName db (S ++ [lv]) [] sk (fun hc => absurd rfl hc) hsk]
  | S, lv, .minDepthReach et near far tt tk sk, h => by
    simp only [cteItemTables, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    have het' : (et == cteName) = false := by simp [Ne.symm het]
    have htt' : (tt == cteName) = false := by simp [Ne.symm htt]
    simp only [cteReplaceDerivedItem, evalItem, cteBindTable, het', htt', Bool.false_eq_true, ↓reduceIte]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, cteEvalValues_replaceDerived target cteName db (S ++ [lv]) [] sk (fun hc => absurd rfl hc) hsk]
  | _, _, .windowAgg tbl partCols winFn winAlias, h => by
    simp only [cteItemTables, List.mem_singleton] at h
    have hne : (tbl == cteName) = false := by simp [Ne.symm h]
    simp [cteReplaceDerivedItem, evalItem, cteBindTable, hne]

private theorem cteCrossItems_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (is : List Item) (acc : List (Level α)),
      cteName ∉ cteItemListTables is →
      crossItems (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S
        (cteReplaceDerivedItemList target cteName S.length is) acc = crossItems db S is acc
  | _, [], _, _ => rfl
  | S, i :: rest, acc, h => by
    simp only [cteItemListTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedItemList, crossItems]
    have hstep : acc.flatMap (fun lv => (evalItem (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S lv
        (cteReplaceDerivedItem target cteName S.length i)).map fun row => lv ++ [row]) =
        acc.flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [cteEvalItem_replaceDerived target cteName db S lv i h.1]
    rw [hstep]
    exact cteCrossItems_replaceDerived target cteName db S rest _ h.2

private theorem cteEvalFroms_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (fs : List From) (acc : List (Level α)),
      cteName ∉ cteFromListTables fs →
      evalFroms (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S
        (cteReplaceDerivedFromList target cteName S.length fs) acc = evalFroms db S fs acc
  | _, [], _, _ => rfl
  | S, .item i :: rest, acc, h => by
    simp only [cteFromListTables, cteFromTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedFromList, cteReplaceDerivedFrom, evalFroms]
    have hstep : acc.flatMap (fun lv => (evalItem (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S lv
        (cteReplaceDerivedItem target cteName S.length i)).map fun row => lv ++ [row]) =
        acc.flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [cteEvalItem_replaceDerived target cteName db S lv i h.1]
    rw [hstep]
    exact cteEvalFroms_replaceDerived target cteName db S rest _ h.2
  | S, .leftJoin is on :: rest, acc, h => by
    simp only [cteFromListTables, cteFromTables, List.mem_append, not_or] at h
    rcases h with ⟨⟨his, hon⟩, hrest⟩
    simp only [cteReplaceDerivedFromList, cteReplaceDerivedFrom, evalFroms]
    have hnull : ∀ xs : List Item, (cteReplaceDerivedItemList target cteName S.length xs).map (fun _ => (nullRow : Row α)) =
                 xs.map (fun _ => (nullRow : Row α)) := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ _ ih => simp [cteReplaceDerivedItemList, ih]
    have hstep : (acc.flatMap fun lv =>
        let ms := (crossItems (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S
            (cteReplaceDerivedItemList target cteName S.length is) [lv]).filter fun lv' =>
          isTrue (evalExpr (cteBindTable db cteName ((evalQuery db target).map lookupCell)) (S ++ [lv']) []
            (cteReplaceDerivedExpr target cteName (S.length + 1) on))
        if ms.isEmpty then [lv ++ (cteReplaceDerivedItemList target cteName S.length is).map fun _ => nullRow] else ms) =
      (acc.flatMap fun lv =>
        let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [cteCrossItems_replaceDerived target cteName db S is [lv] his, hnull is]
      have hon' : (fun lv' => isTrue (evalExpr (cteBindTable db cteName ((evalQuery db target).map lookupCell)) (S ++ [lv']) []
                    (cteReplaceDerivedExpr target cteName (S.length + 1) on))) =
                  (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        funext fun lv' => by
          have hlen : (S ++ [lv']).length = S.length + 1 := by simp
          rw [← hlen]
          exact congrArg isTrue
            (cteEvalExpr_replaceDerived target cteName db (S ++ [lv']) [] on (fun hc => absurd rfl hc) hon)
      rw [hon']
    rw [hstep]
    exact cteEvalFroms_replaceDerived target cteName db S rest _ hrest

private theorem cteEvalSelect_replaceDerived (target : Select) (cteName : String) (db : Tables α) :
    ∀ (S : Stack α) (q : Select),
      cteName ∉ cteSelectTables q →
      evalSelect (cteBindTable db cteName ((evalQuery db target).map lookupCell)) S
        (cteReplaceDerivedSelect target cteName S.length q) = evalSelect db S q
  | S, .mk d items froms filter none ord off lim, h => by
    simp only [cteSelectTables, List.mem_append, not_or] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
    simp only [cteReplaceDerivedSelect, evalSelect]
    rw [cteEvalFroms_replaceDerived target cteName db S froms [[]] hf]
    have hfilt : (fun lv => holdsAll (cteBindTable db cteName ((evalQuery db target).map lookupCell)) (S ++ [lv])
                    (cteReplaceDerivedExprList target cteName (S.length + 1) filter)) =
                 (fun lv => holdsAll db (S ++ [lv]) filter) :=
      funext fun lv => by
        have hlen : (S ++ [lv]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteHoldsAll_replaceDerived target cteName db (S ++ [lv]) filter hfl
    have hitems : (fun p : Level α × List (Level α) => evalItems (cteBindTable db cteName ((evalQuery db target).map lookupCell)) (S ++ [p.1]) p.2
                    (cteReplaceDerivedExprStrList target cteName (S.length + 1) items)) =
                  (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items) :=
      funext fun p => by
        have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteEvalItems_replaceDerived target cteName db (S ++ [p.1]) p.2 items (fun _ => by simp) hi
    rw [hfilt, hitems]
  | S, .mk d items froms filter (some []) ord off lim, h => by
    simp only [cteSelectTables, List.mem_append, not_or] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
    simp only [cteReplaceDerivedSelect, cteReplaceDerivedExprList, evalSelect]
    rw [cteEvalFroms_replaceDerived target cteName db S froms [[]] hf]
    have hfilt : (fun lv => holdsAll (cteBindTable db cteName ((evalQuery db target).map lookupCell)) (S ++ [lv])
                    (cteReplaceDerivedExprList target cteName (S.length + 1) filter)) =
                 (fun lv => holdsAll db (S ++ [lv]) filter) :=
      funext fun lv => by
        have hlen : (S ++ [lv]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteHoldsAll_replaceDerived target cteName db (S ++ [lv]) filter hfl
    have hitems : (fun p : Level α × List (Level α) => evalItems (cteBindTable db cteName ((evalQuery db target).map lookupCell)) (S ++ [p.1]) p.2
                    (cteReplaceDerivedExprStrList target cteName (S.length + 1) items)) =
                  (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items) :=
      funext fun p => by
        have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteEvalItems_replaceDerived target cteName db (S ++ [p.1]) p.2 items (fun _ => by simp) hi
    rw [hfilt, hitems]
  | S, .mk d items froms filter (some (k :: ks')) ord off lim, h => by
    simp only [cteSelectTables, List.mem_append, not_or] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, hg⟩
    simp only [cteReplaceDerivedSelect, cteReplaceDerivedExprList, evalSelect]
    rw [cteEvalFroms_replaceDerived target cteName db S froms [[]] hf]
    have hfilt : (fun lv => holdsAll (cteBindTable db cteName ((evalQuery db target).map lookupCell)) (S ++ [lv])
                    (cteReplaceDerivedExprList target cteName (S.length + 1) filter)) =
                 (fun lv => holdsAll db (S ++ [lv]) filter) :=
      funext fun lv => by
        have hlen : (S ++ [lv]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteHoldsAll_replaceDerived target cteName db (S ++ [lv]) filter hfl
    have hks : (fun lv => evalKeys (cteBindTable db cteName ((evalQuery db target).map lookupCell)) (S ++ [lv])
                  (cteReplaceDerivedExpr target cteName (S.length + 1) k ::
                   cteReplaceDerivedExprList target cteName (S.length + 1) ks')) =
               (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) :=
      funext fun lv => by
        have hlen : (S ++ [lv]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteEvalKeys_replaceDerived target cteName db (S ++ [lv]) (k :: ks') hg
    have hitems : (fun p : Level α × List (Level α) => evalItems (cteBindTable db cteName ((evalQuery db target).map lookupCell)) (S ++ [p.1]) p.2
                    (cteReplaceDerivedExprStrList target cteName (S.length + 1) items)) =
                  (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items) :=
      funext fun p => by
        have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
        rw [← hlen]
        exact cteEvalItems_replaceDerived target cteName db (S ++ [p.1]) p.2 items (fun _ => by simp) hi
    rw [hfilt, hks, hitems]
  | S, .unionAll names a b, h => by
    simp only [cteSelectTables, List.mem_append, not_or] at h
    simp only [cteReplaceDerivedSelect, evalSelect]
    rw [cteEvalSelect_replaceDerived target cteName db S a h.1,
        cteEvalSelect_replaceDerived target cteName db S b h.2]
end

end ReuseSound

/-- Find the first normalized subquery occurring at least twice in `cands`. -/
private def cteFindDuplicateSelect : List Select → Option Select
  | [] => none
  | s :: rest =>
      if rest.any (cteSelectEq s) then some s else cteFindDuplicateSelect rest

private def cteExtractLoop : Nat → Query → List CteDef × Query
  | 0, q => ([], q)
  | fuel + 1, q =>
      let cands := cteCollectDerivedSelect 0 q
      match cteFindDuplicateSelect cands with
      | none => ([], q)
      | some target =>
          let freshName := cteFreshName (cteSelectTables q) "__cte_"
          let q' := cteReplaceDerivedSelect target freshName 0 q
          let (restCtes, finalQ) := cteExtractLoop fuel q'
          ({ name := freshName, body := target } :: restCtes, finalQ)

/-- **`merge.cte-reuse`**: Detect identical uncorrelated derived-table subqueries
(`Item.derived q`) appearing ≥ 2 times in a `Query`, lift them into shared
`CteDef` entries with fresh names, and replace references with `Item.table`. -/
def extractSharedCtes (q : Query) : CtePlan :=
  let (ctes, main) := cteExtractLoop (cteCollectDerivedSelect 0 q).length q
  ⟨ctes, main⟩

private theorem cteExtractLoop_outputNames :
    ∀ (fuel : Nat) (q : Query), (cteExtractLoop fuel q).2.outputNames = q.outputNames
  | 0, _ => rfl
  | fuel + 1, q => by
    simp only [cteExtractLoop]
    split
    · rfl
    · rename_i target _
      rw [cteExtractLoop_outputNames fuel _, cteReplaceDerivedSelect_outputNames]

theorem extractSharedCtes_outputNames (q : Query) :
    (extractSharedCtes q).outputNames = q.outputNames :=
  cteExtractLoop_outputNames _ q

private theorem cteExtractLoop_sound {α : Type} [Scalar α] [DecidableEq α] :
    ∀ (fuel : Nat) (q : Query) (db : Tables α),
      evalCtePlan db ⟨(cteExtractLoop fuel q).1, (cteExtractLoop fuel q).2⟩ = evalQuery db q
  | 0, _, _ => rfl
  | fuel + 1, q, db => by
    simp only [cteExtractLoop]
    split
    · rfl
    · rename_i target _
      change evalCtePlan (cteBindTable db (cteFreshName (cteSelectTables q) "__cte_")
        ((evalQuery db target).map lookupCell))
        ⟨(cteExtractLoop fuel (cteReplaceDerivedSelect target
            (cteFreshName (cteSelectTables q) "__cte_") 0 q)).1,
         (cteExtractLoop fuel (cteReplaceDerivedSelect target
            (cteFreshName (cteSelectTables q) "__cte_") 0 q)).2⟩ = evalQuery db q
      rw [cteExtractLoop_sound fuel _ _]
      exact cteEvalSelect_replaceDerived target (cteFreshName (cteSelectTables q) "__cte_") db [] q
        (cteFreshName_not_mem (cteSelectTables q) "__cte_")

/-- **Soundness of `merge.cte-reuse`**: `extractSharedCtes` preserves `evalQuery`
unconditionally for every database `db`. -/
theorem extractSharedCtes_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (q : Query) :
    evalCtePlan db (extractSharedCtes q) = evalQuery db q :=
  cteExtractLoop_sound _ q db


end CypherLean.Sql
