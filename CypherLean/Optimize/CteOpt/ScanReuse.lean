import CypherLean.Optimize.CteOpt.Base
import CypherLean.Optimize.CteOpt.PredPush
import CypherLean.Optimize.CteOpt.Prune

namespace CypherLean.Sql

open CypherLean

/-! ## Section 7: Pass 5 — `mat.scan-reuse-union` (`scanReuseUnion`) -/

private theorem cteIsTrue_andCell {α : Type} [Scalar α] [DecidableEq α] (a b : Option α) :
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

private theorem cteIsTrue_orCell {α : Type} [Scalar α] [DecidableEq α] (a b : Option α) :
    isTrue (orCell a b) = (isTrue a || isTrue b) := by
  unfold isTrue orCell boolCell truthOf
  cases ha : a.bind Scalar.truth with
  | none =>
    cases hb : b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [or3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases hb : b.bind Scalar.truth with
    | none => simp [or3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [or3, Scalar.truth_ofBool]

private def cteAndList : List Expr → Expr
  | [] => .lit (.bool true)
  | [e] => e
  | e :: rest => .and e (cteAndList rest)

private def cteOrList : List Expr → Expr
  | [] => .lit (.bool false)
  | [e] => e
  | e :: rest => .or e (cteOrList rest)

private theorem cteIsTrue_andList {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, isTrue (evalExpr db S [] (cteAndList fs)) = holdsAll db S fs
  | [] => by simp [cteAndList, evalExpr, holdsAll, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
  | [e] => by simp [cteAndList, holdsAll]
  | e :: e2 :: rest => by
    simp only [cteAndList, evalExpr, cteIsTrue_andCell, holdsAll]
    rw [cteIsTrue_andList db S (e2 :: rest)]
    rfl

private theorem cteIsTrue_orList_of_mem {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ {ps : List Expr} {p : Expr}, p ∈ ps →
      isTrue (evalExpr db S [] p) = true →
      isTrue (evalExpr db S [] (cteOrList ps)) = true
  | [], _, h, _ => by cases h
  | [q], p, h, hp => by simp at h; subst h; exact hp
  | q1 :: q2 :: rest, p, h, hp => by
    simp only [cteOrList, evalExpr, cteIsTrue_orCell, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | hr
    · exact Or.inl hp
    · exact Or.inr (cteIsTrue_orList_of_mem db S hr hp)

private def cteDisjFilter (disjuncts : List Expr) : List Expr :=
  if disjuncts.isEmpty then [] else [cteOrList disjuncts]

private def cteScanImpliesDisj (disjuncts : List Expr) (depth : Nat) (filters : List Expr) : Bool :=
  if disjuncts.isEmpty then true
  else
    filters.all (ctePureColPred depth 0) &&
    disjuncts.any (cteExprEq (cteAndList (filters.map (cteRetargetExpr 0 0))))

private theorem cteHoldsAll_retarget {α : Type} [Scalar α] [DecidableEq α]
    (db₁ db₂ : Tables α) (S : Stack α) (r : Row α) :
    ∀ fs : List Expr, fs.all (ctePureColPred S.length 0) = true →
      holdsAll db₁ (S ++ [[r]]) fs = holdsAll db₂ [[r]] (fs.map (cteRetargetExpr 0 0))
  | [], _ => rfl
  | e :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, holdsAll]
    have hrow : (S ++ [[r]])[S.length]?.bind (·[0]?) = ([[r]] : Stack α)[0]?.bind (·[0]?) := by
      simp [List.getElem?_append_right]
    rw [cteEvalExpr_pure_retarget db₁ db₂ (S ++ [[r]]) [[r]] [] [] S.length 0 0 0 hrow e h.1,
        cteHoldsAll_retarget db₁ db₂ S r rest h.2]

private theorem cteScanImpliesDisj_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (r : Row α) (disjuncts : List Expr) (filters : List Expr)
    (himp : cteScanImpliesDisj disjuncts S.length filters = true)
    (hholds : holdsAll db (S ++ [[r]]) filters = true) :
    holdsAll db [[r]] (cteDisjFilter disjuncts) = true := by
  unfold cteScanImpliesDisj at himp
  unfold cteDisjFilter
  cases hempty : disjuncts.isEmpty
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at himp ⊢
    rcases himp with ⟨hpure, hany⟩
    obtain ⟨d, hdMem, hdEq⟩ := List.any_eq_true.mp hany
    have hdEq' := cteExprEq_sound hdEq
    simp only [holdsAll, Bool.and_true]
    apply cteIsTrue_orList_of_mem db [[r]] hdMem
    rw [← hdEq', cteIsTrue_andList, ← cteHoldsAll_retarget db db S r filters hpure]
    exact hholds
  · simp [hempty, holdsAll]

/-- Information collected for one single-table scan of base table `tableName`. -/
private structure CteScanInfo where
  tableName : String
  cols : List String
  pureFilter : Option Expr

mutual
private def cteCollectScansExpr (depth : Nat) : Expr → List CteScanInfo
  | .col .. | .lit .. | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteCollectScansExpr depth a ++ cteCollectScansExpr depth b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteCollectScansExpr depth a
  | .caseWhen arms d => cteCollectScansPairs depth arms ++ cteCollectScansExpr depth d
  | .fn _ xs | .array xs => cteCollectScansList depth xs
  | .exists q | .sub q => cteCollectScansSelect depth q

private def cteCollectScansList (depth : Nat) : List Expr → List CteScanInfo
  | [] => []
  | e :: rest => cteCollectScansExpr depth e ++ cteCollectScansList depth rest

private def cteCollectScansPairs (depth : Nat) : List (Expr × Expr) → List CteScanInfo
  | [] => []
  | (c, v) :: rest =>
      cteCollectScansExpr depth c ++ cteCollectScansExpr depth v ++ cteCollectScansPairs depth rest

private def cteCollectScansStrExprList (depth : Nat) : List (String × Expr) → List CteScanInfo
  | [] => []
  | (_, e) :: rest => cteCollectScansExpr depth e ++ cteCollectScansStrExprList depth rest

private def cteCollectScansNatExprList (depth : Nat) : List (Nat × Expr) → List CteScanInfo
  | [] => []
  | (_, e) :: rest => cteCollectScansExpr depth e ++ cteCollectScansNatExprList depth rest

private def cteCollectScansListList (depth : Nat) : List (List Expr) → List CteScanInfo
  | [] => []
  | xs :: rest => cteCollectScansList depth xs ++ cteCollectScansListList depth rest

private def cteCollectScansExprStrList (depth : Nat) : List (Expr × String) → List CteScanInfo
  | [] => []
  | (e, _) :: rest => cteCollectScansExpr depth e ++ cteCollectScansExprStrList depth rest

private def cteCollectScansItem (depth : Nat) : Item → List CteScanInfo
  | .table _ | .windowAgg .. => []
  | .derived q => cteCollectScansSelect depth q
  | .lateral q => cteCollectScansSelect (depth + 1) q
  | .unnest e => cteCollectScansExpr (depth + 1) e
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
      cteCollectScansList (depth + 1) sk ++ cteCollectScansStrExprList (depth + 1) sc ++
      cteCollectScansListList (depth + 1) prior ++ cteCollectScansNatExprList (depth + 1) kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
      cteCollectScansSelect depth seed ++ cteCollectScansNatExprList depth kf
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => cteCollectScansList (depth + 1) sk

private def cteCollectScansItemList (depth : Nat) : List Item → List CteScanInfo
  | [] => []
  | i :: rest => cteCollectScansItem depth i ++ cteCollectScansItemList depth rest

private def cteCollectScansFrom (depth : Nat) : From → List CteScanInfo
  | .item i => cteCollectScansItem depth i
  | .leftJoin is on => cteCollectScansItemList depth is ++ cteCollectScansExpr (depth + 1) on

private def cteCollectScansFromList (depth : Nat) : List From → List CteScanInfo
  | [] => []
  | f :: rest => cteCollectScansFrom depth f ++ cteCollectScansFromList depth rest

private def cteCollectScansSelect (depth : Nat) : Select → List CteScanInfo
  | .mk _ items froms filter grp _ _ _ =>
      let here : List CteScanInfo := match froms with
        | [.item (.table t)] =>
            let cols := cteCollectUsedColsExprStrList [(depth, 0)] items ++
                        cteCollectUsedColsList [(depth, 0)] filter ++
                        (match grp with | none => [] | some ks => cteCollectUsedColsList [(depth, 0)] ks)
            let pf := if !filter.isEmpty && filter.all (ctePureColPred depth 0) then
              some (cteAndList (filter.map (cteRetargetExpr 0 0)))
            else none
            [{ tableName := t, cols := cols, pureFilter := pf }]
        | _ => []
      here ++
      cteCollectScansExprStrList (depth + 1) items ++
      cteCollectScansFromList depth froms ++
      cteCollectScansList (depth + 1) filter ++
      (match grp with | none => [] | some ks => cteCollectScansList (depth + 1) ks)
  | .unionAll _ a b => cteCollectScansSelect depth a ++ cteCollectScansSelect depth b
end

private def cteScanEligible (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat)
    (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr)) : Bool :=
  cteOnlyReadsColsExprStrList cteName unionCols [(depth, 0)] (depth + 1) items &&
  cteOnlyReadsColsList cteName unionCols [(depth, 0)] (depth + 1) filter &&
  (match grp with | none => true | some ks => cteOnlyReadsColsList cteName unionCols [(depth, 0)] (depth + 1) ks) &&
  cteScanImpliesDisj disjuncts depth filter &&
  (tbl != cteName)

mutual
private def cteRewriteScansExpr (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .cmp op a b => .cmp op (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
                           (cteRewriteScansExpr tbl cteName unionCols disjuncts depth b)
  | .arith op a b => .arith op (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
                               (cteRewriteScansExpr tbl cteName unionCols disjuncts depth b)
  | .and a b => .and (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
                     (cteRewriteScansExpr tbl cteName unionCols disjuncts depth b)
  | .or a b => .or (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
                   (cteRewriteScansExpr tbl cteName unionCols disjuncts depth b)
  | .not a => .not (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
  | .isNull a => .isNull (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
  | .isNotNull a => .isNotNull (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
  | .caseWhen arms d =>
      .caseWhen (cteRewriteScansPairs tbl cteName unionCols disjuncts depth arms)
                (cteRewriteScansExpr tbl cteName unionCols disjuncts depth d)
  | .size a => .size (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
  | .abs a => .abs (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
  | .strPred op a b => .strPred op (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
                                   (cteRewriteScansExpr tbl cteName unionCols disjuncts depth b)
  | .fn n xs => .fn n (cteRewriteScansList tbl cteName unionCols disjuncts depth xs)
  | .countStar => .countStar
  | .agg fn a => .agg fn (cteRewriteScansExpr tbl cteName unionCols disjuncts depth a)
  | .exists q => .exists (cteRewriteScansSelect tbl cteName unionCols disjuncts depth q)
  | .sub q => .sub (cteRewriteScansSelect tbl cteName unionCols disjuncts depth q)
  | .array xs => .array (cteRewriteScansList tbl cteName unionCols disjuncts depth xs)

private def cteRewriteScansList (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest =>
      cteRewriteScansExpr tbl cteName unionCols disjuncts depth e ::
      cteRewriteScansList tbl cteName unionCols disjuncts depth rest

private def cteRewriteScansPairs (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
      (cteRewriteScansExpr tbl cteName unionCols disjuncts depth c,
       cteRewriteScansExpr tbl cteName unionCols disjuncts depth v) ::
      cteRewriteScansPairs tbl cteName unionCols disjuncts depth rest

private def cteRewriteScansStrExprList (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest =>
      (n, cteRewriteScansExpr tbl cteName unionCols disjuncts depth e) ::
      cteRewriteScansStrExprList tbl cteName unionCols disjuncts depth rest

private def cteRewriteScansNatExprList (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (n, e) :: rest =>
      (n, cteRewriteScansExpr tbl cteName unionCols disjuncts depth e) ::
      cteRewriteScansNatExprList tbl cteName unionCols disjuncts depth rest

private def cteRewriteScansListList (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest =>
      cteRewriteScansList tbl cteName unionCols disjuncts depth xs ::
      cteRewriteScansListList tbl cteName unionCols disjuncts depth rest

private def cteRewriteScansExprStrList (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest =>
      (cteRewriteScansExpr tbl cteName unionCols disjuncts depth e, n) ::
      cteRewriteScansExprStrList tbl cteName unionCols disjuncts depth rest

private def cteRewriteScansItem (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : Item → Item
  | .table n => .table n
  | .derived q => .derived (cteRewriteScansSelect tbl cteName unionCols disjuncts depth q)
  | .lateral q => .lateral (cteRewriteScansSelect tbl cteName unionCols disjuncts (depth + 1) q)
  | .unnest e => .unnest (cteRewriteScansExpr tbl cteName unionCols disjuncts (depth + 1) e)
  | .recTrail et near far eid tt tk tc minD sk sc prior kf =>
      .recTrail et near far eid tt tk tc minD
        (cteRewriteScansList tbl cteName unionCols disjuncts (depth + 1) sk)
        (cteRewriteScansStrExprList tbl cteName unionCols disjuncts (depth + 1) sc)
        (cteRewriteScansListList tbl cteName unionCols disjuncts (depth + 1) prior)
        (cteRewriteScansNatExprList tbl cteName unionCols disjuncts (depth + 1) kf)
  | .magicRecTrail seed et near far eid tt tk tc minD kf =>
      .magicRecTrail (cteRewriteScansSelect tbl cteName unionCols disjuncts depth seed)
        et near far eid tt tk tc minD
        (cteRewriteScansNatExprList tbl cteName unionCols disjuncts depth kf)
  | .reach et near far tt tk sk =>
      .reach et near far tt tk (cteRewriteScansList tbl cteName unionCols disjuncts (depth + 1) sk)
  | .minDepthReach et near far tt tk sk =>
      .minDepthReach et near far tt tk (cteRewriteScansList tbl cteName unionCols disjuncts (depth + 1) sk)
  | .windowAgg t p w a => .windowAgg t p w a

private def cteRewriteScansItemList (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : List Item → List Item
  | [] => []
  | i :: rest =>
      cteRewriteScansItem tbl cteName unionCols disjuncts depth i ::
      cteRewriteScansItemList tbl cteName unionCols disjuncts depth rest

private def cteRewriteScansFrom (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : From → From
  | .item i => .item (cteRewriteScansItem tbl cteName unionCols disjuncts depth i)
  | .leftJoin is on =>
      .leftJoin (cteRewriteScansItemList tbl cteName unionCols disjuncts depth is)
        (cteRewriteScansExpr tbl cteName unionCols disjuncts (depth + 1) on)

private def cteRewriteScansFromList (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : List From → List From
  | [] => []
  | f :: rest =>
      cteRewriteScansFrom tbl cteName unionCols disjuncts depth f ::
      cteRewriteScansFromList tbl cteName unionCols disjuncts depth rest

private def cteRewriteScansSelect (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) : Select → Select
  | .mk dist items froms filter grp ord off lim =>
      if (match froms with
          | [.item (.table t)] => t == tbl && cteScanEligible tbl cteName unionCols disjuncts depth items filter grp
          | _ => false) then
        .mk dist items [.item (.table cteName)] filter grp ord off lim
      else
        .mk dist (cteRewriteScansExprStrList tbl cteName unionCols disjuncts (depth + 1) items)
          (cteRewriteScansFromList tbl cteName unionCols disjuncts depth froms)
          (cteRewriteScansList tbl cteName unionCols disjuncts (depth + 1) filter)
          (match grp with | none => none | some ks => some (cteRewriteScansList tbl cteName unionCols disjuncts (depth + 1) ks))
          ord off lim
  | .unionAll names a b =>
      .unionAll names (cteRewriteScansSelect tbl cteName unionCols disjuncts depth a)
        (cteRewriteScansSelect tbl cteName unionCols disjuncts depth b)
end

private theorem cteRewriteScansSelect_outputNames (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (depth : Nat) (q : Select) :
    (cteRewriteScansSelect tbl cteName unionCols disjuncts depth q).outputNames = q.outputNames := by
  cases q with
  | mk dist items froms filter grp ord off lim =>
    have hmap : ∀ xs : List (Expr × String),
        (cteRewriteScansExprStrList tbl cteName unionCols disjuncts (depth + 1) xs).map Prod.snd =
        xs.map Prod.snd := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ _ ih => simp [cteRewriteScansExprStrList, ih]
    cases froms with
    | nil =>
      cases grp <;> simp [cteRewriteScansSelect, Select.outputNames, hmap]
    | cons f fs =>
      cases fs with
      | cons _ _ =>
        cases grp <;> simp [cteRewriteScansSelect, Select.outputNames, hmap]
      | nil =>
        cases f with
        | leftJoin _ _ =>
          cases grp <;> simp [cteRewriteScansSelect, Select.outputNames, hmap]
        | item it =>
          cases it with
          | table t =>
            cases grp <;>
              (simp only [cteRewriteScansSelect];
               cases (t == tbl && cteScanEligible tbl cteName unionCols disjuncts depth items filter _) <;>
                 simp [Select.outputNames, hmap])
          | _ =>
            cases grp <;> simp [cteRewriteScansSelect, Select.outputNames, hmap]
  | unionAll names a b => rfl

private def cteScanBody (tbl : String) (unionCols : List String) (disjuncts : List Expr) : Query :=
  .mk false (unionCols.map fun c => (.col 0 0 c, c)) [.item (.table tbl)]
    (cteDisjFilter disjuncts) none [] 0 none

private def cteProjectRow {α : Type} (cols : List String) (r : Row α) : Row α :=
  lookupCell (cols.map fun c => (c, r c))

private theorem cteProjectRow_agree {α : Type} (cols : List String) (r : Row α) :
    cteRowsAgreeOn cols (cteProjectRow cols r) r := by
  intro c hc
  unfold cteProjectRow lookupCell
  induction cols with
  | nil => cases hc
  | cons k rest ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases hkc : k == c
    · have heq : k = c := by simpa using hkc
      subst heq; simp
    · simp only [hkc]
      rcases List.mem_cons.mp hc with rfl | hr
      · simp at hkc
      · exact ih hr

private theorem cteEvalScanBody_rows {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (tbl : String) (unionCols : List String) (disjuncts : List Expr) :
    (evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell =
      ((db tbl).filter fun r => holdsAll db [[r]] (cteDisjFilter disjuncts)).map
        (cteProjectRow unionCols) := by
  unfold cteScanBody evalQuery evalSelect
  simp only [Bool.false_eq_true, ↓reduceIte, orderRows_nil, window, List.drop_zero,
             evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  rw [List.map_map, List.map_map]
  have haux : ∀ rows : List (Row α),
      (((rows.map fun r => [r]).filter fun lv => holdsAll db [lv] (cteDisjFilter disjuncts)).map
        fun lv => lookupCell (evalItems db [lv] [lv] (unionCols.map fun c => (.col 0 0 c, c)))) =
      (rows.filter fun r => holdsAll db [[r]] (cteDisjFilter disjuncts)).map
        (cteProjectRow unionCols) := by
    intro rows
    induction rows with
    | nil => rfl
    | cons r rest ih =>
      simp only [List.map_cons, List.filter_cons]
      cases holdsAll db [[r]] (cteDisjFilter disjuncts)
      · exact ih
      · simp only [↓reduceIte, List.map_cons, ih]
        congr 1
        unfold cteProjectRow
        congr 1
        rw [evalItems_eq, List.map_map]
        rfl
  exact haux (db tbl)

section ScanReuseSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem cteScanRewrite_single_kept (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) (S : Stack α) (filter : List Expr)
    (hfl : cteOnlyReadsColsList cteName unionCols [(S.length, 0)] (S.length + 1) filter = true)
    (himp : cteScanImpliesDisj disjuncts S.length filter = true)
    (hfresh : cteName ∉ cteExprListTables filter) :
    let db' := cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)
    Forall2 (cteLevelAgree S.length [(S.length, 0)] unionCols)
      ((evalFroms db' S [.item (.table cteName)] [[]]).filter fun lv => holdsAll db' (S ++ [lv]) filter)
      ((evalFroms db S [.item (.table tbl)] [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
  intro db'
  have hdb'_eq : db' cteName = ((db tbl).filter fun r => holdsAll db [[r]] (cteDisjFilter disjuncts)).map
      (cteProjectRow unionCols) := by
    simp only [db', cteBindTable, beq_self_eq_true, ↓reduceIte]
    exact cteEvalScanBody_rows db tbl unionCols disjuncts
  simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, hdb'_eq]
  have haux : ∀ rows : List (Row α),
      Forall2 (cteLevelAgree S.length [(S.length, 0)] unionCols)
        ((((rows.filter fun r => holdsAll db [[r]] (cteDisjFilter disjuncts)).map
            (cteProjectRow unionCols)).map fun r => [r]).filter fun lv => holdsAll db' (S ++ [lv]) filter)
        ((rows.map fun r => [r]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
    intro rows
    induction rows with
    | nil => exact .nil
    | cons r rest ih =>
      simp only [List.filter_cons, List.map_cons]
      have hlvAgree : cteLevelAgree S.length [(S.length, 0)] unionCols [cteProjectRow unionCols r] [r] :=
        cteLevelAgree_append_row S.length [(S.length, 0)] unionCols
          (cteLevelAgree_refl S.length [(S.length, 0)] unionCols [])
          (by simp; exact cteProjectRow_agree unionCols r)
      have hSAgree : cteStackAgree [(S.length, 0)] unionCols (S ++ [[cteProjectRow unionCols r]]) (S ++ [[r]]) :=
        cteStackAgree_append [(S.length, 0)] unionCols (cteStackAgree_refl [(S.length, 0)] unionCols S) hlvAgree
      have hfiltEq : holdsAll db' (S ++ [[cteProjectRow unionCols r]]) filter = holdsAll db (S ++ [[r]]) filter := by
        have h1 : holdsAll db' (S ++ [[cteProjectRow unionCols r]]) filter =
                  holdsAll db (S ++ [[cteProjectRow unionCols r]]) filter :=
          cteHoldsAll_congr_db db' db (S ++ [[cteProjectRow unionCols r]]) filter fun t ht => by
            have hne : (t == cteName) = false := by
              cases h : (t == cteName)
              · rfl
              · exfalso; have heq : t = cteName := by simpa using h
                subst heq; exact hfresh ht
            simp [db', cteBindTable, hne]
        rw [h1]
        have hlen : (S ++ [[cteProjectRow unionCols r]]).length = S.length + 1 := by simp
        exact cteHoldsAll_agreeCols cteName unionCols db db (fun _ _ => rfl)
          (Forall2.refl_of_mem _ fun _ _ _ _ => rfl)
          [(S.length, 0)] (S ++ [[cteProjectRow unionCols r]]) (S ++ [[r]]) filter hSAgree (hlen ▸ hfl)
      cases hdisj : holdsAll db [[r]] (cteDisjFilter disjuncts)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hhold : holdsAll db (S ++ [[r]]) filter
        · exact ih
        · exfalso
          have htrue := cteScanImpliesDisj_sound db S r disjuncts filter himp hhold
          rw [hdisj] at htrue; cases htrue
      · simp only [↓reduceIte, List.map_cons, List.filter_cons, hfiltEq]
        cases holdsAll db (S ++ [[r]]) filter
        · exact ih
        · exact .cons hlvAgree ih
  exact haux (db tbl)

private theorem cteScanRewrite_single_sound (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (helig : cteScanEligible tbl cteName unionCols disjuncts S.length items filter grp = true)
    (hfresh : cteName ∉ cteSelectTables (.mk d items [.item (.table tbl)] filter grp ord off lim)) :
    let db' := cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)
    evalSelect db' S (.mk d items [.item (.table cteName)] filter grp ord off lim) =
      evalSelect db S (.mk d items [.item (.table tbl)] filter grp ord off lim) := by
  intro db'
  have hSrefl := cteStackAgree_refl [(S.length, 0)] unionCols S
  have hitemsOf :
      cteOnlyReadsColsExprStrList cteName unionCols [(S.length, 0)] (S.length + 1) items = true →
      cteName ∉ cteExprStrListTables items →
      ∀ (lv₁ lv₂ : Level α) (g₁ g₂ : List (Level α)),
        cteLevelAgree S.length [(S.length, 0)] unionCols lv₁ lv₂ →
        Forall2 (cteLevelAgree S.length [(S.length, 0)] unionCols) g₁ g₂ →
        evalItems db' (S ++ [lv₁]) g₁ items = evalItems db (S ++ [lv₂]) g₂ items := by
    intro hi hiFresh lv₁ lv₂ g₁ g₂ hlv hgr
    have h1 : evalItems db' (S ++ [lv₁]) g₁ items = evalItems db (S ++ [lv₁]) g₁ items :=
      cteEvalItems_congr_db db' db (S ++ [lv₁]) g₁ items fun t ht => by
        have hne : (t == cteName) = false := by
          cases h : (t == cteName)
          · rfl
          · exfalso; have heq : t = cteName := by simpa using h
            subst heq; exact hiFresh ht
        simp [db', cteBindTable, hne]
    rw [h1]
    have hlen : (S ++ [lv₁]).length = S.length + 1 := by simp
    have hsub : (S ++ [lv₁]).length - 1 = S.length := by simp
    have hgr' : Forall2 (cteLevelAgree ((S ++ [lv₁]).length - 1) [(S.length, 0)] unionCols) g₁ g₂ := by
      simpa [hsub] using hgr
    exact cteEvalItems_agreeCols cteName unionCols db db (fun _ _ => rfl)
      (Forall2.refl_of_mem _ fun _ _ _ _ => rfl)
      [(S.length, 0)] (S ++ [lv₁]) (S ++ [lv₂]) g₁ g₂ items
      (cteStackAgree_append [(S.length, 0)] unionCols hSrefl hlv)
      (fun _ => by simp) hgr' (hlen ▸ hi)
  cases grp with
  | none =>
    simp only [cteScanEligible, Bool.and_eq_true, bne_iff_ne] at helig
    rcases helig with ⟨⟨⟨⟨hi, hfl⟩, _⟩, himp⟩, _⟩
    simp only [cteSelectTables, List.mem_append, not_or] at hfresh
    rcases hfresh with ⟨⟨⟨hiFresh, _⟩, hflFresh⟩, _⟩
    have hkept := cteScanRewrite_single_kept tbl cteName unionCols disjuncts db S filter hfl himp hflFresh
    have hitemsEq := hitemsOf hi hiFresh
    simp only [evalSelect]
    have hout :
        ((((evalFroms db' S [.item (.table cteName)] [[]]).filter fun lv => holdsAll db' (S ++ [lv]) filter).map fun lv => (lv, [lv])).map
          fun p => evalItems db' (S ++ [p.1]) p.2 items) =
        ((((evalFroms db S [.item (.table tbl)] [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])).map
          fun p => evalItems db (S ++ [p.1]) p.2 items) := by
      rw [List.map_map, List.map_map]
      exact Forall2.map_eq (fun lv₁ lv₂ hlv => hitemsEq lv₁ lv₂ [lv₁] [lv₂] hlv (.cons hlv .nil)) hkept
    rw [hout]
  | some ks =>
    simp only [cteScanEligible, Bool.and_eq_true, bne_iff_ne] at helig
    rcases helig with ⟨⟨⟨⟨hi, hfl⟩, hg⟩, himp⟩, _⟩
    simp only [cteSelectTables, List.mem_append, not_or] at hfresh
    rcases hfresh with ⟨⟨⟨hiFresh, _⟩, hflFresh⟩, hgFresh⟩
    have hkept := cteScanRewrite_single_kept tbl cteName unionCols disjuncts db S filter hfl himp hflFresh
    have hitemsEq := hitemsOf hi hiFresh
    cases ks with
    | nil =>
      simp only [evalSelect, List.map_cons, List.map_nil]
      have hhead := cteForall2_headD hkept (cteLevelAgree_refl S.length [(S.length, 0)] unionCols [])
      rw [hitemsEq _ _ _ _ hhead hkept]
    | cons k ks' =>
      simp only [evalSelect]
      have hgrps := Forall2.groupBy_eq (k₁ := fun lv => evalKeys db' (S ++ [lv]) (k :: ks'))
          (k₂ := fun lv => evalKeys db (S ++ [lv]) (k :: ks')) hkept fun lv₁ lv₂ hlv => by
        have h1 : evalKeys db' (S ++ [lv₁]) (k :: ks') = evalKeys db (S ++ [lv₁]) (k :: ks') :=
          cteEvalKeys_congr_db db' db (S ++ [lv₁]) (k :: ks') fun t ht => by
            have hne : (t == cteName) = false := by
              cases h : (t == cteName)
              · rfl
              · exfalso; have heq : t = cteName := by simpa using h
                subst heq; exact hgFresh ht
            simp [db', cteBindTable, hne]
        dsimp only
        rw [h1]
        have hlen : (S ++ [lv₁]).length = S.length + 1 := by simp
        have hg' : cteOnlyReadsColsList cteName unionCols [(S.length, 0)] (S ++ [lv₁]).length (k :: ks') = true := by
          simpa [hlen] using hg
        exact cteEvalKeys_agreeCols cteName unionCols db db (fun _ _ => rfl)
          (Forall2.refl_of_mem _ fun _ _ _ _ => rfl)
          [(S.length, 0)] (S ++ [lv₁]) (S ++ [lv₂]) (k :: ks')
          (cteStackAgree_append [(S.length, 0)] unionCols hSrefl hlv) hg'
      have hout :
          (((groupBy (fun lv => evalKeys db' (S ++ [lv]) (k :: ks'))
              ((evalFroms db' S [.item (.table cteName)] [[]]).filter fun lv => holdsAll db' (S ++ [lv]) filter)).map
              fun g => (g.headD [], g)).map fun p => evalItems db' (S ++ [p.1]) p.2 items) =
          (((groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
              ((evalFroms db S [.item (.table tbl)] [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map
              fun g => (g.headD [], g)).map fun p => evalItems db (S ++ [p.1]) p.2 items) := by
        rw [List.map_map, List.map_map]
        exact Forall2.map_eq (fun g₁ g₂ hgRel =>
          hitemsEq (g₁.headD []) (g₂.headD []) g₁ g₂
            (cteForall2_headD hgRel (cteLevelAgree_refl S.length [(S.length, 0)] unionCols [])) hgRel) hgrps
      rw [hout]

mutual
private theorem cteEvalExpr_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (e : Expr),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteExprTables e →
      evalExpr (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S grp
        (cteRewriteScansExpr tbl cteName unionCols disjuncts S.length e) = evalExpr db S grp e
  | _, _, .col .., _, _ => rfl
  | _, _, .lit .., _, _ => rfl
  | _, _, .countStar, _, _ => rfl
  | S, grp, .cmp _ a b, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp a hS h.1,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp b hS h.2]
  | S, grp, .arith _ a b, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp a hS h.1,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp b hS h.2]
  | S, grp, .and a b, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp a hS h.1,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp b hS h.2]
  | S, grp, .or a b, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp a hS h.1,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp b hS h.2]
  | S, grp, .not a, hS, h => by
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp a hS h]
  | S, grp, .isNull a, hS, h => by
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp a hS h]
  | S, grp, .isNotNull a, hS, h => by
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp a hS h]
  | S, grp, .caseWhen arms d, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalArms_rewriteScans tbl cteName unionCols disjuncts db S grp arms hS h.1,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp d hS h.2]
  | S, grp, .size a, hS, h => by
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp a hS h]
  | S, grp, .abs a, hS, h => by
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp a hS h]
  | S, grp, .strPred _ a b, hS, h => by
    simp only [cteExprTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp a hS h.1,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp b hS h.2]
  | S, grp, .fn _ xs, hS, h => by
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalValues_rewriteScans tbl cteName unionCols disjuncts db S grp xs hS h]
  | S, grp, .agg fn a, hS, h => by
    simp only [cteRewriteScansExpr, evalExpr]
    cases grp with
    | nil => rfl
    | cons g gs =>
      have hSne : S ≠ [] := hS (by simp)
      congr 1
      apply List.map_congr_left
      intro lv _
      have hlen := cteLength_dropLast_append S lv hSne
      rw [← hlen]
      exact cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db (S.dropLast ++ [lv]) [] a
        (fun hc => absurd rfl hc) h
  | S, _, .exists q, _, h => by
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalSelect_rewriteScans tbl cteName unionCols disjuncts db S q h]
  | S, _, .sub q, _, h => by
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalSelect_rewriteScans tbl cteName unionCols disjuncts db S q h]
  | S, grp, .array xs, hS, h => by
    simp only [cteRewriteScansExpr, evalExpr,
      cteEvalValues_rewriteScans tbl cteName unionCols disjuncts db S grp xs hS h]

private theorem cteEvalValues_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List Expr),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteExprListTables xs →
      evalValues (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S grp
        (cteRewriteScansList tbl cteName unionCols disjuncts S.length xs) = evalValues db S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, e :: rest, hS, h => by
    simp only [cteExprListTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansList, evalValues,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp e hS h.1,
      cteEvalValues_rewriteScans tbl cteName unionCols disjuncts db S grp rest hS h.2]

private theorem cteEvalValueLists_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xss : List (List Expr)),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteExprListListTables xss →
      evalValueLists (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S grp
        (cteRewriteScansListList tbl cteName unionCols disjuncts S.length xss) = evalValueLists db S grp xss
  | _, _, [], _, _ => rfl
  | S, grp, xs :: rest, hS, h => by
    simp only [cteExprListListTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansListList, evalValueLists,
      cteEvalValues_rewriteScans tbl cteName unionCols disjuncts db S grp xs hS h.1,
      cteEvalValueLists_rewriteScans tbl cteName unionCols disjuncts db S grp rest hS h.2]

private theorem cteEvalNamedExprs_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (String × Expr)),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteStrExprListTables xs →
      evalNamedExprs (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S grp
        (cteRewriteScansStrExprList tbl cteName unionCols disjuncts S.length xs) = evalNamedExprs db S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, (n, e) :: rest, hS, h => by
    simp only [cteStrExprListTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansStrExprList, evalNamedExprs,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp e hS h.1,
      cteEvalNamedExprs_rewriteScans tbl cteName unionCols disjuncts db S grp rest hS h.2]

private theorem cteEvalKeyFilters_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (Nat × Expr)),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteNatExprListTables xs →
      evalKeyFilters (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S grp
        (cteRewriteScansNatExprList tbl cteName unionCols disjuncts S.length xs) = evalKeyFilters db S grp xs
  | _, _, [], _, _ => rfl
  | S, grp, (idx, e) :: rest, hS, h => by
    simp only [cteNatExprListTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansNatExprList, evalKeyFilters,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp e hS h.1,
      cteEvalKeyFilters_rewriteScans tbl cteName unionCols disjuncts db S grp rest hS h.2]

private theorem cteEvalArms_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (arms : List (Expr × Expr)),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteExprPairListTables arms →
      evalArms (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S grp
        (cteRewriteScansPairs tbl cteName unionCols disjuncts S.length arms) = evalArms db S grp arms
  | _, _, [], _, _ => rfl
  | S, grp, (c, v) :: rest, hS, h => by
    simp only [cteExprPairListTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansPairs, evalArms,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp c hS h.1.1,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp v hS h.1.2,
      cteEvalArms_rewriteScans tbl cteName unionCols disjuncts db S grp rest hS h.2]

private theorem cteEvalItems_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (items : List (Expr × String)),
      (grp ≠ [] → S ≠ []) →
      cteName ∉ cteExprStrListTables items →
      evalItems (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S grp
        (cteRewriteScansExprStrList tbl cteName unionCols disjuncts S.length items) = evalItems db S grp items
  | _, _, [], _, _ => rfl
  | S, grp, (e, n) :: rest, hS, h => by
    simp only [cteExprStrListTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansExprStrList, evalItems,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S grp e hS h.1,
      cteEvalItems_rewriteScans tbl cteName unionCols disjuncts db S grp rest hS h.2]

private theorem cteEvalKeys_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (ks : List Expr),
      cteName ∉ cteExprListTables ks →
      evalKeys (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S
        (cteRewriteScansList tbl cteName unionCols disjuncts S.length ks) = evalKeys db S ks
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [cteExprListTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansList, evalKeys,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S [] e (fun hc => absurd rfl hc) h.1,
      cteEvalKeys_rewriteScans tbl cteName unionCols disjuncts db S rest h.2]

private theorem cteHoldsAll_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (fs : List Expr),
      cteName ∉ cteExprListTables fs →
      holdsAll (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S
        (cteRewriteScansList tbl cteName unionCols disjuncts S.length fs) = holdsAll db S fs
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [cteExprListTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansList, holdsAll,
      cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db S [] e (fun hc => absurd rfl hc) h.1,
      cteHoldsAll_rewriteScans tbl cteName unionCols disjuncts db S rest h.2]

private theorem cteEvalItem_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (lv : Level α) (i : Item),
      cteName ∉ cteItemTables i →
      evalItem (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S lv
        (cteRewriteScansItem tbl cteName unionCols disjuncts S.length i) = evalItem db S lv i
  | _, _, .table n, h => by
    simp only [cteItemTables, List.mem_singleton] at h
    have hne : (n == cteName) = false := by simp [Ne.symm h]
    simp [cteRewriteScansItem, evalItem, cteBindTable, hne]
  | S, _, .derived q, h => by
    simp only [cteRewriteScansItem, evalItem,
      cteEvalSelect_rewriteScans tbl cteName unionCols disjuncts db S q h]
  | S, lv, .lateral q, h => by
    simp only [cteRewriteScansItem, evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, cteEvalSelect_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) q h]
  | S, lv, .unnest e, h => by
    simp only [cteRewriteScansItem, evalItem]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    rw [← hlen, cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) [] e
      (fun hc => absurd rfl hc) h]
  | S, lv, .recTrail et near far eid tt tk tc minD sk sc prior kf, h => by
    simp only [cteItemTables, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rcases h with ⟨⟨⟨⟨⟨het, htt⟩, hsk⟩, hsc⟩, hpi⟩, hkf⟩
    have het' : (et == cteName) = false := by simp [Ne.symm het]
    have htt' : (tt == cteName) = false := by simp [Ne.symm htt]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    simp only [cteRewriteScansItem, evalItem, cteBindTable, het', htt', Bool.false_eq_true, ↓reduceIte]
    rw [← hlen,
      cteEvalValues_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) [] sk (fun hc => absurd rfl hc) hsk,
      cteEvalNamedExprs_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) [] sc (fun hc => absurd rfl hc) hsc,
      cteEvalValueLists_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) [] prior (fun hc => absurd rfl hc) hpi,
      cteEvalKeyFilters_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) [] kf (fun hc => absurd rfl hc) hkf]
  | S, _, .magicRecTrail seed et near far eid tt tk tc minD kf, h => by
    simp only [cteItemTables, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rcases h with ⟨⟨⟨het, htt⟩, hs⟩, hkf⟩
    have het' : (et == cteName) = false := by simp [Ne.symm het]
    have htt' : (tt == cteName) = false := by simp [Ne.symm htt]
    simp only [cteRewriteScansItem, evalItem, cteBindTable, het', htt', Bool.false_eq_true, ↓reduceIte]
    rw [cteEvalSelect_rewriteScans tbl cteName unionCols disjuncts db S seed hs,
        cteEvalKeyFilters_rewriteScans tbl cteName unionCols disjuncts db S [] kf (fun hc => absurd rfl hc) hkf]
  | S, lv, .reach et near far tt tk sk, h => by
    simp only [cteItemTables, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    have het' : (et == cteName) = false := by simp [Ne.symm het]
    have htt' : (tt == cteName) = false := by simp [Ne.symm htt]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    simp only [cteRewriteScansItem, evalItem, cteBindTable, het', htt', Bool.false_eq_true, ↓reduceIte]
    rw [← hlen, cteEvalValues_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) [] sk (fun hc => absurd rfl hc) hsk]
  | S, lv, .minDepthReach et near far tt tk sk, h => by
    simp only [cteItemTables, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    have het' : (et == cteName) = false := by simp [Ne.symm het]
    have htt' : (tt == cteName) = false := by simp [Ne.symm htt]
    have hlen : (S ++ [lv]).length = S.length + 1 := by simp
    simp only [cteRewriteScansItem, evalItem, cteBindTable, het', htt', Bool.false_eq_true, ↓reduceIte]
    rw [← hlen, cteEvalValues_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) [] sk (fun hc => absurd rfl hc) hsk]
  | _, _, .windowAgg t _ _ _, h => by
    simp only [cteItemTables, List.mem_singleton] at h
    have hne : (t == cteName) = false := by simp [Ne.symm h]
    simp [cteRewriteScansItem, evalItem, cteBindTable, hne]

private theorem cteCrossItems_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (is : List Item) (acc : List (Level α)),
      cteName ∉ cteItemListTables is →
      crossItems (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S
        (cteRewriteScansItemList tbl cteName unionCols disjuncts S.length is) acc = crossItems db S is acc
  | _, [], _, _ => rfl
  | S, i :: rest, acc, h => by
    simp only [cteItemListTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansItemList, crossItems]
    have hstep : acc.flatMap (fun lv => (evalItem (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S lv
        (cteRewriteScansItem tbl cteName unionCols disjuncts S.length i)).map fun row => lv ++ [row]) =
        acc.flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [cteEvalItem_rewriteScans tbl cteName unionCols disjuncts db S lv i h.1]
    rw [hstep]
    exact cteCrossItems_rewriteScans tbl cteName unionCols disjuncts db S rest _ h.2

private theorem cteEvalFroms_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (fs : List From) (acc : List (Level α)),
      cteName ∉ cteFromListTables fs →
      evalFroms (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S
        (cteRewriteScansFromList tbl cteName unionCols disjuncts S.length fs) acc = evalFroms db S fs acc
  | _, [], _, _ => rfl
  | S, .item i :: rest, acc, h => by
    simp only [cteFromListTables, cteFromTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansFromList, cteRewriteScansFrom, evalFroms]
    have hstep : acc.flatMap (fun lv => (evalItem (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S lv
        (cteRewriteScansItem tbl cteName unionCols disjuncts S.length i)).map fun row => lv ++ [row]) =
        acc.flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv
      rw [cteEvalItem_rewriteScans tbl cteName unionCols disjuncts db S lv i h.1]
    rw [hstep]
    exact cteEvalFroms_rewriteScans tbl cteName unionCols disjuncts db S rest _ h.2
  | S, .leftJoin is on :: rest, acc, h => by
    simp only [cteFromListTables, cteFromTables, List.mem_append, not_or] at h
    rcases h with ⟨⟨his, hon⟩, hrest⟩
    simp only [cteRewriteScansFromList, cteRewriteScansFrom, evalFroms]
    have hnull : ∀ xs : List Item, (cteRewriteScansItemList tbl cteName unionCols disjuncts S.length xs).map (fun _ => (nullRow : Row α)) =
                 xs.map (fun _ => (nullRow : Row α)) := by
      intro xs; induction xs with
      | nil => rfl
      | cons _ _ ih => simp [cteRewriteScansItemList, ih]
    have hstep : (acc.flatMap fun lv =>
        let ms := (crossItems (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S
            (cteRewriteScansItemList tbl cteName unionCols disjuncts S.length is) [lv]).filter fun lv' =>
          isTrue (evalExpr (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) (S ++ [lv']) []
            (cteRewriteScansExpr tbl cteName unionCols disjuncts (S.length + 1) on))
        if ms.isEmpty then [lv ++ (cteRewriteScansItemList tbl cteName unionCols disjuncts S.length is).map fun _ => nullRow] else ms) =
      (acc.flatMap fun lv =>
        let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [cteCrossItems_rewriteScans tbl cteName unionCols disjuncts db S is [lv] his, hnull is]
      have hon' : (fun lv' => isTrue (evalExpr (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) (S ++ [lv']) []
                    (cteRewriteScansExpr tbl cteName unionCols disjuncts (S.length + 1) on))) =
                  (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        funext fun lv' => by
          have hlen : (S ++ [lv']).length = S.length + 1 := by simp
          rw [← hlen]
          exact congrArg isTrue
            (cteEvalExpr_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv']) [] on (fun hc => absurd rfl hc) hon)
      rw [hon']
    rw [hstep]
    exact cteEvalFroms_rewriteScans tbl cteName unionCols disjuncts db S rest _ hrest

private theorem cteEvalSelect_rewriteScans (tbl cteName : String) (unionCols : List String)
    (disjuncts : List Expr) (db : Tables α) :
    ∀ (S : Stack α) (q : Select),
      cteName ∉ cteSelectTables q →
      evalSelect (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S
        (cteRewriteScansSelect tbl cteName unionCols disjuncts S.length q) = evalSelect db S q
  | S, .mk d items froms filter none ord off lim, h => by
    have hsplit : ∀ (q' : Select),
        q' = .mk d (cteRewriteScansExprStrList tbl cteName unionCols disjuncts (S.length + 1) items)
          (cteRewriteScansFromList tbl cteName unionCols disjuncts S.length froms)
          (cteRewriteScansList tbl cteName unionCols disjuncts (S.length + 1) filter) none ord off lim →
        evalSelect (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S q' =
          evalSelect db S (.mk d items froms filter none ord off lim) := by
      rintro _ rfl
      simp only [cteSelectTables, List.mem_append, not_or] at h
      rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
      simp only [evalSelect]
      rw [cteEvalFroms_rewriteScans tbl cteName unionCols disjuncts db S froms [[]] hf]
      have hfilt : (fun lv => holdsAll (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) (S ++ [lv])
                      (cteRewriteScansList tbl cteName unionCols disjuncts (S.length + 1) filter)) =
                   (fun lv => holdsAll db (S ++ [lv]) filter) :=
        funext fun lv => by
          have hlen : (S ++ [lv]).length = S.length + 1 := by simp
          rw [← hlen]
          exact cteHoldsAll_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) filter hfl
      have hitems : (fun p : Level α × List (Level α) => evalItems (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) (S ++ [p.1]) p.2
                      (cteRewriteScansExprStrList tbl cteName unionCols disjuncts (S.length + 1) items)) =
                    (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items) :=
        funext fun p => by
          have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
          rw [← hlen]
          exact cteEvalItems_rewriteScans tbl cteName unionCols disjuncts db (S ++ [p.1]) p.2 items (fun _ => by simp) hi
      rw [hfilt, hitems]
    simp only [cteRewriteScansSelect]
    cases froms with
    | nil => exact hsplit _ rfl
    | cons f fs =>
      cases fs with
      | cons _ _ => exact hsplit _ (by simp)
      | nil =>
        cases f with
        | leftJoin _ _ => exact hsplit _ (by simp)
        | item it =>
          cases it with
          | table t =>
            dsimp only
            split
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨rfl, helig⟩
              exact cteScanRewrite_single_sound t cteName unionCols disjuncts db S d items filter none ord off lim helig h
            · exact hsplit _ rfl
          | _ => exact hsplit _ (by simp)
  | S, .mk d items froms filter (some []) ord off lim, h => by
    have hsplit : ∀ (q' : Select),
        q' = .mk d (cteRewriteScansExprStrList tbl cteName unionCols disjuncts (S.length + 1) items)
          (cteRewriteScansFromList tbl cteName unionCols disjuncts S.length froms)
          (cteRewriteScansList tbl cteName unionCols disjuncts (S.length + 1) filter) (some []) ord off lim →
        evalSelect (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S q' =
          evalSelect db S (.mk d items froms filter (some []) ord off lim) := by
      rintro _ rfl
      simp only [cteSelectTables, List.mem_append, not_or] at h
      rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
      simp only [evalSelect]
      rw [cteEvalFroms_rewriteScans tbl cteName unionCols disjuncts db S froms [[]] hf]
      have hfilt : (fun lv => holdsAll (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) (S ++ [lv])
                      (cteRewriteScansList tbl cteName unionCols disjuncts (S.length + 1) filter)) =
                   (fun lv => holdsAll db (S ++ [lv]) filter) :=
        funext fun lv => by
          have hlen : (S ++ [lv]).length = S.length + 1 := by simp
          rw [← hlen]
          exact cteHoldsAll_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) filter hfl
      have hitems : (fun p : Level α × List (Level α) => evalItems (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) (S ++ [p.1]) p.2
                      (cteRewriteScansExprStrList tbl cteName unionCols disjuncts (S.length + 1) items)) =
                    (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items) :=
        funext fun p => by
          have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
          rw [← hlen]
          exact cteEvalItems_rewriteScans tbl cteName unionCols disjuncts db (S ++ [p.1]) p.2 items (fun _ => by simp) hi
      rw [hfilt, hitems]
    simp only [cteRewriteScansSelect, cteRewriteScansList]
    cases froms with
    | nil => exact hsplit _ rfl
    | cons f fs =>
      cases fs with
      | cons _ _ => exact hsplit _ (by simp)
      | nil =>
        cases f with
        | leftJoin _ _ => exact hsplit _ (by simp)
        | item it =>
          cases it with
          | table t =>
            dsimp only
            split
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨rfl, helig⟩
              exact cteScanRewrite_single_sound t cteName unionCols disjuncts db S d items filter (some []) ord off lim helig h
            · exact hsplit _ rfl
          | _ => exact hsplit _ (by simp)
  | S, .mk d items froms filter (some (k :: ks')) ord off lim, h => by
    have hsplit : ∀ (q' : Select),
        q' = .mk d (cteRewriteScansExprStrList tbl cteName unionCols disjuncts (S.length + 1) items)
          (cteRewriteScansFromList tbl cteName unionCols disjuncts S.length froms)
          (cteRewriteScansList tbl cteName unionCols disjuncts (S.length + 1) filter)
          (some (cteRewriteScansExpr tbl cteName unionCols disjuncts (S.length + 1) k ::
                 cteRewriteScansList tbl cteName unionCols disjuncts (S.length + 1) ks')) ord off lim →
        evalSelect (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) S q' =
          evalSelect db S (.mk d items froms filter (some (k :: ks')) ord off lim) := by
      rintro _ rfl
      simp only [cteSelectTables, List.mem_append, not_or] at h
      rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, hg⟩
      simp only [evalSelect]
      rw [cteEvalFroms_rewriteScans tbl cteName unionCols disjuncts db S froms [[]] hf]
      have hfilt : (fun lv => holdsAll (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) (S ++ [lv])
                      (cteRewriteScansList tbl cteName unionCols disjuncts (S.length + 1) filter)) =
                   (fun lv => holdsAll db (S ++ [lv]) filter) :=
        funext fun lv => by
          have hlen : (S ++ [lv]).length = S.length + 1 := by simp
          rw [← hlen]
          exact cteHoldsAll_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) filter hfl
      have hks : (fun lv => evalKeys (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) (S ++ [lv])
                    (cteRewriteScansExpr tbl cteName unionCols disjuncts (S.length + 1) k ::
                     cteRewriteScansList tbl cteName unionCols disjuncts (S.length + 1) ks')) =
                 (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) :=
        funext fun lv => by
          have hlen : (S ++ [lv]).length = S.length + 1 := by simp
          rw [← hlen]
          exact cteEvalKeys_rewriteScans tbl cteName unionCols disjuncts db (S ++ [lv]) (k :: ks') hg
      have hitems : (fun p : Level α × List (Level α) => evalItems (cteBindTable db cteName ((evalQuery db (cteScanBody tbl unionCols disjuncts)).map lookupCell)) (S ++ [p.1]) p.2
                      (cteRewriteScansExprStrList tbl cteName unionCols disjuncts (S.length + 1) items)) =
                    (fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items) :=
        funext fun p => by
          have hlen : (S ++ [p.1]).length = S.length + 1 := by simp
          rw [← hlen]
          exact cteEvalItems_rewriteScans tbl cteName unionCols disjuncts db (S ++ [p.1]) p.2 items (fun _ => by simp) hi
      rw [hfilt, hks, hitems]
    simp only [cteRewriteScansSelect, cteRewriteScansList]
    cases froms with
    | nil => exact hsplit _ rfl
    | cons f fs =>
      cases fs with
      | cons _ _ => exact hsplit _ (by simp)
      | nil =>
        cases f with
        | leftJoin _ _ => exact hsplit _ (by simp)
        | item it =>
          cases it with
          | table t =>
            dsimp only
            split
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨rfl, helig⟩
              exact cteScanRewrite_single_sound t cteName unionCols disjuncts db S d items filter (some (k :: ks')) ord off lim helig h
            · exact hsplit _ rfl
          | _ => exact hsplit _ (by simp)
  | S, .unionAll names a b, h => by
    simp only [cteSelectTables, List.mem_append, not_or] at h
    simp only [cteRewriteScansSelect, evalSelect,
      cteEvalSelect_rewriteScans tbl cteName unionCols disjuncts db S a h.1,
      cteEvalSelect_rewriteScans tbl cteName unionCols disjuncts db S b h.2]
end

end ScanReuseSound

private def cteFindMultiScanTable (scans : List CteScanInfo) : Option String :=
  let tables := cteDedup (scans.map (·.tableName))
  tables.find? fun t => (scans.filter fun s => s.tableName == t).length >= 2

private def cteScanReuseLoop : Nat → Query → List CteDef × Query
  | 0, q => ([], q)
  | fuel + 1, q =>
      let scans := cteCollectScansSelect 0 q
      match cteFindMultiScanTable scans with
      | none => ([], q)
      | some tbl =>
          let tblScans := scans.filter fun s => s.tableName == tbl
          let unionCols := cteDedup (tblScans.flatMap (·.cols))
          let disjuncts :=
            if tblScans.all (·.pureFilter.isSome) then
              tblScans.filterMap (·.pureFilter)
            else []
          let cteName := cteFreshName (cteSelectTables q) "__scan_"
          let body := cteScanBody tbl unionCols disjuncts
          let q' := cteRewriteScansSelect tbl cteName unionCols disjuncts 0 q
          let (restCtes, finalQ) := cteScanReuseLoop fuel q'
          ({ name := cteName, body := body } :: restCtes, finalQ)

/-- **`mat.scan-reuse-union`**: When a query scans the same base table `t` multiple times
with different projected columns and/or compatible filters, merge them into a single shared
CTE scanning `t` with the union of needed columns and optional disjunctive filter
`p₁ OR p₂ OR ...`, rewriting each scan to read from the shared CTE. -/
def scanReuseUnion (q : Query) : CtePlan :=
  let scans := cteCollectScansSelect 0 q
  let (ctes, main) := cteScanReuseLoop scans.length q
  ⟨ctes, main⟩

private theorem cteScanReuseLoop_outputNames :
    ∀ (fuel : Nat) (q : Query), (cteScanReuseLoop fuel q).2.outputNames = q.outputNames
  | 0, _ => rfl
  | fuel + 1, q => by
    simp only [cteScanReuseLoop]
    split
    · rfl
    · rw [cteScanReuseLoop_outputNames fuel _, cteRewriteScansSelect_outputNames]

theorem scanReuseUnion_outputNames (q : Query) :
    (scanReuseUnion q).outputNames = q.outputNames :=
  cteScanReuseLoop_outputNames _ q

private theorem cteScanReuseLoop_sound {α : Type} [Scalar α] [DecidableEq α] :
    ∀ (fuel : Nat) (q : Query) (db : Tables α),
      evalCtePlan db ⟨(cteScanReuseLoop fuel q).1, (cteScanReuseLoop fuel q).2⟩ = evalQuery db q
  | 0, _, _ => rfl
  | fuel + 1, q, db => by
    simp only [cteScanReuseLoop]
    split
    · rfl
    · rename_i tbl _
      dsimp only
      let scans := cteCollectScansSelect 0 q
      let tblScans := scans.filter fun s => s.tableName == tbl
      let unionCols := cteDedup (tblScans.flatMap (·.cols))
      let disjuncts :=
        if tblScans.all (·.pureFilter.isSome) then tblScans.filterMap (·.pureFilter) else []
      let cteName := cteFreshName (cteSelectTables q) "__scan_"
      let body := cteScanBody tbl unionCols disjuncts
      let q' := cteRewriteScansSelect tbl cteName unionCols disjuncts 0 q
      change evalCtePlan (cteBindTable db cteName ((evalQuery db body).map lookupCell))
          ⟨(cteScanReuseLoop fuel q').1, (cteScanReuseLoop fuel q').2⟩ = evalQuery db q
      rw [cteScanReuseLoop_sound fuel q' _]
      exact cteEvalSelect_rewriteScans tbl cteName unionCols disjuncts db [] q
        (cteFreshName_not_mem (cteSelectTables q) "__scan_")

/-- **Soundness of `mat.scan-reuse-union`**: `scanReuseUnion` preserves `evalQuery`
unconditionally for every database `db`. -/
theorem scanReuseUnion_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (q : Query) :
    evalCtePlan db (scanReuseUnion q) = evalQuery db q :=
  cteScanReuseLoop_sound _ q db

end CypherLean.Sql
