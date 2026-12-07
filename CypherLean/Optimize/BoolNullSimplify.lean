import CypherLean.Optimize.ExprSimplify
import CypherLean.Optimize.NotNullFold

/-!
# Boolean Algebra, Null Propagation, Redundant Predicate, and IN-List Passes

Four verified, semantics-preserving SQL IR optimization passes:

1. **`boolAlgebraSimplify` (`expr.bool-simplify`):** Full Kleene 3-valued boolean
   algebra simplification on `Expr` (double negation `NOT (NOT p) → p`, De Morgan
   `NOT (a AND b) → NOT a OR NOT b` / `NOT (a OR b) → NOT a AND NOT b`,
   absorption `a AND (a OR b) → a` / `a OR (a AND b) → a` in all orientations,
   idempotence `a AND a → a` / `a OR a → a`, identities `a AND TRUE → a` /
   `a OR FALSE → a`, annihilators `a AND FALSE → FALSE` / `a OR TRUE → TRUE`,
   and negation constants `NOT TRUE → FALSE` / `NOT FALSE → TRUE` / `NOT NULL → NULL`).
   Proved sound unconditionally (`boolAlgebraSimplify_sound`).

2. **`nullSimplify` (`expr.null-simplify`):** Schema-aware non-null propagation
   using `NotNullDb m db`: folds `e IS NULL → FALSE`, `e IS NOT NULL → TRUE`,
   `NULL IS NULL → TRUE`, `NULL IS NOT NULL → FALSE`, `COALESCE(nonNull, y) → nonNull`
   (both `.fn "coalesce"` / `.fn "cypher_coalesce"` and `CASE WHEN` encodings),
   and `NULLIF(x, NULL) → x`. Proved sound under `NotNullDb m db` and `NullFnLaws α`
   (`nullSimplify_sound`).

3. **`redundantPredElim` (`expr.redundant-pred`):** `WHERE` conjunct flattening,
   syntactic deduplication (`p ∧ p → p`), subsumed range conjunct removal
   (`x > c1 ∧ x > c2`, `x = c1 ∧ x > c2`, etc. under `RangeOrderLaws α`),
   syntactic subsumption, and `e = e` tautology elimination whenever `e` is
   known non-null (either always non-null or guaranteed non-null by another
   conjunct in the same `WHERE` list). Proved sound under `RangeOrderLaws α`
   (`redundantPredElim_sound`).

4. **`inListSimplify` (`expr.in-list`):** SQL IR `IN`-list normalization for
   `cypher_in` / `__pg_any_=` array membership (`x IN () → FALSE`,
   `x IN (c) → x = c`, literal/expression deduplication) and OR-of-equalities
   (`x = c1 OR x = c2 OR x = c1 → x = c1 OR x = c2`, `x = c OR c = x → x = c`).
   Proved sound under `InListFnLaws α` (`inListSimplify_sound`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared 3-Valued Logic Lemmas & Bottom-Up Expression Mapper -/

section Shared3VL
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem bnTruthOf_boolCell (b : Option Bool) :
    truthOf (boolCell (α := α) b) = b := by
  cases b <;> simp [boolCell, truthOf, Scalar.truth_ofBool]

omit [DecidableEq α] in
private theorem bnBoolCell_truthOf_of_isBool {x : Option α}
    (h : x = none ∨ ∃ b, x = some (Scalar.ofBool b)) :
    boolCell (truthOf x) = x := by
  rcases h with rfl | ⟨b, rfl⟩
  · rfl
  · simp [boolCell, truthOf, Scalar.truth_ofBool]

omit [DecidableEq α] in
private theorem bnIsTrue_boolCell_truthOf (x : Option α) :
    isTrue (boolCell (α := α) (truthOf x)) = isTrue x := by
  unfold isTrue
  rw [bnTruthOf_boolCell]

private theorem bnNot3_not3 (a : Option Bool) : not3 (not3 a) = a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

private theorem bnNot3_and3 (a b : Option Bool) : not3 (and3 a b) = or3 (not3 a) (not3 b) := by
  cases a with
  | none => cases b with | none => rfl | some y => cases y <;> rfl
  | some x => cases x <;> cases b with | none => rfl | some y => cases y <;> rfl

private theorem bnNot3_or3 (a b : Option Bool) : not3 (or3 a b) = and3 (not3 a) (not3 b) := by
  cases a with
  | none => cases b with | none => rfl | some y => cases y <;> rfl
  | some x => cases x <;> cases b with | none => rfl | some y => cases y <;> rfl

private theorem bnAnd3_idem (a : Option Bool) : and3 a a = a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

private theorem bnOr3_idem (a : Option Bool) : or3 a a = a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

private theorem bnAnd3_comm (a b : Option Bool) : and3 a b = and3 b a := by
  cases a with
  | none => cases b with | none => rfl | some y => cases y <;> rfl
  | some x => cases x <;> cases b with | none => rfl | some y => cases y <;> rfl

private theorem bnOr3_comm (a b : Option Bool) : or3 a b = or3 b a := by
  cases a with
  | none => cases b with | none => rfl | some y => cases y <;> rfl
  | some x => cases x <;> cases b with | none => rfl | some y => cases y <;> rfl

private theorem bnOr3_assoc (a b c : Option Bool) : or3 (or3 a b) c = or3 a (or3 b c) := by
  cases a with
  | none => cases b with
    | none => cases c with | none => rfl | some z => cases z <;> rfl
    | some y => cases y <;> cases c with | none => rfl | some z => cases z <;> rfl
  | some x => cases x <;> cases b with
    | none => cases c with | none => rfl | some z => cases z <;> rfl
    | some y => cases y <;> cases c with | none => rfl | some z => cases z <;> rfl

private theorem bnAnd3_or3_absorb (a b : Option Bool) : and3 a (or3 a b) = a := by
  cases a with
  | none => cases b with | none => rfl | some y => cases y <;> rfl
  | some x => cases x <;> cases b with | none => rfl | some y => cases y <;> rfl

private theorem bnOr3_and3_absorb (a b : Option Bool) : or3 a (and3 a b) = a := by
  cases a with
  | none => cases b with | none => rfl | some y => cases y <;> rfl
  | some x => cases x <;> cases b with | none => rfl | some y => cases y <;> rfl

private theorem bnAnd3_true_left (a : Option Bool) : and3 (some true) a = a := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem bnAnd3_true_right (a : Option Bool) : and3 a (some true) = a := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem bnAnd3_false_left (a : Option Bool) : and3 (some false) a = some false := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem bnAnd3_false_right (a : Option Bool) : and3 a (some false) = some false := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem bnOr3_false_left (a : Option Bool) : or3 (some false) a = a := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem bnOr3_false_right (a : Option Bool) : or3 a (some false) = a := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem bnOr3_true_left (a : Option Bool) : or3 (some true) a = some true := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem bnOr3_true_right (a : Option Bool) : or3 a (some true) = some true := by
  cases a with | none => rfl | some b => cases b <;> rfl

omit [DecidableEq α] in
private theorem bnTruthOf_ofBool (b : Bool) :
    truthOf (some (Scalar.ofBool b : α)) = some b := by
  simp [truthOf, Scalar.truth_ofBool]

omit [DecidableEq α] in
private theorem bnOrCell_assoc (a b c : Option α) :
    orCell (orCell a b) c = orCell a (orCell b c) := by
  simp only [orCell, bnTruthOf_boolCell, bnOr3_assoc]

omit [DecidableEq α] in
private theorem bnOrCell_comm (a b : Option α) :
    orCell a b = orCell b a := by
  simp only [orCell, bnOr3_comm]

omit [DecidableEq α] in
private theorem bnOrCell_idem (a : Option α) :
    orCell a a = boolCell (truthOf a) := by
  simp only [orCell, bnOr3_idem]

omit [DecidableEq α] in
private theorem bnOrCell_false_left (a : Option α) :
    orCell (some (Scalar.ofBool false)) a = boolCell (truthOf a) := by
  simp only [orCell, bnTruthOf_ofBool, bnOr3_false_left]

omit [DecidableEq α] in
private theorem bnOrCell_false_right (a : Option α) :
    orCell a (some (Scalar.ofBool false)) = boolCell (truthOf a) := by
  simp only [orCell, bnTruthOf_ofBool, bnOr3_false_right]

end Shared3VL

/-! ### Generic Bottom-Up Value + Predicate Expression Mapper -/

mutual
private def bnMapExpr (fVal fPred : Expr → Expr) : Expr → Expr
  | .col l p c => fVal (.col l p c)
  | .lit v => fVal (.lit v)
  | .countStar => fVal .countStar
  | .cmp op a b => fVal (.cmp op (bnMapExpr fVal fPred a) (bnMapExpr fVal fPred b))
  | .arith op a b => fVal (.arith op (bnMapExpr fVal fPred a) (bnMapExpr fVal fPred b))
  | .and a b => fVal (.and (bnMapExpr fVal fPred a) (bnMapExpr fVal fPred b))
  | .or a b => fVal (.or (bnMapExpr fVal fPred a) (bnMapExpr fVal fPred b))
  | .not a => fVal (.not (bnMapExpr fVal fPred a))
  | .isNull a => fVal (.isNull (bnMapExpr fVal fPred a))
  | .isNotNull a => fVal (.isNotNull (bnMapExpr fVal fPred a))
  | .caseWhen arms d => fVal (.caseWhen (bnMapArms fVal fPred arms) (bnMapExpr fVal fPred d))
  | .size a => fVal (.size (bnMapExpr fVal fPred a))
  | .abs a => fVal (.abs (bnMapExpr fVal fPred a))
  | .strPred op a b => fVal (.strPred op (bnMapExpr fVal fPred a) (bnMapExpr fVal fPred b))
  | .fn name xs => fVal (.fn name (bnMapExprs fVal fPred xs))
  | .agg fn a => fVal (.agg fn (bnMapExpr fVal fPred a))
  | .exists q => fVal (.exists (bnMapSelect fVal fPred q))
  | .sub q => fVal (.sub (bnMapSelect fVal fPred q))
  | .array xs => fVal (.array (bnMapExprs fVal fPred xs))

private def bnMapArms (fVal fPred : Expr → Expr) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (fPred (bnMapExpr fVal fPred c), bnMapExpr fVal fPred v) :: bnMapArms fVal fPred rest

private def bnMapExprs (fVal fPred : Expr → Expr) : List Expr → List Expr
  | [] => []
  | e :: rest => bnMapExpr fVal fPred e :: bnMapExprs fVal fPred rest

private def bnMapPreds (fVal fPred : Expr → Expr) : List Expr → List Expr
  | [] => []
  | e :: rest => fPred (bnMapExpr fVal fPred e) :: bnMapPreds fVal fPred rest

private def bnMapExprLists (fVal fPred : Expr → Expr) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => bnMapExprs fVal fPred xs :: bnMapExprLists fVal fPred rest

private def bnMapNamedExprs (fVal fPred : Expr → Expr) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, bnMapExpr fVal fPred e) :: bnMapNamedExprs fVal fPred rest

private def bnMapKeyFilters (fVal fPred : Expr → Expr) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, bnMapExpr fVal fPred e) :: bnMapKeyFilters fVal fPred rest

private def bnMapItems (fVal fPred : Expr → Expr) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (bnMapExpr fVal fPred e, n) :: bnMapItems fVal fPred rest

private def bnMapItem (fVal fPred : Expr → Expr) : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => .derived (bnMapSelect fVal fPred q)
  | .lateral q => .lateral (bnMapSelect fVal fPred q)
  | .unnest e => .unnest (bnMapExpr fVal fPred e)
  | .reach et near far tt tk sk => .reach et near far tt tk (bnMapExprs fVal fPred sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (bnMapExprs fVal fPred sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (bnMapExprs fVal fPred sk) (bnMapNamedExprs fVal fPred sc)
      (bnMapExprLists fVal fPred prior) (bnMapKeyFilters fVal fPred kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail (bnMapSelect fVal fPred seed) et near far eid tt tk tc md (bnMapKeyFilters fVal fPred kf)

private def bnMapItemList (fVal fPred : Expr → Expr) : List Item → List Item
  | [] => []
  | i :: rest => bnMapItem fVal fPred i :: bnMapItemList fVal fPred rest

private def bnMapFroms (fVal fPred : Expr → Expr) : List From → List From
  | [] => []
  | .item i :: rest => .item (bnMapItem fVal fPred i) :: bnMapFroms fVal fPred rest
  | .leftJoin is on :: rest =>
    .leftJoin (bnMapItemList fVal fPred is) (fPred (bnMapExpr fVal fPred on)) :: bnMapFroms fVal fPred rest

private def bnMapOptExprs (fVal fPred : Expr → Expr) : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (bnMapExprs fVal fPred ks)

private def bnMapSelect (fVal fPred : Expr → Expr) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (bnMapItems fVal fPred items) (bnMapFroms fVal fPred froms) (bnMapPreds fVal fPred filter)
      (bnMapOptExprs fVal fPred grp) ord off lim
  | .unionAll names a b => .unionAll names (bnMapSelect fVal fPred a) (bnMapSelect fVal fPred b)
end

private theorem bnMapItems_names (fVal fPred : Expr → Expr) :
    ∀ its : List (Expr × String), (bnMapItems fVal fPred its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [bnMapItems, bnMapItems_names fVal fPred rest]

private theorem bnMapItemList_map_nullRow {α : Type} (fVal fPred : Expr → Expr) :
    ∀ is : List Item,
      (bnMapItemList fVal fPred is).map (fun _ => nullRow (α := α)) = is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: rest => by simp [bnMapItemList, bnMapItemList_map_nullRow fVal fPred rest]

private theorem bnMapSelect_outputNames (fVal fPred : Expr → Expr) :
    ∀ q : Select, (bnMapSelect fVal fPred q).outputNames = q.outputNames
  | .mk .. => by simp [bnMapSelect, Select.outputNames, bnMapItems_names]
  | .unionAll .. => by simp [bnMapSelect, Select.outputNames]

section BnMapSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem evalExpr_bnMapExpr {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (bnMapExpr fVal fPred e) = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => by simp only [bnMapExpr, hfVal]
  | .cmp op a b => by
    simp only [bnMapExpr, hfVal, evalExpr,
      evalExpr_bnMapExpr hfVal hfPred S grp a, evalExpr_bnMapExpr hfVal hfPred S grp b]
  | .arith op a b => by
    simp only [bnMapExpr, hfVal, evalExpr,
      evalExpr_bnMapExpr hfVal hfPred S grp a, evalExpr_bnMapExpr hfVal hfPred S grp b]
  | .and a b => by
    simp only [bnMapExpr, hfVal, evalExpr,
      evalExpr_bnMapExpr hfVal hfPred S grp a, evalExpr_bnMapExpr hfVal hfPred S grp b]
  | .or a b => by
    simp only [bnMapExpr, hfVal, evalExpr,
      evalExpr_bnMapExpr hfVal hfPred S grp a, evalExpr_bnMapExpr hfVal hfPred S grp b]
  | .not a => by
    simp only [bnMapExpr, hfVal, evalExpr, evalExpr_bnMapExpr hfVal hfPred S grp a]
  | .isNull a => by
    simp only [bnMapExpr, hfVal, evalExpr, evalExpr_bnMapExpr hfVal hfPred S grp a]
  | .isNotNull a => by
    simp only [bnMapExpr, hfVal, evalExpr, evalExpr_bnMapExpr hfVal hfPred S grp a]
  | .caseWhen arms d => by
    simp only [bnMapExpr, hfVal, evalExpr, evalExpr_bnMapExpr hfVal hfPred S grp d]
    exact caseCell_bnMapArms hfVal hfPred S grp arms (evalExpr db S grp d)
  | .size a => by
    simp only [bnMapExpr, hfVal, evalExpr, evalExpr_bnMapExpr hfVal hfPred S grp a]
  | .abs a => by
    simp only [bnMapExpr, hfVal, evalExpr, evalExpr_bnMapExpr hfVal hfPred S grp a]
  | .strPred op a b => by
    simp only [bnMapExpr, hfVal, evalExpr,
      evalExpr_bnMapExpr hfVal hfPred S grp a, evalExpr_bnMapExpr hfVal hfPred S grp b]
  | .fn name xs => by
    simp only [bnMapExpr, hfVal, evalExpr, evalValues_bnMapExprs hfVal hfPred S grp xs]
  | .agg fn a => by
    simp only [bnMapExpr, hfVal, evalExpr]
    congr 1
    apply List.map_congr_left; intro lv _
    exact evalExpr_bnMapExpr hfVal hfPred (S.dropLast ++ [lv]) [] a
  | .exists q => by
    simp only [bnMapExpr, hfVal, evalExpr, evalSelect_bnMapSelect hfVal hfPred S q]
  | .sub q => by
    simp only [bnMapExpr, hfVal, evalExpr, evalSelect_bnMapSelect hfVal hfPred S q]
  | .array xs => by
    simp only [bnMapExpr, hfVal, evalExpr, evalValues_bnMapExprs hfVal hfPred S grp xs]

private theorem caseCell_bnMapArms {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) (grp : List (Level α)) :
    ∀ (arms : List (Expr × Expr)) (d : Option α),
      caseCell (evalArms db S grp (bnMapArms fVal fPred arms)) d = caseCell (evalArms db S grp arms) d
  | [], _ => rfl
  | (c, v) :: rest, d => by
    simp only [bnMapArms, evalArms, caseCell,
      hfPred S grp (bnMapExpr fVal fPred c),
      evalExpr_bnMapExpr hfVal hfPred S grp c,
      evalExpr_bnMapExpr hfVal hfPred S grp v,
      caseCell_bnMapArms hfVal hfPred S grp rest d]

private theorem evalValues_bnMapExprs {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (bnMapExprs fVal fPred xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [bnMapExprs, evalValues,
      evalExpr_bnMapExpr hfVal hfPred S grp e,
      evalValues_bnMapExprs hfVal hfPred S grp rest]

private theorem holdsAll_bnMapPreds {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (bnMapPreds fVal fPred fs) = holdsAll db S fs
  | [] => rfl
  | e :: rest => by
    simp only [bnMapPreds, holdsAll,
      hfPred S [] (bnMapExpr fVal fPred e),
      evalExpr_bnMapExpr hfVal hfPred S [] e,
      holdsAll_bnMapPreds hfVal hfPred S rest]

private theorem evalValueLists_bnMapExprLists {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr),
      evalValueLists db S grp (bnMapExprLists fVal fPred xss) = evalValueLists db S grp xss
  | [] => rfl
  | xs :: rest => by
    simp only [bnMapExprLists, evalValueLists,
      evalValues_bnMapExprs hfVal hfPred S grp xs,
      evalValueLists_bnMapExprLists hfVal hfPred S grp rest]

private theorem evalNamedExprs_bnMapNamedExprs {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S grp (bnMapNamedExprs fVal fPred xs) = evalNamedExprs db S grp xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [bnMapNamedExprs, evalNamedExprs,
      evalExpr_bnMapExpr hfVal hfPred S grp e,
      evalNamedExprs_bnMapNamedExprs hfVal hfPred S grp rest]

private theorem evalKeyFilters_bnMapKeyFilters {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) (grp : List (Level α)) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S grp (bnMapKeyFilters fVal fPred kf) = evalKeyFilters db S grp kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [bnMapKeyFilters, evalKeyFilters,
      evalExpr_bnMapExpr hfVal hfPred S grp e,
      evalKeyFilters_bnMapKeyFilters hfVal hfPred S grp rest]

private theorem evalItems_bnMapItems {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) (grp : List (Level α)) :
    ∀ its : List (Expr × String),
      evalItems db S grp (bnMapItems fVal fPred its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [bnMapItems, evalItems,
      evalExpr_bnMapExpr hfVal hfPred S grp e,
      evalItems_bnMapItems hfVal hfPred S grp rest]

private theorem evalItem_bnMapItem {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur (bnMapItem fVal fPred it) = evalItem db S cur it
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp only [bnMapItem, evalItem, evalSelect_bnMapSelect hfVal hfPred S q]
  | .lateral q => by simp only [bnMapItem, evalItem, evalSelect_bnMapSelect hfVal hfPred (S ++ [cur]) q]
  | .unnest e => by simp only [bnMapItem, evalItem, evalExpr_bnMapExpr hfVal hfPred (S ++ [cur]) [] e]
  | .reach _ _ _ _ _ sk => by
    simp only [bnMapItem, evalItem, evalValues_bnMapExprs hfVal hfPred (S ++ [cur]) [] sk]
  | .minDepthReach _ _ _ _ _ sk => by
    simp only [bnMapItem, evalItem, evalValues_bnMapExprs hfVal hfPred (S ++ [cur]) [] sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp only [bnMapItem, evalItem,
      evalValues_bnMapExprs hfVal hfPred (S ++ [cur]) [] sk,
      evalNamedExprs_bnMapNamedExprs hfVal hfPred (S ++ [cur]) [] sc,
      evalValueLists_bnMapExprLists hfVal hfPred (S ++ [cur]) [] prior,
      evalKeyFilters_bnMapKeyFilters hfVal hfPred (S ++ [cur]) [] kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp only [bnMapItem, evalItem,
      evalSelect_bnMapSelect hfVal hfPred S seed,
      evalKeyFilters_bnMapKeyFilters hfVal hfPred S [] kf]

private theorem crossItems_bnMapItemList {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (bnMapItemList fVal fPred is) acc = crossItems db S is acc
  | [], _ => rfl
  | i :: rest, acc => by
    simp only [bnMapItemList, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (bnMapItem fVal fPred i)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_bnMapItem hfVal hfPred S lv i]
    rw [hstep]
    exact crossItems_bnMapItemList hfVal hfPred S rest _

private theorem evalFroms_bnMapFroms {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (bnMapFroms fVal fPred fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [bnMapFroms, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (bnMapItem fVal fPred i)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_bnMapItem hfVal hfPred S lv i]
    rw [hstep]
    exact evalFroms_bnMapFroms hfVal hfPred S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [bnMapFroms, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S (bnMapItemList fVal fPred is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (fPred (bnMapExpr fVal fPred on)))
          if ms.isEmpty then [lv ++ (bnMapItemList fVal fPred is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_bnMapItemList hfVal hfPred S is [lv], bnMapItemList_map_nullRow]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (fPred (bnMapExpr fVal fPred on)))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => by
          rw [hfPred, evalExpr_bnMapExpr hfVal hfPred]
      rw [hfilt]
    rw [hstep]
    exact evalFroms_bnMapFroms hfVal hfPred S rest _

private theorem evalSelect_bnMapSelect {db : Tables α} {fVal fPred : Expr → Expr}
    (hfVal : ∀ S grp e, evalExpr db S grp (fVal e) = evalExpr db S grp e)
    (hfPred : ∀ S grp e, isTrue (evalExpr db S grp (fPred e)) = isTrue (evalExpr db S grp e))
    (S : Stack α) :
    ∀ q : Select, evalSelect db S (bnMapSelect fVal fPred q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    rw [bnMapSelect]
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_bnMapFroms hfVal hfPred S froms [[]]]
      exact List.filter_congr fun cur _ => holdsAll_bnMapPreds hfVal hfPred (S ++ [cur]) filter
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [bnMapOptExprs, bnMapExprs]
          have hkeys : (fun cur => evalKeys db (S ++ [cur])
                (bnMapExpr fVal fPred k :: bnMapExprs fVal fPred ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact evalValues_bnMapExprs hfVal hfPred (S ++ [cur]) [] (k :: ks')
          rw [hkeys]
    · intro pr
      exact evalItems_bnMapItems hfVal hfPred (S ++ [pr.1]) pr.2 items
  | .unionAll names a b => by
    simp only [bnMapSelect, evalSelect,
      evalSelect_bnMapSelect hfVal hfPred S a, evalSelect_bnMapSelect hfVal hfPred S b]
end

end BnMapSound

/-! ## Pass 1: 3-Valued Boolean Algebra Simplification (`expr.bool-simplify`) -/

/-- Local 3VL `AND` simplification: annihilation, identity, idempotence, and absorption. -/
private def bnSimpAnd (a b : Expr) : Expr :=
  match a, b with
  | .lit (.bool false), _ => .lit (.bool false)
  | _, .lit (.bool false) => .lit (.bool false)
  | .lit (.bool true), e => if e.isBoolValued then e else .and (.lit (.bool true)) e
  | e, .lit (.bool true) => if e.isBoolValued then e else .and e (.lit (.bool true))
  | _, _ =>
    if exprSynEq a b && a.isBoolValued then a
    else match b with
      | .or x y =>
        if (exprSynEq a x || exprSynEq a y) && a.isBoolValued then a
        else match a with
          | .or u v => if (exprSynEq b u || exprSynEq b v) && b.isBoolValued then b else .and a b
          | _ => .and a b
      | _ => match a with
        | .or u v => if (exprSynEq b u || exprSynEq b v) && b.isBoolValued then b else .and a b
        | _ => .and a b

/-- Local 3VL `OR` simplification: annihilation, identity, idempotence, and absorption. -/
private def bnSimpOr (a b : Expr) : Expr :=
  match a, b with
  | .lit (.bool true), _ => .lit (.bool true)
  | _, .lit (.bool true) => .lit (.bool true)
  | .lit (.bool false), e => if e.isBoolValued then e else .or (.lit (.bool false)) e
  | e, .lit (.bool false) => if e.isBoolValued then e else .or e (.lit (.bool false))
  | _, _ =>
    if exprSynEq a b && a.isBoolValued then a
    else match b with
      | .and x y =>
        if (exprSynEq a x || exprSynEq a y) && a.isBoolValued then a
        else match a with
          | .and u v => if (exprSynEq b u || exprSynEq b v) && b.isBoolValued then b else .or a b
          | _ => .or a b
      | _ => match a with
        | .and u v => if (exprSynEq b u || exprSynEq b v) && b.isBoolValued then b else .or a b
        | _ => .or a b

/-- Push `NOT` inward via 3VL double negation and De Morgan's laws. -/
private def bnPushNot : Expr → Expr
  | .lit (.bool b) => .lit (.bool (!b))
  | .lit .null => .lit .null
  | .not p => if p.isBoolValued then p else .not (.not p)
  | .and a b => bnSimpOr (bnPushNot a) (bnPushNot b)
  | .or a b => bnSimpAnd (bnPushNot a) (bnPushNot b)
  | e => .not e

/-- Local value-position boolean algebra step. -/
private def bnBoolValStep : Expr → Expr
  | .and a b => bnSimpAnd a b
  | .or a b => bnSimpOr a b
  | .not a => bnPushNot a
  | e => e

/-- Non-recursive predicate-position `AND` helper (no `isBoolValued` required). -/
private def bnBoolPredAnd (a b : Expr) : Expr :=
  if exprSynEq a (.lit (.bool true)) then b
  else if exprSynEq b (.lit (.bool true)) then a
  else if exprSynEq a b then a
  else match b with
    | .or x y =>
      if exprSynEq a x || exprSynEq a y then a
      else match a with
        | .or u v => if exprSynEq b u || exprSynEq b v then b else .and a b
        | _ => .and a b
    | _ => match a with
      | .or u v => if exprSynEq b u || exprSynEq b v then b else .and a b
      | _ => .and a b

/-- Non-recursive predicate-position `OR` helper (no `isBoolValued` required). -/
private def bnBoolPredOr (a b : Expr) : Expr :=
  if exprSynEq a (.lit (.bool false)) then b
  else if exprSynEq b (.lit (.bool false)) then a
  else if exprSynEq a b then a
  else match b with
    | .and x y =>
      if exprSynEq a x || exprSynEq a y then a
      else match a with
        | .and u v => if exprSynEq b u || exprSynEq b v then b else .or a b
        | _ => .or a b
    | _ => match a with
      | .and u v => if exprSynEq b u || exprSynEq b v then b else .or a b
      | _ => .or a b

/-- Local predicate-position boolean algebra step (does not require `isBoolValued`). -/
private def bnBoolPredStep : Expr → Expr
  | .not (.not p) => p
  | .and a b => bnBoolPredAnd a b
  | .or a b => bnBoolPredOr a b
  | e => e

/-- `expr.bool-simplify`: full 3-valued boolean algebra simplification on `Query`. -/
def boolAlgebraSimplify (q : Query) : Query :=
  bnMapSelect bnBoolValStep bnBoolPredStep q

theorem boolAlgebraSimplify_outputNames (q : Query) :
    (boolAlgebraSimplify q).outputNames = q.outputNames :=
  bnMapSelect_outputNames bnBoolValStep bnBoolPredStep q

section BoolSimplifySound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalExpr_bnSimpAnd_fallback (db : Tables α) (S : Stack α) (grp : List (Level α))
    (a b : Expr) :
    evalExpr db S grp
      (if exprSynEq a b && a.isBoolValued then a
       else match b with
         | .or x y =>
           if (exprSynEq a x || exprSynEq a y) && a.isBoolValued then a
           else match a with
             | .or u v => if (exprSynEq b u || exprSynEq b v) && b.isBoolValued then b else .and a b
             | _ => .and a b
         | _ => match a with
           | .or u v => if (exprSynEq b u || exprSynEq b v) && b.isBoolValued then b else .and a b
           | _ => .and a b) =
    evalExpr db S grp (.and a b) := by
  have hleftAbsorb : ∀ (u v : Expr),
      evalExpr db S grp
        (if (exprSynEq b u || exprSynEq b v) && b.isBoolValued then b else .and (.or u v) b) =
      evalExpr db S grp (.and (.or u v) b) := by
    intro u v
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h.1 with hu | hv
      · rw [exprSynEq_eq b u hu]
        simp only [evalExpr, andCell, orCell, bnTruthOf_boolCell, bnAnd3_comm, bnAnd3_or3_absorb]
        exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp u (by rw [← exprSynEq_eq b u hu]; exact h.2))).symm
      · rw [exprSynEq_eq b v hv]
        simp only [evalExpr, andCell, orCell, bnTruthOf_boolCell]
        rw [bnAnd3_comm, bnOr3_comm, bnAnd3_or3_absorb]
        exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp v (by rw [← exprSynEq_eq b v hv]; exact h.2))).symm
    · rfl
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rw [exprSynEq_eq a b h.1]
    simp only [evalExpr, andCell, bnAnd3_idem]
    exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp b (by rw [← exprSynEq_eq a b h.1]; exact h.2))).symm
  · cases b with
    | or x y =>
      dsimp only
      split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h.1 with hx | hy
        · rw [exprSynEq_eq a x hx]
          simp only [evalExpr, andCell, orCell, bnTruthOf_boolCell, bnAnd3_or3_absorb]
          exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp x (by rw [← exprSynEq_eq a x hx]; exact h.2))).symm
        · rw [exprSynEq_eq a y hy]
          simp only [evalExpr, andCell, orCell, bnTruthOf_boolCell]
          rw [bnOr3_comm, bnAnd3_or3_absorb]
          exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp y (by rw [← exprSynEq_eq a y hy]; exact h.2))).symm
      · cases a with
        | or u v => exact hleftAbsorb u v
        | _ => rfl
    | _ =>
      cases a with
      | or u v => exact hleftAbsorb u v
      | _ => rfl

private theorem evalExpr_bnSimpAnd (db : Tables α) (S : Stack α) (grp : List (Level α)) (a b : Expr) :
    evalExpr db S grp (bnSimpAnd a b) = evalExpr db S grp (.and a b) := by
  unfold bnSimpAnd
  split
  · simp [evalExpr, Scalar.ofLit_bool, andCell, boolCell, truthOf, Scalar.truth_ofBool, bnAnd3_false_left]
  · simp [evalExpr, Scalar.ofLit_bool, andCell, boolCell, truthOf, Scalar.truth_ofBool, bnAnd3_false_right]
  · split
    · rename_i hb
      simp only [evalExpr, Scalar.ofLit_bool, andCell, bnTruthOf_ofBool, bnAnd3_true_left]
      exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp b hb)).symm
    · rfl
  · split
    · rename_i hb
      simp only [evalExpr, Scalar.ofLit_bool, andCell, bnTruthOf_ofBool, bnAnd3_true_right]
      exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp a hb)).symm
    · rfl
  · exact evalExpr_bnSimpAnd_fallback db S grp a b

private theorem evalExpr_bnSimpOr_fallback (db : Tables α) (S : Stack α) (grp : List (Level α))
    (a b : Expr) :
    evalExpr db S grp
      (if exprSynEq a b && a.isBoolValued then a
       else match b with
         | .and x y =>
           if (exprSynEq a x || exprSynEq a y) && a.isBoolValued then a
           else match a with
             | .and u v => if (exprSynEq b u || exprSynEq b v) && b.isBoolValued then b else .or a b
             | _ => .or a b
         | _ => match a with
           | .and u v => if (exprSynEq b u || exprSynEq b v) && b.isBoolValued then b else .or a b
           | _ => .or a b) =
    evalExpr db S grp (.or a b) := by
  have hleftAbsorb : ∀ (u v : Expr),
      evalExpr db S grp
        (if (exprSynEq b u || exprSynEq b v) && b.isBoolValued then b else .or (.and u v) b) =
      evalExpr db S grp (.or (.and u v) b) := by
    intro u v
    split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h.1 with hu | hv
      · rw [exprSynEq_eq b u hu]
        simp only [evalExpr, orCell, andCell, bnTruthOf_boolCell, bnOr3_comm, bnOr3_and3_absorb]
        exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp u (by rw [← exprSynEq_eq b u hu]; exact h.2))).symm
      · rw [exprSynEq_eq b v hv]
        simp only [evalExpr, orCell, andCell, bnTruthOf_boolCell]
        rw [bnOr3_comm, bnAnd3_comm, bnOr3_and3_absorb]
        exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp v (by rw [← exprSynEq_eq b v hv]; exact h.2))).symm
    · rfl
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    rw [exprSynEq_eq a b h.1]
    simp only [evalExpr, orCell, bnOr3_idem]
    exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp b (by rw [← exprSynEq_eq a b h.1]; exact h.2))).symm
  · cases b with
    | and x y =>
      dsimp only
      split
      · rename_i h
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h
        rcases h.1 with hx | hy
        · rw [exprSynEq_eq a x hx]
          simp only [evalExpr, orCell, andCell, bnTruthOf_boolCell, bnOr3_and3_absorb]
          exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp x (by rw [← exprSynEq_eq a x hx]; exact h.2))).symm
        · rw [exprSynEq_eq a y hy]
          simp only [evalExpr, orCell, andCell, bnTruthOf_boolCell]
          rw [bnAnd3_comm, bnOr3_and3_absorb]
          exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp y (by rw [← exprSynEq_eq a y hy]; exact h.2))).symm
      · cases a with
        | and u v => exact hleftAbsorb u v
        | _ => rfl
    | _ =>
      cases a with
      | and u v => exact hleftAbsorb u v
      | _ => rfl

private theorem evalExpr_bnSimpOr (db : Tables α) (S : Stack α) (grp : List (Level α)) (a b : Expr) :
    evalExpr db S grp (bnSimpOr a b) = evalExpr db S grp (.or a b) := by
  unfold bnSimpOr
  split
  · simp [evalExpr, Scalar.ofLit_bool, orCell, boolCell, truthOf, Scalar.truth_ofBool, bnOr3_true_left]
  · simp [evalExpr, Scalar.ofLit_bool, orCell, boolCell, truthOf, Scalar.truth_ofBool, bnOr3_true_right]
  · split
    · rename_i hb
      simp only [evalExpr, Scalar.ofLit_bool, orCell, bnTruthOf_ofBool, bnOr3_false_left]
      exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp b hb)).symm
    · rfl
  · split
    · rename_i hb
      simp only [evalExpr, Scalar.ofLit_bool, orCell, bnTruthOf_ofBool, bnOr3_false_right]
      exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp a hb)).symm
    · rfl
  · exact evalExpr_bnSimpOr_fallback db S grp a b

private theorem evalExpr_bnPushNot (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (bnPushNot e) = evalExpr db S grp (.not e)
  | .lit (.bool b) => by
    simp [bnPushNot, evalExpr, Scalar.ofLit_bool, notCell, boolCell, truthOf, Scalar.truth_ofBool, not3]
  | .lit .null => by
    simp [bnPushNot, evalExpr, Scalar.ofLit_null, notCell, boolCell, truthOf, not3]
  | .not p => by
    simp only [bnPushNot]
    split
    · rename_i hb
      simp only [evalExpr, notCell, bnTruthOf_boolCell, bnNot3_not3]
      exact (bnBoolCell_truthOf_of_isBool (evalExpr_isBoolValued db S grp p hb)).symm
    · rfl
  | .and a b => by
    simp only [bnPushNot, evalExpr_bnSimpOr, evalExpr,
      evalExpr_bnPushNot db S grp a, evalExpr_bnPushNot db S grp b]
    simp only [evalExpr, orCell, notCell, andCell, bnTruthOf_boolCell, bnNot3_and3]
  | .or a b => by
    simp only [bnPushNot, evalExpr_bnSimpAnd, evalExpr,
      evalExpr_bnPushNot db S grp a, evalExpr_bnPushNot db S grp b]
    simp only [evalExpr, andCell, notCell, orCell, bnTruthOf_boolCell, bnNot3_or3]
  | .lit (.int _) | .lit (.float _) | .lit (.string _)
  | .col .. | .cmp .. | .arith .. | .isNull _ | .isNotNull _
  | .caseWhen .. | .size _ | .abs _ | .strPred .. | .fn .. | .countStar | .agg ..
  | .exists _ | .sub _ | .array _ => rfl

private theorem evalExpr_bnBoolValStep (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (bnBoolValStep e) = evalExpr db S grp e
  | .and a b => evalExpr_bnSimpAnd db S grp a b
  | .or a b => evalExpr_bnSimpOr db S grp a b
  | .not a => evalExpr_bnPushNot db S grp a
  | .col .. | .lit _ | .cmp .. | .arith .. | .isNull _ | .isNotNull _
  | .caseWhen .. | .size _ | .abs _ | .strPred .. | .fn .. | .countStar | .agg ..
  | .exists _ | .sub _ | .array _ => rfl

private theorem isTrue_bnBoolPredAnd (db : Tables α) (S : Stack α) (grp : List (Level α))
    (a b : Expr) :
    isTrue (evalExpr db S grp (bnBoolPredAnd a b)) = isTrue (evalExpr db S grp (.and a b)) := by
  have hleft : ∀ (u v : Expr),
      isTrue (evalExpr db S grp (if exprSynEq b u || exprSynEq b v then b else .and (.or u v) b)) =
      isTrue (evalExpr db S grp (.and (.or u v) b)) := by
    intro u v
    split
    · rename_i h
      rcases Bool.or_eq_true_iff.mp h with hu | hv
      · rw [exprSynEq_eq b u hu]
        simp only [evalExpr, andCell, orCell, bnTruthOf_boolCell, bnAnd3_comm, bnAnd3_or3_absorb,
          bnIsTrue_boolCell_truthOf]
      · rw [exprSynEq_eq b v hv]
        simp only [evalExpr, andCell, orCell, bnTruthOf_boolCell]
        rw [bnAnd3_comm, bnOr3_comm, bnAnd3_or3_absorb, bnIsTrue_boolCell_truthOf]
    · rfl
  unfold bnBoolPredAnd
  split
  · rename_i ha
    rw [exprSynEq_eq a _ ha]
    simp only [evalExpr, Scalar.ofLit_bool, andCell, bnTruthOf_ofBool, bnAnd3_true_left,
      bnIsTrue_boolCell_truthOf]
  · split
    · rename_i hb
      rw [exprSynEq_eq b _ hb]
      simp only [evalExpr, Scalar.ofLit_bool, andCell, bnTruthOf_ofBool, bnAnd3_true_right,
        bnIsTrue_boolCell_truthOf]
    · split
      · rename_i hab
        rw [exprSynEq_eq a b hab]
        simp only [evalExpr, andCell, bnAnd3_idem, bnIsTrue_boolCell_truthOf]
      · cases b with
        | or x y =>
          dsimp only
          split
          · rename_i h
            rcases Bool.or_eq_true_iff.mp h with hx | hy
            · rw [exprSynEq_eq a x hx]
              simp only [evalExpr, andCell, orCell, bnTruthOf_boolCell, bnAnd3_or3_absorb,
                bnIsTrue_boolCell_truthOf]
            · rw [exprSynEq_eq a y hy]
              simp only [evalExpr, andCell, orCell, bnTruthOf_boolCell]
              rw [bnOr3_comm, bnAnd3_or3_absorb, bnIsTrue_boolCell_truthOf]
          · cases a with
            | or u v => exact hleft u v
            | _ => rfl
        | _ =>
          cases a with
          | or u v => exact hleft u v
          | _ => rfl

private theorem isTrue_bnBoolPredOr (db : Tables α) (S : Stack α) (grp : List (Level α))
    (a b : Expr) :
    isTrue (evalExpr db S grp (bnBoolPredOr a b)) = isTrue (evalExpr db S grp (.or a b)) := by
  have hleft : ∀ (u v : Expr),
      isTrue (evalExpr db S grp (if exprSynEq b u || exprSynEq b v then b else .or (.and u v) b)) =
      isTrue (evalExpr db S grp (.or (.and u v) b)) := by
    intro u v
    split
    · rename_i h
      rcases Bool.or_eq_true_iff.mp h with hu | hv
      · rw [exprSynEq_eq b u hu]
        simp only [evalExpr, orCell, andCell, bnTruthOf_boolCell, bnOr3_comm, bnOr3_and3_absorb,
          bnIsTrue_boolCell_truthOf]
      · rw [exprSynEq_eq b v hv]
        simp only [evalExpr, orCell, andCell, bnTruthOf_boolCell]
        rw [bnOr3_comm, bnAnd3_comm, bnOr3_and3_absorb, bnIsTrue_boolCell_truthOf]
    · rfl
  unfold bnBoolPredOr
  split
  · rename_i ha
    rw [exprSynEq_eq a _ ha]
    simp only [evalExpr, Scalar.ofLit_bool, orCell, bnTruthOf_ofBool, bnOr3_false_left,
      bnIsTrue_boolCell_truthOf]
  · split
    · rename_i hb
      rw [exprSynEq_eq b _ hb]
      simp only [evalExpr, Scalar.ofLit_bool, orCell, bnTruthOf_ofBool, bnOr3_false_right,
        bnIsTrue_boolCell_truthOf]
    · split
      · rename_i hab
        rw [exprSynEq_eq a b hab]
        simp only [evalExpr, orCell, bnOr3_idem, bnIsTrue_boolCell_truthOf]
      · cases b with
        | and x y =>
          dsimp only
          split
          · rename_i h
            rcases Bool.or_eq_true_iff.mp h with hx | hy
            · rw [exprSynEq_eq a x hx]
              simp only [evalExpr, orCell, andCell, bnTruthOf_boolCell, bnOr3_and3_absorb,
                bnIsTrue_boolCell_truthOf]
            · rw [exprSynEq_eq a y hy]
              simp only [evalExpr, orCell, andCell, bnTruthOf_boolCell]
              rw [bnAnd3_comm, bnOr3_and3_absorb, bnIsTrue_boolCell_truthOf]
          · cases a with
            | and u v => exact hleft u v
            | _ => rfl
        | _ =>
          cases a with
          | and u v => exact hleft u v
          | _ => rfl

private theorem isTrue_bnBoolPredStep (db : Tables α) (S : Stack α) (grp : List (Level α))
    (e : Expr) :
    isTrue (evalExpr db S grp (bnBoolPredStep e)) = isTrue (evalExpr db S grp e) := by
  cases e with
  | not a =>
    cases a with
    | not p =>
      simp only [bnBoolPredStep, evalExpr, notCell, bnTruthOf_boolCell, bnNot3_not3,
        bnIsTrue_boolCell_truthOf]
    | _ => rfl
  | and a b => exact isTrue_bnBoolPredAnd db S grp a b
  | or a b => exact isTrue_bnBoolPredOr db S grp a b
  | _ => rfl

/-- **`boolAlgebraSimplify_sound`**: 3-valued boolean algebra simplification is
unconditionally sound on every database and every `Scalar` instance. -/
theorem boolAlgebraSimplify_sound (db : Tables α) (q : Query) :
    evalQuery db (boolAlgebraSimplify q) = evalQuery db q :=
  evalSelect_bnMapSelect (evalExpr_bnBoolValStep db) (isTrue_bnBoolPredStep db) [] q

end BoolSimplifySound

/-! ## Pass 2: Schema-Aware Null Propagation (`expr.null-simplify`) -/

/-- Semantics of `COALESCE` and `NULLIF` in `Scalar.evalFn`. -/
structure NullFnLaws (α : Type) [Scalar α] : Prop where
  coalesce : ∀ xs : List (Option α), Scalar.evalFn "coalesce" xs = xs.findSome? id
  cypherCoalesce : ∀ xs : List (Option α), Scalar.evalFn "cypher_coalesce" xs = xs.findSome? id
  nullif_null : ∀ x : Option α, Scalar.evalFn "nullif" [x, none] = x

mutual
/-- Conservative check that `e` evaluates to `some _` given inner `NOT NULL` table positions `tbls`
at query level `lvl`. -/
private def bnIsNonNull (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) : Expr → Bool
  | .col l p c => l == lvl && isInnerNotNullCol m tbls p c
  | .fn name args =>
    (name == "coalesce" || name == "cypher_coalesce") && bnAnyNonNull m tbls lvl args
  | e => e.isAlwaysNonNull

private def bnAnyNonNull (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) : List Expr → Bool
  | [] => false
  | e :: rest => bnIsNonNull m tbls lvl e || bnAnyNonNull m tbls lvl rest
end

/-- Drop `.lit .null` arguments and truncate after the first guaranteed non-null argument. -/
private def bnCoalesceArgs (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    List Expr → List Expr
  | [] => []
  | .lit .null :: rest => bnCoalesceArgs m tbls lvl rest
  | e :: rest =>
    if bnIsNonNull m tbls lvl e then [e]
    else e :: bnCoalesceArgs m tbls lvl rest

/-- Fold `CASE WHEN` arms after null simplification (so `CASE WHEN x IS NOT NULL THEN x ELSE y END`
collapses to `x` when `x` is known non-null). -/
private def bnNullFoldCase : List (Expr × Expr) → Expr → Expr
  | [], d => d
  | (.lit (.bool true), v) :: _, _ => v
  | (.lit (.bool false), _) :: rest, d => bnNullFoldCase rest d
  | (.lit .null, _) :: rest, d => bnNullFoldCase rest d
  | (c, v) :: rest, d =>
    match bnNullFoldCase rest d with
    | .caseWhen rest' d' => .caseWhen ((c, v) :: rest') d'
    | d' => .caseWhen [(c, v)] d'

mutual
/-- Bottom-up null simplification over `Expr` at query level `lvl` (subqueries handled by
`transformBottomUp`). -/
private def bnNullSimpExpr (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) : Expr → Expr
  | .isNull a =>
    let a' := bnNullSimpExpr m tbls lvl a
    match a' with
    | .lit .null => .lit (.bool true)
    | _ => if bnIsNonNull m tbls lvl a' then .lit (.bool false) else .isNull a'
  | .isNotNull a =>
    let a' := bnNullSimpExpr m tbls lvl a
    match a' with
    | .lit .null => .lit (.bool false)
    | _ => if bnIsNonNull m tbls lvl a' then .lit (.bool true) else .isNotNull a'
  | .fn name args =>
    let args' := bnNullSimpExprs m tbls lvl args
    if name == "coalesce" || name == "cypher_coalesce" then
      match bnCoalesceArgs m tbls lvl args' with
      | [] => .lit .null
      | [x] => x
      | xs => .fn name xs
    else if name == "nullif" then
      match args' with
      | [x, .lit .null] => x
      | _ => .fn name args'
    else .fn name args'
  | .caseWhen arms d =>
    bnNullFoldCase (bnNullSimpArms m tbls lvl arms) (bnNullSimpExpr m tbls lvl d)
  | .cmp op a b => .cmp op (bnNullSimpExpr m tbls lvl a) (bnNullSimpExpr m tbls lvl b)
  | .arith op a b => .arith op (bnNullSimpExpr m tbls lvl a) (bnNullSimpExpr m tbls lvl b)
  | .and a b => .and (bnNullSimpExpr m tbls lvl a) (bnNullSimpExpr m tbls lvl b)
  | .or a b => .or (bnNullSimpExpr m tbls lvl a) (bnNullSimpExpr m tbls lvl b)
  | .not a => .not (bnNullSimpExpr m tbls lvl a)
  | .size a => .size (bnNullSimpExpr m tbls lvl a)
  | .abs a => .abs (bnNullSimpExpr m tbls lvl a)
  | .strPred op a b => .strPred op (bnNullSimpExpr m tbls lvl a) (bnNullSimpExpr m tbls lvl b)
  | .array xs => .array (bnNullSimpExprs m tbls lvl xs)
  | e@(.col ..) | e@(.lit _) | e@.countStar | e@(.agg ..) | e@(.exists _) | e@(.sub _) => e

private def bnNullSimpExprs (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    List Expr → List Expr
  | [] => []
  | e :: rest => bnNullSimpExpr m tbls lvl e :: bnNullSimpExprs m tbls lvl rest

private def bnNullSimpArms (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (bnNullSimpExpr m tbls lvl c, bnNullSimpExpr m tbls lvl v) :: bnNullSimpArms m tbls lvl rest
end

private def bnNullSimplifySelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let tbls := innerTablePositions froms 0
    let filter' := filter.map (bnNullSimpExpr m tbls lvl)
    let items' := match grp with
      | none => items.map fun (e, n) => (bnNullSimpExpr m tbls lvl e, n)
      | some _ => items.map fun (e, n) => (bnNullSimpExpr m [] lvl e, n)
    .mk d items' froms filter' grp ord off lim
  | q@(.unionAll ..) => q

/-- `expr.null-simplify`: schema-aware non-null propagation (`IS [NOT] NULL`, `COALESCE`,
`NULLIF`, and `CASE WHEN` folding). -/
def nullSimplify (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (bnNullSimplifySelect m) 0

private theorem bnNullSimplifySelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (bnNullSimplifySelect m lvl q).outputNames = q.outputNames
  | .mk _ items _ _ grp _ _ _ => by
    cases grp <;> simp [bnNullSimplifySelect, Select.outputNames, List.map_map, Function.comp_def]
  | .unionAll .. => rfl

theorem nullSimplify_outputNames (m : Mapping) (q : Query) :
    (nullSimplify m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (bnNullSimplifySelect_outputNames m) 0 q

section NullSimplifySound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem bnEvalFroms_innerTablePositions (db : Tables α) (S : Stack α) :
    ∀ (froms : List From) (pos : Nat) (known : List (Nat × String)) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = pos ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv[p]? = some r) →
      ∀ lv ∈ evalFroms db S froms acc,
        ∀ p t, (p, t) ∈ known ++ innerTablePositions froms pos → ∃ r ∈ db t, lv[p]? = some r
  | [], _, _, _, hacc, lv, hlv => by
    intro p t hmem
    simp only [evalFroms] at hlv
    simp only [innerTablePositions, List.append_nil] at hmem
    exact (hacc lv hlv).2 p t hmem
  | .item it :: rest, pos, known, acc, hacc, lv, hlv => by
    have hpreserve : ∀ lv' ∈ acc.flatMap (fun lv => (evalItem db S lv it).map (fun r => lv ++ [r])),
        lv'.length = pos + 1 ∧
        ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv'[p]? = some r := by
      intro lv' hlv'
      obtain ⟨lv0, hlv0, hmap⟩ := List.mem_flatMap.mp hlv'
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap
      have ⟨hlen, hk⟩ := hacc lv0 hlv0
      refine ⟨by simp [hlen], fun p t hpt => ?_⟩
      obtain ⟨r0, hr0, hget⟩ := hk p t hpt
      have hlt : p < lv0.length := by
        cases hlt' : Nat.decLt p lv0.length with
        | isTrue h => exact h
        | isFalse h =>
          rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
          cases hget
      exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
    cases it with
    | table tname =>
      simp only [evalFroms, evalItem, innerTablePositions] at hlv ⊢
      have hnext : ∀ lv' ∈ acc.flatMap (fun lv => (db tname).map (fun r => lv ++ [r])),
          lv'.length = pos + 1 ∧
          ∀ p t, (p, t) ∈ known ++ [(pos, tname)] → ∃ r ∈ db t, lv'[p]? = some r := by
        intro lv' hlv'
        obtain ⟨lv0, hlv0, hmap⟩ := List.mem_flatMap.mp hlv'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmap
        have ⟨hlen, hk⟩ := hacc lv0 hlv0
        refine ⟨by simp [hlen], fun p t hpt => ?_⟩
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hpt
        rcases hpt with hpt | ⟨rfl, rfl⟩
        · obtain ⟨r0, hr0, hget⟩ := hk p t hpt
          have hlt : p < lv0.length := by
            cases hlt' : Nat.decLt p lv0.length with
            | isTrue h => exact h
            | isFalse h =>
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
              cases hget
          exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
        · exact ⟨r, hr, by simp [hlen]⟩
      have hrec := bnEvalFroms_innerTablePositions db S rest (pos + 1) (known ++ [(pos, tname)]) _ hnext lv hlv
      intro p t hmem
      apply hrec p t
      simpa [List.append_assoc] using hmem
    | _ =>
      simp only [evalFroms, innerTablePositions] at hlv ⊢
      exact bnEvalFroms_innerTablePositions db S rest (pos + 1) known _ hpreserve lv hlv
  | .leftJoin items on :: rest, pos, known, acc, hacc, lv, hlv => by
    simp only [evalFroms, innerTablePositions] at hlv ⊢
    have hcross : ∀ (its : List Item) (n : Nat) (a : List (Level α)),
        (∀ e ∈ a, e.length = n ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, e[p]? = some r) →
        ∀ e ∈ crossItems db S its a,
          e.length = n + its.length ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, e[p]? = some r := by
      intro its
      induction its with
      | nil =>
        intro n a ha e he
        simpa [crossItems] using ha e he
      | cons it its' ih =>
        intro n a ha e he
        simp only [crossItems] at he
        have hstep := ih (n + 1) _ (fun e' he' => by
          obtain ⟨e0, he0, hmap⟩ := List.mem_flatMap.mp he'
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap
          have ⟨hlen0, hk0⟩ := ha e0 he0
          refine ⟨by simp [hlen0], fun p t hpt => ?_⟩
          obtain ⟨r0, hr0, hget⟩ := hk0 p t hpt
          have hlt : p < e0.length := by
            cases hlt' : Nat.decLt p e0.length with
            | isTrue h => exact h
            | isFalse h =>
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
              cases hget
          exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩) e he
        exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep.1, hstep.2⟩
    have hnext : ∀ lv' ∈ acc.flatMap (fun lv =>
        let ms := (crossItems db S items [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ items.map fun _ => nullRow] else ms),
        lv'.length = pos + items.length ∧
        ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv'[p]? = some r := by
      intro lv' hlv'
      obtain ⟨lv0, hlv0, hbranch⟩ := List.mem_flatMap.mp hlv'
      have ⟨hlen, hk⟩ := hacc lv0 hlv0
      dsimp only at hbranch
      split at hbranch
      · simp only [List.mem_singleton] at hbranch
        subst hbranch
        refine ⟨by simp [hlen], fun p t hpt => ?_⟩
        obtain ⟨r0, hr0, hget⟩ := hk p t hpt
        have hlt : p < lv0.length := by
          cases hlt' : Nat.decLt p lv0.length with
          | isTrue h => exact h
          | isFalse h =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
            cases hget
        exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
      · have hmem := (List.mem_filter.mp hbranch).1
        exact hcross items pos [lv0] (by intro e he; simp at he; subst he; exact ⟨hlen, hk⟩) lv' hmem
    exact bnEvalFroms_innerTablePositions db S rest (pos + items.length) known _ hnext lv hlv

private theorem bnIsInnerNotNullCol_evalCol {m : Mapping} {db : Tables α}
    (hnn : NotNullDb m db) (S : Stack α) {lv : Level α} {grp : List (Level α)}
    {tbls : List (Nat × String)}
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    {p : Nat} {c : String}
    (hcol : isInnerNotNullCol m tbls p c = true) :
    (evalExpr db (S ++ [lv]) grp (.col S.length p c)).isSome = true := by
  simp only [isInnerNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcol
  obtain ⟨⟨p', tname⟩, hmem, rfl, hnotNull⟩ := hcol
  simp only [isNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnotNull
  obtain ⟨tm, htm, rfl, cm, hcm, rfl, hnull⟩ := hnotNull
  obtain ⟨r, hr, hget⟩ := htbls p' tm.name hmem
  have hsome := hnn tm htm r hr cm hcm hnull
  simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.bind_some, hget]
  exact hsome

mutual
private theorem evalExpr_bnIsNonNull {m : Mapping} {db : Tables α}
    (hnn : NotNullDb m db) (hlaws : NullFnLaws α)
    (S : Stack α) (lv : Level α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ e : Expr, bnIsNonNull m tbls S.length e = true →
      (evalExpr db (S ++ [lv]) grp e).isSome = true
  | .col l p c, h => by
    simp only [bnIsNonNull, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hcol⟩
    exact bnIsInnerNotNullCol_evalCol hnn S htbls hcol
  | .fn name args, h => by
    simp only [bnIsNonNull, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl | rfl, hargs⟩
    · simp only [evalExpr, hlaws.coalesce]
      exact evalValues_bnAnyNonNull hnn hlaws S lv grp tbls htbls args hargs
    · simp only [evalExpr, hlaws.cypherCoalesce]
      exact evalValues_bnAnyNonNull hnn hlaws S lv grp tbls htbls args hargs
  | .lit v, h => evalExpr_isAlwaysNonNull db (S ++ [lv]) grp (.lit v) h
  | .isNull a, h => evalExpr_isAlwaysNonNull db (S ++ [lv]) grp (.isNull a) h
  | .isNotNull a, h => evalExpr_isAlwaysNonNull db (S ++ [lv]) grp (.isNotNull a) h
  | .exists q, h => evalExpr_isAlwaysNonNull db (S ++ [lv]) grp (.exists q) h
  | .countStar, h => evalExpr_isAlwaysNonNull db (S ++ [lv]) grp .countStar h
  | .array xs, h => evalExpr_isAlwaysNonNull db (S ++ [lv]) grp (.array xs) h
  | .cmp .., h | .arith .., h | .and .., h | .or .., h | .not _, h
  | .caseWhen .., h | .size _, h | .abs _, h | .strPred .., h | .agg .., h | .sub _, h => by
    cases h

private theorem evalValues_bnAnyNonNull {m : Mapping} {db : Tables α}
    (hnn : NotNullDb m db) (hlaws : NullFnLaws α)
    (S : Stack α) (lv : Level α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ args : List Expr, bnAnyNonNull m tbls S.length args = true →
      ((evalValues db (S ++ [lv]) grp args).findSome? id).isSome = true
  | [], h => by cases h
  | e :: rest, h => by
    simp only [bnAnyNonNull, Bool.or_eq_true] at h
    simp only [evalValues, List.findSome?_cons, id]
    cases he : evalExpr db (S ++ [lv]) grp e with
    | some _ => rfl
    | none =>
      rcases h with henn | hrest
      · have hs := evalExpr_bnIsNonNull hnn hlaws S lv grp tbls htbls e henn
        rw [he] at hs; cases hs
      · exact evalValues_bnAnyNonNull hnn hlaws S lv grp tbls htbls rest hrest
end

private theorem evalValues_bnCoalesceArgs {m : Mapping} {db : Tables α}
    (hnn : NotNullDb m db) (hlaws : NullFnLaws α)
    (S : Stack α) (lv : Level α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ args : List Expr,
      (evalValues db (S ++ [lv]) grp (bnCoalesceArgs m tbls S.length args)).findSome? id =
        (evalValues db (S ++ [lv]) grp args).findSome? id
  | [] => rfl
  | .lit .null :: rest => by
    simp only [bnCoalesceArgs, evalValues, evalExpr, Scalar.ofLit_null, List.findSome?_cons, id]
    exact evalValues_bnCoalesceArgs hnn hlaws S lv grp tbls htbls rest
  | e :: rest => by
    have hstep :
        (evalValues db (S ++ [lv]) grp
          (if bnIsNonNull m tbls S.length e then [e] else e :: bnCoalesceArgs m tbls S.length rest)).findSome? id =
        (evalValues db (S ++ [lv]) grp (e :: rest)).findSome? id := by
      split
      · rename_i henn
        have hs := evalExpr_bnIsNonNull hnn hlaws S lv grp tbls htbls e henn
        simp only [evalValues, List.findSome?_cons, id]
        cases he : evalExpr db (S ++ [lv]) grp e with
        | none => rw [he] at hs; cases hs
        | some _ => rfl
      · simp only [evalValues, List.findSome?_cons, id]
        cases evalExpr db (S ++ [lv]) grp e with
        | none => exact evalValues_bnCoalesceArgs hnn hlaws S lv grp tbls htbls rest
        | some _ => rfl
    cases e with
    | lit v =>
      cases v with
      | null =>
        simp only [bnCoalesceArgs, evalValues, evalExpr, Scalar.ofLit_null, List.findSome?_cons, id]
        exact evalValues_bnCoalesceArgs hnn hlaws S lv grp tbls htbls rest
      | _ => simpa only [bnCoalesceArgs] using hstep
    | _ => simpa only [bnCoalesceArgs] using hstep

private theorem evalExpr_bnNullFoldCase (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (arms : List (Expr × Expr)) (d : Expr),
      evalExpr db S grp (bnNullFoldCase arms d) = evalExpr db S grp (.caseWhen arms d)
  | [], _ => rfl
  | (.lit (.bool true), v) :: _, _ => by
    simp [bnNullFoldCase, evalExpr, evalArms, caseCell, Scalar.ofLit_bool, isTrue_ofBool]
  | (.lit (.bool false), _) :: rest, d => by
    simp only [bnNullFoldCase, evalExpr, evalArms, caseCell, Scalar.ofLit_bool, isTrue_ofBool,
      Bool.false_eq_true, ↓reduceIte]
    exact evalExpr_bnNullFoldCase db S grp rest d
  | (.lit .null, _) :: rest, d => by
    simp only [bnNullFoldCase, evalExpr, evalArms, caseCell, Scalar.ofLit_null, isTrue, truthOf,
      Option.bind_none, reduceCtorEq, ↓reduceIte]
    exact evalExpr_bnNullFoldCase db S grp rest d
  | (c, v) :: rest, d => by
    have hstep :
        evalExpr db S grp
          (match bnNullFoldCase rest d with
            | .caseWhen rest' d' => Expr.caseWhen ((c, v) :: rest') d'
            | d' => Expr.caseWhen [(c, v)] d') =
        if isTrue (evalExpr db S grp c) then evalExpr db S grp v
        else evalExpr db S grp (bnNullFoldCase rest d) := by
      cases bnNullFoldCase rest d <;> simp [evalExpr, evalArms, caseCell]
    cases c with
    | lit litv =>
      cases litv with
      | bool b =>
        cases b
        · simp only [bnNullFoldCase, evalExpr, evalArms, caseCell, Scalar.ofLit_bool, isTrue_ofBool,
            Bool.false_eq_true, ↓reduceIte]
          exact evalExpr_bnNullFoldCase db S grp rest d
        · simp [bnNullFoldCase, evalExpr, evalArms, caseCell, Scalar.ofLit_bool, isTrue_ofBool]
      | null =>
        simp only [bnNullFoldCase, evalExpr, evalArms, caseCell, Scalar.ofLit_null, isTrue, truthOf,
          Option.bind_none, reduceCtorEq, ↓reduceIte]
        exact evalExpr_bnNullFoldCase db S grp rest d
      | int _ | float _ | string _ =>
        simp only [bnNullFoldCase]
        rw [hstep, evalExpr_bnNullFoldCase db S grp rest d]; rfl
    | _ =>
      simp only [bnNullFoldCase]
      rw [hstep, evalExpr_bnNullFoldCase db S grp rest d]; rfl

mutual
private theorem evalExpr_bnNullSimpExpr (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hlaws : NullFnLaws α)
    (S : Stack α) (lv : Level α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ e : Expr,
      evalExpr db (S ++ [lv]) grp (bnNullSimpExpr m tbls S.length e) = evalExpr db (S ++ [lv]) grp e
  | .isNull a => by
    have iha := evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls a
    simp only [bnNullSimpExpr]
    split
    · rename_i heq
      rw [heq] at iha
      simp only [evalExpr, Scalar.ofLit_bool, ← iha, Scalar.ofLit_null, Option.isNone_none]
    · split
      · rename_i hnon
        have hs := evalExpr_bnIsNonNull hnn hlaws S lv grp tbls htbls _ hnon
        rw [iha] at hs
        simp only [evalExpr, Scalar.ofLit_bool]
        cases h : evalExpr db (S ++ [lv]) grp a with
        | none => rw [h] at hs; cases hs
        | some _ => rfl
      · simp only [evalExpr, iha]
  | .isNotNull a => by
    have iha := evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls a
    simp only [bnNullSimpExpr]
    split
    · rename_i heq
      rw [heq] at iha
      simp only [evalExpr, Scalar.ofLit_bool, ← iha, Scalar.ofLit_null, Option.isSome_none]
    · split
      · rename_i hnon
        have hs := evalExpr_bnIsNonNull hnn hlaws S lv grp tbls htbls _ hnon
        rw [iha] at hs
        simp only [evalExpr, Scalar.ofLit_bool]
        cases h : evalExpr db (S ++ [lv]) grp a with
        | none => rw [h] at hs; cases hs
        | some _ => rfl
      · simp only [evalExpr, iha]
  | .fn name args => by
    have ihargs := evalValues_bnNullSimpExprs m db hnn hlaws S lv grp tbls htbls args
    simp only [bnNullSimpExpr]
    split
    · rename_i hname
      have hfn : ∀ vs : List (Option α), Scalar.evalFn name vs = vs.findSome? id := by
        simp only [Bool.or_eq_true, beq_iff_eq] at hname
        rcases hname with rfl | rfl
        · exact hlaws.coalesce
        · exact hlaws.cypherCoalesce
      have hcoal := evalValues_bnCoalesceArgs hnn hlaws S lv grp tbls htbls
        (bnNullSimpExprs m tbls S.length args)
      rw [ihargs] at hcoal
      cases hca : bnCoalesceArgs m tbls S.length (bnNullSimpExprs m tbls S.length args) with
      | nil =>
        rw [hca] at hcoal
        simp only [evalExpr, Scalar.ofLit_null, hfn, ← hcoal, evalValues, List.findSome?_nil]
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hca] at hcoal
          simp only [evalExpr, hfn, ← hcoal, evalValues, List.findSome?_cons, id]
          cases evalExpr db (S ++ [lv]) grp x <;> rfl
        | cons y ys =>
          rw [hca] at hcoal
          simp only [evalExpr, hfn, hcoal]
    · split
      · rename_i hnullif
        simp only [beq_iff_eq] at hnullif
        subst hnullif
        split
        · rename_i x hmatch
          rw [hmatch] at ihargs
          simp only [evalExpr, ← ihargs, evalValues, Scalar.ofLit_null, hlaws.nullif_null]
        · simp only [evalExpr, ihargs]
      · simp only [evalExpr, ihargs]
  | .caseWhen arms d => by
    simp only [bnNullSimpExpr, evalExpr_bnNullFoldCase, evalExpr,
      evalArms_bnNullSimpArms m db hnn hlaws S lv grp tbls htbls arms,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls d]
  | .cmp op a b => by
    simp only [bnNullSimpExpr, evalExpr,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls a,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls b]
  | .arith op a b => by
    simp only [bnNullSimpExpr, evalExpr,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls a,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls b]
  | .and a b => by
    simp only [bnNullSimpExpr, evalExpr,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls a,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls b]
  | .or a b => by
    simp only [bnNullSimpExpr, evalExpr,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls a,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls b]
  | .not a => by
    simp only [bnNullSimpExpr, evalExpr,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls a]
  | .size a => by
    simp only [bnNullSimpExpr, evalExpr,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls a]
  | .abs a => by
    simp only [bnNullSimpExpr, evalExpr,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls a]
  | .strPred op a b => by
    simp only [bnNullSimpExpr, evalExpr,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls a,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls b]
  | .array xs => by
    simp only [bnNullSimpExpr, evalExpr,
      evalValues_bnNullSimpExprs m db hnn hlaws S lv grp tbls htbls xs]
  | .col .. | .lit _ | .countStar | .agg .. | .exists _ | .sub _ => rfl

private theorem evalValues_bnNullSimpExprs (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hlaws : NullFnLaws α)
    (S : Stack α) (lv : Level α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ xs : List Expr,
      evalValues db (S ++ [lv]) grp (bnNullSimpExprs m tbls S.length xs) =
        evalValues db (S ++ [lv]) grp xs
  | [] => rfl
  | e :: rest => by
    simp only [bnNullSimpExprs, evalValues,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls e,
      evalValues_bnNullSimpExprs m db hnn hlaws S lv grp tbls htbls rest]

private theorem evalArms_bnNullSimpArms (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hlaws : NullFnLaws α)
    (S : Stack α) (lv : Level α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ arms : List (Expr × Expr),
      evalArms db (S ++ [lv]) grp (bnNullSimpArms m tbls S.length arms) =
        evalArms db (S ++ [lv]) grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [bnNullSimpArms, evalArms,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls c,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls v,
      evalArms_bnNullSimpArms m db hnn hlaws S lv grp tbls htbls rest]
end

private theorem holdsAll_map_bnNullSimp (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hlaws : NullFnLaws α)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ fs : List Expr,
      holdsAll db (S ++ [lv]) (fs.map (bnNullSimpExpr m tbls S.length)) =
        holdsAll db (S ++ [lv]) fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv [] tbls htbls f,
      holdsAll_map_bnNullSimp m db hnn hlaws S lv tbls htbls rest]

private theorem evalItems_map_bnNullSimp (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hlaws : NullFnLaws α)
    (S : Stack α) (lv : Level α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ items : List (Expr × String),
      evalItems db (S ++ [lv]) grp (items.map fun (e, n) => (bnNullSimpExpr m tbls S.length e, n)) =
        evalItems db (S ++ [lv]) grp items
  | [] => rfl
  | (e, n) :: rest => by
    simp only [List.map_cons, evalItems,
      evalExpr_bnNullSimpExpr m db hnn hlaws S lv grp tbls htbls e,
      evalItems_map_bnNullSimp m db hnn hlaws S lv grp tbls htbls rest]

private theorem bnNullSimplifySelect_sound (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hlaws : NullFnLaws α) (S : Stack α) (q : Select) :
    evalSelect db S (bnNullSimplifySelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [bnNullSimplifySelect]
    have htbls : ∀ lv ∈ evalFroms db S froms [[]],
        ∀ p t, (p, t) ∈ innerTablePositions froms 0 → ∃ r ∈ db t, lv[p]? = some r := by
      intro lv hlv p t hmem
      exact bnEvalFroms_innerTablePositions db S froms 0 [] [[]]
        (by intro lv0 h0; simp at h0; subst h0; exact ⟨rfl, fun _ _ h => by cases h⟩)
        lv hlv p t hmem
    have hfilt : (evalFroms db S froms [[]]).filter
          (fun lv => holdsAll db (S ++ [lv]) (filter.map (bnNullSimpExpr m (innerTablePositions froms 0) S.length))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv hlv
      exact holdsAll_map_bnNullSimp m db hnn hlaws S lv (innerTablePositions froms 0) (htbls lv hlv) filter
    cases grp with
    | none =>
      unfold evalSelect
      dsimp only
      rw [hfilt]
      have hmap : (((evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter)).map
            fun lv => (lv, [lv])).map (fun p =>
              evalItems db (S ++ [p.1]) p.2 (items.map fun (e, n) =>
                (bnNullSimpExpr m (innerTablePositions froms 0) S.length e, n))) =
          (((evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter)).map
            fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro lv hlv
        have hmem := (List.mem_filter.mp hlv).1
        exact evalItems_map_bnNullSimp m db hnn hlaws S lv [lv] (innerTablePositions froms 0) (htbls lv hmem) items
      rw [hmap]
    | some ks =>
      refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim hfilt (fun _ => rfl) ?_
      intro pr
      exact evalItems_map_bnNullSimp m db hnn hlaws S pr.1 pr.2 [] (fun _ _ h => by cases h) items

/-- **`nullSimplify_sound`**: schema-aware non-null propagation preserves `evalQuery db`
under `NotNullDb m db` and `NullFnLaws α`. -/
theorem nullSimplify_sound (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hlaws : NullFnLaws α) (q : Query) :
    evalQuery db (nullSimplify m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (bnNullSimplifySelect_sound m db hnn hlaws) [] q

end NullSimplifySound

/-! ## Pass 3: Redundant Predicate Elimination (`expr.redundant-pred`) -/

/-- Order laws for `Scalar.compare` on integer literals, enabling range subsumption
(`x > c1 ∧ x > c2 → x > c1` when `c1 ≥ c2`, `x = c1 ∧ x > c2 → x = c1` when `c1 > c2`, etc.). -/
structure RangeOrderLaws (α : Type) [Scalar α] : Prop where
  compare_int : ∀ (i j : Int) (x y : α),
    Scalar.ofLit (.int i) = some x → Scalar.ofLit (.int j) = some y →
    Scalar.compare x y = some (compare i j)
  compare_gt_of_gt_ge : ∀ x y z : α,
    Scalar.compare x y = some .gt →
    (Scalar.compare y z = some .gt ∨ Scalar.compare y z = some .eq) →
    Scalar.compare x z = some .gt
  compare_gt_of_ge_gt : ∀ x y z : α,
    (Scalar.compare x y = some .gt ∨ Scalar.compare x y = some .eq) →
    Scalar.compare y z = some .gt →
    Scalar.compare x z = some .gt
  compare_ge_of_ge_ge : ∀ x y z : α,
    (Scalar.compare x y = some .gt ∨ Scalar.compare x y = some .eq) →
    (Scalar.compare y z = some .gt ∨ Scalar.compare y z = some .eq) →
    (Scalar.compare x z = some .gt ∨ Scalar.compare x z = some .eq)
  compare_lt_of_lt_le : ∀ x y z : α,
    Scalar.compare x y = some .lt →
    (Scalar.compare y z = some .lt ∨ Scalar.compare y z = some .eq) →
    Scalar.compare x z = some .lt
  compare_lt_of_le_lt : ∀ x y z : α,
    (Scalar.compare x y = some .lt ∨ Scalar.compare x y = some .eq) →
    Scalar.compare y z = some .lt →
    Scalar.compare x z = some .lt
  compare_le_of_le_le : ∀ x y z : α,
    (Scalar.compare x y = some .lt ∨ Scalar.compare x y = some .eq) →
    (Scalar.compare y z = some .lt ∨ Scalar.compare y z = some .eq) →
    (Scalar.compare x z = some .lt ∨ Scalar.compare x z = some .eq)

/-- Extract `(x, op, c)` from an integer literal comparison `x op c` (or `c = x` / `c <> x`). -/
private def bnAsIntBound : Expr → Option (Expr × CmpOp × Int)
  | .cmp op x (.lit (.int c)) => some (x, op, c)
  | .cmp .eq (.lit (.int c)) x => some (x, .eq, c)
  | .cmp .ne (.lit (.int c)) x => some (x, .ne, c)
  | _ => none

/-- Check whether `x op1 c1` subsumes `x op2 c2` for integer constants `c1, c2`. -/
private def bnRangeSubsumes : CmpOp → Int → CmpOp → Int → Bool
  | .gt, c1, .gt, c2 => decide (c1 ≥ c2)
  | .gt, c1, .ge, c2 => decide (c1 ≥ c2)
  | .ge, c1, .gt, c2 => decide (c1 > c2)
  | .ge, c1, .ge, c2 => decide (c1 ≥ c2)
  | .lt, c1, .lt, c2 => decide (c1 ≤ c2)
  | .lt, c1, .le, c2 => decide (c1 ≤ c2)
  | .le, c1, .lt, c2 => decide (c1 < c2)
  | .le, c1, .le, c2 => decide (c1 ≤ c2)
  | .eq, c1, .gt, c2 => decide (c1 > c2)
  | .eq, c1, .ge, c2 => decide (c1 ≥ c2)
  | .eq, c1, .lt, c2 => decide (c1 < c2)
  | .eq, c1, .le, c2 => decide (c1 ≤ c2)
  | .eq, c1, .ne, c2 => decide (c1 ≠ c2)
  | .eq, c1, .eq, c2 => decide (c1 = c2)
  | _, _, _, _ => false

/-- Check whether `strong` subsumes `weak` (whenever `strong` is `isTrue`, `weak` is `isTrue`). -/
private def bnPredSubsumes (strong weak : Expr) : Bool :=
  exprSynEq strong weak ||
  (match bnAsIntBound strong, bnAsIntBound weak with
   | some (x1, op1, c1), some (x2, op2, c2) => exprSynEq x1 x2 && bnRangeSubsumes op1 c1 op2 c2
   | _, _ => false) ||
  match strong, weak with
  | .cmp .lt a1 b1, .cmp .le a2 b2 => exprSynEq a1 a2 && exprSynEq b1 b2
  | .cmp .gt a1 b1, .cmp .ge a2 b2 => exprSynEq a1 a2 && exprSynEq b1 b2
  | .cmp .eq a1 b1, .cmp .eq a2 b2 => exprSynEq a1 b2 && exprSynEq b1 a2
  | .cmp .ne a1 b1, .cmp .ne a2 b2 => exprSynEq a1 b2 && exprSynEq b1 a2
  | .cmp op a1 b1, .isNotNull e =>
    !(op == .eq && exprSynEq a1 b1) && (exprSynEq a1 e || exprSynEq b1 e)
  | .cmp op a1 b1, .cmp .eq x y =>
    exprSynEq x y && !(op == .eq && exprSynEq a1 b1) && (exprSynEq a1 x || exprSynEq b1 x)
  | .isNotNull e, .cmp .eq x y =>
    exprSynEq x y && exprSynEq e x
  | _, _ => false

/-- Standalone tautology check (`TRUE`, and `e = e` when `e` is always non-null). -/
private def bnIsTautology : Expr → Bool
  | .lit (.bool true) => true
  | .cmp .eq a b => exprSynEq a b && a.isAlwaysNonNull
  | _ => false

private def bnPruneSubsumedAux : Nat → List Expr → List Expr
  | 0, fs => fs
  | _ + 1, [] => []
  | fuel + 1, c :: rest =>
    let rest' := rest.filter (fun w => !bnPredSubsumes c w)
    if rest'.any (fun s => bnPredSubsumes s c) then
      bnPruneSubsumedAux fuel rest'
    else
      c :: bnPruneSubsumedAux fuel rest'

private def bnRedundantPredFilters (fs : List Expr) : List Expr :=
  let flat := (flattenFilters fs).filter (fun c => !bnIsTautology c)
  bnPruneSubsumedAux flat.length flat

private def bnRedundantPredSelect : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (bnRedundantPredFilters filter) grp ord off lim
  | q@(.unionAll ..) => q

/-- `expr.redundant-pred`: syntactic dedup, range subsumption, and non-null `e = e` tautology
elimination on `WHERE` conjuncts. -/
def redundantPredElim (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (fun _ s => bnRedundantPredSelect s) 0

private theorem bnRedundantPredSelect_outputNames :
    ∀ s : Select, (bnRedundantPredSelect s).outputNames = s.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem redundantPredElim_outputNames (q : Query) :
    (redundantPredElim q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => bnRedundantPredSelect_outputNames s) 0 q

section RedundantPredSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem bnIsTrue_andCell (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell boolCell truthOf
  cases a.bind Scalar.truth with
  | none =>
    cases b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]

private theorem bnHoldsAll_flattenAndAcc (db : Tables α) (S : Stack α) :
    ∀ (c : Expr) (acc : List Expr),
      holdsAll db S (flattenAndAcc c acc) = holdsAll db S (c :: acc)
  | .lit (.bool true), _ => by
    simp [flattenAndAcc, holdsAll, evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
  | .and a b, acc => by
    simp only [flattenAndAcc]
    rw [bnHoldsAll_flattenAndAcc db S a]
    simp only [holdsAll, evalExpr, bnIsTrue_andCell, Bool.and_assoc]
    rw [bnHoldsAll_flattenAndAcc db S b]
    rfl
  | .lit (.bool false), _ | .lit (.int _), _ | .lit (.float _), _ | .lit (.string _), _ | .lit .null, _
  | .col .., _ | .cmp .., _ | .arith .., _ | .or .., _
  | .not _, _ | .isNull _, _ | .isNotNull _, _ | .caseWhen .., _
  | .array _, _ | .size _, _ | .abs _, _ | .strPred .., _ | .fn .., _ | .countStar, _ | .agg .., _
  | .exists _, _ | .sub _, _ => rfl

private theorem bnHoldsAll_flattenFilters (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (flattenFilters fs) = holdsAll db S fs
  | [] => rfl
  | c :: rest => by
    simp only [flattenFilters, bnHoldsAll_flattenAndAcc, holdsAll, bnHoldsAll_flattenFilters db S rest]

private theorem bnIsTautology_sound (db : Tables α) (S : Stack α) {c : Expr}
    (h : bnIsTautology c = true) : isTrue (evalExpr db S [] c) = true := by
  cases c with
  | lit v =>
    cases v with
    | bool b =>
      cases b
      · cases h
      · simp [evalExpr, Scalar.ofLit_bool, isTrue_ofBool]
    | _ => cases h
  | cmp op a b =>
    cases op with
    | eq =>
      simp only [bnIsTautology, Bool.and_eq_true] at h
      rw [← exprSynEq_eq a b h.1]
      have hs := evalExpr_isAlwaysNonNull db S [] a h.2
      simp only [evalExpr]
      cases ha : evalExpr db S [] a with
      | none => rw [ha] at hs; cases hs
      | some x => simp [cmpCell, cmpVal, isTrue_ofBool]
    | _ => cases h
  | _ => cases h

private theorem bnHoldsAll_filter_not_tautology (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr,
      holdsAll db S (fs.filter fun c => !bnIsTautology c) = holdsAll db S fs
  | [] => rfl
  | c :: rest => by
    simp only [List.filter_cons, holdsAll]
    cases ht : bnIsTautology c with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bnIsTautology_sound db S ht, Bool.true_and]
      exact bnHoldsAll_filter_not_tautology db S rest
    | false =>
      simp only [Bool.not_false, ↓reduceIte, holdsAll,
        bnHoldsAll_filter_not_tautology db S rest]

private theorem bnAsIntBound_eval (db : Tables α) (S : Stack α) {e x : Expr} {op : CmpOp} {c : Int}
    (h : bnAsIntBound e = some (x, op, c)) :
    isTrue (evalExpr db S [] e) = isTrue (cmpCell op (evalExpr db S [] x) (Scalar.ofLit (.int c))) := by
  unfold bnAsIntBound at h
  split at h
  · cases h; rfl
  · cases h
    simp only [evalExpr, cmpCell_eq_comm]
  · cases h
    simp only [evalExpr]
    cases evalExpr db S [] x <;> cases Scalar.ofLit (α := α) (.int c) <;>
      simp [cmpCell, cmpVal, eq_comm]
  · cases h

private theorem bnIsTrue_cmpVal_gt {x y : α} :
    isTrue (cmpVal .gt x y) = true ↔ Scalar.compare x y = some .gt := by
  simp only [cmpVal]
  cases hc : Scalar.compare x y with
  | none => simp [isTrue, truthOf]
  | some o => cases o <;> simp [isTrue_ofBool]

private theorem bnIsTrue_cmpVal_ge {x y : α} :
    isTrue (cmpVal .ge x y) = true ↔ (Scalar.compare x y = some .gt ∨ Scalar.compare x y = some .eq) := by
  simp only [cmpVal]
  cases hc : Scalar.compare x y with
  | none => simp [isTrue, truthOf]
  | some o => cases o <;> simp [isTrue_ofBool]

private theorem bnIsTrue_cmpVal_lt {x y : α} :
    isTrue (cmpVal .lt x y) = true ↔ Scalar.compare x y = some .lt := by
  simp only [cmpVal]
  cases hc : Scalar.compare x y with
  | none => simp [isTrue, truthOf]
  | some o => cases o <;> simp [isTrue_ofBool]

private theorem bnIsTrue_cmpVal_le {x y : α} :
    isTrue (cmpVal .le x y) = true ↔ (Scalar.compare x y = some .lt ∨ Scalar.compare x y = some .eq) := by
  simp only [cmpVal]
  cases hc : Scalar.compare x y with
  | none => simp [isTrue, truthOf]
  | some o => cases o <;> simp [isTrue_ofBool]

private theorem bnCompare_int_gt {i j : Int} (h : i > j) : compare i j = .gt := by
  simp only [compare, compareOfLessAndEq]
  have h1 : ¬(i < j) := by omega
  have h2 : ¬(i = j) := by omega
  simp [h1, h2]

private theorem bnCompare_int_ge {i j : Int} (h : i ≥ j) :
    compare i j = .gt ∨ compare i j = .eq := by
  simp only [compare, compareOfLessAndEq]
  have h1 : ¬(i < j) := by omega
  by_cases h2 : i = j
  · simp [h1, h2]
  · simp [h1, h2]

private theorem bnCompare_int_lt {i j : Int} (h : i < j) : compare i j = .lt := by
  simp only [compare, compareOfLessAndEq, h, ↓reduceIte]

private theorem bnCompare_int_le {i j : Int} (h : i ≤ j) :
    compare i j = .lt ∨ compare i j = .eq := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : i < j
  · simp [h1]
  · have h2 : i = j := by omega
    simp [h1, h2]

private theorem bnRangeSubsumes_sound (hlaws : RangeOrderLaws α)
    {vx : Option α} {op1 op2 : CmpOp} {c1 c2 : Int}
    (hsub : bnRangeSubsumes op1 c1 op2 c2 = true)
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
        cases op1 <;> cases op2 <;> simp only [bnRangeSubsumes, decide_eq_true_eq] at hsub <;>
          try exact absurd hsub Bool.false_ne_true
        · -- eq, eq
          subst hsub
          have hyeq : y1 = y2 := Option.some.inj (hvc1.symm.trans hvc2)
          subst hyeq; exact h1
        · -- eq, ne
          simp only [cmpVal, isTrue_ofBool, decide_eq_true_eq] at h1
          subst h1
          simp only [cmpVal, isTrue_ofBool, Bool.not_eq_true', decide_eq_false_iff_not]
          intro hxy
          subst hxy
          exact hsub (Scalar.ofLit_int_inj c1 c2 x hvc1 hvc2)
        · -- eq, lt
          simp only [cmpVal, isTrue_ofBool, decide_eq_true_eq] at h1
          subst h1
          rw [bnIsTrue_cmpVal_lt, hcmp12, bnCompare_int_lt hsub]
        · -- eq, le
          simp only [cmpVal, isTrue_ofBool, decide_eq_true_eq] at h1
          subst h1
          rw [bnIsTrue_cmpVal_le, hcmp12]
          rcases bnCompare_int_le hsub with h | h <;> simp [h]
        · -- eq, gt
          simp only [cmpVal, isTrue_ofBool, decide_eq_true_eq] at h1
          subst h1
          rw [bnIsTrue_cmpVal_gt, hcmp12, bnCompare_int_gt hsub]
        · -- eq, ge
          simp only [cmpVal, isTrue_ofBool, decide_eq_true_eq] at h1
          subst h1
          rw [bnIsTrue_cmpVal_ge, hcmp12]
          rcases bnCompare_int_ge hsub with h | h <;> simp [h]
        · -- lt, lt
          rw [bnIsTrue_cmpVal_lt] at h1 ⊢
          have hle : Scalar.compare y1 y2 = some .lt ∨ Scalar.compare y1 y2 = some .eq := by
            rw [hcmp12]; rcases bnCompare_int_le hsub with h | h <;> simp [h]
          exact hlaws.compare_lt_of_lt_le x y1 y2 h1 hle
        · -- lt, le
          rw [bnIsTrue_cmpVal_lt] at h1
          rw [bnIsTrue_cmpVal_le]
          have hle : Scalar.compare y1 y2 = some .lt ∨ Scalar.compare y1 y2 = some .eq := by
            rw [hcmp12]; rcases bnCompare_int_le hsub with h | h <;> simp [h]
          exact Or.inl (hlaws.compare_lt_of_lt_le x y1 y2 h1 hle)
        · -- le, lt
          rw [bnIsTrue_cmpVal_le] at h1
          rw [bnIsTrue_cmpVal_lt]
          have hlt : Scalar.compare y1 y2 = some .lt := by rw [hcmp12, bnCompare_int_lt hsub]
          exact hlaws.compare_lt_of_le_lt x y1 y2 h1 hlt
        · -- le, le
          rw [bnIsTrue_cmpVal_le] at h1 ⊢
          have hle : Scalar.compare y1 y2 = some .lt ∨ Scalar.compare y1 y2 = some .eq := by
            rw [hcmp12]; rcases bnCompare_int_le hsub with h | h <;> simp [h]
          exact hlaws.compare_le_of_le_le x y1 y2 h1 hle
        · -- gt, gt
          rw [bnIsTrue_cmpVal_gt] at h1 ⊢
          have hge : Scalar.compare y1 y2 = some .gt ∨ Scalar.compare y1 y2 = some .eq := by
            rw [hcmp12]; rcases bnCompare_int_ge hsub with h | h <;> simp [h]
          exact hlaws.compare_gt_of_gt_ge x y1 y2 h1 hge
        · -- gt, ge
          rw [bnIsTrue_cmpVal_gt] at h1
          rw [bnIsTrue_cmpVal_ge]
          have hge : Scalar.compare y1 y2 = some .gt ∨ Scalar.compare y1 y2 = some .eq := by
            rw [hcmp12]; rcases bnCompare_int_ge hsub with h | h <;> simp [h]
          exact Or.inl (hlaws.compare_gt_of_gt_ge x y1 y2 h1 hge)
        · -- ge, gt
          rw [bnIsTrue_cmpVal_ge] at h1
          rw [bnIsTrue_cmpVal_gt]
          have hgt : Scalar.compare y1 y2 = some .gt := by rw [hcmp12, bnCompare_int_gt hsub]
          exact hlaws.compare_gt_of_ge_gt x y1 y2 h1 hgt
        · -- ge, ge
          rw [bnIsTrue_cmpVal_ge] at h1 ⊢
          have hge : Scalar.compare y1 y2 = some .gt ∨ Scalar.compare y1 y2 = some .eq := by
            rw [hcmp12]; rcases bnCompare_int_ge hsub with h | h <;> simp [h]
          exact hlaws.compare_ge_of_ge_ge x y1 y2 h1 hge

private theorem bnIsTrue_cmpCell_some {op : CmpOp} {a b : Option α}
    (h : isTrue (cmpCell op a b) = true) : ∃ x y, a = some x ∧ b = some y := by
  cases a with
  | none => simp [cmpCell, isTrue, truthOf] at h
  | some x =>
    cases b with
    | none => simp [cmpCell, isTrue, truthOf] at h
    | some y => exact ⟨x, y, rfl, rfl⟩

private theorem bnPredSubsumes_sound (hlaws : RangeOrderLaws α) (db : Tables α) (S : Stack α)
    {strong weak : Expr} (hsub : bnPredSubsumes strong weak = true)
    (hs : isTrue (evalExpr db S [] strong) = true) :
    isTrue (evalExpr db S [] weak) = true := by
  unfold bnPredSubsumes at hsub
  simp only [Bool.or_eq_true] at hsub
  rcases hsub with (heq | hrng) | hpat
  · rw [← exprSynEq_eq strong weak heq]; exact hs
  · cases hb1 : bnAsIntBound strong with
    | none => rw [hb1] at hrng; cases hrng
    | some p1 =>
      cases hb2 : bnAsIntBound weak with
      | none => rw [hb1, hb2] at hrng; cases hrng
      | some p2 =>
        rw [hb1, hb2] at hrng
        simp only [Bool.and_eq_true] at hrng
        have hx := exprSynEq_eq p1.1 p2.1 hrng.1
        rw [bnAsIntBound_eval db S hb1] at hs
        rw [bnAsIntBound_eval db S hb2, ← hx]
        exact bnRangeSubsumes_sound hlaws hrng.2 hs
  · split at hpat
    · rename_i a1 b1 a2 b2
      simp only [Bool.and_eq_true] at hpat
      rw [← exprSynEq_eq a1 a2 hpat.1, ← exprSynEq_eq b1 b2 hpat.2]
      simp only [evalExpr] at hs ⊢
      obtain ⟨x, y, hx, hy⟩ := bnIsTrue_cmpCell_some hs
      rw [hx, hy] at hs ⊢
      simp only [cmpCell] at hs ⊢
      rw [bnIsTrue_cmpVal_lt] at hs
      rw [bnIsTrue_cmpVal_le]; exact Or.inl hs
    · rename_i a1 b1 a2 b2
      simp only [Bool.and_eq_true] at hpat
      rw [← exprSynEq_eq a1 a2 hpat.1, ← exprSynEq_eq b1 b2 hpat.2]
      simp only [evalExpr] at hs ⊢
      obtain ⟨x, y, hx, hy⟩ := bnIsTrue_cmpCell_some hs
      rw [hx, hy] at hs ⊢
      simp only [cmpCell] at hs ⊢
      rw [bnIsTrue_cmpVal_gt] at hs
      rw [bnIsTrue_cmpVal_ge]; exact Or.inl hs
    · rename_i a1 b1 a2 b2
      simp only [Bool.and_eq_true] at hpat
      rw [← exprSynEq_eq a1 b2 hpat.1, ← exprSynEq_eq b1 a2 hpat.2]
      simpa only [evalExpr, cmpCell_eq_comm] using hs
    · rename_i a1 b1 a2 b2
      simp only [Bool.and_eq_true] at hpat
      rw [← exprSynEq_eq a1 b2 hpat.1, ← exprSynEq_eq b1 a2 hpat.2]
      simp only [evalExpr] at hs ⊢
      obtain ⟨x, y, hx, hy⟩ := bnIsTrue_cmpCell_some hs
      rw [hx, hy] at hs ⊢
      simp only [cmpCell, cmpVal, isTrue_ofBool, Bool.not_eq_true', decide_eq_false_iff_not] at hs ⊢
      exact Ne.symm hs
    · rename_i op a1 b1 e
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hpat
      simp only [evalExpr] at hs ⊢
      obtain ⟨x, y, hx, hy⟩ := bnIsTrue_cmpCell_some hs
      rcases hpat.2 with ha | hb
      · rw [← exprSynEq_eq a1 e ha, hx]; simp [isTrue_ofBool]
      · rw [← exprSynEq_eq b1 e hb, hy]; simp [isTrue_ofBool]
    · rename_i op a1 b1 x y _
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hpat
      rw [← exprSynEq_eq x y hpat.1.1]
      simp only [evalExpr] at hs ⊢
      obtain ⟨vx, vy, hvx, hvy⟩ := bnIsTrue_cmpCell_some hs
      rcases hpat.2 with ha | hb
      · rw [← exprSynEq_eq a1 x ha, hvx]; simp [cmpCell, cmpVal, isTrue_ofBool]
      · rw [← exprSynEq_eq b1 x hb, hvy]; simp [cmpCell, cmpVal, isTrue_ofBool]
    · rename_i e x y
      simp only [Bool.and_eq_true] at hpat
      rw [← exprSynEq_eq x y hpat.1, ← exprSynEq_eq e x hpat.2]
      simp only [evalExpr, isTrue_ofBool] at hs ⊢
      cases he : evalExpr db S [] e with
      | none => rw [he] at hs; cases hs
      | some v => simp [cmpCell, cmpVal, isTrue_ofBool]
    · cases hpat

private theorem bnHoldsAll_filter_subsumed (hlaws : RangeOrderLaws α) (db : Tables α) (S : Stack α)
    (c : Expr) (hc : isTrue (evalExpr db S [] c) = true) :
    ∀ rest : List Expr,
      holdsAll db S (rest.filter fun w => !bnPredSubsumes c w) = holdsAll db S rest
  | [] => rfl
  | w :: rest => by
    simp only [List.filter_cons, holdsAll]
    cases hs : bnPredSubsumes c w with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bnPredSubsumes_sound hlaws db S hs hc, Bool.true_and]
      exact bnHoldsAll_filter_subsumed hlaws db S c hc rest
    | false =>
      simp only [Bool.not_false, ↓reduceIte, holdsAll,
        bnHoldsAll_filter_subsumed hlaws db S c hc rest]

private theorem bnHoldsAll_pruneSubsumedAux (hlaws : RangeOrderLaws α) (db : Tables α) (S : Stack α) :
    ∀ (fuel : Nat) (fs : List Expr),
      holdsAll db S (bnPruneSubsumedAux fuel fs) = holdsAll db S fs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, c :: rest => by
    simp only [bnPruneSubsumedAux]
    split
    · rename_i hany
      rw [bnHoldsAll_pruneSubsumedAux hlaws db S fuel]
      simp only [List.any_eq_true] at hany
      obtain ⟨s, hsMem, hsSub⟩ := hany
      have hsInRest : s ∈ rest := (List.mem_filter.mp hsMem).1
      cases hc : isTrue (evalExpr db S [] c) with
      | true =>
        simp only [holdsAll, hc, Bool.true_and]
        exact bnHoldsAll_filter_subsumed hlaws db S c hc rest
      | false =>
        simp only [holdsAll, hc, Bool.false_and]
        have hsFalse : isTrue (evalExpr db S [] s) = false := by
          cases hsVal : isTrue (evalExpr db S [] s) with
          | false => rfl
          | true =>
            have hct := bnPredSubsumes_sound hlaws db S hsSub hsVal
            rw [hc] at hct; cases hct
        rw [holdsAll_all]
        cases hall : (rest.filter fun w => !bnPredSubsumes c w).all (fun e => isTrue (evalExpr db S [] e)) with
        | false => rfl
        | true =>
          have h := List.all_eq_true.mp hall s hsMem
          rw [hsFalse] at h; cases h
    · simp only [holdsAll, bnHoldsAll_pruneSubsumedAux hlaws db S fuel]
      cases hc : isTrue (evalExpr db S [] c) with
      | false => simp
      | true =>
        simp only [Bool.true_and]
        exact bnHoldsAll_filter_subsumed hlaws db S c hc rest

private theorem bnHoldsAll_redundantPredFilters (hlaws : RangeOrderLaws α) (db : Tables α) (S : Stack α)
    (fs : List Expr) :
    holdsAll db S (bnRedundantPredFilters fs) = holdsAll db S fs := by
  unfold bnRedundantPredFilters
  rw [bnHoldsAll_pruneSubsumedAux hlaws db S, bnHoldsAll_filter_not_tautology, bnHoldsAll_flattenFilters]

private theorem bnRedundantPredSelect_sound (hlaws : RangeOrderLaws α) (db : Tables α)
    (S : Stack α) (q : Select) :
    evalSelect db S (bnRedundantPredSelect q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [bnRedundantPredSelect]
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ (fun _ => rfl) (fun _ => rfl)
    exact List.filter_congr fun cur _ => bnHoldsAll_redundantPredFilters hlaws db (S ++ [cur]) filter

/-- **`redundantPredElim_sound`**: redundant predicate elimination preserves `evalQuery db`
under `RangeOrderLaws α`. -/
theorem redundantPredElim_sound (hlaws : RangeOrderLaws α) (db : Tables α) (q : Query) :
    evalQuery db (redundantPredElim q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (bnRedundantPredSelect_sound hlaws db) [] q

end RedundantPredSound

/-! ## Pass 4: `IN`-List & OR-of-Equalities Normalization (`expr.in-list`) -/

/-- 3-valued SQL semantics of `x IN (y₁, ..., yₙ)`:
empty list is `FALSE`; otherwise `x = y₁ OR x = y₂ OR ...`. -/
def inListCell {α : Type} [Scalar α] [DecidableEq α] (x : Option α) : List (Option α) → Option α
  | [] => some (Scalar.ofBool false)
  | y :: ys => orCell (cmpCell .eq x y) (inListCell x ys)

/-- Laws for SQL IR `IN`-list function calls (`cypher_in` and `__pg_any_=`). -/
structure InListFnLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  cypherIn_array : ∀ (x : Option α) (ys : List (Option α)),
    Scalar.evalFn "cypher_in" [x, some (Scalar.nullableList ys)] = inListCell x ys
  pgAnyEq_array : ∀ (x : Option α) (ys : List (Option α)),
    Scalar.evalFn "__pg_any_=" [x, some (Scalar.nullableList ys)] = inListCell x ys

/-- Deduplicate a list of expressions preserving first-occurrence order. -/
private def bnDedupExprsAux (seen : List Expr) : List Expr → List Expr
  | [] => []
  | e :: rest =>
    if seen.any (exprSynEq e) then bnDedupExprsAux seen rest
    else e :: bnDedupExprsAux (e :: seen) rest

private def bnDedupExprs (xs : List Expr) : List Expr := bnDedupExprsAux [] xs

/-- Pick the candidate common LHS expression from the leftmost equality in an `OR` chain. -/
private def bnLeftmostEqLhs : Expr → Option Expr
  | .or a _ => bnLeftmostEqLhs a
  | .cmp .eq (.lit _) b => some b
  | .cmp .eq a _ => some a
  | _ => none

/-- If `e` is a tree of `OR`s of equalities against `x`, extract the list of RHS expressions. -/
private def bnExtractEqOr (x : Expr) : Expr → Option (List Expr)
  | .or a b =>
    match bnExtractEqOr x a, bnExtractEqOr x b with
    | some xs, some ys => some (xs ++ ys)
    | _, _ => none
  | .cmp .eq a b =>
    if exprSynEq a x then some [b]
    else if exprSynEq b x then some [a]
    else none
  | _ => none

/-- Rebuild an `OR`-of-equalities from `(x, rhsList)`. -/
private def bnRebuildEqOr (x : Expr) : List Expr → Expr
  | [] => .lit (.bool false)
  | c :: rest => rest.foldl (fun acc r => .or acc (.cmp .eq x r)) (.cmp .eq x c)

/-- Local `IN`-list & OR-of-equalities normalization step. -/
private def bnInListStep : Expr → Expr
  | .fn name [x, .array ys] =>
    if name == "cypher_in" || name == "__pg_any_=" then
      match bnDedupExprs ys with
      | [] => .lit (.bool false)
      | [c] => .cmp .eq x c
      | ys' => .fn name [x, .array ys']
    else .fn name [x, .array ys]
  | .or a b =>
    match bnLeftmostEqLhs a with
    | some x =>
      match bnExtractEqOr x (.or a b) with
      | some rhs => bnRebuildEqOr x (bnDedupExprs rhs)
      | none => .or a b
    | none => .or a b
  | e => e

/-- `expr.in-list`: SQL IR `IN`-list and OR-of-equalities normalization on `Query`. -/
def inListSimplify (q : Query) : Query :=
  bnMapSelect bnInListStep id q

theorem inListSimplify_outputNames (q : Query) :
    (inListSimplify q).outputNames = q.outputNames :=
  bnMapSelect_outputNames bnInListStep id q

section InListSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem bnCmpCell_eq_isBool (a b : Option α) :
    cmpCell .eq a b = none ∨ ∃ v, cmpCell .eq a b = some (Scalar.ofBool v) := by
  cases a <;> cases b
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

private theorem bnInListCell_isBool (x : Option α) :
    ∀ ys : List (Option α), inListCell x ys = none ∨ ∃ b, inListCell x ys = some (Scalar.ofBool b)
  | [] => Or.inr ⟨false, rfl⟩
  | _ :: _ => by
    simp only [inListCell, orCell, boolCell]
    cases or3 _ _ with
    | none => exact Or.inl rfl
    | some b => exact Or.inr ⟨b, rfl⟩

private theorem bnInListCell_single (x y : Option α) :
    inListCell x [y] = cmpCell .eq x y := by
  simp only [inListCell, bnOrCell_false_right]
  exact bnBoolCell_truthOf_of_isBool (bnCmpCell_eq_isBool x y)

private theorem bnInListCell_append (x : Option α) :
    ∀ (xs ys : List (Option α)),
      inListCell x (xs ++ ys) = orCell (inListCell x xs) (inListCell x ys)
  | [], ys => by
    simp only [List.nil_append, inListCell, bnOrCell_false_left]
    exact (bnBoolCell_truthOf_of_isBool (bnInListCell_isBool x ys)).symm
  | z :: xs, ys => by
    simp only [List.cons_append, inListCell, bnInListCell_append x xs ys, bnOrCell_assoc]

private theorem bnInListCell_dedupAux (db : Tables α) (S : Stack α) (grp : List (Level α))
    (x : Option α) :
    ∀ (ys seen : List Expr) (acc : Option α),
      (∀ s ∈ seen, orCell acc (cmpCell .eq x (evalExpr db S grp s)) = acc) →
      orCell acc (inListCell x (evalValues db S grp (bnDedupExprsAux seen ys))) =
        orCell acc (inListCell x (evalValues db S grp ys))
  | [], _, _, _ => rfl
  | e :: rest, seen, acc, hseen => by
    simp only [bnDedupExprsAux, evalValues, inListCell]
    split
    · rename_i hany
      simp only [List.any_eq_true] at hany
      obtain ⟨s, hsMem, hsEq⟩ := hany
      rw [← bnOrCell_assoc, exprSynEq_eq e s hsEq, hseen s hsMem]
      exact bnInListCell_dedupAux db S grp x rest seen acc hseen
    · simp only [evalValues, inListCell, ← bnOrCell_assoc]
      apply bnInListCell_dedupAux db S grp x rest (e :: seen)
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · rw [bnOrCell_assoc, bnOrCell_idem, orCell, bnTruthOf_boolCell, orCell]
      · rw [bnOrCell_assoc, bnOrCell_comm (cmpCell .eq x (evalExpr db S grp e)),
          ← bnOrCell_assoc, hseen s hs']

private theorem bnInListCell_dedup (db : Tables α) (S : Stack α) (grp : List (Level α))
    (x : Option α) (ys : List Expr) :
    inListCell x (evalValues db S grp (bnDedupExprs ys)) =
      inListCell x (evalValues db S grp ys) := by
  have h := bnInListCell_dedupAux db S grp x ys [] (some (Scalar.ofBool false)) (fun _ h => by cases h)
  rw [bnOrCell_false_left, bnOrCell_false_left,
    bnBoolCell_truthOf_of_isBool (bnInListCell_isBool x _),
    bnBoolCell_truthOf_of_isBool (bnInListCell_isBool x _)] at h
  exact h

private theorem bnEvalExpr_foldl_or (db : Tables α) (S : Stack α) (grp : List (Level α)) (x : Expr) :
    ∀ (rest : List Expr) (acc : Expr),
      (evalExpr db S grp acc = none ∨ ∃ b, evalExpr db S grp acc = some (Scalar.ofBool b)) →
      evalExpr db S grp (rest.foldl (fun a r => .or a (.cmp .eq x r)) acc) =
        orCell (evalExpr db S grp acc) (inListCell (evalExpr db S grp x) (evalValues db S grp rest))
  | [], acc, hacc => by
    simp only [List.foldl_nil, evalValues, inListCell, bnOrCell_false_right]
    exact (bnBoolCell_truthOf_of_isBool hacc).symm
  | r :: rest, acc, _ => by
    simp only [List.foldl_cons, evalValues, inListCell]
    have horBool : evalExpr db S grp (.or acc (.cmp .eq x r)) = none ∨
        ∃ b, evalExpr db S grp (.or acc (.cmp .eq x r)) = some (Scalar.ofBool b) :=
      evalExpr_isBoolValued db S grp (.or acc (.cmp .eq x r)) rfl
    rw [bnEvalExpr_foldl_or db S grp x rest (.or acc (.cmp .eq x r)) horBool]
    simp only [evalExpr, bnOrCell_assoc]

private theorem bnEvalExpr_rebuildEqOr (db : Tables α) (S : Stack α) (grp : List (Level α))
    (x : Expr) (ys : List Expr) :
    evalExpr db S grp (bnRebuildEqOr x ys) =
      inListCell (evalExpr db S grp x) (evalValues db S grp ys) := by
  cases ys with
  | nil => simp [bnRebuildEqOr, evalExpr, evalValues, inListCell, Scalar.ofLit_bool]
  | cons c rest =>
    simp only [bnRebuildEqOr, evalValues, inListCell]
    exact bnEvalExpr_foldl_or db S grp x rest (.cmp .eq x c)
      (evalExpr_isBoolValued db S grp (.cmp .eq x c) rfl)

private theorem bnExtractEqOr_eval (db : Tables α) (S : Stack α) (grp : List (Level α)) (x : Expr) :
    ∀ (e : Expr) (rhs : List Expr),
      bnExtractEqOr x e = some rhs →
      evalExpr db S grp e = inListCell (evalExpr db S grp x) (evalValues db S grp rhs)
  | .or a b, rhs, h => by
    simp only [bnExtractEqOr] at h
    cases ha : bnExtractEqOr x a with
    | none => rw [ha] at h; cases h
    | some xs =>
      cases hb : bnExtractEqOr x b with
      | none => rw [ha, hb] at h; cases h
      | some ys =>
        rw [ha, hb] at h; cases h
        simp only [evalExpr, bnExtractEqOr_eval db S grp x a xs ha,
          bnExtractEqOr_eval db S grp x b ys hb]
        have hval : ∀ (us vs : List Expr),
            evalValues db S grp (us ++ vs) = evalValues db S grp us ++ evalValues db S grp vs := by
          intro us vs
          induction us with
          | nil => rfl
          | cons _ _ ih => simp [evalValues, ih]
        rw [hval, bnInListCell_append]
  | .cmp .eq a b, rhs, h => by
    simp only [bnExtractEqOr] at h
    split at h
    · rename_i hax
      cases h
      rw [exprSynEq_eq a x hax]
      simp only [evalExpr, evalValues, bnInListCell_single]
    · split at h
      · rename_i hbx
        cases h
        rw [exprSynEq_eq b x hbx]
        simp only [evalExpr, evalValues, bnInListCell_single, cmpCell_eq_comm]
      · cases h
  | .col .., _, h | .lit _, _, h | .cmp .ne .., _, h | .cmp .lt .., _, h
  | .cmp .le .., _, h | .cmp .gt .., _, h | .cmp .ge .., _, h
  | .arith .., _, h | .and .., _, h | .not _, _, h | .isNull _, _, h | .isNotNull _, _, h
  | .caseWhen .., _, h | .size _, _, h | .abs _, _, h | .strPred .., _, h | .fn .., _, h
  | .countStar, _, h | .agg .., _, h | .exists _, _, h | .sub _, _, h | .array _, _, h => by
    cases h

private theorem evalExpr_bnInListStep (hlaws : InListFnLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (e : Expr) :
    evalExpr db S grp (bnInListStep e) = evalExpr db S grp e := by
  cases e with
  | fn name args =>
    cases args with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => rfl
      | cons arg2 rest2 =>
        cases rest2 with
        | cons _ _ => simp [bnInListStep]
        | nil =>
          cases arg2 with
          | array ys =>
            simp only [bnInListStep]
            split
            · rename_i hname
              have hfn : ∀ (vx : Option α) (vys : List (Option α)),
                  Scalar.evalFn name [vx, some (Scalar.nullableList vys)] = inListCell vx vys := by
                simp only [Bool.or_eq_true, beq_iff_eq] at hname
                rcases hname with rfl | rfl
                · exact hlaws.cypherIn_array
                · exact hlaws.pgAnyEq_array
              have hdedup := bnInListCell_dedup db S grp (evalExpr db S grp x) ys
              cases hd : bnDedupExprs ys with
              | nil =>
                rw [hd] at hdedup
                simp only [evalExpr, evalValues, hfn, ← hdedup, inListCell, Scalar.ofLit_bool]
              | cons c rest =>
                cases rest with
                | nil =>
                  rw [hd] at hdedup
                  simp only [evalExpr, evalValues, hfn, ← hdedup, bnInListCell_single]
                | cons c2 rest2 =>
                  rw [hd] at hdedup
                  simp only [evalExpr, evalValues, hfn]
                  exact hdedup
            · rfl
          | _ => rfl
  | or a b =>
    simp only [bnInListStep]
    cases hl : bnLeftmostEqLhs a with
    | none => rfl
    | some x =>
      dsimp only
      cases he : bnExtractEqOr x (.or a b) with
      | none => rfl
      | some rhs =>
        dsimp only
        rw [bnEvalExpr_rebuildEqOr, bnInListCell_dedup, ← bnExtractEqOr_eval db S grp x (.or a b) rhs he]
  | _ => rfl

/-- **`inListSimplify_sound`**: `IN`-list and OR-of-equalities normalization preserves
`evalQuery db` under `InListFnLaws α`. -/
theorem inListSimplify_sound (hlaws : InListFnLaws α) (db : Tables α) (q : Query) :
    evalQuery db (inListSimplify q) = evalQuery db q :=
  evalSelect_bnMapSelect (evalExpr_bnInListStep hlaws db) (fun _ _ _ => rfl) [] q

end InListSound

end CypherLean.Sql
