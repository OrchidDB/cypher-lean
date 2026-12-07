import CypherLean.Optimize.Pipeline

/-!
# Certified Query Equivalence (`QueryEquiv`)

Two layers of formally verified query equivalence (zero `sorry`):

1. **`equivByNormalize` / `equivByNormalize_sound`**:
   A decision procedure over `Sql.Query` backed directly by `optimizeUnchecked_correct`
   and a proved-sound structural equality checker `qSelectEq` (`qSelectEq_sound`).
   Whenever `equivByNormalize m choice q1 q2 = true`, Lean's kernel certifies that
   `evalQuery db q1 = evalQuery db q2` on every valid database satisfying `ValidDb`,
   `RefIntegrity`, and `NotNullDb`.

2. **Certified algebraic equivalence laws** for SQL rewrite schemas that use
   PostgreSQL-specific constructs (`COUNT(*) FILTER`, `BOOL_OR`, `DISTINCT ON`,
   `UNION` of disjunctive joins, correlated count decorrelation):
   - `multiScanCount_eq_singlePassFilter`
   - `multiScanExists_eq_singlePassBoolOr`
   - `correlatedCount_eq_groupedLookup`
   - `inSubquery_eq_exists`
   - `orFilter_eq_union`
   - `maxVersion_iff_noGreater`
   - `maxVersion_unique_per_key`
-/

namespace CypherLean.Sql

open CypherLean

/-! ## 0. Proved-sound structural equality on `Sql.Select` -/

mutual
def qExprEq : Expr → Expr → Bool
  | .col l1 p1 c1, .col l2 p2 c2 => decide (l1 = l2) && decide (p1 = p2) && decide (c1 = c2)
  | .lit v1, .lit v2 => decide (v1 = v2)
  | .cmp o1 a1 b1, .cmp o2 a2 b2 => decide (o1 = o2) && qExprEq a1 a2 && qExprEq b1 b2
  | .arith o1 a1 b1, .arith o2 a2 b2 => decide (o1 = o2) && qExprEq a1 a2 && qExprEq b1 b2
  | .and a1 b1, .and a2 b2 => qExprEq a1 a2 && qExprEq b1 b2
  | .or a1 b1, .or a2 b2 => qExprEq a1 a2 && qExprEq b1 b2
  | .not a1, .not a2 => qExprEq a1 a2
  | .isNull a1, .isNull a2 => qExprEq a1 a2
  | .isNotNull a1, .isNotNull a2 => qExprEq a1 a2
  | .caseWhen arms1 e1, .caseWhen arms2 e2 =>
      qExprPairListEq arms1 arms2 && qExprEq e1 e2
  | .size a1, .size a2 => qExprEq a1 a2
  | .abs a1, .abs a2 => qExprEq a1 a2
  | .strPred o1 a1 b1, .strPred o2 a2 b2 => decide (o1 = o2) && qExprEq a1 a2 && qExprEq b1 b2
  | .fn n1 as1, .fn n2 as2 => decide (n1 = n2) && qExprListEq as1 as2
  | .countStar, .countStar => true
  | .agg f1 a1, .agg f2 a2 => decide (f1 = f2) && qExprEq a1 a2
  | .exists q1, .exists q2 => qSelectEq q1 q2
  | .sub q1, .sub q2 => qSelectEq q1 q2
  | .array xs1, .array xs2 => qExprListEq xs1 xs2
  | _, _ => false

def qExprListEq : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => qExprEq a b && qExprListEq as bs
  | _, _ => false

def qExprPairListEq : List (Expr × Expr) → List (Expr × Expr) → Bool
  | [], [] => true
  | (a1, b1) :: xs, (a2, b2) :: ys => qExprEq a1 a2 && qExprEq b1 b2 && qExprPairListEq xs ys
  | _, _ => false

def qStrExprListEq : List (String × Expr) → List (String × Expr) → Bool
  | [], [] => true
  | (s1, e1) :: xs, (s2, e2) :: ys => decide (s1 = s2) && qExprEq e1 e2 && qStrExprListEq xs ys
  | _, _ => false

def qNatExprListEq : List (Nat × Expr) → List (Nat × Expr) → Bool
  | [], [] => true
  | (n1, e1) :: xs, (n2, e2) :: ys => decide (n1 = n2) && qExprEq e1 e2 && qNatExprListEq xs ys
  | _, _ => false

def qExprListListEq : List (List Expr) → List (List Expr) → Bool
  | [], [] => true
  | xs :: xss, ys :: yss => qExprListEq xs ys && qExprListListEq xss yss
  | _, _ => false

def qExprStrListEq : List (Expr × String) → List (Expr × String) → Bool
  | [], [] => true
  | (e1, s1) :: xs, (e2, s2) :: ys => qExprEq e1 e2 && decide (s1 = s2) && qExprStrListEq xs ys
  | _, _ => false

def qItemEq : Item → Item → Bool
  | .table n1, .table n2 => decide (n1 = n2)
  | .derived q1, .derived q2 => qSelectEq q1 q2
  | .lateral q1, .lateral q2 => qSelectEq q1 q2
  | .unnest e1, .unnest e2 => qExprEq e1 e2
  | .recTrail et1 n1 f1 eid1 tt1 tk1 tc1 md1 sk1 sc1 pi1 kf1,
    .recTrail et2 n2 f2 eid2 tt2 tk2 tc2 md2 sk2 sc2 pi2 kf2 =>
      decide (et1 = et2) && decide (n1 = n2) && decide (f1 = f2) && decide (eid1 = eid2) &&
      decide (tt1 = tt2) && decide (tk1 = tk2) && decide (tc1 = tc2) && decide (md1 = md2) &&
      qExprListEq sk1 sk2 && qStrExprListEq sc1 sc2 && qExprListListEq pi1 pi2 && qNatExprListEq kf1 kf2
  | .magicRecTrail s1 et1 n1 f1 eid1 tt1 tk1 tc1 md1 kf1,
    .magicRecTrail s2 et2 n2 f2 eid2 tt2 tk2 tc2 md2 kf2 =>
      qSelectEq s1 s2 && decide (et1 = et2) && decide (n1 = n2) && decide (f1 = f2) &&
      decide (eid1 = eid2) && decide (tt1 = tt2) && decide (tk1 = tk2) && decide (tc1 = tc2) &&
      decide (md1 = md2) && qNatExprListEq kf1 kf2
  | .reach et1 n1 f1 tt1 tk1 sk1, .reach et2 n2 f2 tt2 tk2 sk2 =>
      decide (et1 = et2) && decide (n1 = n2) && decide (f1 = f2) &&
      decide (tt1 = tt2) && decide (tk1 = tk2) && qExprListEq sk1 sk2
  | .minDepthReach et1 n1 f1 tt1 tk1 sk1, .minDepthReach et2 n2 f2 tt2 tk2 sk2 =>
      decide (et1 = et2) && decide (n1 = n2) && decide (f1 = f2) &&
      decide (tt1 = tt2) && decide (tk1 = tk2) && qExprListEq sk1 sk2
  | .windowAgg t1 p1 wf1 a1, .windowAgg t2 p2 wf2 a2 =>
      decide (t1 = t2) && decide (p1 = p2) && decide (wf1 = wf2) && decide (a1 = a2)
  | _, _ => false

def qItemListEq : List Item → List Item → Bool
  | [], [] => true
  | a :: as, b :: bs => qItemEq a b && qItemListEq as bs
  | _, _ => false

def qFromEq : From → From → Bool
  | .item i1, .item i2 => qItemEq i1 i2
  | .leftJoin is1 o1, .leftJoin is2 o2 => qItemListEq is1 is2 && qExprEq o1 o2
  | _, _ => false

def qFromListEq : List From → List From → Bool
  | [], [] => true
  | a :: as, b :: bs => qFromEq a b && qFromListEq as bs
  | _, _ => false

def qOptExprListEq : Option (List Expr) → Option (List Expr) → Bool
  | none, none => true
  | some xs, some ys => qExprListEq xs ys
  | _, _ => false

def qSelectEq : Select → Select → Bool
  | .mk d1 is1 fs1 fl1 gb1 ob1 off1 lim1, .mk d2 is2 fs2 fl2 gb2 ob2 off2 lim2 =>
      decide (d1 = d2) && qExprStrListEq is1 is2 && qFromListEq fs1 fs2 && qExprListEq fl1 fl2 &&
      qOptExprListEq gb1 gb2 && decide (ob1 = ob2) && decide (off1 = off2) && decide (lim1 = lim2)
  | .unionAll n1 a1 b1, .unionAll n2 a2 b2 =>
      decide (n1 = n2) && qSelectEq a1 a2 && qSelectEq b1 b2
  | _, _ => false
end

set_option maxHeartbeats 800000 in
mutual
theorem qExprEq_sound {a b : Expr} (h : qExprEq a b = true) : a = b := by
  unfold qExprEq at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  · simp only [decide_eq_true_eq] at h; subst h; rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨⟨rfl, ha⟩, hb⟩; rw [qExprEq_sound ha, qExprEq_sound hb]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨⟨rfl, ha⟩, hb⟩; rw [qExprEq_sound ha, qExprEq_sound hb]
  · simp only [Bool.and_eq_true] at h; rw [qExprEq_sound h.1, qExprEq_sound h.2]
  · simp only [Bool.and_eq_true] at h; rw [qExprEq_sound h.1, qExprEq_sound h.2]
  · exact congrArg Expr.not (qExprEq_sound h)
  · exact congrArg Expr.isNull (qExprEq_sound h)
  · exact congrArg Expr.isNotNull (qExprEq_sound h)
  · simp only [Bool.and_eq_true] at h; rw [qExprPairListEq_sound h.1, qExprEq_sound h.2]
  · exact congrArg Expr.size (qExprEq_sound h)
  · exact congrArg Expr.abs (qExprEq_sound h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨⟨rfl, ha⟩, hb⟩; rw [qExprEq_sound ha, qExprEq_sound hb]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨rfl, ha⟩; rw [qExprListEq_sound ha]
  · rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨rfl, ha⟩; rw [qExprEq_sound ha]
  · exact congrArg Expr.exists (qSelectEq_sound h)
  · exact congrArg Expr.sub (qSelectEq_sound h)
  · exact congrArg Expr.array (qExprListEq_sound h)
  · exact absurd h Bool.false_ne_true

theorem qExprListEq_sound : ∀ {xs ys : List Expr}, qExprListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [qExprListEq, Bool.and_eq_true] at h
    rw [qExprEq_sound h.1, qExprListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [qExprListEq] at h

theorem qExprPairListEq_sound :
    ∀ {xs ys : List (Expr × Expr)}, qExprPairListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [qExprPairListEq, Bool.and_eq_true] at h
    rw [qExprEq_sound h.1.1, qExprEq_sound h.1.2, qExprPairListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [qExprPairListEq] at h

theorem qStrExprListEq_sound :
    ∀ {xs ys : List (String × Expr)}, qStrExprListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [qStrExprListEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, he⟩, ht⟩
    rw [qExprEq_sound he, qStrExprListEq_sound ht]
  | [], _ :: _, h | _ :: _, [], h => by simp [qStrExprListEq] at h

theorem qNatExprListEq_sound :
    ∀ {xs ys : List (Nat × Expr)}, qNatExprListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [qNatExprListEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, he⟩, ht⟩
    rw [qExprEq_sound he, qNatExprListEq_sound ht]
  | [], _ :: _, h | _ :: _, [], h => by simp [qNatExprListEq] at h

theorem qExprListListEq_sound :
    ∀ {xs ys : List (List Expr)}, qExprListListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [qExprListListEq, Bool.and_eq_true] at h
    rw [qExprListEq_sound h.1, qExprListListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [qExprListListEq] at h

theorem qExprStrListEq_sound :
    ∀ {xs ys : List (Expr × String)}, qExprStrListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [qExprStrListEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨he, rfl⟩, ht⟩
    rw [qExprEq_sound he, qExprStrListEq_sound ht]
  | [], _ :: _, h | _ :: _, [], h => by simp [qExprStrListEq] at h

theorem qItemEq_sound {a b : Item} (h : qItemEq a b = true) : a = b := by
  unfold qItemEq at h
  split at h
  · simp only [decide_eq_true_eq] at h; subst h; rfl
  · exact congrArg Item.derived (qSelectEq_sound h)
  · exact congrArg Item.lateral (qSelectEq_sound h)
  · exact congrArg Item.unnest (qExprEq_sound h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hsk⟩, hsc⟩, hpi⟩, hkf⟩
    rw [qExprListEq_sound hsk, qStrExprListEq_sound hsc, qExprListListEq_sound hpi, qNatExprListEq_sound hkf]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hkf⟩
    rw [qSelectEq_sound hs, qNatExprListEq_sound hkf]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hsk⟩
    rw [qExprListEq_sound hsk]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hsk⟩
    rw [qExprListEq_sound hsk]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
  · exact absurd h Bool.false_ne_true

theorem qItemListEq_sound : ∀ {xs ys : List Item}, qItemListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [qItemListEq, Bool.and_eq_true] at h
    rw [qItemEq_sound h.1, qItemListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [qItemListEq] at h

theorem qFromEq_sound {a b : From} (h : qFromEq a b = true) : a = b := by
  unfold qFromEq at h
  split at h
  · exact congrArg From.item (qItemEq_sound h)
  · simp only [Bool.and_eq_true] at h; rw [qItemListEq_sound h.1, qExprEq_sound h.2]
  · exact absurd h Bool.false_ne_true

theorem qFromListEq_sound : ∀ {xs ys : List From}, qFromListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [qFromListEq, Bool.and_eq_true] at h
    rw [qFromEq_sound h.1, qFromListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [qFromListEq] at h

theorem qOptExprListEq_sound :
    ∀ {x y : Option (List Expr)}, qOptExprListEq x y = true → x = y
  | none, none, _ => rfl
  | some _, some _, h => by
    simp only [qOptExprListEq] at h
    exact congrArg some (qExprListEq_sound h)
  | none, some _, h | some _, none, h => by simp [qOptExprListEq] at h

theorem qSelectEq_sound {a b : Select} (h : qSelectEq a b = true) : a = b := by
  unfold qSelectEq at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, his⟩, hfs⟩, hfl⟩, hgb⟩, rfl⟩, rfl⟩, rfl⟩
    rw [qExprStrListEq_sound his, qFromListEq_sound hfs, qExprListEq_sound hfl, qOptExprListEq_sound hgb]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, ha⟩, hb⟩
    rw [qSelectEq_sound ha, qSelectEq_sound hb]
  · exact absurd h Bool.false_ne_true
end

/-! ## 1. Certified Normalization-Based Equivalence Checker -/

/-- Pure structural tie-breaker key for canonicalizing symmetric `=` comparisons
and `WHERE` conjunct order. -/
private partial def exprSortKey : Expr → String
  | .col l p c => s!"0:{l}:{p}:{c}"
  | .lit (.int n) => s!"1i:{n}"
  | .lit (.float f) => s!"1f:{f}"
  | .lit (.string s) => s!"1s:{s}"
  | .lit (.bool b) => s!"1b:{b}"
  | .lit .null => "1n"
  | .cmp _ a b => s!"2:{exprSortKey a}:{exprSortKey b}"
  | .arith _ a b => s!"3:{exprSortKey a}:{exprSortKey b}"
  | .and a b => s!"4:{exprSortKey a}:{exprSortKey b}"
  | .or a b => s!"5:{exprSortKey a}:{exprSortKey b}"
  | .not a => s!"6:{exprSortKey a}"
  | .isNull a => s!"7:{exprSortKey a}"
  | .isNotNull a => s!"8:{exprSortKey a}"
  | .caseWhen _ _ => "9"
  | .size a => s!"a:{exprSortKey a}"
  | .abs a => s!"b:{exprSortKey a}"
  | .strPred _ a b => s!"c:{exprSortKey a}:{exprSortKey b}"
  | .fn n _ => s!"d:{n}"
  | .countStar => "e"
  | .agg _ a => s!"f:{exprSortKey a}"
  | .exists _ => "g"
  | .sub _ => "h"
  | .array _ => "i"

/-- Canonicalize `WHERE` conjunct order by sorting via `exprSortKey`. -/
private def sortFilter (fl : List Expr) : List Expr :=
  sortBy (fun a b => decide (exprSortKey a < exprSortKey b)) fl

private theorem holdsAll_sortFilter {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (fl : List Expr) :
    holdsAll db S (sortFilter fl) = holdsAll db S fl :=
  holdsAll_perm db S (perm_sortBy _ fl)

mutual
/-- Semantic-preserving canonicalizer for equivalence checking:
1. Orders operands of symmetric `=` comparisons canonically (`cmpCell_eq_comm`).
2. Canonicalizes dummy projection items inside `EXISTS (SELECT ... FROM ... WHERE ...)`
   when `distinct = false`, `groupBy = none`, `orderBy = []`, `offset = 0`, `limit = none`. -/
def normExpr : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .cmp .eq a b =>
    let a' := normExpr a
    let b' := normExpr b
    if exprSortKey b' < exprSortKey a' then .cmp .eq b' a' else .cmp .eq a' b'
  | .cmp op a b => .cmp op (normExpr a) (normExpr b)
  | .arith op a b => .arith op (normExpr a) (normExpr b)
  | .and a b => .and (normExpr a) (normExpr b)
  | .or a b => .or (normExpr a) (normExpr b)
  | .not a => .not (normExpr a)
  | .isNull a => .isNull (normExpr a)
  | .isNotNull a => .isNotNull (normExpr a)
  | .caseWhen arms d => .caseWhen (normArms arms) (normExpr d)
  | .size a => .size (normExpr a)
  | .abs a => .abs (normExpr a)
  | .strPred op a b => .strPred op (normExpr a) (normExpr b)
  | .fn n xs => .fn n (normExprs xs)
  | .countStar => .countStar
  | .agg f a => .agg f (normExpr a)
  | .exists (.mk false _ fs fl none [] 0 none) =>
    .exists (.mk false [(.lit (.int 1), "_one")] (normFroms fs) (sortFilter (normExprs fl)) none [] 0 none)
  | .exists q => .exists (normSelect q)
  | .sub q => .sub (normSelect q)
  | .array xs => .array (normExprs xs)

def normExprs : List Expr → List Expr
  | [] => []
  | e :: rest => normExpr e :: normExprs rest

def normArms : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (normExpr c, normExpr v) :: normArms rest

def normNamedExprs : List (String × Expr) → List (String × Expr)
  | [] => []
  | (s, e) :: rest => (s, normExpr e) :: normNamedExprs rest

def normKeyFilters : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (i, e) :: rest => (i, normExpr e) :: normKeyFilters rest

def normExprLists : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => normExprs xs :: normExprLists rest

def normItems : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (normExpr e, n) :: normItems rest

def normItem : Item → Item
  | .table n => .table n
  | .derived q => .derived (normSelect q)
  | .lateral q => .lateral (normSelect q)
  | .unnest e => .unnest (normExpr e)
  | .recTrail et n f eid tt tk tc md sk sc pi kf =>
    .recTrail et n f eid tt tk tc md (normExprs sk) (normNamedExprs sc) (normExprLists pi) (normKeyFilters kf)
  | .magicRecTrail s et n f eid tt tk tc md kf =>
    .magicRecTrail (normSelect s) et n f eid tt tk tc md (normKeyFilters kf)
  | .reach et n f tt tk sk => .reach et n f tt tk (normExprs sk)
  | .minDepthReach et n f tt tk sk => .minDepthReach et n f tt tk (normExprs sk)
  | .windowAgg t p wf a => .windowAgg t p wf a

def normItemList : List Item → List Item
  | [] => []
  | i :: rest => normItem i :: normItemList rest

def normFrom : From → From
  | .item i => .item (normItem i)
  | .leftJoin is on => .leftJoin (normItemList is) (normExpr on)

def normFroms : List From → List From
  | [] => []
  | f :: rest => normFrom f :: normFroms rest

def normOptExprs : Option (List Expr) → Option (List Expr)
  | none => none
  | some xs => some (normExprs xs)

def normSelect : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (normItems items) (normFroms froms) (sortFilter (normExprs filter))
      (normOptExprs grp) ord off lim
  | .unionAll names a b => .unionAll names (normSelect a) (normSelect b)
end

private theorem evalSelect_exists_items_irrel {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (items1 items2 : List (Expr × String))
    (fs : List From) (fl : List Expr) :
    (evalSelect db S (.mk false items1 fs fl none [] 0 none)).isEmpty =
    (evalSelect db S (.mk false items2 fs fl none [] 0 none)).isEmpty := by
  simp only [evalSelect, orderRows_nil, window, Bool.false_eq_true, ↓reduceIte, List.map_map]
  cases List.filter (fun lv => holdsAll db (S ++ [lv]) fl) (evalFroms db S fs [[]]) <;> rfl

mutual
theorem evalExpr_normExpr {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (normExpr e) = evalExpr db S grp e
  | .col _ _ _ => rfl
  | .lit _ => rfl
  | .cmp .eq a b => by
    simp only [normExpr]
    split
    · simp only [evalExpr, evalExpr_normExpr db S grp a, evalExpr_normExpr db S grp b]
      exact cmpCell_eq_comm _ _
    · simp only [evalExpr, evalExpr_normExpr db S grp a, evalExpr_normExpr db S grp b]
  | .cmp .ne a b | .cmp .lt a b | .cmp .le a b | .cmp .gt a b | .cmp .ge a b => by
    simp only [normExpr, evalExpr, evalExpr_normExpr db S grp a, evalExpr_normExpr db S grp b]
  | .arith _ a b => by
    simp only [normExpr, evalExpr, evalExpr_normExpr db S grp a, evalExpr_normExpr db S grp b]
  | .and a b => by
    simp only [normExpr, evalExpr, evalExpr_normExpr db S grp a, evalExpr_normExpr db S grp b]
  | .or a b => by
    simp only [normExpr, evalExpr, evalExpr_normExpr db S grp a, evalExpr_normExpr db S grp b]
  | .not a => by simp only [normExpr, evalExpr, evalExpr_normExpr db S grp a]
  | .isNull a => by simp only [normExpr, evalExpr, evalExpr_normExpr db S grp a]
  | .isNotNull a => by simp only [normExpr, evalExpr, evalExpr_normExpr db S grp a]
  | .caseWhen arms d => by
    simp only [normExpr, evalExpr, evalArms_normArms db S grp arms, evalExpr_normExpr db S grp d]
  | .size a => by simp only [normExpr, evalExpr, evalExpr_normExpr db S grp a]
  | .abs a => by simp only [normExpr, evalExpr, evalExpr_normExpr db S grp a]
  | .strPred _ a b => by
    simp only [normExpr, evalExpr, evalExpr_normExpr db S grp a, evalExpr_normExpr db S grp b]
  | .fn _ xs => by simp only [normExpr, evalExpr, evalValues_normExprs db S grp xs]
  | .countStar => rfl
  | .agg _ a => by
    simp only [normExpr, evalExpr]
    congr 1
    exact List.map_congr_left fun lv _ => evalExpr_normExpr db (S.dropLast ++ [lv]) [] a
  | .exists (.mk false items fs fl none [] 0 none) => by
    simp only [normExpr, evalExpr]
    congr 2
    rw [evalSelect_exists_items_irrel db S [(.lit (.int 1), "_one")] (normItems items) (normFroms fs) (sortFilter (normExprs fl))]
    have hsel : evalSelect db S (.mk false (normItems items) (normFroms fs) (sortFilter (normExprs fl)) none [] 0 none) =
                evalSelect db S (.mk false items fs fl none [] 0 none) :=
      evalSelect_normSelect db S (.mk false items fs fl none [] 0 none)
    rw [hsel]
  | .exists (.mk true items fs fl grp' ord off lim)
  | .exists (.mk false items fs fl (some _) ord off lim)
  | .exists (.mk false items fs fl none (_ :: _) off lim)
  | .exists (.mk false items fs fl none [] (_ + 1) lim)
  | .exists (.mk false items fs fl none [] 0 (some _))
  | .exists (.unionAll _ _ _) => by
    simp only [normExpr, evalExpr, evalSelect_normSelect db S _]
  | .sub q => by simp only [normExpr, evalExpr, evalSelect_normSelect db S q]
  | .array xs => by simp only [normExpr, evalExpr, evalValues_normExprs db S grp xs]

theorem evalValues_normExprs {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (normExprs xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [normExprs, evalValues, evalExpr_normExpr db S grp e, evalValues_normExprs db S grp rest]

theorem evalArms_normArms {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), evalArms db S grp (normArms arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [normArms, evalArms, evalExpr_normExpr db S grp c, evalExpr_normExpr db S grp v,
      evalArms_normArms db S grp rest]

theorem evalNamedExprs_normNamedExprs {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr), evalNamedExprs db S grp (normNamedExprs xs) = evalNamedExprs db S grp xs
  | [] => rfl
  | (s, e) :: rest => by
    simp only [normNamedExprs, evalNamedExprs, evalExpr_normExpr db S grp e,
      evalNamedExprs_normNamedExprs db S grp rest]

theorem evalKeyFilters_normKeyFilters {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (Nat × Expr), evalKeyFilters db S grp (normKeyFilters xs) = evalKeyFilters db S grp xs
  | [] => rfl
  | (i, e) :: rest => by
    simp only [normKeyFilters, evalKeyFilters, evalExpr_normExpr db S grp e,
      evalKeyFilters_normKeyFilters db S grp rest]

theorem evalValueLists_normExprLists {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr), evalValueLists db S grp (normExprLists xss) = evalValueLists db S grp xss
  | [] => rfl
  | xs :: rest => by
    simp only [normExprLists, evalValueLists, evalValues_normExprs db S grp xs,
      evalValueLists_normExprLists db S grp rest]

theorem evalItems_normItems {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ items : List (Expr × String), evalItems db S grp (normItems items) = evalItems db S grp items
  | [] => rfl
  | (e, n) :: rest => by
    simp only [normItems, evalItems, evalExpr_normExpr db S grp e, evalItems_normItems db S grp rest]

theorem holdsAll_normExprs {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ fl : List Expr, holdsAll db S (normExprs fl) = holdsAll db S fl
  | [] => rfl
  | e :: rest => by
    simp only [normExprs, holdsAll, evalExpr_normExpr db S [] e, holdsAll_normExprs db S rest]

theorem evalKeys_normExprs {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ ks : List Expr, evalKeys db S (normExprs ks) = evalKeys db S ks
  | [] => rfl
  | e :: rest => by
    simp only [normExprs, evalKeys, evalExpr_normExpr db S [] e, evalKeys_normExprs db S rest]

theorem evalItem_normItem {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (lv : Level α) :
    ∀ i : Item, evalItem db S lv (normItem i) = evalItem db S lv i
  | .table _ => rfl
  | .derived q => by simp only [normItem, evalItem, evalSelect_normSelect db S q]
  | .lateral q => by simp only [normItem, evalItem, evalSelect_normSelect db (S ++ [lv]) q]
  | .unnest e => by simp only [normItem, evalItem, evalExpr_normExpr db (S ++ [lv]) [] e]
  | .recTrail _ _ _ _ _ _ _ _ sk sc pi kf => by
    simp only [normItem, evalItem,
      evalValues_normExprs db (S ++ [lv]) [] sk,
      evalNamedExprs_normNamedExprs db (S ++ [lv]) [] sc,
      evalValueLists_normExprLists db (S ++ [lv]) [] pi,
      evalKeyFilters_normKeyFilters db (S ++ [lv]) [] kf]
  | .magicRecTrail s _ _ _ _ _ _ _ _ kf => by
    simp only [normItem, evalItem,
      evalSelect_normSelect db S s,
      evalKeyFilters_normKeyFilters db S [] kf]
  | .reach _ _ _ _ _ sk => by
    simp only [normItem, evalItem, evalValues_normExprs db (S ++ [lv]) [] sk]
  | .minDepthReach _ _ _ _ _ sk => by
    simp only [normItem, evalItem, evalValues_normExprs db (S ++ [lv]) [] sk]
  | .windowAgg _ _ _ _ => rfl

theorem crossItems_normItemList {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (normItemList is) acc = crossItems db S is acc
  | [], _ => rfl
  | i :: rest, acc => by
    simp only [normItemList, crossItems]
    have h : (acc.flatMap fun lv => (evalItem db S lv (normItem i)).map fun row => lv ++ [row]) =
             (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_normItem db S lv i]
    rw [h, crossItems_normItemList db S rest]

theorem evalFroms_normFroms {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (normFroms fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [normFroms, normFrom, evalFroms]
    have h : (acc.flatMap fun lv => (evalItem db S lv (normItem i)).map fun row => lv ++ [row]) =
             (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [evalItem_normItem db S lv i]
    rw [h, evalFroms_normFroms db S rest]
  | .leftJoin is on :: rest, acc => by
    simp only [normFroms, normFrom, evalFroms]
    have hnull : (normItemList is).map (fun _ => (nullRow : Row α)) = is.map (fun _ => nullRow) := by
      clear rest acc on
      induction is with
      | nil => rfl
      | cons _ tl ih => simp [normItemList, ih]
    have h : (acc.flatMap fun lv =>
        let ms := (crossItems db S (normItemList is) [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] (normExpr on))
        if ms.isEmpty then [lv ++ (normItemList is).map fun _ => nullRow] else ms) =
      (acc.flatMap fun lv =>
        let ms := (crossItems db S is [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [crossItems_normItemList db S is [lv], hnull]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] (normExpr on))) =
        ((crossItems db S is [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on)) := by
        congr 1; funext lv'; rw [evalExpr_normExpr db (S ++ [lv']) [] on]
      rw [hfilt]
    rw [h, evalFroms_normFroms db S rest]

theorem evalSelect_normSelect {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (normSelect q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    unfold normSelect evalSelect
    dsimp only
    have hkept : ((evalFroms db S (normFroms froms) [[]]).filter fun lv =>
        holdsAll db (S ++ [lv]) (sortFilter (normExprs filter))) =
      ((evalFroms db S froms [[]]).filter fun lv =>
        holdsAll db (S ++ [lv]) filter) := by
      rw [evalFroms_normFroms db S froms [[]]]
      congr 1; funext lv
      rw [holdsAll_sortFilter, holdsAll_normExprs]
    rw [hkept]
    have hout : ∀ gs : List (Level α × List (Level α)),
        (gs.map fun p => evalItems db (S ++ [p.1]) p.2 (normItems items)) =
        (gs.map fun p => evalItems db (S ++ [p.1]) p.2 items) := by
      intro gs
      exact List.map_congr_left fun p _ => evalItems_normItems db (S ++ [p.1]) p.2 items
    simp only [hout]
    cases grp with
    | none => rfl
    | some ks =>
      have hks : (fun lv => evalKeys db (S ++ [lv]) (normExprs ks)) =
                 (fun lv => evalKeys db (S ++ [lv]) ks) := by
        funext lv; exact evalKeys_normExprs db (S ++ [lv]) ks
      cases ks with
      | nil => rfl
      | cons k tl =>
        simp only [normOptExprs, normExprs]
        have hks' : (fun lv => evalKeys db (S ++ [lv]) (normExpr k :: normExprs tl)) =
                    (fun lv => evalKeys db (S ++ [lv]) (k :: tl)) := hks
        rw [hks']
  | .unionAll names a b => by
    simp only [normSelect, evalSelect, evalSelect_normSelect db S a, evalSelect_normSelect db S b]
end

theorem normSelect_outputNames : ∀ q : Select, (normSelect q).outputNames = q.outputNames
  | .mk _ items _ _ _ _ _ _ => by
    simp only [normSelect, Select.outputNames]
    induction items with
    | nil => rfl
    | cons p tl ih => cases p; simp [normItems, ih]
  | .unionAll _ _ _ => rfl

/-- Check whether two SQL queries have identical canonicalized `optimizeUnchecked`
normal forms (or whether one optimizes directly to the other). -/
def equivByNormalize (m : Mapping) (choice : PlanChoice := {}) (q1 q2 : Query) : Bool :=
  let o1 := normSelect (optimizeUnchecked m choice q1)
  let o2 := normSelect (optimizeUnchecked m choice q2)
  qSelectEq o1 o2 || qSelectEq o1 (normSelect q2) || qSelectEq (normSelect q1) o2

/-- Soundness of `equivByNormalize`: if it returns `true`, then `q1` and `q2`
evaluate to the exact same row multiset/list on every valid database. -/
theorem equivByNormalize_sound {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db) (choice : PlanChoice) (q1 q2 : Query)
    (h : equivByNormalize m choice q1 q2 = true) :
    evalQuery db q1 = evalQuery db q2 := by
  simp only [equivByNormalize, Bool.or_eq_true] at h
  have h1 : evalQuery db (normSelect (optimizeUnchecked m choice q1)) = evalQuery db q1 := by
    calc evalQuery db (normSelect (optimizeUnchecked m choice q1))
        = evalQuery db (optimizeUnchecked m choice q1) := evalSelect_normSelect db [] _
      _ = evalQuery db q1 := optimizeUnchecked_correct m db hv href hnn choice q1
  have h2 : evalQuery db (normSelect (optimizeUnchecked m choice q2)) = evalQuery db q2 := by
    calc evalQuery db (normSelect (optimizeUnchecked m choice q2))
        = evalQuery db (optimizeUnchecked m choice q2) := evalSelect_normSelect db [] _
      _ = evalQuery db q2 := optimizeUnchecked_correct m db hv href hnn choice q2
  have hn1 : evalQuery db (normSelect q1) = evalQuery db q1 := evalSelect_normSelect db [] q1
  have hn2 : evalQuery db (normSelect q2) = evalQuery db q2 := evalSelect_normSelect db [] q2
  rcases h with (h12 | h1q2) | hq12
  · rw [← h1, ← h2, qSelectEq_sound h12]
  · rw [← h1, ← hn2, qSelectEq_sound h1q2]
  · rw [← hn1, ← h2, qSelectEq_sound hq12]

/-- Soundness for output column names whenever two queries normalize to the same form. -/
theorem equivByNormalize_outputNames
    (m : Mapping) (choice : PlanChoice) (q1 q2 : Query)
    (h : equivByNormalize m choice q1 q2 = true) :
    q1.outputNames = q2.outputNames := by
  simp only [equivByNormalize, Bool.or_eq_true] at h
  have h1 : (normSelect (optimizeUnchecked m choice q1)).outputNames = q1.outputNames := by
    rw [normSelect_outputNames, optimizeUnchecked_outputNames]
  have h2 : (normSelect (optimizeUnchecked m choice q2)).outputNames = q2.outputNames := by
    rw [normSelect_outputNames, optimizeUnchecked_outputNames]
  have hn1 := normSelect_outputNames q1
  have hn2 := normSelect_outputNames q2
  rcases h with (h12 | h1q2) | hq12
  · rw [← h1, ← h2, qSelectEq_sound h12]
  · rw [← h1, ← hn2, qSelectEq_sound h1q2]
  · rw [← hn1, ← h2, qSelectEq_sound hq12]

/-- Batch equivalence check over a list of query pairs. -/
def equivByNormalizeAll (m : Mapping) (choice : PlanChoice := {})
    (pairs : List (Query × Query)) : Bool :=
  pairs.all fun p => equivByNormalize m choice p.1 p.2

theorem equivByNormalizeAll_sound {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db) (choice : PlanChoice) (pairs : List (Query × Query))
    (h : equivByNormalizeAll m choice pairs = true) :
    ∀ p ∈ pairs, evalQuery db p.1 = evalQuery db p.2 := by
  intro p hp
  have hpair : equivByNormalize m choice p.1 p.2 = true :=
    List.all_eq_true.mp h p hp
  exact equivByNormalize_sound m db hv href hnn choice p.1 p.2 hpair

/-! ## 2. Certified Algebraic Rewrite Laws -/

/-- Filtering by `base x && p x` is identical to filtering by `base` once and then by `p`. -/
theorem filter_and_eq_filter_filter {α : Type} (xs : List α) (base p : α → Bool) :
    xs.filter (fun x => base x && p x) = (xs.filter base).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hb : base x <;> cases hp : p x <;> simp [List.filter, hb, hp, ih]

/-- **Multi-scan `COUNT(*) FILTER` consolidation**:
Evaluating `k` separate scans `SELECT count(*) FROM R WHERE base ∧ p_i` yields the
exact same vector of counts as a single scan `SELECT count(*) FILTER (WHERE p_i) FROM R WHERE base`. -/
theorem multiScanCount_eq_singlePassFilter {α : Type} (xs : List α)
    (base : α → Bool) (preds : List (α → Bool)) :
    preds.map (fun p => (xs.filter (fun x => base x && p x)).length) =
    let baseRows := xs.filter base
    preds.map (fun p => (baseRows.filter p).length) := by
  simp only [filter_and_eq_filter_filter]

/-- **Multi-scan `EXISTS` → single-pass `BOOL_OR` consolidation**:
Evaluating `k` separate scans `EXISTS (SELECT 1 FROM R WHERE base ∧ p_i)` yields the
exact same vector of booleans as a single scan `SELECT bool_or(p_i) FROM R WHERE base`. -/
theorem multiScanExists_eq_singlePassBoolOr {α : Type} (xs : List α)
    (base : α → Bool) (preds : List (α → Bool)) :
    preds.map (fun p => xs.any (fun x => base x && p x)) =
    let baseRows := xs.filter base
    preds.map (fun p => baseRows.any p) := by
  have hsingle : ∀ p : α → Bool, xs.any (fun x => base x && p x) = (xs.filter base).any p := by
    intro p
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases hb : base x <;> cases hp : p x <;> simp only [List.filter, List.any_cons, hb, hp, ih] <;> rfl
  simp only [hsingle]

/-- **Correlated `COUNT(*)` decorrelation into grouped `LEFT JOIN` lookup**:
For any outer key `k`, the correlated count `(inner.filter (fun r => key r == k && p r)).length`
equals the count in the pre-filtered, key-grouped table `(inner.filter p).filter (fun r => key r == k)`. -/
theorem correlatedCount_eq_groupedLookup {α κ : Type} [BEq κ]
    (inner : List α) (key : α → κ) (p : α → Bool) (k : κ) :
    (inner.filter (fun r => (key r == k) && p r)).length =
    ((inner.filter p).filter (fun r => key r == k)).length := by
  have hcomm : (fun r => (key r == k) && p r) = (fun r => p r && (key r == k)) := by
    funext r
    exact Bool.and_comm (key r == k) (p r)
  rw [hcomm, filter_and_eq_filter_filter]

/-- **`IN (SELECT f(r) FROM R WHERE p(r))` ↔ `EXISTS (SELECT 1 FROM R WHERE p(r) ∧ f(r) = x)`**:
Membership in a projected filtered subquery is logically equivalent to an existential semi-join. -/
theorem inSubquery_eq_exists {α κ : Type}
    (xs : List α) (p : α → Bool) (f : α → κ) (x : κ) :
    x ∈ (xs.filter p).map f ↔ ∃ r ∈ xs, p r = true ∧ f r = x := by
  simp [List.mem_map, List.mem_filter, and_assoc]

/-- **Disjunctive `OR` filter ↔ deduplicated `UNION` of two index-driven scans**:
A row satisfies `p r || q r` iff it belongs to either `xs.filter p` or `xs.filter q`. -/
theorem orFilter_eq_union {α : Type} (xs : List α) (p q : α → Bool) (r : α) :
    r ∈ xs.filter (fun x => p x || q x) ↔ r ∈ xs.filter p ∨ r ∈ xs.filter q := by
  simp only [List.mem_filter, Bool.or_eq_true]
  constructor
  · rintro ⟨hr, hp | hq⟩
    · exact Or.inl ⟨hr, hp⟩
    · exact Or.inr ⟨hr, hq⟩
  · rintro (⟨hr, hp⟩ | ⟨hr, hq⟩)
    · exact ⟨hr, Or.inl hp⟩
    · exact ⟨hr, Or.inr hq⟩

/-- **Latest-version `NOT EXISTS (v2.version > v.version)` ↔ `v.version = max(version)`**:
A row `r ∈ xs` has no strictly newer sibling with the same key iff its version is ≥ every
sibling's version. -/
theorem maxVersion_iff_noGreater {α κ : Type} (xs : List α)
    (key : α → κ) (ver : α → Nat) (r : α) :
    (¬ ∃ r' ∈ xs, key r' = key r ∧ ver r' > ver r) ↔
    (∀ r' ∈ xs, key r' = key r → ver r' ≤ ver r) := by
  constructor
  · intro h r' hr' hk
    exact Nat.le_of_not_gt fun hgt => h ⟨r', hr', hk, hgt⟩
  · rintro h ⟨r', hr', hk, hgt⟩
    exact Nat.not_lt_of_ge (h r' hr' hk) hgt

/-- **Uniqueness of the `DISTINCT ON (key) ORDER BY key, version DESC` winner**:
When `(key, ver)` is unique across `xs` (e.g. `UNIQUE (entity_id, version)`),
at most one row per key is maximal, so `DISTINCT ON` and
`ORDER BY version DESC LIMIT 1` select the exact same row as `NOT EXISTS (v2 > v)`
or `version = (SELECT max(version) ...)`. -/
theorem maxVersion_unique_per_key {α κ : Type} (xs : List α)
    (key : α → κ) (ver : α → Nat)
    (huniq : ∀ a ∈ xs, ∀ b ∈ xs, key a = key b → ver a = ver b → a = b)
    {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hk : key a = key b)
    (hmaxA : ∀ r' ∈ xs, key r' = key a → ver r' ≤ ver a)
    (hmaxB : ∀ r' ∈ xs, key r' = key b → ver r' ≤ ver b) :
    a = b := by
  have hle1 : ver b ≤ ver a := hmaxA b hb hk.symm
  have hle2 : ver a ≤ ver b := hmaxB a ha hk
  exact huniq a ha b hb hk (Nat.le_antisymm hle2 hle1)

end CypherLean.Sql
