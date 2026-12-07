import CypherLean.Sql

/-!
# Catalog-Based Materialized View Matching & Residual Query Rewriting (`mat.mv-rewrite`)

Given a catalog `mvs : List MvDef` of materialized views whose tables in `db` hold
the exact rows of their defining queries (`MvCatalogValid mvs db`), `rewriteWithMvs`
rewrites a SQL query `q` against the first matching materialized view, supporting:

1. **Exact MV match**: `q` syntactically matches `mv.query` (with distinct output
   column names) → `SELECT c₁, ..., cₖ FROM mv.name`.
2. **Residual filter match**: `q` is an ungrouped `Select` over the same `froms` as
   a plain ungrouped `mv.query` (no `DISTINCT`, `ORDER BY`, `OFFSET`, `LIMIT`),
   `mv.query`'s `WHERE` conjuncts are a subset of `q`'s `WHERE` conjuncts, and all
   expressions needed by `q`'s residual `WHERE` and `SELECT` items are expressible
   over `mv.query`'s projected columns →
   `SELECT <remapped items> FROM mv.name WHERE <remapped residual conjuncts>`.
3. **Residual aggregate / rollup match**: `q` is a grouped `Select` over the same
   `froms` and `WHERE` as a grouped `mv.query` whose grouping keys are a superset of
   `q`'s grouping keys, rolling up finer-grained partial aggregates into a coarser
   `GROUP BY` (`COUNT(*)` → `SUM`, `COUNT(e)` → `SUM`, `SUM(e)` → `SUM`,
   `MIN(e)` → `MIN`, `MAX(e)` → `MAX`).

All theorems are proved with zero `sorry`:
- `rewriteWithMvs_outputNames`: `(rewriteWithMvs mvs q).outputNames = q.outputNames`
- `mv_tryExactMatch_sound` & `mv_tryFilterMatch_sound`: unconditional under `MvCatalogValid`
- `mv_tryRollupMatch_sound` & `rewriteWithMvs_sound`: sound under `MvCatalogValid` and `MvRollupLaws`
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-! ## 1. Catalog Definitions & Rollup Laws -/

/-- A declared materialized view in the catalog: its materialized table name and
its defining SQL query. -/
structure MvDef where
  name : String
  query : Sql.Query

/-- Semantic validity of a materialized view catalog against a database `db`:
each MV table in `db` holds the exact rows produced by its defining query. -/
def MvCatalogValid {α : Type} [Scalar α] [DecidableEq α]
    (mvs : List MvDef) (db : Tables α) : Prop :=
  ∀ mv ∈ mvs, db mv.name = (Sql.evalQuery db mv.query).map Sql.lookupCell

/-- Algebraic laws required for rolling up partial aggregates (`COUNT`, `SUM`, `MIN`, `MAX`)
from a finer-grained materialized view into a coarser `GROUP BY`. -/
class MvRollupLaws (α : Type) [Scalar α] where
  sum_ofNat : ∀ ns : List Nat, Scalar.sum (ns.map (Scalar.ofNat (α := α))) = Scalar.ofNat ns.sum
  sum_flatten : ∀ xss : List (List α), Scalar.sum (xss.map Scalar.sum) = Scalar.sum xss.flatten
  sum_perm : ∀ {xs ys : List α}, xs.Perm ys → Scalar.sum xs = Scalar.sum ys
  min_flatten : ∀ xss : List (List α), Scalar.min (xss.filterMap Scalar.min) = Scalar.min xss.flatten
  min_perm : ∀ {xs ys : List α}, xs.Perm ys → Scalar.min xs = Scalar.min ys
  max_flatten : ∀ xss : List (List α), Scalar.max (xss.filterMap Scalar.max) = Scalar.max xss.flatten
  max_perm : ∀ {xs ys : List α}, xs.Perm ys → Scalar.max xs = Scalar.max ys

/-! ## 2. Sound Structural Equality on SQL IR -/

mutual
private def mv_exprEq : Sql.Expr → Sql.Expr → Bool
  | .col l1 p1 c1, .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2
  | .lit v1, .lit v2 => v1 == v2
  | .cmp o1 a1 b1, .cmp o2 a2 b2 => o1 == o2 && mv_exprEq a1 a2 && mv_exprEq b1 b2
  | .arith o1 a1 b1, .arith o2 a2 b2 => o1 == o2 && mv_exprEq a1 a2 && mv_exprEq b1 b2
  | .and a1 b1, .and a2 b2 => mv_exprEq a1 a2 && mv_exprEq b1 b2
  | .or a1 b1, .or a2 b2 => mv_exprEq a1 a2 && mv_exprEq b1 b2
  | .not a1, .not a2 => mv_exprEq a1 a2
  | .isNull a1, .isNull a2 => mv_exprEq a1 a2
  | .isNotNull a1, .isNotNull a2 => mv_exprEq a1 a2
  | .caseWhen arms1 d1, .caseWhen arms2 d2 => mv_armsEq arms1 arms2 && mv_exprEq d1 d2
  | .size a1, .size a2 => mv_exprEq a1 a2
  | .abs a1, .abs a2 => mv_exprEq a1 a2
  | .strPred o1 a1 b1, .strPred o2 a2 b2 => o1 == o2 && mv_exprEq a1 a2 && mv_exprEq b1 b2
  | .fn n1 xs1, .fn n2 xs2 => n1 == n2 && mv_exprListEq xs1 xs2
  | .countStar, .countStar => true
  | .agg f1 a1, .agg f2 a2 => f1 == f2 && mv_exprEq a1 a2
  | .exists q1, .exists q2 => mv_selectEq q1 q2
  | .sub q1, .sub q2 => mv_selectEq q1 q2
  | .array xs1, .array xs2 => mv_exprListEq xs1 xs2
  | _, _ => false

private def mv_exprListEq : List Sql.Expr → List Sql.Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => mv_exprEq x y && mv_exprListEq xs ys
  | _, _ => false

private def mv_armsEq : List (Sql.Expr × Sql.Expr) → List (Sql.Expr × Sql.Expr) → Bool
  | [], [] => true
  | (c1, v1) :: xs, (c2, v2) :: ys => mv_exprEq c1 c2 && mv_exprEq v1 v2 && mv_armsEq xs ys
  | _, _ => false

private def mv_selectItemsEq : List (Sql.Expr × String) → List (Sql.Expr × String) → Bool
  | [], [] => true
  | (e1, n1) :: xs, (e2, n2) :: ys => mv_exprEq e1 e2 && n1 == n2 && mv_selectItemsEq xs ys
  | _, _ => false

private def mv_namedExprsEq : List (String × Sql.Expr) → List (String × Sql.Expr) → Bool
  | [], [] => true
  | (n1, e1) :: xs, (n2, e2) :: ys => n1 == n2 && mv_exprEq e1 e2 && mv_namedExprsEq xs ys
  | _, _ => false

private def mv_keyFiltersEq : List (Nat × Sql.Expr) → List (Nat × Sql.Expr) → Bool
  | [], [] => true
  | (k1, e1) :: xs, (k2, e2) :: ys => k1 == k2 && mv_exprEq e1 e2 && mv_keyFiltersEq xs ys
  | _, _ => false

private def mv_exprListListEq : List (List Sql.Expr) → List (List Sql.Expr) → Bool
  | [], [] => true
  | x :: xs, y :: ys => mv_exprListEq x y && mv_exprListListEq xs ys
  | _, _ => false

private def mv_optExprListEq : Option (List Sql.Expr) → Option (List Sql.Expr) → Bool
  | none, none => true
  | some xs, some ys => mv_exprListEq xs ys
  | _, _ => false

private def mv_itemEq : Sql.Item → Sql.Item → Bool
  | .table n1, .table n2 => n1 == n2
  | .derived q1, .derived q2 => mv_selectEq q1 q2
  | .lateral q1, .lateral q2 => mv_selectEq q1 q2
  | .unnest e1, .unnest e2 => mv_exprEq e1 e2
  | .recTrail et1 near1 far1 eid1 tt1 tk1 tc1 md1 sk1 sc1 pr1 kf1,
    .recTrail et2 near2 far2 eid2 tt2 tk2 tc2 md2 sk2 sc2 pr2 kf2 =>
      et1 == et2 && near1 == near2 && far1 == far2 && eid1 == eid2 &&
      tt1 == tt2 && tk1 == tk2 && tc1 == tc2 && md1 == md2 &&
      mv_exprListEq sk1 sk2 && mv_namedExprsEq sc1 sc2 &&
      mv_exprListListEq pr1 pr2 && mv_keyFiltersEq kf1 kf2
  | .magicRecTrail s1 et1 near1 far1 eid1 tt1 tk1 tc1 md1 kf1,
    .magicRecTrail s2 et2 near2 far2 eid2 tt2 tk2 tc2 md2 kf2 =>
      mv_selectEq s1 s2 && et1 == et2 && near1 == near2 && far1 == far2 && eid1 == eid2 &&
      tt1 == tt2 && tk1 == tk2 && tc1 == tc2 && md1 == md2 && mv_keyFiltersEq kf1 kf2
  | .reach et1 near1 far1 tt1 tk1 sk1, .reach et2 near2 far2 tt2 tk2 sk2 =>
      et1 == et2 && near1 == near2 && far1 == far2 && tt1 == tt2 && tk1 == tk2 &&
      mv_exprListEq sk1 sk2
  | .minDepthReach et1 near1 far1 tt1 tk1 sk1, .minDepthReach et2 near2 far2 tt2 tk2 sk2 =>
      et1 == et2 && near1 == near2 && far1 == far2 && tt1 == tt2 && tk1 == tk2 &&
      mv_exprListEq sk1 sk2
  | .windowAgg t1 pc1 wf1 wa1, .windowAgg t2 pc2 wf2 wa2 =>
      t1 == t2 && pc1 == pc2 && wf1 == wf2 && wa1 == wa2
  | _, _ => false

private def mv_itemListEq : List Sql.Item → List Sql.Item → Bool
  | [], [] => true
  | x :: xs, y :: ys => mv_itemEq x y && mv_itemListEq xs ys
  | _, _ => false

private def mv_fromEq : Sql.From → Sql.From → Bool
  | .item i1, .item i2 => mv_itemEq i1 i2
  | .leftJoin is1 on1, .leftJoin is2 on2 => mv_itemListEq is1 is2 && mv_exprEq on1 on2
  | _, _ => false

private def mv_fromListEq : List Sql.From → List Sql.From → Bool
  | [], [] => true
  | x :: xs, y :: ys => mv_fromEq x y && mv_fromListEq xs ys
  | _, _ => false

private def mv_selectEq : Sql.Select → Sql.Select → Bool
  | .mk d1 items1 froms1 filt1 grp1 ord1 off1 lim1,
    .mk d2 items2 froms2 filt2 grp2 ord2 off2 lim2 =>
      d1 == d2 && mv_selectItemsEq items1 items2 && mv_fromListEq froms1 froms2 &&
      mv_exprListEq filt1 filt2 && mv_optExprListEq grp1 grp2 &&
      ord1 == ord2 && off1 == off2 && lim1 == lim2
  | .unionAll n1 a1 b1, .unionAll n2 a2 b2 =>
      n1 == n2 && mv_selectEq a1 a2 && mv_selectEq b1 b2
  | _, _ => false
end

set_option maxHeartbeats 600000 in
mutual
private theorem mv_exprEq_sound : ∀ a b : Sql.Expr, mv_exprEq a b = true → a = b := by
  intro a b h
  unfold mv_exprEq at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  · simp only [beq_iff_eq] at h; subst h; rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, ha⟩, hb⟩
    rw [mv_exprEq_sound _ _ ha, mv_exprEq_sound _ _ hb]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, ha⟩, hb⟩
    rw [mv_exprEq_sound _ _ ha, mv_exprEq_sound _ _ hb]
  · simp only [Bool.and_eq_true] at h
    rw [mv_exprEq_sound _ _ h.1, mv_exprEq_sound _ _ h.2]
  · simp only [Bool.and_eq_true] at h
    rw [mv_exprEq_sound _ _ h.1, mv_exprEq_sound _ _ h.2]
  · exact congrArg Sql.Expr.not (mv_exprEq_sound _ _ h)
  · exact congrArg Sql.Expr.isNull (mv_exprEq_sound _ _ h)
  · exact congrArg Sql.Expr.isNotNull (mv_exprEq_sound _ _ h)
  · simp only [Bool.and_eq_true] at h
    rw [mv_armsEq_sound _ _ h.1, mv_exprEq_sound _ _ h.2]
  · exact congrArg Sql.Expr.size (mv_exprEq_sound _ _ h)
  · exact congrArg Sql.Expr.abs (mv_exprEq_sound _ _ h)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, ha⟩, hb⟩
    rw [mv_exprEq_sound _ _ ha, mv_exprEq_sound _ _ hb]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hxs⟩
    rw [mv_exprListEq_sound _ _ hxs]
  · rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, ha⟩
    rw [mv_exprEq_sound _ _ ha]
  · exact congrArg Sql.Expr.exists (mv_selectEq_sound _ _ h)
  · exact congrArg Sql.Expr.sub (mv_selectEq_sound _ _ h)
  · exact congrArg Sql.Expr.array (mv_exprListEq_sound _ _ h)
  · cases h

private theorem mv_exprListEq_sound : ∀ xs ys : List Sql.Expr, mv_exprListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [mv_exprListEq, Bool.and_eq_true] at h
    rw [mv_exprEq_sound x y h.1, mv_exprListEq_sound xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [mv_exprListEq] at h

private theorem mv_armsEq_sound :
    ∀ xs ys : List (Sql.Expr × Sql.Expr), mv_armsEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (c1, v1) :: xs, (c2, v2) :: ys, h => by
    simp only [mv_armsEq, Bool.and_eq_true] at h
    rw [mv_exprEq_sound c1 c2 h.1.1, mv_exprEq_sound v1 v2 h.1.2, mv_armsEq_sound xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [mv_armsEq] at h

private theorem mv_selectItemsEq_sound :
    ∀ xs ys : List (Sql.Expr × String), mv_selectItemsEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (e1, n1) :: xs, (e2, n2) :: ys, h => by
    simp only [mv_selectItemsEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨he, rfl⟩, hrest⟩
    rw [mv_exprEq_sound e1 e2 he, mv_selectItemsEq_sound xs ys hrest]
  | [], _ :: _, h | _ :: _, [], h => by simp [mv_selectItemsEq] at h

private theorem mv_namedExprsEq_sound :
    ∀ xs ys : List (String × Sql.Expr), mv_namedExprsEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (n1, e1) :: xs, (n2, e2) :: ys, h => by
    simp only [mv_namedExprsEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, he⟩, hrest⟩
    rw [mv_exprEq_sound e1 e2 he, mv_namedExprsEq_sound xs ys hrest]
  | [], _ :: _, h | _ :: _, [], h => by simp [mv_namedExprsEq] at h

private theorem mv_keyFiltersEq_sound :
    ∀ xs ys : List (Nat × Sql.Expr), mv_keyFiltersEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | (k1, e1) :: xs, (k2, e2) :: ys, h => by
    simp only [mv_keyFiltersEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, he⟩, hrest⟩
    rw [mv_exprEq_sound e1 e2 he, mv_keyFiltersEq_sound xs ys hrest]
  | [], _ :: _, h | _ :: _, [], h => by simp [mv_keyFiltersEq] at h

private theorem mv_exprListListEq_sound :
    ∀ xs ys : List (List Sql.Expr), mv_exprListListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [mv_exprListListEq, Bool.and_eq_true] at h
    rw [mv_exprListEq_sound x y h.1, mv_exprListListEq_sound xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [mv_exprListListEq] at h

private theorem mv_optExprListEq_sound :
    ∀ xs ys : Option (List Sql.Expr), mv_optExprListEq xs ys = true → xs = ys
  | none, none, _ => rfl
  | some xs, some ys, h => by
    simp only [mv_optExprListEq] at h
    exact congrArg some (mv_exprListEq_sound xs ys h)
  | none, some _, h | some _, none, h => by simp [mv_optExprListEq] at h

private theorem mv_itemEq_sound : ∀ a b : Sql.Item, mv_itemEq a b = true → a = b := by
  intro a b h
  unfold mv_itemEq at h
  split at h
  · simp only [beq_iff_eq] at h; subst h; rfl
  · exact congrArg Sql.Item.derived (mv_selectEq_sound _ _ h)
  · exact congrArg Sql.Item.lateral (mv_selectEq_sound _ _ h)
  · exact congrArg Sql.Item.unnest (mv_exprEq_sound _ _ h)
  · rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, hkf⟩
    rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨h2, hpr⟩
    rcases Bool.and_eq_true _ _ |>.mp h2 with ⟨h3, hsc⟩
    rcases Bool.and_eq_true _ _ |>.mp h3 with ⟨h4, hsk⟩
    rcases Bool.and_eq_true _ _ |>.mp h4 with ⟨h5, hmd⟩
    rcases Bool.and_eq_true _ _ |>.mp h5 with ⟨h6, htc⟩
    rcases Bool.and_eq_true _ _ |>.mp h6 with ⟨h7, htk⟩
    rcases Bool.and_eq_true _ _ |>.mp h7 with ⟨h8, htt⟩
    rcases Bool.and_eq_true _ _ |>.mp h8 with ⟨h9, heid⟩
    rcases Bool.and_eq_true _ _ |>.mp h9 with ⟨h10, hfar⟩
    rcases Bool.and_eq_true _ _ |>.mp h10 with ⟨het, hnear⟩
    rw [eq_of_beq het, eq_of_beq hnear, eq_of_beq hfar, eq_of_beq heid,
      eq_of_beq htt, eq_of_beq htk, eq_of_beq htc, eq_of_beq hmd,
      mv_exprListEq_sound _ _ hsk, mv_namedExprsEq_sound _ _ hsc,
      mv_exprListListEq_sound _ _ hpr, mv_keyFiltersEq_sound _ _ hkf]
  · rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, hkf⟩
    rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨h2, hmd⟩
    rcases Bool.and_eq_true _ _ |>.mp h2 with ⟨h3, htc⟩
    rcases Bool.and_eq_true _ _ |>.mp h3 with ⟨h4, htk⟩
    rcases Bool.and_eq_true _ _ |>.mp h4 with ⟨h5, htt⟩
    rcases Bool.and_eq_true _ _ |>.mp h5 with ⟨h6, heid⟩
    rcases Bool.and_eq_true _ _ |>.mp h6 with ⟨h7, hfar⟩
    rcases Bool.and_eq_true _ _ |>.mp h7 with ⟨h8, hnear⟩
    rcases Bool.and_eq_true _ _ |>.mp h8 with ⟨hs, het⟩
    rw [mv_selectEq_sound _ _ hs, eq_of_beq het, eq_of_beq hnear, eq_of_beq hfar,
      eq_of_beq heid, eq_of_beq htt, eq_of_beq htk, eq_of_beq htc, eq_of_beq hmd,
      mv_keyFiltersEq_sound _ _ hkf]
  · rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, hsk⟩
    rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨h2, htk⟩
    rcases Bool.and_eq_true _ _ |>.mp h2 with ⟨h3, htt⟩
    rcases Bool.and_eq_true _ _ |>.mp h3 with ⟨h4, hfar⟩
    rcases Bool.and_eq_true _ _ |>.mp h4 with ⟨het, hnear⟩
    rw [eq_of_beq het, eq_of_beq hnear, eq_of_beq hfar, eq_of_beq htt, eq_of_beq htk,
      mv_exprListEq_sound _ _ hsk]
  · rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, hsk⟩
    rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨h2, htk⟩
    rcases Bool.and_eq_true _ _ |>.mp h2 with ⟨h3, htt⟩
    rcases Bool.and_eq_true _ _ |>.mp h3 with ⟨h4, hfar⟩
    rcases Bool.and_eq_true _ _ |>.mp h4 with ⟨het, hnear⟩
    rw [eq_of_beq het, eq_of_beq hnear, eq_of_beq hfar, eq_of_beq htt, eq_of_beq htk,
      mv_exprListEq_sound _ _ hsk]
  · rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, hwa⟩
    rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨h2, hwf⟩
    rcases Bool.and_eq_true _ _ |>.mp h2 with ⟨ht, hpc⟩
    rw [eq_of_beq ht, eq_of_beq hpc, eq_of_beq hwf, eq_of_beq hwa]
  · cases h

private theorem mv_itemListEq_sound : ∀ xs ys : List Sql.Item, mv_itemListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [mv_itemListEq, Bool.and_eq_true] at h
    rw [mv_itemEq_sound x y h.1, mv_itemListEq_sound xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [mv_itemListEq] at h

private theorem mv_fromEq_sound : ∀ a b : Sql.From, mv_fromEq a b = true → a = b
  | .item i1, .item i2, h => by
    simp only [mv_fromEq] at h
    exact congrArg Sql.From.item (mv_itemEq_sound i1 i2 h)
  | .leftJoin is1 on1, .leftJoin is2 on2, h => by
    simp only [mv_fromEq, Bool.and_eq_true] at h
    rw [mv_itemListEq_sound is1 is2 h.1, mv_exprEq_sound on1 on2 h.2]
  | .item _, .leftJoin _ _, h | .leftJoin _ _, .item _, h => by simp [mv_fromEq] at h

private theorem mv_fromListEq_sound : ∀ xs ys : List Sql.From, mv_fromListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [mv_fromListEq, Bool.and_eq_true] at h
    rw [mv_fromEq_sound x y h.1, mv_fromListEq_sound xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [mv_fromListEq] at h

private theorem mv_selectEq_sound : ∀ a b : Sql.Select, mv_selectEq a b = true → a = b
  | .mk d1 items1 froms1 filt1 grp1 ord1 off1 lim1,
    .mk d2 items2 froms2 filt2 grp2 ord2 off2 lim2, h => by
    simp only [mv_selectEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, hit⟩, hfr⟩, hfi⟩, hgr⟩, rfl⟩, rfl⟩, rfl⟩
    rw [mv_selectItemsEq_sound items1 items2 hit, mv_fromListEq_sound froms1 froms2 hfr,
      mv_exprListEq_sound filt1 filt2 hfi, mv_optExprListEq_sound grp1 grp2 hgr]
  | .unionAll n1 a1 b1, .unionAll n2 a2 b2, h => by
    simp only [mv_selectEq, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, ha⟩, hb⟩
    rw [mv_selectEq_sound a1 a2 ha, mv_selectEq_sound b1 b2 hb]
  | .mk .., .unionAll .., h | .unionAll .., .mk .., h => by simp [mv_selectEq] at h
end

/-! ## 3. Shared Helpers & Lemmas -/

/-- Decidable check that a list of strings has no duplicates. -/
private def mv_nodupStr : List String → Bool
  | [] => true
  | s :: rest => !rest.contains s && mv_nodupStr rest

private theorem mv_nodupStr_sound : ∀ xs : List String, mv_nodupStr xs = true → xs.Nodup
  | [], _ => .nil
  | s :: rest, h => by
    simp only [mv_nodupStr, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, mv_nodupStr_sound rest h.2⟩
    intro hmem
    have : rest.contains s = true := List.contains_iff_mem.mpr hmem
    rw [this] at h
    cases h.1

/-- Check that every row produced by `q` has column names matching `q.outputNames`
with no duplicate names. -/
private def mv_hasExactOutputNames : Sql.Select → Bool
  | .mk _ items .. => mv_nodupStr (items.map Prod.snd)
  | .unionAll names a b =>
    mv_nodupStr names && mv_hasExactOutputNames a && mv_hasExactOutputNames b &&
    a.outputNames.length == names.length && b.outputNames.length == names.length

private theorem mv_mem_window {β : Type} {off : Nat} {lim : Option Nat} {xs : List β} {x : β}
    (h : x ∈ Sql.window off lim xs) : x ∈ xs := by
  unfold Sql.window at h
  cases lim with
  | none => exact List.mem_of_mem_drop h
  | some n => exact List.mem_of_mem_drop (List.mem_of_mem_take h)

private theorem mv_evalSelect_row_names {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ (q : Sql.Select), mv_hasExactOutputNames q = true →
      ∀ r ∈ Sql.evalSelect db S q, r.map Prod.fst = q.outputNames
  | .mk d items froms filt grp ord off lim, _, r, hr => by
    rw [Sql.evalSelect.eq_def] at hr
    dsimp only at hr
    have h1 := mv_mem_window hr
    rw [Sql.orderRows, mem_sortBy] at h1
    have h2 : r ∈ ((match grp with
        | none => ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filt).map
            fun lv => (lv, [lv])
        | some [] => [(((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filt).headD [],
            (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filt)]
        | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks)
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filt)).map
            fun (g : List (Level α)) => (g.headD [], g)).map
            fun (p : Level α × List (Level α)) => evalItems db (S ++ [p.1]) p.2 items) := by
      cases d
      · exact h1
      · exact mem_uniqueBy_id.mp h1
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2
    exact evalItems_map_fst db (S ++ [p.1]) p.2 items
  | .unionAll names a b, h, r, hr => by
    simp only [mv_hasExactOutputNames, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨_, ha⟩, hb⟩, hla⟩, hlb⟩
    simp only [Sql.evalSelect, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨row, hrow, rfl⟩ | ⟨row, hrow, rfl⟩
    · have hnm := mv_evalSelect_row_names db S a ha row hrow
      have hlen : row.length = names.length := by
        have := congrArg List.length hnm
        simp only [List.length_map] at this
        omega
      have hzip : (names.zip (row.map (·.2))).map Prod.fst = names := by
        rw [List.map_fst_zip (by simp [hlen])]
      exact hzip
    · have hnm := mv_evalSelect_row_names db S b hb row hrow
      have hlen : row.length = names.length := by
        have := congrArg List.length hnm
        simp only [List.length_map] at this
        omega
      have hzip : (names.zip (row.map (·.2))).map Prod.fst = names := by
        rw [List.map_fst_zip (by simp [hlen])]
      exact hzip

private theorem mv_hasExactOutputNames_nodup :
    ∀ q : Sql.Select, mv_hasExactOutputNames q = true → q.outputNames.Nodup
  | .mk _ items .., h => mv_nodupStr_sound _ h
  | .unionAll names _ _, h => by
    simp only [mv_hasExactOutputNames, Bool.and_eq_true] at h
    exact mv_nodupStr_sound _ h.1.1.1.1

private theorem mv_reconstruct_outRow {α : Type} {r : OutRow α} {cols : List String}
    (hnames : r.map Prod.fst = cols) (hnd : cols.Nodup) :
    cols.map (fun c => (c, lookupCell r c)) = r := by
  subst hnames
  rw [List.map_map]
  have hid : r.map (fun p => (p.1, lookupCell r p.1)) = r.map id := by
    apply List.map_congr_left
    intro p hp
    rcases p with ⟨k, v⟩
    exact congrArg (k, ·) (lookupCell_nodup_mem hnd hp)
  simpa [Function.comp_def] using hid

/-- Split top-level `AND` conjunctions into a flat list of conjuncts. -/
private def mv_splitConjuncts : Sql.Expr → List Sql.Expr
  | .and a b => mv_splitConjuncts a ++ mv_splitConjuncts b
  | e => [e]

private theorem mv_isTrue_andCell {α : Type} [Scalar α] [DecidableEq α] (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell boolCell
  cases ha : truthOf a with
  | none =>
    cases hb : truthOf b with
    | none => simp [and3, truthOf]
    | some bv => cases bv <;> simp [and3, truthOf, Scalar.truth_ofBool]
  | some av =>
    cases av <;> cases hb : truthOf b with
    | none => simp [and3, truthOf, Scalar.truth_ofBool]
    | some bv => cases bv <;> simp [and3, truthOf, Scalar.truth_ofBool]

private theorem mv_holdsAll_splitConjuncts {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ e : Sql.Expr, holdsAll db S (mv_splitConjuncts e) = isTrue (evalExpr db S [] e)
  | .and a b => by
    simp only [mv_splitConjuncts, holdsAll_append, mv_holdsAll_splitConjuncts db S a,
      mv_holdsAll_splitConjuncts db S b, evalExpr, mv_isTrue_andCell]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .or _ _ | .not _
  | .isNull _ | .isNotNull _ | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _
  | .fn _ _ | .countStar | .agg _ _ | .exists _ | .sub _ | .array _ => by
    simp [mv_splitConjuncts, holdsAll]

private theorem mv_holdsAll_flatMap_splitConjuncts {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (fs : List Sql.Expr) :
    holdsAll db S (fs.flatMap mv_splitConjuncts) = holdsAll db S fs := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.flatMap_cons, holdsAll_append, mv_holdsAll_splitConjuncts, holdsAll, ih]

/- Check that an expression contains no aggregates (`countStar`, `agg`), so its
evaluation does not depend on the `grp` argument of `evalExpr`. -/
mutual
private def mv_noAgg : Sql.Expr → Bool
  | .col _ _ _ => true
  | .lit _ => true
  | .cmp _ a b => mv_noAgg a && mv_noAgg b
  | .arith _ a b => mv_noAgg a && mv_noAgg b
  | .and a b => mv_noAgg a && mv_noAgg b
  | .or a b => mv_noAgg a && mv_noAgg b
  | .not a => mv_noAgg a
  | .isNull a => mv_noAgg a
  | .isNotNull a => mv_noAgg a
  | .caseWhen arms d => mv_noAggArms arms && mv_noAgg d
  | .size a => mv_noAgg a
  | .abs a => mv_noAgg a
  | .strPred _ a b => mv_noAgg a && mv_noAgg b
  | .fn _ xs => mv_noAggList xs
  | .array xs => mv_noAggList xs
  | .countStar => false
  | .agg _ _ => false
  | .exists _ => true
  | .sub _ => true

private def mv_noAggList : List Sql.Expr → Bool
  | [] => true
  | x :: xs => mv_noAgg x && mv_noAggList xs

private def mv_noAggArms : List (Sql.Expr × Sql.Expr) → Bool
  | [] => true
  | (c, v) :: rest => mv_noAgg c && mv_noAgg v && mv_noAggArms rest
end

mutual
private theorem mv_evalExpr_noAgg_grp_indep {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp₁ grp₂ : List (Level α)) :
    ∀ e : Sql.Expr, mv_noAgg e = true →
      evalExpr db S grp₁ e = evalExpr db S grp₂ e
  | .col _ _ _, _ => rfl
  | .lit _, _ => rfl
  | .cmp _ a b, h => by
    simp only [mv_noAgg, Bool.and_eq_true] at h
    simp only [evalExpr, mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ a h.1,
      mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ b h.2]
  | .arith _ a b, h => by
    simp only [mv_noAgg, Bool.and_eq_true] at h
    simp only [evalExpr, mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ a h.1,
      mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ b h.2]
  | .and a b, h => by
    simp only [mv_noAgg, Bool.and_eq_true] at h
    simp only [evalExpr, mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ a h.1,
      mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ b h.2]
  | .or a b, h => by
    simp only [mv_noAgg, Bool.and_eq_true] at h
    simp only [evalExpr, mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ a h.1,
      mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ b h.2]
  | .not a, h => congrArg notCell (mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ a h)
  | .isNull a, h => by
    simp only [evalExpr, mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ a h]
  | .isNotNull a, h => by
    simp only [evalExpr, mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ a h]
  | .caseWhen arms d, h => by
    simp only [mv_noAgg, Bool.and_eq_true] at h
    simp only [evalExpr, mv_evalArms_noAgg_grp_indep db S grp₁ grp₂ arms h.1,
      mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ d h.2]
  | .size a, h => congrArg sizeCell (mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ a h)
  | .abs a, h => by
    simp only [evalExpr, mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ a h]
  | .strPred _ a b, h => by
    simp only [mv_noAgg, Bool.and_eq_true] at h
    simp only [evalExpr, mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ a h.1,
      mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ b h.2]
  | .fn _ xs, h => by
    simp only [evalExpr, mv_evalValues_noAgg_grp_indep db S grp₁ grp₂ xs h]
  | .array xs, h => by
    simp only [evalExpr, mv_evalValues_noAgg_grp_indep db S grp₁ grp₂ xs h]
  | .exists _, _ => rfl
  | .sub _, _ => rfl
  | .countStar, h => by simp [mv_noAgg] at h
  | .agg _ _, h => by simp [mv_noAgg] at h

private theorem mv_evalValues_noAgg_grp_indep {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp₁ grp₂ : List (Level α)) :
    ∀ xs : List Sql.Expr, mv_noAggList xs = true →
      evalValues db S grp₁ xs = evalValues db S grp₂ xs
  | [], _ => rfl
  | e :: es, h => by
    simp only [mv_noAggList, Bool.and_eq_true] at h
    simp only [evalValues, mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ e h.1,
      mv_evalValues_noAgg_grp_indep db S grp₁ grp₂ es h.2]

private theorem mv_evalArms_noAgg_grp_indep {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp₁ grp₂ : List (Level α)) :
    ∀ arms : List (Sql.Expr × Sql.Expr), mv_noAggArms arms = true →
      evalArms db S grp₁ arms = evalArms db S grp₂ arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [mv_noAggArms, Bool.and_eq_true] at h
    simp only [evalArms, mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ c h.1.1,
      mv_evalExpr_noAgg_grp_indep db S grp₁ grp₂ v h.1.2,
      mv_evalArms_noAgg_grp_indep db S grp₁ grp₂ rest h.2]
end

private theorem mv_lookupCell_evalItems_mem {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α))
    (items : List (Sql.Expr × String)) (hnd : (items.map Prod.snd).Nodup)
    {e : Sql.Expr} {nm : String} (hmem : (e, nm) ∈ items) :
    lookupCell (evalItems db S grp items) nm = evalExpr db S grp e := by
  apply lookupCell_nodup_mem
  · rw [evalItems_map_fst]; exact hnd
  · rw [evalItems_eq]
    exact List.mem_map.mpr ⟨(e, nm), hmem, rfl⟩

/-! ## 4. Case (a): Exact MV Match -/

/-- Try to rewrite `q` via an exact match against `mv`:
`q == mv.query` → `SELECT c₁, ..., cₖ FROM mv.name`. -/
def mv_tryExactMatch (mv : MvDef) (q : Sql.Query) : Option Sql.Query :=
  if mv_selectEq q mv.query && mv_hasExactOutputNames mv.query then
    let cols := mv.query.outputNames
    some (.mk false (cols.map fun c => (.col 0 0 c, c)) [.item (.table mv.name)] [] none [] 0 none)
  else
    none

theorem mv_tryExactMatch_outputNames (mv : MvDef) (q q' : Sql.Query)
    (h : mv_tryExactMatch mv q = some q') :
    q'.outputNames = q.outputNames := by
  unfold mv_tryExactMatch at h
  split at h
  · rename_i hcond
    cases h
    simp only [Bool.and_eq_true] at hcond
    have hq : q = mv.query := mv_selectEq_sound q mv.query hcond.1
    subst hq
    simp [Select.outputNames, Function.comp_def]
  · cases h

theorem mv_tryExactMatch_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mv : MvDef) (q q' : Sql.Query)
    (hvalid : db mv.name = (Sql.evalQuery db mv.query).map Sql.lookupCell)
    (h : mv_tryExactMatch mv q = some q') :
    Sql.evalQuery db q' = Sql.evalQuery db q := by
  unfold mv_tryExactMatch at h
  split at h
  · rename_i hcond
    cases h
    simp only [Bool.and_eq_true] at hcond
    have hq : q = mv.query := mv_selectEq_sound q mv.query hcond.1
    subst hq
    have hnd : mv.query.outputNames.Nodup := mv_hasExactOutputNames_nodup mv.query hcond.2
    simp only [Sql.evalQuery, Sql.evalSelect, Sql.evalFroms, Sql.evalItem, hvalid,
      Sql.holdsAll, Sql.orderRows_nil, Sql.window, List.drop_zero,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.filter_eq_self.mpr (fun _ _ => rfl), List.map_map]
    have hid : (Sql.evalSelect db [] mv.query).map
        (fun r => mv.query.outputNames.map fun c => (c, lookupCell r c)) =
        (Sql.evalSelect db [] mv.query).map id := by
      apply List.map_congr_left
      intro r hr
      exact mv_reconstruct_outRow (mv_evalSelect_row_names db [] mv.query hcond.2 r hr) hnd
    simpa [Function.comp_def, evalItems_eq, List.map_map, evalExpr, lookupCol,
      List.getElem?_cons_zero] using hid
  · cases h

/-! ## 5. Case (b): Residual Filter Match -/

/-- Find an output column name in `mvItems` whose defining expression is agg-free
and syntactically equal to `e`. -/
private def mv_findAggFreeCol (mvItems : List (Sql.Expr × String)) (e : Sql.Expr) : Option String :=
  (mvItems.find? fun (ie, _) => mv_noAgg ie && mv_exprEq ie e).map Prod.snd

private theorem mv_findAggFreeCol_sound {mvItems : List (Sql.Expr × String)} {e : Sql.Expr} {nm : String}
    (h : mv_findAggFreeCol mvItems e = some nm) :
    (e, nm) ∈ mvItems ∧ mv_noAgg e = true := by
  unfold mv_findAggFreeCol at h
  cases hf : mvItems.find? (fun (ie, _) => mv_noAgg ie && mv_exprEq ie e) with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨ie, oname⟩
    rw [hf] at h
    cases h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    simp only [Bool.and_eq_true] at hpred
    have heq := mv_exprEq_sound ie e hpred.2
    subst heq
    exact ⟨hmem, hpred.1⟩

/- Remap a scalar expression `e` over `mv.query`'s `froms` into an expression over
`mv.name` (at level 0, position 0). -/
mutual
private def mv_remapExpr (mvItems : List (Sql.Expr × String)) (e : Sql.Expr) : Option Sql.Expr :=
  if (mv_findAggFreeCol mvItems e).isSome then
    (mv_findAggFreeCol mvItems e).map (.col 0 0)
  else
    match e with
    | .lit v => some (.lit v)
    | .cmp op a b => do
      let a' ← mv_remapExpr mvItems a
      let b' ← mv_remapExpr mvItems b
      some (.cmp op a' b')
    | .arith op a b => do
      let a' ← mv_remapExpr mvItems a
      let b' ← mv_remapExpr mvItems b
      some (.arith op a' b')
    | .and a b => do
      let a' ← mv_remapExpr mvItems a
      let b' ← mv_remapExpr mvItems b
      some (.and a' b')
    | .or a b => do
      let a' ← mv_remapExpr mvItems a
      let b' ← mv_remapExpr mvItems b
      some (.or a' b')
    | .not a => (mv_remapExpr mvItems a).map .not
    | .isNull a => (mv_remapExpr mvItems a).map .isNull
    | .isNotNull a => (mv_remapExpr mvItems a).map .isNotNull
    | .caseWhen arms d => do
      let arms' ← mv_remapArms mvItems arms
      let d' ← mv_remapExpr mvItems d
      some (.caseWhen arms' d')
    | .size a => (mv_remapExpr mvItems a).map .size
    | .abs a => (mv_remapExpr mvItems a).map .abs
    | .strPred op a b => do
      let a' ← mv_remapExpr mvItems a
      let b' ← mv_remapExpr mvItems b
      some (.strPred op a' b')
    | .fn name xs => (mv_remapExprList mvItems xs).map (.fn name)
    | .array xs => (mv_remapExprList mvItems xs).map .array
    | _ => none

private def mv_remapExprList (mvItems : List (Sql.Expr × String)) :
    List Sql.Expr → Option (List Sql.Expr)
  | [] => some []
  | x :: xs => do
    let x' ← mv_remapExpr mvItems x
    let xs' ← mv_remapExprList mvItems xs
    some (x' :: xs')

private def mv_remapArms (mvItems : List (Sql.Expr × String)) :
    List (Sql.Expr × Sql.Expr) → Option (List (Sql.Expr × Sql.Expr))
  | [] => some []
  | (c, v) :: rest => do
    let c' ← mv_remapExpr mvItems c
    let v' ← mv_remapExpr mvItems v
    let rest' ← mv_remapArms mvItems rest
    some ((c', v') :: rest')
end

private def mv_remapSelectItems (mvItems : List (Sql.Expr × String)) :
    List (Sql.Expr × String) → Option (List (Sql.Expr × String))
  | [] => some []
  | (e, nm) :: rest => do
    let e' ← mv_remapExpr mvItems e
    let rest' ← mv_remapSelectItems mvItems rest
    some ((e', nm) :: rest')

private theorem mv_remapSelectItems_names (mvItems : List (Sql.Expr × String)) :
    ∀ {items items' : List (Sql.Expr × String)},
      mv_remapSelectItems mvItems items = some items' →
      items'.map Prod.snd = items.map Prod.snd
  | [], _, h => by simp [mv_remapSelectItems] at h; subst h; rfl
  | (e, nm) :: rest, items', h => by
    unfold mv_remapSelectItems at h
    cases he : mv_remapExpr mvItems e with
    | none => simp [he] at h
    | some e' =>
      cases hr : mv_remapSelectItems mvItems rest with
      | none => simp [he, hr] at h
      | some rest' =>
        simp [he, hr] at h
        subst h
        simp [mv_remapSelectItems_names mvItems hr]

mutual
private theorem mv_remapExpr_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mvItems : List (Sql.Expr × String))
    (hnd : (mvItems.map Prod.snd).Nodup)
    (lv : Level α) (grp₁ grp₂ : List (Level α)) :
    ∀ (e e' : Sql.Expr), mv_remapExpr mvItems e = some e' →
      evalExpr db [[lookupCell (evalItems db [lv] [lv] mvItems)]] grp₁ e' =
      evalExpr db [lv] grp₂ e
  | e, e', h => by
    unfold mv_remapExpr at h
    cases hf : mv_findAggFreeCol mvItems e with
    | some colName =>
      simp only [hf, Option.isSome_some, ↓reduceIte, Option.map] at h
      cases h
      obtain ⟨hmem, hnoAgg⟩ := mv_findAggFreeCol_sound hf
      simp only [evalExpr, lookupCol, List.getElem?_cons_zero]
      rw [mv_lookupCell_evalItems_mem db [lv] [lv] mvItems hnd hmem]
      exact mv_evalExpr_noAgg_grp_indep db [lv] [lv] grp₂ e hnoAgg
    | none =>
      simp only [hf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      cases e with
      | lit v => cases h; rfl
      | cmp op a b =>
        dsimp only at h
        cases ha : mv_remapExpr mvItems a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : mv_remapExpr mvItems b with
          | none => simp [ha, hb] at h
          | some b' =>
            simp [ha, hb] at h; subst h
            simp only [evalExpr,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ a a' ha,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ b b' hb]
      | arith op a b =>
        dsimp only at h
        cases ha : mv_remapExpr mvItems a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : mv_remapExpr mvItems b with
          | none => simp [ha, hb] at h
          | some b' =>
            simp [ha, hb] at h; subst h
            simp only [evalExpr,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ a a' ha,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ b b' hb]
      | and a b =>
        dsimp only at h
        cases ha : mv_remapExpr mvItems a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : mv_remapExpr mvItems b with
          | none => simp [ha, hb] at h
          | some b' =>
            simp [ha, hb] at h; subst h
            simp only [evalExpr,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ a a' ha,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ b b' hb]
      | or a b =>
        dsimp only at h
        cases ha : mv_remapExpr mvItems a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : mv_remapExpr mvItems b with
          | none => simp [ha, hb] at h
          | some b' =>
            simp [ha, hb] at h; subst h
            simp only [evalExpr,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ a a' ha,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ b b' hb]
      | not a =>
        dsimp only at h
        cases ha : mv_remapExpr mvItems a with
        | none => simp [ha] at h
        | some a' =>
          simp [ha] at h; subst h
          simp only [evalExpr, mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ a a' ha]
      | isNull a =>
        dsimp only at h
        cases ha : mv_remapExpr mvItems a with
        | none => simp [ha] at h
        | some a' =>
          simp [ha] at h; subst h
          simp only [evalExpr, mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ a a' ha]
      | isNotNull a =>
        dsimp only at h
        cases ha : mv_remapExpr mvItems a with
        | none => simp [ha] at h
        | some a' =>
          simp [ha] at h; subst h
          simp only [evalExpr, mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ a a' ha]
      | caseWhen arms d =>
        dsimp only at h
        cases ha : mv_remapArms mvItems arms with
        | none => simp [ha] at h
        | some arms' =>
          cases hd : mv_remapExpr mvItems d with
          | none => simp [ha, hd] at h
          | some d' =>
            simp [ha, hd] at h; subst h
            simp only [evalExpr,
              mv_remapArms_sound db mvItems hnd lv grp₁ grp₂ arms arms' ha,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ d d' hd]
      | size a =>
        dsimp only at h
        cases ha : mv_remapExpr mvItems a with
        | none => simp [ha] at h
        | some a' =>
          simp [ha] at h; subst h
          simp only [evalExpr, mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ a a' ha]
      | abs a =>
        dsimp only at h
        cases ha : mv_remapExpr mvItems a with
        | none => simp [ha] at h
        | some a' =>
          simp [ha] at h; subst h
          simp only [evalExpr, mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ a a' ha]
      | strPred op a b =>
        dsimp only at h
        cases ha : mv_remapExpr mvItems a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : mv_remapExpr mvItems b with
          | none => simp [ha, hb] at h
          | some b' =>
            simp [ha, hb] at h; subst h
            simp only [evalExpr,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ a a' ha,
              mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ b b' hb]
      | fn name xs =>
        dsimp only at h
        cases hxs : mv_remapExprList mvItems xs with
        | none => simp [hxs] at h
        | some xs' =>
          simp [hxs] at h; subst h
          simp only [evalExpr,
            mv_remapExprList_sound db mvItems hnd lv grp₁ grp₂ xs xs' hxs]
      | array xs =>
        dsimp only at h
        cases hxs : mv_remapExprList mvItems xs with
        | none => simp [hxs] at h
        | some xs' =>
          simp [hxs] at h; subst h
          simp only [evalExpr,
            mv_remapExprList_sound db mvItems hnd lv grp₁ grp₂ xs xs' hxs]
      | col _ _ _ | countStar | agg _ _ | «exists» _ | sub _ => cases h

private theorem mv_remapExprList_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mvItems : List (Sql.Expr × String))
    (hnd : (mvItems.map Prod.snd).Nodup)
    (lv : Level α) (grp₁ grp₂ : List (Level α)) :
    ∀ (xs xs' : List Sql.Expr), mv_remapExprList mvItems xs = some xs' →
      evalValues db [[lookupCell (evalItems db [lv] [lv] mvItems)]] grp₁ xs' =
      evalValues db [lv] grp₂ xs
  | [], xs', h => by simp [mv_remapExprList] at h; subst h; rfl
  | x :: xs, xs', h => by
    unfold mv_remapExprList at h
    cases hx : mv_remapExpr mvItems x with
    | none => simp [hx] at h
    | some x' =>
      cases hxs : mv_remapExprList mvItems xs with
      | none => simp [hx, hxs] at h
      | some rest' =>
        simp [hx, hxs] at h; subst h
        simp only [evalValues,
          mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ x x' hx,
          mv_remapExprList_sound db mvItems hnd lv grp₁ grp₂ xs rest' hxs]

private theorem mv_remapArms_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mvItems : List (Sql.Expr × String))
    (hnd : (mvItems.map Prod.snd).Nodup)
    (lv : Level α) (grp₁ grp₂ : List (Level α)) :
    ∀ (arms arms' : List (Sql.Expr × Sql.Expr)), mv_remapArms mvItems arms = some arms' →
      evalArms db [[lookupCell (evalItems db [lv] [lv] mvItems)]] grp₁ arms' =
      evalArms db [lv] grp₂ arms
  | [], arms', h => by simp [mv_remapArms] at h; subst h; rfl
  | (c, v) :: rest, arms', h => by
    unfold mv_remapArms at h
    cases hc : mv_remapExpr mvItems c with
    | none => simp [hc] at h
    | some c' =>
      cases hv : mv_remapExpr mvItems v with
      | none => simp [hc, hv] at h
      | some v' =>
        cases hr : mv_remapArms mvItems rest with
        | none => simp [hc, hv, hr] at h
        | some rest' =>
          simp [hc, hv, hr] at h; subst h
          simp only [evalArms,
            mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ c c' hc,
            mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ v v' hv,
            mv_remapArms_sound db mvItems hnd lv grp₁ grp₂ rest rest' hr]
end

private theorem mv_remapSelectItems_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mvItems : List (Sql.Expr × String))
    (hnd : (mvItems.map Prod.snd).Nodup)
    (lv : Level α) (grp₁ grp₂ : List (Level α)) :
    ∀ {items items' : List (Sql.Expr × String)},
      mv_remapSelectItems mvItems items = some items' →
      evalItems db [[lookupCell (evalItems db [lv] [lv] mvItems)]] grp₁ items' =
      evalItems db [lv] grp₂ items
  | [], _, h => by simp [mv_remapSelectItems] at h; subst h; rfl
  | (e, nm) :: rest, items', h => by
    unfold mv_remapSelectItems at h
    cases he : mv_remapExpr mvItems e with
    | none => simp [he] at h
    | some e' =>
      cases hr : mv_remapSelectItems mvItems rest with
      | none => simp [he, hr] at h
      | some rest' =>
        simp [he, hr] at h; subst h
        simp only [evalItems,
          mv_remapExpr_sound db mvItems hnd lv grp₁ grp₂ e e' he,
          mv_remapSelectItems_sound db mvItems hnd lv grp₁ grp₂ hr]

private theorem mv_remapFilter_holdsAll {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mvItems : List (Sql.Expr × String))
    (hnd : (mvItems.map Prod.snd).Nodup)
    (lv : Level α) :
    ∀ {fs fs' : List Sql.Expr}, mv_remapExprList mvItems fs = some fs' →
      holdsAll db [[lookupCell (evalItems db [lv] [lv] mvItems)]] fs' =
      holdsAll db [lv] fs
  | [], fs', h => by simp [mv_remapExprList] at h; subst h; rfl
  | f :: rest, fs', h => by
    unfold mv_remapExprList at h
    cases hf : mv_remapExpr mvItems f with
    | none => simp [hf] at h
    | some f' =>
      cases hr : mv_remapExprList mvItems rest with
      | none => simp [hf, hr] at h
      | some rest' =>
        simp [hf, hr] at h; subst h
        simp only [holdsAll,
          mv_remapExpr_sound db mvItems hnd lv [] [] f f' hf,
          mv_remapFilter_holdsAll db mvItems hnd lv hr]

private theorem mv_conjSubset_residual {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (lv : Level α) (mvConjs qConjs : List Sql.Expr)
    (hsub : mvConjs.all (fun mc => qConjs.any (mv_exprEq mc)) = true) :
    (holdsAll db [lv] mvConjs &&
      holdsAll db [lv] (qConjs.filter (fun qc => !mvConjs.any (mv_exprEq qc)))) =
    holdsAll db [lv] qConjs := by
  rw [holdsAll_all, holdsAll_all, holdsAll_all]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨hmv, hres⟩ qc hqc
    cases hany : mvConjs.any (mv_exprEq qc) with
    | false => exact hres qc ⟨hqc, hany⟩
    | true =>
      obtain ⟨mc, hmc, heq⟩ := List.any_eq_true.mp hany
      have := mv_exprEq_sound qc mc heq
      subst this
      exact hmv qc hmc
  · intro hq
    constructor
    · intro mc hmc
      have hany := (List.all_eq_true.mp hsub) mc hmc
      obtain ⟨qc, hqc, heq⟩ := List.any_eq_true.mp hany
      have := mv_exprEq_sound mc qc heq
      subst this
      exact hq mc hqc
    · intro rc hrc
      exact hq rc hrc.1

/-- Try to rewrite an ungrouped query `q` against a plain ungrouped materialized view `mv`
whose `WHERE` conjuncts are a subset of `q`'s `WHERE` conjuncts, applying the residual
`WHERE` conjuncts and remapped `SELECT` items over `mv.name`. -/
def mv_tryFilterMatch (mv : MvDef) (q : Sql.Query) : Option Sql.Query :=
  match mv.query, q with
  | .mk false mvItems mvFroms mvFilter none [] 0 none,
    .mk qDist qItems qFroms qFilter none qOrd qOff qLim =>
      if mv_fromListEq qFroms mvFroms && mv_nodupStr (mvItems.map Prod.snd) then
        let mvConjs := mvFilter.flatMap mv_splitConjuncts
        let qConjs := qFilter.flatMap mv_splitConjuncts
        if mvConjs.all (fun mc => qConjs.any (mv_exprEq mc)) then
          let resConjs := qConjs.filter (fun qc => !mvConjs.any (mv_exprEq qc))
          match mv_remapExprList mvItems resConjs, mv_remapSelectItems mvItems qItems with
          | some resConjs', some qItems' =>
            some (.mk qDist qItems' [.item (.table mv.name)] resConjs' none qOrd qOff qLim)
          | _, _ => none
        else none
      else none
  | _, _ => none

theorem mv_tryFilterMatch_outputNames (mv : MvDef) (q q' : Sql.Query)
    (h : mv_tryFilterMatch mv q = some q') :
    q'.outputNames = q.outputNames := by
  unfold mv_tryFilterMatch at h
  cases hmv : mv.query with
  | unionAll _ _ _ => simp [hmv] at h
  | mk md mvItems mvFroms mvFilter mGrp mOrd mOff mLim =>
    cases md <;> cases mGrp <;> cases mOrd <;> cases mOff <;> cases mLim <;> try (simp [hmv] at h)
    cases hq : q with
    | unionAll _ _ _ => simp [hmv, hq] at h
    | mk qDist qItems qFroms qFilter qGrp qOrd qOff qLim =>
      cases qGrp with
      | some _ => simp [hmv, hq] at h
      | none =>
        simp only [hmv, hq] at h
        split at h
        · split at h
          · split at h
            · rename_i resConjs' qItems' hres hitems
              cases h
              exact mv_remapSelectItems_names mvItems hitems
            · cases h
          · cases h
        · cases h

theorem mv_tryFilterMatch_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mv : MvDef) (q q' : Sql.Query)
    (hvalid : db mv.name = (Sql.evalQuery db mv.query).map Sql.lookupCell)
    (h : mv_tryFilterMatch mv q = some q') :
    Sql.evalQuery db q' = Sql.evalQuery db q := by
  unfold mv_tryFilterMatch at h
  cases hmv : mv.query with
  | unionAll _ _ _ => simp [hmv] at h
  | mk md mvItems mvFroms mvFilter mGrp mOrd mOff mLim =>
    cases md <;> cases mGrp <;> cases mOrd <;> cases mOff <;> cases mLim <;> try (simp [hmv] at h; done)
    cases hq : q with
    | unionAll _ _ _ => simp [hmv, hq] at h
    | mk qDist qItems qFroms qFilter qGrp qOrd qOff qLim =>
      cases qGrp with
      | some _ => simp [hmv, hq] at h
      | none =>
        simp only [hmv, hq] at h
        by_cases hfromNd : (mv_fromListEq qFroms mvFroms && mv_nodupStr (mvItems.map Prod.snd)) = true
        · simp only [hfromNd, ↓reduceIte] at h
          simp only [Bool.and_eq_true] at hfromNd
          have hfromEq : qFroms = mvFroms := mv_fromListEq_sound qFroms mvFroms hfromNd.1
          have hnd : (mvItems.map Prod.snd).Nodup := mv_nodupStr_sound _ hfromNd.2
          split at h
          · rename_i hsub
            split at h
            · rename_i resConjs' qItems' hres hitems
              cases h
              subst hfromEq
              rw [hmv] at hvalid
              rw [Sql.evalQuery, Sql.evalSelect.eq_def] at hvalid
              rw [Sql.evalQuery, Sql.evalSelect.eq_def, Sql.evalQuery, Sql.evalSelect.eq_def]
              simp only [Sql.evalFroms, Sql.evalItem, hvalid,
                Sql.orderRows_nil, Sql.window, List.drop_zero, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.nil_append, List.map_map, Bool.false_eq_true, ↓reduceIte]
              have hCore :
                  ((((evalFroms db [] qFroms [[]]).filter fun lv => holdsAll db [lv] mvFilter).map
                      fun lv => [lookupCell (evalItems db [lv] [lv] mvItems)]).filter
                      fun lv => holdsAll db [lv] resConjs').map
                      (fun lv => evalItems db [lv] [lv] qItems') =
                  ((evalFroms db [] qFroms [[]]).filter fun lv => holdsAll db [lv] qFilter).map
                      (fun lv => evalItems db [lv] [lv] qItems) := by
                rw [List.filter_map, List.map_map, List.filter_filter]
                dsimp only [Function.comp_def]
                have hFilt :
                    (evalFroms db [] qFroms [[]]).filter
                      (fun lv => holdsAll db [[lookupCell (evalItems db [lv] [lv] mvItems)]] resConjs' &&
                        holdsAll db [lv] mvFilter) =
                    (evalFroms db [] qFroms [[]]).filter (fun lv => holdsAll db [lv] qFilter) := by
                  apply List.filter_congr
                  intro lv _
                  rw [Bool.and_comm]
                  rw [mv_remapFilter_holdsAll db mvItems hnd lv hres]
                  rw [← mv_holdsAll_flatMap_splitConjuncts db [lv] mvFilter,
                    ← mv_holdsAll_flatMap_splitConjuncts db [lv] qFilter]
                  exact mv_conjSubset_residual db lv
                    (mvFilter.flatMap mv_splitConjuncts) (qFilter.flatMap mv_splitConjuncts) hsub
                rw [hFilt]
                apply List.map_congr_left
                intro lv _
                exact mv_remapSelectItems_sound db mvItems hnd lv
                  [[lookupCell (evalItems db [lv] [lv] mvItems)]] [lv] hitems
              simpa [Function.comp_def, List.map_map] using
                congrArg (fun out => window qOff qLim (orderRows qOrd (if qDist then uniqueBy id out else out))) hCore
            · cases h
          · cases h
        · simp [hfromNd] at h

/-! ## 6. Case (c): Residual Aggregate / Rollup Match -/

private theorem mv_filter_append_filter_not_perm {β : Type} (p : β → Bool) :
    ∀ xs : List β, (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs
  | [] => .nil
  | x :: xs => by
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle (l₁ := xs.filter p) (a := x) (l₂ := xs.filter (fun y => !p y))).trans
        (List.Perm.cons x (mv_filter_append_filter_not_perm p xs))
    · simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact List.Perm.cons x (mv_filter_append_filter_not_perm p xs)

private theorem mv_groupBy_flatten_perm {β κ : Type} [DecidableEq κ] (key : β → κ) (xs : List β) :
    (groupBy key xs).flatten.Perm xs := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n → (groupBy key xs).flatten.Perm xs := by
    intro n; induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy, List.flatten_cons, List.cons_append]
        have hlt : (rest.filter (fun y => !decide (key y = key x))).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
        have hih := ih _ hlt
        have hpart := mv_filter_append_filter_not_perm (fun y => decide (key y = key x)) rest
        exact List.Perm.cons x ((List.Perm.append_left _ hih).trans hpart)
  exact aux xs.length xs (Nat.le_refl _)

/-- **Two-level `groupBy` Rollup Theorem**:
If `fKey` refines `cKey` (`fKey x = fKey y → cKey x = cKey y`), then grouping `xs` by
`fKey` and subsequently grouping those fine groups by `cKey` of their representative
produces groups in the exact same order as `groupBy cKey xs`, with identical
representative heads and permuted flattened contents. -/
private theorem mv_groupBy_rollup {β κ₁ κ₂ : Type} [DecidableEq κ₁] [DecidableEq κ₂]
    (d : β) (fKey : β → κ₁) (cKey : β → κ₂)
    (hRef : ∀ x y, fKey x = fKey y → cKey x = cKey y)
    (xs : List β) :
    Forall2 (fun (G : List (List β)) (H : List β) =>
      G ≠ [] ∧ H ≠ [] ∧ (G.headD []).headD d = H.headD d ∧ G.flatten.Perm H)
      (groupBy (fun g => cKey (g.headD d)) (groupBy fKey xs))
      (groupBy cKey xs) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      Forall2 (fun (G : List (List β)) (H : List β) =>
        G ≠ [] ∧ H ≠ [] ∧ (G.headD []).headD d = H.headD d ∧ G.flatten.Perm H)
        (groupBy (fun g => cKey (g.headD d)) (groupBy fKey xs))
        (groupBy cKey xs) := by
    intro n; induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]; exact .nil
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]; exact .nil
      | cons x rest =>
        simp only [groupBy, List.headD_cons]
        let restF := rest.filter (fun y => !decide (fKey y = fKey x))
        have hfiltEq :
            (groupBy fKey restF).filter (fun g => decide (cKey (g.headD d) = cKey x)) =
            groupBy fKey (restF.filter (fun y => decide (cKey y = cKey x))) := by
          rw [groupBy_filter_of_key_det fKey (fun y => decide (cKey y = cKey x)) restF
            (fun a _ b _ hab => by dsimp only; rw [hRef a b hab])]
          apply List.filter_congr
          intro g hg
          have hgn := groupBy_nonempty fKey restF g hg
          cases g with
          | nil => exact absurd rfl hgn
          | cons hd tl => rfl
        have hfiltNe :
            (groupBy fKey restF).filter (fun g => !decide (cKey (g.headD d) = cKey x)) =
            groupBy fKey (restF.filter (fun y => !decide (cKey y = cKey x))) := by
          rw [groupBy_filter_of_key_det fKey (fun y => !decide (cKey y = cKey x)) restF
            (fun a _ b _ hab => by dsimp only; rw [hRef a b hab])]
          apply List.filter_congr
          intro g hg
          have hgn := groupBy_nonempty fKey restF g hg
          cases g with
          | nil => exact absurd rfl hgn
          | cons hd tl => rfl
        have hrestNe :
            restF.filter (fun y => !decide (cKey y = cKey x)) =
            rest.filter (fun y => !decide (cKey y = cKey x)) := by
          dsimp only [restF]
          rw [List.filter_filter]
          apply List.filter_congr
          intro y _
          cases hcy : decide (cKey y = cKey x) with
          | true => simp
          | false =>
            have hne : fKey y ≠ fKey x := fun hfeq => by
              have := hRef y x hfeq
              simp [this] at hcy
            simp [hne]
        refine .cons ?_ ?_
        · refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl, ?_⟩
          simp only [List.flatten_cons, List.cons_append]
          apply List.Perm.cons x
          rw [hfiltEq]
          have hperm1 := mv_groupBy_flatten_perm fKey (restF.filter (fun y => decide (cKey y = cKey x)))
          apply (List.Perm.append_left _ hperm1).trans
          let ys := rest.filter (fun y => decide (cKey y = cKey x))
          have h1 : rest.filter (fun y => decide (fKey y = fKey x)) =
              ys.filter (fun y => decide (fKey y = fKey x)) := by
            dsimp only [ys]
            rw [List.filter_filter]
            apply List.filter_congr
            intro y _
            cases hfy : decide (fKey y = fKey x) with
            | false => simp
            | true =>
              have hceq := hRef y x (of_decide_eq_true hfy)
              simp [hceq]
          have h2 : restF.filter (fun y => decide (cKey y = cKey x)) =
              ys.filter (fun y => !decide (fKey y = fKey x)) := by
            dsimp only [restF, ys]
            rw [List.filter_filter, List.filter_filter]
            apply List.filter_congr
            intro y _; exact Bool.and_comm _ _
          rw [h1, h2]
          exact mv_filter_append_filter_not_perm (fun y => decide (fKey y = fKey x)) ys
        · rw [hfiltNe, hrestNe]
          exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
  exact aux xs.length xs (Nat.le_refl _)

/-- Find an MV output column computing `COUNT(*)` (either `.countStar` or `.agg .countStar _`). -/
private def mv_findCountStarCol (mvItems : List (Sql.Expr × String)) : Option String :=
  (mvItems.find? fun (ie, _) =>
    match ie with
    | .countStar => true
    | .agg .countStar _ => true
    | _ => false).map Prod.snd

/-- Find an MV output column computing `.agg fn arg`. -/
private def mv_findAggCol (mvItems : List (Sql.Expr × String)) (fn : AggFn) (arg : Sql.Expr) :
    Option String :=
  (mvItems.find? fun (ie, _) =>
    match ie with
    | .agg f a => f == fn && mv_exprEq a arg
    | _ => false).map Prod.snd

/- Remap a grouped `SELECT` expression `e` over `q` (with grouping keys `qKs`) into a
rollup expression over `mv.name` (at level 0, position 0):
- Grouping keys `qk ∈ qKs` projected by `mvItems` → `.col 0 0 mvCol`
- `COUNT(*)` → `SUM(.col 0 0 mvCntCol)`
- `COUNT(a)` → `SUM(.col 0 0 mvCntCol)`
- `SUM(a)` → `SUM(.col 0 0 mvSumCol)`
- `MIN(a)` → `MIN(.col 0 0 mvMinCol)`
- `MAX(a)` → `MAX(.col 0 0 mvMaxCol)`
- Scalar compound expressions built from the above recurse structurally. -/
mutual
private def mv_remapRollupExpr (mvItems : List (Sql.Expr × String)) (qKs : List Sql.Expr)
    (e : Sql.Expr) : Option Sql.Expr :=
  if qKs.any (mv_exprEq e) then
    (mv_findAggFreeCol mvItems e).map (.col 0 0)
  else
    match e with
    | .countStar =>
      (mv_findCountStarCol mvItems).map fun col => .agg .sum (.col 0 0 col)
    | .agg .countStar _ =>
      (mv_findCountStarCol mvItems).map fun col => .agg .sum (.col 0 0 col)
    | .agg .count a =>
      (mv_findAggCol mvItems .count a).map fun col => .agg .sum (.col 0 0 col)
    | .agg .sum a =>
      (mv_findAggCol mvItems .sum a).map fun col => .agg .sum (.col 0 0 col)
    | .agg .min a =>
      (mv_findAggCol mvItems .min a).map fun col => .agg .min (.col 0 0 col)
    | .agg .max a =>
      (mv_findAggCol mvItems .max a).map fun col => .agg .max (.col 0 0 col)
    | .lit v => some (.lit v)
    | .cmp op a b => do
      let a' ← mv_remapRollupExpr mvItems qKs a
      let b' ← mv_remapRollupExpr mvItems qKs b
      some (.cmp op a' b')
    | .arith op a b => do
      let a' ← mv_remapRollupExpr mvItems qKs a
      let b' ← mv_remapRollupExpr mvItems qKs b
      some (.arith op a' b')
    | .and a b => do
      let a' ← mv_remapRollupExpr mvItems qKs a
      let b' ← mv_remapRollupExpr mvItems qKs b
      some (.and a' b')
    | .or a b => do
      let a' ← mv_remapRollupExpr mvItems qKs a
      let b' ← mv_remapRollupExpr mvItems qKs b
      some (.or a' b')
    | .not a => (mv_remapRollupExpr mvItems qKs a).map .not
    | .isNull a => (mv_remapRollupExpr mvItems qKs a).map .isNull
    | .isNotNull a => (mv_remapRollupExpr mvItems qKs a).map .isNotNull
    | .caseWhen arms d => do
      let arms' ← mv_remapRollupArms mvItems qKs arms
      let d' ← mv_remapRollupExpr mvItems qKs d
      some (.caseWhen arms' d')
    | .size a => (mv_remapRollupExpr mvItems qKs a).map .size
    | .abs a => (mv_remapRollupExpr mvItems qKs a).map .abs
    | .strPred op a b => do
      let a' ← mv_remapRollupExpr mvItems qKs a
      let b' ← mv_remapRollupExpr mvItems qKs b
      some (.strPred op a' b')
    | .fn name xs => (mv_remapRollupExprList mvItems qKs xs).map (.fn name)
    | .array xs => (mv_remapRollupExprList mvItems qKs xs).map .array
    | _ => none

private def mv_remapRollupExprList (mvItems : List (Sql.Expr × String)) (qKs : List Sql.Expr) :
    List Sql.Expr → Option (List Sql.Expr)
  | [] => some []
  | x :: xs => do
    let x' ← mv_remapRollupExpr mvItems qKs x
    let xs' ← mv_remapRollupExprList mvItems qKs xs
    some (x' :: xs')

private def mv_remapRollupArms (mvItems : List (Sql.Expr × String)) (qKs : List Sql.Expr) :
    List (Sql.Expr × Sql.Expr) → Option (List (Sql.Expr × Sql.Expr))
  | [] => some []
  | (c, v) :: rest => do
    let c' ← mv_remapRollupExpr mvItems qKs c
    let v' ← mv_remapRollupExpr mvItems qKs v
    let rest' ← mv_remapRollupArms mvItems qKs rest
    some ((c', v') :: rest')
end

private def mv_remapRollupItems (mvItems : List (Sql.Expr × String)) (qKs : List Sql.Expr) :
    List (Sql.Expr × String) → Option (List (Sql.Expr × String))
  | [] => some []
  | (e, nm) :: rest => do
    let e' ← mv_remapRollupExpr mvItems qKs e
    let rest' ← mv_remapRollupItems mvItems qKs rest
    some ((e', nm) :: rest')

private def mv_remapGroupKeys (mvItems : List (Sql.Expr × String)) :
    List Sql.Expr → Option (List Sql.Expr)
  | [] => some []
  | k :: ks => do
    let col ← mv_findAggFreeCol mvItems k
    let ks' ← mv_remapGroupKeys mvItems ks
    some (.col 0 0 col :: ks')

private theorem mv_remapRollupItems_names (mvItems : List (Sql.Expr × String)) (qKs : List Sql.Expr) :
    ∀ {items items' : List (Sql.Expr × String)},
      mv_remapRollupItems mvItems qKs items = some items' →
      items'.map Prod.snd = items.map Prod.snd
  | [], _, h => by simp [mv_remapRollupItems] at h; subst h; rfl
  | (e, nm) :: rest, items', h => by
    unfold mv_remapRollupItems at h
    cases he : mv_remapRollupExpr mvItems qKs e with
    | none => simp [he] at h
    | some e' =>
      cases hr : mv_remapRollupItems mvItems qKs rest with
      | none => simp [he, hr] at h
      | some rest' =>
        simp [he, hr] at h; subst h
        simp [mv_remapRollupItems_names mvItems qKs hr]

private theorem mv_remapGroupKeys_evalKeys {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mvItems : List (Sql.Expr × String))
    (hnd : (mvItems.map Prod.snd).Nodup)
    (g : List (Level α)) :
    ∀ {ks ks' : List Sql.Expr}, mv_remapGroupKeys mvItems ks = some ks' →
      evalKeys db [[lookupCell (evalItems db [g.headD []] g mvItems)]] ks' =
      evalKeys db [g.headD []] ks
  | [], ks', h => by simp [mv_remapGroupKeys] at h; subst h; rfl
  | k :: rest, ks', h => by
    unfold mv_remapGroupKeys at h
    cases hc : mv_findAggFreeCol mvItems k with
    | none => simp [hc] at h
    | some col =>
      cases hr : mv_remapGroupKeys mvItems rest with
      | none => simp [hc, hr] at h
      | some rest' =>
        simp [hc, hr] at h; subst h
        obtain ⟨hmem, hnoAgg⟩ := mv_findAggFreeCol_sound hc
        simp only [evalKeys, evalExpr, lookupCol, List.getElem?_cons_zero]
        rw [mv_lookupCell_evalItems_mem db [g.headD []] g mvItems hnd hmem,
          mv_evalExpr_noAgg_grp_indep db [g.headD []] g [] k hnoAgg,
          mv_remapGroupKeys_evalKeys db mvItems hnd g hr]

private theorem mv_sum_map_length {β : Type} (G : List (List β)) :
    (G.map List.length).sum = G.flatten.length := by
  induction G with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ih]

private theorem mv_filterMap_id_map_some {α : Type} (xs : List α) :
    (xs.map some).filterMap id = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

private theorem mv_filterMap_id_map_some_comp {α β γ : Type} (f : α → β) (g : β → γ) (xs : List α) :
    (xs.map fun x => some (g (f x))).filterMap id = (xs.map f).map g := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

private theorem mv_filterMap_id_flatten {α β : Type} (f : β → Option α) (G : List (List β)) :
    (G.map fun g => (g.map f).filterMap id).flatten = (G.flatten.map f).filterMap id := by
  induction G with
  | nil => rfl
  | cons g gs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, List.filterMap_append, ih]

private theorem mv_findCountStarCol_eval {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mvItems : List (Sql.Expr × String))
    (hnd : (mvItems.map Prod.snd).Nodup) {col : String}
    (h : mv_findCountStarCol mvItems = some col) (g : List (Level α)) :
    lookupCell (evalItems db [g.headD []] g mvItems) col = some (Scalar.ofNat g.length) := by
  unfold mv_findCountStarCol at h
  cases hf : mvItems.find? (fun (ie, _) =>
      match ie with | .countStar => true | .agg .countStar _ => true | _ => false) with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨ie, nm⟩
    rw [hf] at h; cases h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    rw [mv_lookupCell_evalItems_mem db [g.headD []] g mvItems hnd hmem]
    cases ie with
    | countStar => rfl
    | agg fn a =>
      cases fn <;> simp at hpred
      simp [evalExpr, aggCells]
    | _ => simp at hpred

private theorem mv_findAggCol_eval {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mvItems : List (Sql.Expr × String))
    (hnd : (mvItems.map Prod.snd).Nodup) {fn : AggFn} {arg : Sql.Expr} {col : String}
    (h : mv_findAggCol mvItems fn arg = some col) (g : List (Level α)) :
    lookupCell (evalItems db [g.headD []] g mvItems) col =
    aggCells fn (g.map fun lv => evalExpr db [lv] [] arg) := by
  unfold mv_findAggCol at h
  cases hf : mvItems.find? (fun (ie, _) =>
      match ie with | .agg f a => f == fn && mv_exprEq a arg | _ => false) with
  | none => simp [hf] at h
  | some p =>
    rcases p with ⟨ie, nm⟩
    rw [hf] at h; cases h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    rw [mv_lookupCell_evalItems_mem db [g.headD []] g mvItems hnd hmem]
    cases ie with
    | agg f a =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases hpred with ⟨rfl, ha⟩
      rw [mv_exprEq_sound a arg ha]
      simp [evalExpr]
    | _ => simp at hpred

private def mv_mkMvLevel {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mvItems : List (Sql.Expr × String)) (g : List (Level α)) : Level α :=
  [lookupCell (evalItems db [g.headD []] g mvItems)]

mutual
private theorem mv_remapRollupExpr_sound {α : Type} [Scalar α] [DecidableEq α] [MvRollupLaws α]
    (db : Tables α) (mvItems : List (Sql.Expr × String)) (qKs : List Sql.Expr)
    (hnd : (mvItems.map Prod.snd).Nodup)
    (G : List (List (Level α))) (H : List (Level α))
    (hPerm : G.flatten.Perm H)
    (hRep : qKs ≠ [] → G ≠ [] ∧ (G.headD []).headD [] = H.headD []) :
    ∀ (e e' : Sql.Expr), mv_remapRollupExpr mvItems qKs e = some e' →
      evalExpr db [(G.map (mv_mkMvLevel db mvItems)).headD []]
        (G.map (mv_mkMvLevel db mvItems)) e' =
      evalExpr db [H.headD []] H e
  | e, e', h => by
    unfold mv_remapRollupExpr at h
    split at h
    · rename_i hkey
      have hqne : qKs ≠ [] := by
        intro hnil; simp [hnil] at hkey
      obtain ⟨hGne, hHeadEq⟩ := hRep hqne
      cases hc : mv_findAggFreeCol mvItems e with
      | none => simp [hc] at h
      | some col =>
        simp [hc] at h; subst h
        obtain ⟨hmem, hnoAgg⟩ := mv_findAggFreeCol_sound hc
        cases G with
        | nil => exact absurd rfl hGne
        | cons g0 gs =>
          simp only [List.map_cons, List.headD_cons] at hHeadEq ⊢
          simp only [evalExpr, lookupCol, List.getElem?_cons_zero, mv_mkMvLevel]
          rw [mv_lookupCell_evalItems_mem db [g0.headD []] g0 mvItems hnd hmem,
            mv_evalExpr_noAgg_grp_indep db [g0.headD []] g0 H e hnoAgg, hHeadEq]
    · cases e with
      | countStar =>
        dsimp only at h
        cases hc : mv_findCountStarCol mvItems with
        | none => simp [hc] at h
        | some col =>
          simp [hc] at h; subst h
          simp only [evalExpr, aggCells, List.map_map, Function.comp_def]
          have hmap : (G.map (fun x => lookupCol ([] ++ [mv_mkMvLevel db mvItems x]) 0 0 col)) =
              G.map (fun g => some (Scalar.ofNat g.length)) := by
            apply List.map_congr_left
            intro g _
            simp only [List.nil_append, lookupCol, List.getElem?_cons_zero, mv_mkMvLevel]
            exact mv_findCountStarCol_eval db mvItems hnd hc g
          have hdrop : ([(G.map (mv_mkMvLevel db mvItems)).headD []]).dropLast = [] := rfl
          rw [hdrop, hmap, mv_filterMap_id_map_some_comp List.length (Scalar.ofNat (α := α)) G,
            MvRollupLaws.sum_ofNat, mv_sum_map_length, hPerm.length_eq]
      | agg fn a =>
        cases fn with
        | countStar =>
          dsimp only at h
          cases hc : mv_findCountStarCol mvItems with
          | none => simp [hc] at h
          | some col =>
            simp [hc] at h; subst h
            simp only [evalExpr, aggCells, List.map_map, Function.comp_def]
            have hdrop : ([(G.map (mv_mkMvLevel db mvItems)).headD []]).dropLast = [] := rfl
            have hmap : (G.map (fun x => lookupCol ([] ++ [mv_mkMvLevel db mvItems x]) 0 0 col)) =
                G.map (fun g => some (Scalar.ofNat g.length)) := by
              apply List.map_congr_left
              intro g _
              simp only [List.nil_append, lookupCol, List.getElem?_cons_zero, mv_mkMvLevel]
              exact mv_findCountStarCol_eval db mvItems hnd hc g
            rw [hdrop, hmap, mv_filterMap_id_map_some_comp List.length (Scalar.ofNat (α := α)) G,
              MvRollupLaws.sum_ofNat, mv_sum_map_length, List.length_map, hPerm.length_eq]
        | count =>
          dsimp only at h
          cases hc : mv_findAggCol mvItems .count a with
          | none => simp [hc] at h
          | some col =>
            simp [hc] at h; subst h
            simp only [evalExpr, aggCells, List.map_map, Function.comp_def]
            have hdrop : ([(G.map (mv_mkMvLevel db mvItems)).headD []]).dropLast = [] := rfl
            have hdropH : ([H.headD []]).dropLast = [] := rfl
            rw [hdrop, hdropH]
            let f : Level α → Option α := fun lv => evalExpr db [lv] [] a
            have hmap : (G.map (fun x => lookupCol ([] ++ [mv_mkMvLevel db mvItems x]) 0 0 col)) =
                G.map (fun g => some (Scalar.ofNat ((g.map f).filterMap id).length)) := by
              apply List.map_congr_left
              intro g _
              simp only [List.nil_append, lookupCol, List.getElem?_cons_zero, mv_mkMvLevel]
              exact mv_findAggCol_eval db mvItems hnd hc g
            rw [hmap, mv_filterMap_id_map_some_comp (fun g => ((g.map f).filterMap id).length)
              (Scalar.ofNat (α := α)) G, MvRollupLaws.sum_ofNat]
            have hlen : (G.map fun g => ((g.map f).filterMap id).length).sum =
                ((H.map f).filterMap id).length := by
              have h1 : (G.map fun g => ((g.map f).filterMap id).length) =
                  (G.map fun g => (g.map f).filterMap id).map List.length := by
                rw [List.map_map]; rfl
              rw [h1, mv_sum_map_length, mv_filterMap_id_flatten]
              exact ((hPerm.map f).filterMap id).length_eq
            simpa [f] using congrArg (fun n => some (Scalar.ofNat (α := α) n)) hlen
        | sum =>
          dsimp only at h
          cases hc : mv_findAggCol mvItems .sum a with
          | none => simp [hc] at h
          | some col =>
            simp [hc] at h; subst h
            simp only [evalExpr, aggCells, List.map_map, Function.comp_def]
            have hdrop : ([(G.map (mv_mkMvLevel db mvItems)).headD []]).dropLast = [] := rfl
            have hdropH : ([H.headD []]).dropLast = [] := rfl
            rw [hdrop, hdropH]
            let f : Level α → Option α := fun lv => evalExpr db [lv] [] a
            have hmap : (G.map (fun x => lookupCol ([] ++ [mv_mkMvLevel db mvItems x]) 0 0 col)) =
                G.map (fun g => some (Scalar.sum ((g.map f).filterMap id))) := by
              apply List.map_congr_left
              intro g _
              simp only [List.nil_append, lookupCol, List.getElem?_cons_zero, mv_mkMvLevel]
              exact mv_findAggCol_eval db mvItems hnd hc g
            rw [hmap, mv_filterMap_id_map_some_comp (fun g => (g.map f).filterMap id) Scalar.sum G,
              MvRollupLaws.sum_flatten, mv_filterMap_id_flatten]
            simpa [f] using congrArg some (MvRollupLaws.sum_perm ((hPerm.map f).filterMap id))
        | min =>
          dsimp only at h
          cases hc : mv_findAggCol mvItems .min a with
          | none => simp [hc] at h
          | some col =>
            simp [hc] at h; subst h
            simp only [evalExpr, aggCells, List.map_map, Function.comp_def]
            have hdrop : ([(G.map (mv_mkMvLevel db mvItems)).headD []]).dropLast = [] := rfl
            have hdropH : ([H.headD []]).dropLast = [] := rfl
            rw [hdrop, hdropH]
            let f : Level α → Option α := fun lv => evalExpr db [lv] [] a
            have hmap : (G.map (fun x => lookupCol ([] ++ [mv_mkMvLevel db mvItems x]) 0 0 col)) =
                G.map (fun g => Scalar.min ((g.map f).filterMap id)) := by
              apply List.map_congr_left
              intro g _
              simp only [List.nil_append, lookupCol, List.getElem?_cons_zero, mv_mkMvLevel]
              exact mv_findAggCol_eval db mvItems hnd hc g
            rw [hmap]
            have hfm : (G.map fun g => Scalar.min ((g.map f).filterMap id)).filterMap id =
                (G.map fun g => (g.map f).filterMap id).filterMap Scalar.min := by
              rw [List.filterMap_map, List.filterMap_map]; rfl
            rw [hfm, MvRollupLaws.min_flatten, mv_filterMap_id_flatten]
            simpa [f] using MvRollupLaws.min_perm ((hPerm.map f).filterMap id)
        | max =>
          dsimp only at h
          cases hc : mv_findAggCol mvItems .max a with
          | none => simp [hc] at h
          | some col =>
            simp [hc] at h; subst h
            simp only [evalExpr, aggCells, List.map_map, Function.comp_def]
            have hdrop : ([(G.map (mv_mkMvLevel db mvItems)).headD []]).dropLast = [] := rfl
            have hdropH : ([H.headD []]).dropLast = [] := rfl
            rw [hdrop, hdropH]
            let f : Level α → Option α := fun lv => evalExpr db [lv] [] a
            have hmap : (G.map (fun x => lookupCol ([] ++ [mv_mkMvLevel db mvItems x]) 0 0 col)) =
                G.map (fun g => Scalar.max ((g.map f).filterMap id)) := by
              apply List.map_congr_left
              intro g _
              simp only [List.nil_append, lookupCol, List.getElem?_cons_zero, mv_mkMvLevel]
              exact mv_findAggCol_eval db mvItems hnd hc g
            rw [hmap]
            have hfm : (G.map fun g => Scalar.max ((g.map f).filterMap id)).filterMap id =
                (G.map fun g => (g.map f).filterMap id).filterMap Scalar.max := by
              rw [List.filterMap_map, List.filterMap_map]; rfl
            rw [hfm, MvRollupLaws.max_flatten, mv_filterMap_id_flatten]
            simpa [f] using MvRollupLaws.max_perm ((hPerm.map f).filterMap id)
        | countDistinct | avg | collect | collectDistinct | collectList => cases h
      | lit v => cases h; rfl
      | cmp op a b =>
        dsimp only at h
        cases ha : mv_remapRollupExpr mvItems qKs a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : mv_remapRollupExpr mvItems qKs b with
          | none => simp [ha, hb] at h
          | some b' =>
            simp [ha, hb] at h; subst h
            simp only [evalExpr,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep a a' ha,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep b b' hb]
      | arith op a b =>
        dsimp only at h
        cases ha : mv_remapRollupExpr mvItems qKs a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : mv_remapRollupExpr mvItems qKs b with
          | none => simp [ha, hb] at h
          | some b' =>
            simp [ha, hb] at h; subst h
            simp only [evalExpr,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep a a' ha,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep b b' hb]
      | and a b =>
        dsimp only at h
        cases ha : mv_remapRollupExpr mvItems qKs a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : mv_remapRollupExpr mvItems qKs b with
          | none => simp [ha, hb] at h
          | some b' =>
            simp [ha, hb] at h; subst h
            simp only [evalExpr,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep a a' ha,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep b b' hb]
      | or a b =>
        dsimp only at h
        cases ha : mv_remapRollupExpr mvItems qKs a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : mv_remapRollupExpr mvItems qKs b with
          | none => simp [ha, hb] at h
          | some b' =>
            simp [ha, hb] at h; subst h
            simp only [evalExpr,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep a a' ha,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep b b' hb]
      | not a =>
        dsimp only at h
        cases ha : mv_remapRollupExpr mvItems qKs a with
        | none => simp [ha] at h
        | some a' =>
          simp [ha] at h; subst h
          simp only [evalExpr, mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep a a' ha]
      | isNull a =>
        dsimp only at h
        cases ha : mv_remapRollupExpr mvItems qKs a with
        | none => simp [ha] at h
        | some a' =>
          simp [ha] at h; subst h
          simp only [evalExpr, mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep a a' ha]
      | isNotNull a =>
        dsimp only at h
        cases ha : mv_remapRollupExpr mvItems qKs a with
        | none => simp [ha] at h
        | some a' =>
          simp [ha] at h; subst h
          simp only [evalExpr, mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep a a' ha]
      | caseWhen arms d =>
        dsimp only at h
        cases ha : mv_remapRollupArms mvItems qKs arms with
        | none => simp [ha] at h
        | some arms' =>
          cases hd : mv_remapRollupExpr mvItems qKs d with
          | none => simp [ha, hd] at h
          | some d' =>
            simp [ha, hd] at h; subst h
            simp only [evalExpr,
              mv_remapRollupArms_sound db mvItems qKs hnd G H hPerm hRep arms arms' ha,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep d d' hd]
      | size a =>
        dsimp only at h
        cases ha : mv_remapRollupExpr mvItems qKs a with
        | none => simp [ha] at h
        | some a' =>
          simp [ha] at h; subst h
          simp only [evalExpr, mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep a a' ha]
      | abs a =>
        dsimp only at h
        cases ha : mv_remapRollupExpr mvItems qKs a with
        | none => simp [ha] at h
        | some a' =>
          simp [ha] at h; subst h
          simp only [evalExpr, mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep a a' ha]
      | strPred op a b =>
        dsimp only at h
        cases ha : mv_remapRollupExpr mvItems qKs a with
        | none => simp [ha] at h
        | some a' =>
          cases hb : mv_remapRollupExpr mvItems qKs b with
          | none => simp [ha, hb] at h
          | some b' =>
            simp [ha, hb] at h; subst h
            simp only [evalExpr,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep a a' ha,
              mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep b b' hb]
      | fn name xs =>
        dsimp only at h
        cases hxs : mv_remapRollupExprList mvItems qKs xs with
        | none => simp [hxs] at h
        | some xs' =>
          simp [hxs] at h; subst h
          simp only [evalExpr,
            mv_remapRollupExprList_sound db mvItems qKs hnd G H hPerm hRep xs xs' hxs]
      | array xs =>
        dsimp only at h
        cases hxs : mv_remapRollupExprList mvItems qKs xs with
        | none => simp [hxs] at h
        | some xs' =>
          simp [hxs] at h; subst h
          simp only [evalExpr,
            mv_remapRollupExprList_sound db mvItems qKs hnd G H hPerm hRep xs xs' hxs]
      | col _ _ _ | «exists» _ | sub _ => cases h

private theorem mv_remapRollupExprList_sound {α : Type} [Scalar α] [DecidableEq α] [MvRollupLaws α]
    (db : Tables α) (mvItems : List (Sql.Expr × String)) (qKs : List Sql.Expr)
    (hnd : (mvItems.map Prod.snd).Nodup)
    (G : List (List (Level α))) (H : List (Level α))
    (hPerm : G.flatten.Perm H)
    (hRep : qKs ≠ [] → G ≠ [] ∧ (G.headD []).headD [] = H.headD []) :
    ∀ (xs xs' : List Sql.Expr), mv_remapRollupExprList mvItems qKs xs = some xs' →
      evalValues db [(G.map (mv_mkMvLevel db mvItems)).headD []]
        (G.map (mv_mkMvLevel db mvItems)) xs' =
      evalValues db [H.headD []] H xs
  | [], xs', h => by simp [mv_remapRollupExprList] at h; subst h; rfl
  | x :: xs, xs', h => by
    unfold mv_remapRollupExprList at h
    cases hx : mv_remapRollupExpr mvItems qKs x with
    | none => simp [hx] at h
    | some x' =>
      cases hxs : mv_remapRollupExprList mvItems qKs xs with
      | none => simp [hx, hxs] at h
      | some rest' =>
        simp [hx, hxs] at h; subst h
        simp only [evalValues,
          mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep x x' hx,
          mv_remapRollupExprList_sound db mvItems qKs hnd G H hPerm hRep xs rest' hxs]

private theorem mv_remapRollupArms_sound {α : Type} [Scalar α] [DecidableEq α] [MvRollupLaws α]
    (db : Tables α) (mvItems : List (Sql.Expr × String)) (qKs : List Sql.Expr)
    (hnd : (mvItems.map Prod.snd).Nodup)
    (G : List (List (Level α))) (H : List (Level α))
    (hPerm : G.flatten.Perm H)
    (hRep : qKs ≠ [] → G ≠ [] ∧ (G.headD []).headD [] = H.headD []) :
    ∀ (arms arms' : List (Sql.Expr × Sql.Expr)), mv_remapRollupArms mvItems qKs arms = some arms' →
      evalArms db [(G.map (mv_mkMvLevel db mvItems)).headD []]
        (G.map (mv_mkMvLevel db mvItems)) arms' =
      evalArms db [H.headD []] H arms
  | [], arms', h => by simp [mv_remapRollupArms] at h; subst h; rfl
  | (c, v) :: rest, arms', h => by
    unfold mv_remapRollupArms at h
    cases hc : mv_remapRollupExpr mvItems qKs c with
    | none => simp [hc] at h
    | some c' =>
      cases hv : mv_remapRollupExpr mvItems qKs v with
      | none => simp [hc, hv] at h
      | some v' =>
        cases hr : mv_remapRollupArms mvItems qKs rest with
        | none => simp [hc, hv, hr] at h
        | some rest' =>
          simp [hc, hv, hr] at h; subst h
          simp only [evalArms,
            mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep c c' hc,
            mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep v v' hv,
            mv_remapRollupArms_sound db mvItems qKs hnd G H hPerm hRep rest rest' hr]
end

private theorem mv_remapRollupItems_sound {α : Type} [Scalar α] [DecidableEq α] [MvRollupLaws α]
    (db : Tables α) (mvItems : List (Sql.Expr × String)) (qKs : List Sql.Expr)
    (hnd : (mvItems.map Prod.snd).Nodup)
    (G : List (List (Level α))) (H : List (Level α))
    (hPerm : G.flatten.Perm H)
    (hRep : qKs ≠ [] → G ≠ [] ∧ (G.headD []).headD [] = H.headD []) :
    ∀ {items items' : List (Sql.Expr × String)},
      mv_remapRollupItems mvItems qKs items = some items' →
      evalItems db [(G.map (mv_mkMvLevel db mvItems)).headD []]
        (G.map (mv_mkMvLevel db mvItems)) items' =
      evalItems db [H.headD []] H items
  | [], _, h => by simp [mv_remapRollupItems] at h; subst h; rfl
  | (e, nm) :: rest, items', h => by
    unfold mv_remapRollupItems at h
    cases he : mv_remapRollupExpr mvItems qKs e with
    | none => simp [he] at h
    | some e' =>
      cases hr : mv_remapRollupItems mvItems qKs rest with
      | none => simp [he, hr] at h
      | some rest' =>
        simp [he, hr] at h; subst h
        simp only [evalItems,
          mv_remapRollupExpr_sound db mvItems qKs hnd G H hPerm hRep e e' he,
          mv_remapRollupItems_sound db mvItems qKs hnd G H hPerm hRep hr]

private theorem mv_keys_subset_refines {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (mvKs qKs : List Sql.Expr)
    (hsub : qKs.all (fun qk => mvKs.any (mv_exprEq qk)) = true)
    (lv₁ lv₂ : Level α) (hEq : evalKeys db [lv₁] mvKs = evalKeys db [lv₂] mvKs) :
    evalKeys db [lv₁] qKs = evalKeys db [lv₂] qKs := by
  rw [evalKeys_map, evalKeys_map] at hEq ⊢
  have hmem : ∀ k ∈ mvKs, evalExpr db [lv₁] [] k = evalExpr db [lv₂] [] k := by
    intro k hk
    have aux : ∀ ks : List Sql.Expr,
        ks.map (evalExpr db [lv₁] []) = ks.map (evalExpr db [lv₂] []) →
        ∀ x ∈ ks, evalExpr db [lv₁] [] x = evalExpr db [lv₂] [] x := by
      intro ks hks
      induction ks with
      | nil => intro _ hx; cases hx
      | cons hd tl ih =>
        simp only [List.map_cons, List.cons.injEq] at hks
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hks.1
        · exact ih hks.2 x hx
    exact aux mvKs hEq k hk
  apply List.map_congr_left
  intro qk hqk
  have hany := (List.all_eq_true.mp hsub) qk hqk
  obtain ⟨mk, hmk, hbe⟩ := List.any_eq_true.mp hany
  have := mv_exprEq_sound qk mk hbe
  subst this
  exact hmem qk hmk

/-- Try to rewrite a grouped query `q` by rolling up a finer-grained grouped
materialized view `mv` over the same `froms` and `WHERE`. -/
def mv_tryRollupMatch (mv : MvDef) (q : Sql.Query) : Option Sql.Query :=
  match mv.query, q with
  | .mk false mvItems mvFroms mvFilter (some mvKs) [] 0 none,
    .mk qDist qItems qFroms qFilter (some qKs) qOrd qOff qLim =>
      if mv_fromListEq qFroms mvFroms && mv_exprListEq qFilter mvFilter &&
         mv_nodupStr (mvItems.map Prod.snd) &&
         qKs.all (fun qk => mvKs.any (mv_exprEq qk)) then
        match mv_remapGroupKeys mvItems qKs, mv_remapRollupItems mvItems qKs qItems with
        | some qKs', some qItems' =>
          some (.mk qDist qItems' [.item (.table mv.name)] [] (some qKs') qOrd qOff qLim)
        | _, _ => none
      else none
  | _, _ => none

theorem mv_tryRollupMatch_outputNames (mv : MvDef) (q q' : Sql.Query)
    (h : mv_tryRollupMatch mv q = some q') :
    q'.outputNames = q.outputNames := by
  unfold mv_tryRollupMatch at h
  cases hmv : mv.query with
  | unionAll _ _ _ => simp [hmv] at h
  | mk md mvItems mvFroms mvFilter mGrp mOrd mOff mLim =>
    cases md <;> cases mGrp <;> cases mOrd <;> cases mOff <;> cases mLim <;> try (simp [hmv] at h)
    rename_i mvKs
    cases hq : q with
    | unionAll _ _ _ => simp [hmv, hq] at h
    | mk qDist qItems qFroms qFilter qGrp qOrd qOff qLim =>
      cases qGrp with
      | none => simp [hmv, hq] at h
      | some qKs =>
        simp only [hmv, hq] at h
        split at h
        · split at h
          · rename_i qKs' qItems' _ hitems
            cases h
            exact mv_remapRollupItems_names mvItems qKs hitems
          · cases h
        · cases h

theorem mv_tryRollupMatch_sound {α : Type} [Scalar α] [DecidableEq α] [MvRollupLaws α]
    (db : Tables α) (mv : MvDef) (q q' : Sql.Query)
    (hvalid : db mv.name = (Sql.evalQuery db mv.query).map Sql.lookupCell)
    (h : mv_tryRollupMatch mv q = some q') :
    Sql.evalQuery db q' = Sql.evalQuery db q := by
  unfold mv_tryRollupMatch at h
  cases hmv : mv.query with
  | unionAll _ _ _ => simp [hmv] at h
  | mk md mvItems mvFroms mvFilter mGrp mOrd mOff mLim =>
    cases md <;> cases mGrp <;> cases mOrd <;> cases mOff <;> cases mLim <;> try (simp [hmv] at h; done)
    rename_i mvKs
    cases hq : q with
    | unionAll _ _ _ => simp [hmv, hq] at h
    | mk qDist qItems qFroms qFilter qGrp qOrd qOff qLim =>
      cases qGrp with
      | none => simp [hmv, hq] at h
      | some qKs =>
        simp only [hmv, hq] at h
        by_cases hcond : (mv_fromListEq qFroms mvFroms && mv_exprListEq qFilter mvFilter &&
            mv_nodupStr (mvItems.map Prod.snd) &&
            qKs.all (fun qk => mvKs.any (mv_exprEq qk))) = true
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true] at hcond
          rcases hcond with ⟨⟨⟨hfr, hfi⟩, hndB⟩, hsub⟩
          have hfrEq : qFroms = mvFroms := mv_fromListEq_sound qFroms mvFroms hfr
          have hfiEq : qFilter = mvFilter := mv_exprListEq_sound qFilter mvFilter hfi
          have hnd : (mvItems.map Prod.snd).Nodup := mv_nodupStr_sound _ hndB
          split at h
          · rename_i qKs' qItems' hks hitems
            cases h
            subst hfrEq; subst hfiEq
            rw [hmv] at hvalid
            rw [Sql.evalQuery, Sql.evalSelect.eq_def] at hvalid
            rw [Sql.evalQuery, Sql.evalSelect.eq_def, Sql.evalQuery, Sql.evalSelect.eq_def]
            simp only [Sql.evalFroms, Sql.evalItem, hvalid,
              Sql.holdsAll, Sql.orderRows_nil, Sql.window, List.drop_zero,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
              Bool.false_eq_true, ↓reduceIte,
              List.filter_eq_self.mpr (fun _ _ => rfl)]
            generalize (evalFroms db [] qFroms [[]]).filter (fun lv => holdsAll db [lv] qFilter) = kept
            -- Relate the output rows before DISTINCT / ORDER BY / LIMIT.
            suffices hCore :
                ((match qKs' with
                  | [] =>
                    [(((match mvKs with
                        | [] => [(kept.headD [], kept)]
                        | _ :: _ => (groupBy (fun lv => evalKeys db [lv] mvKs) kept).map
                            fun (g : List (Level α)) => (g.headD [], g)).map
                        (fun (p : Level α × List (Level α)) => [lookupCell (evalItems db [p.1] p.2 mvItems)])).headD [],
                      (match mvKs with
                        | [] => [(kept.headD [], kept)]
                        | _ :: _ => (groupBy (fun lv => evalKeys db [lv] mvKs) kept).map
                            fun (g : List (Level α)) => (g.headD [], g)).map
                        (fun (p : Level α × List (Level α)) => [lookupCell (evalItems db [p.1] p.2 mvItems)]))]
                  | _ :: _ =>
                    (groupBy (fun lv => evalKeys db [lv] qKs')
                      ((match mvKs with
                        | [] => [(kept.headD [], kept)]
                        | _ :: _ => (groupBy (fun lv => evalKeys db [lv] mvKs) kept).map
                            fun (g : List (Level α)) => (g.headD [], g)).map
                        (fun (p : Level α × List (Level α)) => [lookupCell (evalItems db [p.1] p.2 mvItems)]))).map
                      fun (g : List (Level α)) => (g.headD [], g)).map
                  fun (p : Level α × List (Level α)) => evalItems db [p.1] p.2 qItems') =
                ((match qKs with
                  | [] => [(kept.headD [], kept)]
                  | _ :: _ => (groupBy (fun lv => evalKeys db [lv] qKs) kept).map
                      fun (g : List (Level α)) => (g.headD [], g)).map
                  fun (p : Level α × List (Level α)) => evalItems db [p.1] p.2 qItems) by
              have hmvMap :
                  (((match mvKs with
                      | [] => [(kept.headD [], kept)]
                      | _ :: _ => (groupBy (fun lv => evalKeys db [lv] mvKs) kept).map
                          fun (g : List (Level α)) => (g.headD [], g)).map
                      fun (p : Level α × List (Level α)) => evalItems db [p.1] p.2 mvItems).map lookupCell).map (fun row => [row]) =
                  (match mvKs with
                    | [] => [(kept.headD [], kept)]
                    | _ :: _ => (groupBy (fun lv => evalKeys db [lv] mvKs) kept).map
                        fun (g : List (Level α)) => (g.headD [], g)).map
                    fun (p : Level α × List (Level α)) => [lookupCell (evalItems db [p.1] p.2 mvItems)] := by
                simp [List.map_map, Function.comp_def]
              have hCore' := congrArg
                (fun out => window qOff qLim (orderRows qOrd (if qDist then uniqueBy id out else out))) hCore
              cases qKs' <;> cases qKs <;> cases mvKs <;>
                simpa [hmvMap, List.map_map, Function.comp_def] using hCore'
            cases qKs with
            | nil =>
              cases hks' : qKs' with
              | cons _ _ => simp [mv_remapGroupKeys] at hks; rw [hks'] at hks; cases hks
              | nil =>
                cases mvKs with
                | nil =>
                  simp only [List.map_cons, List.map_nil]
                  have hG : [kept].map (mv_mkMvLevel db mvItems) =
                      [[lookupCell (evalItems db [kept.headD []] kept mvItems)]] := rfl
                  have hitem := mv_remapRollupItems_sound db mvItems [] hnd [kept] kept
                    (by simp) (fun hne => absurd rfl hne) hitems
                  simpa [hG] using hitem
                | cons mk mks =>
                  simp only [List.map_cons, List.map_nil, List.map_map]
                  have hG : (groupBy (fun lv => evalKeys db [lv] (mk :: mks)) kept).map
                        (mv_mkMvLevel db mvItems) =
                      (groupBy (fun lv => evalKeys db [lv] (mk :: mks)) kept).map
                        (fun g => [lookupCell (evalItems db [g.headD []] g mvItems)]) := rfl
                  have hitem := mv_remapRollupItems_sound db mvItems [] hnd
                    (groupBy (fun lv => evalKeys db [lv] (mk :: mks)) kept) kept
                    (mv_groupBy_flatten_perm _ kept) (fun hne => absurd rfl hne) hitems
                  simpa [Function.comp_def, hG] using hitem
            | cons qk qksTail =>
              -- Since `qk ∈ mvKs`, `mvKs` must be non-empty.
              cases mvKs with
              | nil => simp at hsub
              | cons mk mks =>
                -- `qKs'` is also non-empty.
                cases hks' : qKs' with
                | nil =>
                  unfold mv_remapGroupKeys at hks
                  cases hc : mv_findAggFreeCol mvItems qk <;> simp [hc] at hks
                  cases hr : mv_remapGroupKeys mvItems qksTail <;> simp [hr, hks'] at hks
                | cons qk' qksTail' =>
                  rw [hks'] at hks
                  dsimp only
                  have hmapEq :
                      ((groupBy (fun lv => evalKeys db [lv] (mk :: mks)) kept).map
                          fun g => (g.headD [], g)).map
                        (fun p => [lookupCell (evalItems db [p.1] p.2 mvItems)]) =
                      (groupBy (fun lv => evalKeys db [lv] (mk :: mks)) kept).map
                        (mv_mkMvLevel db mvItems) := by
                    rw [List.map_map]; rfl
                  rw [hmapEq, groupBy_map]
                  have hkeyCongr :
                      groupBy (fun g => evalKeys db [mv_mkMvLevel db mvItems g] (qk' :: qksTail'))
                        (groupBy (fun lv => evalKeys db [lv] (mk :: mks)) kept) =
                      groupBy (fun g => evalKeys db [g.headD []] (qk :: qksTail))
                        (groupBy (fun lv => evalKeys db [lv] (mk :: mks)) kept) := by
                    apply groupBy_congr_fun
                    intro g _
                    exact mv_remapGroupKeys_evalKeys db mvItems hnd g hks
                  rw [hkeyCongr, List.map_map, List.map_map, List.map_map]
                  have hRollup := mv_groupBy_rollup ([] : Level α)
                    (fun lv => evalKeys db [lv] (mk :: mks))
                    (fun lv => evalKeys db [lv] (qk :: qksTail))
                    (mv_keys_subset_refines db (mk :: mks) (qk :: qksTail) hsub) kept
                  exact Forall2.map_eq (fun G H hGH => by
                    rcases hGH with ⟨hGne, _, hHead, hPerm⟩
                    exact mv_remapRollupItems_sound db mvItems (qk :: qksTail) hnd G H hPerm
                      (fun _ => ⟨hGne, hHead⟩) hitems) hRollup
          · cases h
        · simp [hcond] at h

/-! ## 7. Top-Level Catalog-Based MV Rewriting -/

/-- Try all supported MV match strategies against a single materialized view `mv`:
1. Exact MV match
2. Residual filter match
3. Residual aggregate / rollup match -/
private def mv_tryMatchOne (mv : MvDef) (q : Sql.Query) : Option Sql.Query :=
  match mv_tryExactMatch mv q with
  | some q' => some q'
  | none =>
    match mv_tryFilterMatch mv q with
    | some q' => some q'
    | none => mv_tryRollupMatch mv q

/-- Rewrite a SQL query `q` using the first matching materialized view in `mvs`,
or return `q` unchanged if no view in the catalog matches. -/
def rewriteWithMvs (mvs : List MvDef) (q : Sql.Query) : Sql.Query :=
  match mvs.findSome? (fun mv => mv_tryMatchOne mv q) with
  | some q' => q'
  | none => q

/-- `rewriteWithMvs` always preserves the query's output column names. -/
theorem rewriteWithMvs_outputNames (mvs : List MvDef) (q : Sql.Query) :
    (rewriteWithMvs mvs q).outputNames = q.outputNames := by
  unfold rewriteWithMvs
  cases h : mvs.findSome? (fun mv => mv_tryMatchOne mv q) with
  | none => rfl
  | some q' =>
    obtain ⟨mv, _, hmatch⟩ := findSome?_some h
    unfold mv_tryMatchOne at hmatch
    cases he : mv_tryExactMatch mv q with
    | some q1 =>
      rw [he] at hmatch; cases hmatch
      exact mv_tryExactMatch_outputNames mv q q' he
    | none =>
      rw [he] at hmatch
      cases hf : mv_tryFilterMatch mv q with
      | some q2 =>
        rw [hf] at hmatch; cases hmatch
        exact mv_tryFilterMatch_outputNames mv q q' hf
      | none =>
        rw [hf] at hmatch
        exact mv_tryRollupMatch_outputNames mv q q' hmatch

/-- **Soundness of Catalog-Based Materialized View Rewriting (`mat.mv-rewrite`)**:
Under `MvCatalogValid mvs db` and `MvRollupLaws α`, rewriting `q` against `mvs`
preserves exact batch SQL semantics (`Sql.evalQuery`). -/
theorem rewriteWithMvs_sound {α : Type} [Scalar α] [DecidableEq α] [MvRollupLaws α]
    (mvs : List MvDef) (db : Tables α) (q : Sql.Query)
    (hvalid : MvCatalogValid mvs db) :
    Sql.evalQuery db (rewriteWithMvs mvs q) = Sql.evalQuery db q := by
  unfold rewriteWithMvs
  cases h : mvs.findSome? (fun mv => mv_tryMatchOne mv q) with
  | none => rfl
  | some q' =>
    obtain ⟨mv, hmvMem, hmatch⟩ := findSome?_some h
    have hmvValid := hvalid mv hmvMem
    unfold mv_tryMatchOne at hmatch
    cases he : mv_tryExactMatch mv q with
    | some q1 =>
      rw [he] at hmatch; cases hmatch
      exact mv_tryExactMatch_sound db mv q q' hmvValid he
    | none =>
      rw [he] at hmatch
      cases hf : mv_tryFilterMatch mv q with
      | some q2 =>
        rw [hf] at hmatch; cases hmatch
        exact mv_tryFilterMatch_sound db mv q q' hmvValid hf
      | none =>
        rw [hf] at hmatch
        exact mv_tryRollupMatch_sound db mv q q' hmvValid hmatch

end CypherLean.Materialize
