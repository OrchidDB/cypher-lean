import CypherLean.Sql
import CypherLean.Materialize.RenderPlainPg

/-!
# Certified Non-Recursive CTE Optimizations (`CteOpt`)

Defines a non-recursive Common Table Expression plan layer (`CteDef`, `CtePlan`,
`evalCtePlan`, `renderCtePlanSql`) on top of `Sql.Query` without modifying
`Sql.Select`, and implements five formally verified CTE optimization passes
(zero `sorry`, zero warnings):

1. **`merge.cte-inline`** (`cteInline`, `cteInline_sound`, `cteInline_outputNames`):
   Inline non-recursive CTEs into `main` and subsequent CTEs as `Item.derived`
   (with level shifting) whenever the caller-supplied predicate approves.
2. **`merge.cte-reuse`** (`extractSharedCtes`, `extractSharedCtes_sound`,
   `extractSharedCtes_outputNames`):
   Detect identical uncorrelated derived-table subqueries appearing ≥ 2 times,
   lift them into shared `CteDef` entries with fresh names, and replace
   references with `Item.table`.
3. **`pred.pushdown-cte`** (`pushPredIntoCte`, `pushPredIntoCte_sound`,
   `pushPredIntoCte_outputNames`):
   Push predicates shared across all references to a CTE into the CTE body's
   `WHERE` clause.
4. **`proj.unused-cte`** (`pruneUnusedCtes`, `pruneUnusedCtes_sound`,
   `pruneUnusedCtes_outputNames`):
   Drop CTE definitions unreachable from `main` (backward reachability), and
   prune unused output columns from referenced CTEs.
5. **`mat.scan-reuse-union`** (`scanReuseUnion`, `scanReuseUnion_sound`,
   `scanReuseUnion_outputNames`):
   Merge multiple single-table scans of the same base table `t` into a single
   shared CTE scanning `t` with the union of needed columns and optional
   disjunctive filter `p₁ OR p₂ OR ...`.
-/

namespace CypherLean.Sql

open CypherLean

/-! ## Section 1: Non-Recursive CTE Plan Layer -/

/-- A single non-recursive Common Table Expression (`WITH name AS (body)`). -/
structure CteDef where
  name : String
  body : Query

/-- A non-recursive CTE plan: sequentially materialized CTEs followed by a main query. -/
structure CtePlan where
  ctes : List CteDef
  main : Query

/-- Output column names of a `CtePlan` (determined by its `main` query). -/
def CtePlan.outputNames (p : CtePlan) : List String :=
  p.main.outputNames

/-- Bind (or shadow) a single table name `name` in the table environment `db`. -/
def cteBindTable {α : Type} (db : Tables α) (name : String) (rows : List (Row α)) : Tables α :=
  fun t => if t == name then rows else db t

/-- Sequentially materialize each CTE in `ctes` into the table environment `db`.
Each CTE is evaluated at top level (`evalQuery`) in the current environment,
converted to `Row α` via `lookupCell`, and bound under `c.name` for subsequent
CTEs and `main`. -/
def evalCteDefs {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) : List CteDef → Tables α
  | [] => db
  | c :: rest =>
    let rows := (evalQuery db c.body).map lookupCell
    evalCteDefs (cteBindTable db c.name rows) rest

/-- Evaluate a `CtePlan` by sequentially materializing all CTEs into `db`,
then evaluating `main`. -/
def evalCtePlan {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) (p : CtePlan) :
    List (OutRow α) :=
  evalQuery (evalCteDefs db p.ctes) p.main

theorem evalCteDefs_nil {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) :
    evalCteDefs db [] = db := rfl

theorem evalCteDefs_cons {α : Type} [Scalar α] [DecidableEq α] (db : Tables α)
    (c : CteDef) (rest : List CteDef) :
    evalCteDefs db (c :: rest) =
      evalCteDefs (cteBindTable db c.name ((evalQuery db c.body).map lookupCell)) rest := rfl

theorem evalCteDefs_append {α : Type} [Scalar α] [DecidableEq α] (db : Tables α)
    (xs ys : List CteDef) :
    evalCteDefs db (xs ++ ys) = evalCteDefs (evalCteDefs db xs) ys := by
  induction xs generalizing db with
  | nil => rfl
  | cons c rest ih => exact ih _

theorem evalCtePlan_nil {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) (q : Query) :
    evalCtePlan db ⟨[], q⟩ = evalQuery db q := rfl

private def cteQuoteIdent (s : String) : String :=
  "\"" ++ s.replace "\"" "\"\"" ++ "\""

/-- Render a `CtePlan` to standard `WITH c1 AS (...), c2 AS (...) <main>` SQL
using a caller-provided query renderer. -/
def renderCtePlanSqlWith (renderQ : Query → Except String String) (p : CtePlan) :
    Except String String := do
  let mainSql ← renderQ p.main
  if p.ctes.isEmpty then
    pure mainSql
  else
    let defs ← p.ctes.mapM fun c => do
      let bodySql ← renderQ c.body
      pure s!"{cteQuoteIdent c.name} AS ({bodySql})"
    pure s!"WITH {String.intercalate ",\n     " defs}\n{mainSql}"

/-- Render a `CtePlan` to standard PostgreSQL `WITH ...` SQL text. -/
def renderCtePlanSql (p : CtePlan) : String :=
  match renderCtePlanSqlWith Materialize.PlainPg.render p with
  | .ok sql => sql
  | .error err => s!"/* render error: {err} */"

/-! ## Section 2: Shared Infrastructure -/

/-! ### 2a. Proved-sound structural equality on `Sql.Select` -/

mutual
private def cteExprEq : Expr → Expr → Bool
  | .col l1 p1 c1, .col l2 p2 c2 => decide (l1 = l2) && decide (p1 = p2) && decide (c1 = c2)
  | .lit v1, .lit v2 => decide (v1 = v2)
  | .cmp o1 a1 b1, .cmp o2 a2 b2 => decide (o1 = o2) && cteExprEq a1 a2 && cteExprEq b1 b2
  | .arith o1 a1 b1, .arith o2 a2 b2 => decide (o1 = o2) && cteExprEq a1 a2 && cteExprEq b1 b2
  | .and a1 b1, .and a2 b2 => cteExprEq a1 a2 && cteExprEq b1 b2
  | .or a1 b1, .or a2 b2 => cteExprEq a1 a2 && cteExprEq b1 b2
  | .not a1, .not a2 => cteExprEq a1 a2
  | .isNull a1, .isNull a2 => cteExprEq a1 a2
  | .isNotNull a1, .isNotNull a2 => cteExprEq a1 a2
  | .caseWhen arms1 e1, .caseWhen arms2 e2 => cteExprPairListEq arms1 arms2 && cteExprEq e1 e2
  | .size a1, .size a2 => cteExprEq a1 a2
  | .abs a1, .abs a2 => cteExprEq a1 a2
  | .strPred o1 a1 b1, .strPred o2 a2 b2 => decide (o1 = o2) && cteExprEq a1 a2 && cteExprEq b1 b2
  | .fn n1 as1, .fn n2 as2 => decide (n1 = n2) && cteExprListEq as1 as2
  | .countStar, .countStar => true
  | .agg f1 a1, .agg f2 a2 => decide (f1 = f2) && cteExprEq a1 a2
  | .exists q1, .exists q2 => cteSelectEq q1 q2
  | .sub q1, .sub q2 => cteSelectEq q1 q2
  | .array xs1, .array xs2 => cteExprListEq xs1 xs2
  | _, _ => false

private def cteExprListEq : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => cteExprEq a b && cteExprListEq as bs
  | _, _ => false

private def cteExprPairListEq : List (Expr × Expr) → List (Expr × Expr) → Bool
  | [], [] => true
  | (a1, b1) :: xs, (a2, b2) :: ys => cteExprEq a1 a2 && cteExprEq b1 b2 && cteExprPairListEq xs ys
  | _, _ => false

private def cteStrExprListEq : List (String × Expr) → List (String × Expr) → Bool
  | [], [] => true
  | (s1, e1) :: xs, (s2, e2) :: ys => decide (s1 = s2) && cteExprEq e1 e2 && cteStrExprListEq xs ys
  | _, _ => false

private def cteNatExprListEq : List (Nat × Expr) → List (Nat × Expr) → Bool
  | [], [] => true
  | (n1, e1) :: xs, (n2, e2) :: ys => decide (n1 = n2) && cteExprEq e1 e2 && cteNatExprListEq xs ys
  | _, _ => false

private def cteExprListListEq : List (List Expr) → List (List Expr) → Bool
  | [], [] => true
  | xs :: xss, ys :: yss => cteExprListEq xs ys && cteExprListListEq xss yss
  | _, _ => false

private def cteExprStrListEq : List (Expr × String) → List (Expr × String) → Bool
  | [], [] => true
  | (e1, s1) :: xs, (e2, s2) :: ys => cteExprEq e1 e2 && decide (s1 = s2) && cteExprStrListEq xs ys
  | _, _ => false

private def cteItemEq : Item → Item → Bool
  | .table n1, .table n2 => decide (n1 = n2)
  | .derived q1, .derived q2 => cteSelectEq q1 q2
  | .lateral q1, .lateral q2 => cteSelectEq q1 q2
  | .unnest e1, .unnest e2 => cteExprEq e1 e2
  | .recTrail et1 n1 f1 eid1 tt1 tk1 tc1 md1 sk1 sc1 pi1 kf1,
    .recTrail et2 n2 f2 eid2 tt2 tk2 tc2 md2 sk2 sc2 pi2 kf2 =>
      decide (et1 = et2) && decide (n1 = n2) && decide (f1 = f2) && decide (eid1 = eid2) &&
      decide (tt1 = tt2) && decide (tk1 = tk2) && decide (tc1 = tc2) && decide (md1 = md2) &&
      cteExprListEq sk1 sk2 && cteStrExprListEq sc1 sc2 && cteExprListListEq pi1 pi2 &&
      cteNatExprListEq kf1 kf2
  | .magicRecTrail s1 et1 n1 f1 eid1 tt1 tk1 tc1 md1 kf1,
    .magicRecTrail s2 et2 n2 f2 eid2 tt2 tk2 tc2 md2 kf2 =>
      cteSelectEq s1 s2 && decide (et1 = et2) && decide (n1 = n2) && decide (f1 = f2) &&
      decide (eid1 = eid2) && decide (tt1 = tt2) && decide (tk1 = tk2) && decide (tc1 = tc2) &&
      decide (md1 = md2) && cteNatExprListEq kf1 kf2
  | .reach et1 n1 f1 tt1 tk1 sk1, .reach et2 n2 f2 tt2 tk2 sk2 =>
      decide (et1 = et2) && decide (n1 = n2) && decide (f1 = f2) &&
      decide (tt1 = tt2) && decide (tk1 = tk2) && cteExprListEq sk1 sk2
  | .minDepthReach et1 n1 f1 tt1 tk1 sk1, .minDepthReach et2 n2 f2 tt2 tk2 sk2 =>
      decide (et1 = et2) && decide (n1 = n2) && decide (f1 = f2) &&
      decide (tt1 = tt2) && decide (tk1 = tk2) && cteExprListEq sk1 sk2
  | .windowAgg t1 p1 w1 a1, .windowAgg t2 p2 w2 a2 =>
      decide (t1 = t2) && decide (p1 = p2) && decide (w1 = w2) && decide (a1 = a2)
  | _, _ => false

private def cteItemListEq : List Item → List Item → Bool
  | [], [] => true
  | a :: as, b :: bs => cteItemEq a b && cteItemListEq as bs
  | _, _ => false

private def cteFromEq : From → From → Bool
  | .item i1, .item i2 => cteItemEq i1 i2
  | .leftJoin is1 o1, .leftJoin is2 o2 => cteItemListEq is1 is2 && cteExprEq o1 o2
  | _, _ => false

private def cteFromListEq : List From → List From → Bool
  | [], [] => true
  | a :: as, b :: bs => cteFromEq a b && cteFromListEq as bs
  | _, _ => false

private def cteOptExprListEq : Option (List Expr) → Option (List Expr) → Bool
  | none, none => true
  | some a, some b => cteExprListEq a b
  | _, _ => false

private def cteSelectEq : Select → Select → Bool
  | .mk d1 is1 fs1 fl1 g1 o1 off1 lim1, .mk d2 is2 fs2 fl2 g2 o2 off2 lim2 =>
      decide (d1 = d2) && cteExprStrListEq is1 is2 && cteFromListEq fs1 fs2 &&
      cteExprListEq fl1 fl2 && cteOptExprListEq g1 g2 && decide (o1 = o2) &&
      decide (off1 = off2) && decide (lim1 = lim2)
  | .unionAll n1 a1 b1, .unionAll n2 a2 b2 =>
      decide (n1 = n2) && cteSelectEq a1 a2 && cteSelectEq b1 b2
  | _, _ => false
end

set_option maxHeartbeats 800000 in
mutual
private theorem cteExprEq_sound {a b : Expr} (h : cteExprEq a b = true) : a = b := by
  unfold cteExprEq at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  · simp only [decide_eq_true_eq] at h; subst h; rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨⟨rfl, ha⟩, hb⟩; rw [cteExprEq_sound ha, cteExprEq_sound hb]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨⟨rfl, ha⟩, hb⟩; rw [cteExprEq_sound ha, cteExprEq_sound hb]
  · simp only [Bool.and_eq_true] at h; rw [cteExprEq_sound h.1, cteExprEq_sound h.2]
  · simp only [Bool.and_eq_true] at h; rw [cteExprEq_sound h.1, cteExprEq_sound h.2]
  · exact congrArg Expr.not (cteExprEq_sound h)
  · exact congrArg Expr.isNull (cteExprEq_sound h)
  · exact congrArg Expr.isNotNull (cteExprEq_sound h)
  · simp only [Bool.and_eq_true] at h; rw [cteExprPairListEq_sound h.1, cteExprEq_sound h.2]
  · exact congrArg Expr.size (cteExprEq_sound h)
  · exact congrArg Expr.abs (cteExprEq_sound h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨⟨rfl, ha⟩, hb⟩; rw [cteExprEq_sound ha, cteExprEq_sound hb]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨rfl, ha⟩; rw [cteExprListEq_sound ha]
  · rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rcases h with ⟨rfl, ha⟩; rw [cteExprEq_sound ha]
  · exact congrArg Expr.exists (cteSelectEq_sound h)
  · exact congrArg Expr.sub (cteSelectEq_sound h)
  · exact congrArg Expr.array (cteExprListEq_sound h)
  · exact absurd h Bool.false_ne_true

private theorem cteExprListEq_sound : ∀ {a b : List Expr}, cteExprListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [cteExprListEq, Bool.and_eq_true] at h
    rw [cteExprEq_sound h.1, cteExprListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteExprListEq] at h

private theorem cteExprPairListEq_sound :
    ∀ {a b : List (Expr × Expr)}, cteExprPairListEq a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [cteExprPairListEq, Bool.and_eq_true] at h
    rw [cteExprEq_sound h.1.1, cteExprEq_sound h.1.2, cteExprPairListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteExprPairListEq] at h

private theorem cteStrExprListEq_sound :
    ∀ {a b : List (String × Expr)}, cteStrExprListEq a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [cteStrExprListEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, cteExprEq_sound h.1.2, cteStrExprListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteStrExprListEq] at h

private theorem cteNatExprListEq_sound :
    ∀ {a b : List (Nat × Expr)}, cteNatExprListEq a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [cteNatExprListEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, cteExprEq_sound h.1.2, cteNatExprListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteNatExprListEq] at h

private theorem cteExprListListEq_sound :
    ∀ {a b : List (List Expr)}, cteExprListListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [cteExprListListEq, Bool.and_eq_true] at h
    rw [cteExprListEq_sound h.1, cteExprListListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteExprListListEq] at h

private theorem cteExprStrListEq_sound :
    ∀ {a b : List (Expr × String)}, cteExprStrListEq a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [cteExprStrListEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [cteExprEq_sound h.1.1, h.1.2, cteExprStrListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteExprStrListEq] at h

private theorem cteItemEq_sound {a b : Item} (h : cteItemEq a b = true) : a = b := by
  unfold cteItemEq at h
  split at h
  · simp only [decide_eq_true_eq] at h; rw [h]
  · exact congrArg Item.derived (cteSelectEq_sound h)
  · exact congrArg Item.lateral (cteSelectEq_sound h)
  · exact congrArg Item.unnest (cteExprEq_sound h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hsk⟩, hsc⟩, hpi⟩, hkf⟩
    rw [cteExprListEq_sound hsk, cteStrExprListEq_sound hsc,
        cteExprListListEq_sound hpi, cteNatExprListEq_sound hkf]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hkf⟩
    rw [cteSelectEq_sound hs, cteNatExprListEq_sound hkf]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hsk⟩
    rw [cteExprListEq_sound hsk]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hsk⟩
    rw [cteExprListEq_sound hsk]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
  · exact absurd h Bool.false_ne_true

private theorem cteItemListEq_sound : ∀ {a b : List Item}, cteItemListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [cteItemListEq, Bool.and_eq_true] at h
    rw [cteItemEq_sound h.1, cteItemListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteItemListEq] at h

private theorem cteFromEq_sound {a b : From} (h : cteFromEq a b = true) : a = b := by
  unfold cteFromEq at h
  split at h
  · exact congrArg From.item (cteItemEq_sound h)
  · simp only [Bool.and_eq_true] at h
    rw [cteItemListEq_sound h.1, cteExprEq_sound h.2]
  · exact absurd h Bool.false_ne_true

private theorem cteFromListEq_sound : ∀ {a b : List From}, cteFromListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [cteFromListEq, Bool.and_eq_true] at h
    rw [cteFromEq_sound h.1, cteFromListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteFromListEq] at h

private theorem cteOptExprListEq_sound :
    ∀ {a b : Option (List Expr)}, cteOptExprListEq a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => by simp only [cteOptExprListEq] at h; rw [cteExprListEq_sound h]
  | none, some _, h | some _, none, h => by simp [cteOptExprListEq] at h

private theorem cteSelectEq_sound {a b : Select} (h : cteSelectEq a b = true) : a = b := by
  unfold cteSelectEq at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨rfl, his⟩, hfs⟩, hfl⟩, hg⟩, rfl⟩, rfl⟩, rfl⟩
    rw [cteExprStrListEq_sound his, cteFromListEq_sound hfs,
        cteExprListEq_sound hfl, cteOptExprListEq_sound hg]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, ha⟩, hb⟩
    rw [cteSelectEq_sound ha, cteSelectEq_sound hb]
  · exact absurd h Bool.false_ne_true
end

/-! ### 2b. Table-reference analysis and db congruence -/

mutual
private def cteExprTables : Expr → List String
  | .col .. | .lit .. | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteExprTables a ++ cteExprTables b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => cteExprTables a
  | .caseWhen arms d => cteExprPairListTables arms ++ cteExprTables d
  | .fn _ xs | .array xs => cteExprListTables xs
  | .exists q | .sub q => cteSelectTables q

private def cteExprListTables : List Expr → List String
  | [] => []
  | e :: rest => cteExprTables e ++ cteExprListTables rest

private def cteExprPairListTables : List (Expr × Expr) → List String
  | [] => []
  | (c, v) :: rest => cteExprTables c ++ cteExprTables v ++ cteExprPairListTables rest

private def cteStrExprListTables : List (String × Expr) → List String
  | [] => []
  | (_, e) :: rest => cteExprTables e ++ cteStrExprListTables rest

private def cteNatExprListTables : List (Nat × Expr) → List String
  | [] => []
  | (_, e) :: rest => cteExprTables e ++ cteNatExprListTables rest

private def cteExprListListTables : List (List Expr) → List String
  | [] => []
  | xs :: rest => cteExprListTables xs ++ cteExprListListTables rest

private def cteExprStrListTables : List (Expr × String) → List String
  | [] => []
  | (e, _) :: rest => cteExprTables e ++ cteExprStrListTables rest

private def cteItemTables : Item → List String
  | .table n => [n]
  | .derived q | .lateral q => cteSelectTables q
  | .unnest e => cteExprTables e
  | .recTrail et _ _ _ tt _ _ _ sk sc pi kf =>
      [et, tt] ++ cteExprListTables sk ++ cteStrExprListTables sc ++
      cteExprListListTables pi ++ cteNatExprListTables kf
  | .magicRecTrail seed et _ _ _ tt _ _ _ kf =>
      [et, tt] ++ cteSelectTables seed ++ cteNatExprListTables kf
  | .reach et _ _ tt _ sk | .minDepthReach et _ _ tt _ sk =>
      [et, tt] ++ cteExprListTables sk
  | .windowAgg tbl _ _ _ => [tbl]

private def cteItemListTables : List Item → List String
  | [] => []
  | i :: rest => cteItemTables i ++ cteItemListTables rest

private def cteFromTables : From → List String
  | .item i => cteItemTables i
  | .leftJoin is on => cteItemListTables is ++ cteExprTables on

private def cteFromListTables : List From → List String
  | [] => []
  | f :: rest => cteFromTables f ++ cteFromListTables rest

private def cteSelectTables : Select → List String
  | .mk _ items froms filter grp _ _ _ =>
      cteExprStrListTables items ++ cteFromListTables froms ++
      cteExprListTables filter ++ (match grp with | none => [] | some ks => cteExprListTables ks)
  | .unionAll _ a b => cteSelectTables a ++ cteSelectTables b
end

private def cteUsesTable (t : String) (q : Select) : Bool :=
  (cteSelectTables q).contains t

section DbCongr
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem cteEvalExpr_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (e : Expr),
      (∀ t ∈ cteExprTables e, db₁ t = db₂ t) →
      evalExpr db₁ S grp e = evalExpr db₂ S grp e
  | _, _, .col .., _ => rfl
  | _, _, .lit .., _ => rfl
  | _, _, .countStar, _ => rfl
  | S, grp, .cmp op a b, h => by
    simp only [evalExpr]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp a (fun t ht => h t (by simp [cteExprTables, ht])),
        cteEvalExpr_congr_db db₁ db₂ S grp b (fun t ht => h t (by simp [cteExprTables, ht]))]
  | S, grp, .arith op a b, h => by
    simp only [evalExpr]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp a (fun t ht => h t (by simp [cteExprTables, ht])),
        cteEvalExpr_congr_db db₁ db₂ S grp b (fun t ht => h t (by simp [cteExprTables, ht]))]
  | S, grp, .and a b, h => by
    simp only [evalExpr]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp a (fun t ht => h t (by simp [cteExprTables, ht])),
        cteEvalExpr_congr_db db₁ db₂ S grp b (fun t ht => h t (by simp [cteExprTables, ht]))]
  | S, grp, .or a b, h => by
    simp only [evalExpr]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp a (fun t ht => h t (by simp [cteExprTables, ht])),
        cteEvalExpr_congr_db db₁ db₂ S grp b (fun t ht => h t (by simp [cteExprTables, ht]))]
  | S, grp, .not a, h => by
    simp only [evalExpr]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp a h]
  | S, grp, .isNull a, h => by
    simp only [evalExpr]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp a h]
  | S, grp, .isNotNull a, h => by
    simp only [evalExpr]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp a h]
  | S, grp, .caseWhen arms d, h => by
    simp only [evalExpr]
    rw [cteEvalArms_congr_db db₁ db₂ S grp arms (fun t ht => h t (by simp [cteExprTables, ht])),
        cteEvalExpr_congr_db db₁ db₂ S grp d (fun t ht => h t (by simp [cteExprTables, ht]))]
  | S, grp, .size a, h => by
    simp only [evalExpr]; rw [cteEvalExpr_congr_db db₁ db₂ S grp a h]
  | S, grp, .abs a, h => by
    simp only [evalExpr]; rw [cteEvalExpr_congr_db db₁ db₂ S grp a h]
  | S, grp, .strPred op a b, h => by
    simp only [evalExpr]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp a (fun t ht => h t (by simp [cteExprTables, ht])),
        cteEvalExpr_congr_db db₁ db₂ S grp b (fun t ht => h t (by simp [cteExprTables, ht]))]
  | S, grp, .fn name xs, h => by
    simp only [evalExpr]; rw [cteEvalValues_congr_db db₁ db₂ S grp xs h]
  | S, grp, .agg fn a, h => by
    simp only [evalExpr]
    congr 1
    exact List.map_congr_left fun lv _ => cteEvalExpr_congr_db db₁ db₂ _ [] a h
  | S, _, .exists q, h => by
    simp only [evalExpr]; rw [cteEvalSelect_congr_db db₁ db₂ S q h]
  | S, _, .sub q, h => by
    simp only [evalExpr]; rw [cteEvalSelect_congr_db db₁ db₂ S q h]
  | S, grp, .array xs, h => by
    simp only [evalExpr]; rw [cteEvalValues_congr_db db₁ db₂ S grp xs h]

private theorem cteEvalValues_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List Expr),
      (∀ t ∈ cteExprListTables xs, db₁ t = db₂ t) →
      evalValues db₁ S grp xs = evalValues db₂ S grp xs
  | _, _, [], _ => rfl
  | S, grp, e :: rest, h => by
    simp only [evalValues]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp e (fun t ht => h t (by simp [cteExprListTables, ht])),
        cteEvalValues_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteExprListTables, ht]))]

private theorem cteEvalValueLists_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xss : List (List Expr)),
      (∀ t ∈ cteExprListListTables xss, db₁ t = db₂ t) →
      evalValueLists db₁ S grp xss = evalValueLists db₂ S grp xss
  | _, _, [], _ => rfl
  | S, grp, xs :: rest, h => by
    simp only [evalValueLists]
    rw [cteEvalValues_congr_db db₁ db₂ S grp xs (fun t ht => h t (by simp [cteExprListListTables, ht])),
        cteEvalValueLists_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteExprListListTables, ht]))]

private theorem cteEvalNamedExprs_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (String × Expr)),
      (∀ t ∈ cteStrExprListTables xs, db₁ t = db₂ t) →
      evalNamedExprs db₁ S grp xs = evalNamedExprs db₂ S grp xs
  | _, _, [], _ => rfl
  | S, grp, (n, e) :: rest, h => by
    simp only [evalNamedExprs]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp e (fun t ht => h t (by simp [cteStrExprListTables, ht])),
        cteEvalNamedExprs_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteStrExprListTables, ht]))]

private theorem cteEvalKeyFilters_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (Nat × Expr)),
      (∀ t ∈ cteNatExprListTables xs, db₁ t = db₂ t) →
      evalKeyFilters db₁ S grp xs = evalKeyFilters db₂ S grp xs
  | _, _, [], _ => rfl
  | S, grp, (idx, e) :: rest, h => by
    simp only [evalKeyFilters]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp e (fun t ht => h t (by simp [cteNatExprListTables, ht])),
        cteEvalKeyFilters_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteNatExprListTables, ht]))]

private theorem cteEvalArms_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (arms : List (Expr × Expr)),
      (∀ t ∈ cteExprPairListTables arms, db₁ t = db₂ t) →
      evalArms db₁ S grp arms = evalArms db₂ S grp arms
  | _, _, [], _ => rfl
  | S, grp, (c, v) :: rest, h => by
    simp only [evalArms]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp c (fun t ht => h t (by simp [cteExprPairListTables, ht])),
        cteEvalExpr_congr_db db₁ db₂ S grp v (fun t ht => h t (by simp [cteExprPairListTables, ht])),
        cteEvalArms_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteExprPairListTables, ht]))]

private theorem cteEvalItems_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (items : List (Expr × String)),
      (∀ t ∈ cteExprStrListTables items, db₁ t = db₂ t) →
      evalItems db₁ S grp items = evalItems db₂ S grp items
  | _, _, [], _ => rfl
  | S, grp, (e, n) :: rest, h => by
    simp only [evalItems]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp e (fun t ht => h t (by simp [cteExprStrListTables, ht])),
        cteEvalItems_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteExprStrListTables, ht]))]

private theorem cteEvalKeys_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (ks : List Expr),
      (∀ t ∈ cteExprListTables ks, db₁ t = db₂ t) →
      evalKeys db₁ S ks = evalKeys db₂ S ks
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [evalKeys]
    rw [cteEvalExpr_congr_db db₁ db₂ S [] e (fun t ht => h t (by simp [cteExprListTables, ht])),
        cteEvalKeys_congr_db db₁ db₂ S rest (fun t ht => h t (by simp [cteExprListTables, ht]))]

private theorem cteHoldsAll_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (fs : List Expr),
      (∀ t ∈ cteExprListTables fs, db₁ t = db₂ t) →
      holdsAll db₁ S fs = holdsAll db₂ S fs
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [holdsAll]
    rw [cteEvalExpr_congr_db db₁ db₂ S [] e (fun t ht => h t (by simp [cteExprListTables, ht])),
        cteHoldsAll_congr_db db₁ db₂ S rest (fun t ht => h t (by simp [cteExprListTables, ht]))]

private theorem cteEvalItem_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (lv : Level α) (i : Item),
      (∀ t ∈ cteItemTables i, db₁ t = db₂ t) →
      evalItem db₁ S lv i = evalItem db₂ S lv i
  | S, lv, .unnest e, h => by
    simp only [evalItem]; rw [cteEvalExpr_congr_db db₁ db₂ (S ++ [lv]) [] e h]
  | _, _, .table n, h => h n (by simp [cteItemTables])
  | S, _, .derived q, h => by
    simp only [evalItem]; rw [cteEvalSelect_congr_db db₁ db₂ S q h]
  | S, lv, .lateral q, h => by
    simp only [evalItem]; rw [cteEvalSelect_congr_db db₁ db₂ (S ++ [lv]) q h]
  | S, lv, .recTrail et near far eid tt tk tc minD sk sc prior kf, h => by
    simp only [evalItem]
    rw [h et (by simp [cteItemTables]), h tt (by simp [cteItemTables]),
        cteEvalValues_congr_db db₁ db₂ _ [] sk (fun t ht => h t (by simp [cteItemTables, ht])),
        cteEvalNamedExprs_congr_db db₁ db₂ _ [] sc (fun t ht => h t (by simp [cteItemTables, ht])),
        cteEvalValueLists_congr_db db₁ db₂ _ [] prior (fun t ht => h t (by simp [cteItemTables, ht])),
        cteEvalKeyFilters_congr_db db₁ db₂ _ [] kf (fun t ht => h t (by simp [cteItemTables, ht]))]
  | S, _, .magicRecTrail seed et near far eid tt tk tc minD kf, h => by
    simp only [evalItem]
    rw [h et (by simp [cteItemTables]), h tt (by simp [cteItemTables]),
        cteEvalSelect_congr_db db₁ db₂ S seed (fun t ht => h t (by simp [cteItemTables, ht])),
        cteEvalKeyFilters_congr_db db₁ db₂ S [] kf (fun t ht => h t (by simp [cteItemTables, ht]))]
  | S, lv, .reach et near far tt tk sk, h => by
    simp only [evalItem]
    rw [h et (by simp [cteItemTables]), h tt (by simp [cteItemTables]),
        cteEvalValues_congr_db db₁ db₂ _ [] sk (fun t ht => h t (by simp [cteItemTables, ht]))]
  | S, lv, .minDepthReach et near far tt tk sk, h => by
    simp only [evalItem]
    rw [h et (by simp [cteItemTables]), h tt (by simp [cteItemTables]),
        cteEvalValues_congr_db db₁ db₂ _ [] sk (fun t ht => h t (by simp [cteItemTables, ht]))]
  | _, _, .windowAgg tbl partCols winFn winAlias, h => by
    simp only [evalItem]; rw [h tbl (by simp [cteItemTables])]

private theorem cteCrossItems_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (is : List Item) (acc : List (Level α)),
      (∀ t ∈ cteItemListTables is, db₁ t = db₂ t) →
      crossItems db₁ S is acc = crossItems db₂ S is acc
  | _, [], _, _ => rfl
  | S, i :: rest, acc, h => by
    simp only [crossItems]
    have hi : ∀ lv, evalItem db₁ S lv i = evalItem db₂ S lv i := fun lv =>
      cteEvalItem_congr_db db₁ db₂ S lv i (fun t ht => h t (by simp [cteItemListTables, ht]))
    have hacc : acc.flatMap (fun lv => (evalItem db₁ S lv i).map fun row => lv ++ [row]) =
                acc.flatMap (fun lv => (evalItem db₂ S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [hi lv]
    rw [hacc]
    exact cteCrossItems_congr_db db₁ db₂ S rest _ (fun t ht => h t (by simp [cteItemListTables, ht]))

private theorem cteEvalFroms_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (fs : List From) (acc : List (Level α)),
      (∀ t ∈ cteFromListTables fs, db₁ t = db₂ t) →
      evalFroms db₁ S fs acc = evalFroms db₂ S fs acc
  | _, [], _, _ => rfl
  | S, .item i :: rest, acc, h => by
    simp only [evalFroms]
    have hi : ∀ lv, evalItem db₁ S lv i = evalItem db₂ S lv i := fun lv =>
      cteEvalItem_congr_db db₁ db₂ S lv i (fun t ht => h t (by simp [cteFromListTables, cteFromTables, ht]))
    have hacc : acc.flatMap (fun lv => (evalItem db₁ S lv i).map fun row => lv ++ [row]) =
                acc.flatMap (fun lv => (evalItem db₂ S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [hi lv]
    rw [hacc]
    exact cteEvalFroms_congr_db db₁ db₂ S rest _ (fun t ht => h t (by simp [cteFromListTables, ht]))
  | S, .leftJoin is on :: rest, acc, h => by
    simp only [evalFroms]
    have hacc : (acc.flatMap fun lv =>
        let ms := (crossItems db₁ S is [lv]).filter fun lv' => isTrue (evalExpr db₁ (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) =
      (acc.flatMap fun lv =>
        let ms := (crossItems db₂ S is [lv]).filter fun lv' => isTrue (evalExpr db₂ (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [cteCrossItems_congr_db db₁ db₂ S is [lv]
            (fun t ht => h t (by simp [cteFromListTables, cteFromTables, ht]))]
      have hon : (fun lv' => isTrue (evalExpr db₁ (S ++ [lv']) [] on)) =
                 (fun lv' => isTrue (evalExpr db₂ (S ++ [lv']) [] on)) :=
        funext fun lv' => congrArg isTrue
          (cteEvalExpr_congr_db db₁ db₂ _ [] on
            (fun t ht => h t (by simp [cteFromListTables, cteFromTables, ht])))
      rw [hon]
    rw [hacc]
    exact cteEvalFroms_congr_db db₁ db₂ S rest _ (fun t ht => h t (by simp [cteFromListTables, ht]))

private theorem cteEvalSelect_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (q : Select),
      (∀ t ∈ cteSelectTables q, db₁ t = db₂ t) →
      evalSelect db₁ S q = evalSelect db₂ S q
  | S, .mk d items froms filter none ord off lim, h => by
    simp only [evalSelect]
    have hfroms : evalFroms db₁ S froms [[]] = evalFroms db₂ S froms [[]] :=
      cteEvalFroms_congr_db db₁ db₂ S froms [[]] (fun t ht => h t (by simp [cteSelectTables, ht]))
    have hfilt : (fun lv => holdsAll db₁ (S ++ [lv]) filter) =
                 (fun lv => holdsAll db₂ (S ++ [lv]) filter) :=
      funext fun lv => cteHoldsAll_congr_db db₁ db₂ (S ++ [lv]) filter
        (fun t ht => h t (by simp [cteSelectTables, ht]))
    have hitems : (fun p : Level α × List (Level α) => evalItems db₁ (S ++ [p.1]) p.2 items) =
                  (fun p : Level α × List (Level α) => evalItems db₂ (S ++ [p.1]) p.2 items) :=
      funext fun p => cteEvalItems_congr_db db₁ db₂ (S ++ [p.1]) p.2 items
        (fun t ht => h t (by simp [cteSelectTables, ht]))
    rw [hfroms, hfilt, hitems]
  | S, .mk d items froms filter (some []) ord off lim, h => by
    simp only [evalSelect]
    have hfroms : evalFroms db₁ S froms [[]] = evalFroms db₂ S froms [[]] :=
      cteEvalFroms_congr_db db₁ db₂ S froms [[]] (fun t ht => h t (by simp [cteSelectTables, ht]))
    have hfilt : (fun lv => holdsAll db₁ (S ++ [lv]) filter) =
                 (fun lv => holdsAll db₂ (S ++ [lv]) filter) :=
      funext fun lv => cteHoldsAll_congr_db db₁ db₂ (S ++ [lv]) filter
        (fun t ht => h t (by simp [cteSelectTables, ht]))
    have hitems : (fun p : Level α × List (Level α) => evalItems db₁ (S ++ [p.1]) p.2 items) =
                  (fun p : Level α × List (Level α) => evalItems db₂ (S ++ [p.1]) p.2 items) :=
      funext fun p => cteEvalItems_congr_db db₁ db₂ (S ++ [p.1]) p.2 items
        (fun t ht => h t (by simp [cteSelectTables, ht]))
    rw [hfroms, hfilt, hitems]
  | S, .mk d items froms filter (some (k :: ks')) ord off lim, h => by
    simp only [evalSelect]
    have hfroms : evalFroms db₁ S froms [[]] = evalFroms db₂ S froms [[]] :=
      cteEvalFroms_congr_db db₁ db₂ S froms [[]] (fun t ht => h t (by simp [cteSelectTables, ht]))
    have hfilt : (fun lv => holdsAll db₁ (S ++ [lv]) filter) =
                 (fun lv => holdsAll db₂ (S ++ [lv]) filter) :=
      funext fun lv => cteHoldsAll_congr_db db₁ db₂ (S ++ [lv]) filter
        (fun t ht => h t (by simp [cteSelectTables, ht]))
    have hks : (fun lv => evalKeys db₁ (S ++ [lv]) (k :: ks')) =
               (fun lv => evalKeys db₂ (S ++ [lv]) (k :: ks')) :=
      funext fun lv => cteEvalKeys_congr_db db₁ db₂ (S ++ [lv]) (k :: ks')
        (fun t ht => h t (by simp [cteSelectTables, ht]))
    have hitems : (fun p : Level α × List (Level α) => evalItems db₁ (S ++ [p.1]) p.2 items) =
                  (fun p : Level α × List (Level α) => evalItems db₂ (S ++ [p.1]) p.2 items) :=
      funext fun p => cteEvalItems_congr_db db₁ db₂ (S ++ [p.1]) p.2 items
        (fun t ht => h t (by simp [cteSelectTables, ht]))
    rw [hfroms, hfilt, hks, hitems]
  | S, .unionAll names a b, h => by
    simp only [evalSelect]
    rw [cteEvalSelect_congr_db db₁ db₂ S a (fun t ht => h t (by simp [cteSelectTables, ht])),
        cteEvalSelect_congr_db db₁ db₂ S b (fun t ht => h t (by simp [cteSelectTables, ht]))]
end

end DbCongr

/-- Generate a fresh CTE name guaranteed not to appear in `avoid`. -/
private def cteMaxLen : List String → Nat
  | [] => 0
  | s :: rest => max s.length (cteMaxLen rest)

private theorem cteLen_le_maxLen : ∀ {xs : List String} {s : String}, s ∈ xs → s.length ≤ cteMaxLen xs
  | [], _, h => by cases h
  | x :: xs, s, h => by
    simp only [cteMaxLen]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (cteLen_le_maxLen hm) (Nat.le_max_right ..)

private def cteFreshNameAux (avoid : List String) (pfx : String) (idx : Nat) : Nat → String
  | 0 => pfx ++ String.mk (List.replicate (cteMaxLen avoid + 1) '_')
  | fuel + 1 =>
    let cand := pfx ++ toString idx
    if avoid.contains cand then cteFreshNameAux avoid pfx (idx + 1) fuel else cand

private def cteFreshName (avoid : List String) (pfx : String := "__cte_") : String :=
  cteFreshNameAux avoid pfx 0 (avoid.length + 1)

private theorem cteFreshNameAux_not_mem (avoid : List String) (pfx : String) :
    ∀ (fuel idx : Nat), cteFreshNameAux avoid pfx idx fuel ∉ avoid
  | 0, _ => by
    intro hmem
    simp only [cteFreshNameAux] at hmem
    have hle := cteLen_le_maxLen hmem
    have hgt : cteMaxLen avoid < (pfx ++ String.mk (List.replicate (cteMaxLen avoid + 1) '_')).length := by
      have h1 : (String.mk (List.replicate (cteMaxLen avoid + 1) '_')).length = cteMaxLen avoid + 1 := by
        simp [String.length]
      rw [String.length_append, h1]; omega
    omega
  | fuel + 1, idx => by
    simp only [cteFreshNameAux]
    split
    · exact cteFreshNameAux_not_mem avoid pfx fuel (idx + 1)
    · rename_i hnc
      intro hm
      exact hnc (by simpa using hm)

private theorem cteFreshName_not_mem (avoid : List String) (pfx : String := "__cte_") :
    cteFreshName avoid pfx ∉ avoid :=
  cteFreshNameAux_not_mem avoid pfx (avoid.length + 1) 0

/-! ### 2c. Level Shifting and Unshifting -/

mutual
private def cteShiftExpr (d : Nat) : Expr → Expr
  | .col l p c => .col (l + d) p c
  | .lit v => .lit v
  | .cmp op a b => .cmp op (cteShiftExpr d a) (cteShiftExpr d b)
  | .arith op a b => .arith op (cteShiftExpr d a) (cteShiftExpr d b)
  | .and a b => .and (cteShiftExpr d a) (cteShiftExpr d b)
  | .or a b => .or (cteShiftExpr d a) (cteShiftExpr d b)
  | .not a => .not (cteShiftExpr d a)
  | .isNull a => .isNull (cteShiftExpr d a)
  | .isNotNull a => .isNotNull (cteShiftExpr d a)
  | .caseWhen arms e => .caseWhen (cteShiftExprPairList d arms) (cteShiftExpr d e)
  | .size a => .size (cteShiftExpr d a)
  | .abs a => .abs (cteShiftExpr d a)
  | .strPred op a b => .strPred op (cteShiftExpr d a) (cteShiftExpr d b)
  | .fn n xs => .fn n (cteShiftExprList d xs)
  | .countStar => .countStar
  | .agg fn a => .agg fn (cteShiftExpr d a)
  | .exists q => .exists (cteShiftSelect d q)
  | .sub q => .sub (cteShiftSelect d q)
  | .array xs => .array (cteShiftExprList d xs)

private def cteShiftExprList (d : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => cteShiftExpr d e :: cteShiftExprList d rest

private def cteShiftExprPairList (d : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (cteShiftExpr d c, cteShiftExpr d v) :: cteShiftExprPairList d rest

private def cteShiftStrExprList (d : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, cteShiftExpr d e) :: cteShiftStrExprList d rest

private def cteShiftNatExprList (d : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (n, e) :: rest => (n, cteShiftExpr d e) :: cteShiftNatExprList d rest

private def cteShiftExprListList (d : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => cteShiftExprList d xs :: cteShiftExprListList d rest

private def cteShiftExprStrList (d : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (cteShiftExpr d e, n) :: cteShiftExprStrList d rest

private def cteShiftItem (d : Nat) : Item → Item
  | .table n => .table n
  | .derived q => .derived (cteShiftSelect d q)
  | .lateral q => .lateral (cteShiftSelect d q)
  | .unnest e => .unnest (cteShiftExpr d e)
  | .recTrail et near far eid tt tk tc minD sk sc prior kf =>
      .recTrail et near far eid tt tk tc minD (cteShiftExprList d sk)
        (cteShiftStrExprList d sc) (cteShiftExprListList d prior) (cteShiftNatExprList d kf)
  | .magicRecTrail seed et near far eid tt tk tc minD kf =>
      .magicRecTrail (cteShiftSelect d seed) et near far eid tt tk tc minD
        (cteShiftNatExprList d kf)
  | .reach et near far tt tk sk => .reach et near far tt tk (cteShiftExprList d sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (cteShiftExprList d sk)
  | .windowAgg tbl partCols winFn winAlias => .windowAgg tbl partCols winFn winAlias

private def cteShiftItemList (d : Nat) : List Item → List Item
  | [] => []
  | i :: rest => cteShiftItem d i :: cteShiftItemList d rest

private def cteShiftFrom (d : Nat) : From → From
  | .item i => .item (cteShiftItem d i)
  | .leftJoin is on => .leftJoin (cteShiftItemList d is) (cteShiftExpr d on)

private def cteShiftFromList (d : Nat) : List From → List From
  | [] => []
  | f :: rest => cteShiftFrom d f :: cteShiftFromList d rest

private def cteShiftSelect (d : Nat) : Select → Select
  | .mk dist items froms filter grp ord off lim =>
      .mk dist (cteShiftExprStrList d items) (cteShiftFromList d froms)
        (cteShiftExprList d filter)
        (match grp with | none => none | some ks => some (cteShiftExprList d ks)) ord off lim
  | .unionAll names a b => .unionAll names (cteShiftSelect d a) (cteShiftSelect d b)
end

private theorem cteLookupCol_append {α : Type} (S T : Stack α) (l p : Nat) (c : String) :
    lookupCol (S ++ T) (l + S.length) p c = lookupCol T l p c := by
  unfold lookupCol
  rw [List.getElem?_append_right (by omega)]
  have hsub : l + S.length - S.length = l := by omega
  rw [hsub]

private theorem cteDropLast_append_of_ne_nil {β : Type} (S T : List β) (hT : T ≠ []) :
    (S ++ T).dropLast = S ++ T.dropLast := by
  induction T with
  | nil => exact absurd rfl hT
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.dropLast_append_of_ne_nil]
    | cons y ys =>
      have : (S ++ (x :: y :: ys)).dropLast = S ++ (x :: y :: ys).dropLast :=
        List.dropLast_append_of_ne_nil (by simp)
      exact this

section ShiftSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem cteEvalExpr_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (e : Expr),
      (grp ≠ [] → T ≠ []) →
      evalExpr db (S ++ T) grp (cteShiftExpr S.length e) = evalExpr db T grp e
  | T, _, .col l p c, _ => cteLookupCol_append S T l p c
  | _, _, .lit _, _ => rfl
  | _, _, .countStar, _ => rfl
  | T, grp, .cmp op a b, h => by
    simp only [cteShiftExpr, evalExpr]
    rw [cteEvalExpr_shift db S T grp a h, cteEvalExpr_shift db S T grp b h]
  | T, grp, .arith op a b, h => by
    simp only [cteShiftExpr, evalExpr]
    rw [cteEvalExpr_shift db S T grp a h, cteEvalExpr_shift db S T grp b h]
  | T, grp, .and a b, h => by
    simp only [cteShiftExpr, evalExpr]
    rw [cteEvalExpr_shift db S T grp a h, cteEvalExpr_shift db S T grp b h]
  | T, grp, .or a b, h => by
    simp only [cteShiftExpr, evalExpr]
    rw [cteEvalExpr_shift db S T grp a h, cteEvalExpr_shift db S T grp b h]
  | T, grp, .not a, h => by simp only [cteShiftExpr, evalExpr]; rw [cteEvalExpr_shift db S T grp a h]
  | T, grp, .isNull a, h => by simp only [cteShiftExpr, evalExpr]; rw [cteEvalExpr_shift db S T grp a h]
  | T, grp, .isNotNull a, h => by simp only [cteShiftExpr, evalExpr]; rw [cteEvalExpr_shift db S T grp a h]
  | T, grp, .caseWhen arms d, h => by
    simp only [cteShiftExpr, evalExpr]
    rw [cteEvalArms_shift db S T grp arms h, cteEvalExpr_shift db S T grp d h]
  | T, grp, .size a, h => by simp only [cteShiftExpr, evalExpr]; rw [cteEvalExpr_shift db S T grp a h]
  | T, grp, .abs a, h => by simp only [cteShiftExpr, evalExpr]; rw [cteEvalExpr_shift db S T grp a h]
  | T, grp, .strPred op a b, h => by
    simp only [cteShiftExpr, evalExpr]
    rw [cteEvalExpr_shift db S T grp a h, cteEvalExpr_shift db S T grp b h]
  | T, grp, .fn n xs, h => by simp only [cteShiftExpr, evalExpr]; rw [cteEvalValues_shift db S T grp xs h]
  | T, grp, .agg fn a, h => by
    simp only [cteShiftExpr, evalExpr]
    cases grp with
    | nil => rfl
    | cons g gs =>
      have hT : T ≠ [] := h (by simp)
      congr 1
      apply List.map_congr_left
      intro lv _
      rw [cteDropLast_append_of_ne_nil S T hT, List.append_assoc]
      exact cteEvalExpr_shift db S (T.dropLast ++ [lv]) [] a (fun hc => absurd rfl hc)
  | T, _, .exists q, _ => by simp only [cteShiftExpr, evalExpr]; rw [cteEvalSelect_shift db S T q]
  | T, _, .sub q, _ => by simp only [cteShiftExpr, evalExpr]; rw [cteEvalSelect_shift db S T q]
  | T, grp, .array xs, h => by simp only [cteShiftExpr, evalExpr]; rw [cteEvalValues_shift db S T grp xs h]

private theorem cteEvalValues_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (xs : List Expr),
      (grp ≠ [] → T ≠ []) →
      evalValues db (S ++ T) grp (cteShiftExprList S.length xs) = evalValues db T grp xs
  | _, _, [], _ => rfl
  | T, grp, e :: rest, h => by
    simp only [cteShiftExprList, evalValues]
    rw [cteEvalExpr_shift db S T grp e h, cteEvalValues_shift db S T grp rest h]

private theorem cteEvalValueLists_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (xss : List (List Expr)),
      (grp ≠ [] → T ≠ []) →
      evalValueLists db (S ++ T) grp (cteShiftExprListList S.length xss) = evalValueLists db T grp xss
  | _, _, [], _ => rfl
  | T, grp, xs :: rest, h => by
    simp only [cteShiftExprListList, evalValueLists]
    rw [cteEvalValues_shift db S T grp xs h, cteEvalValueLists_shift db S T grp rest h]

private theorem cteEvalNamedExprs_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (xs : List (String × Expr)),
      (grp ≠ [] → T ≠ []) →
      evalNamedExprs db (S ++ T) grp (cteShiftStrExprList S.length xs) = evalNamedExprs db T grp xs
  | _, _, [], _ => rfl
  | T, grp, (n, e) :: rest, h => by
    simp only [cteShiftStrExprList, evalNamedExprs]
    rw [cteEvalExpr_shift db S T grp e h, cteEvalNamedExprs_shift db S T grp rest h]

private theorem cteEvalKeyFilters_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (xs : List (Nat × Expr)),
      (grp ≠ [] → T ≠ []) →
      evalKeyFilters db (S ++ T) grp (cteShiftNatExprList S.length xs) = evalKeyFilters db T grp xs
  | _, _, [], _ => rfl
  | T, grp, (idx, e) :: rest, h => by
    simp only [cteShiftNatExprList, evalKeyFilters]
    rw [cteEvalExpr_shift db S T grp e h, cteEvalKeyFilters_shift db S T grp rest h]

private theorem cteEvalArms_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (arms : List (Expr × Expr)),
      (grp ≠ [] → T ≠ []) →
      evalArms db (S ++ T) grp (cteShiftExprPairList S.length arms) = evalArms db T grp arms
  | _, _, [], _ => rfl
  | T, grp, (c, v) :: rest, h => by
    simp only [cteShiftExprPairList, evalArms]
    rw [cteEvalExpr_shift db S T grp c h, cteEvalExpr_shift db S T grp v h,
        cteEvalArms_shift db S T grp rest h]

private theorem cteEvalItems_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (items : List (Expr × String)),
      (grp ≠ [] → T ≠ []) →
      evalItems db (S ++ T) grp (cteShiftExprStrList S.length items) = evalItems db T grp items
  | _, _, [], _ => rfl
  | T, grp, (e, n) :: rest, h => by
    simp only [cteShiftExprStrList, evalItems]
    rw [cteEvalExpr_shift db S T grp e h, cteEvalItems_shift db S T grp rest h]

private theorem cteEvalKeys_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (ks : List Expr),
      evalKeys db (S ++ T) (cteShiftExprList S.length ks) = evalKeys db T ks
  | _, [] => rfl
  | T, e :: rest => by
    simp only [cteShiftExprList, evalKeys]
    rw [cteEvalExpr_shift db S T [] e (fun h => absurd rfl h), cteEvalKeys_shift db S T rest]

private theorem cteHoldsAll_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (fs : List Expr),
      holdsAll db (S ++ T) (cteShiftExprList S.length fs) = holdsAll db T fs
  | _, [] => rfl
  | T, e :: rest => by
    simp only [cteShiftExprList, holdsAll]
    rw [cteEvalExpr_shift db S T [] e (fun h => absurd rfl h), cteHoldsAll_shift db S T rest]

private theorem cteEvalItem_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (lv : Level α) (i : Item),
      evalItem db (S ++ T) lv (cteShiftItem S.length i) = evalItem db T lv i
  | T, lv, .unnest e => by
    simp only [cteShiftItem, evalItem, List.append_assoc]
    rw [cteEvalExpr_shift db S (T ++ [lv]) [] e (fun h => absurd rfl h)]
  | _, _, .table _ => rfl
  | T, _, .derived q => by
    simp only [cteShiftItem, evalItem]; rw [cteEvalSelect_shift db S T q]
  | T, lv, .lateral q => by
    simp only [cteShiftItem, evalItem, List.append_assoc]; rw [cteEvalSelect_shift db S (T ++ [lv]) q]
  | T, lv, .recTrail et near far eid tt tk tc minD sk sc prior kf => by
    simp only [cteShiftItem, evalItem, List.append_assoc]
    rw [cteEvalValues_shift db S (T ++ [lv]) [] sk (fun h => absurd rfl h),
        cteEvalNamedExprs_shift db S (T ++ [lv]) [] sc (fun h => absurd rfl h),
        cteEvalValueLists_shift db S (T ++ [lv]) [] prior (fun h => absurd rfl h),
        cteEvalKeyFilters_shift db S (T ++ [lv]) [] kf (fun h => absurd rfl h)]
  | T, _, .magicRecTrail seed et near far eid tt tk tc minD kf => by
    simp only [cteShiftItem, evalItem]
    rw [cteEvalSelect_shift db S T seed,
        cteEvalKeyFilters_shift db S T [] kf (fun h => absurd rfl h)]
  | T, lv, .reach et near far tt tk sk => by
    simp only [cteShiftItem, evalItem, List.append_assoc]
    rw [cteEvalValues_shift db S (T ++ [lv]) [] sk (fun h => absurd rfl h)]
  | T, lv, .minDepthReach et near far tt tk sk => by
    simp only [cteShiftItem, evalItem, List.append_assoc]
    rw [cteEvalValues_shift db S (T ++ [lv]) [] sk (fun h => absurd rfl h)]
  | _, _, .windowAgg .. => rfl

private theorem cteCrossItems_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (is : List Item) (acc : List (Level α)),
      crossItems db (S ++ T) (cteShiftItemList S.length is) acc = crossItems db T is acc
  | _, [], _ => rfl
  | T, i :: rest, acc => by
    simp only [cteShiftItemList, crossItems]
    have hi : ∀ lv, evalItem db (S ++ T) lv (cteShiftItem S.length i) = evalItem db T lv i :=
      fun lv => cteEvalItem_shift db S T lv i
    have hacc : acc.flatMap (fun lv => (evalItem db (S ++ T) lv (cteShiftItem S.length i)).map fun row => lv ++ [row]) =
                acc.flatMap (fun lv => (evalItem db T lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [hi lv]
    rw [hacc]
    exact cteCrossItems_shift db S T rest _

private theorem cteEvalFroms_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (fs : List From) (acc : List (Level α)),
      evalFroms db (S ++ T) (cteShiftFromList S.length fs) acc = evalFroms db T fs acc
  | _, [], _ => rfl
  | T, .item i :: rest, acc => by
    simp only [cteShiftFromList, cteShiftFrom, evalFroms]
    have hi : ∀ lv, evalItem db (S ++ T) lv (cteShiftItem S.length i) = evalItem db T lv i :=
      fun lv => cteEvalItem_shift db S T lv i
    have hacc : acc.flatMap (fun lv => (evalItem db (S ++ T) lv (cteShiftItem S.length i)).map fun row => lv ++ [row]) =
                acc.flatMap (fun lv => (evalItem db T lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [hi lv]
    rw [hacc]
    exact cteEvalFroms_shift db S T rest _
  | T, .leftJoin is on :: rest, acc => by
    simp only [cteShiftFromList, cteShiftFrom, evalFroms]
    have hlen : (cteShiftItemList S.length is).length = is.length := by
      induction is with
      | nil => rfl
      | cons _ _ ih => simp [cteShiftItemList, ih]
    have hacc : (acc.flatMap fun lv =>
        let ms := (crossItems db (S ++ T) (cteShiftItemList S.length is) [lv]).filter fun lv' =>
          isTrue (evalExpr db ((S ++ T) ++ [lv']) [] (cteShiftExpr S.length on))
        if ms.isEmpty then [lv ++ (cteShiftItemList S.length is).map fun _ => nullRow] else ms) =
      (acc.flatMap fun lv =>
        let ms := (crossItems db T is [lv]).filter fun lv' => isTrue (evalExpr db (T ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [cteCrossItems_shift db S T is [lv]]
      have hon : (fun lv' => isTrue (evalExpr db ((S ++ T) ++ [lv']) [] (cteShiftExpr S.length on))) =
                 (fun lv' => isTrue (evalExpr db (T ++ [lv']) [] on)) :=
        funext fun lv' => by
          rw [List.append_assoc]
          exact congrArg isTrue (cteEvalExpr_shift db S (T ++ [lv']) [] on (fun h => absurd rfl h))
      rw [hon]
      have hnull : ∀ xs : List Item, (cteShiftItemList S.length xs).map (fun _ => (nullRow : Row α)) =
                   xs.map (fun _ => (nullRow : Row α)) := by
        intro xs; induction xs with
        | nil => rfl
        | cons _ _ ih => simp [cteShiftItemList, ih]
      rw [hnull is]
    rw [hacc]
    exact cteEvalFroms_shift db S T rest _

private theorem cteEvalSelect_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (q : Select),
      evalSelect db (S ++ T) (cteShiftSelect S.length q) = evalSelect db T q
  | T, .mk d items froms filter none ord off lim => by
    simp only [cteShiftSelect, evalSelect]
    rw [cteEvalFroms_shift db S T froms [[]]]
    have hfilt : (fun lv => holdsAll db ((S ++ T) ++ [lv]) (cteShiftExprList S.length filter)) =
                 (fun lv => holdsAll db (T ++ [lv]) filter) :=
      funext fun lv => by rw [List.append_assoc]; exact cteHoldsAll_shift db S (T ++ [lv]) filter
    have hitems : (fun p : Level α × List (Level α) => evalItems db ((S ++ T) ++ [p.1]) p.2 (cteShiftExprStrList S.length items)) =
                  (fun p : Level α × List (Level α) => evalItems db (T ++ [p.1]) p.2 items) :=
      funext fun p => by
        rw [List.append_assoc]
        exact cteEvalItems_shift db S (T ++ [p.1]) p.2 items (fun _ => by simp)
    rw [hfilt, hitems]
  | T, .mk d items froms filter (some []) ord off lim => by
    simp only [cteShiftSelect, cteShiftExprList, evalSelect]
    rw [cteEvalFroms_shift db S T froms [[]]]
    have hfilt : (fun lv => holdsAll db ((S ++ T) ++ [lv]) (cteShiftExprList S.length filter)) =
                 (fun lv => holdsAll db (T ++ [lv]) filter) :=
      funext fun lv => by rw [List.append_assoc]; exact cteHoldsAll_shift db S (T ++ [lv]) filter
    have hitems : (fun p : Level α × List (Level α) => evalItems db ((S ++ T) ++ [p.1]) p.2 (cteShiftExprStrList S.length items)) =
                  (fun p : Level α × List (Level α) => evalItems db (T ++ [p.1]) p.2 items) :=
      funext fun p => by
        rw [List.append_assoc]
        exact cteEvalItems_shift db S (T ++ [p.1]) p.2 items (fun _ => by simp)
    rw [hfilt, hitems]
  | T, .mk d items froms filter (some (k :: ks')) ord off lim => by
    simp only [cteShiftSelect, cteShiftExprList, evalSelect]
    rw [cteEvalFroms_shift db S T froms [[]]]
    have hfilt : (fun lv => holdsAll db ((S ++ T) ++ [lv]) (cteShiftExprList S.length filter)) =
                 (fun lv => holdsAll db (T ++ [lv]) filter) :=
      funext fun lv => by rw [List.append_assoc]; exact cteHoldsAll_shift db S (T ++ [lv]) filter
    have hks : (fun lv => evalKeys db ((S ++ T) ++ [lv]) (cteShiftExpr S.length k :: cteShiftExprList S.length ks')) =
               (fun lv => evalKeys db (T ++ [lv]) (k :: ks')) :=
      funext fun lv => by
        rw [List.append_assoc]
        exact cteEvalKeys_shift db S (T ++ [lv]) (k :: ks')
    have hitems : (fun p : Level α × List (Level α) => evalItems db ((S ++ T) ++ [p.1]) p.2 (cteShiftExprStrList S.length items)) =
                  (fun p : Level α × List (Level α) => evalItems db (T ++ [p.1]) p.2 items) :=
      funext fun p => by
        rw [List.append_assoc]
        exact cteEvalItems_shift db S (T ++ [p.1]) p.2 items (fun _ => by simp)
    rw [hfilt, hks, hitems]
  | T, .unionAll names a b => by
    simp only [cteShiftSelect, evalSelect]
    rw [cteEvalSelect_shift db S T a, cteEvalSelect_shift db S T b]
end

private theorem cteEvalSelect_shift_top (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (cteShiftSelect S.length q) = evalQuery db q := by
  have h := cteEvalSelect_shift db S [] q
  simpa [evalQuery] using h

end ShiftSound

/-! ### 2d. Uncorrelated check (`cteMinLevelGe`) and Unshifting (`cteUnshiftSelect`) -/

mutual
private def cteMinLevelGeExpr (d : Nat) : Expr → Bool
  | .col l _ _ => decide (d ≤ l)
  | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteMinLevelGeExpr d a && cteMinLevelGeExpr d b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => cteMinLevelGeExpr d a
  | .caseWhen arms e => cteMinLevelGeExprPairList d arms && cteMinLevelGeExpr d e
  | .fn _ xs | .array xs => cteMinLevelGeExprList d xs
  | .exists q | .sub q => cteMinLevelGeSelect d q

private def cteMinLevelGeExprList (d : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => cteMinLevelGeExpr d e && cteMinLevelGeExprList d rest

private def cteMinLevelGeExprPairList (d : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => cteMinLevelGeExpr d c && cteMinLevelGeExpr d v && cteMinLevelGeExprPairList d rest

private def cteMinLevelGeStrExprList (d : Nat) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: rest => cteMinLevelGeExpr d e && cteMinLevelGeStrExprList d rest

private def cteMinLevelGeNatExprList (d : Nat) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest => cteMinLevelGeExpr d e && cteMinLevelGeNatExprList d rest

private def cteMinLevelGeExprListList (d : Nat) : List (List Expr) → Bool
  | [] => true
  | xs :: rest => cteMinLevelGeExprList d xs && cteMinLevelGeExprListList d rest

private def cteMinLevelGeExprStrList (d : Nat) : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => cteMinLevelGeExpr d e && cteMinLevelGeExprStrList d rest

private def cteMinLevelGeItem (d : Nat) : Item → Bool
  | .table _ | .windowAgg .. => true
  | .derived q | .lateral q => cteMinLevelGeSelect d q
  | .unnest e => cteMinLevelGeExpr d e
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
      cteMinLevelGeExprList d sk && cteMinLevelGeStrExprList d sc &&
      cteMinLevelGeExprListList d prior && cteMinLevelGeNatExprList d kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
      cteMinLevelGeSelect d seed && cteMinLevelGeNatExprList d kf
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => cteMinLevelGeExprList d sk

private def cteMinLevelGeItemList (d : Nat) : List Item → Bool
  | [] => true
  | i :: rest => cteMinLevelGeItem d i && cteMinLevelGeItemList d rest

private def cteMinLevelGeFrom (d : Nat) : From → Bool
  | .item i => cteMinLevelGeItem d i
  | .leftJoin is on => cteMinLevelGeItemList d is && cteMinLevelGeExpr d on

private def cteMinLevelGeFromList (d : Nat) : List From → Bool
  | [] => true
  | f :: rest => cteMinLevelGeFrom d f && cteMinLevelGeFromList d rest

private def cteMinLevelGeSelect (d : Nat) : Select → Bool
  | .mk _ items froms filter grp _ _ _ =>
      cteMinLevelGeExprStrList d items && cteMinLevelGeFromList d froms &&
      cteMinLevelGeExprList d filter &&
      (match grp with | none => true | some ks => cteMinLevelGeExprList d ks)
  | .unionAll _ a b => cteMinLevelGeSelect d a && cteMinLevelGeSelect d b
end

mutual
private def cteUnshiftExpr (d : Nat) : Expr → Expr
  | .col l p c => .col (l - d) p c
  | .lit v => .lit v
  | .cmp op a b => .cmp op (cteUnshiftExpr d a) (cteUnshiftExpr d b)
  | .arith op a b => .arith op (cteUnshiftExpr d a) (cteUnshiftExpr d b)
  | .and a b => .and (cteUnshiftExpr d a) (cteUnshiftExpr d b)
  | .or a b => .or (cteUnshiftExpr d a) (cteUnshiftExpr d b)
  | .not a => .not (cteUnshiftExpr d a)
  | .isNull a => .isNull (cteUnshiftExpr d a)
  | .isNotNull a => .isNotNull (cteUnshiftExpr d a)
  | .caseWhen arms e => .caseWhen (cteUnshiftExprPairList d arms) (cteUnshiftExpr d e)
  | .size a => .size (cteUnshiftExpr d a)
  | .abs a => .abs (cteUnshiftExpr d a)
  | .strPred op a b => .strPred op (cteUnshiftExpr d a) (cteUnshiftExpr d b)
  | .fn n xs => .fn n (cteUnshiftExprList d xs)
  | .countStar => .countStar
  | .agg fn a => .agg fn (cteUnshiftExpr d a)
  | .exists q => .exists (cteUnshiftSelect d q)
  | .sub q => .sub (cteUnshiftSelect d q)
  | .array xs => .array (cteUnshiftExprList d xs)

private def cteUnshiftExprList (d : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => cteUnshiftExpr d e :: cteUnshiftExprList d rest

private def cteUnshiftExprPairList (d : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (cteUnshiftExpr d c, cteUnshiftExpr d v) :: cteUnshiftExprPairList d rest

private def cteUnshiftStrExprList (d : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, cteUnshiftExpr d e) :: cteUnshiftStrExprList d rest

private def cteUnshiftNatExprList (d : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (n, e) :: rest => (n, cteUnshiftExpr d e) :: cteUnshiftNatExprList d rest

private def cteUnshiftExprListList (d : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => cteUnshiftExprList d xs :: cteUnshiftExprListList d rest

private def cteUnshiftExprStrList (d : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (cteUnshiftExpr d e, n) :: cteUnshiftExprStrList d rest

private def cteUnshiftItem (d : Nat) : Item → Item
  | .table n => .table n
  | .derived q => .derived (cteUnshiftSelect d q)
  | .lateral q => .lateral (cteUnshiftSelect d q)
  | .unnest e => .unnest (cteUnshiftExpr d e)
  | .recTrail et near far eid tt tk tc minD sk sc prior kf =>
      .recTrail et near far eid tt tk tc minD (cteUnshiftExprList d sk)
        (cteUnshiftStrExprList d sc) (cteUnshiftExprListList d prior) (cteUnshiftNatExprList d kf)
  | .magicRecTrail seed et near far eid tt tk tc minD kf =>
      .magicRecTrail (cteUnshiftSelect d seed) et near far eid tt tk tc minD
        (cteUnshiftNatExprList d kf)
  | .reach et near far tt tk sk => .reach et near far tt tk (cteUnshiftExprList d sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (cteUnshiftExprList d sk)
  | .windowAgg tbl partCols winFn winAlias => .windowAgg tbl partCols winFn winAlias

private def cteUnshiftItemList (d : Nat) : List Item → List Item
  | [] => []
  | i :: rest => cteUnshiftItem d i :: cteUnshiftItemList d rest

private def cteUnshiftFrom (d : Nat) : From → From
  | .item i => .item (cteUnshiftItem d i)
  | .leftJoin is on => .leftJoin (cteUnshiftItemList d is) (cteUnshiftExpr d on)

private def cteUnshiftFromList (d : Nat) : List From → List From
  | [] => []
  | f :: rest => cteUnshiftFrom d f :: cteUnshiftFromList d rest

private def cteUnshiftSelect (d : Nat) : Select → Select
  | .mk dist items froms filter grp ord off lim =>
      .mk dist (cteUnshiftExprStrList d items) (cteUnshiftFromList d froms)
        (cteUnshiftExprList d filter)
        (match grp with | none => none | some ks => some (cteUnshiftExprList d ks)) ord off lim
  | .unionAll names a b => .unionAll names (cteUnshiftSelect d a) (cteUnshiftSelect d b)
end

mutual
private theorem cteShift_unshiftExpr (d : Nat) :
    ∀ e : Expr, cteMinLevelGeExpr d e = true → cteShiftExpr d (cteUnshiftExpr d e) = e
  | .col l p c, h => by
    simp [cteMinLevelGeExpr] at h
    simp [cteShiftExpr, cteUnshiftExpr]; omega
  | .lit _, _ | .countStar, _ => rfl
  | .cmp _ a b, h => by
    simp [cteMinLevelGeExpr] at h
    simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h.1, cteShift_unshiftExpr d b h.2]
  | .arith _ a b, h => by
    simp [cteMinLevelGeExpr] at h
    simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h.1, cteShift_unshiftExpr d b h.2]
  | .and a b, h => by
    simp [cteMinLevelGeExpr] at h
    simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h.1, cteShift_unshiftExpr d b h.2]
  | .or a b, h => by
    simp [cteMinLevelGeExpr] at h
    simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h.1, cteShift_unshiftExpr d b h.2]
  | .not a, h => by simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h]
  | .isNull a, h => by simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h]
  | .isNotNull a, h => by simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h]
  | .caseWhen arms e, h => by
    simp [cteMinLevelGeExpr] at h
    simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExprPairList d arms h.1, cteShift_unshiftExpr d e h.2]
  | .size a, h => by simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h]
  | .abs a, h => by simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h]
  | .strPred _ a b, h => by
    simp [cteMinLevelGeExpr] at h
    simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h.1, cteShift_unshiftExpr d b h.2]
  | .fn _ xs, h => by simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExprList d xs h]
  | .agg _ a, h => by simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExpr d a h]
  | .exists q, h => by simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftSelect d q h]
  | .sub q, h => by simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftSelect d q h]
  | .array xs, h => by simp [cteShiftExpr, cteUnshiftExpr, cteShift_unshiftExprList d xs h]

private theorem cteShift_unshiftExprList (d : Nat) :
    ∀ xs : List Expr, cteMinLevelGeExprList d xs = true → cteShiftExprList d (cteUnshiftExprList d xs) = xs
  | [], _ => rfl
  | e :: rest, h => by
    simp [cteMinLevelGeExprList] at h
    simp [cteShiftExprList, cteUnshiftExprList, cteShift_unshiftExpr d e h.1, cteShift_unshiftExprList d rest h.2]

private theorem cteShift_unshiftExprPairList (d : Nat) :
    ∀ xs : List (Expr × Expr), cteMinLevelGeExprPairList d xs = true →
      cteShiftExprPairList d (cteUnshiftExprPairList d xs) = xs
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp [cteMinLevelGeExprPairList] at h
    simp [cteShiftExprPairList, cteUnshiftExprPairList, cteShift_unshiftExpr d c h.1.1,
          cteShift_unshiftExpr d v h.1.2, cteShift_unshiftExprPairList d rest h.2]

private theorem cteShift_unshiftStrExprList (d : Nat) :
    ∀ xs : List (String × Expr), cteMinLevelGeStrExprList d xs = true →
      cteShiftStrExprList d (cteUnshiftStrExprList d xs) = xs
  | [], _ => rfl
  | (n, e) :: rest, h => by
    simp [cteMinLevelGeStrExprList] at h
    simp [cteShiftStrExprList, cteUnshiftStrExprList, cteShift_unshiftExpr d e h.1,
          cteShift_unshiftStrExprList d rest h.2]

private theorem cteShift_unshiftNatExprList (d : Nat) :
    ∀ xs : List (Nat × Expr), cteMinLevelGeNatExprList d xs = true →
      cteShiftNatExprList d (cteUnshiftNatExprList d xs) = xs
  | [], _ => rfl
  | (n, e) :: rest, h => by
    simp [cteMinLevelGeNatExprList] at h
    simp [cteShiftNatExprList, cteUnshiftNatExprList, cteShift_unshiftExpr d e h.1,
          cteShift_unshiftNatExprList d rest h.2]

private theorem cteShift_unshiftExprListList (d : Nat) :
    ∀ xss : List (List Expr), cteMinLevelGeExprListList d xss = true →
      cteShiftExprListList d (cteUnshiftExprListList d xss) = xss
  | [], _ => rfl
  | xs :: rest, h => by
    simp [cteMinLevelGeExprListList] at h
    simp [cteShiftExprListList, cteUnshiftExprListList, cteShift_unshiftExprList d xs h.1,
          cteShift_unshiftExprListList d rest h.2]

private theorem cteShift_unshiftExprStrList (d : Nat) :
    ∀ xs : List (Expr × String), cteMinLevelGeExprStrList d xs = true →
      cteShiftExprStrList d (cteUnshiftExprStrList d xs) = xs
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp [cteMinLevelGeExprStrList] at h
    simp [cteShiftExprStrList, cteUnshiftExprStrList, cteShift_unshiftExpr d e h.1,
          cteShift_unshiftExprStrList d rest h.2]

private theorem cteShift_unshiftItem (d : Nat) :
    ∀ i : Item, cteMinLevelGeItem d i = true → cteShiftItem d (cteUnshiftItem d i) = i
  | .table _, _ | .windowAgg .., _ => rfl
  | .derived q, h => by simp [cteShiftItem, cteUnshiftItem, cteShift_unshiftSelect d q h]
  | .lateral q, h => by simp [cteShiftItem, cteUnshiftItem, cteShift_unshiftSelect d q h]
  | .unnest e, h => by simp [cteShiftItem, cteUnshiftItem, cteShift_unshiftExpr d e h]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf, h => by
    simp [cteMinLevelGeItem] at h
    simp [cteShiftItem, cteUnshiftItem, cteShift_unshiftExprList d sk h.1.1.1,
          cteShift_unshiftStrExprList d sc h.1.1.2, cteShift_unshiftExprListList d prior h.1.2,
          cteShift_unshiftNatExprList d kf h.2]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf, h => by
    simp [cteMinLevelGeItem] at h
    simp [cteShiftItem, cteUnshiftItem, cteShift_unshiftSelect d seed h.1,
          cteShift_unshiftNatExprList d kf h.2]
  | .reach _ _ _ _ _ sk, h => by
    simp [cteShiftItem, cteUnshiftItem, cteShift_unshiftExprList d sk h]
  | .minDepthReach _ _ _ _ _ sk, h => by
    simp [cteShiftItem, cteUnshiftItem, cteShift_unshiftExprList d sk h]

private theorem cteShift_unshiftItemList (d : Nat) :
    ∀ is : List Item, cteMinLevelGeItemList d is = true →
      cteShiftItemList d (cteUnshiftItemList d is) = is
  | [], _ => rfl
  | i :: rest, h => by
    simp [cteMinLevelGeItemList] at h
    simp [cteShiftItemList, cteUnshiftItemList, cteShift_unshiftItem d i h.1,
          cteShift_unshiftItemList d rest h.2]

private theorem cteShift_unshiftFrom (d : Nat) :
    ∀ f : From, cteMinLevelGeFrom d f = true → cteShiftFrom d (cteUnshiftFrom d f) = f
  | .item i, h => by simp [cteShiftFrom, cteUnshiftFrom, cteShift_unshiftItem d i h]
  | .leftJoin is on, h => by
    simp [cteMinLevelGeFrom] at h
    simp [cteShiftFrom, cteUnshiftFrom, cteShift_unshiftItemList d is h.1,
          cteShift_unshiftExpr d on h.2]

private theorem cteShift_unshiftFromList (d : Nat) :
    ∀ fs : List From, cteMinLevelGeFromList d fs = true →
      cteShiftFromList d (cteUnshiftFromList d fs) = fs
  | [], _ => rfl
  | f :: rest, h => by
    simp [cteMinLevelGeFromList] at h
    simp [cteShiftFromList, cteUnshiftFromList, cteShift_unshiftFrom d f h.1,
          cteShift_unshiftFromList d rest h.2]

private theorem cteShift_unshiftSelect (d : Nat) :
    ∀ q : Select, cteMinLevelGeSelect d q = true → cteShiftSelect d (cteUnshiftSelect d q) = q
  | .mk dist items froms filter none ord off lim, h => by
    simp [cteMinLevelGeSelect] at h
    rcases h with ⟨⟨hi, hf⟩, hfl⟩
    simp only [cteShiftSelect, cteUnshiftSelect, cteShift_unshiftExprStrList d items hi,
               cteShift_unshiftFromList d froms hf, cteShift_unshiftExprList d filter hfl]
  | .mk dist items froms filter (some ks) ord off lim, h => by
    simp [cteMinLevelGeSelect] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, hg⟩
    simp only [cteShiftSelect, cteUnshiftSelect, cteShift_unshiftExprStrList d items hi,
               cteShift_unshiftFromList d froms hf, cteShift_unshiftExprList d filter hfl,
               cteShift_unshiftExprList d ks hg]
  | .unionAll names a b, h => by
    simp [cteMinLevelGeSelect] at h
    simp [cteShiftSelect, cteUnshiftSelect, cteShift_unshiftSelect d a h.1,
          cteShift_unshiftSelect d b h.2]
end

private theorem cteEvalSelect_unshift {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (q : Select) (h : cteMinLevelGeSelect S.length q = true) :
    evalQuery db (cteUnshiftSelect S.length q) = evalSelect db S q := by
  rw [← cteEvalSelect_shift_top db S (cteUnshiftSelect S.length q),
      cteShift_unshiftSelect S.length q h]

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

private theorem cteLength_dropLast_append {β : Type} (S : List β) (x : β) (hS : S ≠ []) :
    (S.dropLast ++ [x]).length = S.length := by
  cases S with
  | nil => exact absurd rfl hS
  | cons a rest => simp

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

/-! ## Section 5: Pass 3 — `pred.pushdown-cte` (`pushPredIntoCte`) -/

mutual
private def ctePureColPred (lvl pos : Nat) : Expr → Bool
  | .col l p _ => decide (l = lvl ∧ p = pos)
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      ctePureColPred lvl pos a && ctePureColPred lvl pos b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => ctePureColPred lvl pos a
  | .caseWhen arms e => ctePureColPredPairs lvl pos arms && ctePureColPred lvl pos e
  | .fn _ xs | .array xs => ctePureColPredList lvl pos xs
  | .countStar | .agg .. | .exists .. | .sub .. => false

private def ctePureColPredList (lvl pos : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => ctePureColPred lvl pos e && ctePureColPredList lvl pos rest

private def ctePureColPredPairs (lvl pos : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => ctePureColPred lvl pos c && ctePureColPred lvl pos v && ctePureColPredPairs lvl pos rest
end

mutual
private def cteRetargetExpr (dstLvl dstPos : Nat) : Expr → Expr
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

private def cteRetargetExprList (dstLvl dstPos : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => cteRetargetExpr dstLvl dstPos e :: cteRetargetExprList dstLvl dstPos rest

private def cteRetargetExprPairs (dstLvl dstPos : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
      (cteRetargetExpr dstLvl dstPos c, cteRetargetExpr dstLvl dstPos v) ::
      cteRetargetExprPairs dstLvl dstPos rest
end

mutual
private theorem cteEvalExpr_pure_retarget {α : Type} [Scalar α] [DecidableEq α]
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

private theorem cteEvalValues_pure_retarget {α : Type} [Scalar α] [DecidableEq α]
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

private theorem cteEvalArms_pure_retarget {α : Type} [Scalar α] [DecidableEq α]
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

/-! ## Section 6: Pass 4 — `proj.unused-cte` (`pruneUnusedCtes`) -/

/-! ### Phase 6a: Backward-reachability dead-CTE elimination (`cteDropUnused`) -/

private def cteDropUnusedAux : List CteDef → List String → List CteDef × List String
  | [], live => ([], live)
  | c :: rest, liveAfter =>
      let (rest', liveForC) := cteDropUnusedAux rest liveAfter
      if liveForC.contains c.name then
        (c :: rest', (liveForC.filter (· != c.name)) ++ cteSelectTables c.body)
      else
        (rest', liveForC)

/-- Drop CTE definitions never referenced by `main` or any live CTE (backward reachability). -/
def cteDropUnused (p : CtePlan) : CtePlan :=
  ⟨(cteDropUnusedAux p.ctes (cteSelectTables p.main)).1, p.main⟩

theorem cteDropUnused_outputNames (p : CtePlan) :
    (cteDropUnused p).outputNames = p.outputNames := rfl

private theorem cteDropUnusedAux_sound {α : Type} [Scalar α] [DecidableEq α] :
    ∀ (ctes : List CteDef) (liveAfter : List String) (db₁ db₂ : Tables α),
      (∀ t ∈ (cteDropUnusedAux ctes liveAfter).2, db₁ t = db₂ t) →
      ∀ t ∈ liveAfter,
        evalCteDefs db₁ (cteDropUnusedAux ctes liveAfter).1 t = evalCteDefs db₂ ctes t
  | [], _, _, _, hagree, t, ht => hagree t ht
  | c :: rest, liveAfter, db₁, db₂, hagree, t, ht => by
    simp only [cteDropUnusedAux] at hagree ⊢
    split at hagree
    · rename_i hlive
      simp only [hlive, ↓reduceIte, evalCteDefs]
      have hbody : evalQuery db₁ c.body = evalQuery db₂ c.body :=
        cteEvalSelect_congr_db db₁ db₂ [] c.body fun u hu =>
          hagree u (List.mem_append.mpr (Or.inr hu))
      rw [hbody]
      apply cteDropUnusedAux_sound rest liveAfter _ _ _ t ht
      intro u hu
      simp only [cteBindTable]
      by_cases huc : u == c.name
      · simp [huc]
      · simp only [huc, Bool.false_eq_true, ↓reduceIte]
        have hne : (u != c.name) = true := by simp [bne, huc]
        exact hagree u (List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hu, hne⟩)))
    · rename_i hdead
      simp only [hdead, Bool.false_eq_true, ↓reduceIte, evalCteDefs]
      apply cteDropUnusedAux_sound rest liveAfter _ _ _ t ht
      intro u hu
      simp only [cteBindTable]
      have hne : (u == c.name) = false := by
        cases h : (u == c.name)
        · rfl
        · exfalso
          have heq : u = c.name := by simpa using h
          subst heq
          exact hdead (by simpa using hu)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hagree u hu

theorem cteDropUnused_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (p : CtePlan) :
    evalCtePlan db (cteDropUnused p) = evalCtePlan db p := by
  unfold evalCtePlan cteDropUnused
  exact cteEvalSelect_congr_db _ _ [] p.main fun t ht =>
    cteDropUnusedAux_sound p.ctes (cteSelectTables p.main) db db (fun _ _ => rfl) t ht

/-! ### Phase 6b: Column-agreement semantics & unused-column pruning (`ctePruneColumns`) -/

private def cteRowsAgreeOn {α : Type} (cols : List String) (r₁ r₂ : Row α) : Prop :=
  ∀ c ∈ cols, r₁ c = r₂ c

private def cteLevelAgree {α : Type} (lvl : Nat) (tracked : List (Nat × Nat))
    (cols : List String) (lv₁ lv₂ : Level α) : Prop :=
  lv₁.length = lv₂.length ∧
  ∀ p : Nat, match lv₁[p]?, lv₂[p]? with
    | some r₁, some r₂ => if (lvl, p) ∈ tracked then cteRowsAgreeOn cols r₁ r₂ else r₁ = r₂
    | none, none => True
    | _, _ => False

private def cteStackAgree {α : Type} (tracked : List (Nat × Nat)) (cols : List String)
    (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧
  ∀ l : Nat, match S₁[l]?, S₂[l]? with
    | some lv₁, some lv₂ => cteLevelAgree l tracked cols lv₁ lv₂
    | none, none => True
    | _, _ => False

private theorem cteLevelAgree_refl {α : Type} (lvl : Nat) (tracked : List (Nat × Nat))
    (cols : List String) (lv : Level α) : cteLevelAgree lvl tracked cols lv lv := by
  refine ⟨rfl, fun p => ?_⟩
  cases lv[p]? with
  | none => trivial
  | some r => dsimp only; split <;> first | exact fun _ _ => rfl | rfl

private theorem cteStackAgree_refl {α : Type} (tracked : List (Nat × Nat)) (cols : List String)
    (S : Stack α) : cteStackAgree tracked cols S S := by
  refine ⟨rfl, fun l => ?_⟩
  cases S[l]? with
  | none => trivial
  | some lv => exact cteLevelAgree_refl l tracked cols lv

private theorem cteLevelAgree_append_row {α : Type} (lvl : Nat) (tracked : List (Nat × Nat))
    (cols : List String) {lv₁ lv₂ : Level α} {r₁ r₂ : Row α}
    (hlv : cteLevelAgree lvl tracked cols lv₁ lv₂)
    (hr : if (lvl, lv₁.length) ∈ tracked then cteRowsAgreeOn cols r₁ r₂ else r₁ = r₂) :
    cteLevelAgree lvl tracked cols (lv₁ ++ [r₁]) (lv₂ ++ [r₂]) := by
  refine ⟨by simp [hlv.1], fun p => ?_⟩
  by_cases hlt : p < lv₁.length
  · have hlt2 : p < lv₂.length := hlv.1 ▸ hlt
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt2]
    exact hlv.2 p
  · by_cases heq : p = lv₁.length
    · subst heq
      have hlen := hlv.1
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simpa [hlen] using hr
    · have hlen := hlv.1
      have hgt1 : (lv₁ ++ [r₁]).length ≤ p := by simp; omega
      have hgt2 : (lv₂ ++ [r₂]).length ≤ p := by simp; omega
      rw [List.getElem?_eq_none hgt1, List.getElem?_eq_none hgt2]
      trivial

private theorem cteLevelAgree_append_nulls {α : Type} (lvl : Nat) (tracked : List (Nat × Nat))
    (cols : List String) {lv₁ lv₂ : Level α} (n : Nat)
    (hlv : cteLevelAgree lvl tracked cols lv₁ lv₂) :
    cteLevelAgree lvl tracked cols (lv₁ ++ List.replicate n nullRow) (lv₂ ++ List.replicate n nullRow) := by
  refine ⟨by simp [hlv.1], fun p => ?_⟩
  by_cases hlt : p < lv₁.length
  · have hlt2 : p < lv₂.length := hlv.1 ▸ hlt
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt2]
    exact hlv.2 p
  · have hlen := hlv.1
    have hge2 : lv₂.length ≤ p := by omega
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right hge2, hlen]
    cases (List.replicate n (nullRow : Row α))[p - lv₂.length]? with
    | none => trivial
    | some r => dsimp only; split <;> first | exact fun _ _ => rfl | rfl

private theorem cteStackAgree_append {α : Type} (tracked : List (Nat × Nat)) (cols : List String)
    {S₁ S₂ : Stack α} {lv₁ lv₂ : Level α}
    (hS : cteStackAgree tracked cols S₁ S₂)
    (hlv : cteLevelAgree S₁.length tracked cols lv₁ lv₂) :
    cteStackAgree tracked cols (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) := by
  refine ⟨by simp [hS.1], fun l => ?_⟩
  by_cases hlt : l < S₁.length
  · have hlt2 : l < S₂.length := hS.1 ▸ hlt
    rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt2]
    exact hS.2 l
  · by_cases heq : l = S₁.length
    · subst heq
      have hlen := hS.1
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simpa [hlen] using hlv
    · have hlen := hS.1
      have hgt1 : (S₁ ++ [lv₁]).length ≤ l := by simp; omega
      have hgt2 : (S₂ ++ [lv₂]).length ≤ l := by simp; omega
      rw [List.getElem?_eq_none hgt1, List.getElem?_eq_none hgt2]
      trivial

private theorem cteStackAgree_dropLast_append {α : Type} (tracked : List (Nat × Nat))
    (cols : List String) {S₁ S₂ : Stack α} {lv₁ lv₂ : Level α}
    (hS : cteStackAgree tracked cols S₁ S₂) (hSne : S₁ ≠ [])
    (hlv : cteLevelAgree (S₁.length - 1) tracked cols lv₁ lv₂) :
    cteStackAgree tracked cols (S₁.dropLast ++ [lv₁]) (S₂.dropLast ++ [lv₂]) := by
  have hlen1 : S₁.dropLast.length = S₁.length - 1 := List.length_dropLast
  have hlen2 : S₂.dropLast.length = S₂.length - 1 := List.length_dropLast
  have hlenS : S₁.length = S₂.length := hS.1
  have hpos : 0 < S₁.length := by cases S₁ with | nil => exact absurd rfl hSne | cons _ _ => simp
  have hdl : cteStackAgree tracked cols S₁.dropLast S₂.dropLast := by
    refine ⟨by omega, fun l => ?_⟩
    by_cases hlt : l < S₁.length - 1
    · have h1 : S₁.dropLast[l]? = S₁[l]? := by
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), List.getElem_dropLast]
      have h2 : S₂.dropLast[l]? = S₂[l]? := by
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), List.getElem_dropLast]
      rw [h1, h2]; exact hS.2 l
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      trivial
  exact cteStackAgree_append tracked cols hdl (hlen1 ▸ hlv)

private theorem cteStackAgree_weaken {α : Type} {tr1 tr2 : List (Nat × Nat)} {cols : List String}
    {S₁ S₂ : Stack α} (hsub : ∀ x ∈ tr1, x ∈ tr2)
    (h : cteStackAgree tr1 cols S₁ S₂) : cteStackAgree tr2 cols S₁ S₂ := by
  refine ⟨h.1, fun l => ?_⟩
  have hl := h.2 l
  cases h1 : S₁[l]? with
  | none =>
    cases h2 : S₂[l]? with
    | none => trivial
    | some _ => rw [h1, h2] at hl; exact hl
  | some lv₁ =>
    cases h2 : S₂[l]? with
    | none => rw [h1, h2] at hl; exact hl
    | some lv₂ =>
      rw [h1, h2] at hl
      refine ⟨hl.1, fun p => ?_⟩
      have hp := hl.2 p
      cases hr1 : lv₁[p]? with
      | none =>
        cases hr2 : lv₂[p]? with
        | none => trivial
        | some _ => rw [hr1, hr2] at hp; exact hp
      | some r₁ =>
        cases hr2 : lv₂[p]? with
        | none => rw [hr1, hr2] at hp; exact hp
        | some r₂ =>
          rw [hr1, hr2] at hp
          by_cases htr1 : (l, p) ∈ tr1
          · simp only [htr1, ↓reduceIte] at hp
            simp only [hsub _ htr1, ↓reduceIte]
            exact hp
          · simp only [htr1, ↓reduceIte] at hp
            subst hp
            dsimp only; split <;> first | exact fun _ _ => rfl | rfl

private theorem cteLookupCol_agree {α : Type} {tracked : List (Nat × Nat)} {cols : List String}
    {S₁ S₂ : Stack α} (hS : cteStackAgree tracked cols S₁ S₂)
    (l p : Nat) (c : String) (hc : (l, p) ∈ tracked → c ∈ cols) :
    lookupCol S₁ l p c = lookupCol S₂ l p c := by
  unfold lookupCol
  have hl := hS.2 l
  cases h1 : S₁[l]? with
  | none =>
    cases h2 : S₂[l]? with
    | none => simp only [h1, h2]
    | some _ => rw [h1, h2] at hl; exact False.elim hl
  | some lv₁ =>
    cases h2 : S₂[l]? with
    | none => rw [h1, h2] at hl; exact False.elim hl
    | some lv₂ =>
      rw [h1, h2] at hl
      simp only [h1, h2]
      have hp := hl.2 p
      cases hr1 : lv₁[p]? with
      | none =>
        cases hr2 : lv₂[p]? with
        | none => simp only [hr1, hr2]
        | some _ => rw [hr1, hr2] at hp; exact False.elim hp
      | some r₁ =>
        cases hr2 : lv₂[p]? with
        | none => rw [hr1, hr2] at hp; exact False.elim hp
        | some r₂ =>
          rw [hr1, hr2] at hp
          simp only [hr1, hr2]
          by_cases htr : (l, p) ∈ tracked
          · simp only [htr, ↓reduceIte] at hp
            exact hp c (hc htr)
          · simp only [htr, ↓reduceIte] at hp
            rw [hp]

private def cteFromsTracked (cname : String) (lvl pos : Nat) : List From → List (Nat × Nat)
  | [] => []
  | .item (.table n) :: rest =>
      (if n == cname then [(lvl, pos)] else []) ++ cteFromsTracked cname lvl (pos + 1) rest
  | .item _ :: rest => cteFromsTracked cname lvl (pos + 1) rest
  | .leftJoin is _ :: rest =>
      let ljPos := (is.zipIdx pos).filterMap fun (it, p) =>
        match it with | .table n => if n == cname then some (lvl, p) else none | _ => none
      ljPos ++ cteFromsTracked cname lvl (pos + is.length) rest

mutual
private def cteOnlyReadsColsExpr (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : Expr → Bool
  | .col l p c => if tracked.contains (l, p) then cols.contains c else true
  | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteOnlyReadsColsExpr cname cols tracked depth a &&
      cteOnlyReadsColsExpr cname cols tracked depth b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteOnlyReadsColsExpr cname cols tracked depth a
  | .caseWhen arms d =>
      cteOnlyReadsColsPairs cname cols tracked depth arms &&
      cteOnlyReadsColsExpr cname cols tracked depth d
  | .fn _ xs | .array xs => cteOnlyReadsColsList cname cols tracked depth xs
  | .exists q | .sub q => cteOnlyReadsColsSelect cname cols tracked depth q

private def cteOnlyReadsColsList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List Expr → Bool
  | [] => true
  | e :: rest =>
      cteOnlyReadsColsExpr cname cols tracked depth e &&
      cteOnlyReadsColsList cname cols tracked depth rest

private def cteOnlyReadsColsPairs (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest =>
      cteOnlyReadsColsExpr cname cols tracked depth c &&
      cteOnlyReadsColsExpr cname cols tracked depth v &&
      cteOnlyReadsColsPairs cname cols tracked depth rest

private def cteOnlyReadsColsStrExprList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: rest =>
      cteOnlyReadsColsExpr cname cols tracked depth e &&
      cteOnlyReadsColsStrExprList cname cols tracked depth rest

private def cteOnlyReadsColsNatExprList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest =>
      cteOnlyReadsColsExpr cname cols tracked depth e &&
      cteOnlyReadsColsNatExprList cname cols tracked depth rest

private def cteOnlyReadsColsListList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List (List Expr) → Bool
  | [] => true
  | xs :: rest =>
      cteOnlyReadsColsList cname cols tracked depth xs &&
      cteOnlyReadsColsListList cname cols tracked depth rest

private def cteOnlyReadsColsExprStrList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest =>
      cteOnlyReadsColsExpr cname cols tracked depth e &&
      cteOnlyReadsColsExprStrList cname cols tracked depth rest

private def cteOnlyReadsColsItem (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : Item → Bool
  | .table _ => true
  | .derived q => cteOnlyReadsColsSelect cname cols tracked depth q
  | .lateral q => cteOnlyReadsColsSelect cname cols tracked (depth + 1) q
  | .unnest e => cteOnlyReadsColsExpr cname cols tracked (depth + 1) e
  | .recTrail et _ _ _ tt _ _ _ sk sc prior kf =>
      et != cname && tt != cname &&
      cteOnlyReadsColsList cname cols tracked (depth + 1) sk &&
      cteOnlyReadsColsStrExprList cname cols tracked (depth + 1) sc &&
      cteOnlyReadsColsListList cname cols tracked (depth + 1) prior &&
      cteOnlyReadsColsNatExprList cname cols tracked (depth + 1) kf
  | .magicRecTrail seed et _ _ _ tt _ _ _ kf =>
      et != cname && tt != cname &&
      cteOnlyReadsColsSelect cname cols tracked depth seed &&
      cteOnlyReadsColsNatExprList cname cols tracked depth kf
  | .reach et _ _ tt _ sk | .minDepthReach et _ _ tt _ sk =>
      et != cname && tt != cname && cteOnlyReadsColsList cname cols tracked (depth + 1) sk
  | .windowAgg tbl _ _ _ => tbl != cname

private def cteOnlyReadsColsItemList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List Item → Bool
  | [] => true
  | i :: rest =>
      cteOnlyReadsColsItem cname cols tracked depth i &&
      cteOnlyReadsColsItemList cname cols tracked depth rest

private def cteOnlyReadsColsFrom (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : From → Bool
  | .item i => cteOnlyReadsColsItem cname cols tracked depth i
  | .leftJoin is on =>
      cteOnlyReadsColsItemList cname cols tracked depth is &&
      cteOnlyReadsColsExpr cname cols tracked (depth + 1) on

private def cteOnlyReadsColsFromList (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : List From → Bool
  | [] => true
  | f :: rest =>
      cteOnlyReadsColsFrom cname cols tracked depth f &&
      cteOnlyReadsColsFromList cname cols tracked depth rest

private def cteOnlyReadsColsSelect (cname : String) (cols : List String)
    (tracked : List (Nat × Nat)) (depth : Nat) : Select → Bool
  | .mk _ items froms filter grp _ _ _ =>
      let tr' := tracked ++ cteFromsTracked cname depth 0 froms
      cteOnlyReadsColsExprStrList cname cols tr' (depth + 1) items &&
      cteOnlyReadsColsFromList cname cols tr' depth froms &&
      cteOnlyReadsColsList cname cols tr' (depth + 1) filter &&
      (match grp with | none => true | some ks => cteOnlyReadsColsList cname cols tr' (depth + 1) ks)
  | .unionAll _ a b =>
      cteOnlyReadsColsSelect cname cols tracked depth a &&
      cteOnlyReadsColsSelect cname cols tracked depth b
end

private def cteOnlyReadsColsTail (cname : String) (cols : List String) : List CteDef → Query → Bool
  | [], main => cteOnlyReadsColsSelect cname cols [] 0 main
  | c :: rest, main =>
      cteOnlyReadsColsSelect cname cols [] 0 c.body &&
      (if c.name == cname then true else cteOnlyReadsColsTail cname cols rest main)

private theorem cteForall2_flatMap {α₁ β₁ α₂ β₂ : Type} {R₁ : α₁ → α₂ → Prop} {R₂ : β₁ → β₂ → Prop}
    {xs : List α₁} {ys : List α₂} {f : α₁ → List β₁} {g : α₂ → List β₂}
    (hxy : Forall2 R₁ xs ys) (hfg : ∀ x y, R₁ x y → Forall2 R₂ (f x) (g y)) :
    Forall2 R₂ (xs.flatMap f) (ys.flatMap g) := by
  induction hxy with
  | nil => exact .nil
  | cons hr _ ih =>
    simp only [List.flatMap_cons]
    exact Forall2.append (hfg _ _ hr) ih

private theorem cteForall2_map {α₁ β₁ α₂ β₂ : Type} {R₁ : α₁ → α₂ → Prop} {R₂ : β₁ → β₂ → Prop}
    {xs : List α₁} {ys : List α₂} {f : α₁ → β₁} {g : α₂ → β₂}
    (hxy : Forall2 R₁ xs ys) (hfg : ∀ x y, R₁ x y → R₂ (f x) (g y)) :
    Forall2 R₂ (xs.map f) (ys.map g) := by
  induction hxy with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (hfg _ _ hr) ih

private theorem cteForall2_headD {β γ : Type} {R : β → γ → Prop} {xs : List β} {ys : List γ}
    {d₁ : β} {d₂ : γ} (h : Forall2 R xs ys) (hd : R d₁ d₂) : R (xs.headD d₁) (ys.headD d₂) := by
  cases h with
  | nil => exact hd
  | cons hr _ => exact hr

private theorem cteMem_zipIdx_filterMap (cname : String) (lvl : Nat) :
    ∀ (is : List Item) (pos idx : Nat) (n : String),
      is[idx]? = some (.table n) → n = cname →
      (lvl, pos + idx) ∈ (is.zipIdx pos).filterMap fun (it, p) =>
        match it with | .table m => if m == cname then some (lvl, p) else none | _ => none
  | [], _, _, _, h, _ => by simp at h
  | it :: rest, pos, 0, n, h, hn => by
    simp at h; subst h; subst hn
    simp [List.zipIdx_cons]
  | it :: rest, pos, idx + 1, n, h, hn => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.zipIdx_cons, List.filterMap_cons]
    have ih := cteMem_zipIdx_filterMap cname lvl rest (pos + 1) idx n h hn
    have heq : pos + 1 + idx = pos + (idx + 1) := by omega
    rw [heq] at ih
    split
    · exact ih
    · exact List.mem_cons_of_mem _ ih

section AgreeColsSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem cteEvalExpr_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (e : Expr),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsExpr cname cols tracked S₁.length e = true →
      evalExpr db₁ S₁ grp₁ e = evalExpr db₂ S₂ grp₂ e
  | tracked, S₁, S₂, _, _, .col l p c, hS, _, _, h => by
    simp only [cteOnlyReadsColsExpr] at h
    exact cteLookupCol_agree hS l p c fun htr => by
      have hc : tracked.contains (l, p) = true := by simpa using htr
      rw [hc] at h; simpa using h
  | _, _, _, _, _, .lit _, _, _, _, _ => rfl
  | _, _, _, grp₁, grp₂, .countStar, _, _, hgrp, _ => by
    simp only [evalExpr, hgrp.length]
  | tr, S₁, S₂, grp₁, grp₂, .cmp _ a b, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ b hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .arith _ a b, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ b hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .and a b, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ b hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .or a b, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ b hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .not a, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .isNull a, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .isNotNull a, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .caseWhen arms d, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalArms_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ arms hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ d hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .size a, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .abs a, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .strPred _ a b, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExpr, Bool.and_eq_true] at h
    simp only [evalExpr,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ a hS hne hgrp h.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ b hS hne hgrp h.2]
  | tr, S₁, S₂, grp₁, grp₂, .fn _ xs, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ xs hS hne hgrp h]
  | tr, S₁, S₂, grp₁, grp₂, .agg fn a, hS, hne, hgrp, h => by
    simp only [evalExpr]
    cases hgrp with
    | nil => rfl
    | cons h1 hrest =>
      have hSne : S₁ ≠ [] := hne (by simp)
      congr 1
      exact Forall2.map_eq (fun lv₁ lv₂ hlv => by
        have hlen := cteLength_dropLast_append S₁ lv₁ hSne
        exact cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr
          (S₁.dropLast ++ [lv₁]) (S₂.dropLast ++ [lv₂]) [] [] a
          (cteStackAgree_dropLast_append tr cols hS hSne hlv)
          (fun hc => absurd rfl hc) .nil (hlen ▸ h)) (.cons h1 hrest)
  | tr, S₁, S₂, _, _, .exists q, hS, _, _, h => by
    simp only [evalExpr,
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ q hS h]
  | tr, S₁, S₂, _, _, .sub q, hS, _, _, h => by
    simp only [evalExpr,
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ q hS h]
  | tr, S₁, S₂, grp₁, grp₂, .array xs, hS, hne, hgrp, h => by
    simp only [evalExpr,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ xs hS hne hgrp h]

private theorem cteEvalValues_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (xs : List Expr),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsList cname cols tracked S₁.length xs = true →
      evalValues db₁ S₁ grp₁ xs = evalValues db₂ S₂ grp₂ xs
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, e :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsList, Bool.and_eq_true] at h
    simp only [evalValues,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ e hS hne hgrp h.1,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

private theorem cteEvalValueLists_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (xss : List (List Expr)),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsListList cname cols tracked S₁.length xss = true →
      evalValueLists db₁ S₁ grp₁ xss = evalValueLists db₂ S₂ grp₂ xss
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, xs :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsListList, Bool.and_eq_true] at h
    simp only [evalValueLists,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ xs hS hne hgrp h.1,
      cteEvalValueLists_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

private theorem cteEvalNamedExprs_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (xs : List (String × Expr)),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsStrExprList cname cols tracked S₁.length xs = true →
      evalNamedExprs db₁ S₁ grp₁ xs = evalNamedExprs db₂ S₂ grp₂ xs
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, (n, e) :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsStrExprList, Bool.and_eq_true] at h
    simp only [evalNamedExprs,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ e hS hne hgrp h.1,
      cteEvalNamedExprs_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

private theorem cteEvalKeyFilters_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (xs : List (Nat × Expr)),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsNatExprList cname cols tracked S₁.length xs = true →
      evalKeyFilters db₁ S₁ grp₁ xs = evalKeyFilters db₂ S₂ grp₂ xs
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, (idx, e) :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsNatExprList, Bool.and_eq_true] at h
    simp only [evalKeyFilters,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ e hS hne hgrp h.1,
      cteEvalKeyFilters_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

private theorem cteEvalArms_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (arms : List (Expr × Expr)),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsPairs cname cols tracked S₁.length arms = true →
      evalArms db₁ S₁ grp₁ arms = evalArms db₂ S₂ grp₂ arms
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, (c, v) :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsPairs, Bool.and_eq_true] at h
    simp only [evalArms,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ c hS hne hgrp h.1.1,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ v hS hne hgrp h.1.2,
      cteEvalArms_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

private theorem cteEvalItems_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) (items : List (Expr × String)),
      cteStackAgree tracked cols S₁ S₂ →
      (grp₁ ≠ [] → S₁ ≠ []) →
      Forall2 (cteLevelAgree (S₁.length - 1) tracked cols) grp₁ grp₂ →
      cteOnlyReadsColsExprStrList cname cols tracked S₁.length items = true →
      evalItems db₁ S₁ grp₁ items = evalItems db₂ S₂ grp₂ items
  | _, _, _, _, _, [], _, _, _, _ => rfl
  | tr, S₁, S₂, grp₁, grp₂, (e, n) :: rest, hS, hne, hgrp, h => by
    simp only [cteOnlyReadsColsExprStrList, Bool.and_eq_true] at h
    simp only [evalItems,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ e hS hne hgrp h.1,
      cteEvalItems_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ grp₁ grp₂ rest hS hne hgrp h.2]

private theorem cteEvalKeys_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (ks : List Expr),
      cteStackAgree tracked cols S₁ S₂ →
      cteOnlyReadsColsList cname cols tracked S₁.length ks = true →
      evalKeys db₁ S₁ ks = evalKeys db₂ S₂ ks
  | _, _, _, [], _, _ => rfl
  | tr, S₁, S₂, e :: rest, hS, h => by
    simp only [cteOnlyReadsColsList, Bool.and_eq_true] at h
    simp only [evalKeys,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ [] [] e hS (fun hc => absurd rfl hc) .nil h.1,
      cteEvalKeys_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ rest hS h.2]

private theorem cteHoldsAll_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (fs : List Expr),
      cteStackAgree tracked cols S₁ S₂ →
      cteOnlyReadsColsList cname cols tracked S₁.length fs = true →
      holdsAll db₁ S₁ fs = holdsAll db₂ S₂ fs
  | _, _, _, [], _, _ => rfl
  | tr, S₁, S₂, e :: rest, hS, h => by
    simp only [cteOnlyReadsColsList, Bool.and_eq_true] at h
    simp only [holdsAll,
      cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ [] [] e hS (fun hc => absurd rfl hc) .nil h.1,
      cteHoldsAll_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ rest hS h.2]

private theorem cteEvalItem_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (lv₁ lv₂ : Level α) (i : Item),
      cteStackAgree tracked cols S₁ S₂ →
      cteLevelAgree S₁.length tracked cols lv₁ lv₂ →
      cteOnlyReadsColsItem cname cols tracked S₁.length i = true →
      (match i with | .table n => n = cname → (S₁.length, lv₁.length) ∈ tracked | _ => True) →
      Forall2 (fun r₁ r₂ => if (S₁.length, lv₁.length) ∈ tracked then cteRowsAgreeOn cols r₁ r₂ else r₁ = r₂)
        (evalItem db₁ S₁ lv₁ i) (evalItem db₂ S₂ lv₂ i)
  | tr, S₁, _, lv₁, _, .table n, _, _, _, htr => by
    simp only [evalItem]
    by_cases hnc : n = cname
    · subst hnc
      have hmem := htr rfl
      simp only [hmem, ↓reduceIte]
      exact hbind
    · rw [hother n hnc]
      exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, _, _, .derived q, hS, _, h, _ => by
    simp only [evalItem]
    rw [cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ q hS h]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, lv₁, lv₂, .lateral q, hS, hlv, h, _ => by
    simp only [evalItem]
    have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
    rw [cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) q
      (cteStackAgree_append tr cols hS hlv) (hlen ▸ h)]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, lv₁, lv₂, .unnest e, hS, hlv, h, _ => by
    simp only [evalItem]
    have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
    rw [cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) [] [] e
      (cteStackAgree_append tr cols hS hlv) (fun hc => absurd rfl hc) .nil (hlen ▸ h)]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, lv₁, lv₂, .recTrail et near far eid tt tk tc minD sk sc prior kf, hS, hlv, h, _ => by
    simp only [cteOnlyReadsColsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨⟨⟨het, htt⟩, hsk⟩, hsc⟩, hpi⟩, hkf⟩
    have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
    have hS' := cteStackAgree_append tr cols hS hlv
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr _ _ [] [] sk hS' (fun hc => absurd rfl hc) .nil (hlen ▸ hsk),
      cteEvalNamedExprs_agreeCols cname cols db₁ db₂ hother hbind tr _ _ [] [] sc hS' (fun hc => absurd rfl hc) .nil (hlen ▸ hsc),
      cteEvalValueLists_agreeCols cname cols db₁ db₂ hother hbind tr _ _ [] [] prior hS' (fun hc => absurd rfl hc) .nil (hlen ▸ hpi),
      cteEvalKeyFilters_agreeCols cname cols db₁ db₂ hother hbind tr _ _ [] [] kf hS' (fun hc => absurd rfl hc) .nil (hlen ▸ hkf)]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, _, _, .magicRecTrail seed et near far eid tt tk tc minD kf, hS, _, h, _ => by
    simp only [cteOnlyReadsColsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨⟨het, htt⟩, hs⟩, hkf⟩
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ seed hS hs,
      cteEvalKeyFilters_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ [] [] kf hS (fun hc => absurd rfl hc) .nil hkf]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, lv₁, lv₂, .reach et near far tt tk sk, hS, hlv, h, _ => by
    simp only [cteOnlyReadsColsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) [] [] sk
        (cteStackAgree_append tr cols hS hlv) (fun hc => absurd rfl hc) .nil (hlen ▸ hsk)]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | tr, S₁, S₂, lv₁, lv₂, .minDepthReach et near far tt tk sk, hS, hlv, h, _ => by
    simp only [cteOnlyReadsColsItem, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨⟨het, htt⟩, hsk⟩
    have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
    simp only [evalItem, hother et het, hother tt htt,
      cteEvalValues_agreeCols cname cols db₁ db₂ hother hbind tr (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) [] [] sk
        (cteStackAgree_append tr cols hS hlv) (fun hc => absurd rfl hc) .nil (hlen ▸ hsk)]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl
  | _, _, _, _, _, .windowAgg tbl _ _ _, _, _, h, _ => by
    simp only [cteOnlyReadsColsItem, bne_iff_ne] at h
    simp only [evalItem, hother tbl h]
    exact Forall2.refl_of_mem _ fun r _ => by split <;> first | exact fun _ _ => rfl | rfl

private theorem cteCrossItems_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (is : List Item) (pos : Nat)
      (acc₁ acc₂ : List (Level α)),
      cteStackAgree tracked cols S₁ S₂ →
      Forall2 (cteLevelAgree S₁.length tracked cols) acc₁ acc₂ →
      (∀ lv ∈ acc₁, lv.length = pos) →
      (∀ idx n, is[idx]? = some (.table n) → n = cname → (S₁.length, pos + idx) ∈ tracked) →
      cteOnlyReadsColsItemList cname cols tracked S₁.length is = true →
      Forall2 (cteLevelAgree S₁.length tracked cols) (crossItems db₁ S₁ is acc₁) (crossItems db₂ S₂ is acc₂)
  | _, _, _, [], _, _, _, _, hacc, _, _, _ => hacc
  | tr, S₁, S₂, i :: rest, pos, acc₁, acc₂, hS, hacc, hlen, htr, h => by
    simp only [cteOnlyReadsColsItemList, Bool.and_eq_true] at h
    simp only [crossItems]
    have hacc' : Forall2 (cteLevelAgree S₁.length tr cols)
        (acc₁.flatMap fun lv => (evalItem db₁ S₁ lv i).map fun row => lv ++ [row])
        (acc₂.flatMap fun lv => (evalItem db₂ S₂ lv i).map fun row => lv ++ [row]) := by
      -- Prove by induction on hacc
      have haux : ∀ {xs ys : List (Level α)},
          Forall2 (cteLevelAgree S₁.length tr cols) xs ys →
          (∀ lv ∈ xs, lv.length = pos) →
          Forall2 (cteLevelAgree S₁.length tr cols)
            (xs.flatMap fun lv => (evalItem db₁ S₁ lv i).map fun row => lv ++ [row])
            (ys.flatMap fun lv => (evalItem db₂ S₂ lv i).map fun row => lv ++ [row]) := by
        intro xs ys hxy hxs
        induction hxy with
        | nil => exact .nil
        | @cons lv₁ lv₂ _ _ hlv _ ih =>
          simp only [List.flatMap_cons]
          have hlvLen : lv₁.length = pos := hxs lv₁ (List.mem_cons_self ..)
          have hitem := cteEvalItem_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ lv₁ lv₂ i hS hlv h.1
            (by
              cases i with
              | table n => intro hn; rw [hlvLen]; exact htr 0 n rfl hn
              | _ => trivial)
          exact Forall2.append
            (cteForall2_map hitem fun r₁ r₂ hr => cteLevelAgree_append_row S₁.length tr cols hlv hr)
            (ih fun a ha => hxs a (List.mem_cons_of_mem lv₁ ha))
      exact haux hacc hlen
    apply cteCrossItems_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ rest (pos + 1) _ _ hS hacc'
    · intro lv hlv
      obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hlv
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
      simp [hlen a ha]
    · intro idx n hidx hn
      have heq : pos + 1 + idx = pos + (idx + 1) := by omega
      rw [heq]; exact htr (idx + 1) n hidx hn
    · exact h.2

private theorem cteEvalFroms_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (fs : List From) (pos : Nat)
      (acc₁ acc₂ : List (Level α)),
      cteStackAgree tracked cols S₁ S₂ →
      Forall2 (cteLevelAgree S₁.length tracked cols) acc₁ acc₂ →
      (∀ lv ∈ acc₁, lv.length = pos) →
      (∀ p ∈ cteFromsTracked cname S₁.length pos fs, p ∈ tracked) →
      cteOnlyReadsColsFromList cname cols tracked S₁.length fs = true →
      Forall2 (cteLevelAgree S₁.length tracked cols) (evalFroms db₁ S₁ fs acc₁) (evalFroms db₂ S₂ fs acc₂)
  | _, _, _, [], _, _, _, _, hacc, _, _, _ => hacc
  | tr, S₁, S₂, .item i :: rest, pos, acc₁, acc₂, hS, hacc, hlen, htr, h => by
    simp only [cteOnlyReadsColsFromList, cteOnlyReadsColsFrom, Bool.and_eq_true] at h
    simp only [evalFroms]
    have hacc' : Forall2 (cteLevelAgree S₁.length tr cols)
        (acc₁.flatMap fun lv => (evalItem db₁ S₁ lv i).map fun row => lv ++ [row])
        (acc₂.flatMap fun lv => (evalItem db₂ S₂ lv i).map fun row => lv ++ [row]) := by
      have haux : ∀ {xs ys : List (Level α)},
          Forall2 (cteLevelAgree S₁.length tr cols) xs ys →
          (∀ lv ∈ xs, lv.length = pos) →
          Forall2 (cteLevelAgree S₁.length tr cols)
            (xs.flatMap fun lv => (evalItem db₁ S₁ lv i).map fun row => lv ++ [row])
            (ys.flatMap fun lv => (evalItem db₂ S₂ lv i).map fun row => lv ++ [row]) := by
        intro xs ys hxy hxs
        induction hxy with
        | nil => exact .nil
        | @cons lv₁ lv₂ _ _ hlv _ ih =>
          simp only [List.flatMap_cons]
          have hlvLen : lv₁.length = pos := hxs lv₁ (List.mem_cons_self ..)
          have hitem := cteEvalItem_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ lv₁ lv₂ i hS hlv h.1
            (by
              cases i with
              | table n =>
                intro hn; rw [hlvLen]; subst hn
                exact htr _ (by simp [cteFromsTracked])
              | _ => trivial)
          exact Forall2.append
            (cteForall2_map hitem fun r₁ r₂ hr => cteLevelAgree_append_row S₁.length tr cols hlv hr)
            (ih fun a ha => hxs a (List.mem_cons_of_mem lv₁ ha))
      exact haux hacc hlen
    apply cteEvalFroms_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ rest (pos + 1) _ _ hS hacc'
    · intro lv hlv
      obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hlv
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
      simp [hlen a ha]
    · intro p hp
      apply htr p
      cases i <;> simp [cteFromsTracked, hp]
    · exact h.2
  | tr, S₁, S₂, .leftJoin is on :: rest, pos, acc₁, acc₂, hS, hacc, hlen, htr, h => by
    simp only [cteOnlyReadsColsFromList, cteOnlyReadsColsFrom, Bool.and_eq_true] at h
    rcases h with ⟨⟨his, hon⟩, hrest⟩
    simp only [evalFroms]
    have hacc' : Forall2 (cteLevelAgree S₁.length tr cols)
        (acc₁.flatMap fun lv =>
          let ms := (crossItems db₁ S₁ is [lv]).filter fun lv' => isTrue (evalExpr db₁ (S₁ ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms)
        (acc₂.flatMap fun lv =>
          let ms := (crossItems db₂ S₂ is [lv]).filter fun lv' => isTrue (evalExpr db₂ (S₂ ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      have haux : ∀ {xs ys : List (Level α)},
          Forall2 (cteLevelAgree S₁.length tr cols) xs ys →
          (∀ lv ∈ xs, lv.length = pos) →
          Forall2 (cteLevelAgree S₁.length tr cols)
            (xs.flatMap fun lv =>
              let ms := (crossItems db₁ S₁ is [lv]).filter fun lv' => isTrue (evalExpr db₁ (S₁ ++ [lv']) [] on)
              if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms)
            (ys.flatMap fun lv =>
              let ms := (crossItems db₂ S₂ is [lv]).filter fun lv' => isTrue (evalExpr db₂ (S₂ ++ [lv']) [] on)
              if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
        intro xs ys hxy hxs
        induction hxy with
        | nil => exact .nil
        | @cons lv₁ lv₂ _ _ hlv _ ih =>
          simp only [List.flatMap_cons]
          have hlvLen : lv₁.length = pos := hxs lv₁ (List.mem_cons_self ..)
          have hcross := cteCrossItems_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ is pos [lv₁] [lv₂] hS
            (.cons hlv .nil) (fun a ha => by simp at ha; subst ha; exact hlvLen)
            (fun idx n hidx hn => htr _ (by
              simp only [cteFromsTracked, List.mem_append]
              exact Or.inl (cteMem_zipIdx_filterMap cname S₁.length is pos idx n hidx hn)))
            his
          have hms : Forall2 (cteLevelAgree S₁.length tr cols)
              ((crossItems db₁ S₁ is [lv₁]).filter fun lv' => isTrue (evalExpr db₁ (S₁ ++ [lv']) [] on))
              ((crossItems db₂ S₂ is [lv₂]).filter fun lv' => isTrue (evalExpr db₂ (S₂ ++ [lv']) [] on)) :=
            Forall2.filter (fun a b hab => by
              have hSlen : (S₁ ++ [a]).length = S₁.length + 1 := by simp
              exact congrArg isTrue
                (cteEvalExpr_agreeCols cname cols db₁ db₂ hother hbind tr (S₁ ++ [a]) (S₂ ++ [b]) [] [] on
                  (cteStackAgree_append tr cols hS hab) (fun hc => absurd rfl hc) .nil (hSlen ▸ hon))) hcross
          have hstep : Forall2 (cteLevelAgree S₁.length tr cols)
              (let ms := (crossItems db₁ S₁ is [lv₁]).filter fun lv' => isTrue (evalExpr db₁ (S₁ ++ [lv']) [] on)
               if ms.isEmpty then [lv₁ ++ is.map fun _ => nullRow] else ms)
              (let ms := (crossItems db₂ S₂ is [lv₂]).filter fun lv' => isTrue (evalExpr db₂ (S₂ ++ [lv']) [] on)
               if ms.isEmpty then [lv₂ ++ is.map fun _ => nullRow] else ms) := by
            dsimp only
            have hempty : ((crossItems db₁ S₁ is [lv₁]).filter fun lv' => isTrue (evalExpr db₁ (S₁ ++ [lv']) [] on)).isEmpty =
                          ((crossItems db₂ S₂ is [lv₂]).filter fun lv' => isTrue (evalExpr db₂ (S₂ ++ [lv']) [] on)).isEmpty := by
              have hauxE : ∀ {l₁ l₂ : List (Level α)},
                  Forall2 (cteLevelAgree S₁.length tr cols) l₁ l₂ → l₁.isEmpty = l₂.isEmpty := fun h => by
                cases h <;> rfl
              exact hauxE hms
            rw [hempty]
            split
            · have hrep : ∀ l : List Item, l.map (fun _ => (nullRow : Row α)) = List.replicate l.length nullRow := by
                intro l; induction l with
                | nil => rfl
                | cons _ _ ihis => simp [List.replicate_succ, ihis]
              rw [hrep is]
              exact .cons (cteLevelAgree_append_nulls S₁.length tr cols is.length hlv) .nil
            · exact hms
          exact Forall2.append hstep (ih fun a ha => hxs a (List.mem_cons_of_mem lv₁ ha))
      exact haux hacc hlen
    apply cteEvalFroms_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ rest (pos + is.length) _ _ hS hacc'
    · intro lv hlv
      obtain ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hlv
      dsimp only at hmem
      split at hmem
      · simp at hmem; rw [hmem, List.length_append, List.length_map, hlen a ha]
      · obtain ⟨ext, heq, hex⟩ := crossItems_prefix db₁ S₁ is a lv (List.mem_filter.mp hmem).1
        rw [heq, List.length_append, hlen a ha, hex]
    · intro p hp
      exact htr p (by simp [cteFromsTracked, hp])
    · exact hrest

private theorem cteEvalSelect_agreeCols (cname : String) (cols : List String) (db₁ db₂ : Tables α)
    (hother : ∀ t, t ≠ cname → db₁ t = db₂ t)
    (hbind : Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname)) :
    ∀ (tracked : List (Nat × Nat)) (S₁ S₂ : Stack α) (q : Select),
      cteStackAgree tracked cols S₁ S₂ →
      cteOnlyReadsColsSelect cname cols tracked S₁.length q = true →
      evalSelect db₁ S₁ q = evalSelect db₂ S₂ q
  | tr, S₁, S₂, .mk d items froms filter none ord off lim, hS, h => by
    simp only [cteOnlyReadsColsSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
    let tr' := tr ++ cteFromsTracked cname S₁.length 0 froms
    have hS' : cteStackAgree tr' cols S₁ S₂ :=
      cteStackAgree_weaken (fun x hx => List.mem_append.mpr (Or.inl hx)) hS
    have hfroms : Forall2 (cteLevelAgree S₁.length tr' cols) (evalFroms db₁ S₁ froms [[]]) (evalFroms db₂ S₂ froms [[]]) :=
      cteEvalFroms_agreeCols cname cols db₁ db₂ hother hbind tr' S₁ S₂ froms 0 [[]] [[]] hS'
        (.cons (cteLevelAgree_refl S₁.length tr' cols []) .nil)
        (fun lv hlv => by simp at hlv; simp [hlv])
        (fun p hp => List.mem_append.mpr (Or.inr hp))
        hf
    have hkept : Forall2 (cteLevelAgree S₁.length tr' cols)
        ((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter)
        ((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter) :=
      Forall2.filter (fun lv₁ lv₂ hlv => by
        have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
        exact cteHoldsAll_agreeCols cname cols db₁ db₂ hother hbind tr' (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) filter
          (cteStackAgree_append tr' cols hS' hlv) (hlen ▸ hfl)) hfroms
    have hout :
        ((((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter).map fun lv => (lv, [lv])).map
          fun p => evalItems db₁ (S₁ ++ [p.1]) p.2 items) =
        ((((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter).map fun lv => (lv, [lv])).map
          fun p => evalItems db₂ (S₂ ++ [p.1]) p.2 items) := by
      rw [List.map_map, List.map_map]
      exact Forall2.map_eq (fun lv₁ lv₂ hlv => by
        have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
        have hsub : (S₁ ++ [lv₁]).length - 1 = S₁.length := by simp
        have hgr : Forall2 (cteLevelAgree ((S₁ ++ [lv₁]).length - 1) tr' cols) [lv₁] [lv₂] := by
          simpa [hsub] using Forall2.cons hlv .nil
        exact cteEvalItems_agreeCols cname cols db₁ db₂ hother hbind tr' (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) [lv₁] [lv₂] items
          (cteStackAgree_append tr' cols hS' hlv) (fun _ => by simp)
          hgr (hlen ▸ hi)) hkept
    simp only [evalSelect, hout]
  | tr, S₁, S₂, .mk d items froms filter (some []) ord off lim, hS, h => by
    simp only [cteOnlyReadsColsSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
    let tr' := tr ++ cteFromsTracked cname S₁.length 0 froms
    have hS' : cteStackAgree tr' cols S₁ S₂ :=
      cteStackAgree_weaken (fun x hx => List.mem_append.mpr (Or.inl hx)) hS
    have hfroms : Forall2 (cteLevelAgree S₁.length tr' cols) (evalFroms db₁ S₁ froms [[]]) (evalFroms db₂ S₂ froms [[]]) :=
      cteEvalFroms_agreeCols cname cols db₁ db₂ hother hbind tr' S₁ S₂ froms 0 [[]] [[]] hS'
        (.cons (cteLevelAgree_refl S₁.length tr' cols []) .nil)
        (fun lv hlv => by simp at hlv; simp [hlv])
        (fun p hp => List.mem_append.mpr (Or.inr hp))
        hf
    have hkept : Forall2 (cteLevelAgree S₁.length tr' cols)
        ((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter)
        ((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter) :=
      Forall2.filter (fun lv₁ lv₂ hlv => by
        have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
        exact cteHoldsAll_agreeCols cname cols db₁ db₂ hother hbind tr' (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) filter
          (cteStackAgree_append tr' cols hS' hlv) (hlen ▸ hfl)) hfroms
    have hhead := cteForall2_headD hkept (cteLevelAgree_refl S₁.length tr' cols [])
    have hlen : (S₁ ++ [((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter).headD []]).length = S₁.length + 1 := by simp
    have hsub : (S₁ ++ [((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter).headD []]).length - 1 = S₁.length := by simp
    have hkept' : Forall2 (cteLevelAgree ((S₁ ++ [((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter).headD []]).length - 1) tr' cols)
        ((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter)
        ((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter) := by
      simpa [hsub] using hkept
    have hitems := cteEvalItems_agreeCols cname cols db₁ db₂ hother hbind tr'
      (S₁ ++ [((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter).headD []])
      (S₂ ++ [((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter).headD []])
      _ _ items (cteStackAgree_append tr' cols hS' hhead) (fun _ => by simp)
      hkept' (hlen ▸ hi)
    simp only [evalSelect, List.map_cons, List.map_nil, hitems]
  | tr, S₁, S₂, .mk d items froms filter (some (k :: ks')) ord off lim, hS, h => by
    simp only [cteOnlyReadsColsSelect, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hi, hf⟩, hfl⟩, hg⟩
    let tr' := tr ++ cteFromsTracked cname S₁.length 0 froms
    have hS' : cteStackAgree tr' cols S₁ S₂ :=
      cteStackAgree_weaken (fun x hx => List.mem_append.mpr (Or.inl hx)) hS
    have hfroms : Forall2 (cteLevelAgree S₁.length tr' cols) (evalFroms db₁ S₁ froms [[]]) (evalFroms db₂ S₂ froms [[]]) :=
      cteEvalFroms_agreeCols cname cols db₁ db₂ hother hbind tr' S₁ S₂ froms 0 [[]] [[]] hS'
        (.cons (cteLevelAgree_refl S₁.length tr' cols []) .nil)
        (fun lv hlv => by simp at hlv; simp [hlv])
        (fun p hp => List.mem_append.mpr (Or.inr hp))
        hf
    have hkept : Forall2 (cteLevelAgree S₁.length tr' cols)
        ((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter)
        ((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter) :=
      Forall2.filter (fun lv₁ lv₂ hlv => by
        have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
        exact cteHoldsAll_agreeCols cname cols db₁ db₂ hother hbind tr' (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) filter
          (cteStackAgree_append tr' cols hS' hlv) (hlen ▸ hfl)) hfroms
    have hgrps := Forall2.groupBy_eq hkept fun lv₁ lv₂ hlv => by
      have hlen : (S₁ ++ [lv₁]).length = S₁.length + 1 := by simp
      exact cteEvalKeys_agreeCols cname cols db₁ db₂ hother hbind tr' (S₁ ++ [lv₁]) (S₂ ++ [lv₂]) (k :: ks')
        (cteStackAgree_append tr' cols hS' hlv) (hlen ▸ hg)
    have hout :
        (((groupBy (fun lv => evalKeys db₁ (S₁ ++ [lv]) (k :: ks'))
            ((evalFroms db₁ S₁ froms [[]]).filter fun lv => holdsAll db₁ (S₁ ++ [lv]) filter)).map
            fun g => (g.headD [], g)).map fun p => evalItems db₁ (S₁ ++ [p.1]) p.2 items) =
        (((groupBy (fun lv => evalKeys db₂ (S₂ ++ [lv]) (k :: ks'))
            ((evalFroms db₂ S₂ froms [[]]).filter fun lv => holdsAll db₂ (S₂ ++ [lv]) filter)).map
            fun g => (g.headD [], g)).map fun p => evalItems db₂ (S₂ ++ [p.1]) p.2 items) := by
      rw [List.map_map, List.map_map]
      exact Forall2.map_eq (fun g₁ g₂ hgRel => by
        have hhead := cteForall2_headD hgRel (cteLevelAgree_refl S₁.length tr' cols [])
        have hlen : (S₁ ++ [g₁.headD []]).length = S₁.length + 1 := by simp
        have hsub : (S₁ ++ [g₁.headD []]).length - 1 = S₁.length := by simp
        have hgRel' : Forall2 (cteLevelAgree ((S₁ ++ [g₁.headD []]).length - 1) tr' cols) g₁ g₂ := by
          simpa [hsub] using hgRel
        exact cteEvalItems_agreeCols cname cols db₁ db₂ hother hbind tr'
          (S₁ ++ [g₁.headD []]) (S₂ ++ [g₂.headD []]) g₁ g₂ items
          (cteStackAgree_append tr' cols hS' hhead) (fun _ => by simp)
          hgRel' (hlen ▸ hi)) hgrps
    simp only [evalSelect, hout]
  | tr, S₁, S₂, .unionAll names a b, hS, h => by
    simp only [cteOnlyReadsColsSelect, Bool.and_eq_true] at h
    simp only [evalSelect,
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ a hS h.1,
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind tr S₁ S₂ b hS h.2]
end

private theorem cteEvalCtePlan_agreeCols (cname : String) (cols : List String) :
    ∀ (rest : List CteDef) (main : Query) (db₁ db₂ : Tables α),
      (∀ t, t ≠ cname → db₁ t = db₂ t) →
      Forall2 (cteRowsAgreeOn cols) (db₁ cname) (db₂ cname) →
      cteOnlyReadsColsTail cname cols rest main = true →
      evalCtePlan db₁ ⟨rest, main⟩ = evalCtePlan db₂ ⟨rest, main⟩
  | [], main, db₁, db₂, hother, hbind, h => by
    simp only [cteOnlyReadsColsTail] at h
    simp only [evalCtePlan, evalCteDefs]
    exact cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind [] [] [] main
      (cteStackAgree_refl [] cols []) h
  | c :: rest, main, db₁, db₂, hother, hbind, h => by
    simp only [cteOnlyReadsColsTail, Bool.and_eq_true] at h
    rcases h with ⟨hc, hrest⟩
    have hcBody : evalQuery db₁ c.body = evalQuery db₂ c.body :=
      cteEvalSelect_agreeCols cname cols db₁ db₂ hother hbind [] [] [] c.body
        (cteStackAgree_refl [] cols []) hc
    simp only [evalCtePlan, evalCteDefs]
    rw [hcBody]
    by_cases hsh : c.name == cname
    · have hcEq : c.name = cname := by simpa using hsh
      have hdbEq : cteBindTable db₁ c.name ((evalQuery db₂ c.body).map lookupCell) =
                   cteBindTable db₂ c.name ((evalQuery db₂ c.body).map lookupCell) := by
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
      exact cteEvalCtePlan_agreeCols cname cols rest main
        (cteBindTable db₁ c.name ((evalQuery db₂ c.body).map lookupCell))
        (cteBindTable db₂ c.name ((evalQuery db₂ c.body).map lookupCell))
        (fun t ht => by simp only [cteBindTable]; split; rfl; exact hother t ht)
        (by
          simp only [cteBindTable]
          have hcb : (cname == c.name) = false := by simp [hcNe.symm]
          rw [hcb]; exact hbind)
        hrest

end AgreeColsSound

/-! #### Collecting used columns and pruning CTE projections -/

private def cteDedup : List String → List String
  | [] => []
  | s :: rest => let r := cteDedup rest; if r.contains s then r else s :: r

mutual
private def cteCollectUsedColsExpr (tracked : List (Nat × Nat)) : Expr → List String
  | .col l p c => if tracked.contains (l, p) then [c] else []
  | .lit _ | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteCollectUsedColsExpr tracked a ++ cteCollectUsedColsExpr tracked b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteCollectUsedColsExpr tracked a
  | .caseWhen arms d => cteCollectUsedColsPairs tracked arms ++ cteCollectUsedColsExpr tracked d
  | .fn _ xs | .array xs => cteCollectUsedColsList tracked xs
  | .exists q | .sub q => cteCollectUsedColsSelect tracked 0 q

private def cteCollectUsedColsList (tracked : List (Nat × Nat)) : List Expr → List String
  | [] => []
  | e :: rest => cteCollectUsedColsExpr tracked e ++ cteCollectUsedColsList tracked rest

private def cteCollectUsedColsPairs (tracked : List (Nat × Nat)) : List (Expr × Expr) → List String
  | [] => []
  | (c, v) :: rest =>
      cteCollectUsedColsExpr tracked c ++ cteCollectUsedColsExpr tracked v ++
      cteCollectUsedColsPairs tracked rest

private def cteCollectUsedColsStrExprList (tracked : List (Nat × Nat)) : List (String × Expr) → List String
  | [] => []
  | (_, e) :: rest => cteCollectUsedColsExpr tracked e ++ cteCollectUsedColsStrExprList tracked rest

private def cteCollectUsedColsNatExprList (tracked : List (Nat × Nat)) : List (Nat × Expr) → List String
  | [] => []
  | (_, e) :: rest => cteCollectUsedColsExpr tracked e ++ cteCollectUsedColsNatExprList tracked rest

private def cteCollectUsedColsListList (tracked : List (Nat × Nat)) : List (List Expr) → List String
  | [] => []
  | xs :: rest => cteCollectUsedColsList tracked xs ++ cteCollectUsedColsListList tracked rest

private def cteCollectUsedColsExprStrList (tracked : List (Nat × Nat)) : List (Expr × String) → List String
  | [] => []
  | (e, _) :: rest => cteCollectUsedColsExpr tracked e ++ cteCollectUsedColsExprStrList tracked rest

private def cteCollectUsedColsItem (tracked : List (Nat × Nat)) (depth : Nat) : Item → List String
  | .table _ | .windowAgg .. => []
  | .derived q => cteCollectUsedColsSelect tracked depth q
  | .lateral q => cteCollectUsedColsSelect tracked (depth + 1) q
  | .unnest e => cteCollectUsedColsExpr tracked e
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
      cteCollectUsedColsList tracked sk ++ cteCollectUsedColsStrExprList tracked sc ++
      cteCollectUsedColsListList tracked prior ++ cteCollectUsedColsNatExprList tracked kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
      cteCollectUsedColsSelect tracked depth seed ++ cteCollectUsedColsNatExprList tracked kf
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => cteCollectUsedColsList tracked sk

private def cteCollectUsedColsItemList (tracked : List (Nat × Nat)) (depth : Nat) : List Item → List String
  | [] => []
  | i :: rest => cteCollectUsedColsItem tracked depth i ++ cteCollectUsedColsItemList tracked depth rest

private def cteCollectUsedColsFrom (tracked : List (Nat × Nat)) (depth : Nat) : From → List String
  | .item i => cteCollectUsedColsItem tracked depth i
  | .leftJoin is on => cteCollectUsedColsItemList tracked depth is ++ cteCollectUsedColsExpr tracked on

private def cteCollectUsedColsFromList (tracked : List (Nat × Nat)) (depth : Nat) : List From → List String
  | [] => []
  | f :: rest => cteCollectUsedColsFrom tracked depth f ++ cteCollectUsedColsFromList tracked depth rest

private def cteCollectUsedColsSelect (tracked : List (Nat × Nat)) (depth : Nat) : Select → List String
  | .mk _ items froms filter grp _ _ _ =>
      cteCollectUsedColsExprStrList tracked items ++
      cteCollectUsedColsFromList tracked depth froms ++
      cteCollectUsedColsList tracked filter ++
      (match grp with | none => [] | some ks => cteCollectUsedColsList tracked ks)
  | .unionAll _ a b =>
      cteCollectUsedColsSelect tracked depth a ++ cteCollectUsedColsSelect tracked depth b
end

mutual
private def cteCollectCteColsExpr (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    Expr → List String
  | .col l p c => if tracked.contains (l, p) then [c] else []
  | .lit _ | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteCollectCteColsExpr cname tracked depth a ++ cteCollectCteColsExpr cname tracked depth b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      cteCollectCteColsExpr cname tracked depth a
  | .caseWhen arms d =>
      cteCollectCteColsPairs cname tracked depth arms ++ cteCollectCteColsExpr cname tracked depth d
  | .fn _ xs | .array xs => cteCollectCteColsList cname tracked depth xs
  | .exists q | .sub q => cteCollectCteColsSelect cname tracked depth q

private def cteCollectCteColsList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List Expr → List String
  | [] => []
  | e :: rest => cteCollectCteColsExpr cname tracked depth e ++ cteCollectCteColsList cname tracked depth rest

private def cteCollectCteColsPairs (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List (Expr × Expr) → List String
  | [] => []
  | (c, v) :: rest =>
      cteCollectCteColsExpr cname tracked depth c ++ cteCollectCteColsExpr cname tracked depth v ++
      cteCollectCteColsPairs cname tracked depth rest

private def cteCollectCteColsStrExprList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List (String × Expr) → List String
  | [] => []
  | (_, e) :: rest =>
      cteCollectCteColsExpr cname tracked depth e ++ cteCollectCteColsStrExprList cname tracked depth rest

private def cteCollectCteColsNatExprList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List (Nat × Expr) → List String
  | [] => []
  | (_, e) :: rest =>
      cteCollectCteColsExpr cname tracked depth e ++ cteCollectCteColsNatExprList cname tracked depth rest

private def cteCollectCteColsListList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List (List Expr) → List String
  | [] => []
  | xs :: rest =>
      cteCollectCteColsList cname tracked depth xs ++ cteCollectCteColsListList cname tracked depth rest

private def cteCollectCteColsExprStrList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List (Expr × String) → List String
  | [] => []
  | (e, _) :: rest =>
      cteCollectCteColsExpr cname tracked depth e ++ cteCollectCteColsExprStrList cname tracked depth rest

private def cteCollectCteColsItem (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    Item → List String
  | .table _ | .windowAgg .. => []
  | .derived q => cteCollectCteColsSelect cname tracked depth q
  | .lateral q => cteCollectCteColsSelect cname tracked (depth + 1) q
  | .unnest e => cteCollectCteColsExpr cname tracked (depth + 1) e
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
      cteCollectCteColsList cname tracked (depth + 1) sk ++
      cteCollectCteColsStrExprList cname tracked (depth + 1) sc ++
      cteCollectCteColsListList cname tracked (depth + 1) prior ++
      cteCollectCteColsNatExprList cname tracked (depth + 1) kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
      cteCollectCteColsSelect cname tracked depth seed ++
      cteCollectCteColsNatExprList cname tracked depth kf
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk =>
      cteCollectCteColsList cname tracked (depth + 1) sk

private def cteCollectCteColsItemList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List Item → List String
  | [] => []
  | i :: rest =>
      cteCollectCteColsItem cname tracked depth i ++ cteCollectCteColsItemList cname tracked depth rest

private def cteCollectCteColsFrom (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    From → List String
  | .item i => cteCollectCteColsItem cname tracked depth i
  | .leftJoin is on =>
      cteCollectCteColsItemList cname tracked depth is ++
      cteCollectCteColsExpr cname tracked (depth + 1) on

private def cteCollectCteColsFromList (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    List From → List String
  | [] => []
  | f :: rest =>
      cteCollectCteColsFrom cname tracked depth f ++ cteCollectCteColsFromList cname tracked depth rest

private def cteCollectCteColsSelect (cname : String) (tracked : List (Nat × Nat)) (depth : Nat) :
    Select → List String
  | .mk _ items froms filter grp _ _ _ =>
      let tr' := tracked ++ cteFromsTracked cname depth 0 froms
      cteCollectCteColsExprStrList cname tr' (depth + 1) items ++
      cteCollectCteColsFromList cname tr' depth froms ++
      cteCollectCteColsList cname tr' (depth + 1) filter ++
      (match grp with | none => [] | some ks => cteCollectCteColsList cname tr' (depth + 1) ks)
  | .unionAll _ a b =>
      cteCollectCteColsSelect cname tracked depth a ++ cteCollectCteColsSelect cname tracked depth b
end

private def cteCollectCteColsTail (cname : String) : List CteDef → Query → List String
  | [], main => cteCollectCteColsSelect cname [] 0 main
  | c :: rest, main =>
      cteCollectCteColsSelect cname [] 0 c.body ++
      (if c.name == cname then [] else cteCollectCteColsTail cname rest main)

private theorem cteLookupCell_filter_items {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (cols : List String)
    (items : List (Expr × String)) :
    cteRowsAgreeOn cols
      (lookupCell (evalItems db S grp (items.filter fun p => cols.contains p.2)))
      (lookupCell (evalItems db S grp items)) := by
  intro c hc
  induction items with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨e, nm⟩
    simp only [List.filter_cons]
    by_cases hnm : cols.contains nm
    · simp only [hnm, ↓reduceIte, evalItems, lookupCell, List.find?_cons]
      cases (nm == c)
      · exact ih
      · rfl
    · simp only [hnm, Bool.false_eq_true, ↓reduceIte, evalItems, lookupCell, List.find?_cons]
      have hneq : (nm == c) = false := by
        cases h : (nm == c)
        · rfl
        · exfalso
          have heq : nm = c := by simpa using h
          subst heq; exact hnm (by simpa using hc)
      rw [hneq]; exact ih

private theorem cteWindow_map {β γ : Type} (off : Nat) (lim : Option Nat) (f : β → γ) (xs : List β) :
    window off lim (xs.map f) = (window off lim xs).map f := by
  unfold window
  cases lim with
  | none => simp only [List.map_drop]
  | some n => simp only [List.map_drop, List.map_take]

private theorem ctePruneBody_rows {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (cols : List String) (items : List (Expr × String))
    (froms : List From) (filter : List Expr) (grp : Option (List Expr))
    (off : Nat) (lim : Option Nat) :
    Forall2 (cteRowsAgreeOn cols)
      ((evalQuery db (.mk false (items.filter fun p => cols.contains p.2) froms filter grp [] off lim)).map lookupCell)
      ((evalQuery db (.mk false items froms filter grp [] off lim)).map lookupCell) := by
  cases grp with
  | none =>
    simp only [evalQuery, evalSelect, Bool.false_eq_true, ↓reduceIte, orderRows_nil, cteWindow_map, List.map_map]
    exact Forall2.of_map fun lv _ => cteLookupCell_filter_items db ([] ++ [lv]) [lv] cols items
  | some ks =>
    cases ks with
    | nil =>
      simp only [evalQuery, evalSelect, Bool.false_eq_true, ↓reduceIte, orderRows_nil, cteWindow_map, List.map_map]
      exact Forall2.of_map fun (p : Level α × List (Level α)) _ => cteLookupCell_filter_items db ([] ++ [p.1]) p.2 cols items
    | cons k ks' =>
      simp only [evalQuery, evalSelect, Bool.false_eq_true, ↓reduceIte, orderRows_nil, cteWindow_map, List.map_map]
      exact Forall2.of_map fun g _ => cteLookupCell_filter_items db ([] ++ [g.headD []]) g cols items

private def ctePruneBody (cname : String) (body : Query) (rest : List CteDef) (main : Query) : Query :=
  match body with
  | .mk false items froms filter grp [] off lim =>
      let usedCols := cteDedup (cteCollectCteColsTail cname rest main)
      let items' := items.filter fun p => usedCols.contains p.2
      if items'.length < items.length && cteOnlyReadsColsTail cname usedCols rest main then
        .mk false items' froms filter grp [] off lim
      else
        body
  | _ => body

private def ctePruneColsLoop : List CteDef → Query → List CteDef
  | [], _ => []
  | c :: rest, main =>
      let body' := ctePruneBody c.name c.body rest main
      { name := c.name, body := body' } :: ctePruneColsLoop rest main

/-- Prune unused output columns from referenced CTEs. -/
def ctePruneColumns (p : CtePlan) : CtePlan :=
  ⟨ctePruneColsLoop p.ctes p.main, p.main⟩

theorem ctePruneColumns_outputNames (p : CtePlan) :
    (ctePruneColumns p).outputNames = p.outputNames := rfl

private theorem ctePruneColsLoop_sound {α : Type} [Scalar α] [DecidableEq α] :
    ∀ (ctes : List CteDef) (main : Query) (db : Tables α),
      evalCtePlan db ⟨ctePruneColsLoop ctes main, main⟩ = evalCtePlan db ⟨ctes, main⟩
  | [], _, _ => rfl
  | c :: rest, main, db => by
    simp only [ctePruneColsLoop]
    change evalCtePlan (cteBindTable db c.name ((evalQuery db (ctePruneBody c.name c.body rest main)).map lookupCell))
        ⟨ctePruneColsLoop rest main, main⟩ =
      evalCtePlan (cteBindTable db c.name ((evalQuery db c.body).map lookupCell)) ⟨rest, main⟩
    rw [ctePruneColsLoop_sound rest main _]
    unfold ctePruneBody
    cases hbody : c.body with
    | unionAll _ _ _ => rfl
    | mk dist items froms filter grp ord off lim =>
      cases dist with
      | true => rfl
      | false =>
        cases ord with
        | cons _ _ => rfl
        | nil =>
          dsimp only
          split
          · rename_i hcond
            simp only [Bool.and_eq_true] at hcond
            exact cteEvalCtePlan_agreeCols c.name (cteDedup (cteCollectCteColsTail c.name rest main)) rest main
              (cteBindTable db c.name ((evalQuery db (.mk false (items.filter fun p => (cteDedup (cteCollectCteColsTail c.name rest main)).contains p.2) froms filter grp [] off lim)).map lookupCell))
              (cteBindTable db c.name ((evalQuery db (.mk false items froms filter grp [] off lim)).map lookupCell))
              (fun t ht => by simp [cteBindTable, ht])
              (by simp only [cteBindTable, beq_self_eq_true, ↓reduceIte]; exact ctePruneBody_rows db _ items froms filter grp off lim)
              hcond.2
          · rfl

theorem ctePruneColumns_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (p : CtePlan) :
    evalCtePlan db (ctePruneColumns p) = evalCtePlan db p :=
  ctePruneColsLoop_sound p.ctes p.main db

/-- **`proj.unused-cte`**: Drop unreachable CTE definitions (backward reachability)
and prune unused output columns from referenced CTEs. -/
def pruneUnusedCtes (p : CtePlan) : CtePlan :=
  ctePruneColumns (cteDropUnused p)

theorem pruneUnusedCtes_outputNames (p : CtePlan) :
    (pruneUnusedCtes p).outputNames = p.outputNames := rfl

/-- **Soundness of `proj.unused-cte`**: `pruneUnusedCtes` preserves `evalCtePlan` row-for-row. -/
theorem pruneUnusedCtes_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (p : CtePlan) :
    evalCtePlan db (pruneUnusedCtes p) = evalCtePlan db p := by
  unfold pruneUnusedCtes
  rw [ctePruneColumns_sound, cteDropUnused_sound]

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
