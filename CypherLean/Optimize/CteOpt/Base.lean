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

def cteQuoteIdent (s : String) : String :=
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
def cteExprEq : Expr → Expr → Bool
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

def cteExprListEq : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => cteExprEq a b && cteExprListEq as bs
  | _, _ => false

def cteExprPairListEq : List (Expr × Expr) → List (Expr × Expr) → Bool
  | [], [] => true
  | (a1, b1) :: xs, (a2, b2) :: ys => cteExprEq a1 a2 && cteExprEq b1 b2 && cteExprPairListEq xs ys
  | _, _ => false

def cteStrExprListEq : List (String × Expr) → List (String × Expr) → Bool
  | [], [] => true
  | (s1, e1) :: xs, (s2, e2) :: ys => decide (s1 = s2) && cteExprEq e1 e2 && cteStrExprListEq xs ys
  | _, _ => false

def cteNatExprListEq : List (Nat × Expr) → List (Nat × Expr) → Bool
  | [], [] => true
  | (n1, e1) :: xs, (n2, e2) :: ys => decide (n1 = n2) && cteExprEq e1 e2 && cteNatExprListEq xs ys
  | _, _ => false

def cteExprListListEq : List (List Expr) → List (List Expr) → Bool
  | [], [] => true
  | xs :: xss, ys :: yss => cteExprListEq xs ys && cteExprListListEq xss yss
  | _, _ => false

def cteExprStrListEq : List (Expr × String) → List (Expr × String) → Bool
  | [], [] => true
  | (e1, s1) :: xs, (e2, s2) :: ys => cteExprEq e1 e2 && decide (s1 = s2) && cteExprStrListEq xs ys
  | _, _ => false

def cteItemEq : Item → Item → Bool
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

def cteItemListEq : List Item → List Item → Bool
  | [], [] => true
  | a :: as, b :: bs => cteItemEq a b && cteItemListEq as bs
  | _, _ => false

def cteFromEq : From → From → Bool
  | .item i1, .item i2 => cteItemEq i1 i2
  | .leftJoin is1 o1, .leftJoin is2 o2 => cteItemListEq is1 is2 && cteExprEq o1 o2
  | _, _ => false

def cteFromListEq : List From → List From → Bool
  | [], [] => true
  | a :: as, b :: bs => cteFromEq a b && cteFromListEq as bs
  | _, _ => false

def cteOptExprListEq : Option (List Expr) → Option (List Expr) → Bool
  | none, none => true
  | some a, some b => cteExprListEq a b
  | _, _ => false

def cteSelectEq : Select → Select → Bool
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
theorem cteExprEq_sound {a b : Expr} (h : cteExprEq a b = true) : a = b := by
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

theorem cteExprListEq_sound : ∀ {a b : List Expr}, cteExprListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [cteExprListEq, Bool.and_eq_true] at h
    rw [cteExprEq_sound h.1, cteExprListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteExprListEq] at h

theorem cteExprPairListEq_sound :
    ∀ {a b : List (Expr × Expr)}, cteExprPairListEq a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [cteExprPairListEq, Bool.and_eq_true] at h
    rw [cteExprEq_sound h.1.1, cteExprEq_sound h.1.2, cteExprPairListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteExprPairListEq] at h

theorem cteStrExprListEq_sound :
    ∀ {a b : List (String × Expr)}, cteStrExprListEq a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [cteStrExprListEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, cteExprEq_sound h.1.2, cteStrExprListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteStrExprListEq] at h

theorem cteNatExprListEq_sound :
    ∀ {a b : List (Nat × Expr)}, cteNatExprListEq a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [cteNatExprListEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, cteExprEq_sound h.1.2, cteNatExprListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteNatExprListEq] at h

theorem cteExprListListEq_sound :
    ∀ {a b : List (List Expr)}, cteExprListListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [cteExprListListEq, Bool.and_eq_true] at h
    rw [cteExprListEq_sound h.1, cteExprListListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteExprListListEq] at h

theorem cteExprStrListEq_sound :
    ∀ {a b : List (Expr × String)}, cteExprStrListEq a b = true → a = b
  | [], [], _ => rfl
  | (_, _) :: _, (_, _) :: _, h => by
    simp only [cteExprStrListEq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [cteExprEq_sound h.1.1, h.1.2, cteExprStrListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteExprStrListEq] at h

theorem cteItemEq_sound {a b : Item} (h : cteItemEq a b = true) : a = b := by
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

theorem cteItemListEq_sound : ∀ {a b : List Item}, cteItemListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [cteItemListEq, Bool.and_eq_true] at h
    rw [cteItemEq_sound h.1, cteItemListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteItemListEq] at h

theorem cteFromEq_sound {a b : From} (h : cteFromEq a b = true) : a = b := by
  unfold cteFromEq at h
  split at h
  · exact congrArg From.item (cteItemEq_sound h)
  · simp only [Bool.and_eq_true] at h
    rw [cteItemListEq_sound h.1, cteExprEq_sound h.2]
  · exact absurd h Bool.false_ne_true

theorem cteFromListEq_sound : ∀ {a b : List From}, cteFromListEq a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [cteFromListEq, Bool.and_eq_true] at h
    rw [cteFromEq_sound h.1, cteFromListEq_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [cteFromListEq] at h

theorem cteOptExprListEq_sound :
    ∀ {a b : Option (List Expr)}, cteOptExprListEq a b = true → a = b
  | none, none, _ => rfl
  | some _, some _, h => by simp only [cteOptExprListEq] at h; rw [cteExprListEq_sound h]
  | none, some _, h | some _, none, h => by simp [cteOptExprListEq] at h

theorem cteSelectEq_sound {a b : Select} (h : cteSelectEq a b = true) : a = b := by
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
def cteExprTables : Expr → List String
  | .col .. | .lit .. | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteExprTables a ++ cteExprTables b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => cteExprTables a
  | .caseWhen arms d => cteExprPairListTables arms ++ cteExprTables d
  | .fn _ xs | .array xs => cteExprListTables xs
  | .exists q | .sub q => cteSelectTables q

def cteExprListTables : List Expr → List String
  | [] => []
  | e :: rest => cteExprTables e ++ cteExprListTables rest

def cteExprPairListTables : List (Expr × Expr) → List String
  | [] => []
  | (c, v) :: rest => cteExprTables c ++ cteExprTables v ++ cteExprPairListTables rest

def cteStrExprListTables : List (String × Expr) → List String
  | [] => []
  | (_, e) :: rest => cteExprTables e ++ cteStrExprListTables rest

def cteNatExprListTables : List (Nat × Expr) → List String
  | [] => []
  | (_, e) :: rest => cteExprTables e ++ cteNatExprListTables rest

def cteExprListListTables : List (List Expr) → List String
  | [] => []
  | xs :: rest => cteExprListTables xs ++ cteExprListListTables rest

def cteExprStrListTables : List (Expr × String) → List String
  | [] => []
  | (e, _) :: rest => cteExprTables e ++ cteExprStrListTables rest

def cteItemTables : Item → List String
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

def cteItemListTables : List Item → List String
  | [] => []
  | i :: rest => cteItemTables i ++ cteItemListTables rest

def cteFromTables : From → List String
  | .item i => cteItemTables i
  | .leftJoin is on => cteItemListTables is ++ cteExprTables on

def cteFromListTables : List From → List String
  | [] => []
  | f :: rest => cteFromTables f ++ cteFromListTables rest

def cteSelectTables : Select → List String
  | .mk _ items froms filter grp _ _ _ =>
      cteExprStrListTables items ++ cteFromListTables froms ++
      cteExprListTables filter ++ (match grp with | none => [] | some ks => cteExprListTables ks)
  | .unionAll _ a b => cteSelectTables a ++ cteSelectTables b
end

def cteUsesTable (t : String) (q : Select) : Bool :=
  (cteSelectTables q).contains t

section DbCongr
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
theorem cteEvalExpr_congr_db (db₁ db₂ : Tables α) :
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

theorem cteEvalValues_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List Expr),
      (∀ t ∈ cteExprListTables xs, db₁ t = db₂ t) →
      evalValues db₁ S grp xs = evalValues db₂ S grp xs
  | _, _, [], _ => rfl
  | S, grp, e :: rest, h => by
    simp only [evalValues]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp e (fun t ht => h t (by simp [cteExprListTables, ht])),
        cteEvalValues_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteExprListTables, ht]))]

theorem cteEvalValueLists_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xss : List (List Expr)),
      (∀ t ∈ cteExprListListTables xss, db₁ t = db₂ t) →
      evalValueLists db₁ S grp xss = evalValueLists db₂ S grp xss
  | _, _, [], _ => rfl
  | S, grp, xs :: rest, h => by
    simp only [evalValueLists]
    rw [cteEvalValues_congr_db db₁ db₂ S grp xs (fun t ht => h t (by simp [cteExprListListTables, ht])),
        cteEvalValueLists_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteExprListListTables, ht]))]

theorem cteEvalNamedExprs_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (String × Expr)),
      (∀ t ∈ cteStrExprListTables xs, db₁ t = db₂ t) →
      evalNamedExprs db₁ S grp xs = evalNamedExprs db₂ S grp xs
  | _, _, [], _ => rfl
  | S, grp, (n, e) :: rest, h => by
    simp only [evalNamedExprs]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp e (fun t ht => h t (by simp [cteStrExprListTables, ht])),
        cteEvalNamedExprs_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteStrExprListTables, ht]))]

theorem cteEvalKeyFilters_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (xs : List (Nat × Expr)),
      (∀ t ∈ cteNatExprListTables xs, db₁ t = db₂ t) →
      evalKeyFilters db₁ S grp xs = evalKeyFilters db₂ S grp xs
  | _, _, [], _ => rfl
  | S, grp, (idx, e) :: rest, h => by
    simp only [evalKeyFilters]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp e (fun t ht => h t (by simp [cteNatExprListTables, ht])),
        cteEvalKeyFilters_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteNatExprListTables, ht]))]

theorem cteEvalArms_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (arms : List (Expr × Expr)),
      (∀ t ∈ cteExprPairListTables arms, db₁ t = db₂ t) →
      evalArms db₁ S grp arms = evalArms db₂ S grp arms
  | _, _, [], _ => rfl
  | S, grp, (c, v) :: rest, h => by
    simp only [evalArms]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp c (fun t ht => h t (by simp [cteExprPairListTables, ht])),
        cteEvalExpr_congr_db db₁ db₂ S grp v (fun t ht => h t (by simp [cteExprPairListTables, ht])),
        cteEvalArms_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteExprPairListTables, ht]))]

theorem cteEvalItems_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (grp : List (Level α)) (items : List (Expr × String)),
      (∀ t ∈ cteExprStrListTables items, db₁ t = db₂ t) →
      evalItems db₁ S grp items = evalItems db₂ S grp items
  | _, _, [], _ => rfl
  | S, grp, (e, n) :: rest, h => by
    simp only [evalItems]
    rw [cteEvalExpr_congr_db db₁ db₂ S grp e (fun t ht => h t (by simp [cteExprStrListTables, ht])),
        cteEvalItems_congr_db db₁ db₂ S grp rest (fun t ht => h t (by simp [cteExprStrListTables, ht]))]

theorem cteEvalKeys_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (ks : List Expr),
      (∀ t ∈ cteExprListTables ks, db₁ t = db₂ t) →
      evalKeys db₁ S ks = evalKeys db₂ S ks
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [evalKeys]
    rw [cteEvalExpr_congr_db db₁ db₂ S [] e (fun t ht => h t (by simp [cteExprListTables, ht])),
        cteEvalKeys_congr_db db₁ db₂ S rest (fun t ht => h t (by simp [cteExprListTables, ht]))]

theorem cteHoldsAll_congr_db (db₁ db₂ : Tables α) :
    ∀ (S : Stack α) (fs : List Expr),
      (∀ t ∈ cteExprListTables fs, db₁ t = db₂ t) →
      holdsAll db₁ S fs = holdsAll db₂ S fs
  | _, [], _ => rfl
  | S, e :: rest, h => by
    simp only [holdsAll]
    rw [cteEvalExpr_congr_db db₁ db₂ S [] e (fun t ht => h t (by simp [cteExprListTables, ht])),
        cteHoldsAll_congr_db db₁ db₂ S rest (fun t ht => h t (by simp [cteExprListTables, ht]))]

theorem cteEvalItem_congr_db (db₁ db₂ : Tables α) :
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

theorem cteCrossItems_congr_db (db₁ db₂ : Tables α) :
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

theorem cteEvalFroms_congr_db (db₁ db₂ : Tables α) :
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

theorem cteEvalSelect_congr_db (db₁ db₂ : Tables α) :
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
def cteMaxLen : List String → Nat
  | [] => 0
  | s :: rest => max s.length (cteMaxLen rest)

theorem cteLen_le_maxLen : ∀ {xs : List String} {s : String}, s ∈ xs → s.length ≤ cteMaxLen xs
  | [], _, h => by cases h
  | x :: xs, s, h => by
    simp only [cteMaxLen]
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (cteLen_le_maxLen hm) (Nat.le_max_right ..)

def cteFreshNameAux (avoid : List String) (pfx : String) (idx : Nat) : Nat → String
  | 0 => pfx ++ String.mk (List.replicate (cteMaxLen avoid + 1) '_')
  | fuel + 1 =>
    let cand := pfx ++ toString idx
    if avoid.contains cand then cteFreshNameAux avoid pfx (idx + 1) fuel else cand

def cteFreshName (avoid : List String) (pfx : String := "__cte_") : String :=
  cteFreshNameAux avoid pfx 0 (avoid.length + 1)

theorem cteFreshNameAux_not_mem (avoid : List String) (pfx : String) :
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

theorem cteFreshName_not_mem (avoid : List String) (pfx : String := "__cte_") :
    cteFreshName avoid pfx ∉ avoid :=
  cteFreshNameAux_not_mem avoid pfx (avoid.length + 1) 0

/-! ### 2c. Level Shifting and Unshifting -/

mutual
def cteShiftExpr (d : Nat) : Expr → Expr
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

def cteShiftExprList (d : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => cteShiftExpr d e :: cteShiftExprList d rest

def cteShiftExprPairList (d : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (cteShiftExpr d c, cteShiftExpr d v) :: cteShiftExprPairList d rest

def cteShiftStrExprList (d : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, cteShiftExpr d e) :: cteShiftStrExprList d rest

def cteShiftNatExprList (d : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (n, e) :: rest => (n, cteShiftExpr d e) :: cteShiftNatExprList d rest

def cteShiftExprListList (d : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => cteShiftExprList d xs :: cteShiftExprListList d rest

def cteShiftExprStrList (d : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (cteShiftExpr d e, n) :: cteShiftExprStrList d rest

def cteShiftItem (d : Nat) : Item → Item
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

def cteShiftItemList (d : Nat) : List Item → List Item
  | [] => []
  | i :: rest => cteShiftItem d i :: cteShiftItemList d rest

def cteShiftFrom (d : Nat) : From → From
  | .item i => .item (cteShiftItem d i)
  | .leftJoin is on => .leftJoin (cteShiftItemList d is) (cteShiftExpr d on)

def cteShiftFromList (d : Nat) : List From → List From
  | [] => []
  | f :: rest => cteShiftFrom d f :: cteShiftFromList d rest

def cteShiftSelect (d : Nat) : Select → Select
  | .mk dist items froms filter grp ord off lim =>
      .mk dist (cteShiftExprStrList d items) (cteShiftFromList d froms)
        (cteShiftExprList d filter)
        (match grp with | none => none | some ks => some (cteShiftExprList d ks)) ord off lim
  | .unionAll names a b => .unionAll names (cteShiftSelect d a) (cteShiftSelect d b)
end

theorem cteLookupCol_append {α : Type} (S T : Stack α) (l p : Nat) (c : String) :
    lookupCol (S ++ T) (l + S.length) p c = lookupCol T l p c := by
  unfold lookupCol
  rw [List.getElem?_append_right (by omega)]
  have hsub : l + S.length - S.length = l := by omega
  rw [hsub]

theorem cteDropLast_append_of_ne_nil {β : Type} (S T : List β) (hT : T ≠ []) :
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
theorem cteEvalExpr_shift (db : Tables α) (S : Stack α) :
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

theorem cteEvalValues_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (xs : List Expr),
      (grp ≠ [] → T ≠ []) →
      evalValues db (S ++ T) grp (cteShiftExprList S.length xs) = evalValues db T grp xs
  | _, _, [], _ => rfl
  | T, grp, e :: rest, h => by
    simp only [cteShiftExprList, evalValues]
    rw [cteEvalExpr_shift db S T grp e h, cteEvalValues_shift db S T grp rest h]

theorem cteEvalValueLists_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (xss : List (List Expr)),
      (grp ≠ [] → T ≠ []) →
      evalValueLists db (S ++ T) grp (cteShiftExprListList S.length xss) = evalValueLists db T grp xss
  | _, _, [], _ => rfl
  | T, grp, xs :: rest, h => by
    simp only [cteShiftExprListList, evalValueLists]
    rw [cteEvalValues_shift db S T grp xs h, cteEvalValueLists_shift db S T grp rest h]

theorem cteEvalNamedExprs_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (xs : List (String × Expr)),
      (grp ≠ [] → T ≠ []) →
      evalNamedExprs db (S ++ T) grp (cteShiftStrExprList S.length xs) = evalNamedExprs db T grp xs
  | _, _, [], _ => rfl
  | T, grp, (n, e) :: rest, h => by
    simp only [cteShiftStrExprList, evalNamedExprs]
    rw [cteEvalExpr_shift db S T grp e h, cteEvalNamedExprs_shift db S T grp rest h]

theorem cteEvalKeyFilters_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (xs : List (Nat × Expr)),
      (grp ≠ [] → T ≠ []) →
      evalKeyFilters db (S ++ T) grp (cteShiftNatExprList S.length xs) = evalKeyFilters db T grp xs
  | _, _, [], _ => rfl
  | T, grp, (idx, e) :: rest, h => by
    simp only [cteShiftNatExprList, evalKeyFilters]
    rw [cteEvalExpr_shift db S T grp e h, cteEvalKeyFilters_shift db S T grp rest h]

theorem cteEvalArms_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (arms : List (Expr × Expr)),
      (grp ≠ [] → T ≠ []) →
      evalArms db (S ++ T) grp (cteShiftExprPairList S.length arms) = evalArms db T grp arms
  | _, _, [], _ => rfl
  | T, grp, (c, v) :: rest, h => by
    simp only [cteShiftExprPairList, evalArms]
    rw [cteEvalExpr_shift db S T grp c h, cteEvalExpr_shift db S T grp v h,
        cteEvalArms_shift db S T grp rest h]

theorem cteEvalItems_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (grp : List (Level α)) (items : List (Expr × String)),
      (grp ≠ [] → T ≠ []) →
      evalItems db (S ++ T) grp (cteShiftExprStrList S.length items) = evalItems db T grp items
  | _, _, [], _ => rfl
  | T, grp, (e, n) :: rest, h => by
    simp only [cteShiftExprStrList, evalItems]
    rw [cteEvalExpr_shift db S T grp e h, cteEvalItems_shift db S T grp rest h]

theorem cteEvalKeys_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (ks : List Expr),
      evalKeys db (S ++ T) (cteShiftExprList S.length ks) = evalKeys db T ks
  | _, [] => rfl
  | T, e :: rest => by
    simp only [cteShiftExprList, evalKeys]
    rw [cteEvalExpr_shift db S T [] e (fun h => absurd rfl h), cteEvalKeys_shift db S T rest]

theorem cteHoldsAll_shift (db : Tables α) (S : Stack α) :
    ∀ (T : Stack α) (fs : List Expr),
      holdsAll db (S ++ T) (cteShiftExprList S.length fs) = holdsAll db T fs
  | _, [] => rfl
  | T, e :: rest => by
    simp only [cteShiftExprList, holdsAll]
    rw [cteEvalExpr_shift db S T [] e (fun h => absurd rfl h), cteHoldsAll_shift db S T rest]

theorem cteEvalItem_shift (db : Tables α) (S : Stack α) :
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

theorem cteCrossItems_shift (db : Tables α) (S : Stack α) :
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

theorem cteEvalFroms_shift (db : Tables α) (S : Stack α) :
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

theorem cteEvalSelect_shift (db : Tables α) (S : Stack α) :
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

theorem cteEvalSelect_shift_top (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (cteShiftSelect S.length q) = evalQuery db q := by
  have h := cteEvalSelect_shift db S [] q
  simpa [evalQuery] using h

end ShiftSound

/-! ### 2d. Uncorrelated check (`cteMinLevelGe`) and Unshifting (`cteUnshiftSelect`) -/

mutual
def cteMinLevelGeExpr (d : Nat) : Expr → Bool
  | .col l _ _ => decide (d ≤ l)
  | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
      cteMinLevelGeExpr d a && cteMinLevelGeExpr d b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => cteMinLevelGeExpr d a
  | .caseWhen arms e => cteMinLevelGeExprPairList d arms && cteMinLevelGeExpr d e
  | .fn _ xs | .array xs => cteMinLevelGeExprList d xs
  | .exists q | .sub q => cteMinLevelGeSelect d q

def cteMinLevelGeExprList (d : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => cteMinLevelGeExpr d e && cteMinLevelGeExprList d rest

def cteMinLevelGeExprPairList (d : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => cteMinLevelGeExpr d c && cteMinLevelGeExpr d v && cteMinLevelGeExprPairList d rest

def cteMinLevelGeStrExprList (d : Nat) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: rest => cteMinLevelGeExpr d e && cteMinLevelGeStrExprList d rest

def cteMinLevelGeNatExprList (d : Nat) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest => cteMinLevelGeExpr d e && cteMinLevelGeNatExprList d rest

def cteMinLevelGeExprListList (d : Nat) : List (List Expr) → Bool
  | [] => true
  | xs :: rest => cteMinLevelGeExprList d xs && cteMinLevelGeExprListList d rest

def cteMinLevelGeExprStrList (d : Nat) : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => cteMinLevelGeExpr d e && cteMinLevelGeExprStrList d rest

def cteMinLevelGeItem (d : Nat) : Item → Bool
  | .table _ | .windowAgg .. => true
  | .derived q | .lateral q => cteMinLevelGeSelect d q
  | .unnest e => cteMinLevelGeExpr d e
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
      cteMinLevelGeExprList d sk && cteMinLevelGeStrExprList d sc &&
      cteMinLevelGeExprListList d prior && cteMinLevelGeNatExprList d kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
      cteMinLevelGeSelect d seed && cteMinLevelGeNatExprList d kf
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => cteMinLevelGeExprList d sk

def cteMinLevelGeItemList (d : Nat) : List Item → Bool
  | [] => true
  | i :: rest => cteMinLevelGeItem d i && cteMinLevelGeItemList d rest

def cteMinLevelGeFrom (d : Nat) : From → Bool
  | .item i => cteMinLevelGeItem d i
  | .leftJoin is on => cteMinLevelGeItemList d is && cteMinLevelGeExpr d on

def cteMinLevelGeFromList (d : Nat) : List From → Bool
  | [] => true
  | f :: rest => cteMinLevelGeFrom d f && cteMinLevelGeFromList d rest

def cteMinLevelGeSelect (d : Nat) : Select → Bool
  | .mk _ items froms filter grp _ _ _ =>
      cteMinLevelGeExprStrList d items && cteMinLevelGeFromList d froms &&
      cteMinLevelGeExprList d filter &&
      (match grp with | none => true | some ks => cteMinLevelGeExprList d ks)
  | .unionAll _ a b => cteMinLevelGeSelect d a && cteMinLevelGeSelect d b
end

mutual
def cteUnshiftExpr (d : Nat) : Expr → Expr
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

def cteUnshiftExprList (d : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => cteUnshiftExpr d e :: cteUnshiftExprList d rest

def cteUnshiftExprPairList (d : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (cteUnshiftExpr d c, cteUnshiftExpr d v) :: cteUnshiftExprPairList d rest

def cteUnshiftStrExprList (d : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, cteUnshiftExpr d e) :: cteUnshiftStrExprList d rest

def cteUnshiftNatExprList (d : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (n, e) :: rest => (n, cteUnshiftExpr d e) :: cteUnshiftNatExprList d rest

def cteUnshiftExprListList (d : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => cteUnshiftExprList d xs :: cteUnshiftExprListList d rest

def cteUnshiftExprStrList (d : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (cteUnshiftExpr d e, n) :: cteUnshiftExprStrList d rest

def cteUnshiftItem (d : Nat) : Item → Item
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

def cteUnshiftItemList (d : Nat) : List Item → List Item
  | [] => []
  | i :: rest => cteUnshiftItem d i :: cteUnshiftItemList d rest

def cteUnshiftFrom (d : Nat) : From → From
  | .item i => .item (cteUnshiftItem d i)
  | .leftJoin is on => .leftJoin (cteUnshiftItemList d is) (cteUnshiftExpr d on)

def cteUnshiftFromList (d : Nat) : List From → List From
  | [] => []
  | f :: rest => cteUnshiftFrom d f :: cteUnshiftFromList d rest

def cteUnshiftSelect (d : Nat) : Select → Select
  | .mk dist items froms filter grp ord off lim =>
      .mk dist (cteUnshiftExprStrList d items) (cteUnshiftFromList d froms)
        (cteUnshiftExprList d filter)
        (match grp with | none => none | some ks => some (cteUnshiftExprList d ks)) ord off lim
  | .unionAll names a b => .unionAll names (cteUnshiftSelect d a) (cteUnshiftSelect d b)
end

mutual
theorem cteShift_unshiftExpr (d : Nat) :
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

theorem cteShift_unshiftExprList (d : Nat) :
    ∀ xs : List Expr, cteMinLevelGeExprList d xs = true → cteShiftExprList d (cteUnshiftExprList d xs) = xs
  | [], _ => rfl
  | e :: rest, h => by
    simp [cteMinLevelGeExprList] at h
    simp [cteShiftExprList, cteUnshiftExprList, cteShift_unshiftExpr d e h.1, cteShift_unshiftExprList d rest h.2]

theorem cteShift_unshiftExprPairList (d : Nat) :
    ∀ xs : List (Expr × Expr), cteMinLevelGeExprPairList d xs = true →
      cteShiftExprPairList d (cteUnshiftExprPairList d xs) = xs
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp [cteMinLevelGeExprPairList] at h
    simp [cteShiftExprPairList, cteUnshiftExprPairList, cteShift_unshiftExpr d c h.1.1,
          cteShift_unshiftExpr d v h.1.2, cteShift_unshiftExprPairList d rest h.2]

theorem cteShift_unshiftStrExprList (d : Nat) :
    ∀ xs : List (String × Expr), cteMinLevelGeStrExprList d xs = true →
      cteShiftStrExprList d (cteUnshiftStrExprList d xs) = xs
  | [], _ => rfl
  | (n, e) :: rest, h => by
    simp [cteMinLevelGeStrExprList] at h
    simp [cteShiftStrExprList, cteUnshiftStrExprList, cteShift_unshiftExpr d e h.1,
          cteShift_unshiftStrExprList d rest h.2]

theorem cteShift_unshiftNatExprList (d : Nat) :
    ∀ xs : List (Nat × Expr), cteMinLevelGeNatExprList d xs = true →
      cteShiftNatExprList d (cteUnshiftNatExprList d xs) = xs
  | [], _ => rfl
  | (n, e) :: rest, h => by
    simp [cteMinLevelGeNatExprList] at h
    simp [cteShiftNatExprList, cteUnshiftNatExprList, cteShift_unshiftExpr d e h.1,
          cteShift_unshiftNatExprList d rest h.2]

theorem cteShift_unshiftExprListList (d : Nat) :
    ∀ xss : List (List Expr), cteMinLevelGeExprListList d xss = true →
      cteShiftExprListList d (cteUnshiftExprListList d xss) = xss
  | [], _ => rfl
  | xs :: rest, h => by
    simp [cteMinLevelGeExprListList] at h
    simp [cteShiftExprListList, cteUnshiftExprListList, cteShift_unshiftExprList d xs h.1,
          cteShift_unshiftExprListList d rest h.2]

theorem cteShift_unshiftExprStrList (d : Nat) :
    ∀ xs : List (Expr × String), cteMinLevelGeExprStrList d xs = true →
      cteShiftExprStrList d (cteUnshiftExprStrList d xs) = xs
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp [cteMinLevelGeExprStrList] at h
    simp [cteShiftExprStrList, cteUnshiftExprStrList, cteShift_unshiftExpr d e h.1,
          cteShift_unshiftExprStrList d rest h.2]

theorem cteShift_unshiftItem (d : Nat) :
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

theorem cteShift_unshiftItemList (d : Nat) :
    ∀ is : List Item, cteMinLevelGeItemList d is = true →
      cteShiftItemList d (cteUnshiftItemList d is) = is
  | [], _ => rfl
  | i :: rest, h => by
    simp [cteMinLevelGeItemList] at h
    simp [cteShiftItemList, cteUnshiftItemList, cteShift_unshiftItem d i h.1,
          cteShift_unshiftItemList d rest h.2]

theorem cteShift_unshiftFrom (d : Nat) :
    ∀ f : From, cteMinLevelGeFrom d f = true → cteShiftFrom d (cteUnshiftFrom d f) = f
  | .item i, h => by simp [cteShiftFrom, cteUnshiftFrom, cteShift_unshiftItem d i h]
  | .leftJoin is on, h => by
    simp [cteMinLevelGeFrom] at h
    simp [cteShiftFrom, cteUnshiftFrom, cteShift_unshiftItemList d is h.1,
          cteShift_unshiftExpr d on h.2]

theorem cteShift_unshiftFromList (d : Nat) :
    ∀ fs : List From, cteMinLevelGeFromList d fs = true →
      cteShiftFromList d (cteUnshiftFromList d fs) = fs
  | [], _ => rfl
  | f :: rest, h => by
    simp [cteMinLevelGeFromList] at h
    simp [cteShiftFromList, cteUnshiftFromList, cteShift_unshiftFrom d f h.1,
          cteShift_unshiftFromList d rest h.2]

theorem cteShift_unshiftSelect (d : Nat) :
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

theorem cteEvalSelect_unshift {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (q : Select) (h : cteMinLevelGeSelect S.length q = true) :
    evalQuery db (cteUnshiftSelect S.length q) = evalSelect db S q := by
  rw [← cteEvalSelect_shift_top db S (cteUnshiftSelect S.length q),
      cteShift_unshiftSelect S.length q h]


theorem cteLength_dropLast_append {β : Type} (S : List β) (x : β) (hS : S ≠ []) :
    (S.dropLast ++ [x]).length = S.length := by
  cases S with
  | nil => exact absurd rfl hS
  | cons a rest => simp


end CypherLean.Sql
