import CypherLean.Optimize.Decorrelate
import CypherLean.Proof.Frag
import CypherLean.Proof.Group
import CypherLean.Proof.Lists
import CypherLean.Proof.Optional

/-!
# Decorrelating correlated `COUNT` subqueries (the COUNT bug, proved away)

`COUNT { MATCH (p)-[:R]->(x) }` lowers to a correlated scalar subquery:

```sql
FROM L CROSS JOIN LATERAL (
  SELECT g.v AS name FROM (
    SELECT COUNT(*) AS v FROM F
    WHERE local AND outer.c₁ = inner.d₁ AND … ) AS g)
```

which a database runs once per outer row. `countDecorrelate` rewrites it into a
single grouped aggregate joined back to the outer rows:

```sql
FROM L LEFT JOIN (
  SELECT inner.d₁ AS __ck0, …, COUNT(*) AS name FROM F
  WHERE local GROUP BY inner.d₁, …) AS g
  ON outer.c₁ = g.__ck0 AND …
```

and every outer reference to `name` reads
`CASE WHEN g.name IS NULL THEN 0 ELSE g.name END`.

The naive rewrite (an inner join, or no `0` for missing groups) is the classic
COUNT bug: outer rows without a match disappear or read `NULL` instead of `0`.
`countDecorrelate_sound` proves the rewrite exact on every database: same rows,
multiplicities, NULLs and order. That includes NULL correlation values, inner
rows with NULL keys, empty groups, duplicate outer rows, and outer `GROUP BY`,
`DISTINCT`, `ORDER BY` and `LIMIT`. It relies on SQL `=` being exact value
equality on non-NULL values (`cmpVal .eq`, the equality `GROUP BY` uses) and on the
literal `0` being the count of an empty group (`Scalar.ofLit_zero`).

Side conditions checked by the pass:
* the `LATERAL` is the last FROM entry of the top-level query (or a `UNION ALL` branch);
* the outer query's projections, filter and grouping keys contain no subqueries, and
  the outer query is not an implicit global aggregate (`GROUP BY ()`);
* each `WHERE` conjunct of the inner query either does not reference the outer row, or
  is `outer.c = inner.d` for an outer column to the left of the `LATERAL`;
* at least one correlation equality exists, and the inner FROM list does not reference
  the outer row.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! ## Flat expressions and the count-column substitution -/

mutual
/-- No subqueries. -/
def Expr.flat : Expr → Bool
  | .col .. | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => a.flat && b.flat
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => a.flat
  | .caseWhen arms e => armsFlat arms && e.flat
  | .array xs | .fn _ xs => exprsFlat xs
  | .exists _ | .sub _ => false

def armsFlat : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.flat && v.flat && armsFlat rest

def exprsFlat : List Expr → Bool
  | [] => true
  | e :: rest => e.flat && exprsFlat rest
end

mutual
/-- No bare reference to `(0, p, _)` outside an aggregate (and no subqueries).
On an empty group `[]`, `agg fn a` evaluates to `evalAgg fn []` regardless of `a`,
so `substCnt p name` preserves evaluation on `[[]]` whenever `noBareCol p = true`. -/
def Expr.noBareCol (p : Nat) : Expr → Bool
  | .col l q _ => decide (¬ (l = 0 ∧ q = p))
  | .lit _ | .countStar | .agg _ _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => a.noBareCol p && b.noBareCol p
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => a.noBareCol p
  | .caseWhen arms e => armsNoBareCol p arms && e.noBareCol p
  | .array xs | .fn _ xs => exprsNoBareCol p xs
  | .exists _ | .sub _ => false

def armsNoBareCol (p : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.noBareCol p && v.noBareCol p && armsNoBareCol p rest

def exprsNoBareCol (p : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => e.noBareCol p && exprsNoBareCol p rest
end

mutual
/-- True when no expression mentions column `(lvl, pos, _)`. -/
def Expr.noCol (lvl pos : Nat) : Expr → Bool
  | .col l q _ => decide (¬ (l = lvl ∧ q = pos))
  | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => a.noCol lvl pos && b.noCol lvl pos
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => a.noCol lvl pos
  | .caseWhen arms e => armsNoCol lvl pos arms && e.noCol lvl pos
  | .array xs | .fn _ xs => exprsNoCol lvl pos xs
  | .exists q | .sub q => q.noCol lvl pos

def armsNoCol (lvl pos : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.noCol lvl pos && v.noCol lvl pos && armsNoCol lvl pos rest

def exprsNoCol (lvl pos : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => e.noCol lvl pos && exprsNoCol lvl pos rest

def exprListsNoCol (lvl pos : Nat) : List (List Expr) → Bool
  | [] => true
  | xs :: rest => exprsNoCol lvl pos xs && exprListsNoCol lvl pos rest

def namedExprsNoCol (lvl pos : Nat) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: rest => e.noCol lvl pos && namedExprsNoCol lvl pos rest

def itemsNoCol (lvl pos : Nat) : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => e.noCol lvl pos && itemsNoCol lvl pos rest

def keyFiltersNoCol (lvl pos : Nat) : List (Nat × Expr) → Bool
  | [] => true
  | (_, e) :: rest => e.noCol lvl pos && keyFiltersNoCol lvl pos rest

def Item.noCol (lvl pos : Nat) : Item → Bool
  | .table _ => true
  | .derived q | .lateral q => q.noCol lvl pos
  | .unnest e => e.noCol lvl pos
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
    exprsNoCol lvl pos sk && namedExprsNoCol lvl pos sc && exprListsNoCol lvl pos prior &&
      keyFiltersNoCol lvl pos kf
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf =>
    seed.noCol lvl pos && keyFiltersNoCol lvl pos kf

def itemListNoCol (lvl pos : Nat) : List Item → Bool
  | [] => true
  | i :: rest => i.noCol lvl pos && itemListNoCol lvl pos rest

def fromsNoCol (lvl pos : Nat) : List From → Bool
  | [] => true
  | .item i :: rest => i.noCol lvl pos && fromsNoCol lvl pos rest
  | .leftJoin is on :: rest => itemListNoCol lvl pos is && on.noCol lvl pos && fromsNoCol lvl pos rest

def optExprsNoCol (lvl pos : Nat) : Option (List Expr) → Bool
  | none => true
  | some ks => exprsNoCol lvl pos ks

def Select.noCol (lvl pos : Nat) : Select → Bool
  | .mk _ items froms filter grp _ _ _ =>
    itemsNoCol lvl pos items && fromsNoCol lvl pos froms && exprsNoCol lvl pos filter && optExprsNoCol lvl pos grp
  | .unionAll _ a b => a.noCol lvl pos && b.noCol lvl pos
end

/-- At the top level (`S = []`), `.derived q` evaluates with stack `[]` and never reads
the enclosing row at position `p`. -/
def Item.noColTop (p : Nat) : Item → Bool
  | .table _ | .derived _ | .magicRecTrail .. => true
  | .lateral q => q.noCol 0 p
  | .unnest e => e.noCol 0 p
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
    exprsNoCol 0 p sk && namedExprsNoCol 0 p sc && exprListsNoCol 0 p prior &&
      keyFiltersNoCol 0 p kf

def itemListNoColTop (p : Nat) : List Item → Bool
  | [] => true
  | i :: rest => i.noColTop p && itemListNoColTop p rest

def fromsNoColTop (p : Nat) : List From → Bool
  | [] => true
  | .item i :: rest => i.noColTop p && fromsNoColTop p rest
  | .leftJoin is on :: rest => itemListNoColTop p is && on.noCol 0 p && fromsNoColTop p rest

/-- `CASE WHEN g.name IS NULL THEN 0 ELSE g.name END`, `g` at FROM position `p`. -/
def zeroCol (p : Nat) (name : String) : Expr :=
  .caseWhen [(.isNull (.col 0 p name), .lit (.int 0))] (.col 0 p name)

mutual
/-- Redirect top-level references to FROM position `p`: column `name` reads the
count with `0` for a missing group; any other column of it reads NULL. -/
def Expr.substCnt (p : Nat) (name : String) : Expr → Expr
  | .col l q c =>
    if l = 0 ∧ q = p then (if c = name then zeroCol p name else .lit .null) else .col l q c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (a.substCnt p name) (b.substCnt p name)
  | .arith op a b => .arith op (a.substCnt p name) (b.substCnt p name)
  | .and a b => .and (a.substCnt p name) (b.substCnt p name)
  | .or a b => .or (a.substCnt p name) (b.substCnt p name)
  | .strPred op a b => .strPred op (a.substCnt p name) (b.substCnt p name)
  | .not a => .not (a.substCnt p name)
  | .isNull a => .isNull (a.substCnt p name)
  | .isNotNull a => .isNotNull (a.substCnt p name)
  | .size a => .size (a.substCnt p name)
  | .abs a => .abs (a.substCnt p name)
  | .agg fn a => .agg fn (a.substCnt p name)
  | .caseWhen arms e => .caseWhen (armsSubstCnt p name arms) (e.substCnt p name)
  | .array xs => .array (exprsSubstCnt p name xs)
  | .fn n xs => .fn n (exprsSubstCnt p name xs)
  | .exists q => .exists q
  | .sub q => .sub q

def armsSubstCnt (p : Nat) (name : String) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (c.substCnt p name, v.substCnt p name) :: armsSubstCnt p name rest

def exprsSubstCnt (p : Nat) (name : String) : List Expr → List Expr
  | [] => []
  | e :: rest => e.substCnt p name :: exprsSubstCnt p name rest
end

/-! ## Semantics: substituted expressions on related rows -/

section Sim
variable {α : Type} [Scalar α] [DecidableEq α]

/-- The lateral's row `ro` (only `name`, the count) against the joined group row
`rn` (NULL-padded when no group matched). -/
def CellRel (name : String) (ro rn : Row α) : Prop :=
  ro name = (match rn name with | none => some (Scalar.ofNat 0) | some x => some x) ∧
  ∀ c, c ≠ name → ro c = none

/-- Outer rows that agree everywhere except position `p`, and are related at `p`. -/
def LevRel (p : Nat) (name : String) (a b : Level α) : Prop :=
  ∃ pre suf ro rn, pre.length = p ∧ a = pre ++ [ro] ++ suf ∧ b = pre ++ [rn] ++ suf ∧ CellRel name ro rn

private theorem LevRel.append_right {p : Nat} {name : String} {a b : Level α}
    (h : LevRel p name a b) (ext : Level α) : LevRel p name (a ++ ext) (b ++ ext) := by
  obtain ⟨pre, suf, ro, rn, hl, rfl, rfl, hc⟩ := h
  exact ⟨pre, suf ++ ext, ro, rn, hl, by simp [List.append_assoc], by simp [List.append_assoc], hc⟩

private theorem getElem?_mid_ne {β : Type} (pre suf : List β) (x y : β) (q : Nat) (h : q ≠ pre.length) :
    (pre ++ [x] ++ suf)[q]? = (pre ++ [y] ++ suf)[q]? := by
  by_cases hq : q < pre.length
  · rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hq, List.getElem?_append_left hq]
  · have hle : pre.length ≤ q := Nat.le_of_not_lt hq
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right hle, List.getElem?_append_right hle]
    have hne : q - pre.length ≠ 0 := by omega
    cases hk : q - pre.length with
    | zero => exact absurd hk hne
    | succ k => simp [List.cons_append]

private theorem lookupCol_rel {p : Nat} {name : String} {a b : Level α} (h : LevRel p name a b)
    (l q : Nat) (c : String) (hne : ¬ (l = 0 ∧ q = p)) :
    lookupCol [b] l q c = lookupCol [a] l q c := by
  obtain ⟨pre, suf, ro, rn, hl, rfl, rfl, _⟩ := h
  unfold lookupCol
  cases l with
  | zero =>
    have hq : q ≠ pre.length := by omega
    simp only [List.getElem?_cons_zero]
    rw [getElem?_mid_ne pre suf rn ro q hq]
  | succ l => simp

private theorem isTrue_ofBool (b : Bool) : isTrue (some (Scalar.ofBool b) : Option α) = b := by
  simp [isTrue, truthOf, Scalar.truth_ofBool]

private theorem eval_zeroCol {p : Nat} {name : String} {a b : Level α} (h : LevRel p name a b)
    (db : Tables α) (gb : List (Level α)) :
    evalExpr db [b] gb (zeroCol p name) = lookupCol [a] 0 p name := by
  obtain ⟨pre, suf, ro, rn, hl, rfl, rfl, hc, _⟩ := h
  have hb : lookupCol [pre ++ [rn] ++ suf] 0 p name = rn name := by
    simp [lookupCol, ← hl, List.append_assoc]
  have ha : lookupCol [pre ++ [ro] ++ suf] 0 p name = ro name := by
    simp [lookupCol, ← hl, List.append_assoc]
  simp only [zeroCol, evalExpr, evalArms, caseCell, hb, ha, hc, isTrue_ofBool, Scalar.ofLit_zero]
  cases rn name <;> rfl

private theorem lookupCol_other {p : Nat} {name : String} {a b : Level α} (h : LevRel p name a b)
    (c : String) (hc : c ≠ name) : lookupCol [a] 0 p c = none := by
  obtain ⟨pre, suf, ro, rn, hl, rfl, rfl, _, hn⟩ := h
  simp [lookupCol, ← hl, List.append_assoc, hn c hc]

private theorem lookupCol_tail (lv : Level α) (l q : Nat) (c : String) (h : l ≠ 0) :
    lookupCol [lv] l q c = none := by
  cases l with
  | zero => exact absurd rfl h
  | succ l => simp [lookupCol]

private def SimP (db : Tables α) (p : Nat) (name : String) (n : Nat) : Prop :=
  (∀ (e : Expr) (a b : Level α) (ga gb : List (Level α)), sizeOf e ≤ n → e.flat = true →
    LevRel p name a b → Forall2 (LevRel p name) ga gb →
    evalExpr db [b] gb (e.substCnt p name) = evalExpr db [a] ga e) ∧
  (∀ (xs : List Expr) (a b : Level α) (ga gb : List (Level α)), sizeOf xs ≤ n → exprsFlat xs = true →
    LevRel p name a b → Forall2 (LevRel p name) ga gb →
    evalValues db [b] gb (exprsSubstCnt p name xs) = evalValues db [a] ga xs) ∧
  (∀ (arms : List (Expr × Expr)) (a b : Level α) (ga gb : List (Level α)), sizeOf arms ≤ n →
    armsFlat arms = true → LevRel p name a b → Forall2 (LevRel p name) ga gb →
    evalArms db [b] gb (armsSubstCnt p name arms) = evalArms db [a] ga arms)

private theorem sim_aux (db : Tables α) (p : Nat) (name : String) : ∀ n, SimP db p name n := fun n =>
  Nat.strongRecOn (motive := SimP db p name) n fun n ih => by
    have ihE := fun {m} (hm : m < n) => (ih m hm).1
    have ihV := fun {m} (hm : m < n) => (ih m hm).2.1
    have ihA := fun {m} (hm : m < n) => (ih m hm).2.2
    refine ⟨?_, ?_, ?_⟩
    · intro e a b ga gb hsz hf hab hg
      cases e with
      | col l q c =>
        simp only [Expr.substCnt]
        by_cases hlq : l = 0 ∧ q = p
        · obtain ⟨rfl, rfl⟩ := hlq
          simp only [and_self, if_true]
          by_cases hc : c = name
          · subst hc; simp only [if_true, evalExpr]; exact eval_zeroCol hab db gb
          · simp only [hc, if_false, evalExpr, Scalar.ofLit_null]
            exact (lookupCol_other hab c hc).symm
        · simp only [hlq, if_false, evalExpr]; exact lookupCol_rel hab l q c hlq
      | lit v => rfl
      | countStar => simp only [Expr.substCnt, evalExpr, hg.length']
      | cmp op x y =>
        simp only [Expr.flat, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf.1 hab hg,
          ihE (by simp at hsz; omega) y a b ga gb (Nat.le_refl _) hf.2 hab hg]
      | arith op x y =>
        simp only [Expr.flat, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf.1 hab hg,
          ihE (by simp at hsz; omega) y a b ga gb (Nat.le_refl _) hf.2 hab hg]
      | and x y =>
        simp only [Expr.flat, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf.1 hab hg,
          ihE (by simp at hsz; omega) y a b ga gb (Nat.le_refl _) hf.2 hab hg]
      | or x y =>
        simp only [Expr.flat, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf.1 hab hg,
          ihE (by simp at hsz; omega) y a b ga gb (Nat.le_refl _) hf.2 hab hg]
      | strPred op x y =>
        simp only [Expr.flat, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf.1 hab hg,
          ihE (by simp at hsz; omega) y a b ga gb (Nat.le_refl _) hf.2 hab hg]
      | not x =>
        simp only [Expr.flat] at hf
        simp only [Expr.substCnt, evalExpr, ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf hab hg]
      | isNull x =>
        simp only [Expr.flat] at hf
        simp only [Expr.substCnt, evalExpr, ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf hab hg]
      | isNotNull x =>
        simp only [Expr.flat] at hf
        simp only [Expr.substCnt, evalExpr, ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf hab hg]
      | size x =>
        simp only [Expr.flat] at hf
        simp only [Expr.substCnt, evalExpr, ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf hab hg]
      | abs x =>
        simp only [Expr.flat] at hf
        simp only [Expr.substCnt, evalExpr, ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf hab hg]
      | agg fn x =>
        simp only [Expr.flat] at hf
        have hda : ([a] : List (Level α)).dropLast = [] := rfl
        have hdb : ([b] : List (Level α)).dropLast = [] := rfl
        simp only [Expr.substCnt, evalExpr, hda, hdb, List.nil_append]
        congr 1
        exact (Forall2.map_eq' (fun u v huv =>
          (ihE (by simp at hsz; omega) x u v [] [] (Nat.le_refl _) hf huv .nil).symm) hg).symm
      | caseWhen arms d =>
        simp only [Expr.flat, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihA (by simp at hsz; omega) arms a b ga gb (Nat.le_refl _) hf.1 hab hg,
          ihE (by simp at hsz; omega) d a b ga gb (Nat.le_refl _) hf.2 hab hg]
      | array xs =>
        simp only [Expr.flat] at hf
        simp only [Expr.substCnt, evalExpr, ihV (by simp at hsz; omega) xs a b ga gb (Nat.le_refl _) hf hab hg]
      | fn nm xs =>
        simp only [Expr.flat] at hf
        simp only [Expr.substCnt, evalExpr, ihV (by simp at hsz; omega) xs a b ga gb (Nat.le_refl _) hf hab hg]
      | «exists» q => simp [Expr.flat] at hf
      | sub q => simp [Expr.flat] at hf
    · intro xs a b ga gb hsz hf hab hg
      cases xs with
      | nil => rfl
      | cons x rest =>
        simp only [exprsFlat, Bool.and_eq_true] at hf
        simp only [exprsSubstCnt, evalValues,
          ihE (by simp at hsz; omega) x a b ga gb (Nat.le_refl _) hf.1 hab hg,
          ihV (by simp at hsz; omega) rest a b ga gb (Nat.le_refl _) hf.2 hab hg]
    · intro arms a b ga gb hsz hf hab hg
      cases arms with
      | nil => rfl
      | cons arm rest =>
        obtain ⟨c, v⟩ := arm
        simp only [armsFlat, Bool.and_eq_true] at hf
        simp only [armsSubstCnt, evalArms,
          ihE (by simp at hsz; omega) c a b ga gb (Nat.le_refl _) hf.1.1 hab hg,
          ihE (by simp at hsz; omega) v a b ga gb (Nat.le_refl _) hf.1.2 hab hg,
          ihA (by simp at hsz; omega) rest a b ga gb (Nat.le_refl _) hf.2 hab hg]

theorem evalExpr_substCnt (db : Tables α) {p : Nat} {name : String} {e : Expr} (hf : e.flat = true)
    {a b : Level α} {ga gb : List (Level α)} (hab : LevRel p name a b) (hg : Forall2 (LevRel p name) ga gb) :
    evalExpr db [b] gb (e.substCnt p name) = evalExpr db [a] ga e :=
  (sim_aux db p name (sizeOf e)).1 e a b ga gb (Nat.le_refl _) hf hab hg

/-! ### Empty-group invariance for `groupBy = some []` -/

private def EmptySimP (db : Tables α) (p : Nat) (name : String) (n : Nat) : Prop :=
  (∀ (e : Expr), sizeOf e ≤ n → e.noBareCol p = true →
    evalExpr db [[]] [] (e.substCnt p name) = evalExpr db [[]] [] e) ∧
  (∀ (xs : List Expr), sizeOf xs ≤ n → exprsNoBareCol p xs = true →
    evalValues db [[]] [] (exprsSubstCnt p name xs) = evalValues db [[]] [] xs) ∧
  (∀ (arms : List (Expr × Expr)), sizeOf arms ≤ n → armsNoBareCol p arms = true →
    evalArms db [[]] [] (armsSubstCnt p name arms) = evalArms db [[]] [] arms)

private theorem empty_sim_aux (db : Tables α) (p : Nat) (name : String) : ∀ n, EmptySimP db p name n := fun n =>
  Nat.strongRecOn (motive := EmptySimP db p name) n fun n ih => by
    have ihE := fun {m} (hm : m < n) => (ih m hm).1
    have ihV := fun {m} (hm : m < n) => (ih m hm).2.1
    have ihA := fun {m} (hm : m < n) => (ih m hm).2.2
    refine ⟨?_, ?_, ?_⟩
    · intro e hsz hf
      cases e with
      | col l q c =>
        simp only [Expr.noBareCol, decide_eq_true_eq] at hf
        simp only [Expr.substCnt, hf, if_false]
      | lit _ => rfl
      | countStar => rfl
      | agg fn x => rfl
      | cmp op x y =>
        simp only [Expr.noBareCol, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hf.1,
          ihE (by simp at hsz; omega) y (Nat.le_refl _) hf.2]
      | arith op x y =>
        simp only [Expr.noBareCol, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hf.1,
          ihE (by simp at hsz; omega) y (Nat.le_refl _) hf.2]
      | and x y =>
        simp only [Expr.noBareCol, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hf.1,
          ihE (by simp at hsz; omega) y (Nat.le_refl _) hf.2]
      | or x y =>
        simp only [Expr.noBareCol, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hf.1,
          ihE (by simp at hsz; omega) y (Nat.le_refl _) hf.2]
      | strPred op x y =>
        simp only [Expr.noBareCol, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hf.1,
          ihE (by simp at hsz; omega) y (Nat.le_refl _) hf.2]
      | not x =>
        simp only [Expr.noBareCol] at hf
        simp only [Expr.substCnt, evalExpr, ihE (by simp at hsz; omega) x (Nat.le_refl _) hf]
      | isNull x =>
        simp only [Expr.noBareCol] at hf
        simp only [Expr.substCnt, evalExpr, ihE (by simp at hsz; omega) x (Nat.le_refl _) hf]
      | isNotNull x =>
        simp only [Expr.noBareCol] at hf
        simp only [Expr.substCnt, evalExpr, ihE (by simp at hsz; omega) x (Nat.le_refl _) hf]
      | size x =>
        simp only [Expr.noBareCol] at hf
        simp only [Expr.substCnt, evalExpr, ihE (by simp at hsz; omega) x (Nat.le_refl _) hf]
      | abs x =>
        simp only [Expr.noBareCol] at hf
        simp only [Expr.substCnt, evalExpr, ihE (by simp at hsz; omega) x (Nat.le_refl _) hf]
      | caseWhen arms d =>
        simp only [Expr.noBareCol, Bool.and_eq_true] at hf
        simp only [Expr.substCnt, evalExpr,
          ihA (by simp at hsz; omega) arms (Nat.le_refl _) hf.1,
          ihE (by simp at hsz; omega) d (Nat.le_refl _) hf.2]
      | array xs =>
        simp only [Expr.noBareCol] at hf
        simp only [Expr.substCnt, evalExpr, ihV (by simp at hsz; omega) xs (Nat.le_refl _) hf]
      | fn nm xs =>
        simp only [Expr.noBareCol] at hf
        simp only [Expr.substCnt, evalExpr, ihV (by simp at hsz; omega) xs (Nat.le_refl _) hf]
      | «exists» _ => simp [Expr.noBareCol] at hf
      | sub _ => simp [Expr.noBareCol] at hf
    · intro xs hsz hf
      cases xs with
      | nil => rfl
      | cons x rest =>
        simp only [exprsNoBareCol, Bool.and_eq_true] at hf
        simp only [exprsSubstCnt, evalValues,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hf.1,
          ihV (by simp at hsz; omega) rest (Nat.le_refl _) hf.2]
    · intro arms hsz hf
      cases arms with
      | nil => rfl
      | cons arm rest =>
        obtain ⟨c, v⟩ := arm
        simp only [armsNoBareCol, Bool.and_eq_true] at hf
        simp only [armsSubstCnt, evalArms,
          ihE (by simp at hsz; omega) c (Nat.le_refl _) hf.1.1,
          ihE (by simp at hsz; omega) v (Nat.le_refl _) hf.1.2,
          ihA (by simp at hsz; omega) rest (Nat.le_refl _) hf.2]

theorem evalExpr_substCnt_empty (db : Tables α) {p : Nat} {name : String} {e : Expr}
    (hf : e.noBareCol p = true) :
    evalExpr db [[]] [] (e.substCnt p name) = evalExpr db [[]] [] e :=
  (empty_sim_aux db p name (sizeOf e)).1 e (Nat.le_refl _) hf

/-! ### Invariance of expressions / FROM suffixes that do not read `(0, p, _)` -/

/-- Two stacks that agree everywhere except at level 0, position `p`, where they satisfy `LevRel`. -/
def StackRel (p : Nat) (name : String) (S1 S2 : Stack α) : Prop :=
  ∃ a b tail, S1 = a :: tail ∧ S2 = b :: tail ∧ LevRel p name a b

private theorem StackRel.append_right {p : Nat} {name : String} {S1 S2 : Stack α}
    (h : StackRel p name S1 S2) (lv : Level α) : StackRel p name (S1 ++ [lv]) (S2 ++ [lv]) := by
  obtain ⟨a, b, tail, rfl, rfl, hab⟩ := h
  exact ⟨a, b, tail ++ [lv], rfl, rfl, hab⟩

private theorem lookupCol_stackRel {p : Nat} {name : String} {S1 S2 : Stack α}
    (h : StackRel p name S1 S2) (l q : Nat) (c : String) (hne : ¬ (l = 0 ∧ q = p)) :
    lookupCol S2 l q c = lookupCol S1 l q c := by
  obtain ⟨a, b, tail, rfl, rfl, hab⟩ := h
  cases l with
  | zero =>
    have hq : q ≠ p := fun hq => hne ⟨rfl, hq⟩
    obtain ⟨pre, suf, ro, rn, hl, rfl, rfl, _⟩ := hab
    unfold lookupCol
    simp only [List.getElem?_cons_zero]
    rw [getElem?_mid_ne pre suf rn ro q (by omega)]
  | succ l => simp [lookupCol]

private def NoColP (db : Tables α) (p : Nat) (name : String) (n : Nat) : Prop :=
  (∀ (e : Expr) (S1 S2 : Stack α) (grp : List (Level α)), sizeOf e ≤ n → e.noCol 0 p = true →
    StackRel p name S1 S2 → (S1.length ≥ 2 ∨ grp = []) →
    evalExpr db S2 grp e = evalExpr db S1 grp e) ∧
  (∀ (xs : List Expr) (S1 S2 : Stack α) (grp : List (Level α)), sizeOf xs ≤ n → exprsNoCol 0 p xs = true →
    StackRel p name S1 S2 → (S1.length ≥ 2 ∨ grp = []) →
    evalValues db S2 grp xs = evalValues db S1 grp xs) ∧
  (∀ (xss : List (List Expr)) (S1 S2 : Stack α) (grp : List (Level α)), sizeOf xss ≤ n → exprListsNoCol 0 p xss = true →
    StackRel p name S1 S2 → (S1.length ≥ 2 ∨ grp = []) →
    evalValueLists db S2 grp xss = evalValueLists db S1 grp xss) ∧
  (∀ (xs : List (String × Expr)) (S1 S2 : Stack α) (grp : List (Level α)), sizeOf xs ≤ n → namedExprsNoCol 0 p xs = true →
    StackRel p name S1 S2 → (S1.length ≥ 2 ∨ grp = []) →
    evalNamedExprs db S2 grp xs = evalNamedExprs db S1 grp xs) ∧
  (∀ (arms : List (Expr × Expr)) (S1 S2 : Stack α) (grp : List (Level α)), sizeOf arms ≤ n → armsNoCol 0 p arms = true →
    StackRel p name S1 S2 → (S1.length ≥ 2 ∨ grp = []) →
    evalArms db S2 grp arms = evalArms db S1 grp arms) ∧
  (∀ (its : List (Expr × String)) (S1 S2 : Stack α) (grp : List (Level α)), sizeOf its ≤ n → itemsNoCol 0 p its = true →
    StackRel p name S1 S2 → (S1.length ≥ 2 ∨ grp = []) →
    evalItems db S2 grp its = evalItems db S1 grp its) ∧
  (∀ (it : Item) (S1 S2 : Stack α) (cur : Level α), sizeOf it ≤ n → it.noCol 0 p = true →
    StackRel p name S1 S2 →
    evalItem db S2 cur it = evalItem db S1 cur it) ∧
  (∀ (is : List Item) (S1 S2 : Stack α) (acc : List (Level α)), sizeOf is ≤ n → itemListNoCol 0 p is = true →
    StackRel p name S1 S2 →
    crossItems db S2 is acc = crossItems db S1 is acc) ∧
  (∀ (fs : List From) (S1 S2 : Stack α) (acc : List (Level α)), sizeOf fs ≤ n → fromsNoCol 0 p fs = true →
    StackRel p name S1 S2 →
    evalFroms db S2 fs acc = evalFroms db S1 fs acc) ∧
  (∀ (q : Select) (S1 S2 : Stack α), sizeOf q ≤ n → q.noCol 0 p = true →
    StackRel p name S1 S2 →
    evalSelect db S2 q = evalSelect db S1 q)

private theorem StackRel.dropLast_append {p : Nat} {name : String} {S1 S2 : Stack α}
    (h : StackRel p name S1 S2) (hlen : S1.length ≥ 2) (lv : Level α) :
    StackRel p name (S1.dropLast ++ [lv]) (S2.dropLast ++ [lv]) := by
  obtain ⟨a, b, tail, rfl, rfl, hab⟩ := h
  cases tail with
  | nil => simp at hlen
  | cons t ts =>
    exact ⟨a, b, (t :: ts).dropLast ++ [lv], by simp [List.dropLast], by simp [List.dropLast], hab⟩

private theorem flatMap_congr_mem {β γ : Type} {xs : List β} {f g : β → List γ}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem noCol_aux (db : Tables α) (p : Nat) (name : String) : ∀ n, NoColP db p name n := fun n =>
  Nat.strongRecOn (motive := NoColP db p name) n fun n ih => by
    have ihE := fun {m} (hm : m < n) => (ih m hm).1
    have ihV := fun {m} (hm : m < n) => (ih m hm).2.1
    have ihVL := fun {m} (hm : m < n) => (ih m hm).2.2.1
    have ihNE := fun {m} (hm : m < n) => (ih m hm).2.2.2.1
    have ihA := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.1
    have ihIts := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.1
    have ihIt := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.1
    have ihCr := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.2.1
    have ihFr := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.2.2.1
    have ihSel := fun {m} (hm : m < n) => (ih m hm).2.2.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e S1 S2 grp hsz hnc hsr hge
      cases e with
      | col l q c =>
        simp only [Expr.noCol, decide_eq_true_eq] at hnc
        exact lookupCol_stackRel hsr l q c hnc
      | lit _ => rfl
      | countStar => rfl
      | cmp op x y =>
        simp only [Expr.noCol, Bool.and_eq_true] at hnc
        simp only [evalExpr, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc.1 hsr hge,
          ihE (by simp at hsz; omega) y S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
      | arith op x y =>
        simp only [Expr.noCol, Bool.and_eq_true] at hnc
        simp only [evalExpr, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc.1 hsr hge,
          ihE (by simp at hsz; omega) y S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
      | and x y =>
        simp only [Expr.noCol, Bool.and_eq_true] at hnc
        simp only [evalExpr, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc.1 hsr hge,
          ihE (by simp at hsz; omega) y S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
      | or x y =>
        simp only [Expr.noCol, Bool.and_eq_true] at hnc
        simp only [evalExpr, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc.1 hsr hge,
          ihE (by simp at hsz; omega) y S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
      | strPred op x y =>
        simp only [Expr.noCol, Bool.and_eq_true] at hnc
        simp only [evalExpr, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc.1 hsr hge,
          ihE (by simp at hsz; omega) y S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
      | not x =>
        simp only [Expr.noCol] at hnc
        simp only [evalExpr, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc hsr hge]
      | isNull x =>
        simp only [Expr.noCol] at hnc
        simp only [evalExpr, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc hsr hge]
      | isNotNull x =>
        simp only [Expr.noCol] at hnc
        simp only [evalExpr, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc hsr hge]
      | size x =>
        simp only [Expr.noCol] at hnc
        simp only [evalExpr, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc hsr hge]
      | abs x =>
        simp only [Expr.noCol] at hnc
        simp only [evalExpr, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc hsr hge]
      | agg fn x =>
        simp only [Expr.noCol] at hnc
        rcases hge with hlen | rfl
        · simp only [evalExpr]
          congr 1
          apply List.map_congr_left
          intro lv _
          exact ihE (by simp at hsz; omega) x _ _ [] (Nat.le_refl _) hnc (hsr.dropLast_append hlen lv) (Or.inr rfl)
        · rfl
      | caseWhen arms d =>
        simp only [Expr.noCol, Bool.and_eq_true] at hnc
        simp only [evalExpr, ihA (by simp at hsz; omega) arms S1 S2 grp (Nat.le_refl _) hnc.1 hsr hge,
          ihE (by simp at hsz; omega) d S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
      | array xs =>
        simp only [Expr.noCol] at hnc
        simp only [evalExpr, ihV (by simp at hsz; omega) xs S1 S2 grp (Nat.le_refl _) hnc hsr hge]
      | fn nm xs =>
        simp only [Expr.noCol] at hnc
        simp only [evalExpr, ihV (by simp at hsz; omega) xs S1 S2 grp (Nat.le_refl _) hnc hsr hge]
      | «exists» q =>
        simp only [Expr.noCol] at hnc
        simp only [evalExpr, ihSel (by simp at hsz; omega) q S1 S2 (Nat.le_refl _) hnc hsr]
      | sub q =>
        simp only [Expr.noCol] at hnc
        simp only [evalExpr, ihSel (by simp at hsz; omega) q S1 S2 (Nat.le_refl _) hnc hsr]
    · intro xs S1 S2 grp hsz hnc hsr hge
      cases xs with
      | nil => rfl
      | cons x rest =>
        simp only [exprsNoCol, Bool.and_eq_true] at hnc
        simp only [evalValues, ihE (by simp at hsz; omega) x S1 S2 grp (Nat.le_refl _) hnc.1 hsr hge,
          ihV (by simp at hsz; omega) rest S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
    · intro xss S1 S2 grp hsz hnc hsr hge
      cases xss with
      | nil => rfl
      | cons xs rest =>
        simp only [exprListsNoCol, Bool.and_eq_true] at hnc
        simp only [evalValueLists, ihV (by simp at hsz; omega) xs S1 S2 grp (Nat.le_refl _) hnc.1 hsr hge,
          ihVL (by simp at hsz; omega) rest S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
    · intro xs S1 S2 grp hsz hnc hsr hge
      cases xs with
      | nil => rfl
      | cons pr rest =>
        obtain ⟨nm, e⟩ := pr
        simp only [namedExprsNoCol, Bool.and_eq_true] at hnc
        simp only [evalNamedExprs, ihE (by simp at hsz; omega) e S1 S2 grp (Nat.le_refl _) hnc.1 hsr hge,
          ihNE (by simp at hsz; omega) rest S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
    · intro arms S1 S2 grp hsz hnc hsr hge
      cases arms with
      | nil => rfl
      | cons arm rest =>
        obtain ⟨c, v⟩ := arm
        simp only [armsNoCol, Bool.and_eq_true] at hnc
        simp only [evalArms, ihE (by simp at hsz; omega) c S1 S2 grp (Nat.le_refl _) hnc.1.1 hsr hge,
          ihE (by simp at hsz; omega) v S1 S2 grp (Nat.le_refl _) hnc.1.2 hsr hge,
          ihA (by simp at hsz; omega) rest S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
    · intro its S1 S2 grp hsz hnc hsr hge
      cases its with
      | nil => rfl
      | cons pr rest =>
        obtain ⟨e, nm⟩ := pr
        simp only [itemsNoCol, Bool.and_eq_true] at hnc
        simp only [evalItems, ihE (by simp at hsz; omega) e S1 S2 grp (Nat.le_refl _) hnc.1 hsr hge,
          ihIts (by simp at hsz; omega) rest S1 S2 grp (Nat.le_refl _) hnc.2 hsr hge]
    · intro it S1 S2 cur hsz hnc hsr
      cases it with
      | table _ => rfl
      | derived q =>
        simp only [Item.noCol] at hnc
        simp only [evalItem, ihSel (by simp at hsz; omega) q S1 S2 (Nat.le_refl _) hnc hsr]
      | lateral q =>
        simp only [Item.noCol] at hnc
        simp only [evalItem, ihSel (by simp at hsz; omega) q _ _ (Nat.le_refl _) hnc (hsr.append_right cur)]
      | unnest e =>
        simp only [Item.noCol] at hnc
        simp only [evalItem, ihE (by simp at hsz; omega) e _ _ [] (Nat.le_refl _) hnc (hsr.append_right cur) (Or.inr rfl)]
      | recTrail et near far eid tt tk tc md sk sc prior kf =>
        simp only [Item.noCol, Bool.and_eq_true] at hnc
        have hkf : ∀ (l : List (Nat × Expr)), sizeOf l ≤ sizeOf kf →
            keyFiltersNoCol 0 p l = true →
            evalKeyFilters db (S1 ++ [cur]) [] l = evalKeyFilters db (S2 ++ [cur]) [] l := by
          intro l
          induction l with
          | nil => intros; rfl
          | cons q rest ihl =>
            intro hszl hnol
            cases q with | mk idx e =>
            simp only [keyFiltersNoCol, Bool.and_eq_true] at hnol
            simp only [evalKeyFilters]
            have hszp : sizeOf e < sizeOf (Item.recTrail et near far eid tt tk tc md sk sc prior kf) := by
              have : sizeOf e < sizeOf ((idx, e) :: rest) := by simp; omega
              simp; omega
            have hszr : sizeOf rest ≤ sizeOf kf := by simp at hszl ⊢; omega
            rw [ihE (by omega) e _ _ [] (Nat.le_refl _) hnol.1 (hsr.append_right cur) (Or.inr rfl), ihl hszr hnol.2]
        simp only [evalItem,
          ihV (by simp at hsz; omega) sk _ _ [] (Nat.le_refl _) hnc.1.1.1 (hsr.append_right cur) (Or.inr rfl),
          ihNE (by simp at hsz; omega) sc _ _ [] (Nat.le_refl _) hnc.1.1.2 (hsr.append_right cur) (Or.inr rfl),
          ihVL (by simp at hsz; omega) prior _ _ [] (Nat.le_refl _) hnc.1.2 (hsr.append_right cur) (Or.inr rfl),
          hkf kf (Nat.le_refl _) hnc.2]
      | magicRecTrail seed et near far eid tt tk tc md kf =>
        simp only [Item.noCol, Bool.and_eq_true] at hnc
        have hkf : ∀ (l : List (Nat × Expr)), sizeOf l ≤ sizeOf kf →
            keyFiltersNoCol 0 p l = true →
            evalKeyFilters db S1 [] l = evalKeyFilters db S2 [] l := by
          intro l
          induction l with
          | nil => intros; rfl
          | cons q rest ihl =>
            intro hszl hnol
            cases q with | mk idx e =>
            simp only [keyFiltersNoCol, Bool.and_eq_true] at hnol
            simp only [evalKeyFilters]
            have hszp : sizeOf e < sizeOf (Item.magicRecTrail seed et near far eid tt tk tc md kf) := by
              have : sizeOf e < sizeOf ((idx, e) :: rest) := by simp; omega
              simp; omega
            have hszr : sizeOf rest ≤ sizeOf kf := by simp at hszl ⊢; omega
            rw [ihE (by omega) e _ _ [] (Nat.le_refl _) hnol.1 hsr (Or.inr rfl), ihl hszr hnol.2]
        simp only [evalItem, ihSel (by simp at hsz; omega) seed _ _ (Nat.le_refl _) hnc.1 hsr,
          hkf kf (Nat.le_refl _) hnc.2]
    · intro is S1 S2 acc hsz hnc hsr
      cases is with
      | nil => rfl
      | cons i rest =>
        simp only [itemListNoCol, Bool.and_eq_true] at hnc
        simp only [crossItems]
        rw [ihCr (by simp at hsz; omega) rest S1 S2 _ (Nat.le_refl _) hnc.2 hsr]
        congr 1
        apply flatMap_congr_mem
        intro lv _
        rw [ihIt (by simp at hsz; omega) i S1 S2 lv (Nat.le_refl _) hnc.1 hsr]
    · intro fs S1 S2 acc hsz hnc hsr
      cases fs with
      | nil => rfl
      | cons f rest =>
        cases f with
        | item i =>
          simp only [fromsNoCol, Bool.and_eq_true] at hnc
          simp only [evalFroms]
          rw [ihFr (by simp at hsz; omega) rest S1 S2 _ (Nat.le_refl _) hnc.2 hsr]
          congr 1
          apply flatMap_congr_mem
          intro lv _
          rw [ihIt (by simp at hsz; omega) i S1 S2 lv (Nat.le_refl _) hnc.1 hsr]
        | leftJoin is on =>
          simp only [fromsNoCol, Bool.and_eq_true] at hnc
          simp only [evalFroms]
          rw [ihFr (by simp at hsz; omega) rest S1 S2 _ (Nat.le_refl _) hnc.2 hsr]
          congr 1
          apply flatMap_congr_mem
          intro lv _
          have hc := ihCr (by simp at hsz; omega) is S1 S2 [lv] (Nat.le_refl _) hnc.1.1 hsr
          have hf : ∀ lv', isTrue (evalExpr db (S2 ++ [lv']) [] on) = isTrue (evalExpr db (S1 ++ [lv']) [] on) :=
            fun lv' => congrArg isTrue (ihE (by simp at hsz; omega) on _ _ [] (Nat.le_refl _) hnc.1.2 (hsr.append_right lv') (Or.inr rfl))
          simp only [hc, hf]
    · intro q S1 S2 hsz hnc hsr
      cases q with
      | unionAll names a b =>
        simp only [Select.noCol, Bool.and_eq_true] at hnc
        simp only [evalSelect, ihSel (by simp at hsz; omega) a S1 S2 (Nat.le_refl _) hnc.1 hsr,
          ihSel (by simp at hsz; omega) b S1 S2 (Nat.le_refl _) hnc.2 hsr]
      | mk d items froms filter grp ord off lim =>
        simp only [Select.noCol, Bool.and_eq_true] at hnc
        obtain ⟨⟨⟨hnc_items, hnc_froms⟩, hnc_filt⟩, hnc_grp⟩ := hnc
        have hlen2 : ∀ lv : Level α, (S1 ++ [lv]).length ≥ 2 := by
          obtain ⟨a, b, tail, rfl, rfl, _⟩ := hsr
          intro lv; simp
        have hsz_items : sizeOf items < n := by simp at hsz; omega
        have hsz_froms : sizeOf froms < n := by simp at hsz; omega
        have hsz_filt : sizeOf filter < n := by simp at hsz; omega
        have hsz_grp : sizeOf grp < n := by simp at hsz; omega
        apply evalSelect_mk_congr db S2 S1 d items items froms froms filter filter grp grp ord off lim
        · rw [ihFr hsz_froms froms S1 S2 [[]] (Nat.le_refl _) hnc_froms hsr]
          apply List.filter_congr
          intro lv _
          have hfilt : ∀ es : List Expr, sizeOf es ≤ sizeOf filter → exprsNoCol 0 p es = true →
              holdsAll db (S2 ++ [lv]) es = holdsAll db (S1 ++ [lv]) es := by
            intro es
            induction es with
            | nil => intro _ _; rfl
            | cons e rest ihf =>
              intro hle hnce
              simp only [exprsNoCol, Bool.and_eq_true] at hnce
              have he_lt : sizeOf e < n := by simp at hle; omega
              simp only [holdsAll,
                ihE he_lt e _ _ [] (Nat.le_refl _) hnce.1 (hsr.append_right lv) (Or.inr rfl),
                ihf (by simp at hle; omega) hnce.2]
          exact hfilt filter (Nat.le_refl _) hnc_filt
        · intro kept
          cases grp with
          | none => rfl
          | some ks =>
            cases ks with
            | nil => rfl
            | cons k kt =>
              have hks_lt : sizeOf (k :: kt) < n := by simp at hsz_grp ⊢; omega
              have hkeys : ∀ lv : Level α, evalKeys db (S2 ++ [lv]) (k :: kt) = evalKeys db (S1 ++ [lv]) (k :: kt) := by
                intro lv
                have haux : ∀ es : List Expr, sizeOf es < n → exprsNoCol 0 p es = true →
                    evalKeys db (S2 ++ [lv]) es = evalKeys db (S1 ++ [lv]) es := by
                  intro es
                  induction es with
                  | nil => intro _ _; rfl
                  | cons e rest ihk =>
                    intro hlt hnce
                    simp only [exprsNoCol, Bool.and_eq_true] at hnce
                    simp only [evalKeys,
                      ihE (by simp at hlt; omega) e _ _ [] (Nat.le_refl _) hnce.1 (hsr.append_right lv) (Or.inr rfl),
                      ihk (by simp at hlt; omega) hnce.2]
                exact haux (k :: kt) hks_lt hnc_grp
              have hfun : (fun cur => evalKeys db (S2 ++ [cur]) (k :: kt)) =
                  (fun cur => evalKeys db (S1 ++ [cur]) (k :: kt)) := funext hkeys
              simp only [hfun]
        · intro pr
          exact ihIts hsz_items items _ _ pr.2 (Nat.le_refl _) hnc_items (hsr.append_right pr.1) (Or.inl (hlen2 pr.1))

private theorem evalItem_top_noCol (db : Tables α) {p : Nat} {name : String} {i : Item}
    (hnc : i.noColTop p = true) {a b : Level α} (hab : LevRel p name a b) :
    evalItem db [] b i = evalItem db [] a i := by
  have hsr : StackRel p name [a] [b] := ⟨a, b, [], rfl, rfl, hab⟩
  cases i with
  | table _ => rfl
  | derived _ => rfl
  | lateral q =>
    simp only [Item.noColTop] at hnc
    simp only [evalItem, List.nil_append, (noCol_aux db p name (sizeOf q)).2.2.2.2.2.2.2.2.2 q [a] [b] (Nat.le_refl _) hnc hsr]
  | unnest e =>
    simp only [Item.noColTop] at hnc
    simp only [evalItem, List.nil_append, (noCol_aux db p name (sizeOf e)).1 e [a] [b] [] (Nat.le_refl _) hnc hsr (Or.inr rfl)]
  | recTrail et near far eid tt tk tc md sk sc prior kf =>
    simp only [Item.noColTop, Bool.and_eq_true] at hnc
    have hkf : ∀ (l : List (Nat × Expr)), keyFiltersNoCol 0 p l = true →
        evalKeyFilters db [a] [] l = evalKeyFilters db [b] [] l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons q rest ihl =>
        intro hnol
        cases q with | mk idx e =>
        simp only [keyFiltersNoCol, Bool.and_eq_true] at hnol
        simp only [evalKeyFilters,
          (noCol_aux db p name (sizeOf e)).1 e [a] [b] [] (Nat.le_refl _) hnol.1 hsr (Or.inr rfl),
          ihl hnol.2]
    simp only [evalItem, List.nil_append,
      (noCol_aux db p name (sizeOf sk)).2.1 sk [a] [b] [] (Nat.le_refl _) hnc.1.1.1 hsr (Or.inr rfl),
      (noCol_aux db p name (sizeOf sc)).2.2.2.1 sc [a] [b] [] (Nat.le_refl _) hnc.1.1.2 hsr (Or.inr rfl),
      (noCol_aux db p name (sizeOf prior)).2.2.1 prior [a] [b] [] (Nat.le_refl _) hnc.1.2 hsr (Or.inr rfl),
      hkf kf hnc.2]
  | magicRecTrail _ _ _ _ _ _ _ _ _ _ => rfl

private theorem Forall2_flatMap_rel {β γ : Type} {R1 : β → β → Prop} {R2 : γ → γ → Prop}
    {f g : β → List γ} :
    ∀ {xs ys : List β}, Forall2 R1 xs ys → (∀ a b, R1 a b → Forall2 R2 (f a) (g b)) →
      Forall2 R2 (xs.flatMap f) (ys.flatMap g)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons h hrest, hfg => by
    simp only [List.flatMap_cons]
    exact Forall2.append (hfg _ _ h) (Forall2_flatMap_rel hrest hfg)

private theorem Forall2_map_same {β γ : Type} {R : γ → γ → Prop} {f g : β → γ}
    (h : ∀ x, R (f x) (g x)) : ∀ xs : List β, Forall2 R (xs.map f) (xs.map g)
  | [] => .nil
  | x :: xs => .cons (h x) (Forall2_map_same h xs)

private theorem crossItems_top_noCol (db : Tables α) {p : Nat} {name : String} :
    ∀ (is : List Item), itemListNoColTop p is = true →
      ∀ {xs ys : List (Level α)}, Forall2 (LevRel p name) xs ys →
        Forall2 (LevRel p name) (crossItems db [] is xs) (crossItems db [] is ys)
  | [], _, _, _, h => h
  | i :: rest, hnc, xs, ys, h => by
    simp only [itemListNoColTop, Bool.and_eq_true] at hnc
    simp only [crossItems]
    apply crossItems_top_noCol db rest hnc.2
    apply Forall2_flatMap_rel h
    intro a b hab
    rw [evalItem_top_noCol db hnc.1 hab]
    exact Forall2_map_same (fun r => hab.append_right [r]) _

private theorem evalFroms_top_noCol (db : Tables α) {p : Nat} {name : String} :
    ∀ (fs : List From), fromsNoColTop p fs = true →
      ∀ {xs ys : List (Level α)}, Forall2 (LevRel p name) xs ys →
        Forall2 (LevRel p name) (evalFroms db [] fs xs) (evalFroms db [] fs ys)
  | [], _, _, _, h => h
  | .item i :: rest, hnc, xs, ys, h => by
    simp only [fromsNoColTop, Bool.and_eq_true] at hnc
    simp only [evalFroms]
    apply evalFroms_top_noCol db rest hnc.2
    apply Forall2_flatMap_rel h
    intro a b hab
    rw [evalItem_top_noCol db hnc.1 hab]
    exact Forall2_map_same (fun r => hab.append_right [r]) _
  | .leftJoin is on :: rest, hnc, xs, ys, h => by
    simp only [fromsNoColTop, Bool.and_eq_true] at hnc
    simp only [evalFroms]
    apply evalFroms_top_noCol db rest hnc.2
    apply Forall2_flatMap_rel h
    intro a b hab
    have hcr := crossItems_top_noCol db is hnc.1.1 (.cons hab .nil)
    have hfilt := Forall2.filter (p := fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] on))
      (q := fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] on))
      (fun u v huv => by
        simp only [List.nil_append]
        have hsr : StackRel p name [u] [v] := ⟨u, v, [], rfl, rfl, huv⟩
        exact (congrArg isTrue ((noCol_aux db p name (sizeOf on)).1 on [u] [v] [] (Nat.le_refl _) hnc.1.2 hsr (Or.inr rfl))).symm)
      hcr
    generalize hl1 : (crossItems db [] is [a]).filter (fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] on)) = l1 at hfilt ⊢
    generalize hl2 : (crossItems db [] is [b]).filter (fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] on)) = l2 at hfilt ⊢
    cases hfilt with
    | nil =>
      simp only [List.isEmpty_nil, if_true]
      exact .cons (hab.append_right (is.map fun _ => nullRow)) .nil
    | cons hf1 hrest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
      exact .cons hf1 hrest

end Sim

/-! ## The rewrite -/

/-- A correlation equality `outer.(qo).co = inner.(qi).ci`. -/
structure Corr where
  qo : Nat
  co : String
  qi : Nat
  ci : String

def Corr.outerE (t : Corr) : Expr := .col 0 t.qo t.co
def Corr.innerE (t : Corr) : Expr := .col 1 t.qi t.ci
def Corr.eqE (t : Corr) : Expr := .cmp .eq t.outerE t.innerE

/-- Recognize `outer.c = inner.d` (either side first), outer column left of position `p`. -/
def corrEq (p : Nat) : Expr → Option Corr
  | .cmp .eq (.col 0 qo co) (.col 1 qi ci) => if qo < p then some ⟨qo, co, qi, ci⟩ else none
  | .cmp .eq (.col 1 qi ci) (.col 0 qo co) => if qo < p then some ⟨qo, co, qi, ci⟩ else none
  | _ => none

/-- Split inner conjuncts into those free of the outer row and correlation equalities. -/
def splitConds (p : Nat) : List Expr → Option (List Expr × List Corr)
  | [] => some ([], [])
  | c :: cs =>
    match splitConds p cs with
    | none => none
    | some (l, k) =>
      if c.noLevel 0 then some (c :: l, k)
      else match corrEq p c with
        | some t => some (l, t :: k)
        | none => none

def keyNames (n : Nat) : List String := (List.range n).map fun i => s!"__ck{i}"

def keyItems (corr : List Corr) : List (Expr × String) :=
  (corr.zip (keyNames corr.length)).map fun pr => (pr.1.innerE, pr.2)

/-- `SELECT inner.d₁ AS __ck0, …, COUNT(*) AS name FROM F WHERE locals GROUP BY inner.d₁, …`,
written at the subquery's own level `1`. -/
def groupedCount (name : String) (F : List From) (locals : List Expr) (corr : List Corr) : Select :=
  .mk false (keyItems corr ++ [(.countStar, name)]) F locals (some (corr.map Corr.innerE)) [] 0 none

def joinOn (p : Nat) (corr : List Corr) : Expr :=
  conjE ((corr.zip (keyNames corr.length)).map fun pr => .cmp .eq pr.1.outerE (.col 0 p pr.2))

/-- The correlated scalar `COUNT` subquery as lowered from `COUNT { … }`. -/
def countLateral (name v : String) (F : List From) (conds : List Expr) : Item :=
  .lateral (.mk false [(.col 1 0 v, name)]
    [.item (.derived (.mk false [(.countStar, v)] F conds (some []) [] 0 none))] [] none [] 0 none)

def matchCountLateral : Item → Option (String × String × List From × List Expr)
  | .lateral (.mk false [(.col 1 0 v, name)]
      [.item (.derived (.mk false [(.countStar, v')] F conds (some []) [] 0 none))] [] none [] 0 none) =>
    if v' = v then some (name, v, F, conds) else none
  | _ => none

theorem matchCountLateral_eq {i : Item} {name v F conds}
    (h : matchCountLateral i = some (name, v, F, conds)) : i = countLateral name v F conds := by
  unfold matchCountLateral at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      subst_vars
      rfl
    · cases h
  · cases h

/-- Enumerate all `(L, i, R)` splits of `froms` where `froms = L ++ [.item i] ++ R`,
ordered right-to-left so later `COUNT` subqueries are rewritten first. -/
def itemSplitsAux : List From → List From → List (List From × Item × List From)
  | _, [] => []
  | pre, .item i :: rest => itemSplitsAux (pre ++ [.item i]) rest ++ [(pre, i, rest)]
  | pre, f :: rest => itemSplitsAux (pre ++ [f]) rest

def itemSplits (froms : List From) : List (List From × Item × List From) :=
  itemSplitsAux [] froms

private theorem itemSplitsAux_spec : ∀ (pre rest : List From) (L : List From) (i : Item) (R : List From),
    (L, i, R) ∈ itemSplitsAux pre rest → pre ++ rest = L ++ [.item i] ++ R
  | _, [], _, _, _, h => by simp [itemSplitsAux] at h
  | pre, .item i' :: rest, L, i, R, h => by
    simp only [itemSplitsAux, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with h | ⟨rfl, rfl, rfl⟩
    · have ih := itemSplitsAux_spec (pre ++ [.item i']) rest L i R h
      simpa [List.append_assoc] using ih
    · simp [List.append_assoc]
  | pre, .leftJoin is on :: rest, L, i, R, h => by
    simp only [itemSplitsAux] at h
    have ih := itemSplitsAux_spec (pre ++ [.leftJoin is on]) rest L i R h
    simpa [List.append_assoc] using ih

theorem itemSplits_spec {froms L R : List From} {i : Item} (h : (L, i, R) ∈ itemSplits froms) :
    froms = L ++ [.item i] ++ R := by
  simpa using itemSplitsAux_spec [] froms L i R h

def optFlat (p : Nat) (items : List (Expr × String)) : Option (List Expr) → Bool
  | none => true
  | some [] => items.all fun it => it.1.noBareCol p
  | some ks => exprsFlat ks

/-- Try rewriting one correlated `COUNT` lateral at split `(L, i, R)`. -/
def tryCountSplit (d : Bool) (items : List (Expr × String)) (filter : List Expr)
    (grp : Option (List Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat) (L : List From) (i : Item) (R : List From) : Option Select :=
  match matchCountLateral i with
  | none => none
  | some (name, _, F, conds) =>
    let p := width L
    match splitConds p conds with
    | none => none
    | some (locals, corr) =>
      if !corr.isEmpty && fromsNoLevel 0 F && fromsNoColTop p R &&
          decide ((keyNames corr.length ++ [name]).Nodup) &&
          items.all (fun it => it.1.flat) && exprsFlat filter && optFlat p items grp then
        some (.mk d (items.map fun it => (it.1.substCnt p name, it.2))
          (L ++ [.leftJoin [.derived ((groupedCount name F locals corr).shiftDown 0)] (joinOn p corr)] ++ R)
          (exprsSubstCnt p name filter) (grp.map (exprsSubstCnt p name)) ord off lim)
      else none

/-- Rewrite one correlated `COUNT` lateral anywhere in a `SELECT`'s `FROM` list. -/
def countRewriteStep : Select → Option Select
  | .mk d items froms filter grp ord off lim =>
    (itemSplits froms).findSome? fun (L, i, R) =>
      tryCountSplit d items filter grp ord off lim L i R
  | .unionAll .. => none

/-- Iteratively rewrite all eligible correlated `COUNT` laterals in a `SELECT`. -/
def countRewriteIter : Nat → Select → Select
  | 0, q => q
  | n + 1, q => match countRewriteStep q with
    | some q' => countRewriteIter n q'
    | none => q

mutual
/-- Recursively decorrelate `COUNT` subqueries inside top-level `.derived` subqueries. -/
def countDecorrelateFroms : List From → List From
  | [] => []
  | .item (.derived q) :: rest => .item (.derived (countDecorrelate q)) :: countDecorrelateFroms rest
  | .item i :: rest => .item i :: countDecorrelateFroms rest
  | .leftJoin is on :: rest => .leftJoin (countDecorrelateItems is) on :: countDecorrelateFroms rest

def countDecorrelateItems : List Item → List Item
  | [] => []
  | .derived q :: rest => .derived (countDecorrelate q) :: countDecorrelateItems rest
  | i :: rest => i :: countDecorrelateItems rest

/-- Apply `countRewriteIter` to the top-level query, every `UNION ALL` branch,
and every nested `.derived` subquery (such as `WITH` stages and aggregate wrappers). -/
def countDecorrelate : Query → Query
  | .unionAll names a b => .unionAll names (countDecorrelate a) (countDecorrelate b)
  | .mk d items froms filter grp ord off lim =>
    let q' := Select.mk d items (countDecorrelateFroms froms) filter grp ord off lim
    countRewriteIter froms.length q'
end

/-! ## Soundness -/

section Sound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem orderRows_nil₀ (rows : List (OutRow α)) : orderRows [] rows = rows := sortBy_never rows

def eqTrue : Option α → Option α → Bool
  | some x, some y => decide (x = y)
  | _, _ => false

private theorem isTrue_cmp_eq (a b : Option α) : isTrue (cmpCell .eq a b) = eqTrue a b := by
  cases a <;> cases b <;> simp [cmpCell, cmpVal, eqTrue, isTrue, truthOf, Scalar.truth_ofBool]

private theorem cmpCell_eq_comm (a b : Option α) : cmpCell .eq a b = cmpCell .eq b a := by
  cases a <;> cases b <;> simp [cmpCell, cmpVal, eq_comm]

private theorem corrEq_spec {p : Nat} {c : Expr} {t : Corr} (h : corrEq p c = some t) :
    t.qo < p ∧ ∀ (db : Tables α) (T : Stack α) g, evalExpr db T g c = evalExpr db T g t.eqE := by
  unfold corrEq at h
  split at h
  · split at h
    · cases h; exact ⟨by assumption, fun _ _ _ => rfl⟩
    · cases h
  · split at h
    · cases h
      refine ⟨by assumption, fun db T g => ?_⟩
      simp only [Corr.eqE, Corr.outerE, Corr.innerE, evalExpr]
      exact cmpCell_eq_comm _ _
    · cases h
  · cases h

private theorem splitConds_spec {p : Nat} : ∀ {conds : List Expr} {locals : List Expr} {corr : List Corr},
    splitConds p conds = some (locals, corr) →
    exprsNoLevel 0 locals = true ∧ (∀ t ∈ corr, t.qo < p) ∧
    ∀ (db : Tables α) (T : Stack α), holdsAll db T conds =
      (holdsAll db T locals && corr.all fun t => isTrue (evalExpr db T [] t.eqE))
  | [], locals, corr, h => by
    simp only [splitConds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [exprsNoLevel, holdsAll]
  | c :: cs, locals, corr, h => by
    simp only [splitConds] at h
    split at h
    · cases h
    · rename_i l k hrec
      obtain ⟨hl, hq, hh⟩ := splitConds_spec hrec
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp [exprsNoLevel, hc, hl], hq, fun db T => ?_⟩
        simp only [holdsAll, hh db T, Bool.and_assoc]
      · split at h
        · rename_i t ht
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨htq, hte⟩ := corrEq_spec (α := α) ht
          refine ⟨hl, ?_, fun db T => ?_⟩
          · intro t' ht'
            rcases List.mem_cons.mp ht' with rfl | ht'
            · exact htq
            · exact hq t' ht'
          · simp only [holdsAll, hh db T, List.all_cons, hte db T []]
            cases isTrue (evalExpr db T [] t.eqE) <;> simp
        · cases h

private theorem eqTrue_step (a b : Option α) (A : Bool) (G F : List (Option α)) :
    (eqTrue a b && (A && decide (G = F))) = ((a.isSome && A) && decide (b :: G = a :: F)) := by
  cases a with
  | none => cases b <;> simp [eqTrue]
  | some x =>
    cases b with
    | none => simp [eqTrue]
    | some y =>
      by_cases hxy : x = y
      · subst hxy; simp [eqTrue]
      · have hyx : y ≠ x := fun h => hxy h.symm
        simp [eqTrue, hxy, hyx]

/-- A conjunction of equalities holds iff every value is present and they agree. -/
private theorem all_eqTrue {β : Type} (xs : List β) (f g : β → Option α) :
    xs.all (fun t => eqTrue (f t) (g t)) =
      (xs.all (fun t => (f t).isSome) && decide (xs.map g = xs.map f)) := by
  induction xs with
  | nil => simp
  | cons t rest ih =>
    simp only [List.all_cons, List.map_cons, ih]
    exact eqTrue_step _ _ _ _ _

private theorem groupBy_filter_key {β δ : Type} [DecidableEq δ] (k : β → δ) (K : δ) (d : β) :
    ∀ (n : Nat) (xs : List β), xs.length ≤ n →
    (groupBy k xs).filter (fun g => decide (k (g.headD d) = K)) =
      if (xs.filter (fun x => decide (k x = K))).isEmpty then []
      else [xs.filter (fun x => decide (k x = K))] := by
  intro n
  induction n with
  | zero =>
    intro xs hl
    cases xs with
    | nil => simp [groupBy_nil]
    | cons => simp at hl
  | succ n ih =>
    intro xs hl
    cases xs with
    | nil => simp [groupBy_nil]
    | cons x xs =>
      rw [groupBy_cons, List.filter_cons]
      have hlen : (xs.filter fun y => !decide (k y = k x)).length ≤ n := by
        simp at hl; exact Nat.le_trans (List.length_filter_le _ _) (by omega)
      rw [ih _ hlen]
      by_cases hK : k x = K
      · subst hK
        have hnil : ((xs.filter fun y => !decide (k y = k x)).filter fun y => decide (k y = k x)) = [] := by
          rw [List.filter_filter]
          apply List.filter_eq_nil_iff.mpr
          intro y _; by_cases h : k y = k x <;> simp [h]
        simp [hnil]
      · have hsame : ((xs.filter fun y => !decide (k y = k x)).filter fun y => decide (k y = K)) =
            xs.filter fun y => decide (k y = K) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro y _
          by_cases h : k y = K
          · have : k y ≠ k x := fun h' => hK (h' ▸ h)
            simp [h, this, Ne.symm hK]
          · simp [h]
        simp [hK, hsame]

private theorem lookupCell_append_none (pre rest : OutRow α) (n : String) (h : ∀ x ∈ pre, x.1 ≠ n) :
    lookupCell (pre ++ rest) n = lookupCell rest n := by
  unfold lookupCell
  rw [List.find?_append, List.find?_eq_none.mpr (fun x hx => by simpa using h x hx)]
  rfl

private theorem lookupCell_cons_self (n : String) (v : Option α) (rest : OutRow α) :
    lookupCell ((n, v) :: rest) n = v := by
  simp [lookupCell]

private theorem zip_lookup (f : Corr → Option α → Bool) (h : Corr → Option α) (tail : OutRow α) :
    ∀ (corr : List Corr) (kns : List String) (pre : OutRow α),
      (∀ x ∈ pre, x.1 ∉ kns) → kns.Nodup → kns.length = corr.length →
      (corr.zip kns).all (fun pr => f pr.1
        (lookupCell (pre ++ ((corr.zip kns).map fun pr => (pr.2, h pr.1)) ++ tail) pr.2)) =
      corr.all (fun t => f t (h t))
  | [], _, _, _, _, _ => by simp
  | t :: rest, [], _, _, _, hl => by simp at hl
  | t :: rest, kn :: kns, pre, hpre, hnd, hl => by
    simp only [List.zip_cons_cons, List.map_cons, List.all_cons]
    have hkn : kn ∉ kns := (List.nodup_cons.mp hnd).1
    have hhead : lookupCell (pre ++ (kn, h t) :: ((rest.zip kns).map fun pr => (pr.2, h pr.1)) ++ tail) kn =
        h t := by
      rw [List.append_assoc, lookupCell_append_none pre _ kn
        (fun x hx hx' => hpre x hx (hx' ▸ List.mem_cons_self ..))]
      exact lookupCell_cons_self kn (h t) _
    have hrest := zip_lookup f h tail rest kns (pre ++ [(kn, h t)])
      (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact fun hm => hpre x hx (List.mem_cons_of_mem _ hm)
        · simp at hx; subst hx; exact hkn)
      (List.nodup_cons.mp hnd).2 (by simpa using hl)
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at hhead hrest ⊢
    rw [hhead, hrest]

private theorem evalItem_countLateral (db : Tables α) (lv : Level α) (name v : String)
    (F : List From) (conds : List Expr) :
    evalItem db [] lv (countLateral name v F conds) =
      [lookupCell [(name, some (Scalar.ofNat
        ((evalFroms db [lv] F [[]]).filter fun c => holdsAll db ([lv] ++ [c]) conds).length))]] := by
  simp [countLateral, evalItem, evalSelect, evalFroms, evalItems, evalExpr, holdsAll, window,
    orderRows_nil₀, lookupCol, lookupCell]

private theorem evalItems_append (db : Tables α) (T : Stack α) (g : List (Level α)) :
    ∀ xs ys : List (Expr × String), evalItems db T g (xs ++ ys) = evalItems db T g xs ++ evalItems db T g ys
  | [], _ => rfl
  | (_, _) :: rest, ys => by simp [evalItems, evalItems_append db T g rest ys]

private theorem evalItems_keyItems (db : Tables α) (T : Stack α) (g : List (Level α)) :
    ∀ (corr : List Corr) (kns : List String),
      evalItems db T g ((corr.zip kns).map fun pr => (pr.1.innerE, pr.2)) =
        (corr.zip kns).map fun pr => (pr.2, lookupCol T 1 pr.1.qi pr.1.ci)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | t :: rest, kn :: kns => by
    simp only [List.zip_cons_cons, List.map_cons, evalItems]
    rw [evalItems_keyItems db T g rest kns]
    simp [Corr.innerE, evalExpr]

private theorem evalKeys_innerE (db : Tables α) (T : Stack α) :
    ∀ corr : List Corr, evalKeys db T (corr.map Corr.innerE) = corr.map fun t => lookupCol T 1 t.qi t.ci
  | [] => rfl
  | t :: rest => by simp [evalKeys, Corr.innerE, evalExpr, evalKeys_innerE db T rest]

private theorem itemsNoLevel_keyItems (name : String) :
    ∀ (corr : List Corr) (kns : List String),
      itemsNoLevel 0 (((corr.zip kns).map fun pr => (pr.1.innerE, pr.2)) ++ [(.countStar, name)]) = true
  | [], _ => rfl
  | _ :: _, [] => rfl
  | t :: rest, kn :: kns => by
    simp only [List.zip_cons_cons, List.map_cons, List.cons_append, itemsNoLevel]
    rw [itemsNoLevel_keyItems name rest kns]
    rfl

private theorem exprsNoLevel_innerE : ∀ corr : List Corr, exprsNoLevel 0 (corr.map Corr.innerE) = true
  | [] => rfl
  | t :: rest => by simp only [List.map_cons, exprsNoLevel, exprsNoLevel_innerE rest, Corr.innerE, Expr.noLevel]; rfl

private theorem groupedCount_noLevel {name : String} {F : List From} {locals : List Expr} {corr : List Corr}
    (hF : fromsNoLevel 0 F = true) (hl : exprsNoLevel 0 locals = true) :
    (groupedCount name F locals corr).noLevel 0 = true := by
  simp only [groupedCount, keyItems, Select.noLevel, optExprsNoLevel, itemsNoLevel_keyItems, hF, hl,
    exprsNoLevel_innerE, Bool.and_self]

/-- Key of an inner row; correlation values of an outer row. -/
def keyOf (lv c : Level α) (corr : List Corr) : List (Option α) :=
  corr.map fun t => lookupCol [lv, c] 1 t.qi t.ci

def ovOf (lv : Level α) (corr : List Corr) : List (Option α) :=
  corr.map fun t => lookupCol [lv] 0 t.qo t.co

private theorem evalSelect_groupedCount (db : Tables α) (lv : Level α) (name : String) (F : List From)
    (locals : List Expr) (corr : List Corr) (hcorr : corr ≠ [])
    (hF : fromsNoLevel 0 F = true) (hl : exprsNoLevel 0 locals = true) :
    evalSelect db [] ((groupedCount name F locals corr).shiftDown 0) =
      (groupBy (fun c => keyOf lv c corr)
          ((evalFroms db [lv] F [[]]).filter fun c => holdsAll db ([lv] ++ [c]) locals)).map fun g =>
        ((corr.zip (keyNames corr.length)).map fun pr => (pr.2, lookupCol [lv, g.headD []] 1 pr.1.qi pr.1.ci)) ++
          [(name, some (Scalar.ofNat g.length))] := by
  have h := evalSelect_shiftDown db (groupedCount name F locals corr) [] [] lv
    (groupedCount_noLevel hF hl)
  simp only [List.nil_append, List.length_nil] at h
  rw [← h]
  obtain ⟨t, ts, rfl⟩ : ∃ t ts, corr = t :: ts := by
    cases corr with
    | nil => exact absurd rfl hcorr
    | cons t ts => exact ⟨t, ts, rfl⟩
  have hkey : (fun c => evalKeys db ([lv] ++ [c]) ((t :: ts).map Corr.innerE)) = fun c => keyOf lv c (t :: ts) := by
    funext c; rw [evalKeys_innerE]; rfl
  simp only [groupedCount, keyItems, evalSelect, List.map_cons, window, orderRows_nil₀, List.drop_zero,
    Bool.false_eq_true, if_false]
  have hkey' : (fun c => evalKeys db ([lv] ++ [c]) (t.innerE :: ts.map Corr.innerE)) =
      fun c => keyOf lv c (t :: ts) := hkey
  rw [hkey', List.map_map]
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_def]
  rw [evalItems_append, evalItems_keyItems]
  simp [evalItems, evalExpr]

private theorem all_congr_mem {β : Type} {l : List β} {f g : β → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem holdsAll_all (db : Tables α) (T : Stack α) :
    ∀ es : List Expr, holdsAll db T es = es.all fun e => isTrue (evalExpr db T [] e)
  | [] => rfl
  | e :: rest => by simp [holdsAll, holdsAll_all db T rest]

private theorem lookupCol_snoc_lt (lv : Level α) (r : Row α) (q : Nat) (c : String) (h : q < lv.length) :
    lookupCol [lv ++ [r]] 0 q c = lookupCol [lv] 0 q c := by
  simp [lookupCol, List.getElem?_append_left h]

private theorem lookupCol_snoc_self (lv : Level α) (r : Row α) (c : String) :
    lookupCol [lv ++ [r]] 0 lv.length c = r c := by
  simp [lookupCol]

private theorem joinOn_eval (db : Tables α) (lv : Level α) (r : Row α) (corr : List Corr)
    (hq : ∀ t ∈ corr, t.qo < lv.length) :
    isTrue (evalExpr db [lv ++ [r]] [] (joinOn lv.length corr)) =
      (corr.zip (keyNames corr.length)).all fun pr => eqTrue (lookupCol [lv] 0 pr.1.qo pr.1.co) (r pr.2) := by
  rw [joinOn, ← holdsAll_conjE, holdsAll_all, List.all_map]
  apply all_congr_mem
  intro pr hpr
  have hlt := hq pr.1 (List.of_mem_zip hpr).1
  simp only [Function.comp_def, Corr.outerE, evalExpr, isTrue_cmp_eq, lookupCol_snoc_lt lv r _ _ hlt,
    lookupCol_snoc_self]

private theorem lookupCell_single_ne (name c : String) (x : Option α) (h : c ≠ name) :
    lookupCell [(name, x)] c = none := by
  simp [lookupCell, Ne.symm h]

private theorem count_row (db : Tables α) (name v : String) (F : List From) (conds locals : List Expr)
    (corr : List Corr) (lv : Level α) (hsplit : splitConds lv.length conds = some (locals, corr))
    (hcorr : corr ≠ []) (hF : fromsNoLevel 0 F = true) (hnd : (keyNames corr.length ++ [name]).Nodup) :
    Forall2 (LevRel lv.length name)
      ((evalItem db [] lv (countLateral name v F conds)).map fun row => lv ++ [row])
      (if ((crossItems db [] [.derived ((groupedCount name F locals corr).shiftDown 0)] [lv]).filter
            fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] (joinOn lv.length corr))).isEmpty
       then [lv ++ [Item.derived ((groupedCount name F locals corr).shiftDown 0)].map fun _ => nullRow]
       else (crossItems db [] [.derived ((groupedCount name F locals corr).shiftDown 0)] [lv]).filter
            fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] (joinOn lv.length corr))) := by
  obtain ⟨hl, hq, hh⟩ := splitConds_spec (α := α) hsplit
  have hknd : (keyNames corr.length).Nodup := (List.pairwise_append.mp hnd).1
  have hkname : name ∉ keyNames corr.length := fun hm =>
    (List.pairwise_append.mp hnd).2.2 name hm name (List.mem_singleton_self name) rfl
  have hkl : (keyNames corr.length).length = corr.length := by simp [keyNames]
  -- The match predicate on an inner row.
  let M : Level α → Bool := fun c =>
    corr.all (fun t => (lookupCol [lv] 0 t.qo t.co).isSome) && decide (keyOf lv c corr = ovOf lv corr)
  let kept := (evalFroms db [lv] F [[]]).filter fun c => holdsAll db ([lv] ++ [c]) locals
  have hold : ((evalFroms db [lv] F [[]]).filter fun c => holdsAll db ([lv] ++ [c]) conds) = kept.filter M := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro c _
    rw [hh db, Bool.and_comm]
    congr 1
    have h1 : (fun t : Corr => isTrue (evalExpr db ([lv] ++ [c]) [] t.eqE)) =
        fun t => eqTrue (lookupCol [lv] 0 t.qo t.co) (lookupCol [lv, c] 1 t.qi t.ci) := by
      funext t
      simp only [Corr.eqE, Corr.outerE, Corr.innerE, evalExpr, isTrue_cmp_eq]
      rfl
    rw [h1, all_eqTrue]
    rfl
  -- The left-join side: one candidate row per group, kept when its key matches.
  let rowOf : List (Level α) → OutRow α := fun g =>
    ((corr.zip (keyNames corr.length)).map fun pr => (pr.2, lookupCol [lv, g.headD []] 1 pr.1.qi pr.1.ci)) ++
      [(name, some (Scalar.ofNat g.length))]
  have hcross : crossItems db [] [.derived ((groupedCount name F locals corr).shiftDown 0)] [lv] =
      (groupBy (fun c => keyOf lv c corr) kept).map fun g => lv ++ [lookupCell (rowOf g)] := by
    simp only [crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil, evalItem,
      evalSelect_groupedCount db lv name F locals corr hcorr hF hl, List.map_map]
    rfl
  have hpred : ∀ g : List (Level α),
      isTrue (evalExpr db ([] ++ [lv ++ [lookupCell (rowOf g)]]) [] (joinOn lv.length corr)) = M (g.headD []) := by
    intro g
    rw [List.nil_append, joinOn_eval db lv _ corr hq]
    have hz := zip_lookup (fun t x => eqTrue (lookupCol [lv] 0 t.qo t.co) x)
      (fun t => lookupCol [lv, g.headD []] 1 t.qi t.ci) [(name, some (Scalar.ofNat g.length))]
      corr (keyNames corr.length) [] (by simp) hknd hkl
    simp only [List.nil_append] at hz
    rw [hz, all_eqTrue]
    rfl
  have hms : ((crossItems db [] [.derived ((groupedCount name F locals corr).shiftDown 0)] [lv]).filter
        fun lv' => isTrue (evalExpr db ([] ++ [lv']) [] (joinOn lv.length corr))) =
      ((groupBy (fun c => keyOf lv c corr) kept).filter fun g => M (g.headD [])).map
        fun g => lv ++ [lookupCell (rowOf g)] := by
    rw [hcross, List.filter_map]
    congr 1
    apply List.filter_congr
    intro g _
    exact hpred g
  have hname : ∀ g, lookupCell (rowOf g) name = some (Scalar.ofNat g.length) := by
    intro g
    rw [lookupCell_append_none _ _ name]
    · exact lookupCell_cons_self name _ []
    · intro x hx hxn
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
      exact hkname (hxn ▸ (List.of_mem_zip hpr).2)
  -- A row with count `n` against a NULL-padded row.
  have hnull : ∀ n, n = 0 → Forall2 (LevRel lv.length name)
      [lv ++ [lookupCell [(name, some (Scalar.ofNat n))]]] [lv ++ [Item.derived ((groupedCount name F locals corr).shiftDown 0)].map fun _ => nullRow] := by
    intro n hn
    subst hn
    refine .cons ⟨lv, [], lookupCell [(name, some (Scalar.ofNat 0))], nullRow, rfl, (List.append_nil _).symm, (List.append_nil _).symm, ?_, ?_⟩ .nil
    · simp [lookupCell, nullRow]
    · intro c hc; exact lookupCell_single_ne name c _ hc
  rw [evalItem_countLateral, hold, hms]
  simp only [List.map_cons, List.map_nil]
  by_cases hall : corr.all (fun t => (lookupCol [lv] 0 t.qo t.co).isSome) = true
  · let K := ovOf lv corr
    have hM : ∀ c, M c = decide (keyOf lv c corr = K) := by intro c; simp [M, hall, K]
    have hgk := groupBy_filter_key (fun c => keyOf lv c corr) K [] kept.length kept (Nat.le_refl _)
    have hfilt : (groupBy (fun c => keyOf lv c corr) kept).filter (fun g => M (g.headD [])) =
        (groupBy (fun c => keyOf lv c corr) kept).filter (fun g => decide (keyOf lv (g.headD []) corr = K)) :=
      List.filter_congr fun g _ => hM _
    have hkeptM : kept.filter M = kept.filter (fun c => decide (keyOf lv c corr = K)) :=
      List.filter_congr fun c _ => hM c
    rw [hfilt, hgk, hkeptM]
    by_cases hY : (kept.filter fun c => decide (keyOf lv c corr = K)).isEmpty = true
    · simp only [hY, if_true, List.map_nil, List.isEmpty_nil]
      exact hnull _ (by simpa using hY)
    · simp only [hY, Bool.false_eq_true, if_false, List.map_cons, List.map_nil, List.isEmpty_cons]
      refine .cons ⟨lv, [], _, _, rfl, (List.append_nil _).symm, (List.append_nil _).symm, ?_, ?_⟩ .nil
      · rw [hname]; simp [lookupCell]
      · intro c hc; exact lookupCell_single_ne name c _ hc
  · have hM : ∀ c, M c = false := by intro c; simp [M, hall]
    have hfilt : (groupBy (fun c => keyOf lv c corr) kept).filter (fun g => M (g.headD [])) = [] :=
      List.filter_eq_nil_iff.mpr fun g _ => by simp [hM]
    have hkeptM : kept.filter M = [] := List.filter_eq_nil_iff.mpr fun c _ => by simp [hM]
    rw [hfilt, hkeptM]
    simp only [List.map_nil, List.isEmpty_nil, if_true, List.length_nil]
    exact hnull 0 rfl

private theorem holdsAll_substCnt (db : Tables α) {p : Nat} {name : String} {a b : Level α}
    (hab : LevRel p name a b) : ∀ fs : List Expr, exprsFlat fs = true →
      holdsAll db [b] (exprsSubstCnt p name fs) = holdsAll db [a] fs
  | [], _ => rfl
  | e :: rest, hf => by
    simp only [exprsFlat, Bool.and_eq_true] at hf
    simp only [exprsSubstCnt, holdsAll, evalExpr_substCnt db hf.1 hab .nil, holdsAll_substCnt db hab rest hf.2]

private theorem evalKeys_substCnt (db : Tables α) {p : Nat} {name : String} {a b : Level α}
    (hab : LevRel p name a b) : ∀ ks : List Expr, exprsFlat ks = true →
      evalKeys db [b] (exprsSubstCnt p name ks) = evalKeys db [a] ks
  | [], _ => rfl
  | e :: rest, hf => by
    simp only [exprsFlat, Bool.and_eq_true] at hf
    simp only [exprsSubstCnt, evalKeys, evalExpr_substCnt db hf.1 hab .nil, evalKeys_substCnt db hab rest hf.2]

private theorem evalItems_substCnt (db : Tables α) {p : Nat} {name : String} {a b : Level α}
    {ga gb : List (Level α)} (hab : LevRel p name a b) (hg : Forall2 (LevRel p name) ga gb) :
    ∀ its : List (Expr × String), its.all (fun it => it.1.flat) = true →
      evalItems db [b] gb (its.map fun it => (it.1.substCnt p name, it.2)) = evalItems db [a] ga its
  | [], _ => rfl
  | (e, n) :: rest, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    simp only [List.map_cons, evalItems, evalExpr_substCnt db hf.1 hab hg,
      evalItems_substCnt db hab hg rest hf.2]

private theorem evalItems_substCnt_empty (db : Tables α) {p : Nat} {name : String} :
    ∀ its : List (Expr × String), its.all (fun it => it.1.noBareCol p) = true →
      evalItems db [[]] [] (its.map fun it => (it.1.substCnt p name, it.2)) = evalItems db [[]] [] its
  | [], _ => rfl
  | (e, n) :: rest, hf => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    simp only [List.map_cons, evalItems, evalExpr_substCnt_empty db hf.1,
      evalItems_substCnt_empty db rest hf.2]

private theorem groupBy_ne_nil {β δ : Type} [DecidableEq δ] (k : β → δ) :
    ∀ (n : Nat) (l : List β), l.length ≤ n → ∀ g ∈ groupBy k l, g ≠ []
  | 0, [], _, g, hg => by rw [groupBy_nil] at hg; cases hg
  | 0, _ :: _, hl, _, _ => by simp at hl
  | _ + 1, [], _, g, hg => by rw [groupBy_nil] at hg; cases hg
  | n + 1, x :: xs, hl, g, hg => by
    rw [groupBy_cons] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · simp
    · exact groupBy_ne_nil k n _ (by simp at hl; exact Nat.le_trans (List.length_filter_le _ _) (by omega)) g hg

private theorem Forall2_flatMap_same {β γ : Type} {R : γ → γ → Prop} {f g : β → List γ} :
    ∀ {xs : List β}, (∀ x ∈ xs, Forall2 R (f x) (g x)) → Forall2 R (xs.flatMap f) (xs.flatMap g)
  | [], _ => .nil
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact Forall2.append (h x (List.mem_cons_self ..)) (Forall2_flatMap_same fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The COUNT decorrelation is exact** at any `FROM` position `L ++ [.item (countLateral ...)] ++ R`. -/
theorem evalSelect_countRewrite (db : Tables α) (d : Bool) (items : List (Expr × String))
    (L R : List From) (name v : String) (F : List From) (conds locals : List Expr) (corr : List Corr)
    (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (hsplit : splitConds (width L) conds = some (locals, corr)) (hcorr : corr ≠ [])
    (hF : fromsNoLevel 0 F = true) (hR : fromsNoColTop (width L) R = true)
    (hnd : (keyNames corr.length ++ [name]).Nodup)
    (hitems : items.all (fun it => it.1.flat) = true) (hfilter : exprsFlat filter = true)
    (hgrp : optFlat (width L) items grp = true) :
    evalSelect db [] (.mk d (items.map fun it => (it.1.substCnt (width L) name, it.2))
        (L ++ [.leftJoin [.derived ((groupedCount name F locals corr).shiftDown 0)] (joinOn (width L) corr)] ++ R)
        (exprsSubstCnt (width L) name filter) (grp.map (exprsSubstCnt (width L) name)) ord off lim) =
    evalSelect db [] (.mk d items (L ++ [.item (countLateral name v F conds)] ++ R) filter grp ord off lim) := by
  -- Joined rows correspond one-to-one after `L`, the rewritten entry, and the suffix `R`.
  have hmid : Forall2 (LevRel (width L) name)
      (evalFroms db [] (L ++ [.item (countLateral name v F conds)]) [[]])
      (evalFroms db [] (L ++ [.leftJoin [.derived ((groupedCount name F locals corr).shiftDown 0)]
        (joinOn (width L) corr)]) [[]]) := by
    rw [evalFroms_append, evalFroms_append]
    simp only [evalFroms]
    apply Forall2_flatMap_same
    intro lv hlv
    obtain ⟨ext, hext, hlen⟩ := evalFroms_prefix db [] L [] lv hlv
    have hl : lv.length = width L := by rw [hext, List.nil_append, hlen]
    rw [← hl] at hsplit ⊢
    exact count_row db name v F conds locals corr lv hsplit hcorr hF hnd
  have hrows : Forall2 (LevRel (width L) name)
      (evalFroms db [] (L ++ [.item (countLateral name v F conds)] ++ R) [[]])
      (evalFroms db [] (L ++ [.leftJoin [.derived ((groupedCount name F locals corr).shiftDown 0)]
        (joinOn (width L) corr)] ++ R) [[]]) := by
    have ha := evalFroms_append db [] (L ++ [.item (countLateral name v F conds)]) R [[]]
    have hb := evalFroms_append db [] (L ++ [.leftJoin [.derived ((groupedCount name F locals corr).shiftDown 0)]
      (joinOn (width L) corr)]) R [[]]
    rw [ha, hb]
    exact evalFroms_top_noCol db R hR hmid
  have hkept := Forall2.filter (p := fun lv => holdsAll db ([] ++ [lv]) filter)
    (q := fun lv => holdsAll db ([] ++ [lv]) (exprsSubstCnt (width L) name filter))
    (fun a b hab => (holdsAll_substCnt db hab filter hfilter).symm) hrows
  rcases grp with _ | _ | ⟨k, ks⟩
  · unfold evalSelect
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    simp only [Option.map, List.map_map]
    exact (Forall2.map_eq' (R := LevRel (width L) name) (fun a b hab =>
      (evalItems_substCnt db hab (.cons hab .nil) items hitems).symm) hkept).symm
  · unfold evalSelect
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    simp only [Option.map, exprsSubstCnt, List.nil_append]
    simp only [List.nil_append] at hkept
    generalize hk1 : (evalFroms db [] (L ++ [.item (countLateral name v F conds)] ++ R) [[]]).filter
      (fun lv => holdsAll db [lv] filter) = k1 at hkept ⊢
    generalize hk2 : (evalFroms db [] (L ++ [.leftJoin [.derived ((groupedCount name F locals corr).shiftDown 0)]
      (joinOn (width L) corr)] ++ R) [[]]).filter
      (fun lv => holdsAll db [lv] (exprsSubstCnt (width L) name filter)) = k2 at hkept ⊢
    cases hkept with
    | nil =>
      simp only [List.headD, List.map_cons, List.map_nil, List.nil_append]
      congr 1
      exact evalItems_substCnt_empty db items hgrp
    | cons hab hrest =>
      simp only [List.headD, List.map_cons, List.map_nil, List.nil_append]
      congr 1
      exact evalItems_substCnt db hab (.cons hab hrest) items hitems
  · simp only [Option.map, exprsSubstCnt]
    unfold evalSelect
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    simp only [optFlat] at hgrp
    simp only [List.map_map]
    have hks : exprsFlat (k :: ks) = true := hgrp
    have hg := Forall2.groupBy (kG := fun cur => evalKeys db ([] ++ [cur]) (k :: ks))
      (kS := fun cur => evalKeys db ([] ++ [cur]) (exprsSubstCnt (width L) name (k :: ks)))
      (fun a b c e hab hce => by
        simp only [List.nil_append, evalKeys_substCnt db hab _ hks, evalKeys_substCnt db hce _ hks])
      _ (Nat.le_refl _) hkept
    have hg' := hg.imp_mem fun gO gN hmem hrel => And.intro hrel
      (groupBy_ne_nil _ _ _ (Nat.le_refl _) gN hmem)
    refine (Forall2.map_eq' (fun gO gN hrel => ?_) hg').symm
    obtain ⟨hrel, hne⟩ := hrel
    cases hrel with
    | nil => exact absurd rfl hne
    | cons hab hrest =>
      simp only [Function.comp_def, List.headD_cons, List.nil_append]
      exact (evalItems_substCnt db hab (.cons hab hrest) items hitems).symm

private theorem findSome?_some {β γ : Type} {f : β → Option γ} {y : γ} :
    ∀ {xs : List β}, xs.findSome? f = some y → ∃ x ∈ xs, f x = some y
  | [], h => by simp at h
  | x :: xs, h => by
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | none =>
      rw [hx] at h
      obtain ⟨z, hz, hfz⟩ := findSome?_some h
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
    | some v =>
      rw [hx] at h
      cases h
      exact ⟨x, List.mem_cons_self .., hx⟩

theorem tryCountSplit_sound (db : Tables α) {d items filter grp ord off lim L i R q'}
    (h : tryCountSplit d items filter grp ord off lim L i R = some q') :
    evalSelect db [] q' = evalSelect db [] (.mk d items (L ++ [.item i] ++ R) filter grp ord off lim) := by
  unfold tryCountSplit at h
  split at h
  · cases h
  rename_i name v F conds hm
  try simp only at h
  split at h
  · cases h
  rename_i locals corr hsplit
  split at h
  · rename_i hok
    cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hcorr, hF⟩, hR⟩, hnd⟩, hitems⟩, hfilter⟩, hgrp⟩ := hok
    rw [matchCountLateral_eq hm]
    exact evalSelect_countRewrite db d items L R name v F conds locals corr filter grp ord off lim
      hsplit hcorr hF hR hnd hitems hfilter hgrp
  · cases h

theorem tryCountSplit_outputNames {d items filter grp ord off lim L i R q'}
    (h : tryCountSplit d items filter grp ord off lim L i R = some q') :
    q'.outputNames = items.map Prod.snd := by
  unfold tryCountSplit at h
  split at h
  · cases h
  try simp only at h
  split at h
  · cases h
  split at h
  · cases h; simp [Select.outputNames]
  · cases h

theorem countRewriteStep_sound (db : Tables α) :
    ∀ {q q' : Select}, countRewriteStep q = some q' → evalSelect db [] q' = evalSelect db [] q
  | .unionAll .., _, h => by simp [countRewriteStep] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [countRewriteStep] at h
    obtain ⟨⟨L, i, R⟩, hmem, htry⟩ := findSome?_some h
    rw [itemSplits_spec hmem]
    exact tryCountSplit_sound db htry

theorem countRewriteStep_outputNames :
    ∀ {q q' : Select}, countRewriteStep q = some q' → q'.outputNames = q.outputNames
  | .unionAll .., _, h => by simp [countRewriteStep] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [countRewriteStep] at h
    obtain ⟨⟨L, i, R⟩, _, htry⟩ := findSome?_some h
    exact tryCountSplit_outputNames htry

theorem countRewriteIter_sound (db : Tables α) : ∀ (n : Nat) (q : Select),
    evalSelect db [] (countRewriteIter n q) = evalSelect db [] q
  | 0, _ => rfl
  | n + 1, q => by
    unfold countRewriteIter
    cases h : countRewriteStep q with
    | none => rfl
    | some q' => rw [countRewriteIter_sound db n q', countRewriteStep_sound db h]

theorem countRewriteIter_outputNames : ∀ (n : Nat) (q : Select),
    (countRewriteIter n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold countRewriteIter
    cases h : countRewriteStep q with
    | none => rfl
    | some q' => rw [countRewriteIter_outputNames n q', countRewriteStep_outputNames h]

private theorem countDecorrelateItems_map_nullRow :
    ∀ is : List Item, (countDecorrelateItems is).map (fun _ => nullRow (α := α)) =
      is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | .derived _ :: rest => by simp [countDecorrelateItems, countDecorrelateItems_map_nullRow rest]
  | .table _ :: rest => by simp [countDecorrelateItems, countDecorrelateItems_map_nullRow rest]
  | .lateral _ :: rest => by simp [countDecorrelateItems, countDecorrelateItems_map_nullRow rest]
  | .unnest _ :: rest => by simp [countDecorrelateItems, countDecorrelateItems_map_nullRow rest]
  | .recTrail .. :: rest => by simp [countDecorrelateItems, countDecorrelateItems_map_nullRow rest]
  | .magicRecTrail .. :: rest => by simp [countDecorrelateItems, countDecorrelateItems_map_nullRow rest]

private def CountDecP (db : Tables α) (n : Nat) : Prop :=
  (∀ q : Select, sizeOf q ≤ n → evalSelect db [] (countDecorrelate q) = evalSelect db [] q) ∧
  (∀ (fs : List From) (acc : List (Level α)), sizeOf fs ≤ n →
    evalFroms db [] (countDecorrelateFroms fs) acc = evalFroms db [] fs acc) ∧
  (∀ (is : List Item) (acc : List (Level α)), sizeOf is ≤ n →
    crossItems db [] (countDecorrelateItems is) acc = crossItems db [] is acc)

private theorem countDecorrelate_aux (db : Tables α) : ∀ n, CountDecP db n := fun n =>
  Nat.strongRecOn (motive := CountDecP db) n fun n ih => by
    have ihQ := fun {m} (hm : m < n) => (ih m hm).1
    have ihF := fun {m} (hm : m < n) => (ih m hm).2.1
    have ihI := fun {m} (hm : m < n) => (ih m hm).2.2
    refine ⟨?_, ?_, ?_⟩
    · intro q hsz
      cases q with
      | unionAll names a b =>
        simp only [countDecorrelate, evalSelect,
          ihQ (by simp at hsz; omega) a (Nat.le_refl _),
          ihQ (by simp at hsz; omega) b (Nat.le_refl _)]
      | mk d items froms filter grp ord off lim =>
        simp only [countDecorrelate]
        rw [countRewriteIter_sound db froms.length]
        apply evalSelect_mk_congr db [] [] d items items (countDecorrelateFroms froms) froms
          filter filter grp grp ord off lim
        · rw [ihF (by simp at hsz; omega) froms [[]] (Nat.le_refl _)]
        · intro _; rfl
        · intro _; rfl
    · intro fs acc hsz
      cases fs with
      | nil => rfl
      | cons f rest =>
        cases f with
        | item i =>
          cases i with
          | derived q =>
            simp only [countDecorrelateFroms, evalFroms]
            rw [ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)]
            congr 1
            apply flatMap_congr_mem
            intro lv _
            simp only [evalItem, ihQ (by simp at hsz; omega) q (Nat.le_refl _)]
          | table _ =>
            simp only [countDecorrelateFroms, evalFroms]
            exact ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)
          | lateral _ =>
            simp only [countDecorrelateFroms, evalFroms]
            exact ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)
          | unnest _ =>
            simp only [countDecorrelateFroms, evalFroms]
            exact ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)
          | recTrail _ _ _ _ _ _ _ _ _ _ _ _ =>
            simp only [countDecorrelateFroms, evalFroms]
            exact ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)
          | magicRecTrail _ _ _ _ _ _ _ _ _ _ =>
            simp only [countDecorrelateFroms, evalFroms]
            exact ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)
        | leftJoin is on =>
          simp only [countDecorrelateFroms, evalFroms]
          rw [ihF (by simp at hsz; omega) rest _ (Nat.le_refl _)]
          congr 1
          apply flatMap_congr_mem
          intro lv _
          rw [ihI (by simp at hsz; omega) is [lv] (Nat.le_refl _), countDecorrelateItems_map_nullRow]
    · intro is acc hsz
      cases is with
      | nil => rfl
      | cons i rest =>
        cases i with
        | derived q =>
          simp only [countDecorrelateItems, crossItems]
          rw [ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)]
          congr 1
          apply flatMap_congr_mem
          intro lv _
          simp only [evalItem, ihQ (by simp at hsz; omega) q (Nat.le_refl _)]
        | table _ =>
          simp only [countDecorrelateItems, crossItems]
          exact ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)
        | lateral _ =>
          simp only [countDecorrelateItems, crossItems]
          exact ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)
        | unnest _ =>
          simp only [countDecorrelateItems, crossItems]
          exact ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)
        | recTrail _ _ _ _ _ _ _ _ _ _ _ _ =>
          simp only [countDecorrelateItems, crossItems]
          exact ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)
        | magicRecTrail _ _ _ _ _ _ _ _ _ _ =>
          simp only [countDecorrelateItems, crossItems]
          exact ihI (by simp at hsz; omega) rest _ (Nat.le_refl _)

/-- **`countDecorrelate_sound`**: the COUNT decorrelation pass is exact on every database. -/
theorem countDecorrelate_sound (db : Tables α) (q : Query) :
    evalQuery db (countDecorrelate q) = evalQuery db q :=
  (countDecorrelate_aux db (sizeOf q)).1 q (Nat.le_refl _)

theorem countDecorrelate_outputNames : ∀ q : Query, (countDecorrelate q).outputNames = q.outputNames
  | .unionAll .. => rfl
  | .mk d items froms filter grp ord off lim => by
    simp only [countDecorrelate]
    rw [countRewriteIter_outputNames]
    rfl

end Sound

end CypherLean.Sql
