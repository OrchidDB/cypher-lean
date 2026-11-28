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

/-- Outer rows that agree before position `p` and are related at `p`. -/
def LevRel (p : Nat) (name : String) (a b : Level α) : Prop :=
  ∃ lv ro rn, lv.length = p ∧ a = lv ++ [ro] ∧ b = lv ++ [rn] ∧ CellRel name ro rn

private theorem getElem?_snoc_ne {β : Type} (lv : List β) (x y : β) (q : Nat) (h : q ≠ lv.length) :
    (lv ++ [x])[q]? = (lv ++ [y])[q]? := by
  by_cases hq : q < lv.length
  · rw [List.getElem?_append_left hq, List.getElem?_append_left hq]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have : q - lv.length ≠ 0 := by omega
    simp [List.getElem?_cons, this]

private theorem lookupCol_rel {p : Nat} {name : String} {a b : Level α} (h : LevRel p name a b)
    (l q : Nat) (c : String) (hne : ¬ (l = 0 ∧ q = p)) :
    lookupCol [b] l q c = lookupCol [a] l q c := by
  obtain ⟨lv, ro, rn, hl, rfl, rfl, _⟩ := h
  unfold lookupCol
  cases l with
  | zero =>
    have hq : q ≠ lv.length := by omega
    simp only [List.getElem?_cons_zero]
    rw [getElem?_snoc_ne lv rn ro q hq]
  | succ l => simp

private theorem isTrue_ofBool (b : Bool) : isTrue (some (Scalar.ofBool b) : Option α) = b := by
  simp [isTrue, truthOf, Scalar.truth_ofBool]

private theorem eval_zeroCol {p : Nat} {name : String} {a b : Level α} (h : LevRel p name a b)
    (db : Tables α) (gb : List (Level α)) :
    evalExpr db [b] gb (zeroCol p name) = lookupCol [a] 0 p name := by
  obtain ⟨lv, ro, rn, hl, rfl, rfl, hc, _⟩ := h
  have hb : lookupCol [lv ++ [rn]] 0 p name = rn name := by
    simp [lookupCol, ← hl]
  have ha : lookupCol [lv ++ [ro]] 0 p name = ro name := by
    simp [lookupCol, ← hl]
  simp only [zeroCol, evalExpr, evalArms, caseCell, hb, ha, hc, isTrue_ofBool, Scalar.ofLit_zero]
  cases rn name <;> rfl

private theorem lookupCol_other {p : Nat} {name : String} {a b : Level α} (h : LevRel p name a b)
    (c : String) (hc : c ≠ name) : lookupCol [a] 0 p c = none := by
  obtain ⟨lv, ro, rn, hl, rfl, rfl, _, hn⟩ := h
  simp [lookupCol, ← hl, hn c hc]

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

/-- Split off the last FROM entry when it is a plain item. -/
def lastItem (froms : List From) : Option (List From × Item) :=
  match froms.reverse with
  | .item i :: rev => some (rev.reverse, i)
  | _ => none

theorem lastItem_eq {froms L i} (h : lastItem froms = some (L, i)) : froms = L ++ [.item i] := by
  unfold lastItem at h
  split at h
  · rename_i i' rev hrev
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := congrArg List.reverse hrev
    simpa using this
  · cases h

def optFlat : Option (List Expr) → Bool
  | none => true
  | some [] => false
  | some ks => exprsFlat ks

/-- Rewrite one top-level `SELECT`, if it ends in a correlated `COUNT` lateral. -/
def countRewrite : Select → Option Select
  | .mk d items froms filter grp ord off lim =>
    match lastItem froms with
    | none => none
    | some (L, i) =>
      match matchCountLateral i with
      | none => none
      | some (name, _, F, conds) =>
        let p := width L
        match splitConds p conds with
        | none => none
        | some (locals, corr) =>
          if !corr.isEmpty && fromsNoLevel 0 F && decide ((keyNames corr.length ++ [name]).Nodup) &&
              items.all (fun it => it.1.flat) && exprsFlat filter && optFlat grp then
            some (.mk d (items.map fun it => (it.1.substCnt p name, it.2))
              (L ++ [.leftJoin [.derived ((groupedCount name F locals corr).shiftDown 0)] (joinOn p corr)])
              (exprsSubstCnt p name filter) (grp.map (exprsSubstCnt p name)) ord off lim)
          else none
  | .unionAll .. => none

/-- Apply `countRewrite` to the top-level query and every `UNION ALL` branch. -/
def countDecorrelate : Query → Query
  | .unionAll names a b => .unionAll names (countDecorrelate a) (countDecorrelate b)
  | q => (countRewrite q).getD q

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
    refine .cons ⟨lv, _, nullRow, rfl, rfl, rfl, ?_, ?_⟩ .nil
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
      refine .cons ⟨lv, _, _, rfl, rfl, rfl, ?_, ?_⟩ .nil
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

/-- **The COUNT decorrelation is exact** on one top-level `SELECT`. -/
theorem evalSelect_countRewrite (db : Tables α) (d : Bool) (items : List (Expr × String)) (L : List From)
    (name v : String) (F : List From) (conds locals : List Expr) (corr : List Corr)
    (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (hsplit : splitConds (width L) conds = some (locals, corr)) (hcorr : corr ≠ [])
    (hF : fromsNoLevel 0 F = true) (hnd : (keyNames corr.length ++ [name]).Nodup)
    (hitems : items.all (fun it => it.1.flat) = true) (hfilter : exprsFlat filter = true)
    (hgrp : optFlat grp = true) :
    evalSelect db [] (.mk d (items.map fun it => (it.1.substCnt (width L) name, it.2))
        (L ++ [.leftJoin [.derived ((groupedCount name F locals corr).shiftDown 0)] (joinOn (width L) corr)])
        (exprsSubstCnt (width L) name filter) (grp.map (exprsSubstCnt (width L) name)) ord off lim) =
    evalSelect db [] (.mk d items (L ++ [.item (countLateral name v F conds)]) filter grp ord off lim) := by
  -- Joined rows correspond one-to-one.
  have hrows : Forall2 (LevRel (width L) name)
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
  have hkept := Forall2.filter (p := fun lv => holdsAll db ([] ++ [lv]) filter)
    (q := fun lv => holdsAll db ([] ++ [lv]) (exprsSubstCnt (width L) name filter))
    (fun a b hab => (holdsAll_substCnt db hab filter hfilter).symm) hrows
  rcases grp with _ | _ | ⟨k, ks⟩
  · unfold evalSelect
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    simp only [Option.map, List.map_map]
    exact (Forall2.map_eq' (R := LevRel (width L) name) (fun a b hab =>
      (evalItems_substCnt db hab (.cons hab .nil) items hitems).symm) hkept).symm
  · simp [optFlat] at hgrp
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

theorem countRewrite_sound (db : Tables α) :
    ∀ {q q' : Select}, countRewrite q = some q' → evalSelect db [] q' = evalSelect db [] q
  | .unionAll .., _, h => by simp [countRewrite] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [countRewrite] at h
    split at h
    · cases h
    rename_i L i hlast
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
      obtain ⟨⟨⟨⟨⟨hcorr, hF⟩, hnd⟩, hitems⟩, hfilter⟩, hgrp⟩ := hok
      rw [lastItem_eq hlast, matchCountLateral_eq hm]
      exact evalSelect_countRewrite db d items L name v F conds locals corr filter grp ord off lim
        hsplit hcorr hF hnd hitems hfilter hgrp
    · cases h

theorem countRewrite_outputNames :
    ∀ {q q' : Select}, countRewrite q = some q' → q'.outputNames = q.outputNames
  | .unionAll .., _, h => by simp [countRewrite] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [countRewrite] at h
    split at h
    · cases h
    split at h
    · cases h
    try simp only at h
    split at h
    · cases h
    split at h
    · cases h; simp [Select.outputNames]
    · cases h

/-- **`countDecorrelate_sound`**: the COUNT decorrelation pass is exact on every database. -/
theorem countDecorrelate_sound (db : Tables α) : ∀ q : Query,
    evalQuery db (countDecorrelate q) = evalQuery db q
  | .unionAll names a b => by
    have ha := countDecorrelate_sound db a
    have hb := countDecorrelate_sound db b
    simp only [evalQuery] at ha hb
    simp only [countDecorrelate, evalQuery, evalSelect, ha, hb]
  | .mk d items froms filter grp ord off lim => by
    show evalSelect db [] ((countRewrite (.mk d items froms filter grp ord off lim)).getD _) = _
    cases h : countRewrite (.mk d items froms filter grp ord off lim) with
    | none => rfl
    | some q' => exact countRewrite_sound db h

theorem countDecorrelate_outputNames : ∀ q : Query, (countDecorrelate q).outputNames = q.outputNames
  | .unionAll .. => rfl
  | .mk d items froms filter grp ord off lim => by
    show ((countRewrite (.mk d items froms filter grp ord off lim)).getD _).outputNames = _
    cases h : countRewrite (.mk d items froms filter grp ord off lim) with
    | none => rfl
    | some q' => exact countRewrite_outputNames h

end Sound

end CypherLean.Sql
