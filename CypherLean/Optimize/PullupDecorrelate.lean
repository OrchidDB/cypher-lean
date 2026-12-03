import CypherLean.Optimize.Decorrelate
import CypherLean.Optimize.CountDecorrelate
import CypherLean.Proof.Lists

/-!
# Executable, Formally Verified `LATERAL` Filter Pull-Up Decorrelation

Rewrites correlated `CROSS JOIN LATERAL` subqueries of the form:

```sql
FROM L
CROSS JOIN LATERAL (
  SELECT qItems
  FROM qFroms
  WHERE locals AND corrs
) AS t
[, R]
WHERE outerFilter
```

(with `distinct = false`, `groupBy = none`, `orderBy = []`, `offset = 0`, `limit = none`,
and `qFroms` / `qItems` independent of the outer level `lvl`) into a plain uncorrelated
derived table:

```sql
FROM L
CROSS JOIN (
  SELECT qItems, inner_col_0 AS __lk0, …
  FROM qFroms
  WHERE locals
) AS t
[, R]
WHERE outerFilter AND lifted(corrs)
```

where every inner column reference `(lvl + 1, qi, ci)` in `corrs` is projected as a fresh
column `__lk_i` and replaced by `(lvl, width L, "__lk_i")` in the outer `WHERE`.

This runs bottom-up at **every** nesting level `lvl`, so nested `LATERAL` chains such as
bounded variable-length hops (`walkQ` for `*1..1`, `*2..2`, and inside `*1..3`) are
unnested from the inside out.

`pullupDecorrelate_sound` proves exact preservation of rows, multiplicities, NULLs, and
order on every database, including when `R` contains `LEFT JOIN`s or further subqueries.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Lifting inner column references from `lvl + 1` to `(lvl, p, alias)` -/

mutual
/-- Plain scalar expression with no subqueries, no aggregates, all levels `≤ lvl + 1`,
and any level-`lvl` column strictly to the left of `p`. -/
def Expr.liftable (lvl p : Nat) : Expr → Bool
  | .col l q _ => decide (l < lvl ∨ (l = lvl ∧ q < p) ∨ l = lvl + 1)
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.liftable lvl p && b.liftable lvl p
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => a.liftable lvl p
  | .caseWhen arms e => armsLiftable lvl p arms && e.liftable lvl p
  | .array xs | .fn _ xs => exprsLiftable lvl p xs
  | .countStar | .agg _ _ | .exists _ | .sub _ => false

def armsLiftable (lvl p : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.liftable lvl p && v.liftable lvl p && armsLiftable lvl p rest

def exprsLiftable (lvl p : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => e.liftable lvl p && exprsLiftable lvl p rest
end

mutual
/-- Collect all `(qi, ci)` column references at level `innerLvl`. -/
def Expr.innerCols (innerLvl : Nat) : Expr → List (Nat × String)
  | .col l q c => if l == innerLvl then [(q, c)] else []
  | .lit _ | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.innerCols innerLvl ++ b.innerCols innerLvl
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => a.innerCols innerLvl
  | .caseWhen arms e => armsInnerCols innerLvl arms ++ e.innerCols innerLvl
  | .array xs | .fn _ xs => exprsInnerCols innerLvl xs
  | .exists _ | .sub _ => []

def armsInnerCols (innerLvl : Nat) : List (Expr × Expr) → List (Nat × String)
  | [] => []
  | (c, v) :: rest => c.innerCols innerLvl ++ v.innerCols innerLvl ++ armsInnerCols innerLvl rest

def exprsInnerCols (innerLvl : Nat) : List Expr → List (Nat × String)
  | [] => []
  | e :: rest => e.innerCols innerLvl ++ exprsInnerCols innerLvl rest
end

/-- Look up the fresh alias assigned to inner column `(q, c)`. -/
def findLiftAlias (pairs : List ((Nat × String) × String)) (q : Nat) (c : String) : Option String :=
  (pairs.find? fun pr => pr.1 == (q, c)).map Prod.snd

mutual
/-- Replace every `.col (lvl + 1) q c` with `.col lvl p alias` according to `pairs`. -/
def Expr.liftInner (lvl p : Nat) (pairs : List ((Nat × String) × String)) : Expr → Expr
  | .col l q c =>
    if l == lvl + 1 then
      match findLiftAlias pairs q c with
      | some alias => .col lvl p alias
      | none => .col l q c
    else .col l q c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (a.liftInner lvl p pairs) (b.liftInner lvl p pairs)
  | .arith op a b => .arith op (a.liftInner lvl p pairs) (b.liftInner lvl p pairs)
  | .and a b => .and (a.liftInner lvl p pairs) (b.liftInner lvl p pairs)
  | .or a b => .or (a.liftInner lvl p pairs) (b.liftInner lvl p pairs)
  | .strPred op a b => .strPred op (a.liftInner lvl p pairs) (b.liftInner lvl p pairs)
  | .not a => .not (a.liftInner lvl p pairs)
  | .isNull a => .isNull (a.liftInner lvl p pairs)
  | .isNotNull a => .isNotNull (a.liftInner lvl p pairs)
  | .size a => .size (a.liftInner lvl p pairs)
  | .abs a => .abs (a.liftInner lvl p pairs)
  | .agg fn a => .agg fn (a.liftInner lvl p pairs)
  | .caseWhen arms e => .caseWhen (armsLiftInner lvl p pairs arms) (e.liftInner lvl p pairs)
  | .array xs => .array (exprsLiftInner lvl p pairs xs)
  | .fn n xs => .fn n (exprsLiftInner lvl p pairs xs)
  | .exists q => .exists q
  | .sub q => .sub q

def armsLiftInner (lvl p : Nat) (pairs : List ((Nat × String) × String)) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (c.liftInner lvl p pairs, v.liftInner lvl p pairs) :: armsLiftInner lvl p pairs rest

def exprsLiftInner (lvl p : Nat) (pairs : List ((Nat × String) × String)) : List Expr → List Expr
  | [] => []
  | e :: rest => e.liftInner lvl p pairs :: exprsLiftInner lvl p pairs rest
end

/-! ## Checking that fresh alias names are unused at `(lvl, p)` -/

abbrev noColNamesPred (lvl pos : Nat) (forbidden : List String) : Nat → Nat → String → Bool :=
  fun l q c => !(l == lvl && q == pos && forbidden.contains c)

/-- True when no expression mentions `(lvl, pos, c)` for any `c ∈ forbidden`. -/
abbrev Expr.noColNames (lvl pos : Nat) (forbidden : List String) (e : Expr) : Bool :=
  e.allCols none (noColNamesPred lvl pos forbidden) 0
abbrev exprsNoColNames (lvl pos : Nat) (forbidden : List String) (xs : List Expr) : Bool :=
  exprsAllCols none (noColNamesPred lvl pos forbidden) 0 xs
abbrev itemsNoColNames (lvl pos : Nat) (forbidden : List String) (its : List (Expr × String)) : Bool :=
  itemsAllCols none (noColNamesPred lvl pos forbidden) 0 its
abbrev Item.noColNames (lvl pos : Nat) (forbidden : List String) (i : Item) : Bool :=
  i.allCols none (noColNamesPred lvl pos forbidden) 0
abbrev itemListNoColNames (lvl pos : Nat) (forbidden : List String) (is : List Item) : Bool :=
  itemListAllCols none (noColNamesPred lvl pos forbidden) 0 is
abbrev fromsNoColNames (lvl pos : Nat) (forbidden : List String) (fs : List From) : Bool :=
  fromsAllCols none (noColNamesPred lvl pos forbidden) 0 fs
abbrev optExprsNoColNames (lvl pos : Nat) (forbidden : List String) (opt : Option (List Expr)) : Bool :=
  optExprsAllCols none (noColNamesPred lvl pos forbidden) 0 opt
abbrev Select.noColNames (lvl pos : Nat) (forbidden : List String) (q : Select) : Bool :=
  q.allCols none (noColNamesPred lvl pos forbidden) 0

/-! ## The rewrite pass -/

def liftNames (n : Nat) : List String := (List.range n).map fun i => s!"__lk{i}"

def liftItems (lvl : Nat) (pairs : List ((Nat × String) × String)) : List (Expr × String) :=
  pairs.map fun pr => (.col (lvl + 1) pr.1.1 pr.1.2, pr.2)

mutual
/-- True when `e` references any ancestor level strictly below `lvl`. -/
def Expr.hasLevelBelow (lvl : Nat) : Expr → Bool
  | .col l _ _ => decide (l < lvl)
  | .lit _ | .countStar => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.hasLevelBelow lvl || b.hasLevelBelow lvl
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => a.hasLevelBelow lvl
  | .caseWhen arms e => armsHasLevelBelow lvl arms || e.hasLevelBelow lvl
  | .array xs | .fn _ xs => exprsHasLevelBelow lvl xs
  | .exists _ | .sub _ => false

def armsHasLevelBelow (lvl : Nat) : List (Expr × Expr) → Bool
  | [] => false
  | (c, v) :: rest => c.hasLevelBelow lvl || v.hasLevelBelow lvl || armsHasLevelBelow lvl rest

def exprsHasLevelBelow (lvl : Nat) : List Expr → Bool
  | [] => false
  | e :: rest => e.hasLevelBelow lvl || exprsHasLevelBelow lvl rest
end

/-- Split `conds` into `(locals, corrs)`: keep `c` local only when it neither references `lvl`
nor is a liftable predicate referencing an ancestor level `< lvl` (so multi-hop trail
inequalities referencing outer hops lift out step-by-step). -/
def splitLocalCorr (lvl p : Nat) : List Expr → List Expr × List Expr
  | [] => ([], [])
  | c :: cs =>
    let (ls, ks) := splitLocalCorr lvl p cs
    if c.noLevel lvl && (!c.hasLevelBelow lvl || !c.liftable lvl p) then (c :: ls, ks) else (ls, c :: ks)

/-- Try pulling up correlated `WHERE` filters from a plain `LATERAL` at split `(L, i, R)`
of a `SELECT` at nesting level `lvl`. -/
def tryPullupSplit (lvl : Nat) (d : Bool) (items : List (Expr × String)) (filter : List Expr)
    (grp : Option (List Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat) (L : List From) (i : Item) (R : List From) : Option Select :=
  match i with
  | .lateral (.mk false qItems qFroms qConds none [] 0 none) =>
    let p := width L
    let (locals, corrs) := splitLocalCorr lvl p qConds
    if !corrs.isEmpty && fromsNoLevel lvl qFroms && itemsNoLevel lvl qItems &&
        exprsLiftable lvl p corrs then
      let refs := uniqueBy id (exprsInnerCols (lvl + 1) corrs)
      let aliases := liftNames refs.length
      let pairs := refs.zip aliases
      let qItems' := qItems ++ liftItems lvl pairs
      if decide ((qItems.map Prod.snd ++ aliases).Nodup) &&
          fromsNoColNames lvl p aliases R &&
          itemsNoColNames lvl p aliases items &&
          exprsNoColNames lvl p aliases filter &&
          optExprsNoColNames lvl p aliases grp then
        let qDer := (Select.mk false qItems' qFroms locals none [] 0 none).shiftDown lvl
        let lifted := exprsLiftInner lvl p pairs corrs
        some (.mk d items (L ++ [.item (.derived qDer)] ++ R) (filter ++ lifted) grp ord off lim)
      else none
    else none
  | _ => none

def pullupStep (lvl : Nat) : Select → Option Select
  | .mk d items froms filter grp ord off lim =>
    (itemSplits froms).findSome? fun (L, i, R) =>
      tryPullupSplit lvl d items filter grp ord off lim L i R
  | .unionAll .. => none

def pullupIter (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | n + 1, q => match pullupStep lvl q with
    | some q' => pullupIter lvl n q'
    | none => q

private def pullupSelect (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => pullupIter lvl froms.length q
  | q => q

def Select.pullup (lvl : Nat) (q : Select) : Select :=
  q.transformBottomUp (fun _ i => i) pullupSelect lvl

/-- Top-level correlated `LATERAL` filter pull-up decorrelation pass. -/
def pullupDecorrelate (q : Query) : Query := q.pullup 0

/-! ## Soundness proofs -/

section Sound
variable {α : Type} [Scalar α] [DecidableEq α]

/-! ### Row / stack agreement outside `forbidden` column names at `(lvl, p)` -/

/-- Two rows that agree on every column not in `forbidden`. -/
def RowAgree (forbidden : List String) (ro rn : Row α) : Prop :=
  ∀ c, (!forbidden.contains c) = true → ro c = rn c

/-- Two levels that agree at every position except `p`, where they satisfy `RowAgree forbidden`. -/
def LevAgree (p : Nat) (forbidden : List String) (a b : Level α) : Prop :=
  ∃ pre suf ro rn, pre.length = p ∧ a = pre ++ [ro] ++ suf ∧ b = pre ++ [rn] ++ suf ∧
    RowAgree forbidden ro rn

private theorem LevAgree.append_right {p : Nat} {forb : List String} {a b : Level α}
    (h : LevAgree p forb a b) (ext : Level α) : LevAgree p forb (a ++ ext) (b ++ ext) := by
  obtain ⟨pre, suf, ro, rn, hl, rfl, rfl, hc⟩ := h
  exact ⟨pre, suf ++ ext, ro, rn, hl, by simp [List.append_assoc], by simp [List.append_assoc], hc⟩

/-- Two stacks agreeing everywhere except at level `lvl`, position `p`, where they satisfy `LevAgree`. -/
def StackAgree (lvl p : Nat) (forb : List String) (S1 S2 : Stack α) : Prop :=
  ∃ pre suf a b, pre.length = lvl ∧ S1 = pre ++ [a] ++ suf ∧ S2 = pre ++ [b] ++ suf ∧
    LevAgree p forb a b

private theorem StackAgree.append_right {lvl p : Nat} {forb : List String} {S1 S2 : Stack α}
    (h : StackAgree lvl p forb S1 S2) (lv : Level α) :
    StackAgree lvl p forb (S1 ++ [lv]) (S2 ++ [lv]) := by
  obtain ⟨pre, suf, a, b, hl, rfl, rfl, hab⟩ := h
  exact ⟨pre, suf ++ [lv], a, b, hl, by simp [List.append_assoc], by simp [List.append_assoc], hab⟩

private theorem StackAgree.dropLast_append {lvl p : Nat} {forb : List String} {S1 S2 : Stack α}
    (h : StackAgree lvl p forb S1 S2) (hlv : S1.length > lvl + 1) (lv : Level α) :
    StackAgree lvl p forb (S1.dropLast ++ [lv]) (S2.dropLast ++ [lv]) := by
  obtain ⟨pre, suf, a, b, hl, rfl, rfl, hab⟩ := h
  cases suf with
  | nil => simp [hl] at hlv
  | cons s ss =>
    have hd1 : (pre ++ [a] ++ (s :: ss)).dropLast = pre ++ [a] ++ (s :: ss).dropLast := by
      rw [List.append_assoc, List.dropLast_append_of_ne_nil (by simp)]
      simp [List.append_assoc]
    have hd2 : (pre ++ [b] ++ (s :: ss)).dropLast = pre ++ [b] ++ (s :: ss).dropLast := by
      rw [List.append_assoc, List.dropLast_append_of_ne_nil (by simp)]
      simp [List.append_assoc]
    rw [hd1, hd2]
    exact ⟨pre, (s :: ss).dropLast ++ [lv], a, b, hl, by simp [List.append_assoc], by simp [List.append_assoc], hab⟩

private theorem lookupCol_stackAgree {lvl p : Nat} {forb : List String} {S1 S2 : Stack α}
    (h : StackAgree lvl p forb S1 S2) (l q : Nat) (c : String)
    (hok : (!(l == lvl && q == p && forb.contains c)) = true) :
    lookupCol S2 l q c = lookupCol S1 l q c := by
  obtain ⟨preS, sufS, a, b, hlS, rfl, rfl, hab⟩ := h
  unfold lookupCol
  by_cases hl : l = lvl
  · subst hl
    rw [← hlS, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero]
    obtain ⟨preL, sufL, ro, rn, hlL, rfl, rfl, hrow⟩ := hab
    by_cases hq : q = p
    · subst hq
      rw [← hlL, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero]
      simp only [beq_self_eq_true, Bool.true_and] at hok
      exact (hrow c hok).symm
    · rw [getElem?_mid_ne preL sufL rn ro q (by omega)]
  · rw [getElem?_mid_ne preS sufS b a l (by omega)]

private theorem StackAgree.dropLast_eq {lvl p : Nat} {forb : List String} {S1 S2 : Stack α}
    (h : StackAgree lvl p forb S1 S2) (hlv : S1.length = lvl + 1) :
    S1.dropLast = S2.dropLast ∧ ∃ pre, pre.length = lvl ∧ S1.dropLast = pre := by
  obtain ⟨pre, suf, a, b, hl, rfl, rfl, _⟩ := h
  cases suf with
  | nil =>
    simp only [List.append_nil]
    exact ⟨by simp [List.dropLast_concat], pre, hl, by simp [List.dropLast_concat]⟩
  | cons _ _ =>
    simp [hl] at hlv

private def AgreeRel (lvl p : Nat) (forb : List String) : Nat → Stack α → Stack α → Prop :=
  fun _ S1 S2 => S1 = S2 ∨ StackAgree lvl p forb S1 S2

private theorem agreeRel_push {lvl p : Nat} {forb : List String} (d : Nat) (S1 S2 : Stack α) (lv : Level α)
    (h : AgreeRel lvl p forb d S1 S2) : AgreeRel lvl p forb (nextDepth none d) (S1 ++ [lv]) (S2 ++ [lv]) := by
  rcases h with rfl | hsr
  · exact Or.inl rfl
  · exact Or.inr (hsr.append_right lv)

private theorem agreeRel_stop {lvl p : Nat} {forb : List String} (d : Nat) (S1 S2 : Stack α)
    (_ : AgreeRel lvl p forb d S1 S2) (hst : ((none : Option Nat) == some d) = true) : S1 = S2 := by
  simp at hst

private theorem agreeRel_col {lvl p : Nat} {forb : List String} (d : Nat) (S1 S2 : Stack α)
    (l q : Nat) (c : String) (h : AgreeRel lvl p forb d S1 S2)
    (hok : noColNamesPred lvl p forb l q c = true) :
    lookupCol S2 l q c = lookupCol S1 l q c := by
  rcases h with rfl | hsr
  · rfl
  · exact lookupCol_stackAgree hsr l q c hok

private theorem evalItem_agree (db : Tables α) {S : Stack α} {p : Nat} {forb : List String} {i : Item}
    (hnc : i.noColNames S.length p forb = true) {a b : Level α} (hab : LevAgree p forb a b) :
    evalItem db S b i = evalItem db S a i :=
  evalItem_allCols_congr (R := AgreeRel (α := α) S.length p forb)
    agreeRel_push agreeRel_stop agreeRel_col (d := 0) (Or.inl rfl)
    (Or.inr ⟨S, [], a, b, rfl, (List.append_nil _).symm, (List.append_nil _).symm, hab⟩) i hnc

private theorem crossItems_agree (db : Tables α) (S : Stack α) {p : Nat} {forb : List String} :
    ∀ (is : List Item), itemListNoColNames S.length p forb is = true →
      ∀ {xs ys : List (Level α)}, Forall2 (LevAgree p forb) xs ys →
        Forall2 (LevAgree p forb) (crossItems db S is xs) (crossItems db S is ys)
  | [], _, _, _, h => h
  | i :: rest, hnc, xs, ys, h => by
    simp only [itemListNoColNames, itemListAllCols, Bool.and_eq_true] at hnc
    simp only [crossItems]
    apply crossItems_agree db S rest hnc.2
    refine Forall2.flatMap ?_ h
    intro a b hab
    rw [evalItem_agree db hnc.1 hab]
    exact Forall2.of_map (fun r _ => hab.append_right [r])

theorem evalFroms_agree (db : Tables α) (S : Stack α) {p : Nat} {forb : List String} :
    ∀ (fs : List From), fromsNoColNames S.length p forb fs = true →
      ∀ {xs ys : List (Level α)}, Forall2 (LevAgree p forb) xs ys →
        Forall2 (LevAgree p forb) (evalFroms db S fs xs) (evalFroms db S fs ys)
  | [], _, _, _, h => h
  | .item i :: rest, hnc, xs, ys, h => by
    simp only [fromsNoColNames, fromsAllCols, Bool.and_eq_true] at hnc
    simp only [evalFroms]
    apply evalFroms_agree db S rest hnc.2
    refine Forall2.flatMap ?_ h
    intro a b hab
    rw [evalItem_agree db hnc.1 hab]
    exact Forall2.of_map (fun r _ => hab.append_right [r])
  | .leftJoin is on :: rest, hnc, xs, ys, h => by
    simp only [fromsNoColNames, fromsAllCols, Bool.and_eq_true] at hnc
    simp only [evalFroms]
    apply evalFroms_agree db S rest hnc.2
    refine Forall2.flatMap ?_ h
    intro a b hab
    have hcr := crossItems_agree db S is hnc.1.1 (.cons hab .nil)
    have hfilt := Forall2.filter (p := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
      (q := fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
      (fun u v huv => by
        have hsr : StackAgree S.length p forb (S ++ [u]) (S ++ [v]) :=
          ⟨S, [], u, v, rfl, (List.append_nil _).symm, (List.append_nil _).symm, huv⟩
        exact (congrArg isTrue (evalExpr_allCols_congr (R := AgreeRel (α := α) S.length p forb)
          agreeRel_push agreeRel_stop agreeRel_col (d := 0) (Or.inr hsr) .nil on hnc.1.2)).symm)
      hcr
    generalize hl1 : (crossItems db S is [a]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) = l1 at hfilt ⊢
    generalize hl2 : (crossItems db S is [b]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) = l2 at hfilt ⊢
    cases hfilt with
    | nil =>
      simp only [List.isEmpty_nil, if_true]
      exact .cons (hab.append_right (is.map fun _ => nullRow)) .nil
    | cons hf1 hrest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
      exact .cons hf1 hrest

/-! ### Semantics of `liftInner` and `splitLocalCorr` -/

private theorem splitLocalCorr_spec (db : Tables α) (S : Stack α) (lvl p : Nat) :
    ∀ conds : List Expr,
      let (ls, ks) := splitLocalCorr lvl p conds
      exprsNoLevel lvl ls = true ∧
      holdsAll db S conds = (holdsAll db S ls && holdsAll db S ks)
  | [] => ⟨rfl, rfl⟩
  | c :: cs => by
    have ih := splitLocalCorr_spec db S lvl p cs
    simp only [splitLocalCorr]
    generalize hsp : splitLocalCorr lvl p cs = pr at ih ⊢
    obtain ⟨ls, ks⟩ := pr
    by_cases hc : (c.noLevel lvl && (!c.hasLevelBelow lvl || !c.liftable lvl p)) = true
    · have hno : c.noLevel lvl = true := (Bool.and_eq_true _ _ |>.mp hc).1
      simp only [hc, if_true, exprsNoLevel, exprsAllCols_cons, holdsAll, Bool.and_eq_true]
      exact ⟨⟨hno, ih.1⟩, by rw [ih.2, Bool.and_assoc]⟩
    · simp only [hc, Bool.false_eq_true, if_false, holdsAll]
      refine ⟨ih.1, ?_⟩
      rw [ih.2]
      cases isTrue (evalExpr db S [] c) <;> simp

private theorem findLiftAlias_some_of_mem {refs : List (Nat × String)} {aliases : List String}
    (hlen : aliases.length = refs.length) (hnd : refs.Nodup) {q : Nat} {c : String}
    (hmem : (q, c) ∈ refs) :
    ∃ a, findLiftAlias (refs.zip aliases) q c = some a ∧ ((q, c), a) ∈ refs.zip aliases := by
  induction refs generalizing aliases with
  | nil => cases hmem
  | cons r rs ih =>
    cases aliases with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.zip_cons_cons, findLiftAlias, List.find?_cons]
      by_cases hr : (r == (q, c)) = true
      · have hreq : r = (q, c) := by simpa using hr
        subst hreq
        simp only [hr, Option.map_some]
        exact ⟨a, rfl, List.mem_cons_self ..⟩
      · simp only [hr]
        have hmem' : (q, c) ∈ rs := by
          rcases List.mem_cons.mp hmem with rfl | hm
          · simp at hr
          · exact hm
        obtain ⟨a', hfa, hma⟩ := ih (by simpa using hlen) (List.nodup_cons.mp hnd).2 hmem'
        exact ⟨a', hfa, List.mem_cons_of_mem _ hma⟩

private theorem evalItems_liftItems (db : Tables α) (T : Stack α) (g : List (Level α)) (lvl : Nat) :
    ∀ pairs : List ((Nat × String) × String),
      evalItems db T g (liftItems lvl pairs) =
        pairs.map fun pr => (pr.2, lookupCol T (lvl + 1) pr.1.1 pr.1.2)
  | [] => rfl
  | _ :: rest => by
    simp only [liftItems, List.map_cons, evalItems, evalExpr]
    exact congrArg (_ :: ·) (evalItems_liftItems db T g lvl rest)

private def LiftP (db : Tables α) (S : Stack α) (lv : Level α) (c : Level α) (r : Row α)
    (ext : Level α) (pairs : List ((Nat × String) × String)) (n : Nat) : Prop :=
  (∀ e : Expr, sizeOf e ≤ n → e.liftable S.length lv.length = true →
    (∀ qi ci, (qi, ci) ∈ e.innerCols (S.length + 1) →
      ∃ a, findLiftAlias pairs qi ci = some a ∧ r a = lookupCol (S ++ [lv, c]) (S.length + 1) qi ci) →
    evalExpr db (S ++ [lv ++ [r] ++ ext]) [] (e.liftInner S.length lv.length pairs) =
      evalExpr db (S ++ [lv, c]) [] e) ∧
  (∀ xs : List Expr, sizeOf xs ≤ n → exprsLiftable S.length lv.length xs = true →
    (∀ qi ci, (qi, ci) ∈ exprsInnerCols (S.length + 1) xs →
      ∃ a, findLiftAlias pairs qi ci = some a ∧ r a = lookupCol (S ++ [lv, c]) (S.length + 1) qi ci) →
    evalValues db (S ++ [lv ++ [r] ++ ext]) [] (exprsLiftInner S.length lv.length pairs xs) =
      evalValues db (S ++ [lv, c]) [] xs) ∧
  (∀ arms : List (Expr × Expr), sizeOf arms ≤ n → armsLiftable S.length lv.length arms = true →
    (∀ qi ci, (qi, ci) ∈ armsInnerCols (S.length + 1) arms →
      ∃ a, findLiftAlias pairs qi ci = some a ∧ r a = lookupCol (S ++ [lv, c]) (S.length + 1) qi ci) →
    evalArms db (S ++ [lv ++ [r] ++ ext]) [] (armsLiftInner S.length lv.length pairs arms) =
      evalArms db (S ++ [lv, c]) [] arms)

private theorem lift_aux (db : Tables α) (S : Stack α) (lv c : Level α) (r : Row α)
    (ext : Level α) (pairs : List ((Nat × String) × String)) :
    ∀ n, LiftP db S lv c r ext pairs n := fun n =>
  Nat.strongRecOn (motive := LiftP db S lv c r ext pairs) n fun n ih => by
    have ihE := fun {m} (hm : m < n) => (ih m hm).1
    have ihV := fun {m} (hm : m < n) => (ih m hm).2.1
    have ihA := fun {m} (hm : m < n) => (ih m hm).2.2
    refine ⟨?_, ?_, ?_⟩
    · intro e hsz hlf hcov
      cases e with
      | col l q col =>
        simp only [Expr.liftable, decide_eq_true_eq] at hlf
        simp only [Expr.liftInner]
        rcases hlf with hlt | ⟨rfl, hq⟩ | rfl
        · have hne : (l == S.length + 1) = false := by simp; omega
          simp only [hne, Bool.false_eq_true, if_false, evalExpr, lookupCol,
            List.getElem?_append_left hlt]
        · have hne : (S.length == S.length + 1) = false := by simp
          simp only [hne, Bool.false_eq_true, if_false, evalExpr, lookupCol,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            List.append_assoc, List.getElem?_append_left hq]
        · simp only [beq_self_eq_true, if_true]
          have hmem : (q, col) ∈ (Expr.col (S.length + 1) q col).innerCols (S.length + 1) := by
            simp [Expr.innerCols]
          obtain ⟨a, hfa, hra⟩ := hcov q col hmem
          rw [hfa]
          simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, List.append_assoc,
            List.getElem?_append_right (Nat.le_refl _)]
          simpa [lookupCol] using hra
      | lit _ => rfl
      | countStar => simp [Expr.liftable] at hlf
      | agg _ _ => simp [Expr.liftable] at hlf
      | «exists» _ => simp [Expr.liftable] at hlf
      | sub _ => simp [Expr.liftable] at hlf
      | cmp op x y =>
        simp only [Expr.liftable, Bool.and_eq_true] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf.1
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm])),
          ihE (by simp at hsz; omega) y (Nat.le_refl _) hlf.2
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm]))]
      | arith op x y =>
        simp only [Expr.liftable, Bool.and_eq_true] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf.1
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm])),
          ihE (by simp at hsz; omega) y (Nat.le_refl _) hlf.2
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm]))]
      | and x y =>
        simp only [Expr.liftable, Bool.and_eq_true] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf.1
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm])),
          ihE (by simp at hsz; omega) y (Nat.le_refl _) hlf.2
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm]))]
      | or x y =>
        simp only [Expr.liftable, Bool.and_eq_true] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf.1
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm])),
          ihE (by simp at hsz; omega) y (Nat.le_refl _) hlf.2
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm]))]
      | strPred op x y =>
        simp only [Expr.liftable, Bool.and_eq_true] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf.1
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm])),
          ihE (by simp at hsz; omega) y (Nat.le_refl _) hlf.2
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm]))]
      | not x =>
        simp only [Expr.liftable] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf hcov]
      | isNull x =>
        simp only [Expr.liftable] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf hcov]
      | isNotNull x =>
        simp only [Expr.liftable] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf hcov]
      | size x =>
        simp only [Expr.liftable] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf hcov]
      | abs x =>
        simp only [Expr.liftable] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf hcov]
      | caseWhen arms d =>
        simp only [Expr.liftable, Bool.and_eq_true] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihA (by simp at hsz; omega) arms (Nat.le_refl _) hlf.1
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm])),
          ihE (by simp at hsz; omega) d (Nat.le_refl _) hlf.2
            (fun qi ci hm => hcov qi ci (by simp [Expr.innerCols, hm]))]
      | array xs =>
        simp only [Expr.liftable] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihV (by simp at hsz; omega) xs (Nat.le_refl _) hlf hcov]
      | fn nm xs =>
        simp only [Expr.liftable] at hlf
        simp only [Expr.liftInner, evalExpr,
          ihV (by simp at hsz; omega) xs (Nat.le_refl _) hlf hcov]
    · intro xs hsz hlf hcov
      cases xs with
      | nil => rfl
      | cons x rest =>
        simp only [exprsLiftable, Bool.and_eq_true] at hlf
        simp only [exprsLiftInner, evalValues,
          ihE (by simp at hsz; omega) x (Nat.le_refl _) hlf.1
            (fun qi ci hm => hcov qi ci (by simp [exprsInnerCols, hm])),
          ihV (by simp at hsz; omega) rest (Nat.le_refl _) hlf.2
            (fun qi ci hm => hcov qi ci (by simp [exprsInnerCols, hm]))]
    · intro arms hsz hlf hcov
      cases arms with
      | nil => rfl
      | cons arm rest =>
        obtain ⟨cc, vv⟩ := arm
        simp only [armsLiftable, Bool.and_eq_true] at hlf
        simp only [armsLiftInner, evalArms,
          ihE (by simp at hsz; omega) cc (Nat.le_refl _) hlf.1.1
            (fun qi ci hm => hcov qi ci (by simp [armsInnerCols, hm])),
          ihE (by simp at hsz; omega) vv (Nat.le_refl _) hlf.1.2
            (fun qi ci hm => hcov qi ci (by simp [armsInnerCols, hm])),
          ihA (by simp at hsz; omega) rest (Nat.le_refl _) hlf.2
            (fun qi ci hm => hcov qi ci (by simp [armsInnerCols, hm]))]

private theorem holdsAll_liftInner (db : Tables α) (S : Stack α) (lv c : Level α) (r : Row α)
    (ext : Level α) (pairs : List ((Nat × String) × String)) :
    ∀ corrs : List Expr, exprsLiftable S.length lv.length corrs = true →
      (∀ qi ci, (qi, ci) ∈ exprsInnerCols (S.length + 1) corrs →
        ∃ a, findLiftAlias pairs qi ci = some a ∧ r a = lookupCol (S ++ [lv, c]) (S.length + 1) qi ci) →
      holdsAll db (S ++ [lv ++ [r] ++ ext]) (exprsLiftInner S.length lv.length pairs corrs) =
        holdsAll db (S ++ [lv, c]) corrs
  | [], _, _ => rfl
  | e :: rest, hlf, hcov => by
    simp only [exprsLiftable, Bool.and_eq_true] at hlf
    simp only [exprsLiftInner, holdsAll]
    rw [(lift_aux db S lv c r ext pairs (sizeOf e)).1 e (Nat.le_refl _) hlf.1
      (fun qi ci hm => hcov qi ci (by simp [exprsInnerCols, hm])),
      holdsAll_liftInner db S lv c r ext pairs rest hlf.2
        (fun qi ci hm => hcov qi ci (by simp [exprsInnerCols, hm]))]

/-! ### Commuting `evalFroms` with a prefix-determined filter -/

theorem evalFroms_filter_comm (db : Tables α) (S : Stack α) (R : List From)
    (p : Level α → Bool) (xs : List (Level α))
    (hinv : ∀ x ∈ xs, ∀ ext, p (x ++ ext) = p x) :
    evalFroms db S R (xs.filter p) = (evalFroms db S R xs).filter p := by
  rw [evalFroms_flatMap db S R (xs.filter p), evalFroms_flatMap db S R xs]
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, List.flatMap_cons, List.filter_append]
    have hrest := ih (fun y hy ext => hinv y (List.mem_cons_of_mem _ hy) ext)
    have hpx : (evalFroms db S R [x]).filter p = if p x then evalFroms db S R [x] else [] := by
      by_cases hx : p x = true
      · simp only [hx, if_true]
        apply List.filter_eq_self.mpr
        intro y hy
        obtain ⟨ext, rfl, _⟩ := evalFroms_prefix db S R x y hy
        rw [hinv x (List.mem_cons_self ..) ext, hx]
      · simp only [hx, Bool.false_eq_true, if_false]
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        obtain ⟨ext, rfl, _⟩ := evalFroms_prefix db S R x y hy
        rw [hinv x (List.mem_cons_self ..) ext]
        exact hx
    rw [hpx, ← hrest]
    cases p x <;> simp

theorem holdsAll_agree (db : Tables α) (S : Stack α) {p : Nat} {forb : List String}
    {es : List Expr} (hnc : exprsNoColNames S.length p forb es = true)
    {a b : Level α} (hab : LevAgree p forb a b) :
    holdsAll db (S ++ [a]) es = holdsAll db (S ++ [b]) es := by
  have hsr : StackAgree S.length p forb (S ++ [a]) (S ++ [b]) :=
    ⟨S, [], a, b, rfl, (List.append_nil _).symm, (List.append_nil _).symm, hab⟩
  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
  exact congrArg (List.all · isTrue) (evalValues_allCols_congr (R := AgreeRel (α := α) S.length p forb)
    agreeRel_push agreeRel_stop agreeRel_col (d := 0) (Or.inr hsr) .nil es hnc).symm

theorem evalSelect_of_kept_agree (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (f1 f2 : List From)
    (fl1 fl2 : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    {p : Nat} {aliases : List String}
    (hIts : itemsNoColNames S.length p aliases items = true)
    (hGrp : optExprsNoColNames S.length p aliases grp = true)
    (hkept : Forall2 (LevAgree p aliases)
      ((evalFroms db S f1 [[]]).filter fun cur => holdsAll db (S ++ [cur]) fl1)
      ((evalFroms db S f2 [[]]).filter fun cur => holdsAll db (S ++ [cur]) fl2)) :
    evalSelect db S (.mk d items f2 fl2 grp ord off lim) =
    evalSelect db S (.mk d items f1 fl1 grp ord off lim) := by
  have hitems_eq : ∀ {a b : Level α} {ga gb : List (Level α)},
      LevAgree p aliases a b → Forall2 (LevAgree p aliases) ga gb →
      evalItems db (S ++ [b]) gb items = evalItems db (S ++ [a]) ga items := by
    intro a b ga gb hab hg
    have hsr : StackAgree S.length p aliases (S ++ [a]) (S ++ [b]) :=
      ⟨S, [], a, b, rfl, (List.append_nil _).symm, (List.append_nil _).symm, hab⟩
    have hgrp : Forall2 (fun l1 l2 => AgreeRel S.length p aliases 0 ((S ++ [a]).dropLast ++ [l1]) ((S ++ [b]).dropLast ++ [l2])) ga gb :=
      hg.imp fun l1 l2 hl => Or.inr ⟨S, [], l1, l2, rfl, by simp, by simp, hl⟩
    exact evalItems_allCols_congr (R := AgreeRel (α := α) S.length p aliases)
      agreeRel_push agreeRel_stop agreeRel_col (d := 0) (Or.inr hsr) hgrp items hIts
  rcases grp with _ | _ | ⟨k, ks⟩
  · unfold evalSelect
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    simp only [List.map_map]
    exact (Forall2.map_eq' (R := LevAgree p aliases) (fun a b hab =>
      (hitems_eq hab (.cons hab .nil)).symm) hkept).symm
  · unfold evalSelect
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    generalize hk1 : (evalFroms db S f1 [[]]).filter
      (fun cur => holdsAll db (S ++ [cur]) fl1) = k1 at hkept ⊢
    generalize hk2 : (evalFroms db S f2 [[]]).filter
      (fun cur => holdsAll db (S ++ [cur]) fl2) = k2 at hkept ⊢
    cases hkept with
    | nil => rfl
    | cons hab hrest =>
      simp only [List.headD, List.map_cons, List.map_nil]
      congr 1
      exact hitems_eq hab (.cons hab hrest)
  · unfold evalSelect
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    simp only [List.map_map]
    have hks_eq : ∀ {a b : Level α}, LevAgree p aliases a b →
        evalKeys db (S ++ [b]) (k :: ks) = evalKeys db (S ++ [a]) (k :: ks) := by
      intro a b hab
      have hsr : StackAgree S.length p aliases (S ++ [a]) (S ++ [b]) :=
        ⟨S, [], a, b, rfl, (List.append_nil _).symm, (List.append_nil _).symm, hab⟩
      rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
      exact evalValues_allCols_congr (R := AgreeRel (α := α) S.length p aliases)
        agreeRel_push agreeRel_stop agreeRel_col (d := 0) (Or.inr hsr) .nil (k :: ks) hGrp
    have hg := Forall2.groupBy (kG := fun cur => evalKeys db (S ++ [cur]) (k :: ks))
      (kS := fun cur => evalKeys db (S ++ [cur]) (k :: ks))
      (fun a b c e hab hce => by dsimp only; rw [hks_eq hab, hks_eq hce])
      _ (Nat.le_refl _) hkept
    have hne_fn : ∀ (n : Nat) (l : List (Level α)), l.length ≤ n →
        ∀ g ∈ groupBy (fun cur => evalKeys db (S ++ [cur]) (k :: ks)) l, g ≠ [] := by
      intro n; induction n with
      | zero => intro l hl g hg; cases l with | nil => rw [groupBy_nil] at hg; cases hg | cons => simp at hl
      | succ n ihn =>
        intro l hl g hg
        cases l with
        | nil => rw [groupBy_nil] at hg; cases hg
        | cons x rest =>
          rw [groupBy_cons] at hg
          rcases List.mem_cons.mp hg with rfl | hrest
          · exact List.cons_ne_nil _ _
          · exact ihn _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hl)) g hrest
    have hg' := hg.imp_mem fun gO gN hmem hrel => And.intro hrel (hne_fn _ _ (Nat.le_refl _) gN hmem)
    refine (Forall2.map_eq' (fun gO gN hrel => ?_) hg').symm
    obtain ⟨hrel, hne⟩ := hrel
    cases hrel with
    | nil => exact absurd rfl hne
    | cons hab hrest =>
      simp only [Function.comp_def, List.headD_cons]
      exact (hitems_eq hab (.cons hab hrest)).symm

/-- Shared post-`hmid` lifting theorem: if replacing `iLat` with `iDer` filtered by
prefix-invariant `lifted` produces `LevAgree (width L) aliases`-related rows after `L`,
and `R`, `items`, `filter`, `grp` do not mention `(S.length, width L, c)` for `c ∈ aliases`,
then the entire enclosing `SELECT` evaluates identically. -/
theorem evalSelect_from_mid_agree (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (L R : List From)
    (iLat iDer : Item) (filter lifted : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (aliases : List String)
    (hmid : Forall2 (LevAgree (width L) aliases)
      (evalFroms db S (L ++ [.item iLat]) [[]])
      ((evalFroms db S (L ++ [.item iDer]) [[]]).filter fun cur =>
        holdsAll db (S ++ [cur]) lifted))
    (hlifted_inv : ∀ cur ∈ evalFroms db S (L ++ [.item iDer]) [[]],
      ∀ ext : Level α,
        holdsAll db (S ++ [cur ++ ext]) lifted = holdsAll db (S ++ [cur]) lifted)
    (hR : fromsNoColNames S.length (width L) aliases R = true)
    (hIts : itemsNoColNames S.length (width L) aliases items = true)
    (hFilt : exprsNoColNames S.length (width L) aliases filter = true)
    (hGrp : optExprsNoColNames S.length (width L) aliases grp = true) :
    evalSelect db S (.mk d items (L ++ [.item iDer] ++ R) (filter ++ lifted) grp ord off lim) =
    evalSelect db S (.mk d items (L ++ [.item iLat] ++ R) filter grp ord off lim) := by
  have hrows_lifted : Forall2 (LevAgree (width L) aliases)
      (evalFroms db S (L ++ [.item iLat] ++ R) [[]])
      ((evalFroms db S (L ++ [.item iDer] ++ R) [[]]).filter fun cur =>
        holdsAll db (S ++ [cur]) lifted) := by
    have ha := evalFroms_append db S (L ++ [.item iLat]) R [[]]
    have hb := evalFroms_append db S (L ++ [.item iDer]) R [[]]
    rw [ha, hb, ← evalFroms_filter_comm db S R (fun cur => holdsAll db (S ++ [cur]) lifted) _ hlifted_inv]
    exact evalFroms_agree db S R hR hmid
  have hkept : Forall2 (LevAgree (width L) aliases)
      ((evalFroms db S (L ++ [.item iLat] ++ R) [[]]).filter
        fun cur => holdsAll db (S ++ [cur]) filter)
      ((evalFroms db S (L ++ [.item iDer] ++ R) [[]]).filter
        fun cur => holdsAll db (S ++ [cur]) (filter ++ lifted)) := by
    have hff : (evalFroms db S (L ++ [.item iDer] ++ R) [[]]).filter
        (fun cur => holdsAll db (S ++ [cur]) (filter ++ lifted)) =
        ((evalFroms db S (L ++ [.item iDer] ++ R) [[]]).filter
          (fun cur => holdsAll db (S ++ [cur]) lifted)).filter
          (fun cur => holdsAll db (S ++ [cur]) filter) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro cur _
      rw [holdsAll_append, Bool.and_comm]
    rw [hff]
    exact Forall2.filter (p := fun cur => holdsAll db (S ++ [cur]) filter)
      (q := fun cur => holdsAll db (S ++ [cur]) filter)
      (fun _ _ hab => holdsAll_agree db S hFilt hab)
      hrows_lifted
  exact evalSelect_of_kept_agree db S d items _ _ filter (filter ++ lifted) grp ord off lim hIts hGrp hkept

/-! ### Main soundness theorem for one pull-up step -/

theorem evalSelect_pullupStep (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (L R : List From)
    (qItems : List (Expr × String)) (qFroms : List From) (qConds : List Expr)
    (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (locals corrs : List Expr) (hsp : splitLocalCorr S.length (width L) qConds = (locals, corrs))
    (hF : fromsNoLevel S.length qFroms = true) (hQI : itemsNoLevel S.length qItems = true)
    (hlf : exprsLiftable S.length (width L) corrs = true)
    (hnd : (qItems.map Prod.snd ++ liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length).Nodup)
    (hR : fromsNoColNames S.length (width L) (liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length) R = true)
    (hIts : itemsNoColNames S.length (width L) (liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length) items = true)
    (hFilt : exprsNoColNames S.length (width L) (liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length) filter = true)
    (hGrp : optExprsNoColNames S.length (width L) (liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length) grp = true) :
    let refs := uniqueBy id (exprsInnerCols (S.length + 1) corrs)
    let aliases := liftNames refs.length
    let pairs := refs.zip aliases
    let qDer := (Select.mk false (qItems ++ liftItems S.length pairs) qFroms locals none [] 0 none).shiftDown S.length
    let lifted := exprsLiftInner S.length (width L) pairs corrs
    evalSelect db S (.mk d items (L ++ [.item (.derived qDer)] ++ R) (filter ++ lifted) grp ord off lim) =
    evalSelect db S (.mk d items
      (L ++ [.item (.lateral (.mk false qItems qFroms qConds none [] 0 none))] ++ R)
      filter grp ord off lim) := by
  intro refs aliases pairs qDer lifted
  have hal_len : aliases.length = refs.length := by simp [aliases, liftNames]
  have hrefs_nd : refs.Nodup := uniqueBy_id_nodup _
  have hqnames_disj : ∀ x ∈ qItems.map Prod.snd, x ∉ aliases := fun x hx hm =>
    (List.pairwise_append.mp hnd).2.2 x hx x hm rfl
  have hal_nd : aliases.Nodup := (List.pairwise_append.mp hnd).2.1
  -- Show `qDer` is uncorrelated with `S.length`.
  have hloc_no : exprsNoLevel S.length locals = true := by
    have h := splitLocalCorr_spec (α := α) db S S.length (width L) qConds
    rw [hsp] at h; exact h.1
  have hli_no : itemsNoLevel S.length (liftItems S.length pairs) = true := by
    have : ∀ ps : List ((Nat × String) × String), itemsNoLevel S.length (liftItems S.length ps) = true := by
      intro ps; induction ps with
      | nil => rfl
      | cons _ rest ih =>
        have hne : (S.length + 1 != S.length) = true := by simp
        simp only [liftItems, List.map_cons, itemsNoLevel, itemsAllCols_cons, Expr.allCols_col, noLevelPred,
          hne, Bool.true_and]
        exact ih
    exact this pairs
  have hqItems'_no : itemsNoLevel S.length (qItems ++ liftItems S.length pairs) = true := by
    have : ∀ xs ys : List (Expr × String), itemsNoLevel S.length xs = true →
        itemsNoLevel S.length ys = true → itemsNoLevel S.length (xs ++ ys) = true := by
      intro xs ys hx hy; induction xs with
      | nil => exact hy
      | cons pr rest ih =>
        rcases pr with ⟨e, n⟩
        simp only [itemsNoLevel, itemsAllCols_cons, Bool.and_eq_true] at hx
        simp only [List.cons_append, itemsNoLevel, itemsAllCols_cons, hx.1, ih hx.2, Bool.and_self]
    exact this qItems _ hQI hli_no
  have hqDer_no : (Select.mk false (qItems ++ liftItems S.length pairs) qFroms locals none [] 0 none).noLevel S.length = true := by
    simp [Select.noLevel, optExprsNoLevel, hqItems'_no, hF, hloc_no]
  -- Establish row-by-row `LevAgree` between the lateral and the derived+lifted-filter rows.
  have hmid : Forall2 (LevAgree (width L) aliases)
      (evalFroms db S (L ++ [.item (.lateral (.mk false qItems qFroms qConds none [] 0 none))]) [[]])
      ((evalFroms db S (L ++ [.item (.derived qDer)]) [[]]).filter fun cur =>
        holdsAll db (S ++ [cur]) lifted) := by
    rw [evalFroms_append, evalFroms_append]
    simp only [evalFroms, List.filter_flatMap]
    apply Forall2.flatMap_same
    intro lv hlv
    obtain ⟨ext0, hext0, hlen0⟩ := evalFroms_prefix db S L [] lv hlv
    have hl : lv.length = width L := by rw [hext0, List.nil_append, hlen0]
    -- Evaluate `evalSelect db S qDer` via `evalSelect_shiftDown`.
    have hshift := evalSelect_shiftDown db
      (.mk false (qItems ++ liftItems S.length pairs) qFroms locals none [] 0 none) S [] lv hqDer_no
    simp only [List.append_nil] at hshift
    have hss : ∀ c : Level α, S ++ [lv] ++ [c] = S ++ [lv, c] := fun c => by simp [List.append_assoc]
    have hevDer : evalItem db S lv (.derived qDer) =
        ((evalFroms db (S ++ [lv]) qFroms [[]]).filter fun c => holdsAll db (S ++ [lv, c]) locals).map fun c =>
          lookupCell (evalItems db (S ++ [lv, c]) [c] qItems ++
            pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2)) := by
      simp only [evalItem, qDer, ← hshift, evalSelect, window, orderRows_nil, List.drop_zero,
        Bool.false_eq_true, if_false, List.map_map, Function.comp_def, hss]
      apply List.map_congr_left
      intro c _
      rw [evalItems_append, evalItems_liftItems]
    have hevLat : evalItem db S lv (.lateral (.mk false qItems qFroms qConds none [] 0 none)) =
        ((evalFroms db (S ++ [lv]) qFroms [[]]).filter fun c => holdsAll db (S ++ [lv, c]) qConds).map fun c =>
          lookupCell (evalItems db (S ++ [lv, c]) [c] qItems) := by
      simp only [evalItem, evalSelect, window, orderRows_nil, List.drop_zero,
        Bool.false_eq_true, if_false, List.map_map, Function.comp_def, hss]
    rw [hevLat, hevDer, List.map_map, List.map_map, List.filter_map]
    let keptLoc := (evalFroms db (S ++ [lv]) qFroms [[]]).filter fun c => holdsAll db (S ++ [lv, c]) locals
    have hlat_filt : (evalFroms db (S ++ [lv]) qFroms [[]]).filter (fun c => holdsAll db (S ++ [lv, c]) qConds) =
        keptLoc.filter fun c => holdsAll db (S ++ [lv, c]) corrs := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro c _
      have h := splitLocalCorr_spec (α := α) db (S ++ [lv, c]) S.length (width L) qConds
      rw [hsp] at h
      rw [h.2, Bool.and_comm]
    rw [hlat_filt]
    -- Show the filter on the derived side agrees with `holdsAll db (S ++ [lv, c]) corrs`.
    have hcov_r : ∀ (c : Level α) (qi : Nat) (ci : String),
        (qi, ci) ∈ exprsInnerCols (S.length + 1) corrs →
        ∃ a, findLiftAlias pairs qi ci = some a ∧
          lookupCell (evalItems db (S ++ [lv, c]) [c] qItems ++
            pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2)) a =
          lookupCol (S ++ [lv, c]) (S.length + 1) qi ci := by
      intro c qi ci hmem
      have hmr : (qi, ci) ∈ refs := mem_uniqueBy_id.mpr hmem
      obtain ⟨a, hfa, hmp⟩ := findLiftAlias_some_of_mem hal_len hrefs_nd hmr
      refine ⟨a, hfa, ?_⟩
      have ha_mem : a ∈ aliases := (List.of_mem_zip hmp).2
      have hdisj_row : ∀ x ∈ evalItems db (S ++ [lv, c]) [c] qItems, x.1 ≠ a := by
        intro x hx heq
        have hx1 : a ∈ qItems.map Prod.snd := by
          rw [← evalItems_map_fst db (S ++ [lv, c]) [c] qItems]
          exact List.mem_map.mpr ⟨x, hx, heq⟩
        exact hqnames_disj a hx1 ha_mem
      rw [lookupCell_append_eq _ _ a hdisj_row]
      have hmap_nd : ((pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2)).map Prod.fst).Nodup := by
        have hfst : (pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2)).map Prod.fst = aliases := by
          rw [List.map_map]
          have : (Prod.fst ∘ fun pr : (Nat × String) × String => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2)) = Prod.snd := rfl
          rw [this]
          exact List.map_snd_zip (by omega)
        rw [hfst]; exact hal_nd
      exact lookupCell_nodup_mem hmap_nd (List.mem_map.mpr ⟨((qi, ci), a), hmp, rfl⟩)
    have hfilt_eq : keptLoc.filter (fun c => holdsAll db (S ++ [lv ++
        [lookupCell (evalItems db (S ++ [lv, c]) [c] qItems ++
          pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2))]]) lifted) =
        keptLoc.filter (fun c => holdsAll db (S ++ [lv, c]) corrs) := by
      apply List.filter_congr
      intro c _
      have hl' : lifted = exprsLiftInner S.length lv.length pairs corrs := by simp [lifted, hl]
      rw [hl']
      have hli := holdsAll_liftInner db S lv c
        (lookupCell (evalItems db (S ++ [lv, c]) [c] qItems ++
          pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2)))
        [] pairs corrs (by simpa [hl] using hlf) (hcov_r c)
      simpa using hli
    simp only [Function.comp_def]
    rw [hfilt_eq]
    apply Forall2.of_map
    intro c _
    refine ⟨lv, [], _, _, hl, (List.append_nil _).symm, (List.append_nil _).symm, ?_⟩
    intro col hnot
    -- `col ∉ aliases`, so `lookupCell` on `qItems ++ extra` equals `lookupCell` on `qItems`.
    unfold lookupCell
    rw [List.find?_append]
    cases hfd : (evalItems db (S ++ [lv, c]) [c] qItems).find? (·.1 == col) with
    | some pr => rfl
    | none =>
      have hnone : (pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2)).find? (·.1 == col) = none := by
        apply List.find?_eq_none.mpr
        intro x hx
        obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
        have hal : pr.2 ∈ aliases := (List.of_mem_zip hpr).2
        simp only [beq_iff_eq]
        intro heq
        subst heq
        have : aliases.contains pr.2 = true := List.contains_iff_mem.mpr hal
        rw [this] at hnot
        simp at hnot
      rw [hnone]; rfl
  -- Commute `evalFroms db S R` past `.filter (holdsAll ... lifted)`.
  have hlifted_inv : ∀ cur ∈ evalFroms db S (L ++ [.item (.derived qDer)]) [[]],
      ∀ ext : Level α,
        holdsAll db (S ++ [cur ++ ext]) lifted = holdsAll db (S ++ [cur]) lifted := by
    intro cur hcur ext
    rw [evalFroms_append] at hcur
    simp only [evalFroms, List.mem_flatMap, List.mem_map] at hcur
    obtain ⟨lv, hlv, r, _, rfl⟩ := hcur
    obtain ⟨ext0, hext0, hlen0⟩ := evalFroms_prefix db S L [] lv hlv
    have hl : lv.length = width L := by rw [hext0, List.nil_append, hlen0]
    -- Every expression in `lifted` only reads columns at level `< S.length` or at `(S.length, q)` with `q ≤ lv.length`.
    have hpre_expr : ∀ (e : Expr) (n : Nat), sizeOf e ≤ n → e.liftable S.length lv.length = true →
        evalExpr db (S ++ [lv ++ [r] ++ ext]) [] (e.liftInner S.length lv.length pairs) =
        evalExpr db (S ++ [lv ++ [r]]) [] (e.liftInner S.length lv.length pairs) := by
      intro e n
      induction n generalizing e with
      | zero => intro hsz; cases e <;> simp at hsz
      | succ n ih =>
        intro hsz hlf_e
        cases e with
        | col l q col =>
          simp only [Expr.liftable, decide_eq_true_eq] at hlf_e
          simp only [Expr.liftInner]
          rcases hlf_e with hlt | ⟨rfl, hq⟩ | rfl
          · have hne : (l == S.length + 1) = false := by simp; omega
            simp only [hne, Bool.false_eq_true, if_false, evalExpr, lookupCol, List.getElem?_append_left hlt]
          · have hne : (S.length == S.length + 1) = false := by simp
            simp only [hne, Bool.false_eq_true, if_false, evalExpr, lookupCol,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
              List.append_assoc, List.getElem?_append_left hq]
          · simp only [beq_self_eq_true, if_true]
            cases findLiftAlias pairs q col with
            | none =>
              simp only [evalExpr, lookupCol]
              have hgt : S.length + 1 ≥ (S ++ [lv ++ [r] ++ ext]).length := by simp
              have hgt2 : S.length + 1 ≥ (S ++ [lv ++ [r]]).length := by simp
              rw [List.getElem?_eq_none hgt, List.getElem?_eq_none hgt2]
            | some a =>
              simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.cons_append, List.getElem?_cons_zero, List.append_assoc]
        | lit _ => rfl
        | countStar => simp [Expr.liftable] at hlf_e
        | agg _ _ => simp [Expr.liftable] at hlf_e
        | «exists» _ => simp [Expr.liftable] at hlf_e
        | sub _ => simp [Expr.liftable] at hlf_e
        | cmp op x y =>
          simp only [Expr.liftable, Bool.and_eq_true] at hlf_e
          simp only [Expr.liftInner, evalExpr,
            ih x (by simp at hsz; omega) hlf_e.1, ih y (by simp at hsz; omega) hlf_e.2]
        | arith op x y =>
          simp only [Expr.liftable, Bool.and_eq_true] at hlf_e
          simp only [Expr.liftInner, evalExpr,
            ih x (by simp at hsz; omega) hlf_e.1, ih y (by simp at hsz; omega) hlf_e.2]
        | and x y =>
          simp only [Expr.liftable, Bool.and_eq_true] at hlf_e
          simp only [Expr.liftInner, evalExpr,
            ih x (by simp at hsz; omega) hlf_e.1, ih y (by simp at hsz; omega) hlf_e.2]
        | or x y =>
          simp only [Expr.liftable, Bool.and_eq_true] at hlf_e
          simp only [Expr.liftInner, evalExpr,
            ih x (by simp at hsz; omega) hlf_e.1, ih y (by simp at hsz; omega) hlf_e.2]
        | strPred op x y =>
          simp only [Expr.liftable, Bool.and_eq_true] at hlf_e
          simp only [Expr.liftInner, evalExpr,
            ih x (by simp at hsz; omega) hlf_e.1, ih y (by simp at hsz; omega) hlf_e.2]
        | not x =>
          simp only [Expr.liftable] at hlf_e
          simp only [Expr.liftInner, evalExpr, ih x (by simp at hsz; omega) hlf_e]
        | isNull x =>
          simp only [Expr.liftable] at hlf_e
          simp only [Expr.liftInner, evalExpr, ih x (by simp at hsz; omega) hlf_e]
        | isNotNull x =>
          simp only [Expr.liftable] at hlf_e
          simp only [Expr.liftInner, evalExpr, ih x (by simp at hsz; omega) hlf_e]
        | size x =>
          simp only [Expr.liftable] at hlf_e
          simp only [Expr.liftInner, evalExpr, ih x (by simp at hsz; omega) hlf_e]
        | abs x =>
          simp only [Expr.liftable] at hlf_e
          simp only [Expr.liftInner, evalExpr, ih x (by simp at hsz; omega) hlf_e]
        | caseWhen arms d =>
          simp only [Expr.liftable, Bool.and_eq_true] at hlf_e
          have har : ∀ as : List (Expr × Expr), sizeOf as ≤ n → armsLiftable S.length lv.length as = true →
              evalArms db (S ++ [lv ++ [r] ++ ext]) [] (armsLiftInner S.length lv.length pairs as) =
              evalArms db (S ++ [lv ++ [r]]) [] (armsLiftInner S.length lv.length pairs as) := by
            intro as; induction as with
            | nil => intro _ _; rfl
            | cons pr rest iha =>
              obtain ⟨cc, vv⟩ := pr
              intro hsza hfa
              simp only [armsLiftable, Bool.and_eq_true] at hfa
              simp only [armsLiftInner, evalArms,
                ih cc (by simp at hsza; omega) hfa.1.1,
                ih vv (by simp at hsza; omega) hfa.1.2,
                iha (by simp at hsza; omega) hfa.2]
          simp only [Expr.liftInner, evalExpr, har arms (by simp at hsz; omega) hlf_e.1,
            ih d (by simp at hsz; omega) hlf_e.2]
        | array xs =>
          simp only [Expr.liftable] at hlf_e
          have hvs : ∀ ys : List Expr, sizeOf ys ≤ n → exprsLiftable S.length lv.length ys = true →
              evalValues db (S ++ [lv ++ [r] ++ ext]) [] (exprsLiftInner S.length lv.length pairs ys) =
              evalValues db (S ++ [lv ++ [r]]) [] (exprsLiftInner S.length lv.length pairs ys) := by
            intro ys; induction ys with
            | nil => intro _ _; rfl
            | cons y rest ihv =>
              intro hszy hfy
              simp only [exprsLiftable, Bool.and_eq_true] at hfy
              simp only [exprsLiftInner, evalValues,
                ih y (by simp at hszy; omega) hfy.1, ihv (by simp at hszy; omega) hfy.2]
          simp only [Expr.liftInner, evalExpr, hvs xs (by simp at hsz; omega) hlf_e]
        | fn nm xs =>
          simp only [Expr.liftable] at hlf_e
          have hvs : ∀ ys : List Expr, sizeOf ys ≤ n → exprsLiftable S.length lv.length ys = true →
              evalValues db (S ++ [lv ++ [r] ++ ext]) [] (exprsLiftInner S.length lv.length pairs ys) =
              evalValues db (S ++ [lv ++ [r]]) [] (exprsLiftInner S.length lv.length pairs ys) := by
            intro ys; induction ys with
            | nil => intro _ _; rfl
            | cons y rest ihv =>
              intro hszy hfy
              simp only [exprsLiftable, Bool.and_eq_true] at hfy
              simp only [exprsLiftInner, evalValues,
                ih y (by simp at hszy; omega) hfy.1, ihv (by simp at hszy; omega) hfy.2]
          simp only [Expr.liftInner, evalExpr, hvs xs (by simp at hsz; omega) hlf_e]
    have hpre_all : ∀ cs : List Expr, exprsLiftable S.length lv.length cs = true →
        holdsAll db (S ++ [lv ++ [r] ++ ext]) (exprsLiftInner S.length lv.length pairs cs) =
        holdsAll db (S ++ [lv ++ [r]]) (exprsLiftInner S.length lv.length pairs cs) := by
      intro cs; induction cs with
      | nil => intro _; rfl
      | cons e rest ihc =>
        intro hfc
        simp only [exprsLiftable, Bool.and_eq_true] at hfc
        simp only [exprsLiftInner, holdsAll, hpre_expr e (sizeOf e) (Nat.le_refl _) hfc.1, ihc hfc.2]
    have hl' : lifted = exprsLiftInner S.length lv.length pairs corrs := by simp [lifted, hl]
    rw [hl']
    exact hpre_all corrs (by simpa [hl] using hlf)
  exact evalSelect_from_mid_agree db S d items L R _ _ filter lifted grp ord off lim aliases
    hmid hlifted_inv hR hIts hFilt hGrp

theorem tryPullupSplit_sound (db : Tables α) (S : Stack α)
    {d items filter grp ord off lim L i R q'}
    (h : tryPullupSplit S.length d items filter grp ord off lim L i R = some q') :
    evalSelect db S q' = evalSelect db S (.mk d items (L ++ [.item i] ++ R) filter grp ord off lim) := by
  unfold tryPullupSplit at h
  split at h
  · rename_i qItems qFroms qConds
    simp only at h
    generalize hsp : splitLocalCorr S.length (width L) qConds = pr at h
    obtain ⟨locals, corrs⟩ := pr
    split at h
    · rename_i h1
      simp only at h
      split at h
      · rename_i h2
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
        exact evalSelect_pullupStep db S d items L R qItems qFroms qConds filter grp ord off lim
          locals corrs hsp h1.1.1.2 h1.1.2 h1.2 h2.1.1.1.1 h2.1.1.1.2 h2.1.1.2 h2.1.2 h2.2
      · cases h
    · cases h
  · cases h

theorem tryPullupSplit_outputNames {lvl d items filter grp ord off lim L i R q'}
    (h : tryPullupSplit lvl d items filter grp ord off lim L i R = some q') :
    q'.outputNames = items.map Prod.snd := by
  unfold tryPullupSplit at h
  split at h
  · simp only at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  · cases h

theorem pullupStep_sound (db : Tables α) (S : Stack α) :
    ∀ {q q' : Select}, pullupStep S.length q = some q' → evalSelect db S q' = evalSelect db S q
  | .unionAll .., _, h => by simp [pullupStep] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [pullupStep] at h
    obtain ⟨⟨L, i, R⟩, hmem, htry⟩ := findSome?_some h
    rw [itemSplits_spec hmem]
    exact tryPullupSplit_sound db S htry

theorem pullupStep_outputNames {lvl : Nat} :
    ∀ {q q' : Select}, pullupStep lvl q = some q' → q'.outputNames = q.outputNames
  | .unionAll .., _, h => by simp [pullupStep] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [pullupStep] at h
    obtain ⟨⟨L, i, R⟩, _, htry⟩ := findSome?_some h
    exact tryPullupSplit_outputNames htry

theorem pullupIter_sound (db : Tables α) (S : Stack α) : ∀ (n : Nat) (q : Select),
    evalSelect db S (pullupIter S.length n q) = evalSelect db S q
  | 0, _ => rfl
  | n + 1, q => by
    unfold pullupIter
    cases h : pullupStep S.length q with
    | none => rfl
    | some q' => rw [pullupIter_sound db S n q', pullupStep_sound db S h]

theorem pullupIter_outputNames (lvl : Nat) : ∀ (n : Nat) (q : Select),
    (pullupIter lvl n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold pullupIter
    cases h : pullupStep lvl q with
    | none => rfl
    | some q' => rw [pullupIter_outputNames lvl n q', pullupStep_outputNames h]

/-! ### Bottom-up soundness of `pullupDecorrelate` -/

/-- **`pullupDecorrelate_sound`**: bottom-up correlated `LATERAL` filter pull-up
decorrelation preserves exact SQL evaluation (rows, multiplicities, NULLs, and order)
on every database. -/
theorem pullupDecorrelate_sound (db : Tables α) (q : Query) :
    evalQuery db (pullupDecorrelate q) = evalQuery db q :=
  evalSelect_transformBottomUp (onItem := fun _ i => i) (onSelect := pullupSelect)
    (fun _ _ _ => rfl) (fun S q => by
      cases q with
      | mk _ _ froms _ _ _ _ _ => exact pullupIter_sound db S froms.length _
      | unionAll _ _ _ => rfl) [] q

theorem Select.pullup_outputNames (lvl : Nat) (q : Select) :
    (q.pullup lvl).outputNames = q.outputNames :=
  q.transformBottomUp_outputNames (fun _ i => i) pullupSelect (fun lvl q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact pullupIter_outputNames lvl froms.length _
    | unionAll _ _ _ => rfl) lvl

theorem pullupDecorrelate_outputNames (q : Query) :
    (pullupDecorrelate q).outputNames = q.outputNames :=
  Select.pullup_outputNames 0 q

end Sound

end CypherLean.Sql
