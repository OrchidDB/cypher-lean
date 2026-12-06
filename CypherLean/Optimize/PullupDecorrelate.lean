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

abbrev liftablePred (lvl p : Nat) (l q : Nat) (_ : String) : Bool :=
  decide (l < lvl ∨ (l = lvl ∧ q < p) ∨ l = lvl + 1)

/-- Plain scalar expression with no subqueries, no aggregates, all levels `≤ lvl + 1`,
and any level-`lvl` column strictly to the left of `p`. -/
abbrev Expr.liftable (lvl p : Nat) (e : Expr) : Bool := e.flatAll .reject (liftablePred lvl p)
abbrev armsLiftable (lvl p : Nat) (arms : List (Expr × Expr)) : Bool :=
  armsFlatAll .reject (liftablePred lvl p) arms
abbrev exprsLiftable (lvl p : Nat) (xs : List Expr) : Bool :=
  exprsFlatAll .reject (liftablePred lvl p) xs

abbrev innerColOf (innerLvl : Nat) (l q : Nat) (c : String) : List (Nat × String) :=
  if l == innerLvl then [(q, c)] else []

/-- Collect all `(qi, ci)` column references at level `innerLvl`. -/
abbrev Expr.innerCols (innerLvl : Nat) (e : Expr) : List (Nat × String) :=
  e.flatCollect (innerColOf innerLvl)
abbrev armsInnerCols (innerLvl : Nat) (arms : List (Expr × Expr)) : List (Nat × String) :=
  armsFlatCollect (innerColOf innerLvl) arms
abbrev exprsInnerCols (innerLvl : Nat) (xs : List Expr) : List (Nat × String) :=
  exprsFlatCollect (innerColOf innerLvl) xs

/-- Look up the fresh alias assigned to inner column `(q, c)`. -/
def findLiftAlias (pairs : List ((Nat × String) × String)) (q : Nat) (c : String) : Option String :=
  (pairs.find? fun pr => pr.1 == (q, c)).map Prod.snd

abbrev liftInnerCol (lvl p : Nat) (pairs : List ((Nat × String) × String)) (l q : Nat) (c : String) : Expr :=
  if l == lvl + 1 then
    match findLiftAlias pairs q c with
    | some alias => .col lvl p alias
    | none => .col l q c
  else .col l q c

/-- Replace every `.col (lvl + 1) q c` with `.col lvl p alias` according to `pairs`. -/
abbrev Expr.liftInner (lvl p : Nat) (pairs : List ((Nat × String) × String)) (e : Expr) : Expr :=
  e.flatMapCols (liftInnerCol lvl p pairs)
abbrev armsLiftInner (lvl p : Nat) (pairs : List ((Nat × String) × String)) (arms : List (Expr × Expr)) :
    List (Expr × Expr) :=
  armsFlatMapCols (liftInnerCol lvl p pairs) arms
abbrev exprsLiftInner (lvl p : Nat) (pairs : List ((Nat × String) × String)) (xs : List Expr) : List Expr :=
  exprsFlatMapCols (liftInnerCol lvl p pairs) xs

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

/-- True when `e` references any ancestor level strictly below `lvl`. -/
def Expr.hasLevelBelow (lvl : Nat) (e : Expr) : Bool :=
  !(e.flatCollect fun l _ _ => if l < lvl then [()] else []).isEmpty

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

/-- Every split `L ++ [.leftJoin [.lateral q] onExpr] ++ R` of a `FROM` list. -/
def leftLateralSplits : List From → List (List From × Select × Expr × List From)
  | [] => []
  | f :: rest =>
    let here := match f with
      | .leftJoin [.lateral q] onExpr => [([], q, onExpr, rest)]
      | _ => []
    here ++ (leftLateralSplits rest).map fun (L, q, onE, R) => (f :: L, q, onE, R)

/-- Try pulling up correlated `WHERE` filters from a `LEFT JOIN LATERAL (...) AS t ON onExpr`
at split `(L, q, onExpr, R)` into a plain uncorrelated `LEFT JOIN (...) AS t ON onExpr AND lifted`. -/
def tryPullupLeftSplit (lvl : Nat) (d : Bool) (items : List (Expr × String)) (filter : List Expr)
    (grp : Option (List Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat) (L : List From) (q : Select) (onExpr : Expr) (R : List From) :
    Option Select :=
  match q with
  | .mk false qItems qFroms qConds none [] 0 none =>
    let p := width L
    let (locals, corrs) := splitLocalCorr lvl p qConds
    if !corrs.isEmpty && fromsNoLevel lvl qFroms && itemsNoLevel lvl qItems &&
        exprsLiftable lvl p corrs then
      let refs := uniqueBy id (exprsInnerCols (lvl + 1) corrs)
      let aliases := liftNames refs.length
      let pairs := refs.zip aliases
      let qItems' := qItems ++ liftItems lvl pairs
      if decide ((qItems.map Prod.snd ++ aliases).Nodup) &&
          onExpr.noColNames lvl p aliases &&
          fromsNoColNames lvl p aliases R &&
          itemsNoColNames lvl p aliases items &&
          exprsNoColNames lvl p aliases filter &&
          optExprsNoColNames lvl p aliases grp then
        let qDer := (Select.mk false qItems' qFroms locals none [] 0 none).shiftDown lvl
        let lifted := exprsLiftInner lvl p pairs corrs
        let newOn := lifted.foldl .and onExpr
        some (.mk d items (L ++ [.leftJoin [.derived qDer] newOn] ++ R) filter grp ord off lim)
      else none
    else none
  | _ => none

def pullupStep (lvl : Nat) : Select → Option Select
  | .mk d items froms filter grp ord off lim =>
    ((itemSplits froms).findSome? fun (L, i, R) =>
      tryPullupSplit lvl d items filter grp ord off lim L i R).orElse fun _ =>
    (leftLateralSplits froms).findSome? fun (L, q, onExpr, R) =>
      tryPullupLeftSplit lvl d items filter grp ord off lim L q onExpr R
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

private theorem evalExpr_liftInner (db : Tables α) (S : Stack α) (lv c : Level α) (r : Row α)
    (ext : Level α) (pairs : List ((Nat × String) × String)) (e : Expr)
    (hlf : e.liftable S.length lv.length = true)
    (hcov : ∀ qi ci, (qi, ci) ∈ e.innerCols (S.length + 1) →
      ∃ a, findLiftAlias pairs qi ci = some a ∧ r a = lookupCol (S ++ [lv, c]) (S.length + 1) qi ci) :
    evalExpr db (S ++ [lv ++ [r] ++ ext]) [] (e.liftInner S.length lv.length pairs) =
      evalExpr db (S ++ [lv, c]) [] e := by
  let Q : Nat → Nat → String → Prop := fun l q col =>
    l = S.length + 1 → ∃ a, findLiftAlias pairs q col = some a ∧
      r a = lookupCol (S ++ [lv, c]) (S.length + 1) q col
  refine evalExpr_flatMapCols (R := fun A B => A = S ++ [lv, c] ∧ B = S ++ [lv ++ [r] ++ ext]) (Q := Q)
    ?_ ⟨rfl, rfl⟩ .nil (by intro h; cases h) e hlf ?_
  · intro _ _ _ l q col hR hp hq
    obtain ⟨rfl, rfl⟩ := hR
    simp only [liftablePred, decide_eq_true_eq] at hp
    simp only [liftInnerCol]
    rcases hp with hlt | ⟨rfl, hq'⟩ | rfl
    · have hne : (l == S.length + 1) = false := by simp; omega
      simp only [hne, Bool.false_eq_true, if_false, evalExpr, lookupCol,
        List.getElem?_append_left hlt]
    · have hne : (S.length == S.length + 1) = false := by simp
      simp only [hne, Bool.false_eq_true, if_false, evalExpr, lookupCol,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.append_assoc, List.getElem?_append_left hq']
    · simp only [beq_self_eq_true, if_true]
      obtain ⟨a, hfa, hra⟩ := hq rfl
      rw [hfa]
      simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, List.append_assoc,
        List.getElem?_append_right (Nat.le_refl _)]
      simpa [lookupCol] using hra
  · intro l q col hm hl
    subst hl
    exact hcov q col (mem_flatCollect_of_mem_flatCols e hm (by simp [innerColOf]))

private theorem holdsAll_liftInner (db : Tables α) (S : Stack α) (lv c : Level α) (r : Row α)
    (ext : Level α) (pairs : List ((Nat × String) × String)) :
    ∀ corrs : List Expr, exprsLiftable S.length lv.length corrs = true →
      (∀ qi ci, (qi, ci) ∈ exprsInnerCols (S.length + 1) corrs →
        ∃ a, findLiftAlias pairs qi ci = some a ∧ r a = lookupCol (S ++ [lv, c]) (S.length + 1) qi ci) →
      holdsAll db (S ++ [lv ++ [r] ++ ext]) (exprsLiftInner S.length lv.length pairs corrs) =
        holdsAll db (S ++ [lv, c]) corrs
  | [], _, _ => rfl
  | e :: rest, hlf, hcov => by
    simp only [exprsFlatAll_cons, Bool.and_eq_true] at hlf
    simp only [exprsFlatMapCols, holdsAll]
    rw [evalExpr_liftInner db S lv c r ext pairs e hlf.1
      (fun qi ci hm => hcov qi ci (by simp [exprsFlatCollect, hm])),
      holdsAll_liftInner db S lv c r ext pairs rest hlf.2
        (fun qi ci hm => hcov qi ci (by simp [exprsFlatCollect, hm]))]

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
    -- Every expression in `lifted` only reads columns at level `≠ S.length` or at `(S.length, q)` with `q ≤ lv.length`.
    have hpre_expr : ∀ e : Expr, e.liftable S.length lv.length = true →
        evalExpr db (S ++ [lv ++ [r] ++ ext]) [] (e.liftInner S.length lv.length pairs) =
        evalExpr db (S ++ [lv ++ [r]]) [] (e.liftInner S.length lv.length pairs) := by
      intro e hlf_e
      have hflat : (e.liftInner S.length lv.length pairs).flatAll .recurse
          (fun l q _ => decide (l ≠ S.length ∨ q < lv.length + 1)) = true :=
        e.flatAll_flatMapCols (fun l q col hp => by
          simp only [liftablePred, decide_eq_true_eq] at hp
          simp only [liftInnerCol]
          rcases hp with hlt | ⟨rfl, hq⟩ | rfl
          · have hne : (l == S.length + 1) = false := by simp; omega
            simp [hne, Expr.flatAll, show l ≠ S.length by omega]
          · have hne : (S.length == S.length + 1) = false := by simp
            simp [hne, Expr.flatAll, show q < lv.length + 1 by omega]
          · simp only [beq_self_eq_true, if_true]
            cases findLiftAlias pairs q col <;> simp [Expr.flatAll]) hlf_e (by intro h; cases h)
      refine evalExpr_flatAll_congr (fun l q col hq => ?_) _ hflat
      simp only [decide_eq_true_eq] at hq
      unfold lookupCol
      by_cases hlS : l = S.length
      · subst hlS
        have hqlt : q < (lv ++ [r]).length := by
          rcases hq with hne | hlt
          · exact absurd rfl hne
          · simp; omega
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          List.getElem?_append_left hqlt]
      · by_cases hlt : l < S.length
        · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    have hpre_all : ∀ cs : List Expr, exprsLiftable S.length lv.length cs = true →
        holdsAll db (S ++ [lv ++ [r] ++ ext]) (exprsLiftInner S.length lv.length pairs cs) =
        holdsAll db (S ++ [lv ++ [r]]) (exprsLiftInner S.length lv.length pairs cs) := by
      intro cs; induction cs with
      | nil => intro _; rfl
      | cons e rest ihc =>
        intro hfc
        simp only [exprsFlatAll_cons, Bool.and_eq_true] at hfc
        simp only [exprsFlatMapCols, holdsAll, hpre_expr e hfc.1, ihc hfc.2]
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

theorem leftLateralSplits_spec : ∀ {froms : List From} {L : List From} {q : Select} {onExpr : Expr} {R : List From},
    (L, q, onExpr, R) ∈ leftLateralSplits froms →
    froms = L ++ [.leftJoin [.lateral q] onExpr] ++ R
  | [], _, _, _, _, h => by simp [leftLateralSplits] at h
  | f :: rest, L, q, onExpr, R, h => by
    simp only [leftLateralSplits, List.mem_append, List.mem_map] at h
    rcases h with h1 | ⟨⟨L', q', on', R'⟩, hm, heq⟩
    · cases f with
      | leftJoin is onE =>
        cases is with
        | nil => simp at h1
        | cons it restIs =>
          cases restIs with
          | nil =>
            cases it with
            | lateral q0 =>
              simp only [List.mem_singleton, Prod.mk.injEq] at h1
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
              rfl
            | _ => simp at h1
          | cons _ _ => simp at h1
      | _ => simp at h1
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
      simp only [List.cons_append, List.cons.injEq, true_and]
      exact leftLateralSplits_spec hm

private theorem isTrue_andCell {a b : Option α} :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold andCell isTrue
  cases ha : truthOf a with
  | none => cases hb : truthOf b with
    | none => simp [boolCell, and3, truthOf]
    | some vb => cases vb <;> simp [boolCell, and3, truthOf, Scalar.truth_ofBool]
  | some va => cases va with
    | false => simp [boolCell, and3, truthOf, Scalar.truth_ofBool]
    | true => cases hb : truthOf b with
      | none => simp [boolCell, and3, truthOf]
      | some vb => cases vb <;> simp [boolCell, and3, truthOf, Scalar.truth_ofBool]

private theorem isTrue_foldl_and (db : Tables α) (st : Stack α) :
    ∀ (es : List Expr) (e0 : Expr),
      isTrue (evalExpr db st [] (es.foldl .and e0)) =
        (isTrue (evalExpr db st [] e0) && holdsAll db st es)
  | [], e0 => by simp [holdsAll]
  | e :: rest, e0 => by
    simp only [List.foldl_cons, holdsAll]
    rw [isTrue_foldl_and db st rest (.and e0 e)]
    simp only [evalExpr, isTrue_andCell, Bool.and_assoc]

theorem evalSelect_pullupLeftStep (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (L R : List From)
    (qItems : List (Expr × String)) (qFroms : List From) (qConds : List Expr) (onExpr : Expr)
    (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    (locals corrs : List Expr) (hsp : splitLocalCorr S.length (width L) qConds = (locals, corrs))
    (hF : fromsNoLevel S.length qFroms = true) (hQI : itemsNoLevel S.length qItems = true)
    (hlf : exprsLiftable S.length (width L) corrs = true)
    (hnd : (qItems.map Prod.snd ++ liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length).Nodup)
    (hOn : onExpr.noColNames S.length (width L) (liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length) = true)
    (hR : fromsNoColNames S.length (width L) (liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length) R = true)
    (hIts : itemsNoColNames S.length (width L) (liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length) items = true)
    (hFilt : exprsNoColNames S.length (width L) (liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length) filter = true)
    (hGrp : optExprsNoColNames S.length (width L) (liftNames (uniqueBy id (exprsInnerCols (S.length + 1) corrs)).length) grp = true) :
    let refs := uniqueBy id (exprsInnerCols (S.length + 1) corrs)
    let aliases := liftNames refs.length
    let pairs := refs.zip aliases
    let qDer := (Select.mk false (qItems ++ liftItems S.length pairs) qFroms locals none [] 0 none).shiftDown S.length
    let lifted := exprsLiftInner S.length (width L) pairs corrs
    let newOn := lifted.foldl .and onExpr
    evalSelect db S (.mk d items (L ++ [.leftJoin [.derived qDer] newOn] ++ R) filter grp ord off lim) =
    evalSelect db S (.mk d items
      (L ++ [.leftJoin [.lateral (.mk false qItems qFroms qConds none [] 0 none)] onExpr] ++ R)
      filter grp ord off lim) := by
  intro refs aliases pairs qDer lifted newOn
  have hal_len : aliases.length = refs.length := by simp [aliases, liftNames]
  have hrefs_nd : refs.Nodup := uniqueBy_id_nodup _
  have hqnames_disj : ∀ x ∈ qItems.map Prod.snd, x ∉ aliases := fun x hx hm =>
    (List.pairwise_append.mp hnd).2.2 x hx x hm rfl
  have hal_nd : aliases.Nodup := (List.pairwise_append.mp hnd).2.1
  have hloc_no : exprsNoLevel S.length locals = true := by
    have h := splitLocalCorr_spec (α := α) db [] S.length (width L) qConds
    rw [hsp] at h
    exact h.1
  have hli_no : itemsNoLevel S.length (liftItems S.length pairs) = true := by
    induction pairs with
    | nil => rfl
    | cons pr rest ih =>
      simp only [liftItems, List.map_cons, itemsAllCols, Bool.and_eq_true]
      exact ⟨by simp [Expr.allCols, Nat.ne_of_gt (Nat.lt_succ_self S.length)], ih⟩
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
  have hmid : Forall2 (LevAgree (width L) aliases)
      (evalFroms db S (L ++ [.leftJoin [.lateral (.mk false qItems qFroms qConds none [] 0 none)] onExpr]) [[]])
      (evalFroms db S (L ++ [.leftJoin [.derived qDer] newOn]) [[]]) := by
    rw [evalFroms_append, evalFroms_append]
    simp only [evalFroms, crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil]
    apply Forall2.flatMap_same
    intro lv hlv
    obtain ⟨ext0, hext0, hlen0⟩ := evalFroms_prefix db S L [] lv hlv
    have hl : lv.length = width L := by rw [hext0, List.nil_append, hlen0]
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
    let keptLoc := (evalFroms db (S ++ [lv]) qFroms [[]]).filter fun c => holdsAll db (S ++ [lv, c]) locals
    have hlat_filt : (evalFroms db (S ++ [lv]) qFroms [[]]).filter (fun c => holdsAll db (S ++ [lv, c]) qConds) =
        keptLoc.filter fun c => holdsAll db (S ++ [lv, c]) corrs := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro c _
      have h := splitLocalCorr_spec (α := α) db (S ++ [lv, c]) S.length (width L) qConds
      rw [hsp] at h
      rw [h.2, Bool.and_comm]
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
    -- Show the matched lists are `Forall2 (LevAgree (width L) aliases)`.
    have hrow_agree : ∀ c : Level α,
        LevAgree (width L) aliases
          (lv ++ [lookupCell (evalItems db (S ++ [lv, c]) [c] qItems)])
          (lv ++ [lookupCell (evalItems db (S ++ [lv, c]) [c] qItems ++
            pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2))]) := by
      intro c
      refine ⟨lv, [], _, _, hl, (List.append_nil _).symm, (List.append_nil _).symm, ?_⟩
      intro col hnot
      unfold lookupCell
      rw [List.find?_append]
      cases (evalItems db (S ++ [lv, c]) [c] qItems).find? (·.1 == col) with
      | some _ => rfl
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
    have hms_agree : Forall2 (LevAgree (width L) aliases)
        ((List.map (fun r => lv ++ [r]) (evalItem db S lv (.lateral (.mk false qItems qFroms qConds none [] 0 none)))).filter
          fun lv' => isTrue (evalExpr db (S ++ [lv']) [] onExpr))
        ((List.map (fun r => lv ++ [r]) (evalItem db S lv (.derived qDer))).filter
          fun lv' => isTrue (evalExpr db (S ++ [lv']) [] newOn)) := by
      rw [hevLat, hevDer, hlat_filt, List.map_map, List.map_map, List.filter_map, List.filter_map]
      simp only [Function.comp_def]
      rw [List.filter_filter]
      have hfilt_eq :
          keptLoc.filter (fun c => isTrue (evalExpr db (S ++ [lv ++
            [lookupCell (evalItems db (S ++ [lv, c]) [c] qItems ++
              pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2))]]) [] newOn)) =
          keptLoc.filter (fun c => isTrue (evalExpr db (S ++ [lv ++
            [lookupCell (evalItems db (S ++ [lv, c]) [c] qItems)]]) [] onExpr) && holdsAll db (S ++ [lv, c]) corrs) := by
        apply List.filter_congr
        intro c _
        rw [show newOn = lifted.foldl .and onExpr from rfl, isTrue_foldl_and]
        have hon_eq : isTrue (evalExpr db (S ++ [lv ++ [lookupCell (evalItems db (S ++ [lv, c]) [c] qItems)]]) [] onExpr) =
            isTrue (evalExpr db (S ++ [lv ++ [lookupCell (evalItems db (S ++ [lv, c]) [c] qItems ++
              pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2))]]) [] onExpr) := by
          have hha := holdsAll_agree db S (es := [onExpr]) (by simpa [exprsNoColNames, exprsAllCols] using hOn) (hrow_agree c)
          simpa [holdsAll] using hha
        rw [← hon_eq]
        have hl' : lifted = exprsLiftInner S.length lv.length pairs corrs := by simp [lifted, hl]
        rw [hl']
        have hli := holdsAll_liftInner db S lv c
          (lookupCell (evalItems db (S ++ [lv, c]) [c] qItems ++
            pairs.map fun pr => (pr.2, lookupCol (S ++ [lv, c]) (S.length + 1) pr.1.1 pr.1.2)))
          [] pairs corrs (by simpa [hl] using hlf) (hcov_r c)
        simpa using congrArg (isTrue (evalExpr db (S ++ [lv ++ [lookupCell (evalItems db (S ++ [lv, c]) [c] qItems)]]) [] onExpr) && ·) hli
      rw [hfilt_eq]
      apply Forall2.of_map
      intro c _
      exact hrow_agree c
    generalize hml : ((List.map (fun r => lv ++ [r]) (evalItem db S lv (.lateral (.mk false qItems qFroms qConds none [] 0 none)))).filter
      fun lv' => isTrue (evalExpr db (S ++ [lv']) [] onExpr)) = msLat at hms_agree ⊢
    generalize hmd : ((List.map (fun r => lv ++ [r]) (evalItem db S lv (.derived qDer))).filter
      fun lv' => isTrue (evalExpr db (S ++ [lv']) [] newOn)) = msDer at hms_agree ⊢
    cases hms_agree with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact Forall2.cons ⟨lv, [], nullRow, nullRow, hl, (List.append_nil _).symm, (List.append_nil _).symm, fun _ _ => rfl⟩ Forall2.nil
    | cons h1 hrest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact Forall2.cons h1 hrest
  have hrows : Forall2 (LevAgree (width L) aliases)
      (evalFroms db S (L ++ [.leftJoin [.lateral (.mk false qItems qFroms qConds none [] 0 none)] onExpr] ++ R) [[]])
      (evalFroms db S (L ++ [.leftJoin [.derived qDer] newOn] ++ R) [[]]) := by
    have ha := evalFroms_append db S (L ++ [.leftJoin [.lateral (.mk false qItems qFroms qConds none [] 0 none)] onExpr]) R [[]]
    have hb := evalFroms_append db S (L ++ [.leftJoin [.derived qDer] newOn]) R [[]]
    rw [ha, hb]
    exact evalFroms_agree db S R hR hmid
  have hkept : Forall2 (LevAgree (width L) aliases)
      ((evalFroms db S (L ++ [.leftJoin [.lateral (.mk false qItems qFroms qConds none [] 0 none)] onExpr] ++ R) [[]]).filter
        fun cur => holdsAll db (S ++ [cur]) filter)
      ((evalFroms db S (L ++ [.leftJoin [.derived qDer] newOn] ++ R) [[]]).filter
        fun cur => holdsAll db (S ++ [cur]) filter) :=
    Forall2.filter (fun _ _ hab => holdsAll_agree db S hFilt hab) hrows
  exact evalSelect_of_kept_agree db S d items _ _ filter filter grp ord off lim hIts hGrp hkept

theorem tryPullupLeftSplit_sound (db : Tables α) (S : Stack α)
    {d items filter grp ord off lim L q onExpr R q'}
    (h : tryPullupLeftSplit S.length d items filter grp ord off lim L q onExpr R = some q') :
    evalSelect db S q' = evalSelect db S (.mk d items (L ++ [.leftJoin [.lateral q] onExpr] ++ R) filter grp ord off lim) := by
  unfold tryPullupLeftSplit at h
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
        exact evalSelect_pullupLeftStep db S d items L R qItems qFroms qConds onExpr filter grp ord off lim
          locals corrs hsp h1.1.1.2 h1.1.2 h1.2 h2.1.1.1.1.1 h2.1.1.1.1.2 h2.1.1.1.2 h2.1.1.2 h2.1.2 h2.2
      · cases h
    · cases h
  · cases h

theorem tryPullupLeftSplit_outputNames {lvl d items filter grp ord off lim L q onExpr R q'}
    (h : tryPullupLeftSplit lvl d items filter grp ord off lim L q onExpr R = some q') :
    q'.outputNames = items.map Prod.snd := by
  unfold tryPullupLeftSplit at h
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
    simp only [pullupStep, Option.orElse] at h
    cases h1 : (itemSplits froms).findSome? (fun (L, i, R) => tryPullupSplit S.length d items filter grp ord off lim L i R) with
    | some q1 =>
      rw [h1] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨⟨L, i, R⟩, hmem, htry⟩ := findSome?_some h1
      rw [itemSplits_spec hmem]
      exact tryPullupSplit_sound db S htry
    | none =>
      rw [h1] at h
      obtain ⟨⟨L, q0, onE, R⟩, hmem, htry⟩ := findSome?_some h
      rw [leftLateralSplits_spec hmem]
      exact tryPullupLeftSplit_sound db S htry

theorem pullupStep_outputNames {lvl : Nat} :
    ∀ {q q' : Select}, pullupStep lvl q = some q' → q'.outputNames = q.outputNames
  | .unionAll .., _, h => by simp [pullupStep] at h
  | .mk d items froms filter grp ord off lim, q', h => by
    simp only [pullupStep, Option.orElse] at h
    cases h1 : (itemSplits froms).findSome? (fun (L, i, R) => tryPullupSplit lvl d items filter grp ord off lim L i R) with
    | some q1 =>
      rw [h1] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨⟨L, i, R⟩, _, htry⟩ := findSome?_some h1
      exact tryPullupSplit_outputNames htry
    | none =>
      rw [h1] at h
      obtain ⟨⟨L, q0, onE, R⟩, _, htry⟩ := findSome?_some h
      exact tryPullupLeftSplit_outputNames htry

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
