import CypherLean.Sql
import CypherLean.Sql.Traverse

/-!
# Verified Semi-Join Reduction (`join.semi-reduce`)

Reduces trailing inner-joined base tables into correlated `EXISTS` semi-joins
when row multiplicity is irrelevant:

1. **`SELECT DISTINCT`** (Rule 1):
   For `SELECT DISTINCT items FROM pre, tbl WHERE filter` (with `GROUP BY = none`
   and `pre ≠ []`), if no expression in `items` references `(lvl, width pre)`,
   splits `filter` into `keepFilter` (independent of `(lvl, pos)`) and `semiFilter`
   (dependent on `(lvl, pos)`), and rewrites to:
   ```sql
   SELECT DISTINCT items FROM pre
   WHERE keepFilter AND EXISTS (SELECT 1 FROM tbl WHERE remap(semiFilter))
   ```
   Iterated to peel chains of trailing tables into nested `EXISTS` semi-joins.

2. **`EXISTS`** (Rule 2):
   For `EXISTS (SELECT [DISTINCT] items FROM pre, tbl WHERE filter [ORDER BY ...] [LIMIT lim])`
   with `GROUP BY = none`, `OFFSET = 0`, `lim ≠ some 0`, and `pre ≠ []`, peels
   trailing base tables into nested `EXISTS` semi-joins (dropping `DISTINCT`,
   `ORDER BY`, `LIMIT`, and replacing `items` with `SELECT 1`), since `EXISTS`
   only observes non-emptiness.

Main theorems (zero `sorry`, no `ValidDb` required):
- `semiJoinReduce_sound`: exact `evalQuery db` preservation.
- `semiJoinReduce_outputNames`: output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Column predicates, remapping, and trailing-table splitting -/

/-- Predicate accepting every column reference except `(lvl, pos)`. -/
def noRefPred (lvl pos : Nat) (l p : Nat) (_ : String) : Bool :=
  l != lvl || p != pos

/-- Whether an expression does not reference `(lvl, pos)`. -/
def noRefExpr (lvl pos : Nat) (e : Expr) : Bool :=
  e.allCols none (noRefPred lvl pos) 0

/-- Remap column references when moving a trailing table at `(lvl, pos)` into a
correlated `EXISTS` subquery at level `lvl + 1`:
- `(l, p)` with `l < lvl` stays `(l, p)`
- `(lvl, pos)` maps to `(lvl + 1, 0)`
- `(lvl, p)` with `p ≠ pos` stays `(lvl, p)`
- `(l, p)` with `l > lvl` shifts to `(l + 1, p)` -/
def remapColToSemi (lvl pos : Nat) (l p : Nat) (c : String) : Expr :=
  if l < lvl then .col l p c
  else if l == lvl then
    if p == pos then .col (lvl + 1) 0 c
    else .col lvl p c
  else .col (l + 1) p c

/-- Remap all column references in `e` for the correlated `EXISTS` subquery. -/
def remapToSemi (lvl pos : Nat) (e : Expr) : Expr :=
  e.mapCols none (remapColToSemi lvl pos) 0

/-- Split a non-empty `FROM` list of length ≥ 2 ending in `.item (.table tbl)`
into `(pre, tbl)` with `pre ≠ []`. -/
def splitTrailingTable : List From → Option (List From × String)
  | [] => none
  | [_] => none
  | f :: rest =>
    match rest.getLast? with
    | some (.item (.table tbl)) => some (f :: rest.dropLast, tbl)
    | _ => none

/-! ## Rule 1 (`SELECT DISTINCT`) and Rule 2 (`EXISTS`) transformations -/

/-- One step of Rule 1: peel a trailing base table from an ungrouped `SELECT DISTINCT`
when `items` does not reference its position. -/
def semiJoinReduceDistinctStep (lvl : Nat) : Select → Select
  | .mk true items froms filter none ord off lim =>
    match splitTrailingTable froms with
    | some (pre, tbl) =>
      let pos := width pre
      if itemsAllCols none (noRefPred lvl pos) 0 items then
        let keepFilter := filter.filter (noRefExpr lvl pos)
        let semiFilter := filter.filter (fun e => !noRefExpr lvl pos e)
        let semiSub := Select.mk false [(.lit (.int 1), "_")] [.item (.table tbl)]
          (exprsMapCols none (remapColToSemi lvl pos) 0 semiFilter) none [] 0 none
        .mk true items pre (keepFilter ++ [.exists semiSub]) none ord off lim
      else .mk true items froms filter none ord off lim
    | none => .mk true items froms filter none ord off lim
  | q => q

/-- Iterate Rule 1 up to `fuel` times. -/
def semiJoinReduceDistinctLoop (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | fuel + 1, q => semiJoinReduceDistinctLoop lvl fuel (semiJoinReduceDistinctStep lvl q)

/-- Repeatedly apply Rule 1 to an ungrouped `SELECT DISTINCT`. -/
def semiJoinReduceDistinct (lvl : Nat) : Select → Select
  | q@(.mk true _ froms _ none _ _ _) => semiJoinReduceDistinctLoop lvl froms.length q
  | q => q

/-- One step of Rule 2: peel a trailing base table from an ungrouped, zero-offset,
non-`LIMIT 0` subquery used inside `EXISTS`. -/
def semiJoinReduceExistsStep (lvl : Nat) : Select → Select
  | .mk d items froms filter none ord 0 lim =>
    if lim == some 0 then .mk d items froms filter none ord 0 lim
    else
      match splitTrailingTable froms with
      | some (pre, tbl) =>
        let pos := width pre
        let keepFilter := filter.filter (noRefExpr lvl pos)
        let semiFilter := filter.filter (fun e => !noRefExpr lvl pos e)
        let semiSub := Select.mk false [(.lit (.int 1), "_")] [.item (.table tbl)]
          (exprsMapCols none (remapColToSemi lvl pos) 0 semiFilter) none [] 0 none
        .mk false [(.lit (.int 1), "_")] pre (keepFilter ++ [.exists semiSub]) none [] 0 none
      | none => .mk d items froms filter none ord 0 lim
  | q => q

/-- Iterate Rule 2 up to `fuel` times. -/
def semiJoinReduceExistsLoop (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | fuel + 1, q => semiJoinReduceExistsLoop lvl fuel (semiJoinReduceExistsStep lvl q)

/-- Repeatedly apply Rule 2 to a subquery inside `EXISTS`. -/
def semiJoinReduceExists (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms _ none _ 0 _) => semiJoinReduceExistsLoop lvl froms.length q
  | q => q

mutual
/-- Rewrite direct `.exists` subqueries inside an expression (without descending into
`.sub` or inside `.exists`, which `transformBottomUp` already visited). -/
def rewriteExistsExpr (lvl : Nat) : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (rewriteExistsExpr lvl a) (rewriteExistsExpr lvl b)
  | .arith op a b => .arith op (rewriteExistsExpr lvl a) (rewriteExistsExpr lvl b)
  | .and a b => .and (rewriteExistsExpr lvl a) (rewriteExistsExpr lvl b)
  | .or a b => .or (rewriteExistsExpr lvl a) (rewriteExistsExpr lvl b)
  | .strPred op a b => .strPred op (rewriteExistsExpr lvl a) (rewriteExistsExpr lvl b)
  | .not a => .not (rewriteExistsExpr lvl a)
  | .isNull a => .isNull (rewriteExistsExpr lvl a)
  | .isNotNull a => .isNotNull (rewriteExistsExpr lvl a)
  | .size a => .size (rewriteExistsExpr lvl a)
  | .abs a => .abs (rewriteExistsExpr lvl a)
  | .agg fn a => .agg fn (rewriteExistsExpr lvl a)
  | .caseWhen arms e => .caseWhen (rewriteExistsArms lvl arms) (rewriteExistsExpr lvl e)
  | .array xs => .array (rewriteExistsExprs lvl xs)
  | .fn n xs => .fn n (rewriteExistsExprs lvl xs)
  | .exists q => .exists (semiJoinReduceExists lvl q)
  | .sub q => .sub q

def rewriteExistsArms (lvl : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (rewriteExistsExpr lvl c, rewriteExistsExpr lvl v) :: rewriteExistsArms lvl rest

def rewriteExistsExprs (lvl : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => rewriteExistsExpr lvl e :: rewriteExistsExprs lvl rest
end

def rewriteExistsExprLists (lvl : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => rewriteExistsExprs lvl xs :: rewriteExistsExprLists lvl rest

def rewriteExistsNamedExprs (lvl : Nat) : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, rewriteExistsExpr lvl e) :: rewriteExistsNamedExprs lvl rest

def rewriteExistsKeyFilters (lvl : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, rewriteExistsExpr lvl e) :: rewriteExistsKeyFilters lvl rest

def rewriteExistsItems (lvl : Nat) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (rewriteExistsExpr lvl e, n) :: rewriteExistsItems lvl rest

def rewriteExistsOptExprs (lvl : Nat) : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (rewriteExistsExprs lvl ks)

def rewriteExistsFroms (lvl : Nat) : List From → List From
  | [] => []
  | .item i :: rest => .item i :: rewriteExistsFroms lvl rest
  | .leftJoin is on :: rest => .leftJoin is (rewriteExistsExpr (lvl + 1) on) :: rewriteExistsFroms lvl rest

/-- `onItem` hook for `transformBottomUp`: apply Rule 2 to `.exists` inside item expressions. -/
def semiJoinReduceOnItem (lvl : Nat) : Item → Item
  | .unnest e => .unnest (rewriteExistsExpr (lvl + 1) e)
  | .reach et near far tt tk sk => .reach et near far tt tk (rewriteExistsExprs (lvl + 1) sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (rewriteExistsExprs (lvl + 1) sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (rewriteExistsExprs (lvl + 1) sk)
      (rewriteExistsNamedExprs (lvl + 1) sc)
      (rewriteExistsExprLists (lvl + 1) prior)
      (rewriteExistsKeyFilters (lvl + 1) kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail seed et near far eid tt tk tc md (rewriteExistsKeyFilters lvl kf)
  | i => i

/-- `onSelect` hook for `transformBottomUp`: apply Rule 2 to direct `.exists` predicates
in the `Select`'s clauses, then apply Rule 1 (`SELECT DISTINCT` semi-join reduction). -/
def semiJoinReduceOnSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    semiJoinReduceDistinct lvl
      (.mk d (rewriteExistsItems (lvl + 1) items) (rewriteExistsFroms lvl froms)
        (rewriteExistsExprs (lvl + 1) filter) (rewriteExistsOptExprs (lvl + 1) grp) ord off lim)
  | q => q

/-- Full `join.semi-reduce` pass over a SQL query. -/
def semiJoinReduce (q : Query) : Query :=
  q.transformBottomUp semiJoinReduceOnItem semiJoinReduceOnSelect 0

/-! ## Output-name preservation -/

private theorem rewriteExistsItems_names (lvl : Nat) :
    ∀ its : List (Expr × String), (rewriteExistsItems lvl its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [rewriteExistsItems, rewriteExistsItems_names lvl rest]

private theorem semiJoinReduceDistinctStep_outputNames (lvl : Nat) :
    ∀ q : Select, (semiJoinReduceDistinctStep lvl q).outputNames = q.outputNames
  | .mk true items froms filter none ord off lim => by
    simp only [semiJoinReduceDistinctStep]
    cases splitTrailingTable froms with
    | none => rfl
    | some p =>
      dsimp only
      split <;> rfl
  | .mk false .. | .mk true _ _ _ (some _) .. | .unionAll .. => rfl

private theorem semiJoinReduceDistinctLoop_outputNames (lvl : Nat) :
    ∀ (fuel : Nat) (q : Select), (semiJoinReduceDistinctLoop lvl fuel q).outputNames = q.outputNames
  | 0, _ => rfl
  | fuel + 1, q => by
    simp only [semiJoinReduceDistinctLoop]
    rw [semiJoinReduceDistinctLoop_outputNames lvl fuel, semiJoinReduceDistinctStep_outputNames]

private theorem semiJoinReduceDistinct_outputNames (lvl : Nat) :
    ∀ q : Select, (semiJoinReduceDistinct lvl q).outputNames = q.outputNames
  | .mk true _ froms _ none _ _ _ =>
    semiJoinReduceDistinctLoop_outputNames lvl froms.length _
  | .mk false .. | .mk true _ _ _ (some _) .. | .unionAll .. => rfl

private theorem semiJoinReduceOnSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (semiJoinReduceOnSelect lvl q).outputNames = q.outputNames
  | .mk d items froms filter grp ord off lim => by
    simp only [semiJoinReduceOnSelect]
    rw [semiJoinReduceDistinct_outputNames]
    simp [Select.outputNames, rewriteExistsItems_names]
  | .unionAll .. => rfl

theorem semiJoinReduce_outputNames (q : Query) :
    (semiJoinReduce q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ semiJoinReduceOnSelect_outputNames 0 q

/-! ## Soundness proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-! ### Helper: `allCols none (fun _ _ _ => true) 0` is always `true` -/

mutual
private theorem Expr.allCols_true : ∀ e : Expr, e.allCols none (fun _ _ _ => true) 0 = true
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp [Expr.allCols, a.allCols_true, b.allCols_true]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => a.allCols_true
  | .caseWhen arms e => by simp [Expr.allCols, armsAllCols_true arms, e.allCols_true]
  | .array xs | .fn _ xs => exprsAllCols_true xs
  | .exists q | .sub q => q.allCols_true

private theorem armsAllCols_true : ∀ arms : List (Expr × Expr), armsAllCols none (fun _ _ _ => true) 0 arms = true
  | [] => rfl
  | (c, v) :: rest => by simp [armsAllCols, c.allCols_true, v.allCols_true, armsAllCols_true rest]

private theorem exprsAllCols_true : ∀ xs : List Expr, exprsAllCols none (fun _ _ _ => true) 0 xs = true
  | [] => rfl
  | e :: rest => by simp [exprsAllCols, e.allCols_true, exprsAllCols_true rest]

private theorem exprListsAllCols_true : ∀ xss : List (List Expr), exprListsAllCols none (fun _ _ _ => true) 0 xss = true
  | [] => rfl
  | xs :: rest => by simp [exprListsAllCols, exprsAllCols_true xs, exprListsAllCols_true rest]

private theorem namedExprsAllCols_true : ∀ xs : List (String × Expr), namedExprsAllCols none (fun _ _ _ => true) 0 xs = true
  | [] => rfl
  | (_, e) :: rest => by simp [namedExprsAllCols, e.allCols_true, namedExprsAllCols_true rest]

private theorem keyFiltersAllCols_true : ∀ kf : List (Nat × Expr), keyFiltersAllCols none (fun _ _ _ => true) 0 kf = true
  | [] => rfl
  | (_, e) :: rest => by simp [keyFiltersAllCols, e.allCols_true, keyFiltersAllCols_true rest]

private theorem itemsAllCols_true : ∀ its : List (Expr × String), itemsAllCols none (fun _ _ _ => true) 0 its = true
  | [] => rfl
  | (e, _) :: rest => by simp [itemsAllCols, e.allCols_true, itemsAllCols_true rest]

private theorem Item.allCols_true : ∀ i : Item, i.allCols none (fun _ _ _ => true) 0 = true
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp [Item.allCols, q.allCols_true]
  | .lateral q => by simp [Item.allCols, nextDepth, q.allCols_true]
  | .unnest e => by simp [Item.allCols, nextDepth, e.allCols_true]
  | .reach _ _ _ _ _ sk => by simp [Item.allCols, nextDepth, exprsAllCols_true sk]
  | .minDepthReach _ _ _ _ _ sk => by simp [Item.allCols, nextDepth, exprsAllCols_true sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp [Item.allCols, nextDepth, exprsAllCols_true sk, namedExprsAllCols_true sc,
      exprListsAllCols_true prior, keyFiltersAllCols_true kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp [Item.allCols, seed.allCols_true, keyFiltersAllCols_true kf]

private theorem itemListAllCols_true : ∀ is : List Item, itemListAllCols none (fun _ _ _ => true) 0 is = true
  | [] => rfl
  | i :: rest => by simp [itemListAllCols, i.allCols_true, itemListAllCols_true rest]

private theorem fromsAllCols_true : ∀ fs : List From, fromsAllCols none (fun _ _ _ => true) 0 fs = true
  | [] => rfl
  | .item i :: rest => by simp [fromsAllCols, i.allCols_true, fromsAllCols_true rest]
  | .leftJoin is on :: rest => by
    simp [fromsAllCols, nextDepth, itemListAllCols_true is, on.allCols_true, fromsAllCols_true rest]

private theorem optExprsAllCols_true : ∀ opt : Option (List Expr), optExprsAllCols none (fun _ _ _ => true) 0 opt = true
  | none => rfl
  | some ks => exprsAllCols_true ks

private theorem Select.allCols_true : ∀ q : Select, q.allCols none (fun _ _ _ => true) 0 = true
  | .mk _ items froms filter grp _ _ _ => by
    simp [Select.allCols, nextDepth, itemsAllCols_true items, fromsAllCols_true froms,
      exprsAllCols_true filter, optExprsAllCols_true grp]
  | .unionAll _ a b => by simp [Select.allCols, a.allCols_true, b.allCols_true]
end

/-! ### Helper: `splitTrailingTable` decomposition -/

private theorem list_dropLast_append_getLast? {β : Type} :
    ∀ {xs : List β} {x : β}, xs.getLast? = some x → xs = xs.dropLast ++ [x]
  | [], _, h => by simp at h
  | [a], x, h => by simp at h; subst h; rfl
  | a :: b :: rest, x, h => by
    have ih := list_dropLast_append_getLast? (xs := b :: rest) (x := x) (by simpa using h)
    simpa [List.dropLast] using congrArg (a :: ·) ih

private theorem splitTrailingTable_eq {fs pre : List From} {tbl : String}
    (h : splitTrailingTable fs = some (pre, tbl)) :
    fs = pre ++ [.item (.table tbl)] := by
  cases fs with
  | nil => simp [splitTrailingTable] at h
  | cons f rest =>
    cases rest with
    | nil => simp [splitTrailingTable] at h
    | cons g rest' =>
      simp only [splitTrailingTable] at h
      cases hlast : (g :: rest').getLast? with
      | none => simp [hlast] at h
      | some last =>
        rw [hlast] at h
        cases last with
        | leftJoin _ _ => simp at h
        | item it =>
          cases it with
          | table t =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hsplit := list_dropLast_append_getLast? hlast
            exact congrArg (f :: ·) hsplit
          | _ => simp at h

/-! ### Helper: `lookupCol` framing and remapping lemmas -/

private theorem lookupCol_append_row_eq (S : Stack α) (lv : Level α) (row : Row α) (ext : Stack α)
    (l p : Nat) (c : String) (h : noRefPred S.length lv.length l p c = true) :
    lookupCol (S ++ [lv] ++ ext) l p c = lookupCol (S ++ [lv ++ [row]] ++ ext) l p c := by
  unfold lookupCol
  by_cases hlt : l < S.length
  · rw [List.append_assoc, List.append_assoc,
      List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · by_cases heq : l = S.length
    · subst heq
      rw [List.getElem?_append_left (by simp), List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      rw [List.getElem?_append_left (by simp), List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      dsimp only
      simp only [noRefPred, bne_self_eq_false, Bool.false_or, bne_iff_ne] at h
      by_cases hp : p < lv.length
      · rw [List.getElem?_append_left hp]
      · have hp' : lv.length + 1 ≤ p := by omega
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · have hgt : S.length + 1 ≤ l := by omega
      have hlen1 : (S ++ [lv]).length = S.length + 1 := by simp
      have hlen2 : (S ++ [lv ++ [row]]).length = S.length + 1 := by simp
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen1, hlen2]

private theorem evalItems_noRef_eq (db : Tables α) (S : Stack α) (lv : Level α) (row : Row α)
    (items : List (Expr × String))
    (h : itemsAllCols none (noRefPred S.length lv.length) 0 items = true) :
    evalItems db (S ++ [lv]) [lv] items = evalItems db (S ++ [lv ++ [row]]) [lv ++ [row]] items := by
  let R : Nat → Stack α → Stack α → Prop := fun _ S1 S2 =>
    ∃ ext, S1 = S ++ [lv ++ [row]] ++ ext ∧ S2 = S ++ [lv] ++ ext
  have hR : R 0 (S ++ [lv ++ [row]]) (S ++ [lv]) := ⟨[], by simp, by simp⟩
  have hgrp : Forall2 (fun l1 l2 => R 0 ((S ++ [lv ++ [row]]).dropLast ++ [l1]) ((S ++ [lv]).dropLast ++ [l2]))
      [lv ++ [row]] [lv] :=
    .cons (by simp only [List.dropLast_concat]; exact hR) .nil
  exact evalItems_allCols_congr (R := R)
    (fun _ S1 S2 lv' ⟨ext, h1, h2⟩ => ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
    (fun _ _ _ _ hst => by simp at hst)
    (fun _ S1 S2 l p c ⟨ext, h1, h2⟩ hp => by
      subst h1; subst h2
      exact lookupCol_append_row_eq S lv row ext l p c hp)
    hR hgrp items h

private theorem evalExpr_noRef_eq (db : Tables α) (S : Stack α) (lv : Level α) (row : Row α)
    (e : Expr) (h : noRefExpr S.length lv.length e = true) :
    evalExpr db (S ++ [lv]) [] e = evalExpr db (S ++ [lv ++ [row]]) [] e := by
  let R : Nat → Stack α → Stack α → Prop := fun _ S1 S2 =>
    ∃ ext, S1 = S ++ [lv ++ [row]] ++ ext ∧ S2 = S ++ [lv] ++ ext
  exact evalExpr_allCols_congr (R := R)
    (fun _ S1 S2 lv' ⟨ext, h1, h2⟩ => ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
    (fun _ _ _ _ hst => by simp at hst)
    (fun _ S1 S2 l p c ⟨ext, h1, h2⟩ hp => by
      subst h1; subst h2
      exact lookupCol_append_row_eq S lv row ext l p c hp)
    ⟨[], by simp, by simp⟩ .nil e h

private theorem holdsAll_noRef_eq (db : Tables α) (S : Stack α) (lv : Level α) (row : Row α) :
    ∀ fs : List Expr, (∀ e ∈ fs, noRefExpr S.length lv.length e = true) →
      holdsAll db (S ++ [lv]) fs = holdsAll db (S ++ [lv ++ [row]]) fs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [holdsAll]
    rw [evalExpr_noRef_eq db S lv row e (h e (by simp)),
      holdsAll_noRef_eq db S lv row rest (fun e' he' => h e' (by simp [he']))]

private theorem lookupCol_remapToSemi (S : Stack α) (lv : Level α) (row : Row α) (ext : Stack α)
    (l p : Nat) (c : String) :
    evalExpr db (S ++ [lv, [row]] ++ ext) grp2 (remapColToSemi S.length lv.length l p c) =
      lookupCol (S ++ [lv ++ [row]] ++ ext) l p c := by
  simp only [remapColToSemi]
  split
  · rename_i hlt
    simp only [evalExpr, lookupCol]
    rw [List.append_assoc, List.append_assoc,
      List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rename_i hnlt
    split
    · rename_i heq
      have hlv : l = S.length := by simpa using heq
      subst hlv
      split
      · rename_i hp
        have hp' : p = lv.length := by simpa using hp
        subst hp'
        simp only [evalExpr, lookupCol]
        have h1 : (S ++ [lv, [row]] ++ ext)[S.length + 1]? = some [row] := by
          rw [List.getElem?_append_left (by simp),
            List.getElem?_append_right (by omega)]
          have : S.length + 1 - S.length = 1 := by omega
          rw [this]; rfl
        have h2 : (S ++ [lv ++ [row]] ++ ext)[S.length]? = some (lv ++ [row]) := by
          rw [List.getElem?_append_left (by simp),
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        rw [h1, h2]
        simp [List.getElem?_append_right (Nat.le_refl _)]
      · rename_i hnp
        have hpne : p ≠ lv.length := by simpa using hnp
        simp only [evalExpr, lookupCol]
        have h1 : (S ++ [lv, [row]] ++ ext)[S.length]? = some lv := by
          rw [List.getElem?_append_left (by simp),
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        have h2 : (S ++ [lv ++ [row]] ++ ext)[S.length]? = some (lv ++ [row]) := by
          rw [List.getElem?_append_left (by simp),
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        rw [h1, h2]
        dsimp only
        by_cases hp : p < lv.length
        · rw [List.getElem?_append_left hp]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
    · rename_i hneq
      have hgt : S.length + 1 ≤ l := by
        have : l ≠ S.length := by simpa using hneq
        omega
      simp only [evalExpr, lookupCol]
      have hlen1 : (S ++ [lv, [row]]).length = S.length + 2 := by simp
      have hlen2 : (S ++ [lv ++ [row]]).length = S.length + 1 := by simp
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen1, hlen2]
      have hsub : l + 1 - (S.length + 2) = l - (S.length + 1) := by omega
      rw [hsub]

private theorem holdsAll_remapToSemi (db : Tables α) (S : Stack α) (lv : Level α) (row : Row α)
    (fs : List Expr) :
    holdsAll db (S ++ [lv, [row]]) (exprsMapCols none (remapColToSemi S.length lv.length) 0 fs) =
      holdsAll db (S ++ [lv ++ [row]]) fs := by
  let R : Nat → Stack α → Stack α → Prop := fun _ S1 S2 =>
    ∃ ext, S1 = S ++ [lv ++ [row]] ++ ext ∧ S2 = S ++ [lv, [row]] ++ ext
  have hs : MapColsSpec db none (fun _ _ _ => true) (remapColToSemi S.length lv.length) R :=
    { push := fun _ _ _ lv' ⟨ext, h1, h2⟩ _ =>
        ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩
      onStop := fun _ _ _ _ hst => by simp at hst
      onCol := fun _ _ _ _ _ l p c ⟨ext, h1, h2⟩ _ _ => by
        subst h1; subst h2
        exact lookupCol_remapToSemi S lv row ext l p c }
  have hR : R 0 (S ++ [lv ++ [row]]) (S ++ [lv, [row]]) := ⟨[], by simp, by simp⟩
  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
    evalValues_mapCols hs hR .nil fs (exprsAllCols_true fs)]

/-! ### Helper: filter splitting and `EXISTS` evaluation -/

private theorem holdsAll_partition (db : Tables α) (T : Stack α) (pred : Expr → Bool) :
    ∀ fs : List Expr,
      holdsAll db T fs = (holdsAll db T (fs.filter pred) && holdsAll db T (fs.filter (fun e => !pred e)))
  | [] => rfl
  | e :: rest => by
    have ih := holdsAll_partition db T pred rest
    cases hp : pred e with
    | true =>
      simp only [holdsAll, List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ih, Bool.and_assoc]
    | false =>
      simp only [holdsAll, List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        ih, Bool.and_left_comm]

private theorem isEmpty_map {β γ : Type} (f : β → γ) (xs : List β) :
    (xs.map f).isEmpty = xs.isEmpty := by
  cases xs <;> rfl

private theorem evalSemiSub_isEmpty (db : Tables α) (S : Stack α) (lv : Level α)
    (tbl : String) (semiFilter' : List Expr) :
    (evalSelect db (S ++ [lv])
      (.mk false [(.lit (.int 1), "_")] [.item (.table tbl)] semiFilter' none [] 0 none)).isEmpty =
      ((db tbl).filter fun row => holdsAll db (S ++ [lv, [row]]) semiFilter').isEmpty := by
  unfold evalSelect
  simp only [Bool.false_eq_true, ↓reduceIte, orderRows_nil, window, List.drop_zero,
    evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    isEmpty_map]
  rw [List.filter_map, isEmpty_map]
  congr 1
  apply List.filter_congr
  intro row _
  simp [List.append_assoc]

private theorem isTrue_evalExists_semiSub (db : Tables α) (S : Stack α) (lv : Level α)
    (tbl : String) (semiFilter' : List Expr) :
    isTrue (evalExpr db (S ++ [lv]) []
      (.exists (.mk false [(.lit (.int 1), "_")] [.item (.table tbl)] semiFilter' none [] 0 none))) =
      !((db tbl).filter fun row => holdsAll db (S ++ [lv, [row]]) semiFilter').isEmpty := by
  simp only [evalExpr, isTrue, truthOf, Option.bind, Scalar.truth_ofBool, evalSemiSub_isEmpty]
  cases ((db tbl).filter fun row => holdsAll db (S ++ [lv, [row]]) semiFilter').isEmpty <;> rfl

/-! ### Helper: `uniqueBy id` over contiguous replicate blocks -/

private theorem uniqueBy_id_cons_congr {β : Type} [DecidableEq β] (v : β) {ys zs : List β}
    (h : uniqueBy id ys = uniqueBy id zs) :
    uniqueBy id (v :: ys) = uniqueBy id (v :: zs) := by
  simp only [uniqueBy]
  have hany : ys.any (fun y => decide (id y = id v)) = zs.any (fun y => decide (id y = id v)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, id, decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, mem_uniqueBy_id.mp (h ▸ mem_uniqueBy_id.mpr hy), rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, mem_uniqueBy_id.mp (h.symm ▸ mem_uniqueBy_id.mpr hy), rfl⟩
  rw [hany, h]

private theorem uniqueBy_id_replicate_succ {β : Type} [DecidableEq β] (v : β) (rest : List β) :
    ∀ k : Nat, uniqueBy id (List.replicate (k + 1) v ++ rest) = uniqueBy id (v :: rest)
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append]
    simp only [uniqueBy]
    have hany : (List.replicate (k + 1) v ++ rest).any (fun y => decide (id y = id v)) = true := by
      simp only [List.any_eq_true, id, decide_eq_true_eq]
      exact ⟨v, List.mem_append_left _ (by simp [List.replicate_succ]), rfl⟩
    simp only [hany, ↓reduceIte]
    exact uniqueBy_id_replicate_succ v rest k

private theorem uniqueBy_id_flatMap_replicate {β γ : Type} [DecidableEq β]
    (xs : List γ) (f : γ → β) (n : γ → Nat) :
    uniqueBy id (xs.flatMap fun x => List.replicate (n x) (f x)) =
      uniqueBy id (xs.flatMap fun x => if n x = 0 then [] else [f x]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    cases hn : n x with
    | zero => simpa using ih
    | succ k =>
      simp only [Nat.add_one_ne_zero, ↓reduceIte, List.singleton_append]
      rw [uniqueBy_id_replicate_succ, uniqueBy_id_cons_congr (f x) ih]

/-! ### Rule 1 soundness (`SELECT DISTINCT`) -/

theorem semiJoinReduceDistinctStep_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (semiJoinReduceDistinctStep S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => rfl
    | true =>
      cases grp with
      | some _ => rfl
      | none =>
        simp only [semiJoinReduceDistinctStep]
        cases hsp : splitTrailingTable froms with
        | none => rfl
        | some pt =>
          obtain ⟨pre, tbl⟩ := pt
          dsimp only
          split
          · rename_i hitems
            have hfroms_eq : froms = pre ++ [.item (.table tbl)] := splitTrailingTable_eq hsp
            subst hfroms_eq
            let pos := width pre
            let keepFilter := filter.filter (noRefExpr S.length pos)
            let semiFilter := filter.filter (fun e => !noRefExpr S.length pos e)
            let semiFilter' := exprsMapCols none (remapColToSemi S.length pos) 0 semiFilter
            let semiSub := Select.mk false [(.lit (.int 1), "_")] [.item (.table tbl)] semiFilter' none [] 0 none
            unfold evalSelect
            apply congrArg (fun out => window off lim (orderRows ord out))
            simp only [↓reduceIte, List.map_map]
            let preRows := evalFroms db S pre [[]]
            have hlen : ∀ lv ∈ preRows, lv.length = pos := fun lv hlv => by
              have := evalFroms_width_eq db S pre 0 [[]] (fun _ h => by simp at h; simp [h]) lv hlv
              simpa [pos] using this
            let countFn : Level α → Nat := fun lv =>
              if holdsAll db (S ++ [lv]) keepFilter then
                ((db tbl).filter fun row => holdsAll db (S ++ [lv, [row]]) semiFilter').length
              else 0
            let valFn : Level α → OutRow α := fun lv => evalItems db (S ++ [lv]) [lv] items
            have hrhs :
                (((evalFroms db S (pre ++ [.item (.table tbl)]) [[]]).filter
                    fun lv => holdsAll db (S ++ [lv]) filter).map
                  fun lv => evalItems db (S ++ [lv]) [lv] items) =
                preRows.flatMap (fun lv => List.replicate (countFn lv) (valFn lv)) := by
              rw [evalFroms_append]
              change (((evalFroms db S [.item (.table tbl)] preRows).filter
                  fun lv => holdsAll db (S ++ [lv]) filter).map
                fun lv => evalItems db (S ++ [lv]) [lv] items) = _
              simp only [evalFroms, evalItem, List.filter_flatMap, List.map_flatMap]
              apply flatMap_congr'
              intro lv hlv
              have hlv_len : lv.length = pos := hlen lv hlv
              rw [List.filter_map, List.map_map]
              have hfilt : ((db tbl).filter fun row => holdsAll db (S ++ [lv ++ [row]]) filter) =
                  if holdsAll db (S ++ [lv]) keepFilter then
                    (db tbl).filter fun row => holdsAll db (S ++ [lv, [row]]) semiFilter'
                  else [] := by
                have hpt : ∀ row : Row α, holdsAll db (S ++ [lv ++ [row]]) filter =
                    (holdsAll db (S ++ [lv]) keepFilter && holdsAll db (S ++ [lv, [row]]) semiFilter') := by
                  intro row
                  rw [holdsAll_partition db (S ++ [lv ++ [row]]) (noRefExpr S.length pos) filter]
                  have hk : holdsAll db (S ++ [lv ++ [row]]) keepFilter = holdsAll db (S ++ [lv]) keepFilter :=
                    (holdsAll_noRef_eq db S lv row keepFilter (fun e he => by
                      rw [hlv_len]; exact (List.mem_filter.mp he).2)).symm
                  have hs : holdsAll db (S ++ [lv ++ [row]]) semiFilter =
                      holdsAll db (S ++ [lv, [row]]) semiFilter' := by
                    simpa only [semiFilter', ← hlv_len] using (holdsAll_remapToSemi db S lv row semiFilter).symm
                  rw [hk, hs]
                cases hk : holdsAll db (S ++ [lv]) keepFilter with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  apply List.filter_eq_nil_iff.mpr
                  intro row _
                  simp [hpt row, hk]
                | true =>
                  simp only [↓reduceIte]
                  apply List.filter_congr
                  intro row _
                  simp [hpt row, hk]
              change ((db tbl).filter fun row => holdsAll db (S ++ [lv ++ [row]]) filter).map
                  ((fun lv' => evalItems db (S ++ [lv']) [lv'] items) ∘ fun row => lv ++ [row]) = _
              rw [hfilt]
              cases hk : holdsAll db (S ++ [lv]) keepFilter with
              | false => simp [countFn, hk]
              | true =>
                simp only [countFn, hk, ↓reduceIte]
                have hmap : ∀ rows : List (Row α),
                    (rows.map ((fun lv' => evalItems db (S ++ [lv']) [lv'] items) ∘ fun row => lv ++ [row])) =
                      List.replicate rows.length (valFn lv) := by
                  intro rows
                  induction rows with
                  | nil => rfl
                  | cons r rs ih =>
                    simp only [List.map_cons, Function.comp, List.length_cons, List.replicate_succ]
                    rw [← evalItems_noRef_eq db S lv r items (by rw [hlv_len]; exact hitems), ih]
                exact hmap _
            have hlhs :
                ((preRows.filter fun lv => holdsAll db (S ++ [lv]) (keepFilter ++ [.exists semiSub])).map
                  fun lv => evalItems db (S ++ [lv]) [lv] items) =
                preRows.flatMap (fun lv => if countFn lv = 0 then [] else [valFn lv]) := by
              clear hrhs
              induction preRows with
              | nil => rfl
              | cons lv rest ih =>
                simp only [List.filter_cons, List.flatMap_cons]
                have hcond : holdsAll db (S ++ [lv]) (keepFilter ++ [.exists semiSub]) =
                    !(countFn lv == 0) := by
                  rw [holdsAll_append, holdsAll_single, isTrue_evalExists_semiSub]
                  cases hk : holdsAll db (S ++ [lv]) keepFilter with
                  | false => simp [countFn, hk]
                  | true =>
                    simp only [countFn, hk, ↓reduceIte, Bool.true_and]
                    cases ((db tbl).filter fun row => holdsAll db (S ++ [lv, [row]]) semiFilter') <;> rfl
                rw [hcond]
                cases hc : countFn lv with
                | zero => simpa using ih
                | succ k => simp [valFn, ih]
            have hgoal :
                uniqueBy id ((preRows.filter fun lv => holdsAll db (S ++ [lv]) (keepFilter ++ [.exists semiSub])).map
                  (Function.comp (fun p => evalItems db (S ++ [p.1]) p.2 items) (fun lv => (lv, [lv])))) =
                uniqueBy id (((evalFroms db S (pre ++ [.item (.table tbl)]) [[]]).filter
                  fun lv => holdsAll db (S ++ [lv]) filter).map
                  (Function.comp (fun p => evalItems db (S ++ [p.1]) p.2 items) (fun lv => (lv, [lv])))) := by
              change uniqueBy id ((preRows.filter _).map fun lv => evalItems db (S ++ [lv]) [lv] items) =
                uniqueBy id (((evalFroms db S (pre ++ [.item (.table tbl)]) [[]]).filter _).map
                  fun lv => evalItems db (S ++ [lv]) [lv] items)
              rw [hlhs, hrhs]
              exact (uniqueBy_id_flatMap_replicate preRows valFn countFn).symm
            exact hgoal
          · rfl

theorem semiJoinReduceDistinctLoop_sound (db : Tables α) (S : Stack α) :
    ∀ (fuel : Nat) (q : Select),
      evalSelect db S (semiJoinReduceDistinctLoop S.length fuel q) = evalSelect db S q
  | 0, _ => rfl
  | fuel + 1, q => by
    simp only [semiJoinReduceDistinctLoop]
    rw [semiJoinReduceDistinctLoop_sound db S fuel, semiJoinReduceDistinctStep_sound]

theorem semiJoinReduceDistinct_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (semiJoinReduceDistinct S.length q) = evalSelect db S q := by
  cases q with
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => rfl
    | true =>
      cases grp with
      | some _ => rfl
      | none => exact semiJoinReduceDistinctLoop_sound db S froms.length _
  | unionAll _ _ _ => rfl

/-! ### Rule 2 soundness (`EXISTS`) -/

private theorem uniqueBy_isEmpty {β γ : Type} [DecidableEq β] (f : γ → β) :
    ∀ xs : List γ, (uniqueBy f xs).isEmpty = xs.isEmpty
  | [] => rfl
  | x :: xs => by
    simp only [uniqueBy, List.isEmpty_cons]
    split
    · rename_i hany
      cases xs with
      | nil => simp at hany
      | cons y ys => exact uniqueBy_isEmpty f (y :: ys)
    · rfl

private theorem insertBy_isEmpty {β : Type} (cmp : β → β → Bool) (x : β) :
    ∀ ys : List β, (insertBy cmp x ys).isEmpty = false
  | [] => rfl
  | y :: ys => by simp only [insertBy]; split <;> rfl

private theorem foldl_insertBy_isEmpty {β : Type} (cmp : β → β → Bool) :
    ∀ (xs acc : List β),
      (xs.foldl (fun acc x => insertBy cmp x acc) acc).isEmpty = (acc.isEmpty && xs.isEmpty)
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, foldl_insertBy_isEmpty cmp xs, insertBy_isEmpty]
    simp

private theorem orderRows_isEmpty (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (rows : List (OutRow α)) : (orderRows ord rows).isEmpty = rows.isEmpty := by
  unfold orderRows sortBy
  rw [foldl_insertBy_isEmpty]
  simp

private theorem window_zero_isEmpty (lim : Option Nat) (rows : List (OutRow α))
    (hlim : lim ≠ some 0) : (window 0 lim rows).isEmpty = rows.isEmpty := by
  unfold window
  cases lim with
  | none => simp
  | some n =>
    cases n with
    | zero => exact absurd rfl hlim
    | succ k => cases rows <;> simp

private theorem evalSelect_mk_none_zero_isEmpty (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (froms : List From) (filter : List Expr)
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (lim : Option Nat)
    (hlim : lim ≠ some 0) :
    (evalSelect db S (.mk d items froms filter none ord 0 lim)).isEmpty =
      ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).isEmpty := by
  unfold evalSelect
  rw [window_zero_isEmpty lim _ hlim, orderRows_isEmpty]
  cases d <;> simp [uniqueBy_isEmpty, isEmpty_map]

theorem semiJoinReduceExistsStep_isEmpty (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (semiJoinReduceExistsStep S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      cases off with
      | succ _ => rfl
      | zero =>
        simp only [semiJoinReduceExistsStep]
        split
        · rfl
        · rename_i hlim_bne
          have hlim : lim ≠ some 0 := by simpa using hlim_bne
          cases hsp : splitTrailingTable froms with
          | none => rfl
          | some pt =>
            obtain ⟨pre, tbl⟩ := pt
            dsimp only
            have hfroms_eq : froms = pre ++ [.item (.table tbl)] := splitTrailingTable_eq hsp
            subst hfroms_eq
            rw [evalSelect_mk_none_zero_isEmpty db S false _ pre _ [] none (by simp),
              evalSelect_mk_none_zero_isEmpty db S d items _ filter ord lim hlim]
            let pos := width pre
            let keepFilter := filter.filter (noRefExpr S.length pos)
            let semiFilter := filter.filter (fun e => !noRefExpr S.length pos e)
            let semiFilter' := exprsMapCols none (remapColToSemi S.length pos) 0 semiFilter
            let semiSub := Select.mk false [(.lit (.int 1), "_")] [.item (.table tbl)] semiFilter' none [] 0 none
            let preRows := evalFroms db S pre [[]]
            have hlen : ∀ lv ∈ preRows, lv.length = pos := fun lv hlv => by
              have := evalFroms_width_eq db S pre 0 [[]] (fun _ h => by simp at h; simp [h]) lv hlv
              simpa [pos] using this
            apply Bool.eq_iff_iff.mpr
            rw [List.isEmpty_iff, List.isEmpty_iff,
              List.filter_eq_nil_iff, List.filter_eq_nil_iff]
            rw [evalFroms_append]
            simp only [evalFroms, evalItem, List.mem_flatMap, List.mem_map]
            constructor
            · intro h lv' hlv'
              obtain ⟨lv, hlv, row, hrow, rfl⟩ := hlv'
              have hlv_len : lv.length = pos := hlen lv hlv
              have hno := h lv hlv
              rw [holdsAll_append, holdsAll_single, isTrue_evalExists_semiSub] at hno
              rw [holdsAll_partition db (S ++ [lv ++ [row]]) (noRefExpr S.length pos) filter]
              have hk : holdsAll db (S ++ [lv ++ [row]]) keepFilter = holdsAll db (S ++ [lv]) keepFilter :=
                (holdsAll_noRef_eq db S lv row keepFilter (fun e he => by
                  rw [hlv_len]; exact (List.mem_filter.mp he).2)).symm
              have hs : holdsAll db (S ++ [lv ++ [row]]) semiFilter =
                  holdsAll db (S ++ [lv, [row]]) semiFilter' := by
                simpa only [semiFilter', ← hlv_len] using (holdsAll_remapToSemi db S lv row semiFilter).symm
              rw [hk, hs]
              intro hboth
              simp only [Bool.and_eq_true] at hboth
              apply hno
              simp only [Bool.and_eq_true, Bool.not_eq_true']
              refine ⟨hboth.1, ?_⟩
              cases hne : ((db tbl).filter fun r => holdsAll db (S ++ [lv, [r]]) semiFilter') with
              | nil =>
                have := List.filter_eq_nil_iff.mp hne row hrow
                exact absurd hboth.2 this
              | cons _ _ => rfl
            · intro h lv hlv
              have hlv_len : lv.length = pos := hlen lv hlv
              rw [holdsAll_append, holdsAll_single, isTrue_evalExists_semiSub]
              intro hboth
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hboth
              cases hne : ((db tbl).filter fun r => holdsAll db (S ++ [lv, [r]]) semiFilter') with
              | nil =>
                have hne' : ((db tbl).filter fun r => holdsAll db (S ++ [lv, [r]]) semiFilter').isEmpty = true := by
                  rw [hne]; rfl
                exact Bool.noConfusion (hne'.symm.trans hboth.2)
              | cons row _ =>
                have hmem : row ∈ (db tbl).filter fun r => holdsAll db (S ++ [lv, [r]]) semiFilter' := by
                  rw [hne]; exact List.mem_cons_self ..
                obtain ⟨hrow, hsemi⟩ := List.mem_filter.mp hmem
                apply h (lv ++ [row]) ⟨lv, hlv, row, hrow, rfl⟩
                rw [holdsAll_partition db (S ++ [lv ++ [row]]) (noRefExpr S.length pos) filter]
                have hk : holdsAll db (S ++ [lv ++ [row]]) keepFilter = holdsAll db (S ++ [lv]) keepFilter :=
                  (holdsAll_noRef_eq db S lv row keepFilter (fun e he => by
                    rw [hlv_len]; exact (List.mem_filter.mp he).2)).symm
                have hs : holdsAll db (S ++ [lv ++ [row]]) semiFilter =
                    holdsAll db (S ++ [lv, [row]]) semiFilter' := by
                  simpa only [semiFilter', ← hlv_len] using (holdsAll_remapToSemi db S lv row semiFilter).symm
                change (holdsAll db (S ++ [lv ++ [row]]) keepFilter &&
                    holdsAll db (S ++ [lv ++ [row]]) semiFilter) = true
                rw [hk, hs, hboth.1, hsemi]
                rfl

theorem semiJoinReduceExistsLoop_isEmpty (db : Tables α) (S : Stack α) :
    ∀ (fuel : Nat) (q : Select),
      (evalSelect db S (semiJoinReduceExistsLoop S.length fuel q)).isEmpty = (evalSelect db S q).isEmpty
  | 0, _ => rfl
  | fuel + 1, q => by
    simp only [semiJoinReduceExistsLoop]
    rw [semiJoinReduceExistsLoop_isEmpty db S fuel, semiJoinReduceExistsStep_isEmpty]

theorem semiJoinReduceExists_isEmpty (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (semiJoinReduceExists S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  cases q with
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      cases off with
      | succ _ => rfl
      | zero => exact semiJoinReduceExistsLoop_isEmpty db S froms.length _
  | unionAll _ _ _ => rfl

/-! ### Soundness of `rewriteExists*` helpers -/

mutual
private theorem evalExpr_rewriteExists (db : Tables α) (S : Stack α) (grp : List (Level α))
    (hne : S ≠ [] ∨ grp = []) :
    ∀ e : Expr, evalExpr db S grp (rewriteExistsExpr S.length e) = evalExpr db S grp e
  | .col .. | .lit _ | .countStar | .sub _ => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [rewriteExistsExpr, evalExpr,
      evalExpr_rewriteExists db S grp hne a, evalExpr_rewriteExists db S grp hne b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [rewriteExistsExpr, evalExpr, evalExpr_rewriteExists db S grp hne a]
  | .caseWhen arms e => by
    simp only [rewriteExistsExpr, evalExpr,
      evalArms_rewriteExists db S grp hne arms, evalExpr_rewriteExists db S grp hne e]
  | .array xs | .fn _ xs => by
    simp only [rewriteExistsExpr, evalExpr, evalValues_rewriteExists db S grp hne xs]
  | .agg fn a => by
    simp only [rewriteExistsExpr, evalExpr]
    congr 1
    rcases hne with hSne | rfl
    · apply List.map_congr_left; intro x _
      have hlen : S.length = (S.dropLast ++ [x]).length := by
        cases hS : S with
        | nil => exact absurd hS hSne
        | cons _ _ => simp
      rw [hlen]
      exact evalExpr_rewriteExists db (S.dropLast ++ [x]) [] (Or.inr rfl) a
    · rfl
  | .exists q => by
    simp only [rewriteExistsExpr, evalExpr, semiJoinReduceExists_isEmpty]

private theorem evalArms_rewriteExists (db : Tables α) (S : Stack α) (grp : List (Level α))
    (hne : S ≠ [] ∨ grp = []) :
    ∀ arms : List (Expr × Expr),
      evalArms db S grp (rewriteExistsArms S.length arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [rewriteExistsArms, evalArms,
      evalExpr_rewriteExists db S grp hne c, evalExpr_rewriteExists db S grp hne v,
      evalArms_rewriteExists db S grp hne rest]

private theorem evalValues_rewriteExists (db : Tables α) (S : Stack α) (grp : List (Level α))
    (hne : S ≠ [] ∨ grp = []) :
    ∀ xs : List Expr, evalValues db S grp (rewriteExistsExprs S.length xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [rewriteExistsExprs, evalValues,
      evalExpr_rewriteExists db S grp hne e, evalValues_rewriteExists db S grp hne rest]
end

private theorem evalValueLists_rewriteExists (db : Tables α) (S : Stack α) :
    ∀ xss : List (List Expr),
      evalValueLists db S [] (rewriteExistsExprLists S.length xss) = evalValueLists db S [] xss
  | [] => rfl
  | xs :: rest => by
    simp only [rewriteExistsExprLists, evalValueLists,
      evalValues_rewriteExists db S [] (Or.inr rfl) xs, evalValueLists_rewriteExists db S rest]

private theorem evalNamedExprs_rewriteExists (db : Tables α) (S : Stack α) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S [] (rewriteExistsNamedExprs S.length xs) = evalNamedExprs db S [] xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [rewriteExistsNamedExprs, evalNamedExprs,
      evalExpr_rewriteExists db S [] (Or.inr rfl) e, evalNamedExprs_rewriteExists db S rest]

private theorem evalKeyFilters_rewriteExists (db : Tables α) (S : Stack α) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S [] (rewriteExistsKeyFilters S.length kf) = evalKeyFilters db S [] kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [rewriteExistsKeyFilters, evalKeyFilters,
      evalExpr_rewriteExists db S [] (Or.inr rfl) e, evalKeyFilters_rewriteExists db S rest]

private theorem evalItems_rewriteExists (db : Tables α) (S : Stack α) (grp : List (Level α))
    (hne : S ≠ [] ∨ grp = []) :
    ∀ its : List (Expr × String),
      evalItems db S grp (rewriteExistsItems S.length its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [rewriteExistsItems, evalItems,
      evalExpr_rewriteExists db S grp hne e, evalItems_rewriteExists db S grp hne rest]

private theorem evalFroms_rewriteExists (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (rewriteExistsFroms S.length fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item _ :: rest, acc => by
    simp only [rewriteExistsFroms, evalFroms]
    exact evalFroms_rewriteExists db S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [rewriteExistsFroms, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (rewriteExistsExpr (S.length + 1) on))
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (rewriteExistsExpr (S.length + 1) on))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => by
          have hlen : S.length + 1 = (S ++ [lv']).length := by simp
          rw [hlen]
          exact congrArg isTrue (evalExpr_rewriteExists db (S ++ [lv']) [] (Or.inr rfl) on)
      rw [hfilt]
    rw [hstep]
    exact evalFroms_rewriteExists db S rest _

/-! ### Top-level pass soundness -/

theorem semiJoinReduceOnItem_sound (db : Tables α) (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur (semiJoinReduceOnItem S.length it) = evalItem db S cur it
  | .table _ | .windowAgg .. | .derived _ | .lateral _ => rfl
  | .unnest e => by
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [semiJoinReduceOnItem, evalItem, hlen,
      evalExpr_rewriteExists db (S ++ [cur]) [] (Or.inr rfl) e]
  | .reach _ _ _ _ _ sk => by
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [semiJoinReduceOnItem, evalItem, hlen,
      evalValues_rewriteExists db (S ++ [cur]) [] (Or.inr rfl) sk]
  | .minDepthReach _ _ _ _ _ sk => by
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [semiJoinReduceOnItem, evalItem, hlen,
      evalValues_rewriteExists db (S ++ [cur]) [] (Or.inr rfl) sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    have hlen : S.length + 1 = (S ++ [cur]).length := by simp
    simp only [semiJoinReduceOnItem, evalItem, hlen,
      evalValues_rewriteExists db (S ++ [cur]) [] (Or.inr rfl) sk,
      evalNamedExprs_rewriteExists db (S ++ [cur]) sc,
      evalValueLists_rewriteExists db (S ++ [cur]) prior,
      evalKeyFilters_rewriteExists db (S ++ [cur]) kf]
  | .magicRecTrail _ _ _ _ _ _ _ _ _ kf => by
    simp only [semiJoinReduceOnItem, evalItem, evalKeyFilters_rewriteExists db S kf]

theorem semiJoinReduceOnSelect_sound (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (semiJoinReduceOnSelect S.length q) = evalSelect db S q
  | .unionAll _ _ _ => rfl
  | .mk d items froms filter grp ord off lim => by
    simp only [semiJoinReduceOnSelect]
    rw [semiJoinReduceDistinct_sound]
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [evalFroms_rewriteExists]
      apply List.filter_congr; intro cur _
      have hlen : S.length + 1 = (S ++ [cur]).length := by simp
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues, hlen,
        evalValues_rewriteExists db (S ++ [cur]) [] (Or.inr rfl) filter]
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [rewriteExistsOptExprs, rewriteExistsExprs]
          have hkeys : (fun cur => evalKeys db (S ++ [cur])
                (rewriteExistsExpr (S.length + 1) k :: rewriteExistsExprs (S.length + 1) ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            have hlen : S.length + 1 = (S ++ [cur]).length := by simp
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues, hlen]
            exact evalValues_rewriteExists db (S ++ [cur]) [] (Or.inr rfl) (k :: ks')
          rw [hkeys]
    · intro pr
      have hlen : S.length + 1 = (S ++ [pr.1]).length := by simp
      rw [hlen]
      exact evalItems_rewriteExists db (S ++ [pr.1]) pr.2 (Or.inl (by simp)) items

theorem semiJoinReduce_sound (db : Tables α) (q : Query) :
    evalQuery db (semiJoinReduce q) = evalQuery db q :=
  evalSelect_transformBottomUp
    (fun S cur it => semiJoinReduceOnItem_sound db S cur it)
    (fun S q => semiJoinReduceOnSelect_sound db S q) [] q

end Soundness

end CypherLean.Sql
