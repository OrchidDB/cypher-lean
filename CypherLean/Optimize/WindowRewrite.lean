import CypherLean.Sql.Traverse

/-!
# Certified Subquery-to-Window Rewrite (`WindowRewrite`)

Rewrites two common SQL patterns into single-scan partitioned window aggregates
(`Item.windowAgg`), eliminating a self-join or correlated scalar subquery:

1. **Self-join with grouped aggregate subquery**:
   ```sql
   SELECT ...
   FROM T AS a
   JOIN (SELECT k AS kAlias, <agg> AS mAlias FROM T GROUP BY k) AS b
     ON a.k = b.kAlias
   WHERE ...
   ```
   becomes a single scan over `Item.windowAgg T [k] winFn winAlias` with
   `a.k IS NOT NULL` and `(lvl, 1, kAlias) ↦ (lvl, 0, k)`,
   `(lvl, 1, mAlias) ↦ (lvl, 0, winAlias)`.

2. **Correlated scalar aggregate subquery on the same table**:
   ```sql
   SELECT ..., (SELECT <agg> FROM T AS t2 WHERE t2.k = t1.k)
   FROM T AS t1
   WHERE ... -- guarantees t1.k IS NOT NULL
   ```
   becomes a single scan over `Item.windowAgg T [k] winFn winAlias`, replacing
   each matching correlated scalar subquery with `.col lvl 0 winAlias`.

Both rewrites are proved sound (`windowRewrite_sound`) and output-name preserving
(`windowRewrite_outputNames`) with zero `sorry`.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Shared helpers -/

/-- Pick a fresh window column alias `"__win_0"`, `"__win_1"`, ... not equal to `k`
and not referenced at `(lvl, 0, alias)` in `items` or `filter`. -/
def isWinAliasUnused (lvl : Nat) (k winAlias : String)
    (items : List (Expr × String)) (filter : List Expr) : Bool :=
  winAlias != k &&
  itemsAllCols none (fun l pos c => !(l == lvl && pos == 0 && c == winAlias)) 0 items &&
  exprsAllCols none (fun l pos c => !(l == lvl && pos == 0 && c == winAlias)) 0 filter

def findFreshWinAlias (lvl : Nat) (k : String)
    (items : List (Expr × String)) (filter : List Expr) : Option String :=
  let rec go : Nat → Nat → Option String
    | 0, _ => none
    | fuel + 1, idx =>
      let cand := s!"__win_{idx}"
      if isWinAliasUnused lvl k cand items filter then some cand
      else go fuel (idx + 1)
  go 16 0

/-! ## Rewrite 1: Self-join with grouped aggregate subquery → `Item.windowAgg` -/

/-- Extract a window aggregate function (`none` = `COUNT(*)`, `some (fn, argCol)` = `fn(argCol)`)
from a grouped aggregate expression at level `lvl`. -/
def extractAggWinFn (lvl : Nat) : Expr → Option (Option (AggFn × String))
  | .countStar => some none
  | .agg fn (.col l 0 argCol) => if l == lvl then some (some (fn, argCol)) else none
  | _ => none

/-- Match a 2-column grouped projection `[(.col lvl 0 k, kAlias), (aggExpr, mAlias)]`
(in either column order) with `kAlias ≠ mAlias`. -/
def extractGroupAgg (lvl : Nat) (k : String) :
    List (Expr × String) → Option (String × Option (AggFn × String) × String)
  | [(.col l 0 k', kAlias), (aggExpr, mAlias)] =>
    if l == lvl && k' == k && kAlias != mAlias then
      (extractAggWinFn lvl aggExpr).map fun wf => (kAlias, wf, mAlias)
    else none
  | [(aggExpr, mAlias), (.col l 0 k', kAlias)] =>
    if l == lvl && k' == k && kAlias != mAlias then
      (extractAggWinFn lvl aggExpr).map fun wf => (kAlias, wf, mAlias)
    else none
  | _ => none

/-- True when `e` is the join equality `t0.k = t1.kAlias` (in either operand order) at level `lvl`. -/
def isJoinEq (lvl : Nat) (k kAlias : String) : Expr → Bool
  | .cmp .eq (.col l1 p1 c1) (.col l2 p2 c2) =>
    (l1 == lvl && p1 == 0 && c1 == k && l2 == lvl && p2 == 1 && c2 == kAlias) ||
    (l1 == lvl && p1 == 1 && c1 == kAlias && l2 == lvl && p2 == 0 && c2 == k)
  | _ => false

/-- Column guard for Rewrite 1: no reference to `(lvl, 0, winAlias)`, and every reference to
`(lvl, 1, c)` has `c = kAlias` or `c = mAlias`. -/
def remapOk (lvl : Nat) (kAlias mAlias winAlias : String) (l pos : Nat) (c : String) : Bool :=
  if l == lvl then
    if pos == 0 then c != winAlias
    else if pos == 1 then c == kAlias || c == mAlias
    else true
  else true

/-- Column remapping for Rewrite 1: `(lvl, 1, kAlias) ↦ (lvl, 0, k)` and
`(lvl, 1, mAlias) ↦ (lvl, 0, winAlias)`. -/
def winRemapCol (lvl : Nat) (k kAlias mAlias winAlias : String) (l pos : Nat) (c : String) : Expr :=
  if l == lvl && pos == 1 then
    if c == kAlias then .col lvl 0 k
    else if c == mAlias then .col lvl 0 winAlias
    else .col l pos c
  else .col l pos c

/-- Rewrite 1: self-join with grouped aggregate subquery → single-scan `Item.windowAgg`. -/
def rewriteSelfJoinWindow (lvl : Nat) : Select → Option Select
  | .mk d items
      [.item (.table tbl),
       .item (.derived (.mk false gItems [.item (.table tbl2)] [] (some [.col gl 0 k]) [] 0 none))]
      filter none ord off lim =>
    if tbl == tbl2 && gl == lvl then
      match extractGroupAgg lvl k gItems with
      | some (kAlias, winFn, mAlias) =>
        if filter.any (isJoinEq lvl k kAlias) then
          match findFreshWinAlias lvl k items filter with
          | some winAlias =>
            if winAlias != k &&
               itemsAllCols none (remapOk lvl kAlias mAlias winAlias) 0 items &&
               exprsAllCols none (remapOk lvl kAlias mAlias winAlias) 0 filter then
              let f := winRemapCol lvl k kAlias mAlias winAlias
              let items' := itemsMapCols none f 0 items
              let filterRem := filter.filter (fun e => !isJoinEq lvl k kAlias e)
              let filter' := .isNotNull (.col lvl 0 k) :: exprsMapCols none f 0 filterRem
              some (.mk d items' [.item (.windowAgg tbl [k] winFn winAlias)] filter' none ord off lim)
            else none
          | none => none
        else none
      | none => none
    else none
  | _ => none

/-! ## Rewrite 2: Correlated scalar aggregate subquery → `Item.windowAgg` -/

/-- Match a correlated scalar aggregate subquery on `tbl` partitioning by `k` at outer level `lvl`:
`SELECT <aggExpr> FROM tbl WHERE inner.k = outer.k` (ungrouped scalar agg, `GROUP BY ()`). -/
def matchCorrScalarAgg (lvl : Nat) (tbl : String) : Select → Option (String × Option (AggFn × String))
  | .mk false [(aggExpr, _)] [.item (.table tbl2)] [eqCond] (some []) [] 0 none =>
    if tbl2 != tbl then none
    else
      let kOpt : Option String := match eqCond with
        | .cmp .eq (.col l1 0 k1) (.col l2 0 k2) =>
          if l1 == lvl + 1 && l2 == lvl && k1 == k2 then some k1
          else if l1 == lvl && l2 == lvl + 1 && k1 == k2 then some k1
          else none
        | _ => none
      let winFnOpt : Option (Option (AggFn × String)) := match aggExpr with
        | .countStar => some none
        | .agg fn (.col l 0 argCol) => if l == lvl + 1 then some (some (fn, argCol)) else none
        | _ => none
      match kOpt, winFnOpt with
      | some k, some winFn => some (k, winFn)
      | _, _ => none
  | _ => none

/-- True when `e` is `.col lvl 0 k`. -/
def isCol0 (lvl : Nat) (k : String) : Expr → Bool
  | .col l 0 c => l == lvl && c == k
  | _ => false

/-- True when predicate `e` can only evaluate to `true` when `(.col lvl 0 k)` is non-null. -/
def guaranteesNonNull (lvl : Nat) (k : String) : Expr → Bool
  | .isNotNull a => isCol0 lvl k a
  | .cmp _ a b => isCol0 lvl k a || isCol0 lvl k b
  | _ => false

mutual
/-- Search an expression at the current query level (without entering nested `Select`s)
for a correlated scalar aggregate subquery whose key is guaranteed non-null by `filter`. -/
def findCorrSubExpr (lvl : Nat) (tbl : String) (filter : List Expr) :
    Expr → Option (String × Option (AggFn × String))
  | .sub q =>
    match matchCorrScalarAgg lvl tbl q with
    | some (k, wf) => if filter.any (guaranteesNonNull lvl k) then some (k, wf) else none
    | none => none
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    (findCorrSubExpr lvl tbl filter a).orElse fun _ => findCorrSubExpr lvl tbl filter b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
    findCorrSubExpr lvl tbl filter a
  | .caseWhen arms d =>
    (findCorrSubArms lvl tbl filter arms).orElse fun _ => findCorrSubExpr lvl tbl filter d
  | .fn _ xs | .array xs => findCorrSubExprs lvl tbl filter xs
  | .col _ _ _ | .lit _ | .countStar | .exists _ => none

def findCorrSubArms (lvl : Nat) (tbl : String) (filter : List Expr) :
    List (Expr × Expr) → Option (String × Option (AggFn × String))
  | [] => none
  | (c, v) :: rest =>
    (findCorrSubExpr lvl tbl filter c).orElse fun _ =>
    (findCorrSubExpr lvl tbl filter v).orElse fun _ =>
    findCorrSubArms lvl tbl filter rest

def findCorrSubExprs (lvl : Nat) (tbl : String) (filter : List Expr) :
    List Expr → Option (String × Option (AggFn × String))
  | [] => none
  | e :: rest =>
    (findCorrSubExpr lvl tbl filter e).orElse fun _ => findCorrSubExprs lvl tbl filter rest
end

def findCorrSubItems (lvl : Nat) (tbl : String) (filter : List Expr) :
    List (Expr × String) → Option (String × Option (AggFn × String))
  | [] => none
  | (e, _) :: rest =>
    (findCorrSubExpr lvl tbl filter e).orElse fun _ => findCorrSubItems lvl tbl filter rest

mutual
/-- Replace every top-level occurrence of the matching correlated scalar aggregate subquery
at level `lvl` with `.col lvl 0 winAlias`. -/
def replaceCorrSubExpr (lvl : Nat) (tbl k : String) (winFn : Option (AggFn × String))
    (winAlias : String) : Expr → Expr
  | .sub q =>
    if matchCorrScalarAgg lvl tbl q == some (k, winFn) then .col lvl 0 winAlias
    else .sub q
  | .cmp op a b => .cmp op (replaceCorrSubExpr lvl tbl k winFn winAlias a)
      (replaceCorrSubExpr lvl tbl k winFn winAlias b)
  | .arith op a b => .arith op (replaceCorrSubExpr lvl tbl k winFn winAlias a)
      (replaceCorrSubExpr lvl tbl k winFn winAlias b)
  | .and a b => .and (replaceCorrSubExpr lvl tbl k winFn winAlias a)
      (replaceCorrSubExpr lvl tbl k winFn winAlias b)
  | .or a b => .or (replaceCorrSubExpr lvl tbl k winFn winAlias a)
      (replaceCorrSubExpr lvl tbl k winFn winAlias b)
  | .strPred op a b => .strPred op (replaceCorrSubExpr lvl tbl k winFn winAlias a)
      (replaceCorrSubExpr lvl tbl k winFn winAlias b)
  | .not a => .not (replaceCorrSubExpr lvl tbl k winFn winAlias a)
  | .isNull a => .isNull (replaceCorrSubExpr lvl tbl k winFn winAlias a)
  | .isNotNull a => .isNotNull (replaceCorrSubExpr lvl tbl k winFn winAlias a)
  | .size a => .size (replaceCorrSubExpr lvl tbl k winFn winAlias a)
  | .abs a => .abs (replaceCorrSubExpr lvl tbl k winFn winAlias a)
  | .agg fn a => .agg fn (replaceCorrSubExpr lvl tbl k winFn winAlias a)
  | .caseWhen arms d => .caseWhen (replaceCorrSubArms lvl tbl k winFn winAlias arms)
      (replaceCorrSubExpr lvl tbl k winFn winAlias d)
  | .fn name xs => .fn name (replaceCorrSubExprs lvl tbl k winFn winAlias xs)
  | .array xs => .array (replaceCorrSubExprs lvl tbl k winFn winAlias xs)
  | e@(.col _ _ _) | e@(.lit _) | e@.countStar | e@(.exists _) => e

def replaceCorrSubArms (lvl : Nat) (tbl k : String) (winFn : Option (AggFn × String))
    (winAlias : String) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (replaceCorrSubExpr lvl tbl k winFn winAlias c, replaceCorrSubExpr lvl tbl k winFn winAlias v) ::
      replaceCorrSubArms lvl tbl k winFn winAlias rest

def replaceCorrSubExprs (lvl : Nat) (tbl k : String) (winFn : Option (AggFn × String))
    (winAlias : String) : List Expr → List Expr
  | [] => []
  | e :: rest => replaceCorrSubExpr lvl tbl k winFn winAlias e ::
      replaceCorrSubExprs lvl tbl k winFn winAlias rest
end

def replaceCorrSubItems (lvl : Nat) (tbl k : String) (winFn : Option (AggFn × String))
    (winAlias : String) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (replaceCorrSubExpr lvl tbl k winFn winAlias e, n) ::
      replaceCorrSubItems lvl tbl k winFn winAlias rest

/-- Rewrite 2: correlated scalar aggregate subquery on the same table → `Item.windowAgg`. -/
def rewriteCorrSubWindow (lvl : Nat) : Select → Option Select
  | .mk d items [.item (.table tbl)] filter none ord off lim =>
    let found := (findCorrSubItems lvl tbl filter items).orElse fun _ =>
      findCorrSubExprs lvl tbl filter filter
    match found with
    | some (k, winFn) =>
      if filter.any (guaranteesNonNull lvl k) then
        match findFreshWinAlias lvl k items filter with
        | some winAlias =>
          if isWinAliasUnused lvl k winAlias items filter then
            let items' := replaceCorrSubItems lvl tbl k winFn winAlias items
            let filter' := replaceCorrSubExprs lvl tbl k winFn winAlias filter
            some (.mk d items' [.item (.windowAgg tbl [k] winFn winAlias)] filter' none ord off lim)
          else none
        | none => none
      else none
    | none => none
  | _ => none

/-! ## Combined pass -/

/-- Apply Rewrite 1 or Rewrite 2 to a single `Select` node at nesting depth `lvl`. -/
def windowRewriteSelect (lvl : Nat) (q : Select) : Select :=
  match rewriteSelfJoinWindow lvl q with
  | some q' => q'
  | none =>
    match rewriteCorrSubWindow lvl q with
    | some q' => q'
    | none => q

/-- Certified subquery-to-window optimization pass (bottom-up over the full query). -/
def windowRewrite (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) windowRewriteSelect 0

/-! ## Output names preservation -/

private theorem itemsMapCols_snd (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    ∀ items : List (Expr × String), (itemsMapCols stop f d items).map Prod.snd = items.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (itemsMapCols_snd stop f d rest)

private theorem replaceCorrSubItems_snd (lvl : Nat) (tbl k : String)
    (winFn : Option (AggFn × String)) (winAlias : String) :
    ∀ items : List (Expr × String),
      (replaceCorrSubItems lvl tbl k winFn winAlias items).map Prod.snd = items.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (replaceCorrSubItems_snd lvl tbl k winFn winAlias rest)

private theorem rewriteSelfJoinWindow_outputNames (lvl : Nat) (q q' : Select)
    (h : rewriteSelfJoinWindow lvl q = some q') : q'.outputNames = q.outputNames := by
  unfold rewriteSelfJoinWindow at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · cases h; simp [Select.outputNames, itemsMapCols_snd]
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

private theorem rewriteCorrSubWindow_outputNames (lvl : Nat) (q q' : Select)
    (h : rewriteCorrSubWindow lvl q = some q') : q'.outputNames = q.outputNames := by
  unfold rewriteCorrSubWindow at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · split at h
        · split at h
          · cases h; simp [Select.outputNames, replaceCorrSubItems_snd]
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

private theorem windowRewriteSelect_outputNames (lvl : Nat) (q : Select) :
    (windowRewriteSelect lvl q).outputNames = q.outputNames := by
  unfold windowRewriteSelect
  cases h1 : rewriteSelfJoinWindow lvl q with
  | some q' => exact rewriteSelfJoinWindow_outputNames lvl q q' h1
  | none =>
    cases h2 : rewriteCorrSubWindow lvl q with
    | some q' => exact rewriteCorrSubWindow_outputNames lvl q q' h2
    | none => rfl

theorem windowRewrite_outputNames (q : Query) :
    (windowRewrite q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ windowRewriteSelect_outputNames 0 q

/-! ## Soundness proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-! ### Helper lemmas for `groupBy` and `evalWindowAgg` -/

private theorem groupBy_filter_single_key {β δ : Type} [DecidableEq δ] (k : β → δ) (K : δ) (d : β) :
    ∀ (n : Nat) (xs : List β), xs.length ≤ n →
    (groupBy k xs).filter (fun g => decide (k (g.headD d) = K)) =
      if (xs.filter (fun x => decide (k x = K))).isEmpty then []
      else [xs.filter (fun x => decide (k x = K))] := by
  intro n
  induction n with
  | zero =>
    intro xs hl
    cases xs with
    | nil => simp [groupBy]
    | cons => simp at hl
  | succ n ih =>
    intro xs hl
    cases xs with
    | nil => simp [groupBy]
    | cons x xs =>
      simp only [groupBy, List.filter_cons, List.headD_cons]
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
          · simp [h, Ne.symm hK]
          · simp [h]
        simp [hK, hsame]

private def evalWinFn (rows : List (Row α)) (winFn : Option (AggFn × String)) : Option α :=
  match winFn with
  | none => some (Scalar.ofNat rows.length)
  | some (fn, argCol) => aggCells fn (rows.map fun r' => r' argCol)

private def winRow (rows : List (Row α)) (k : String)
    (winFn : Option (AggFn × String)) (winAlias : String) (r : Row α) : Row α :=
  let key := [k].map r
  let part := rows.filter fun r' => [k].map r' == key
  let wval : Option α := evalWinFn part winFn
  fun c => if c == winAlias then wval else r c

private theorem evalWindowAgg_single_eq_map (rows : List (Row α)) (k : String)
    (winFn : Option (AggFn × String)) (winAlias : String) :
    evalWindowAgg rows [k] winFn winAlias = rows.map (winRow rows k winFn winAlias) := rfl

private theorem winRow_self (rows : List (Row α)) (k : String)
    (winFn : Option (AggFn × String)) (winAlias : String) (r : Row α) :
    winRow rows k winFn winAlias r winAlias =
      evalWinFn (rows.filter fun r' => [k].map r' == [k].map r) winFn := by
  simp [winRow]

private theorem winRow_ne (rows : List (Row α)) (k : String)
    (winFn : Option (AggFn × String)) (winAlias : String) (r : Row α)
    (c : String) (hc : c ≠ winAlias) :
    winRow rows k winFn winAlias r c = r c := by
  simp [winRow, hc]

private theorem filter_single_key_eq (rows : List (Row α)) (k : String) (r : Row α) :
    (rows.filter fun r' => decide (r' k = r k)) =
      (rows.filter fun r' => [k].map r' == [k].map r) := by
  apply List.filter_congr
  intro r' _
  by_cases h : r' k = r k <;> simp [h]

private theorem evalAggWinFn_eq (db : Tables α) (S : Stack α)
    (rows : List (Row α)) (aggExpr : Expr) (winFn : Option (AggFn × String))
    (hagg : extractAggWinFn S.length aggExpr = some winFn)
    (headLv : Level α) :
    evalExpr db (S ++ [headLv]) (rows.map fun r' => [r']) aggExpr =
      evalWinFn rows winFn := by
  cases aggExpr with
  | countStar =>
    simp [extractAggWinFn] at hagg
    subst hagg
    simp [evalExpr, evalWinFn]
  | agg fn arg =>
    cases arg with
    | col l p argCol =>
      cases p with
      | zero =>
        simp only [extractAggWinFn] at hagg
        by_cases hl : l = S.length
        · subst hl
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hagg
          subst hagg
          simp only [evalExpr, evalWinFn, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast, List.append_nil, List.map_map]
          congr 1
          apply List.map_congr_left
          intro r' _
          simp [Function.comp, lookupCol]
        · have hl' : (l == S.length) = false := beq_false_of_ne hl
          simp [hl'] at hagg
      | succ _ => simp [extractAggWinFn] at hagg
    | _ => simp [extractAggWinFn] at hagg
  | _ => simp [extractAggWinFn] at hagg

private theorem lookupCell_pair_left (a b : String) (va vb : Option α) :
    lookupCell [(a, va), (b, vb)] a = va := by
  simp [lookupCell]

private theorem lookupCell_pair_right (a b : String) (va vb : Option α) (hne : a ≠ b) :
    lookupCell [(a, va), (b, vb)] b = vb := by
  have hbeq : (a == b) = false := beq_false_of_ne hne
  simp [lookupCell, hbeq]

private theorem extractGroupAgg_eval (db : Tables α) (S : Stack α) (k kAlias mAlias : String)
    (winFn : Option (AggFn × String)) (gItems : List (Expr × String))
    (h : extractGroupAgg S.length k gItems = some (kAlias, winFn, mAlias))
    (part : List (Row α)) (r0 : Row α) (hr0 : part.headD r0 = r0) (hne_part : part ≠ []) :
    let grp := part.map fun r' => [r']
    let row := lookupCell (evalItems db (S ++ [grp.headD []]) grp gItems)
    kAlias ≠ mAlias ∧
    row kAlias = r0 k ∧
    row mAlias = evalWinFn part winFn := by
  have hhead : (part.map fun r' => [r']).headD [] = [r0] := by
    cases part with
    | nil => exact absurd rfl hne_part
    | cons x xs =>
      simp only [List.headD_cons] at hr0
      subst hr0
      simp
  unfold extractGroupAgg at h
  split at h
  · rename_i l k' kAlias' aggExpr mAlias'
    split at h
    · rename_i hcond
      cases hwf : extractAggWinFn S.length aggExpr with
      | none => simp [hwf] at h
      | some wf =>
        simp only [hwf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        obtain ⟨⟨rfl, rfl⟩, hne⟩ := hcond
        refine ⟨hne, ?_, ?_⟩
        · simp only [evalItems, hhead, lookupCell_pair_left, evalExpr, lookupCol]
          simp
        · simp only [evalItems, hhead, lookupCell_pair_right _ _ _ _ hne]
          exact evalAggWinFn_eq db S part aggExpr winFn hwf [r0]
    · simp at h
  · rename_i aggExpr mAlias' l k' kAlias' _
    split at h
    · rename_i hcond
      cases hwf : extractAggWinFn S.length aggExpr with
      | none => simp [hwf] at h
      | some wf =>
        simp only [hwf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        obtain ⟨⟨rfl, rfl⟩, hne⟩ := hcond
        refine ⟨hne, ?_, ?_⟩
        · simp only [evalItems, hhead, lookupCell_pair_right _ _ _ _ hne.symm, evalExpr, lookupCol]
          simp
        · simp only [evalItems, hhead, lookupCell_pair_left]
          exact evalAggWinFn_eq db S part aggExpr winFn hwf [r0]
    · simp at h
  · simp at h

/-! ### Soundness of Rewrite 1 -/

private theorem isJoinEq_eval (db : Tables α) (S : Stack α) (k kAlias : String)
    (r gRow : Row α) (e : Expr) (h : isJoinEq S.length k kAlias e = true) :
    evalExpr db (S ++ [[r, gRow]]) [] e = cmpCell .eq (r k) (gRow kAlias) := by
  cases e with
  | cmp op a b =>
    cases op with
    | eq =>
      cases a with
      | col l1 p1 c1 =>
        cases b with
        | col l2 p2 c2 =>
          simp only [isJoinEq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
          · simp [evalExpr, lookupCol]
          · simp [evalExpr, lookupCol, cmpCell_eq_comm]
        | _ => simp [isJoinEq] at h
      | _ => simp [isJoinEq] at h
    | _ => simp [isJoinEq] at h
  | _ => simp [isJoinEq] at h

private theorem remapSpec (db : Tables α) (lvl : Nat) (k kAlias mAlias winAlias : String)
    (r gRow r_win : Row α)
    (hne_km : kAlias ≠ mAlias)
    (hne_wk : winAlias ≠ k)
    (hgK : gRow kAlias = r k)
    (hgM : gRow mAlias = r_win winAlias)
    (hrw : ∀ c, c ≠ winAlias → r_win c = r c) :
    MapColsSpec db none
      (remapOk lvl kAlias mAlias winAlias)
      (winRemapCol lvl k kAlias mAlias winAlias)
      (fun _ S1 S2 =>
        S1.length = S2.length ∧ lvl < S1.length ∧
        (∀ l, l ≠ lvl → S1[l]? = S2[l]?) ∧
        S1[lvl]? = some [r, gRow] ∧ S2[lvl]? = some [r_win]) where
  push d S1 S2 lv hR _ := by
    obtain ⟨hlen, hlt, hoth, h1, h2⟩ := hR
    refine ⟨by simp [hlen], by simp; omega, ?_, ?_, ?_⟩
    · intro l hl
      by_cases hls : l < S1.length
      · have hls2 : l < S2.length := hlen ▸ hls
        rw [List.getElem?_append_left hls, List.getElem?_append_left hls2, hoth l hl]
      · have hge : S1.length ≤ l := Nat.le_of_not_lt hls
        have hge2 : S2.length ≤ l := hlen ▸ hge
        rw [List.getElem?_append_right hge, List.getElem?_append_right hge2, hlen]
    · rw [List.getElem?_append_left hlt, h1]
    · rw [List.getElem?_append_left (hlen ▸ hlt), h2]
  onStop _ _ _ _ hst := by simp at hst
  onCol d S1 S2 grp1 grp2 l pos c hR _ hp := by
    obtain ⟨_, _, hoth, h1, h2⟩ := hR
    by_cases hl : l = lvl
    · subst hl
      cases pos with
      | zero =>
        simp only [remapOk, beq_self_eq_true, ↓reduceIte, bne_iff_ne] at hp
        simp only [winRemapCol, beq_self_eq_true, show (0 == 1) = false from rfl, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol, h1, h2, List.getElem?_cons_zero]
        exact hrw c hp
      | succ pos' =>
        cases pos' with
        | zero =>
          simp only [remapOk, beq_self_eq_true, show (1 == 0) = false from rfl, Bool.false_eq_true,
            ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hp
          simp only [winRemapCol, beq_self_eq_true, Bool.and_true, ↓reduceIte]
          rcases hp with hc | hc
          · rw [hc]
            simp only [beq_self_eq_true, ↓reduceIte, evalExpr, lookupCol, h1, h2,
              List.getElem?_cons_zero, List.getElem?_cons_succ]
            rw [hrw k hne_wk.symm, hgK]
          · rw [hc]
            have hne' : (mAlias == kAlias) = false := beq_false_of_ne hne_km.symm
            simp only [hne', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, evalExpr, lookupCol,
              h1, h2, List.getElem?_cons_zero, List.getElem?_cons_succ]
            exact hgM.symm
        | succ pos'' =>
          have hpos : (pos'' + 1 + 1 == 1) = false := by simp
          simp only [winRemapCol, beq_self_eq_true, hpos, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, evalExpr, lookupCol, h1, h2, List.getElem?_cons_succ, List.getElem?_nil]
    · have hl' : (l == lvl) = false := beq_false_of_ne hl
      simp only [winRemapCol, hl', Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol, hoth l hl]

private theorem holdsAll_filter_not_joinEq (db : Tables α) (S : Stack α) (k kAlias : String)
    (r gRow : Row α) (hgK : gRow kAlias = r k) (hrk : (r k).isSome = true) (filter : List Expr) :
    holdsAll db (S ++ [[r, gRow]]) filter =
      holdsAll db (S ++ [[r, gRow]]) (filter.filter fun e => !isJoinEq S.length k kAlias e) := by
  induction filter with
  | nil => rfl
  | cons e rest ih =>
    simp only [holdsAll, List.filter_cons]
    cases hje : isJoinEq S.length k kAlias e with
    | true =>
      have hev := isJoinEq_eval db S k kAlias r gRow e hje
      rw [hev, hgK]
      have htrue : isTrue (cmpCell .eq (r k) (r k)) = true := by
        rw [isTrue_cmpCell_eq_iff]
        cases hr : r k with
        | none => simp [hr] at hrk
        | some v => exact ⟨v, rfl, rfl⟩
      simp [htrue, ih]
    | false =>
      simp [holdsAll, ih]

private theorem exprsAllCols_filter (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat)
    (q : Expr → Bool) :
    ∀ es : List Expr, exprsAllCols stop p d es = true → exprsAllCols stop p d (es.filter q) = true
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAllCols, Bool.and_eq_true] at h
    simp only [List.filter_cons]
    split
    · simp only [exprsAllCols, h.1, Bool.true_and]
      exact exprsAllCols_filter stop p d q rest h.2
    · exact exprsAllCols_filter stop p d q rest h.2

private theorem holdsAll_mapCols {db : Tables α} {stop : Option Nat} {p : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (hs : MapColsSpec db stop p f R) {d : Nat} {S1 S2 : Stack α} (hR : R d S1 S2) :
    ∀ es : List Expr, exprsAllCols stop p d es = true →
      holdsAll db S2 (exprsMapCols stop f d es) = holdsAll db S1 es
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAllCols, Bool.and_eq_true] at h
    simp only [exprsMapCols, holdsAll,
      evalExpr_mapCols hs hR .nil e h.1,
      holdsAll_mapCols hs hR rest h.2]

private theorem evalSelect_selfJoin_derived (db : Tables α) (S : Stack α) (tbl k : String)
    (gItems : List (Expr × String)) (r : Row α) :
    evalItem db S [r] (.derived (.mk false gItems [.item (.table tbl)] [] (some [.col S.length 0 k]) [] 0 none)) =
      (groupBy (fun r' : Row α => r' k) (db tbl)).map fun part =>
        lookupCell (evalItems db (S ++ [(part.map fun r' => [r']).headD []]) (part.map fun r' => [r']) gItems) := by
  simp only [evalItem, evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, holdsAll, Bool.false_eq_true, ↓reduceIte,
    orderRows_nil, window, List.drop_zero, List.map_map]
  have hft : (List.filter (fun _ : Level α => true) ((db tbl).map fun r' => [r'])) =
      (db tbl).map fun r' => [r'] := by
    induction ((db tbl).map fun r' => [r']) with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  rw [hft]
  have hgb : groupBy (fun lv : Level α => evalKeys db (S ++ [lv]) [.col S.length 0 k])
        ((db tbl).map fun r' => [r']) =
      (groupBy (fun r' : Row α => r' k) (db tbl)).map (List.map fun r' => [r']) := by
    have h1 := groupBy_map (f := fun lv : Level α => evalKeys db (S ++ [lv]) [.col S.length 0 k])
      (g := fun r' : Row α => [r']) (db tbl)
    rw [h1]
    have h2 : groupBy (fun r' : Row α => evalKeys db (S ++ [[r']]) [.col S.length 0 k]) (db tbl) =
        groupBy (fun r' : Row α => r' k) (db tbl) := by
      apply groupBy_congr_key_iff
      intro a b
      simp [evalKeys, evalExpr, lookupCol]
    rw [h2]
  rw [hgb, List.map_map]
  rfl

private theorem map_filter_map_eq_flatMap {β γ δ : Type} (xs : List β) (f : β → γ)
    (p : γ → Bool) (g : γ → δ) :
    ((xs.map f).filter p).map g = xs.flatMap fun x => if p (f x) then [g (f x)] else [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, List.flatMap_cons]
    split <;> simp [ih]

private theorem rewriteSelfJoinWindow_sound (db : Tables α) (S : Stack α) (q q' : Select)
    (h : rewriteSelfJoinWindow S.length q = some q') :
    evalSelect db S q' = evalSelect db S q := by
  unfold rewriteSelfJoinWindow at h
  split at h
  · rename_i d items tbl gItems tbl2 gl k filter ord off lim
    split at h
    · rename_i htblgl
      simp only [Bool.and_eq_true, beq_iff_eq] at htblgl
      obtain ⟨rfl, rfl⟩ := htblgl
      cases hga : extractGroupAgg S.length k gItems with
      | none => simp [hga] at h
      | some triple =>
        rcases triple with ⟨kAlias, winFn, mAlias⟩
        simp only [hga] at h
        split at h
        · rename_i hje_any
          cases hwa : findFreshWinAlias S.length k items filter with
          | none => simp [hwa] at h
          | some winAlias =>
            simp only [hwa] at h
            split at h
            · rename_i hguard
              cases h
              simp only [Bool.and_eq_true, bne_iff_ne] at hguard
              obtain ⟨⟨hne_wk, hitems_ok⟩, hfilter_ok⟩ := hguard
              simp only [evalSelect]
              have hout :
                  (((evalFroms db S [.item (.windowAgg tbl [k] winFn winAlias)] [[]]).filter fun lv =>
                      holdsAll db (S ++ [lv])
                        (.isNotNull (.col S.length 0 k) ::
                          exprsMapCols none (winRemapCol S.length k kAlias mAlias winAlias) 0
                            (filter.filter fun e => !isJoinEq S.length k kAlias e))).map fun lv =>
                      (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2
                        (itemsMapCols none (winRemapCol S.length k kAlias mAlias winAlias) 0 items)) =
                  (((evalFroms db S
                      [.item (.table tbl),
                       .item (.derived (.mk false gItems [.item (.table tbl)] [] (some [.col S.length 0 k]) [] 0 none))]
                      [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv =>
                      (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
                simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                  List.nil_append, evalItem, evalWindowAgg_single_eq_map, List.map_map]
                rw [List.filter_flatMap, List.map_flatMap, map_filter_map_eq_flatMap]
                apply congrArg List.flatten
                rw [List.map_map]
                apply List.map_congr_left
                intro r hr_mem
                have hder := evalSelect_selfJoin_derived db S tbl k gItems r
                simp only [evalItem] at hder
                simp only [Function.comp]
                rw [← List.map_map (g := fun row => [r] ++ [row]) (f := lookupCell), hder]
                simp only [List.map_map, Function.comp_def, List.cons_append, List.nil_append]
                obtain ⟨e_je, he_je_mem, he_je⟩ := List.any_eq_true.mp hje_any
                cases hrk : r k with
                | none =>
                  have hnotNull : isTrue (evalExpr db (S ++ [[winRow (db tbl) k winFn winAlias r]]) []
                      (.isNotNull (.col S.length 0 k))) = false := by
                    simp [evalExpr, lookupCol, winRow_ne _ _ _ _ _ _ hne_wk.symm, hrk,
                      isTrue, truthOf, Scalar.truth_ofBool]
                  simp only [holdsAll, hnotNull, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  symm
                  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
                  intro lv hlv
                  simp only [List.mem_map] at hlv
                  obtain ⟨part, _, rfl⟩ := hlv
                  rw [holdsAll_all, List.all_eq_true]
                  intro hall
                  have ht := hall e_je he_je_mem
                  rw [isJoinEq_eval db S k kAlias r _ e_je he_je, hrk] at ht
                  simp [cmpCell, isTrue, truthOf] at ht
                | some v =>
                  let part := (db tbl).filter fun r' => [k].map r' == [k].map r
                  let r_win := winRow (db tbl) k winFn winAlias r
                  have hnotNull : isTrue (evalExpr db (S ++ [[r_win]]) [] (.isNotNull (.col S.length 0 k))) = true := by
                    simp [r_win, evalExpr, lookupCol, winRow_ne _ _ _ _ _ _ hne_wk.symm, hrk,
                      isTrue, truthOf, Scalar.truth_ofBool]
                  have hpart_eq : ((db tbl).filter fun r' => decide (r' k = some v)) = part := by
                    simpa [part, hrk] using filter_single_key_eq (db tbl) k r
                  have hpart_ne : part ≠ [] := by
                    intro hemp
                    have : r ∈ part := List.mem_filter.mpr ⟨hr_mem, by simp⟩
                    rw [hemp] at this; exact List.not_mem_nil this
                  have hgb_filt := groupBy_filter_single_key (fun r' : Row α => r' k) (some v) r
                    (db tbl).length (db tbl) (Nat.le_refl _)
                  rw [hpart_eq] at hgb_filt
                  have hpart_not_empty : part.isEmpty = false := by
                    cases hp : part with
                    | nil => exact absurd hp hpart_ne
                    | cons _ _ => rfl
                  rw [hpart_not_empty] at hgb_filt
                  simp only [Bool.false_eq_true, ↓reduceIte] at hgb_filt
                  have hfilt_eq :
                      (((groupBy (fun r' : Row α => r' k) (db tbl)).map fun g =>
                          [r, lookupCell (evalItems db (S ++ [(g.map fun r' => [r']).headD []])
                            (g.map fun r' => [r']) gItems)]).filter fun lv =>
                          holdsAll db (S ++ [lv]) filter) =
                      ([part].map fun g =>
                          [r, lookupCell (evalItems db (S ++ [(g.map fun r' => [r']).headD []])
                            (g.map fun r' => [r']) gItems)]).filter fun lv =>
                          holdsAll db (S ++ [lv]) filter := by
                    rw [← hgb_filt, List.filter_map, List.filter_map, List.filter_filter]
                    congr 1
                    apply List.filter_congr
                    intro g hg
                    have hg_ne : g ≠ [] := groupBy_nonempty _ _ g hg
                    have hg_head : g.headD (g.headD r) = g.headD r := by
                      cases g with | nil => exact absurd rfl hg_ne | cons _ _ => rfl
                    have hga_g := extractGroupAgg_eval db S k kAlias mAlias winFn gItems hga g (g.headD r) hg_head hg_ne
                    by_cases hkey : g.headD r k = some v
                    · simp [hkey]
                    · simp only [hkey, decide_false, Bool.and_false, Function.comp_def]
                      rw [holdsAll_all]
                      cases hall : filter.all (fun e => isTrue (evalExpr db (S ++ [[r,
                          lookupCell (evalItems db (S ++ [(g.map fun r' => [r']).headD []])
                            (g.map fun r' => [r']) gItems)]]) [] e)) with
                      | false => rfl
                      | true =>
                        exfalso
                        have htrue := List.all_eq_true.mp hall e_je he_je_mem
                        rw [isJoinEq_eval db S k kAlias r _ e_je he_je, hrk, hga_g.2.1, isTrue_cmpCell_eq_iff] at htrue
                        obtain ⟨w, hw1, hw2⟩ := htrue
                        cases hw1
                        exact hkey hw2
                  rw [hfilt_eq]
                  have hpart_head_k : (part.headD r) k = some v := by
                    cases hp : part with
                    | nil => exact absurd hp hpart_ne
                    | cons x xs =>
                      simp only [List.headD_cons]
                      have hx : x ∈ part := hp ▸ List.mem_cons_self ..
                      have hx' := (List.mem_filter.mp hx).2
                      simp only [List.map_cons, List.map_nil, beq_iff_eq, List.cons.injEq, and_true] at hx'
                      rw [hx', hrk]
                  have hpart_head : part.headD (part.headD r) = part.headD r := by
                    cases hp : part with | nil => exact absurd hp hpart_ne | cons _ _ => rfl
                  have hga_p := extractGroupAgg_eval db S k kAlias mAlias winFn gItems hga part (part.headD r) hpart_head hpart_ne
                  obtain ⟨hne_km, hgK, hgM⟩ := hga_p
                  rw [hpart_head_k, ← hrk] at hgK
                  let gRow : Row α := lookupCell (evalItems db (S ++ [(part.map fun r' => [r']).headD []])
                    (part.map fun r' => [r']) gItems)
                  have hspec := remapSpec db S.length k kAlias mAlias winAlias r gRow r_win
                    hne_km hne_wk hgK (by dsimp only [r_win, gRow]; rw [winRow_self]; exact hgM) (winRow_ne (db tbl) k winFn winAlias r)
                  have hR : (S ++ [[r, gRow]]).length = (S ++ [[r_win]]).length ∧
                      S.length < (S ++ [[r, gRow]]).length ∧
                      (∀ l, l ≠ S.length → (S ++ [[r, gRow]])[l]? = (S ++ [[r_win]])[l]?) ∧
                      (S ++ [[r, gRow]])[S.length]? = some [r, gRow] ∧
                      (S ++ [[r_win]])[S.length]? = some [r_win] := by
                    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
                    intro l hl
                    by_cases hlt : l < S.length
                    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
                    · have hgt : S.length < l := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hl)
                      have h1 : (S ++ [[r, gRow]]).length ≤ l := by simp; omega
                      have h2 : (S ++ [[r_win]]).length ≤ l := by simp; omega
                      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
                  have hfilt_match :
                      holdsAll db (S ++ [[r_win]])
                        (.isNotNull (.col S.length 0 k) ::
                          exprsMapCols none (winRemapCol S.length k kAlias mAlias winAlias) 0
                            (filter.filter fun e => !isJoinEq S.length k kAlias e)) =
                      holdsAll db (S ++ [[r, gRow]]) filter := by
                    simp only [holdsAll, hnotNull, Bool.true_and]
                    rw [holdsAll_mapCols hspec hR _ (exprsAllCols_filter _ _ _ _ filter hfilter_ok)]
                    exact (holdsAll_filter_not_joinEq db S k kAlias r gRow hgK (by simp [hrk]) filter).symm
                  have hitems_match :
                      evalItems db (S ++ [[r_win]]) [[r_win]]
                        (itemsMapCols none (winRemapCol S.length k kAlias mAlias winAlias) 0 items) =
                      evalItems db (S ++ [[r, gRow]]) [[r, gRow]] items := by
                    apply evalItems_mapCols hspec hR
                    exact .cons (by simpa using hR) .nil
                    exact hitems_ok
                  change (if holdsAll db (S ++ [[r_win]]) _ then _ else []) =
                    (([r, gRow] :: []).filter fun lv => holdsAll db (S ++ [lv]) filter).map
                      (fun lv => evalItems db (S ++ [lv]) [lv] items)
                  rw [hfilt_match, hitems_match]
                  simp only [List.filter_cons, List.filter_nil]
                  split <;> simp
              rw [hout]
            · simp at h
        · simp at h
    · simp at h
  · simp at h

/-! ### Soundness of Rewrite 2 -/

private theorem isCol0_eval_none (db : Tables α) (S : Stack α) (k : String)
    (r : Row α) (hrk : r k = none) (e : Expr) (h : isCol0 S.length k e = true) :
    evalExpr db (S ++ [[r]]) [] e = none := by
  cases e with
  | col l p c =>
    cases p with
    | zero =>
      simp only [isCol0, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [evalExpr, lookupCol, hrk]
    | succ _ => simp [isCol0] at h
  | _ => simp [isCol0] at h

private theorem isCol0_replaceCorrSub (lvl : Nat) (tbl k : String)
    (winFn : Option (AggFn × String)) (winAlias : String) (e : Expr)
    (h : isCol0 lvl k e = true) :
    isCol0 lvl k (replaceCorrSubExpr lvl tbl k winFn winAlias e) = true := by
  cases e with
  | col l p c =>
    cases p with
    | zero => simpa [replaceCorrSubExpr] using h
    | succ _ => simp [isCol0] at h
  | _ => simp [isCol0] at h

private theorem guaranteesNonNull_false_of_none (db : Tables α) (S : Stack α) (k : String)
    (r : Row α) (hrk : r k = none) (e : Expr) (h : guaranteesNonNull S.length k e = true) :
    isTrue (evalExpr db (S ++ [[r]]) [] e) = false := by
  cases e with
  | isNotNull a =>
    simp only [guaranteesNonNull] at h
    rw [evalExpr, isCol0_eval_none db S k r hrk a h]
    simp [isTrue, truthOf, Scalar.truth_ofBool]
  | cmp op a b =>
    simp only [guaranteesNonNull, Bool.or_eq_true] at h
    rcases h with ha | hb
    · rw [evalExpr, isCol0_eval_none db S k r hrk a ha]; simp [cmpCell, isTrue, truthOf]
    · rw [evalExpr, isCol0_eval_none db S k r hrk b hb]; simp [cmpCell, isTrue, truthOf]
  | _ => simp [guaranteesNonNull] at h

private theorem guaranteesNonNull_replaceCorrSub (lvl : Nat) (tbl k : String)
    (winFn : Option (AggFn × String)) (winAlias : String) (e : Expr)
    (h : guaranteesNonNull lvl k e = true) :
    guaranteesNonNull lvl k (replaceCorrSubExpr lvl tbl k winFn winAlias e) = true := by
  cases e with
  | isNotNull a =>
    simp only [guaranteesNonNull] at h
    simp only [replaceCorrSubExpr, guaranteesNonNull]
    exact isCol0_replaceCorrSub lvl tbl k winFn winAlias a h
  | cmp op a b =>
    simp only [guaranteesNonNull, Bool.or_eq_true] at h
    simp only [replaceCorrSubExpr, guaranteesNonNull, Bool.or_eq_true]
    rcases h with ha | hb
    · exact Or.inl (isCol0_replaceCorrSub lvl tbl k winFn winAlias a ha)
    · exact Or.inr (isCol0_replaceCorrSub lvl tbl k winFn winAlias b hb)
  | _ => simp [guaranteesNonNull] at h

private theorem evalSelect_corrScalarAgg (db : Tables α) (S : Stack α) (tbl k : String)
    (winFn : Option (AggFn × String)) (r : Row α) (v : α) (hrk : r k = some v) (q : Select)
    (h : matchCorrScalarAgg S.length tbl q = some (k, winFn)) :
    (match evalSelect db (S ++ [[r]]) q with
     | row :: _ => (row.head?).bind (·.2)
     | [] => none) =
    evalWinFn ((db tbl).filter fun r' => [k].map r' == [k].map r) winFn := by
  unfold matchCorrScalarAgg at h
  split at h
  · rename_i aggExpr _ tbl2 eqCond
    split at h
    · simp at h
    · rename_i htbl
      have htbl' : tbl2 = tbl := by simpa using htbl
      cases htbl'
      dsimp only at h
      split at h
      · rename_i k' winFn' hkOpt hwfOpt
        cases h
        have heqCond : ∀ r' : Row α,
            isTrue (evalExpr db (S ++ [[r]] ++ [[r']]) [] eqCond) = ([k].map r' == [k].map r) := by
          intro r'
          cases eqCond with
          | cmp op e1 e2 =>
            cases op with
            | eq =>
              cases e1 with
              | col l1 p1 c1 =>
                cases p1 with
                | zero =>
                  cases e2 with
                  | col l2 p2 c2 =>
                    cases p2 with
                    | zero =>
                      simp only at hkOpt
                      split at hkOpt
                      · rename_i hc1
                        cases hkOpt
                        simp only [Bool.and_eq_true, beq_iff_eq] at hc1
                        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc1
                        simp only [evalExpr, lookupCol, List.append_assoc, List.cons_append,
                          List.nil_append, List.length_append, List.length_singleton]
                        have h1 : (S ++ [[r], [r']])[S.length + 1]? = some [r'] := by
                          rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
                        have h2 : (S ++ [[r], [r']])[S.length]? = some [r] := by
                          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                        rw [h1, h2]
                        simp only [List.getElem?_cons_zero, hrk, List.map_cons, List.map_nil]
                        apply Bool.eq_iff_iff.mpr
                        rw [isTrue_cmpCell_eq_iff]
                        simp [Option.some.injEq]
                      · split at hkOpt
                        · rename_i hc2
                          cases hkOpt
                          simp only [Bool.and_eq_true, beq_iff_eq] at hc2
                          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc2
                          simp only [evalExpr, lookupCol, List.append_assoc, List.cons_append,
                            List.nil_append, List.length_append, List.length_singleton]
                          have h1 : (S ++ [[r], [r']])[S.length + 1]? = some [r'] := by
                            rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
                          have h2 : (S ++ [[r], [r']])[S.length]? = some [r] := by
                            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                          rw [h1, h2]
                          simp only [List.getElem?_cons_zero, hrk, List.map_cons, List.map_nil]
                          apply Bool.eq_iff_iff.mpr
                          rw [cmpCell_eq_comm, isTrue_cmpCell_eq_iff]
                          simp [Option.some.injEq]
                        · simp at hkOpt
                    | succ _ => simp at hkOpt
                  | _ => simp at hkOpt
                | succ _ => simp at hkOpt
              | _ => simp at hkOpt
            | _ => simp at hkOpt
          | _ => simp at hkOpt
        simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.nil_append, evalItem, holdsAll, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
          orderRows_nil, window, List.drop_zero, evalItems, List.map_cons, List.map_nil,
          List.head?_cons, Option.bind_some]
        have hkept : (((db tbl).map fun r' => [r']).filter fun lv =>
            isTrue (evalExpr db (S ++ [[r]] ++ [lv]) [] eqCond)) =
            ((db tbl).filter fun r' => [k].map r' == [k].map r).map fun r' => [r'] := by
          rw [List.filter_map]
          congr 1
          apply List.filter_congr
          intro r' _
          exact heqCond r'
        rw [hkept]
        have hagg_eq : extractAggWinFn (S ++ [[r]]).length aggExpr = some winFn := by
          cases aggExpr with
          | countStar => simpa [extractAggWinFn] using hwfOpt
          | agg fn arg =>
            cases arg with
            | col l p argCol =>
              cases p with
              | zero => simpa [extractAggWinFn, List.length_append] using hwfOpt
              | succ _ => simp at hwfOpt
            | _ => simp at hwfOpt
          | _ => simp at hwfOpt
        exact evalAggWinFn_eq db (S ++ [[r]]) ((db tbl).filter fun r' => [k].map r' == [k].map r)
          aggExpr winFn hagg_eq _
      · simp at h
  · simp at h

private theorem unusedWinAliasSpec (db : Tables α) (lvl : Nat) (winAlias : String)
    (r r_win : Row α) (hrw : ∀ c, c ≠ winAlias → r_win c = r c) :
    MapColsSpec db none
      (fun l pos c => !(l == lvl && pos == 0 && c == winAlias))
      Expr.col
      (fun _ S1 S2 =>
        S1.length = S2.length ∧ lvl < S1.length ∧
        (∀ l, l ≠ lvl → S1[l]? = S2[l]?) ∧
        S1[lvl]? = some [r] ∧ S2[lvl]? = some [r_win]) where
  push d S1 S2 lv hR _ := by
    obtain ⟨hlen, hlt, hoth, h1, h2⟩ := hR
    refine ⟨by simp [hlen], by simp; omega, ?_, ?_, ?_⟩
    · intro l hl
      by_cases hls : l < S1.length
      · have hls2 : l < S2.length := hlen ▸ hls
        rw [List.getElem?_append_left hls, List.getElem?_append_left hls2, hoth l hl]
      · have hge : S1.length ≤ l := Nat.le_of_not_lt hls
        have hge2 : S2.length ≤ l := hlen ▸ hge
        rw [List.getElem?_append_right hge, List.getElem?_append_right hge2, hlen]
    · rw [List.getElem?_append_left hlt, h1]
    · rw [List.getElem?_append_left (hlen ▸ hlt), h2]
  onStop _ _ _ _ hst := by simp at hst
  onCol d S1 S2 grp1 grp2 l pos c hR _ hp := by
    obtain ⟨_, _, hoth, h1, h2⟩ := hR
    simp only [evalExpr, lookupCol]
    by_cases hl : l = lvl
    · subst hl
      rw [h1, h2]
      cases pos with
      | zero =>
        simp only [beq_self_eq_true, Bool.and_true, Bool.true_and, Bool.not_eq_true',
          beq_eq_false_iff_ne] at hp
        exact hrw c hp
      | succ _ => rfl
    · rw [hoth l hl]

private theorem evalSelect_unused_winAlias (db : Tables α) (S : Stack α) (winAlias : String)
    (r r_win : Row α) (hrw : ∀ c, c ≠ winAlias → r_win c = r c) (q : Select)
    (hq : q.allCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 = true) :
    evalSelect db (S ++ [[r_win]]) q = evalSelect db (S ++ [[r]]) q := by
  have hspec := unusedWinAliasSpec db S.length winAlias r r_win hrw
  have hR : (S ++ [[r]]).length = (S ++ [[r_win]]).length ∧
      S.length < (S ++ [[r]]).length ∧
      (∀ l, l ≠ S.length → (S ++ [[r]])[l]? = (S ++ [[r_win]])[l]?) ∧
      (S ++ [[r]])[S.length]? = some [r] ∧
      (S ++ [[r_win]])[S.length]? = some [r_win] := by
    refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    intro l hl
    by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · have hgt : S.length < l := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hl)
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have h := evalSelect_mapCols hspec hR q hq
  rw [Select.mapCols_id] at h
  exact h

mutual
private theorem evalExpr_replaceCorrSub (db : Tables α) (S : Stack α) (tbl k : String)
    (winFn : Option (AggFn × String)) (winAlias : String)
    (r : Row α) (v : α) (hrk : r k = some v)
    (grp1 grp2 : List (Level α))
    (hgrp : (grp1 = [] ∧ grp2 = []) ∨
      (grp1 = [[r]] ∧ grp2 = [[winRow (db tbl) k winFn winAlias r]])) :
    ∀ e : Expr, e.allCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 = true →
      evalExpr db (S ++ [[winRow (db tbl) k winFn winAlias r]]) grp2
        (replaceCorrSubExpr S.length tbl k winFn winAlias e) =
      evalExpr db (S ++ [[r]]) grp1 e
  | .col l pos c, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr, evalExpr, lookupCol]
    by_cases hl : l = S.length
    · subst hl
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      cases pos with
      | zero =>
        simp only [beq_self_eq_true, Bool.and_true, Bool.true_and, Bool.not_eq_true',
          beq_eq_false_iff_ne] at h
        exact winRow_ne (db tbl) k winFn winAlias r c h
      | succ _ => rfl
    · by_cases hlt : l < S.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · have hgt : S.length < l := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hl)
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  | .lit _, _ => rfl
  | .countStar, _ => by
    rcases hgrp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [Expr.allCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubExpr, evalExpr,
      evalExpr_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp a h.1,
      evalExpr_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr, evalExpr,
      evalExpr_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp a h]
  | .agg fn a, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr, evalExpr]
    rcases hgrp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp only [List.map_cons, List.map_nil,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast,
        List.append_nil]
      congr 1; congr 1
      exact evalExpr_replaceCorrSub db S tbl k winFn winAlias r v hrk [] [] (Or.inl ⟨rfl, rfl⟩) a h
  | .caseWhen arms d, h => by
    simp only [Expr.allCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubExpr, evalExpr,
      evalArms_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp arms h.1,
      evalExpr_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp d h.2]
  | .fn _ xs, h | .array xs, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr, evalExpr,
      evalValues_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp xs h]
  | .exists q, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr, evalExpr]
    rw [evalSelect_unused_winAlias db S winAlias r _ (winRow_ne (db tbl) k winFn winAlias r) q h]
  | .sub q, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr]
    by_cases hm : (matchCorrScalarAgg S.length tbl q == some (k, winFn)) = true
    · rw [if_pos hm]
      have hm' : matchCorrScalarAgg S.length tbl q = some (k, winFn) := beq_iff_eq.mp hm
      simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      rw [winRow_self]
      exact (evalSelect_corrScalarAgg db S tbl k winFn r v hrk q hm').symm
    · rw [if_neg hm]
      simp only [evalExpr]
      rw [evalSelect_unused_winAlias db S winAlias r _ (winRow_ne (db tbl) k winFn winAlias r) q h]

private theorem evalArms_replaceCorrSub (db : Tables α) (S : Stack α) (tbl k : String)
    (winFn : Option (AggFn × String)) (winAlias : String)
    (r : Row α) (v : α) (hrk : r k = some v)
    (grp1 grp2 : List (Level α))
    (hgrp : (grp1 = [] ∧ grp2 = []) ∨
      (grp1 = [[r]] ∧ grp2 = [[winRow (db tbl) k winFn winAlias r]])) :
    ∀ arms : List (Expr × Expr),
      armsAllCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 arms = true →
      evalArms db (S ++ [[winRow (db tbl) k winFn winAlias r]]) grp2
        (replaceCorrSubArms S.length tbl k winFn winAlias arms) =
      evalArms db (S ++ [[r]]) grp1 arms
  | [], _ => rfl
  | (c, val) :: rest, h => by
    simp only [armsAllCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubArms, evalArms,
      evalExpr_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp c h.1.1,
      evalExpr_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp val h.1.2,
      evalArms_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp rest h.2]

private theorem evalValues_replaceCorrSub (db : Tables α) (S : Stack α) (tbl k : String)
    (winFn : Option (AggFn × String)) (winAlias : String)
    (r : Row α) (v : α) (hrk : r k = some v)
    (grp1 grp2 : List (Level α))
    (hgrp : (grp1 = [] ∧ grp2 = []) ∨
      (grp1 = [[r]] ∧ grp2 = [[winRow (db tbl) k winFn winAlias r]])) :
    ∀ xs : List Expr,
      exprsAllCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 xs = true →
      evalValues db (S ++ [[winRow (db tbl) k winFn winAlias r]]) grp2
        (replaceCorrSubExprs S.length tbl k winFn winAlias xs) =
      evalValues db (S ++ [[r]]) grp1 xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAllCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubExprs, evalValues,
      evalExpr_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp e h.1,
      evalValues_replaceCorrSub db S tbl k winFn winAlias r v hrk grp1 grp2 hgrp rest h.2]
end

private theorem holdsAll_replaceCorrSub (db : Tables α) (S : Stack α) (tbl k : String)
    (winFn : Option (AggFn × String)) (winAlias : String)
    (r : Row α) (v : α) (hrk : r k = some v) :
    ∀ es : List Expr,
      exprsAllCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 es = true →
      holdsAll db (S ++ [[winRow (db tbl) k winFn winAlias r]])
        (replaceCorrSubExprs S.length tbl k winFn winAlias es) =
      holdsAll db (S ++ [[r]]) es
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAllCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubExprs, holdsAll,
      evalExpr_replaceCorrSub db S tbl k winFn winAlias r v hrk [] [] (Or.inl ⟨rfl, rfl⟩) e h.1,
      holdsAll_replaceCorrSub db S tbl k winFn winAlias r v hrk rest h.2]

private theorem evalItems_replaceCorrSub (db : Tables α) (S : Stack α) (tbl k : String)
    (winFn : Option (AggFn × String)) (winAlias : String)
    (r : Row α) (v : α) (hrk : r k = some v) :
    ∀ its : List (Expr × String),
      itemsAllCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 its = true →
      evalItems db (S ++ [[winRow (db tbl) k winFn winAlias r]]) [[winRow (db tbl) k winFn winAlias r]]
        (replaceCorrSubItems S.length tbl k winFn winAlias its) =
      evalItems db (S ++ [[r]]) [[r]] its
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp only [itemsAllCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubItems, evalItems,
      evalExpr_replaceCorrSub db S tbl k winFn winAlias r v hrk _ _ (Or.inr ⟨rfl, rfl⟩) e h.1,
      evalItems_replaceCorrSub db S tbl k winFn winAlias r v hrk rest h.2]

private theorem replaceCorrSubExprs_mem (lvl : Nat) (tbl k : String)
    (winFn : Option (AggFn × String)) (winAlias : String) {e : Expr} :
    ∀ {es : List Expr}, e ∈ es →
      replaceCorrSubExpr lvl tbl k winFn winAlias e ∈ replaceCorrSubExprs lvl tbl k winFn winAlias es
  | [], h => by cases h
  | x :: xs, h => by
    simp only [replaceCorrSubExprs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (replaceCorrSubExprs_mem lvl tbl k winFn winAlias h)

private theorem rewriteCorrSubWindow_sound (db : Tables α) (S : Stack α) (q q' : Select)
    (h : rewriteCorrSubWindow S.length q = some q') :
    evalSelect db S q' = evalSelect db S q := by
  unfold rewriteCorrSubWindow at h
  split at h
  · rename_i d items tbl filter ord off lim
    dsimp only at h
    split at h
    · rename_i k winFn _
      split at h
      · rename_i hnn_any
        split at h
        · rename_i winAlias _
          split at h
          · rename_i hunused
            cases h
            simp only [isWinAliasUnused, Bool.and_eq_true, bne_iff_ne] at hunused
            obtain ⟨⟨hne_wk, hitems_ok⟩, hfilter_ok⟩ := hunused
            obtain ⟨e_nn, he_nn_mem, he_nn⟩ := List.any_eq_true.mp hnn_any
            simp only [evalSelect]
            have hout :
                (((evalFroms db S [.item (.windowAgg tbl [k] winFn winAlias)] [[]]).filter fun lv =>
                    holdsAll db (S ++ [lv]) (replaceCorrSubExprs S.length tbl k winFn winAlias filter)).map
                    fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2
                      (replaceCorrSubItems S.length tbl k winFn winAlias items)) =
                (((evalFroms db S [.item (.table tbl)] [[]]).filter fun lv =>
                    holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])).map
                    (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
              simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.nil_append, evalItem, evalWindowAgg_single_eq_map, List.map_map]
              rw [map_filter_map_eq_flatMap, map_filter_map_eq_flatMap]
              apply congrArg List.flatten
              apply List.map_congr_left
              intro r _
              cases hrk : r k with
              | none =>
                have hf1 : holdsAll db (S ++ [[r]]) filter = false := by
                  rw [holdsAll_all]
                  cases hall : filter.all (fun e => isTrue (evalExpr db (S ++ [[r]]) [] e)) with
                  | false => rfl
                  | true =>
                    exfalso
                    have ht := List.all_eq_true.mp hall e_nn he_nn_mem
                    have hf := guaranteesNonNull_false_of_none db S k r hrk e_nn he_nn
                    rw [hf] at ht; cases ht
                have hf2 : holdsAll db (S ++ [[winRow (db tbl) k winFn winAlias r]])
                    (replaceCorrSubExprs S.length tbl k winFn winAlias filter) = false := by
                  rw [holdsAll_all]
                  cases hall : (replaceCorrSubExprs S.length tbl k winFn winAlias filter).all
                      (fun e => isTrue (evalExpr db (S ++ [[winRow (db tbl) k winFn winAlias r]]) [] e)) with
                  | false => rfl
                  | true =>
                    exfalso
                    have hmem' := replaceCorrSubExprs_mem S.length tbl k winFn winAlias he_nn_mem
                    have ht := List.all_eq_true.mp hall _ hmem'
                    have hnn' := guaranteesNonNull_replaceCorrSub S.length tbl k winFn winAlias e_nn he_nn
                    have hrwk : winRow (db tbl) k winFn winAlias r k = none := by
                      rw [winRow_ne _ _ _ _ _ _ hne_wk.symm, hrk]
                    have hf := guaranteesNonNull_false_of_none db S k _ hrwk _ hnn'
                    rw [hf] at ht; cases ht
                simp [hf1, hf2]
              | some v =>
                have hf := holdsAll_replaceCorrSub db S tbl k winFn winAlias r v hrk filter hfilter_ok
                have hi := evalItems_replaceCorrSub db S tbl k winFn winAlias r v hrk items hitems_ok
                simp [hf, hi]
            rw [hout]
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-! ### Top-level soundness -/

private theorem windowRewriteSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (windowRewriteSelect S.length q) = evalSelect db S q := by
  unfold windowRewriteSelect
  cases h1 : rewriteSelfJoinWindow S.length q with
  | some q' => exact rewriteSelfJoinWindow_sound db S q q' h1
  | none =>
    cases h2 : rewriteCorrSubWindow S.length q with
    | some q' => exact rewriteCorrSubWindow_sound db S q q' h2
    | none => rfl

theorem windowRewrite_sound (db : Tables α) (q : Query) :
    evalQuery db (windowRewrite q) = evalQuery db q := by
  simpa [evalQuery, windowRewrite] using
    evalSelect_transformBottomUp (db := db)
      (onItem := fun _ it => it)
      (onSelect := windowRewriteSelect)
      (fun _ _ _ => rfl)
      (windowRewriteSelect_sound db)
      [] q

end Soundness

end CypherLean.Sql
