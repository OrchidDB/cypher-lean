import CypherLean.Optimize.ReachExists
import CypherLean.Optimize.JoinOrder
import CypherLean.Optimize.OrderContract

/-!
# Deduplicated reachability beyond key-only `EXISTS`

Extends `ReachExists` to eliminate exponential edge-distinct trail enumeration
(`Item.recTrail` / `Item.magicRecTrail`) in favor of polynomial deduplicated
reachability (`Item.reach`, `WITH RECURSIVE ... UNION`) plus an optional single
outer node-table join for non-key target columns:

1. **Filtered `EXISTS` (`reachExistsExt`)**: `EXISTS { MATCH (a)-[:R*1..]->(b) WHERE b.prop = ... }`
   rewrites `recTrail` to `Item.reach` + `INNER JOIN targetTable` on target keys.
2. **`*0..` `EXISTS` (`reachExistsExt`)**: `EXISTS { MATCH (a)-[:R*0..]->(b) WHERE ... }`
   splits depth 0 into a direct predicate over `srcCols` ORed with `EXISTS` over `Item.reach`.
3. **`COUNT(DISTINCT ...)` (`reachCountDistinct`)**: global `COUNT(DISTINCT ...)`
   over `*1..` trails (`recTrail` or `magicRecTrail`) replaces the trail with
   `Item.reach` (+ optional `targetTable` join), preserving `evalQuery` exactly.
4. **`SELECT DISTINCT` (`reachDistinctTop`)**: top-level `SELECT DISTINCT` over
   `*1..` trails (`recTrail` or `magicRecTrail`) replaces the trail with
   `Item.reach` (+ optional `targetTable` join), preserving `preRows` up to
   `List.Perm` (so `Observes` holds in `chooseTopPlan`).

Main theorems (all on `ValidDb m db`, zero `sorry`):
- `reachExistsExt_sound`, `reachExistsExt_outputNames`
- `reachCountDistinct_sound`, `reachCountDistinct_outputNames`
- `reachDistinctTop_preRows`, `reachDistinctTop_outputNames`
-/

namespace CypherLean.Sql

open CypherLean Optimize

set_option linter.unusedSectionVars false

/-! ## Helpers for target-table keys and column remapping -/

/-- `tt` is the table of a node mapping whose primary key is `tk`. -/
def nodeKeyDeclared (m : Mapping) (tt : String) (tk : List String) : Bool :=
  m.nodes.any fun nm => nm.table == tt && nm.key == tk

/-- Strip a leading `"t."` prefix from a column name, returning `some rest` if present. -/
def stripTargetPrefix (c : String) : Option String :=
  match c.data with
  | 't' :: '.' :: rest => some ⟨rest⟩
  | _ => none

/-- Join predicates `t.k = target.k` for every `k ∈ tk`, joining `reach` at
`reachPos` to `targetTable` at `tblPos` at query level `lvl`. -/
def reachTargetKeyEqs (lvl reachPos tblPos : Nat) (tk : List String) : List Expr :=
  tk.map fun k => .cmp .eq (.col lvl reachPos ("t." ++ k)) (.col lvl tblPos k)

/-- Build a conjunction of expressions (`TRUE` when empty). -/
def andAll : List Expr → Expr
  | [] => .lit (.bool true)
  | [e] => e
  | e :: es => .and e (andAll es)

/-- Check that every column reference at `(lvl, pos)` satisfies `pred col`. -/
def posColPred (lvl pos : Nat) (pred : String → Bool) : Nat → Nat → String → Bool :=
  fun l p c => if l == lvl && p == pos then pred c else true

/-- Column `c` is a target column `"t." ++ rest`. -/
def isTargetCol (c : String) : Bool :=
  (stripTargetPrefix c).isSome

/-- Column `c` is `"__mk" ++ i` for some `i < n`. -/
def isMagicKeyCol (n : Nat) (c : String) : Bool :=
  (List.range n).any fun i => c == "__mk" ++ toString i

/-- Column `c` is a target key column `"t." ++ k` for `k ∈ tk`. -/
def isTargetKeyCol (tk : List String) (c : String) : Bool :=
  (tk.map ("t." ++ ·)).contains c

/-- Remap `(lvl, pos, "t." ++ rest)` → `(lvl, pos + 1, rest)`, shifting any
`p > pos` at level `lvl` to `p + 1`. -/
def remapRecTrailWithTable (lvl pos : Nat) : Nat → Nat → String → Expr :=
  fun l p c =>
    if l == lvl then
      if p == pos then
        match stripTargetPrefix c with
        | some rest => .col l (pos + 1) rest
        | none => .col l p c
      else if p > pos then .col l (p + 1) c
      else .col l p c
    else .col l p c

/-- Remap `magicRecTrail` at `(lvl, pos)` when replaced by `[derived seed, reach]`:
`"__mk" ++ i` stays at `pos`; `"t." ++ rest` moves to `pos + 1`; `p > pos` shifts by `+1`. -/
def remapMagicKeyOnly (lvl pos nKeys : Nat) : Nat → Nat → String → Expr :=
  fun l p c =>
    if l == lvl then
      if p == pos then
        if isMagicKeyCol nKeys c then .col l pos c
        else .col l (pos + 1) c
      else if p > pos then .col l (p + 1) c
      else .col l p c
    else .col l p c

/-- Remap `magicRecTrail` at `(lvl, pos)` when replaced by `[derived seed, reach, table tt]`:
`"__mk" ++ i` stays at `pos`; `"t." ++ rest` moves to `(pos + 2, rest)`; `p > pos` shifts by `+2`. -/
def remapMagicWithTable (lvl pos nKeys : Nat) : Nat → Nat → String → Expr :=
  fun l p c =>
    if l == lvl then
      if p == pos then
        if isMagicKeyCol nKeys c then .col l pos c
        else match stripTargetPrefix c with
          | some rest => .col l (pos + 2) rest
          | none => .col l (pos + 1) c
      else if p > pos then .col l (p + 2) c
      else .col l p c
    else .col l p c

/-! ## Part 1: Filtered `EXISTS` and `*0..` `EXISTS` -/

mutual
/-- Substitute `(lvl, 0, c)` with the matching expression in `sc` (for depth-0 of `*0..`).
Returns `none` if `e` contains a nested subquery or an unmapped `(lvl, 0, c)`. -/
def substSrcExpr (lvl : Nat) (sc : List (String × Expr)) : Expr → Option Expr
  | .col l p c =>
    if l == lvl && p == 0 then
      (sc.find? (fun pair => pair.1 == c)).map Prod.snd
    else if l == lvl then none
    else some (.col l p c)
  | .lit v => some (.lit v)
  | .cmp op a b => do pure (.cmp op (← substSrcExpr lvl sc a) (← substSrcExpr lvl sc b))
  | .arith op a b => do pure (.arith op (← substSrcExpr lvl sc a) (← substSrcExpr lvl sc b))
  | .and a b => do pure (.and (← substSrcExpr lvl sc a) (← substSrcExpr lvl sc b))
  | .or a b => do pure (.or (← substSrcExpr lvl sc a) (← substSrcExpr lvl sc b))
  | .not a => do pure (.not (← substSrcExpr lvl sc a))
  | .isNull a => do pure (.isNull (← substSrcExpr lvl sc a))
  | .isNotNull a => do pure (.isNotNull (← substSrcExpr lvl sc a))
  | .size a => do pure (.size (← substSrcExpr lvl sc a))
  | .abs a => do pure (.abs (← substSrcExpr lvl sc a))
  | .strPred op a b => do pure (.strPred op (← substSrcExpr lvl sc a) (← substSrcExpr lvl sc b))
  | .fn name xs => do pure (.fn name (← substSrcExprs lvl sc xs))
  | .array xs => do pure (.array (← substSrcExprs lvl sc xs))
  | .caseWhen arms d => do pure (.caseWhen (← substSrcArms lvl sc arms) (← substSrcExpr lvl sc d))
  | .countStar | .agg _ _ | .exists _ | .sub _ => none

def substSrcExprs (lvl : Nat) (sc : List (String × Expr)) : List Expr → Option (List Expr)
  | [] => some []
  | e :: es => do pure ((← substSrcExpr lvl sc e) :: (← substSrcExprs lvl sc es))

def substSrcArms (lvl : Nat) (sc : List (String × Expr)) : List (Expr × Expr) → Option (List (Expr × Expr))
  | [] => some []
  | (c, v) :: rest => do pure ((← substSrcExpr lvl sc c, ← substSrcExpr lvl sc v) :: (← substSrcArms lvl sc rest))
end

/-- Rewrite a `minD = 1` single-item `recTrail` `EXISTS` subquery to `reach`
(+ `table tt` when non-key columns are read). Returns `none` if not applicable. -/
def reachExistsSub1 (m : Mapping) (lvl : Nat) (et : String) (near far eid : List String)
    (tt : String) (tk : List String) (sk : List Expr) (filter : List Expr) : Option Select :=
  if edgeIdDeclared m et eid then
    if exprsAllCols none (posColPred lvl 0 (isTargetKeyCol tk)) (lvl + 1) filter then
      some (.mk false [(.lit (.int 1), "one")] [.item (.reach et near far tt tk sk)] filter none [] 0 (some 1))
    else if nodeKeyDeclared m tt tk &&
        exprsAllCols none (posColPred lvl 0 isTargetCol) (lvl + 1) filter then
      let filter' := reachTargetKeyEqs lvl 0 1 tk ++
        exprsMapCols none (remapRecTrailWithTable lvl 0) (lvl + 1) filter
      some (.mk false [(.lit (.int 1), "one")]
        [.item (.reach et near far tt tk sk), .item (.table tt)] filter' none [] 0 (some 1))
    else none
  else none

/-- Rewrite an `EXISTS` expression (filtered `*1..` and `*0..`) at stack length `lvl`. -/
def reachExistsExtExpr (m : Mapping) (lvl : Nat) : Expr → Expr
  | .exists q =>
    match q with
    | .mk _ _ [.item (.recTrail et near far eid tt tk _ minD sk sc prior kf)] filter none _ off lim =>
      if prior.isEmpty && kf.isEmpty && off == 0 && lim != some 0 then
        if minD == 1 then
          match reachExistsSub1 m lvl et near far eid tt tk sk filter with
          | some q' => .exists q'
          | none => .exists q
        else if minD == 0 && !sk.isEmpty then
          match reachExistsSub1 m lvl et near far eid tt tk sk filter,
                substSrcExprs lvl sc filter with
          | some q1, some f0 =>
            let q0 := Select.mk false [(.lit (.int 1), "one")] [] (sk.map .isNotNull ++ f0) none [] 0 (some 1)
            .or (.exists q0) (.exists q1)
          | _, _ => .exists q
        else .exists q
      else .exists q
    | _ => .exists q
  | .and a b => .and (reachExistsExtExpr m lvl a) (reachExistsExtExpr m lvl b)
  | .or a b => .or (reachExistsExtExpr m lvl a) (reachExistsExtExpr m lvl b)
  | .not a => .not (reachExistsExtExpr m lvl a)
  | e => e

def reachExistsExtSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter.map (reachExistsExtExpr m (lvl + 1))) grp ord off lim
  | q => q

/-- **Extended recursive `EXISTS` reachability** (filtered `*1..` + `*0..`). -/
def reachExistsExt (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (reachExistsExtSelect m) 0

theorem reachExistsExt_outputNames (m : Mapping) (q : Query) :
    (reachExistsExt m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ q => by cases q <;> rfl) 0 q

/-! ## Part 2 & 3: Shared replacement for `COUNT(DISTINCT)` and `SELECT DISTINCT` -/

/-- Whether an item at `froms[pos]` is an eligible `recTrail` or `magicRecTrail`
and how to replace it. -/
inductive TrailReplacement where
  | recKeyOnly (et : String) (near far : List String) (tt : String) (tk : List String) (sk : List Expr)
  | recWithTable (et : String) (near far : List String) (tt : String) (tk : List String) (sk : List Expr)
  | magicKeyOnly (seed : Select) (et : String) (near far : List String) (tt : String) (tk : List String)
  | magicWithTable (seed : Select) (et : String) (near far : List String) (tt : String) (tk : List String)

/-- Check that every `From` in `fs` is a plain `.item` (no `leftJoin`). -/
def allPlainItems : List From → Bool
  | [] => true
  | .item _ :: rest => allPlainItems rest
  | .leftJoin _ _ :: _ => false

/-- Check that no `Item` in `froms.drop (pos + 1)` references `(lvl, pos)` outside `pred`. -/
def fromsAllColsLocal (lvl : Nat) (pred : Nat → Nat → String → Bool) (fs : List From) : Bool :=
  fromsAllCols (some lvl) pred lvl fs

/-- Try to find the first `recTrail` or `magicRecTrail` in `froms` (when all `froms`
are plain `.item`s) that can be replaced by `Item.reach` (+ optional `targetTable`). -/
def findTrailReplacement (m : Mapping) (lvl : Nat) (items : List (Expr × String))
    (froms : List From) (filter : List Expr) : Option (Nat × TrailReplacement) :=
  if !allPlainItems froms then none
  else
    let rec go (pos : Nat) : List From → Option (Nat × TrailReplacement)
      | [] => none
      | .item (.recTrail et near far eid tt tk _ minD sk _ prior kf) :: rest =>
        if minD == 1 && prior.isEmpty && kf.isEmpty && edgeIdDeclared m et eid then
          let keyOnly :=
            itemsAllCols (some lvl) (posColPred lvl pos (isTargetKeyCol tk)) (lvl + 1) items &&
            exprsAllCols (some lvl) (posColPred lvl pos (isTargetKeyCol tk)) (lvl + 1) filter &&
            fromsAllColsLocal lvl (posColPred lvl pos (isTargetKeyCol tk)) rest
          if keyOnly then
            some (pos, .recKeyOnly et near far tt tk sk)
          else if nodeKeyDeclared m tt tk &&
              itemsAllCols (some lvl) (posColPred lvl pos isTargetCol) (lvl + 1) items &&
              exprsAllCols (some lvl) (posColPred lvl pos isTargetCol) (lvl + 1) filter &&
              fromsAllColsLocal lvl (posColPred lvl pos isTargetCol) rest then
            some (pos, .recWithTable et near far tt tk sk)
          else go (pos + 1) rest
        else go (pos + 1) rest
      | .item (.magicRecTrail seed et near far eid tt tk _ minD kf) :: rest =>
        if minD == 1 && kf.isEmpty && edgeIdDeclared m et eid &&
            decide (((List.range tk.length).map fun i => "__mk" ++ toString i).Nodup) then
          let nKeys := tk.length
          let keyOrMk : String → Bool := fun c => isMagicKeyCol nKeys c || isTargetKeyCol tk c
          let tgtOrMk : String → Bool := fun c => isMagicKeyCol nKeys c || isTargetCol c
          let keyOnly :=
            itemsAllCols (some lvl) (posColPred lvl pos keyOrMk) (lvl + 1) items &&
            exprsAllCols (some lvl) (posColPred lvl pos keyOrMk) (lvl + 1) filter &&
            fromsAllColsLocal lvl (posColPred lvl pos keyOrMk) rest
          if keyOnly then
            some (pos, .magicKeyOnly seed et near far tt tk)
          else if nodeKeyDeclared m tt tk &&
              itemsAllCols (some lvl) (posColPred lvl pos tgtOrMk) (lvl + 1) items &&
              exprsAllCols (some lvl) (posColPred lvl pos tgtOrMk) (lvl + 1) filter &&
              fromsAllColsLocal lvl (posColPred lvl pos tgtOrMk) rest then
            some (pos, .magicWithTable seed et near far tt tk)
          else go (pos + 1) rest
        else go (pos + 1) rest
      | _ :: rest => go (pos + 1) rest
    go 0 froms

/-- Apply a `TrailReplacement` at position `pos` of a `SELECT` at query level `lvl`. -/
def applyTrailReplacement (lvl pos : Nat) (rep : TrailReplacement) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let pre := froms.take pos
    let post := froms.drop (pos + 1)
    match rep with
    | .recKeyOnly et near far tt tk sk =>
      .mk d items (pre ++ [.item (.reach et near far tt tk sk)] ++ post) filter grp ord off lim
    | .recWithTable et near far tt tk sk =>
      let f := remapRecTrailWithTable lvl pos
      let items' := itemsMapCols (some lvl) f (lvl + 1) items
      let post' := fromsMapCols (some lvl) f lvl post
      let filter' := reachTargetKeyEqs lvl pos (pos + 1) tk ++ exprsMapCols (some lvl) f (lvl + 1) filter
      let grp' := grp.map (exprsMapCols (some lvl) f (lvl + 1))
      .mk d items' (pre ++ [.item (.reach et near far tt tk sk), .item (.table tt)] ++ post')
        filter' grp' ord off lim
    | .magicKeyOnly seed et near far tt tk =>
      let f := remapMagicKeyOnly lvl pos tk.length
      let mkExprs := (List.range tk.length).map fun i => Expr.col lvl pos ("__mk" ++ toString i)
      let items' := itemsMapCols (some lvl) f (lvl + 1) items
      let post' := fromsMapCols (some lvl) f lvl post
      let filter' := exprsMapCols (some lvl) f (lvl + 1) filter
      let grp' := grp.map (exprsMapCols (some lvl) f (lvl + 1))
      .mk d items' (pre ++ [.item (.derived seed), .item (.reach et near far tt tk mkExprs)] ++ post')
        filter' grp' ord off lim
    | .magicWithTable seed et near far tt tk =>
      let f := remapMagicWithTable lvl pos tk.length
      let mkExprs := (List.range tk.length).map fun i => Expr.col lvl pos ("__mk" ++ toString i)
      let items' := itemsMapCols (some lvl) f (lvl + 1) items
      let post' := fromsMapCols (some lvl) f lvl post
      let filter' := reachTargetKeyEqs lvl (pos + 1) (pos + 2) tk ++ exprsMapCols (some lvl) f (lvl + 1) filter
      let grp' := grp.map (exprsMapCols (some lvl) f (lvl + 1))
      .mk d items'
        (pre ++ [.item (.derived seed), .item (.reach et near far tt tk mkExprs), .item (.table tt)] ++ post')
        filter' grp' ord off lim
  | q => q

theorem applyTrailReplacement_outputNames (lvl pos : Nat) (rep : TrailReplacement) (q : Select) :
    (applyTrailReplacement lvl pos rep q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases rep <;> simp [applyTrailReplacement, Select.outputNames, itemsMapCols_names]

/-! ### Part 2: `COUNT(DISTINCT ...)` over `*1..` -/

mutual
/-- An expression whose value on `(S ++ [rep], grp)` depends on `grp` ONLY through
`.agg .countDistinct a` (never reads `lvl` outside `.agg .countDistinct`, and never
uses multiplicity-sensitive aggregates). -/
def isCountDistinctOnlyExpr (lvl : Nat) : Expr → Bool
  | .col l _ _ => l != lvl
  | .lit _ => true
  | .cmp _ a b => isCountDistinctOnlyExpr lvl a && isCountDistinctOnlyExpr lvl b
  | .arith _ a b => isCountDistinctOnlyExpr lvl a && isCountDistinctOnlyExpr lvl b
  | .and a b => isCountDistinctOnlyExpr lvl a && isCountDistinctOnlyExpr lvl b
  | .or a b => isCountDistinctOnlyExpr lvl a && isCountDistinctOnlyExpr lvl b
  | .not a => isCountDistinctOnlyExpr lvl a
  | .isNull a => isCountDistinctOnlyExpr lvl a
  | .isNotNull a => isCountDistinctOnlyExpr lvl a
  | .size a => isCountDistinctOnlyExpr lvl a
  | .abs a => isCountDistinctOnlyExpr lvl a
  | .strPred _ a b => isCountDistinctOnlyExpr lvl a && isCountDistinctOnlyExpr lvl b
  | .fn _ xs => isCountDistinctOnlyExprs lvl xs
  | .array xs => isCountDistinctOnlyExprs lvl xs
  | .caseWhen arms d => isCountDistinctOnlyArms lvl arms && isCountDistinctOnlyExpr lvl d
  | .agg .countDistinct _ => true
  | .countStar | .agg _ _ | .exists _ | .sub _ => false

def isCountDistinctOnlyExprs (lvl : Nat) : List Expr → Bool
  | [] => true
  | e :: es => isCountDistinctOnlyExpr lvl e && isCountDistinctOnlyExprs lvl es

def isCountDistinctOnlyArms (lvl : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest =>
    isCountDistinctOnlyExpr lvl c && isCountDistinctOnlyExpr lvl v && isCountDistinctOnlyArms lvl rest
end

def reachCountDistinctSelect (m : Mapping) (lvl : Nat) : Select → Select
  | q@(.mk _ items froms filter (some []) _ _ _) =>
    if items.all (fun p => isCountDistinctOnlyExpr lvl p.1) then
      match findTrailReplacement m lvl items froms filter with
      | some (pos, rep) => applyTrailReplacement lvl pos rep q
      | none => q
    else q
  | q => q

/-- **`reachCountDistinct`**: replace `*1..` trails with deduplicated reachability
inside global `COUNT(DISTINCT ...)` queries. -/
def reachCountDistinct (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (reachCountDistinctSelect m) 0

theorem reachCountDistinct_outputNames (m : Mapping) (q : Query) :
    (reachCountDistinct m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl q => by
    cases q with
    | unionAll _ _ _ => rfl
    | mk d items froms filter grp ord off lim =>
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | cons _ _ => rfl
        | nil =>
          simp only [reachCountDistinctSelect]
          split
          · split
            · exact applyTrailReplacement_outputNames _ _ _ _
            · rfl
          · rfl) 0 q

/-! ### Part 3: Top-level `SELECT DISTINCT` over `*1..` -/

def reachDistinctSelect (m : Mapping) : Select → Select
  | q@(.mk true items froms filter none _ _ _) =>
    match findTrailReplacement m 0 items froms filter with
    | some (pos, rep) => applyTrailReplacement 0 pos rep q
    | none => q
  | q => q

/-- **`reachDistinctTop`**: replace `*1..` trails with deduplicated reachability
in a top-level `SELECT DISTINCT` (or inside an outer derived-table wrapper). -/
def reachDistinctTop (m : Mapping) : Query → Query
  | q@(.mk d items [.item (.derived inner)] filter none ord off lim) =>
    match inner with
    | .mk true _ _ _ none [] 0 none =>
      .mk d items [.item (.derived (reachDistinctSelect m inner))] filter none ord off lim
    | _ => q
  | q => reachDistinctSelect m q

theorem reachDistinctSelect_outputNames (m : Mapping) (q : Select) :
    (reachDistinctSelect m q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d <;> cases grp <;> try rfl
    simp only [reachDistinctSelect]
    split
    · exact applyTrailReplacement_outputNames _ _ _ _
    · rfl

theorem reachDistinctTop_outputNames (m : Mapping) (q : Query) :
    (reachDistinctTop m q).outputNames = q.outputNames := by
  unfold reachDistinctTop
  split
  · split <;> rfl
  · exact reachDistinctSelect_outputNames m q

/-! ## Soundness proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Tag a target row with `"t."` prefixes, matching `recTrailStep`. -/
private def tagTargetRow (tr : Row α) : Row α :=
  fun c => match c.data with | 't' :: '.' :: rest => tr ⟨rest⟩ | _ => none

private theorem tagTargetRow_prefix (tr : Row α) (c : String) :
    tagTargetRow tr ("t." ++ c) = tr c := by
  simp [tagTargetRow, String.data_append]

private theorem tagTargetRow_strip {tr : Row α} {c rest : String} (h : stripTargetPrefix c = some rest) :
    tagTargetRow tr c = tr rest := by
  unfold stripTargetPrefix at h
  unfold tagTargetRow
  cases hc : c.data with
  | nil => rw [hc] at h; simp at h
  | cons a l1 =>
    rw [hc] at h
    cases l1 with
    | nil => simp at h
    | cons b l2 =>
      by_cases ha : a = 't'
      · subst ha
        by_cases hb : b = '.'
        · subst hb
          simp at h; subst h; rfl
        · split at h
          · rename_i r heq; cases heq; exact absurd rfl hb
          · simp at h
      · split at h
        · rename_i r heq; cases heq; exact absurd rfl ha
        · simp at h

private theorem keyEq_cons_eq (x y : Option α) (xs ys : List (Option α)) :
    keyEq (x :: xs) (y :: ys) =
      ((match (x, y) with | (some a, some b) => decide (a = b) | _ => false) && keyEq xs ys) := by
  simp only [keyEq, List.length_cons, List.zip_cons_cons, List.all_cons]
  have hlen_eq : (xs.length + 1 == ys.length + 1) = (xs.length == ys.length) := by
    by_cases h : xs.length = ys.length <;> simp [h]
  rw [hlen_eq]
  cases (xs.length == ys.length) <;> simp
  rfl

/-- `keyEq` implies equality and non-nullness of every component. -/
private theorem keyEq_true_iff : ∀ (a b : List (Option α)),
    keyEq a b = true ↔ a = b ∧ ∀ x ∈ a, x.isSome
  | [], [] => by simp [keyEq]
  | [], _ :: _ => by simp [keyEq]
  | _ :: _, [] => by simp [keyEq]
  | x :: xs, y :: ys => by
    rw [keyEq_cons_eq]
    cases x with
    | none => simp
    | some vx =>
      cases y with
      | none => simp
      | some vy =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, Option.some.injEq,
          List.mem_cons, forall_eq_or_imp, Option.isSome_some, true_and, keyEq_true_iff xs ys]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- On `ValidDb`, a declared node table has non-null, unique primary keys. -/
private theorem nodeKey_props {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    {tt : String} {tk : List String} (h : nodeKeyDeclared m tt tk = true) :
    (∀ tr ∈ db tt, ∀ k ∈ tk, (tr k).isSome) ∧
    (∀ tr₁ ∈ db tt, ∀ tr₂ ∈ db tt, tk.map tr₁ = tk.map tr₂ → tr₁ = tr₂) := by
  obtain ⟨nm, hnm, hdecl⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hdecl
  obtain ⟨rfl, rfl⟩ := hdecl
  have hvn := hv.1 nm hnm
  refine ⟨hvn.1, fun tr₁ h₁ tr₂ h₂ heq => ?_⟩
  exact pairwise_unique hvn.2 h₁ h₂ (fun hne => hne heq) (fun hne => hne heq.symm)

/-- Every row emitted by `recTrailStep` is `tagTargetRow tr` for some `tr ∈ targets`. -/
private theorem recTrailStep_mem_tagTarget (edges targets : List (Row α))
    (near far eid tk : List String) :
    ∀ (k : Nat) (src : List (Option α)) (used : List (List (Option α))) (r : Row α),
      r ∈ recTrailStep edges targets near far eid tk k src used →
      ∃ tr ∈ targets, r = tagTargetRow tr ∧ taggedKey tk r = tk.map tr
  | 0, _, _, _, hr => by cases hr
  | 1, src, used, r, hr => by
    simp only [recTrailStep, List.mem_flatMap] at hr
    obtain ⟨er, _, hr⟩ := hr
    split at hr
    · simp only [List.mem_map, List.mem_filter] at hr
      obtain ⟨tr, ⟨htr, _⟩, rfl⟩ := hr
      refine ⟨tr, htr, rfl, ?_⟩
      unfold taggedKey
      apply List.map_congr_left
      intro c _
      exact tagTargetRow_prefix tr c
    · cases hr
  | k + 2, src, used, r, hr => by
    simp only [recTrailStep, List.mem_flatMap] at hr
    obtain ⟨er, _, hr⟩ := hr
    split at hr
    · simp only [List.mem_flatMap, List.mem_filter] at hr
      obtain ⟨tr, _, hr'⟩ := hr
      exact recTrailStep_mem_tagTarget edges targets near far eid tk (k + 1) _ _ r hr'
    · cases hr

/-- Every row emitted by `evalRecTrail` with `minDepth = 1` is `tagTargetRow tr` for some `tr ∈ targets`. -/
private theorem evalRecTrail_one_mem_tagTarget (edges targets : List (Row α))
    (near far eid tk : List String) (src : List (Option α)) (srcRow : OutRow α)
    (prior : List (List (Option α))) {r : Row α}
    (hr : r ∈ evalRecTrail edges targets near far eid tk 1 src srcRow prior) :
    ∃ tr ∈ targets, r = tagTargetRow tr ∧ taggedKey tk r = tk.map tr := by
  unfold evalRecTrail at hr
  split at hr
  · cases hr
  · simp only [List.mem_flatMap] at hr
    obtain ⟨k, hk, hr⟩ := hr
    simp only [List.mem_range'_1] at hk
    cases k with
    | zero => omega
    | succ k' => exact recTrailStep_mem_tagTarget edges targets near far eid tk (k' + 1) src prior r hr

/-- `holdsAll` of `reachTargetKeyEqs` holds iff `keyEq` holds between the reach row's
`"t."`-prefixed key and the target row's key. -/
private theorem holdsAll_reachTargetKeyEqs (db : Tables α) (S : Stack α) (lv : Level α)
    (reachPos tblPos : Nat) (rr tr : Row α)
    (hrr : lv[reachPos]? = some rr) (htr : lv[tblPos]? = some tr) :
    ∀ tk : List String,
      holdsAll db (S ++ [lv]) (reachTargetKeyEqs S.length reachPos tblPos tk) =
        keyEq (tk.map fun k => rr ("t." ++ k)) (tk.map tr)
  | [] => rfl
  | k :: ks => by
    simp only [reachTargetKeyEqs, List.map_cons, holdsAll, evalExpr, lookupCol,
      List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
      List.getElem?_cons_zero, hrr, htr]
    rw [keyEq_cons_eq]
    have ih := holdsAll_reachTargetKeyEqs db S lv reachPos tblPos rr tr hrr htr ks
    simp only [reachTargetKeyEqs] at ih
    rw [ih]
    congr 1
    cases rr ("t." ++ k) with
    | none => cases tr k <;> simp [cmpCell, isTrue, truthOf]
    | some v1 =>
      cases tr k with
      | none => simp [cmpCell, isTrue, truthOf]
      | some v2 => simp [cmpCell, cmpVal, isTrue_ofBool]

/-- Core set-equivalence between `evalRecTrail ... 1` and `(evalReach, db tt)` joined on `tk`. -/
theorem recTrail_iff_reach_join {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    {et : String} (near far : List String) {eid : List String} {tt : String} {tk : List String}
    (hEdge : edgeIdDeclared m et eid = true) (hNode : nodeKeyDeclared m tt tk = true)
    (src : List (Option α)) (srcRow : OutRow α) :
    (∀ r ∈ evalRecTrail (db et) (db tt) near far eid tk 1 src srcRow [],
      ∃ rr ∈ evalReach (db et) (db tt) near far tk src,
      ∃ tr ∈ db tt, r = tagTargetRow tr ∧
        keyEq (tk.map fun k => rr ("t." ++ k)) (tk.map tr) = true) ∧
    (∀ rr ∈ evalReach (db et) (db tt) near far tk src,
      ∀ tr ∈ db tt,
        keyEq (tk.map fun k => rr ("t." ++ k)) (tk.map tr) = true →
        tagTargetRow tr ∈ evalRecTrail (db et) (db tt) near far eid tk 1 src srcRow []) := by
  have hIdNear := hIdNear_of_validDb hv hEdge near
  obtain ⟨hNonNull, hUniq⟩ := nodeKey_props hv hNode
  constructor
  · intro r hr
    obtain ⟨tr, htr, rfl, htag⟩ := evalRecTrail_one_mem_tagTarget _ _ _ _ _ _ _ _ _ hr
    have hsrc : ¬(src.any Option.isNone || src.isEmpty) = true := by
      unfold evalRecTrail at hr
      split at hr
      · cases hr
      · assumption
    have hreach : taggedKey tk (tagTargetRow tr) ∈
        reachFromN (db et) (db tt) near far tk src (db et).length := by
      unfold evalRecTrail at hr
      rw [if_neg hsrc] at hr
      simp only [List.mem_flatMap, List.mem_range'_1] at hr
      obtain ⟨k, hk, hrk⟩ := hr
      cases k with
      | zero => omega
      | succ k' =>
        exact (exists_trail_iff_reachable (db et) (db tt) near far eid tk hIdNear src _).mp
          ⟨k' + 1, tagTargetRow tr, by omega, hrk, rfl⟩
    refine ⟨reachRow tk (taggedKey tk (tagTargetRow tr)), ?_, tr, htr, rfl, ?_⟩
    · unfold evalReach
      rw [if_neg hsrc]
      exact List.mem_map.mpr ⟨_, hreach, rfl⟩
    · have hmap : tk.map (fun k => reachRow tk (taggedKey tk (tagTargetRow tr)) ("t." ++ k)) =
          tk.map tr := by
        rw [← htag]
        apply List.map_congr_left
        intro c hc
        exact reachRow_taggedKey tk (tagTargetRow tr) c hc
      rw [hmap, keyEq_true_iff]
      refine ⟨rfl, ?_⟩
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact hNonNull tr htr k hk
  · intro rr hrr tr htr hkeq
    have hsrc : ¬(src.any Option.isNone || src.isEmpty) = true := by
      unfold evalReach at hrr
      split at hrr
      · cases hrr
      · assumption
    unfold evalReach at hrr
    rw [if_neg hsrc] at hrr
    obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hrr
    obtain ⟨k, r, hk1, hrk, hkr⟩ :=
      (exists_trail_iff_reachable (db et) (db tt) near far eid tk hIdNear src key).mpr hkey
    obtain ⟨tr', htr', rfl, htag'⟩ := recTrailStep_mem_tagTarget _ _ _ _ _ _ k src [] r hrk
    have hmap : tk.map (fun c => reachRow tk key ("t." ++ c)) = tk.map tr' := by
      subst hkr
      rw [← htag']
      apply List.map_congr_left
      intro c hc
      exact reachRow_taggedKey tk (tagTargetRow tr') c hc
    rw [hmap, keyEq_true_iff] at hkeq
    have htr_eq : tr' = tr := hUniq tr' htr' tr htr hkeq.1
    subst htr_eq
    have hle : k ≤ (db et).length := by
      refine Nat.le_of_not_lt fun hgt => ?_
      have hav : availEdges (db et) eid [] = (db et).length := by
        unfold availEdges
        rw [List.filter_eq_self.mpr (fun _ _ => by simp)]
      rw [recTrailStep_gt_avail (db et) (db tt) near far eid tk k src [] (by omega)] at hrk
      cases hrk
    unfold evalRecTrail
    rw [if_neg hsrc]
    simp only [List.mem_flatMap, List.mem_range'_1]
    refine ⟨k, ⟨hk1, by omega⟩, ?_⟩
    cases k with
    | zero => omega
    | succ k' => exact hrk

/-- Key-only core set-equivalence: every `evalRecTrail` row agrees on `"t." ++ k` with
some `evalReach` row and vice versa. -/
theorem recTrail_iff_reach_keyOnly {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    {et : String} (near far : List String) {eid : List String} (tt : String) (tk : List String)
    (hEdge : edgeIdDeclared m et eid = true)
    (src : List (Option α)) (srcRow : OutRow α) :
    (∀ r ∈ evalRecTrail (db et) (db tt) near far eid tk 1 src srcRow [],
      ∃ rr ∈ evalReach (db et) (db tt) near far tk src,
        ∀ c ∈ tk, r ("t." ++ c) = rr ("t." ++ c)) ∧
    (∀ rr ∈ evalReach (db et) (db tt) near far tk src,
      ∃ r ∈ evalRecTrail (db et) (db tt) near far eid tk 1 src srcRow [],
        ∀ c ∈ tk, r ("t." ++ c) = rr ("t." ++ c)) := by
  have hIdNear := hIdNear_of_validDb hv hEdge near
  constructor
  · intro r hr
    have hsrc : ¬(src.any Option.isNone || src.isEmpty) = true := by
      unfold evalRecTrail at hr
      split at hr
      · cases hr
      · assumption
    unfold evalRecTrail at hr; rw [if_neg hsrc] at hr
    simp only [List.mem_flatMap, List.mem_range'_1] at hr
    obtain ⟨k, hk, hrk⟩ := hr
    cases k with
    | zero => omega
    | succ k' =>
      have hreach := (exists_trail_iff_reachable (db et) (db tt) near far eid tk hIdNear src
        (taggedKey tk r)).mp ⟨k' + 1, r, by omega, hrk, rfl⟩
      refine ⟨reachRow tk (taggedKey tk r), ?_, fun c hc => (reachRow_taggedKey tk r c hc).symm⟩
      unfold evalReach; rw [if_neg hsrc]
      exact List.mem_map.mpr ⟨_, hreach, rfl⟩
  · intro rr hrr
    have hsrc : ¬(src.any Option.isNone || src.isEmpty) = true := by
      unfold evalReach at hrr
      split at hrr
      · cases hrr
      · assumption
    unfold evalReach at hrr; rw [if_neg hsrc] at hrr
    obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hrr
    obtain ⟨k, r, hk1, hrk, hkr⟩ :=
      (exists_trail_iff_reachable (db et) (db tt) near far eid tk hIdNear src key).mpr hkey
    have hle : k ≤ (db et).length := by
      refine Nat.le_of_not_lt fun hgt => ?_
      have hav : availEdges (db et) eid [] = (db et).length := by
        unfold availEdges; rw [List.filter_eq_self.mpr (fun _ _ => by simp)]
      rw [recTrailStep_gt_avail (db et) (db tt) near far eid tk k src [] (by omega)] at hrk
      cases hrk
    refine ⟨r, ?_, fun c hc => by subst hkr; exact (reachRow_taggedKey tk r c hc).symm⟩
    unfold evalRecTrail; rw [if_neg hsrc]
    simp only [List.mem_flatMap, List.mem_range'_1]
    refine ⟨k, ⟨hk1, by omega⟩, ?_⟩
    cases k with
    | zero => omega
    | succ k' => exact hrk

/-! ## `MapColsSpec` relations for the four replacement modes -/

/-- Level relation for `recKeyOnly`: same length, identical except at `pos` where
rows agree on `"t." ++ k` for `k ∈ tk`. -/
private theorem forall2_imp {γ : Type} {P Q : γ → γ → Prop} (h : ∀ a b, P a b → Q a b) :
    ∀ {xs ys : List γ}, Forall2 P xs ys → Forall2 Q xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hab hrest => .cons (h _ _ hab) (forall2_imp h hrest)

/-- Lift a `MapColsSpec` with `stop = none` (whose relation ignores `d`) into a
`MapColsSpec` with `stop = some lvl` that also holds reflexively at `d = lvl` on
any stack of length `lvl` (needed for `evalItem_mapCols` on `.derived` items). -/
def LiftRel (lvl : Nat) (R : Nat → Stack α → Stack α → Prop) (d : Nat) (S₁ S₂ : Stack α) : Prop :=
  if d = lvl then S₁ = S₂ ∧ S₁.length = lvl else d > lvl ∧ R 0 S₁ S₂

theorem liftSpec {db : Tables α} (lvl : Nat) {pred : Nat → Nat → String → Bool}
    {f : Nat → Nat → String → Expr} {R : Nat → Stack α → Stack α → Prop}
    (spec : MapColsSpec db none pred f R)
    (hR_indep : ∀ d₁ d₂ S₁ S₂, R d₁ S₁ S₂ ↔ R d₂ S₁ S₂)
    (hf_other : ∀ l p c, l ≠ lvl → f l p c = .col l p c)
    (hf_lvl_col : ∀ p c, ∃ p' c', f lvl p c = .col lvl p' c') :
    MapColsSpec db (some lvl) pred f (LiftRel lvl R) where
  push d S₁ S₂ lv h hne := by
    have hd : d ≠ lvl := fun heq => hne (by simp [heq])
    simp only [LiftRel, hd, ↓reduceIte] at h
    have hnd : nextDepth (some lvl) d = d + 1 := rfl
    rw [hnd]
    simp only [LiftRel, show d + 1 ≠ lvl by omega, ↓reduceIte]
    exact ⟨by omega, (hR_indep (nextDepth none 0) 0 _ _).mp (spec.push 0 S₁ S₂ lv h.2 (by simp))⟩
  onStop d S₁ S₂ h hst := by
    have hd : d = lvl := (by simpa using hst : lvl = d).symm
    subst hd
    simp only [LiftRel, ↓reduceIte] at h
    exact h.1
  onCol d S₁ S₂ g1 g2 l p c h hg hpred := by
    by_cases hd : d = lvl
    · subst hd
      simp only [LiftRel, ↓reduceIte] at h
      obtain ⟨rfl, hlen⟩ := h
      by_cases hl : l = d
      · subst hl
        obtain ⟨p', c', hf⟩ := hf_lvl_col p c
        rw [hf]
        have hnone : S₁[l]? = none := List.getElem?_eq_none (by omega)
        simp [evalExpr, lookupCol, hnone]
      · rw [hf_other l p c hl]; rfl
    · simp only [LiftRel, hd, ↓reduceIte] at h
      exact spec.onCol 0 S₁ S₂ g1 g2 l p c h.2
        (forall2_imp (fun _ _ hr => by simp only [LiftRel, hd, ↓reduceIte] at hr; exact hr.2) hg) hpred

/-- Level relation for `recKeyOnly`: same length, identical except at `pos` where
rows agree on `"t." ++ k` for `k ∈ tk`. -/
def RecKeyOnlyRel (lvl pos : Nat) (tk : List String) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
    lv₁.length = lv₂.length ∧
    (∀ p, p ≠ pos → lv₁[p]? = lv₂[p]?) ∧
    (∀ r₁ r₂, lv₁[pos]? = some r₁ → lv₂[pos]? = some r₂ →
      ∀ c ∈ tk, r₁ ("t." ++ c) = r₂ ("t." ++ c))

theorem recKeyOnly_spec (db : Tables α) (lvl pos : Nat) (tk : List String) :
    MapColsSpec db none (posColPred lvl pos (isTargetKeyCol tk))
      (fun l p c => .col l p c) (RecKeyOnlyRel lvl pos tk) where
  push _ S₁ S₂ lv h _ := by
    obtain ⟨hlen, hlt, hother, hlv⟩ := h
    refine ⟨by simp [hlen], by simp; omega, ?_, ?_⟩
    · intro l hl
      by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hother l hl
      · by_cases hlt2 : l < S₁.length + 1
        · have heq : l = S₁.length := by omega
          subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · intro lv₁ lv₂ h1 h2
      rw [List.getElem?_append_left hlt] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact hlv lv₁ lv₂ h1 h2
  onStop _ _ _ _ h := by cases h
  onCol _ S₁ S₂ _ _ l p c h _ hpred := by
    obtain ⟨hlen, hlt, hother, hlv⟩ := h
    simp only [evalExpr, lookupCol]
    by_cases hl : l = lvl
    · subst hl
      cases h1 : S₁[l]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
      | some lv₁ =>
        cases h2 : S₂[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          obtain ⟨_, hpo, hpos⟩ := hlv lv₁ lv₂ h1 h2
          by_cases hp : p = pos
          · subst hp
            simp only [posColPred, beq_self_eq_true, Bool.and_self, ↓reduceIte,
              isTargetKeyCol, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hpred
            obtain ⟨k, hk, rfl⟩ := hpred
            cases hr1 : lv₁[p]? with
            | none =>
              have hlen_lv := (hlv lv₁ lv₂ h1 h2).1
              have hnone : lv₂[p]? = none := List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp hr1; omega)
              simp [h1, h2, hr1, hnone]
            | some r₁ =>
              cases hr2 : lv₂[p]? with
              | none =>
                have hlen_lv := (hlv lv₁ lv₂ h1 h2).1
                have := List.getElem?_eq_none_iff.mp hr2
                have := (List.getElem?_eq_some_iff.mp hr1).1
                omega
              | some r₂ =>
                simp only [h1, h2, hr1, hr2]
                exact (hpos r₁ r₂ hr1 hr2 k hk).symm
          · simp only [h1, h2, hpo p hp]
    · rw [hother l hl]

/-- Level relation for `recWithTable`: `lv₂` replaces `lv₁[pos] = tagTargetRow tr`
with `[rr, tr]` at positions `pos` and `pos + 1`. -/
def RecWithTableRel (lvl pos : Nat) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
    (∀ p, p < pos → lv₁[p]? = lv₂[p]?) ∧
    (∀ p, p > pos → lv₁[p]? = lv₂[p + 1]?) ∧
    (∀ r₁ tr, lv₁[pos]? = some r₁ → lv₂[pos + 1]? = some tr →
      r₁ = tagTargetRow tr) ∧
    (lv₁[pos]?.isSome ↔ lv₂[pos + 1]?.isSome)

theorem recWithTable_spec (db : Tables α) (lvl pos : Nat) :
    MapColsSpec db none (posColPred lvl pos isTargetCol)
      (remapRecTrailWithTable lvl pos) (RecWithTableRel lvl pos) where
  push _ S₁ S₂ lv h _ := by
    obtain ⟨hlen, hlt, hother, hlv⟩ := h
    refine ⟨by simp [hlen], by simp; omega, ?_, ?_⟩
    · intro l hl
      by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hother l hl
      · by_cases hlt2 : l < S₁.length + 1
        · have heq : l = S₁.length := by omega
          subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · intro lv₁ lv₂ h1 h2
      rw [List.getElem?_append_left hlt] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact hlv lv₁ lv₂ h1 h2
  onStop _ _ _ _ h := by cases h
  onCol _ S₁ S₂ _ _ l p c h _ hpred := by
    obtain ⟨hlen, hlt, hother, hlv⟩ := h
    simp only [remapRecTrailWithTable]
    by_cases hl : l = lvl
    · subst hl
      simp only [beq_self_eq_true, ↓reduceIte]
      cases h1 : S₁[l]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
      | some lv₁ =>
        cases h2 : S₂[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          obtain ⟨hltp, hgtp, htag, hisSome⟩ := hlv lv₁ lv₂ h1 h2
          by_cases hp : p = pos
          · subst hp
            simp only [posColPred, beq_self_eq_true, Bool.and_self, ↓reduceIte,
              isTargetCol, Option.isSome_iff_exists] at hpred
            obtain ⟨rest, hstrip⟩ := hpred
            simp only [beq_self_eq_true, ↓reduceIte, hstrip, evalExpr, lookupCol, h1, h2]
            cases hr1 : lv₁[p]? with
            | none =>
              cases hr2 : lv₂[p + 1]? with
              | none => rfl
              | some _ => exfalso; have := hisSome.mpr (by simp [hr2]); simp [hr1] at this
            | some r₁ =>
              cases hr2 : lv₂[p + 1]? with
              | none => exfalso; have := hisSome.mp (by simp [hr1]); simp [hr2] at this
              | some tr =>
                have heq := htag r₁ tr hr1 hr2
                subst heq
                exact (tagTargetRow_strip hstrip).symm
          · simp only [beq_iff_eq, hp, ↓reduceIte]
            by_cases hgt : p > pos
            · simp only [hgt, ↓reduceIte, evalExpr, lookupCol, h1, h2, (hgtp p hgt).symm]
            · have hlt' : p < pos := by omega
              simp only [hgt, ↓reduceIte, evalExpr, lookupCol, h1, h2, (hltp p hlt').symm]
    · simp only [beq_iff_eq, hl, ↓reduceIte, evalExpr, lookupCol, (hother l hl).symm]

/-- Level relation for `magicKeyOnly`: `lv₂` replaces `lv₁[pos]` (a `magicRecTrail` row)
with `[seedRow, reachRow]` at `pos` and `pos + 1`. -/
def MagicKeyOnlyRel (lvl pos : Nat) (tk : List String) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
    (∀ p, p < pos → lv₁[p]? = lv₂[p]?) ∧
    (∀ p, p > pos → lv₁[p]? = lv₂[p + 1]?) ∧
    (∀ r₁ rs rr, lv₁[pos]? = some r₁ → lv₂[pos]? = some rs → lv₂[pos + 1]? = some rr →
      (∀ i < tk.length, r₁ ("__mk" ++ toString i) = rs ("__mk" ++ toString i)) ∧
      (∀ c ∈ tk, r₁ ("t." ++ c) = rr ("t." ++ c))) ∧
    (lv₁[pos]?.isSome ↔ lv₂[pos]?.isSome) ∧
    (lv₁[pos]?.isSome ↔ lv₂[pos + 1]?.isSome)

theorem magicKeyOnly_spec (db : Tables α) (lvl pos : Nat) (tk : List String) :
    MapColsSpec db none
      (posColPred lvl pos (fun c => isMagicKeyCol tk.length c || isTargetKeyCol tk c))
      (remapMagicKeyOnly lvl pos tk.length) (MagicKeyOnlyRel lvl pos tk) where
  push _ S₁ S₂ lv h _ := by
    obtain ⟨hlen, hlt, hother, hlv⟩ := h
    refine ⟨by simp [hlen], by simp; omega, ?_, ?_⟩
    · intro l hl
      by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hother l hl
      · by_cases hlt2 : l < S₁.length + 1
        · have heq : l = S₁.length := by omega
          subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · intro lv₁ lv₂ h1 h2
      rw [List.getElem?_append_left hlt] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact hlv lv₁ lv₂ h1 h2
  onStop _ _ _ _ h := by cases h
  onCol _ S₁ S₂ _ _ l p c h _ hpred := by
    obtain ⟨hlen, hlt, hother, hlv⟩ := h
    simp only [remapMagicKeyOnly]
    by_cases hl : l = lvl
    · subst hl
      simp only [beq_self_eq_true, ↓reduceIte]
      cases h1 : S₁[l]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
      | some lv₁ =>
        cases h2 : S₂[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          obtain ⟨hltp, hgtp, hmk, his1, his2⟩ := hlv lv₁ lv₂ h1 h2
          by_cases hp : p = pos
          · subst hp
            simp only [posColPred, beq_self_eq_true, Bool.and_self, ↓reduceIte,
              Bool.or_eq_true] at hpred
            simp only [beq_self_eq_true, ↓reduceIte]
            cases hismk : isMagicKeyCol tk.length c with
            | true =>
              simp only [↓reduceIte, evalExpr, lookupCol, h1, h2]
              obtain ⟨i, hi, hci⟩ := List.any_eq_true.mp hismk
              simp only [List.mem_range, beq_iff_eq] at hi hci
              subst hci
              cases hr1 : lv₁[p]? with
              | none =>
                cases hrs : lv₂[p]? with
                | none => rfl
                | some _ => exfalso; have := his1.mpr (by simp [hrs]); simp [hr1] at this
              | some r₁ =>
                cases hrs : lv₂[p]? with
                | none => exfalso; have := his1.mp (by simp [hr1]); simp [hrs] at this
                | some rs =>
                  cases hrr : lv₂[p + 1]? with
                  | none => exfalso; have := his2.mp (by simp [hr1]); simp [hrr] at this
                  | some rr => exact ((hmk r₁ rs rr hr1 hrs hrr).1 i hi).symm
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol, h1, h2]
              have htk : isTargetKeyCol tk c = true := by
                rcases hpred with hm | ht
                · rw [hm] at hismk; cases hismk
                · exact ht
              simp only [isTargetKeyCol, List.contains_eq_mem, decide_eq_true_eq,
                List.mem_map] at htk
              obtain ⟨k, hk, rfl⟩ := htk
              cases hr1 : lv₁[p]? with
              | none =>
                cases hrr : lv₂[p + 1]? with
                | none => rfl
                | some _ => exfalso; have := his2.mpr (by simp [hrr]); simp [hr1] at this
              | some r₁ =>
                cases hrs : lv₂[p]? with
                | none => exfalso; have := his1.mp (by simp [hr1]); simp [hrs] at this
                | some rs =>
                  cases hrr : lv₂[p + 1]? with
                  | none => exfalso; have := his2.mp (by simp [hr1]); simp [hrr] at this
                  | some rr => exact ((hmk r₁ rs rr hr1 hrs hrr).2 k hk).symm
          · simp only [beq_iff_eq, hp, ↓reduceIte]
            by_cases hgt : p > pos
            · simp only [hgt, ↓reduceIte, evalExpr, lookupCol, h1, h2, (hgtp p hgt).symm]
            · have hlt' : p < pos := by omega
              simp only [hgt, ↓reduceIte, evalExpr, lookupCol, h1, h2, (hltp p hlt').symm]
    · simp only [beq_iff_eq, hl, ↓reduceIte, evalExpr, lookupCol, (hother l hl).symm]

/-- Level relation for `magicWithTable`: `lv₂` replaces `lv₁[pos]` with
`[seedRow, reachRow, tr]` at `pos`, `pos + 1`, `pos + 2`. -/
def MagicWithTableRel (lvl pos : Nat) (tk : List String) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  ∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
    (∀ p, p < pos → lv₁[p]? = lv₂[p]?) ∧
    (∀ p, p > pos → lv₁[p]? = lv₂[p + 2]?) ∧
    (∀ r₁ rs tr, lv₁[pos]? = some r₁ → lv₂[pos]? = some rs → lv₂[pos + 2]? = some tr →
      (∀ i < tk.length, r₁ ("__mk" ++ toString i) = rs ("__mk" ++ toString i)) ∧
      (∀ c rest, stripTargetPrefix c = some rest → r₁ c = tr rest)) ∧
    (lv₁[pos]?.isSome ↔ lv₂[pos]?.isSome) ∧
    (lv₁[pos]?.isSome ↔ lv₂[pos + 2]?.isSome)

theorem magicWithTable_spec (db : Tables α) (lvl pos : Nat) (tk : List String) :
    MapColsSpec db none
      (posColPred lvl pos (fun c => isMagicKeyCol tk.length c || isTargetCol c))
      (remapMagicWithTable lvl pos tk.length) (MagicWithTableRel lvl pos tk) where
  push _ S₁ S₂ lv h _ := by
    obtain ⟨hlen, hlt, hother, hlv⟩ := h
    refine ⟨by simp [hlen], by simp; omega, ?_, ?_⟩
    · intro l hl
      by_cases hlt1 : l < S₁.length
      · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
        exact hother l hl
      · by_cases hlt2 : l < S₁.length + 1
        · have heq : l = S₁.length := by omega
          subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · intro lv₁ lv₂ h1 h2
      rw [List.getElem?_append_left hlt] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact hlv lv₁ lv₂ h1 h2
  onStop _ _ _ _ h := by cases h
  onCol _ S₁ S₂ _ _ l p c h _ hpred := by
    obtain ⟨hlen, hlt, hother, hlv⟩ := h
    simp only [remapMagicWithTable]
    by_cases hl : l = lvl
    · subst hl
      simp only [beq_self_eq_true, ↓reduceIte]
      cases h1 : S₁[l]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr hlt)
      | some lv₁ =>
        cases h2 : S₂[l]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          obtain ⟨hltp, hgtp, hmk, his1, his2⟩ := hlv lv₁ lv₂ h1 h2
          by_cases hp : p = pos
          · subst hp
            simp only [posColPred, beq_self_eq_true, Bool.and_self, ↓reduceIte,
              Bool.or_eq_true] at hpred
            simp only [beq_self_eq_true, ↓reduceIte]
            cases hismk : isMagicKeyCol tk.length c with
            | true =>
              simp only [↓reduceIte, evalExpr, lookupCol, h1, h2]
              obtain ⟨i, hi, hci⟩ := List.any_eq_true.mp hismk
              simp only [List.mem_range, beq_iff_eq] at hi hci
              subst hci
              cases hr1 : lv₁[p]? with
              | none =>
                cases hrs : lv₂[p]? with
                | none => rfl
                | some _ => exfalso; have := his1.mpr (by simp [hrs]); simp [hr1] at this
              | some r₁ =>
                cases hrs : lv₂[p]? with
                | none => exfalso; have := his1.mp (by simp [hr1]); simp [hrs] at this
                | some rs =>
                  cases htr : lv₂[p + 2]? with
                  | none => exfalso; have := his2.mp (by simp [hr1]); simp [htr] at this
                  | some tr => exact ((hmk r₁ rs tr hr1 hrs htr).1 i hi).symm
            | false =>
              have htc : isTargetCol c = true := by
                rcases hpred with hm | ht
                · rw [hm] at hismk; cases hismk
                · exact ht
              obtain ⟨rest, hstrip⟩ := Option.isSome_iff_exists.mp htc
              simp only [Bool.false_eq_true, ↓reduceIte, hstrip, evalExpr, lookupCol, h1, h2]
              cases hr1 : lv₁[p]? with
              | none =>
                cases htr : lv₂[p + 2]? with
                | none => rfl
                | some _ => exfalso; have := his2.mpr (by simp [htr]); simp [hr1] at this
              | some r₁ =>
                cases hrs : lv₂[p]? with
                | none => exfalso; have := his1.mp (by simp [hr1]); simp [hrs] at this
                | some rs =>
                  cases htr : lv₂[p + 2]? with
                  | none => exfalso; have := his2.mp (by simp [hr1]); simp [htr] at this
                  | some tr => exact ((hmk r₁ rs tr hr1 hrs htr).2 c rest hstrip).symm
          · simp only [beq_iff_eq, hp, ↓reduceIte]
            by_cases hgt : p > pos
            · simp only [hgt, ↓reduceIte, evalExpr, lookupCol, h1, h2, (hgtp p hgt).symm]
            · have hlt' : p < pos := by omega
              simp only [hgt, ↓reduceIte, evalExpr, lookupCol, h1, h2, (hltp p hlt').symm]
    · simp only [beq_iff_eq, hl, ↓reduceIte, evalExpr, lookupCol, (hother l hl).symm]

/-! ## Proof of Part 1: `reachExistsExt_sound` -/

private theorem isEmpty_two_items (db : Tables α) (S : Stack α) (items : List (Expr × String))
    (it1 it2 : Item) (filter : List Expr) :
    (evalSelect db S (.mk false items [.item it1, .item it2] filter none [] 0 (some 1))).isEmpty =
      !((evalItem db S [] it1).any fun r1 =>
          (evalItem db S [r1] it2).any fun r2 =>
            holdsAll db (S ++ [[r1, r2]]) filter) := by
  simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
    List.map_map, List.flatMap_map, List.singleton_append, Function.comp_def]
  have haux : ∀ (xs : List (Level α)),
      (((xs.filter fun lv => holdsAll db (S ++ [lv]) filter).map (fun lv => evalItems db (S ++ [lv]) [lv] items)).take 1).isEmpty =
        !(xs.any fun lv => holdsAll db (S ++ [lv]) filter) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.any_cons]
      cases holdsAll db (S ++ [x]) filter
      · simpa using ih
      · simp
  rw [haux]
  simp only [List.any_flatMap, List.any_map, Function.comp_def]

private theorem isEmpty_single_item (db : Tables α) (S : Stack α) (items : List (Expr × String))
    (it : Item) (filter : List Expr) :
    (evalSelect db S (.mk false items [.item it] filter none [] 0 (some 1))).isEmpty =
      !(evalItem db S [] it).any fun r => holdsAll db (S ++ [[r]]) filter := by
  simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
    List.map_map]
  generalize evalItem db S [] it = rows
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons, Function.comp_apply, List.any_cons]
    cases holdsAll db (S ++ [[r]]) filter
    · simpa using ih
    · simp

/-- `evalSelect_reachExistsSub1_isEmpty`: `reachExistsSub1` has a witness iff the
depth-1 `recTrail` subquery does. -/
private theorem evalSelect_reachExistsSub1_isEmpty {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) (et : String) (near far eid : List String) (tt : String) (tk _tc : List String)
    (sk : List Expr) (sc : List (String × Expr)) (filter : List Expr) {q' : Select}
    (h : reachExistsSub1 m S.length et near far eid tt tk sk filter = some q') :
    (evalSelect db S q').isEmpty =
      !(evalRecTrail (db et) (db tt) near far eid tk 1
          (evalValues db (S ++ [[]]) [] sk) (evalNamedExprs db (S ++ [[]]) [] sc) []).any
        (fun r => holdsAll db (S ++ [[r]]) filter) := by
  unfold reachExistsSub1 at h
  split at h
  · rename_i hEdge
    split at h
    · rename_i hKeyOnly
      cases h
      rw [isEmpty_single_item]
      congr 1
      simp only [evalItem]
      have hiff := recTrail_iff_reach_keyOnly hv near far tt tk hEdge
        (evalValues db (S ++ [[]]) [] sk) (evalNamedExprs db (S ++ [[]]) [] sc)
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨rr, hrr, hhold⟩
        obtain ⟨r, hr, hagree⟩ := hiff.2 rr hrr
        refine ⟨r, hr, ?_⟩
        have hrel : RecKeyOnlyRel S.length 0 tk (S.length + 1) (S ++ [[r]]) (S ++ [[rr]]) := by
          refine ⟨by simp, by simp, fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
          · by_cases hlt : l < S.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1; subst h2
            refine ⟨rfl, fun p hp => by cases p with | zero => exact absurd rfl hp | succ _ => rfl,
              fun r₁ r₂ hr1 hr2 => by
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hr1 hr2
                subst hr1; subst hr2; exact hagree⟩
        have heq := evalValues_mapCols (recKeyOnly_spec db S.length 0 tk) hrel .nil filter hKeyOnly
        rw [exprsMapCols_id] at heq
        rw [holdsAll_eq_evalValues, ← heq, ← holdsAll_eq_evalValues]
        exact hhold
      · rintro ⟨r, hr, hhold⟩
        obtain ⟨rr, hrr, hagree⟩ := hiff.1 r hr
        refine ⟨rr, hrr, ?_⟩
        have hrel : RecKeyOnlyRel S.length 0 tk (S.length + 1) (S ++ [[r]]) (S ++ [[rr]]) := by
          refine ⟨by simp, by simp, fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
          · by_cases hlt : l < S.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1; subst h2
            refine ⟨rfl, fun p hp => by cases p with | zero => exact absurd rfl hp | succ _ => rfl,
              fun r₁ r₂ hr1 hr2 => by
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hr1 hr2
                subst hr1; subst hr2; exact hagree⟩
        have heq := evalValues_mapCols (recKeyOnly_spec db S.length 0 tk) hrel .nil filter hKeyOnly
        rw [exprsMapCols_id] at heq
        rw [holdsAll_eq_evalValues, heq, ← holdsAll_eq_evalValues]
        exact hhold
    · split at h
      · rename_i hCond
        simp only [Bool.and_eq_true] at hCond
        obtain ⟨hNode, hFilter⟩ := hCond
        cases h
        rw [isEmpty_two_items]
        congr 1
        simp only [evalItem]
        have hiff := recTrail_iff_reach_join hv near far hEdge hNode
          (evalValues db (S ++ [[]]) [] sk) (evalNamedExprs db (S ++ [[]]) [] sc)
        have hrel_of : ∀ (rr tr : Row α),
            RecWithTableRel S.length 0 (S.length + 1) (S ++ [[tagTargetRow tr]]) (S ++ [[rr, tr]]) := by
          intro rr tr
          refine ⟨by simp, by simp, fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
          · by_cases hlt : l < S.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at h1 h2
            subst h1; subst h2
            refine ⟨fun p hp => by omega, fun p hp => by
              cases p with | zero => omega | succ p' => rfl,
              fun r₁ tr' hr1 hr2 => by
                simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hr1 hr2
                subst hr1; subst hr2; rfl,
              by simp⟩
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, holdsAll_append, Bool.and_eq_true]
        constructor
        · rintro ⟨rr, hrr, tr, htr, hkeq, hhold⟩
          rw [holdsAll_reachTargetKeyEqs db S [rr, tr] 0 1 rr tr rfl rfl tk] at hkeq
          have hr := hiff.2 rr hrr tr htr hkeq
          refine ⟨tagTargetRow tr, hr, ?_⟩
          have heq := evalValues_mapCols (recWithTable_spec db S.length 0) (hrel_of rr tr) .nil filter hFilter
          rw [holdsAll_eq_evalValues, ← heq, ← holdsAll_eq_evalValues]
          exact hhold
        · rintro ⟨r, hr, hhold⟩
          obtain ⟨rr, hrr, tr, htr, rfl, hkeq⟩ := hiff.1 r hr
          refine ⟨rr, hrr, tr, htr, ?_, ?_⟩
          · rw [holdsAll_reachTargetKeyEqs db S [rr, tr] 0 1 rr tr rfl rfl tk]
            exact hkeq
          · have heq := evalValues_mapCols (recWithTable_spec db S.length 0) (hrel_of rr tr) .nil filter hFilter
            rw [holdsAll_eq_evalValues, heq, ← holdsAll_eq_evalValues]
            exact hhold
      · cases h
  · cases h

/-- Check: `evalNamedExprs` lookup matches `sc.find?`. -/
private theorem lookupCell_evalNamedExprs (db : Tables α) (S : Stack α) :
    ∀ (sc : List (String × Expr)) (c : String) (e : Expr),
      sc.find? (fun p => p.1 == c) = some (c, e) →
      lookupCell (evalNamedExprs db S [] sc) c = evalExpr db S [] e
  | [], _, _, h => by cases h
  | (n, e') :: rest, c, e, h => by
    simp only [List.find?_cons] at h
    cases hnc : (n == c) with
    | true =>
      simp only [hnc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [lookupCell, evalNamedExprs]
    | false =>
      simp only [hnc, Bool.false_eq_true, ↓reduceIte] at h
      simp only [lookupCell, evalNamedExprs, List.find?_cons, hnc, Bool.false_eq_true, ↓reduceIte]
      exact lookupCell_evalNamedExprs db S rest c e h

private theorem find?_fst_eq {sc : List (String × Expr)} {c : String} {p : String × Expr}
    (h : sc.find? (fun pair => pair.1 == c) = some p) : p.1 = c := by
  have := List.find?_some h
  simpa using this

mutual
private theorem evalExpr_substSrcExpr (db : Tables α) (S : Stack α) (sc : List (String × Expr)) :
    ∀ (e e' : Expr), substSrcExpr S.length sc e = some e' →
      evalExpr db (S ++ [[lookupCell (evalNamedExprs db (S ++ [[]]) [] sc)]]) [] e =
        evalExpr db (S ++ [[]]) [] e'
  | .col l p c, e', h => by
    simp only [substSrcExpr] at h
    by_cases hl : l = S.length
    · subst hl
      by_cases hp : p = 0
      · subst hp
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
        cases hfind : sc.find? (fun pair => pair.1 == c) with
        | none => simp [hfind] at h
        | some pair =>
          rcases pair with ⟨n, e0⟩
          simp only [hfind, Option.map_some', Option.some.injEq] at h
          subst h
          have hn : n = c := find?_fst_eq hfind
          subst hn
          simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl S.length),
            Nat.sub_self, List.getElem?_cons_zero]
          exact lookupCell_evalNamedExprs db (S ++ [[]]) sc n e0 hfind
      · simp [hp] at h
    · simp [hl] at h
      subst h
      simp only [evalExpr, lookupCol]
      by_cases hlt : l < S.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  | .lit v, e', h => by simp only [substSrcExpr, Option.some.injEq] at h; subst h; rfl
  | .cmp op a b, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [evalExpr, evalExpr_substSrcExpr db S sc a a' ha, evalExpr_substSrcExpr db S sc b b' hb]
  | .arith op a b, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [evalExpr, evalExpr_substSrcExpr db S sc a a' ha, evalExpr_substSrcExpr db S sc b b' hb]
  | .and a b, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [evalExpr, evalExpr_substSrcExpr db S sc a a' ha, evalExpr_substSrcExpr db S sc b b' hb]
  | .or a b, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [evalExpr, evalExpr_substSrcExpr db S sc a a' ha, evalExpr_substSrcExpr db S sc b b' hb]
  | .not a, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [evalExpr, evalExpr_substSrcExpr db S sc a a' ha]
  | .isNull a, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [evalExpr, evalExpr_substSrcExpr db S sc a a' ha]
  | .isNotNull a, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [evalExpr, evalExpr_substSrcExpr db S sc a a' ha]
  | .size a, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [evalExpr, evalExpr_substSrcExpr db S sc a a' ha]
  | .abs a, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨a', ha, rfl⟩ := h
    simp only [evalExpr, evalExpr_substSrcExpr db S sc a a' ha]
  | .strPred op a b, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [evalExpr, evalExpr_substSrcExpr db S sc a a' ha, evalExpr_substSrcExpr db S sc b b' hb]
  | .fn name xs, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨xs', hxs, rfl⟩ := h
    simp only [evalExpr, evalValues_substSrcExprs db S sc xs xs' hxs]
  | .array xs, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨xs', hxs, rfl⟩ := h
    simp only [evalExpr, evalValues_substSrcExprs db S sc xs xs' hxs]
  | .caseWhen arms d, e', h => by
    simp only [substSrcExpr, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨arms', harms, d', hd, rfl⟩ := h
    simp only [evalExpr, evalArms_substSrcArms db S sc arms arms' harms,
      evalExpr_substSrcExpr db S sc d d' hd]
  | .countStar, _, h | .agg _ _, _, h | .exists _, _, h | .sub _, _, h => by cases h

private theorem evalValues_substSrcExprs (db : Tables α) (S : Stack α) (sc : List (String × Expr)) :
    ∀ (xs xs' : List Expr), substSrcExprs S.length sc xs = some xs' →
      evalValues db (S ++ [[lookupCell (evalNamedExprs db (S ++ [[]]) [] sc)]]) [] xs =
        evalValues db (S ++ [[]]) [] xs'
  | [], xs', h => by cases h; rfl
  | x :: rest, xs', h => by
    simp only [substSrcExprs, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨x', hx', rest', hrest', rfl⟩ := h
    simp only [evalValues, evalExpr_substSrcExpr db S sc x x' hx',
      evalValues_substSrcExprs db S sc rest rest' hrest']

private theorem evalArms_substSrcArms (db : Tables α) (S : Stack α) (sc : List (String × Expr)) :
    ∀ (arms arms' : List (Expr × Expr)), substSrcArms S.length sc arms = some arms' →
      evalArms db (S ++ [[lookupCell (evalNamedExprs db (S ++ [[]]) [] sc)]]) [] arms =
        evalArms db (S ++ [[]]) [] arms'
  | [], arms', h => by cases h; rfl
  | (c, v) :: rest, arms', h => by
    simp only [substSrcArms, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨c', hc', v', hv', rest', hrest', rfl⟩ := h
    simp only [evalArms, evalExpr_substSrcExpr db S sc c c' hc',
      evalExpr_substSrcExpr db S sc v v' hv',
      evalArms_substSrcArms db S sc rest rest' hrest']
end

private theorem holdsAll_substSrcExprs (db : Tables α) (S : Stack α) (sc : List (String × Expr)) :
    ∀ (fs fs' : List Expr), substSrcExprs S.length sc fs = some fs' →
      holdsAll db (S ++ [[lookupCell (evalNamedExprs db (S ++ [[]]) [] sc)]]) fs =
        holdsAll db (S ++ [[]]) fs'
  | [], fs', h => by cases h; rfl
  | f :: rest, fs', h => by
    simp only [substSrcExprs, bind, Option.bind_eq_some, pure, Option.some.injEq] at h
    obtain ⟨f', hf', rest', hrest', rfl⟩ := h
    simp only [holdsAll, evalExpr_substSrcExpr db S sc f f' hf',
      holdsAll_substSrcExprs db S sc rest rest' hrest']

private theorem holdsAll_isNotNull (db : Tables α) (S : Stack α) :
    ∀ sk : List Expr,
      holdsAll db S (sk.map .isNotNull) = !((evalValues db S [] sk).any Option.isNone)
  | [] => rfl
  | e :: es => by
    simp only [List.map_cons, holdsAll, evalExpr, evalValues, List.any_cons, isTrue_ofBool,
      holdsAll_isNotNull db S es]
    cases evalExpr db S [] e <;> simp

private theorem isEmpty_empty_froms (db : Tables α) (S : Stack α) (items : List (Expr × String))
    (cond : List Expr) :
    (evalSelect db S (.mk false items [] cond none [] 0 (some 1))).isEmpty =
      !holdsAll db (S ++ [[]]) cond := by
  simp only [evalSelect, evalFroms, orderRows_nil, window, List.drop_zero,
    Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil]
  cases h : holdsAll db (S ++ [[]]) cond <;> simp

private theorem evalRecTrail_zero_any (edges targets : List (Row α))
    (near far eid tk : List String) (src : List (Option α)) (srcRow : OutRow α)
    (P : Row α → Bool) :
    (evalRecTrail edges targets near far eid tk 0 src srcRow []).any P =
      ((!(src.any Option.isNone || src.isEmpty) && P (lookupCell srcRow)) ||
       (evalRecTrail edges targets near far eid tk 1 src srcRow []).any P) := by
  unfold evalRecTrail
  split
  · rename_i hsrc; simp [hsrc]
  · rename_i hsrc
    simp only [hsrc, Bool.not_false, Bool.true_and]
    have hrange : List.range' 0 (edges.length + 1 - 0) =
        0 :: List.range' 1 (edges.length + 1 - 1) := by
      have : edges.length + 1 - 0 = (edges.length + 1 - 1) + 1 := by omega
      rw [this, List.range'_succ]
    rw [hrange, List.flatMap_cons, List.any_append]
    simp

private theorem evalExpr_reachExistsExtExpr {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) :
    ∀ e : Expr, evalExpr db S [] (reachExistsExtExpr m S.length e) = evalExpr db S [] e
  | .exists q => by
    unfold reachExistsExtExpr
    split
    · rename_i d items et near far eid tt tk tc minD sk sc prior kf filter ord off lim
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.isEmpty_iff] at hcond
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hlim⟩ := hcond
        have hsimp : ∀ md,
            (evalSelect db S (.mk d items [.item (.recTrail et near far eid tt tk tc md sk sc [] [])]
              filter none ord 0 lim)).isEmpty =
            !(evalRecTrail (db et) (db tt) near far eid tk md
                (evalValues db (S ++ [[]]) [] sk) (evalNamedExprs db (S ++ [[]]) [] sc) []).any
              (fun r => holdsAll db (S ++ [[r]]) filter) := by
          intro md
          rw [← evalSelect_isEmpty_simplifyExistsSub db S]
          have hs : simplifyExistsSub
              (.mk d items [.item (.recTrail et near far eid tt tk tc md sk sc [] [])]
                filter none ord 0 lim) =
              .mk false items [.item (.recTrail et near far eid tt tk tc md sk sc [] [])]
                filter none [] 0 (some 1) := by
            cases lim with
            | none => rfl
            | some n => cases n with
              | zero => exact absurd rfl hlim
              | succ _ => rfl
          rw [hs, isEmpty_single_item]
          simp [evalItem, evalValueLists, evalKeyFilters, evalRecTrailKeyFiltered]
        split
        · rename_i hmd1
          simp only [beq_iff_eq] at hmd1; subst hmd1
          cases hsub : reachExistsSub1 m S.length et near far eid tt tk sk filter with
          | none => rfl
          | some q' =>
            simp only [evalExpr, evalSelect_reachExistsSub1_isEmpty hv S et near far eid tt tk tc sk sc filter hsub,
              hsimp 1]
        · split
          · rename_i hmd0
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hmd0
            obtain ⟨rfl, hsk⟩ := hmd0
            cases hsub : reachExistsSub1 m S.length et near far eid tt tk sk filter with
            | none => rfl
            | some q1 =>
              cases hf0 : substSrcExprs S.length sc filter with
              | none => rfl
              | some f0 =>
                simp only [evalExpr, isEmpty_empty_froms,
                  evalSelect_reachExistsSub1_isEmpty hv S et near far eid tt tk tc sk sc filter hsub,
                  hsimp 0, Bool.not_not, holdsAll_append, holdsAll_isNotNull,
                  ← holdsAll_substSrcExprs db S sc filter f0 hf0, evalRecTrail_zero_any]
                have hskne : (evalValues db (S ++ [[]]) [] sk).isEmpty = false := by
                  cases sk with
                  | nil => exact absurd rfl hsk
                  | cons _ _ => rfl
                simp only [hskne, Bool.or_false]
                cases !((evalValues db (S ++ [[]]) [] sk).any Option.isNone) &&
                    holdsAll db (S ++ [[lookupCell (evalNamedExprs db (S ++ [[]]) [] sc)]]) filter <;>
                  cases (evalRecTrail (db et) (db tt) near far eid tk 1
                    (evalValues db (S ++ [[]]) [] sk) (evalNamedExprs db (S ++ [[]]) [] sc) []).any
                    (fun r => holdsAll db (S ++ [[r]]) filter) <;>
                  simp [orCell, or3, truthOf, Scalar.truth_ofBool, boolCell]
          · rfl
      · rfl
    · rfl
  | .and a b => by
    simp only [reachExistsExtExpr, evalExpr, evalExpr_reachExistsExtExpr hv S a,
      evalExpr_reachExistsExtExpr hv S b]
  | .or a b => by
    simp only [reachExistsExtExpr, evalExpr, evalExpr_reachExistsExtExpr hv S a,
      evalExpr_reachExistsExtExpr hv S b]
  | .not a => by
    simp only [reachExistsExtExpr, evalExpr, evalExpr_reachExistsExtExpr hv S a]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .isNull _ | .isNotNull _
  | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _ | .fn _ _ | .countStar
  | .agg _ _ | .sub _ | .array _ => rfl

private theorem holdsAll_reachExistsExt {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) : ∀ fs : List Expr,
      holdsAll db S (fs.map (reachExistsExtExpr m S.length)) = holdsAll db S fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll, evalExpr_reachExistsExtExpr hv, holdsAll_reachExistsExt hv S rest]

theorem evalSelect_reachExistsExtSelect {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) : ∀ q : Select,
      evalSelect db S (reachExistsExtSelect m S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [reachExistsExtSelect]
    unfold evalSelect
    have hfilt : (evalFroms db S froms [[]]).filter
          (fun lv => holdsAll db (S ++ [lv]) (filter.map (reachExistsExtExpr m (S.length + 1)))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv _
      have hlen : S.length + 1 = (S ++ [lv]).length := by simp
      rw [hlen]
      exact holdsAll_reachExistsExt hv (S ++ [lv]) filter
    rw [hfilt]
  | .unionAll _ _ _ => rfl

/-- **`reachExistsExt_sound`**: filtered `*1..` and `*0..` recursive `EXISTS`
reachability preserves `evalQuery db` on every `ValidDb m db`. -/
theorem reachExistsExt_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Query) :
    evalQuery db (reachExistsExt m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => evalSelect_reachExistsExtSelect hv S q) [] q

/-! ## Proof of Part 2 & 3: Shared set-equivalence for `applyTrailReplacement` -/

private theorem evalFroms_append_eq (db : Tables α) (S : Stack α) :
    ∀ (f1 f2 : List From) (acc : List (Level α)),
      evalFroms db S (f1 ++ f2) acc = evalFroms db S f2 (evalFroms db S f1 acc)
  | [], _, _ => rfl
  | .item _ :: rest, f2, _ => evalFroms_append_eq db S rest f2 _
  | .leftJoin _ _ :: rest, f2, _ => evalFroms_append_eq db S rest f2 _

private theorem evalFroms_allPlain_length (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)) (n : Nat),
      allPlainItems fs = true →
      (∀ lv ∈ acc, lv.length = n) →
      ∀ lv ∈ evalFroms db S fs acc, lv.length = n + fs.length
  | [], acc, n, _, hacc, lv, hlv => by simpa using hacc lv hlv
  | .item i :: rest, acc, n, hplain, hacc, lv, hlv => by
    simp only [evalFroms] at hlv
    have hstep := evalFroms_allPlain_length db S rest _ (n + 1) hplain (by
      intro lv' hlv'
      simp only [List.mem_flatMap, List.mem_map] at hlv'
      obtain ⟨lv0, hlv0, r, _, rfl⟩ := hlv'
      simp [hacc lv0 hlv0]) lv hlv
    simpa [Nat.add_assoc, Nat.add_comm 1] using hstep
  | .leftJoin _ _ :: _, _, _, hplain, _, _, _ => by simp [allPlainItems] at hplain

private theorem evalFroms_mapCols_equiv {db : Tables α} {S : Stack α}
    {pred : Nat → Nat → String → Bool} {f : Nat → Nat → String → Expr}
    {R : Nat → Stack α → Stack α → Prop}
    (spec : MapColsSpec db (some S.length) pred f R)
    (hR0 : R S.length S S)
    (hstep : ∀ lv₁ lv₂ r, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]) →
      R (S.length + 1) (S ++ [lv₁ ++ [r]]) (S ++ [lv₂ ++ [r]])) :
    ∀ (fs : List From) (acc₁ acc₂ : List (Level α)),
      allPlainItems fs = true →
      fromsAllCols (some S.length) pred S.length fs = true →
      (∀ lv₁ ∈ acc₁, ∃ lv₂ ∈ acc₂, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) →
      (∀ lv₂ ∈ acc₂, ∃ lv₁ ∈ acc₁, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) →
      (∀ lv₁ ∈ evalFroms db S fs acc₁, ∃ lv₂ ∈ evalFroms db S (fromsMapCols (some S.length) f S.length fs) acc₂,
        R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) ∧
      (∀ lv₂ ∈ evalFroms db S (fromsMapCols (some S.length) f S.length fs) acc₂,
        ∃ lv₁ ∈ evalFroms db S fs acc₁, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]))
  | [], acc₁, acc₂, _, _, h12, h21 => ⟨h12, h21⟩
  | .item it :: rest, acc₁, acc₂, hplain, hall, h12, h21 => by
    simp only [allPlainItems] at hplain
    simp only [fromsAllCols, Bool.and_eq_true] at hall
    obtain ⟨hit, hrest⟩ := hall
    simp only [fromsMapCols, evalFroms]
    apply evalFroms_mapCols_equiv spec hR0 hstep rest _ _ hplain hrest
    · intro lv₁' hlv₁'
      simp only [List.mem_flatMap, List.mem_map] at hlv₁'
      obtain ⟨lv₁, hlv₁, r, hr, rfl⟩ := hlv₁'
      obtain ⟨lv₂, hlv₂, hR⟩ := h12 lv₁ hlv₁
      have hitem : evalItem db S lv₂ (Item.mapCols (some S.length) f S.length it) = evalItem db S lv₁ it :=
        evalItem_mapCols spec hR0 hR it hit
      refine ⟨lv₂ ++ [r], ?_, hstep lv₁ lv₂ r hR⟩
      exact List.mem_flatMap.mpr ⟨lv₂, hlv₂, List.mem_map.mpr ⟨r, by rw [hitem]; exact hr, rfl⟩⟩
    · intro lv₂' hlv₂'
      simp only [List.mem_flatMap, List.mem_map] at hlv₂'
      obtain ⟨lv₂, hlv₂, r, hr, rfl⟩ := hlv₂'
      obtain ⟨lv₁, hlv₁, hR⟩ := h21 lv₂ hlv₂
      have hitem : evalItem db S lv₂ (Item.mapCols (some S.length) f S.length it) = evalItem db S lv₁ it :=
        evalItem_mapCols spec hR0 hR it hit
      refine ⟨lv₁ ++ [r], ?_, hstep lv₁ lv₂ r hR⟩
      exact List.mem_flatMap.mpr ⟨lv₁, hlv₁, List.mem_map.mpr ⟨r, by rw [← hitem]; exact hr, rfl⟩⟩
  | .leftJoin _ _ :: _, _, _, hplain, _, _, _ => by simp [allPlainItems] at hplain

private theorem evalValues_mkExprs (db : Tables α) (S : Stack α) (pre : Level α) (rs : Row α) :
    ∀ n : Nat,
      evalValues db (S ++ [pre ++ [rs]]) []
        ((List.range n).map fun i => Expr.col S.length pre.length ("__mk" ++ toString i)) =
      (List.range n).map fun i => rs ("__mk" ++ toString i) := by
  intro n
  have haux : ∀ l : List Nat,
      evalValues db (S ++ [pre ++ [rs]]) []
        (l.map fun i => Expr.col S.length pre.length ("__mk" ++ toString i)) =
      l.map fun i => rs ("__mk" ++ toString i) := by
    intro l
    induction l with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, evalValues, evalExpr, lookupCol,
        List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
        List.getElem?_cons_zero, List.getElem?_append_right (Nat.le_refl pre.length), ih]
  exact haux (List.range n)

private theorem magicRow_mk (n : Nat) (sk : List (Option α)) (row : Row α)
    (hnd : ((List.range n).map fun i => "__mk" ++ toString i).Nodup)
    (i : Nat) (hi : i < n) :
    (fun c => match (List.range n).find? (fun j => c == "__mk" ++ toString j) with
      | some j => sk[j]?.join
      | none => row c) ("__mk" ++ toString i) = sk[i]?.join := by
  have hfind : (List.range n).find? (fun j => ("__mk" ++ toString i) == "__mk" ++ toString j) = some i := by
    have hmem : i ∈ List.range n := List.mem_range.mpr hi
    have haux : ∀ (l : List Nat),
        (l.map fun j => "__mk" ++ toString j).Nodup → i ∈ l →
        l.find? (fun j => ("__mk" ++ toString i) == "__mk" ++ toString j) = some i := by
      intro l
      induction l with
      | nil => intro _ hm; cases hm
      | cons x xs ih =>
        intro hnd' hm
        rw [List.map_cons, List.nodup_cons] at hnd'
        simp only [List.find?_cons]
        cases hx : (("__mk" ++ toString i) == "__mk" ++ toString x) with
        | true =>
          have heq : "__mk" ++ toString i = "__mk" ++ toString x := by simpa using hx
          rcases List.mem_cons.mp hm with rfl | hxs
          · rfl
          · exact absurd (List.mem_map.mpr ⟨i, hxs, heq⟩) hnd'.1
        | false =>
          rcases List.mem_cons.mp hm with rfl | hxs
          · simp at hx
          · exact ih hnd'.2 hxs
    exact haux (List.range n) hnd hmem
  simp [hfind]

private theorem magicRow_target (n : Nat) (sk : List (Option α)) (row : Row α)
    (c : String) (hstrip : (stripTargetPrefix c).isSome = true) :
    (fun c => match (List.range n).find? (fun j => c == "__mk" ++ toString j) with
      | some j => sk[j]?.join
      | none => row c) c = row c := by
  have hnone : (List.range n).find? (fun j => c == "__mk" ++ toString j) = none := by
    apply List.find?_eq_none.mpr
    intro j _ hbeq
    simp only [beq_iff_eq] at hbeq
    subst hbeq
    simp [stripTargetPrefix, String.data_append] at hstrip
  simp [hnone]

/-- Filtering by a predicate invariant under appending rows to the current level
commutes with `evalFroms` over plain items. -/
private theorem evalFroms_filter_comm (db : Tables α) (S : Stack α) (P : Level α → Bool)
    (hP : ∀ lv r, P (lv ++ [r]) = P lv) :
    ∀ (fs : List From) (acc : List (Level α)),
      allPlainItems fs = true →
      (evalFroms db S fs acc).filter P = evalFroms db S fs (acc.filter P)
  | [], acc, _ => rfl
  | .item it :: rest, acc, hplain => by
    simp only [allPlainItems] at hplain
    simp only [evalFroms]
    rw [evalFroms_filter_comm db S P hP rest _ hplain]
    congr 1
    induction acc with
    | nil => rfl
    | cons lv lvs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.filter_cons, ih]
      cases hlv : P lv with
      | true =>
        simp only [List.flatMap_cons]
        congr 1
        rw [List.filter_eq_self.mpr]
        intro x hx
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
        rw [hP, hlv]
      | false =>
        have hempty : ((evalItem db S lv it).map fun r => lv ++ [r]).filter P = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
          rw [hP, hlv]; simp
        rw [hempty, List.nil_append]; simp
  | .leftJoin _ _ :: _, _, hplain => by simp [allPlainItems] at hplain

private theorem evalFroms_allPlain_ge (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)) (n : Nat),
      allPlainItems fs = true →
      (∀ lv ∈ acc, n ≤ lv.length) →
      ∀ lv ∈ evalFroms db S fs acc, n ≤ lv.length
  | [], acc, n, _, hacc, lv, hlv => hacc lv hlv
  | .item it :: rest, acc, n, hplain, hacc, lv, hlv => by
    simp only [allPlainItems] at hplain
    simp only [evalFroms] at hlv
    exact evalFroms_allPlain_ge db S rest _ n hplain (by
      intro lv' hlv'
      simp only [List.mem_flatMap, List.mem_map] at hlv'
      obtain ⟨lv0, hlv0, r, _, rfl⟩ := hlv'
      have := hacc lv0 hlv0; simp; omega) lv hlv
  | .leftJoin _ _ :: _, _, _, hplain, _, _, _ => by simp [allPlainItems] at hplain

/-- Helper to check `reachTargetKeyEqs` on a level directly via `getElem?`. -/
private def checkKeyEqAt (reachPos tblPos : Nat) (tk : List String) (lv : Level α) : Bool :=
  match lv[reachPos]?, lv[tblPos]? with
  | some rr, some tr => keyEq (tk.map fun k => rr ("t." ++ k)) (tk.map tr)
  | _, _ => false

private theorem holdsAll_reachTargetKeyEqs_eq_check (db : Tables α) (S : Stack α)
    (reachPos tblPos : Nat) (tk : List String) (lv : Level α)
    (hr : reachPos < lv.length) (ht : tblPos < lv.length) :
    holdsAll db (S ++ [lv]) (reachTargetKeyEqs S.length reachPos tblPos tk) =
      checkKeyEqAt reachPos tblPos tk lv := by
  have hrr : ∃ rr, lv[reachPos]? = some rr := ⟨lv[reachPos], List.getElem?_eq_getElem hr⟩
  have htr : ∃ tr, lv[tblPos]? = some tr := ⟨lv[tblPos], List.getElem?_eq_getElem ht⟩
  obtain ⟨rr, hrr⟩ := hrr
  obtain ⟨tr, htr⟩ := htr
  simp only [checkKeyEqAt, hrr, htr]
  exact holdsAll_reachTargetKeyEqs db S lv reachPos tblPos rr tr hrr htr tk

private theorem checkKeyEqAt_snoc (reachPos tblPos : Nat) (tk : List String) (lv : Level α)
    (r : Row α) (hr : reachPos < lv.length) (ht : tblPos < lv.length) :
    checkKeyEqAt reachPos tblPos tk (lv ++ [r]) = checkKeyEqAt reachPos tblPos tk lv := by
  simp only [checkKeyEqAt, List.getElem?_append_left hr, List.getElem?_append_left ht]

private theorem evalFroms_filter_checkKeyEq (db : Tables α) (S : Stack α)
    (reachPos tblPos : Nat) (tk : List String) :
    ∀ (fs : List From) (acc : List (Level α)),
      allPlainItems fs = true →
      (∀ lv ∈ acc, reachPos < lv.length ∧ tblPos < lv.length) →
      (evalFroms db S fs acc).filter (checkKeyEqAt reachPos tblPos tk) =
        evalFroms db S fs (acc.filter (checkKeyEqAt reachPos tblPos tk))
  | [], acc, _, _ => rfl
  | .item it :: rest, acc, hplain, hlen => by
    simp only [allPlainItems] at hplain
    simp only [evalFroms]
    rw [evalFroms_filter_checkKeyEq db S reachPos tblPos tk rest _ hplain (by
      intro lv' hlv'
      simp only [List.mem_flatMap, List.mem_map] at hlv'
      obtain ⟨lv0, hlv0, r, _, rfl⟩ := hlv'
      obtain ⟨h1, h2⟩ := hlen lv0 hlv0
      simp; omega)]
    congr 1
    induction acc with
    | nil => rfl
    | cons lv lvs ih =>
      simp only [List.flatMap_cons, List.filter_append, List.filter_cons]
      have hlv_len := hlen lv List.mem_cons_self
      have ih' := ih (fun x hx => hlen x (List.mem_cons_of_mem lv hx))
      rw [ih']
      cases hchk : checkKeyEqAt reachPos tblPos tk lv with
      | true =>
        simp only [List.flatMap_cons]
        congr 1
        rw [List.filter_eq_self.mpr]
        intro x hx
        obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
        rw [checkKeyEqAt_snoc reachPos tblPos tk lv r hlv_len.1 hlv_len.2, hchk]
      | false =>
        have hempty : ((evalItem db S lv it).map fun r => lv ++ [r]).filter
            (checkKeyEqAt reachPos tblPos tk) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
          rw [checkKeyEqAt_snoc reachPos tblPos tk lv r hlv_len.1 hlv_len.2, hchk]; simp
        rw [hempty, List.nil_append]; simp
  | .leftJoin _ _ :: _, _, hplain, _ => by simp [allPlainItems] at hplain

private theorem allPlainItems_fromsMapCols (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    ∀ fs : List From, allPlainItems fs = true → allPlainItems (fromsMapCols stop f d fs) = true
  | [], _ => rfl
  | .item _ :: rest, h => allPlainItems_fromsMapCols stop f d rest h
  | .leftJoin _ _ :: _, h => by simp [allPlainItems] at h

/-- Master set-equivalence for `findTrailReplacement` + `applyTrailReplacement`:
produces a `MapColsSpec` triple `(pred, f, R)` such that `items'` is `itemsMapCols ... f ... items`
and `kept₁`, `kept₂` are in bidirectional `R`-correspondence. -/
private theorem applyTrailReplacement_equiv {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) (d : Bool) (items : List (Expr × String)) (froms : List From)
    (filter : List Expr) (grp : Option (List Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat) {pos : Nat} {rep : TrailReplacement}
    (hfind : findTrailReplacement m S.length items froms filter = some (pos, rep)) :
    let q := Select.mk d items froms filter grp ord off lim
    match applyTrailReplacement S.length pos rep q with
    | .mk _ items' froms' filter' _ _ _ _ =>
      let kept₁ := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
      let kept₂ := (evalFroms db S froms' [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter'
      ∃ (pred : Nat → Nat → String → Bool) (f : Nat → Nat → String → Expr)
        (R : Nat → Stack α → Stack α → Prop),
        MapColsSpec db (some S.length) pred f R ∧
        (∀ l p c, l ≠ S.length → f l p c = .col l p c) ∧
        itemsAllCols (some S.length) pred (S.length + 1) items = true ∧
        items' = itemsMapCols (some S.length) f (S.length + 1) items ∧
        (∀ lv₁ ∈ kept₁, ∃ lv₂ ∈ kept₂, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) ∧
        (∀ lv₂ ∈ kept₂, ∃ lv₁ ∈ kept₁, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]))
    | .unionAll _ _ _ => True := by
  unfold findTrailReplacement at hfind
  split at hfind
  · cases hfind
  · rename_i hplain
    have hplain : allPlainItems froms = true := by
      cases h : allPlainItems froms with
      | true => rfl
      | false => exfalso; exact hplain (by simp [h])
    have hgo : ∀ (k : Nat) (fs : List From),
        allPlainItems fs = true →
        findTrailReplacement.go m S.length items filter k fs = some (pos, rep) →
        ∃ (idx : Nat) (it : Item),
          pos = k + idx ∧ fs[idx]? = some (.item it) ∧
          let post := fs.drop (idx + 1)
          match rep with
          | .recKeyOnly et near far tt tk sk =>
            ∃ eid tc sc,
              it = .recTrail et near far eid tt tk tc 1 sk sc [] [] ∧
              edgeIdDeclared m et eid = true ∧
              itemsAllCols (some S.length) (posColPred S.length pos (isTargetKeyCol tk)) (S.length + 1) items = true ∧
              exprsAllCols (some S.length) (posColPred S.length pos (isTargetKeyCol tk)) (S.length + 1) filter = true ∧
              fromsAllCols (some S.length) (posColPred S.length pos (isTargetKeyCol tk)) S.length post = true
          | .recWithTable et near far tt tk sk =>
            ∃ eid tc sc,
              it = .recTrail et near far eid tt tk tc 1 sk sc [] [] ∧
              edgeIdDeclared m et eid = true ∧ nodeKeyDeclared m tt tk = true ∧
              itemsAllCols (some S.length) (posColPred S.length pos isTargetCol) (S.length + 1) items = true ∧
              exprsAllCols (some S.length) (posColPred S.length pos isTargetCol) (S.length + 1) filter = true ∧
              fromsAllCols (some S.length) (posColPred S.length pos isTargetCol) S.length post = true
          | .magicKeyOnly seed et near far tt tk =>
            ∃ eid tc,
              it = .magicRecTrail seed et near far eid tt tk tc 1 [] ∧
              edgeIdDeclared m et eid = true ∧
              ((List.range tk.length).map fun i => "__mk" ++ toString i).Nodup ∧
              itemsAllCols (some S.length) (posColPred S.length pos (fun c => isMagicKeyCol tk.length c || isTargetKeyCol tk c)) (S.length + 1) items = true ∧
              exprsAllCols (some S.length) (posColPred S.length pos (fun c => isMagicKeyCol tk.length c || isTargetKeyCol tk c)) (S.length + 1) filter = true ∧
              fromsAllCols (some S.length) (posColPred S.length pos (fun c => isMagicKeyCol tk.length c || isTargetKeyCol tk c)) S.length post = true
          | .magicWithTable seed et near far tt tk =>
            ∃ eid tc,
              it = .magicRecTrail seed et near far eid tt tk tc 1 [] ∧
              edgeIdDeclared m et eid = true ∧ nodeKeyDeclared m tt tk = true ∧
              ((List.range tk.length).map fun i => "__mk" ++ toString i).Nodup ∧
              itemsAllCols (some S.length) (posColPred S.length pos (fun c => isMagicKeyCol tk.length c || isTargetCol c)) (S.length + 1) items = true ∧
              exprsAllCols (some S.length) (posColPred S.length pos (fun c => isMagicKeyCol tk.length c || isTargetCol c)) (S.length + 1) filter = true ∧
              fromsAllCols (some S.length) (posColPred S.length pos (fun c => isMagicKeyCol tk.length c || isTargetCol c)) S.length post = true := by
      intro k fs
      induction fs generalizing k with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro hp h
        cases hd with
        | leftJoin _ _ => simp [allPlainItems] at hp
        | item it =>
          simp only [allPlainItems] at hp
          unfold findTrailReplacement.go at h
          cases it with
          | recTrail et near far eid tt tk tc minD sk sc prior kf =>
            dsimp only at h
            split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hcond
              obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hEdge⟩ := hcond
              split at h
              · rename_i hko; cases h
                simp only [Bool.and_eq_true, fromsAllColsLocal] at hko
                exact ⟨0, _, by omega, rfl, eid, tc, sc, rfl, hEdge, hko.1.1, hko.1.2, hko.2⟩
              · split at h
                · rename_i hwt; cases h
                  simp only [Bool.and_eq_true, fromsAllColsLocal] at hwt
                  exact ⟨0, _, by omega, rfl, eid, tc, sc, rfl, hEdge, hwt.1.1.1, hwt.1.1.2, hwt.1.2, hwt.2⟩
                · obtain ⟨idx, it', hpos, hget, hrest⟩ := ih (k + 1) hp h
                  exact ⟨idx + 1, it', by omega, hget, hrest⟩
            · obtain ⟨idx, it', hpos, hget, hrest⟩ := ih (k + 1) hp h
              exact ⟨idx + 1, it', by omega, hget, hrest⟩
          | magicRecTrail seed et near far eid tt tk tc minD kf =>
            dsimp only at h
            split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hcond
              obtain ⟨⟨⟨rfl, rfl⟩, hEdge⟩, hnd⟩ := hcond
              split at h
              · rename_i hko; cases h
                simp only [Bool.and_eq_true, fromsAllColsLocal] at hko
                exact ⟨0, _, by omega, rfl, eid, tc, rfl, hEdge, hnd, hko.1.1, hko.1.2, hko.2⟩
              · split at h
                · rename_i hwt; cases h
                  simp only [Bool.and_eq_true, fromsAllColsLocal] at hwt
                  exact ⟨0, _, by omega, rfl, eid, tc, rfl, hEdge, hwt.1.1.1, hnd, hwt.1.1.2, hwt.1.2, hwt.2⟩
                · obtain ⟨idx, it', hpos, hget, hrest⟩ := ih (k + 1) hp h
                  exact ⟨idx + 1, it', by omega, hget, hrest⟩
            · obtain ⟨idx, it', hpos, hget, hrest⟩ := ih (k + 1) hp h
              exact ⟨idx + 1, it', by omega, hget, hrest⟩
          | table _ | derived _ | lateral _ | unnest _ | reach _ _ _ _ _ _ | minDepthReach _ _ _ _ _ _ | windowAgg _ _ _ _ =>
            obtain ⟨idx, it', hpos, hget, hrest⟩ := ih (k + 1) hp h
            exact ⟨idx + 1, it', by omega, hget, hrest⟩
    obtain ⟨idx, it, hpos, hget, hspec⟩ := hgo 0 froms hplain hfind
    simp only [Nat.zero_add] at hpos
    rcases hpos with rfl
    let idx := pos
    have hlt_froms : idx < froms.length := (List.getElem?_eq_some_iff.mp hget).1
    have hsplit : froms = froms.take idx ++ [.item it] ++ froms.drop (idx + 1) := by
      have h1 : froms.take idx ++ froms.drop idx = froms := List.take_append_drop idx froms
      have h2 : froms.drop idx = .item it :: froms.drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons hlt_froms]
        have heq : froms[idx] = .item it := (List.getElem?_eq_some_iff.mp hget).2
        rw [heq]
      conv => lhs; rw [← h1, h2]
      simp [List.append_assoc]
    have hallPlain_append : ∀ (l1 l2 : List From),
        allPlainItems (l1 ++ l2) = (allPlainItems l1 && allPlainItems l2) := by
      intro l1 l2; induction l1 with
      | nil => simp [allPlainItems]
      | cons x xs ih => cases x <;> simp [allPlainItems, ih]
    have hplain_pre : allPlainItems (froms.take idx) = true := by
      rw [hsplit, hallPlain_append, hallPlain_append] at hplain
      simp only [Bool.and_eq_true] at hplain; exact hplain.1.1
    have hplain_post : allPlainItems (froms.drop (idx + 1)) = true := by
      rw [hsplit, hallPlain_append, hallPlain_append] at hplain
      simp only [Bool.and_eq_true] at hplain; exact hplain.2
    have hpre_len : (froms.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hlt_froms)
    let pre := froms.take idx
    let post := froms.drop (idx + 1)
    let accPre := evalFroms db S pre [[]]
    have haccPre_len : ∀ lv ∈ accPre, lv.length = idx := by
      intro lv hlv
      have := evalFroms_allPlain_length db S pre [[]] 0 hplain_pre (by simp) lv hlv
      simpa [pre, hpre_len] using this
    -- Common stack-prefix helper
    have hstack_other : ∀ (lv₁ lv₂ : Level α) (l : Nat), l ≠ S.length →
        (S ++ [lv₁])[l]? = (S ++ [lv₂])[l]? := by
      intro lv₁ lv₂ l hl
      by_cases hlt : l < S.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    -- Helper: lift a `getElem?` snoc relation on `lv₁, lv₂`
    have hget_snoc : ∀ (lv : Level α) (r : Row α) (p : Nat),
        (lv ++ [r])[p]? = if p < lv.length then lv[p]? else if p = lv.length then some r else none := by
      intro lv r p
      by_cases h1 : p < lv.length
      · simp [h1, List.getElem?_append_left h1]
      · by_cases h2 : p = lv.length
        · subst h2; simp
        · simp only [h1, h2, ↓reduceIte]
          exact List.getElem?_eq_none (by simp; omega)
    cases rep with
    | recKeyOnly et near far tt tk sk =>
      obtain ⟨eid, tc, sc, rfl, hEdge, hItems, hFilter, hPost⟩ := hspec
      dsimp only [applyTrailReplacement]
      have hstep : ∀ (lv₁ lv₂ : Level α) (r : Row α),
          RecKeyOnlyRel S.length idx tk (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]) →
          RecKeyOnlyRel S.length idx tk (S.length + 1) (S ++ [lv₁ ++ [r]]) (S ++ [lv₂ ++ [r]]) := by
        intro lv₁ lv₂ r hR
        obtain ⟨_, _, _, hlv⟩ := hR
        obtain ⟨hlen, hpo, hpos⟩ := hlv lv₁ lv₂ (by simp) (by simp)
        refine ⟨by simp, by simp, hstack_other _ _, fun la lb ha hb => ?_⟩
        simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at ha hb
        subst ha; subst hb
        refine ⟨by simp [hlen], fun p hp => ?_, fun r₁ r₂ hr1 hr2 => ?_⟩
        · rw [hget_snoc, hget_snoc, hlen]
          split
          · exact hpo p hp
          · rfl
        · by_cases hlt : idx < lv₁.length
          · rw [List.getElem?_append_left hlt] at hr1
            rw [List.getElem?_append_left (by omega)] at hr2
            exact hpos r₁ r₂ hr1 hr2
          · by_cases heq : idx = lv₁.length
            · rw [heq] at hr1 hr2
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq] at hr1
              rw [hlen] at hr2
              simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq] at hr2
              subst hr1; subst hr2; intro _ _; rfl
            · rw [List.getElem?_eq_none (by simp; omega)] at hr1; cases hr1
      have hmid :
          (∀ lv₁ ∈ evalFroms db S [.item (.recTrail et near far eid tt tk tc 1 sk sc [] [])] accPre,
            ∃ lv₂ ∈ evalFroms db S [.item (.reach et near far tt tk sk)] accPre,
              RecKeyOnlyRel S.length idx tk (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) ∧
          (∀ lv₂ ∈ evalFroms db S [.item (.reach et near far tt tk sk)] accPre,
            ∃ lv₁ ∈ evalFroms db S [.item (.recTrail et near far eid tt tk tc 1 sk sc [] [])] accPre,
              RecKeyOnlyRel S.length idx tk (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) := by
        simp only [evalFroms, evalItem, evalValueLists, evalKeyFilters, evalRecTrailKeyFiltered,
          List.isEmpty_nil, ↓reduceIte, List.mem_flatMap, List.mem_map]
        have hmkRel : ∀ (lv : Level α) (r rr : Row α), lv.length = idx →
            (∀ c ∈ tk, r ("t." ++ c) = rr ("t." ++ c)) →
            RecKeyOnlyRel S.length idx tk (S.length + 1) (S ++ [lv ++ [r]]) (S ++ [lv ++ [rr]]) := by
          intro lv r rr hlv hagree
          refine ⟨by simp, by simp, hstack_other _ _, fun la lb ha hb => ?_⟩
          simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha; subst hb
          refine ⟨by simp, fun p hp => ?_, fun r₁ r₂ hr1 hr2 => ?_⟩
          · rw [hget_snoc, hget_snoc, hlv]
            split
            · rfl
            · simp [hp]
          · rw [← hlv] at hr1 hr2
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at hr1 hr2
            subst hr1; subst hr2; exact hagree
        constructor
        · rintro _ ⟨lv, hlv, r, hr, rfl⟩
          have hiff := recTrail_iff_reach_keyOnly hv near far tt tk hEdge
            (evalValues db (S ++ [lv]) [] sk) (evalNamedExprs db (S ++ [lv]) [] sc)
          obtain ⟨rr, hrr, hagree⟩ := hiff.1 r hr
          exact ⟨lv ++ [rr], ⟨lv, hlv, rr, hrr, rfl⟩, hmkRel lv r rr (haccPre_len lv hlv) hagree⟩
        · rintro _ ⟨lv, hlv, rr, hrr, rfl⟩
          have hiff := recTrail_iff_reach_keyOnly hv near far tt tk hEdge
            (evalValues db (S ++ [lv]) [] sk) (evalNamedExprs db (S ++ [lv]) [] sc)
          obtain ⟨r, hr, hagree⟩ := hiff.2 rr hrr
          exact ⟨lv ++ [r], ⟨lv, hlv, r, hr, rfl⟩, hmkRel lv r rr (haccPre_len lv hlv) hagree⟩
      have specL := liftSpec S.length (recKeyOnly_spec db S.length idx tk)
        (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => rfl) (fun p c => ⟨p, c, rfl⟩)
      have hev := evalFroms_mapCols_equiv specL (by simp [LiftRel])
        (fun lv₁ lv₂ r hR => by
          simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte] at hR ⊢
          exact ⟨hR.1, hstep lv₁ lv₂ r hR.2⟩)
        post _ _ hplain_post hPost
        (fun lv₁ hlv₁ => by
          obtain ⟨lv₂, hlv₂, hR⟩ := hmid.1 lv₁ hlv₁
          exact ⟨lv₂, hlv₂, by simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte]; exact ⟨by omega, hR⟩⟩)
        (fun lv₂ hlv₂ => by
          obtain ⟨lv₁, hlv₁, hR⟩ := hmid.2 lv₂ hlv₂
          exact ⟨lv₁, hlv₁, by simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte]; exact ⟨by omega, hR⟩⟩)
      rw [fromsMapCols_id] at hev
      refine ⟨posColPred S.length idx (isTargetKeyCol tk), fun l p c => .col l p c,
        LiftRel S.length (RecKeyOnlyRel S.length idx tk), specL,
        fun _ _ _ _ => rfl, hItems, by rw [itemsMapCols_id], ?_, ?_⟩
      · intro lv₁ hlv₁
        simp only [List.mem_filter] at hlv₁
        rw [hsplit, evalFroms_append_eq, evalFroms_append_eq] at hlv₁
        obtain ⟨lv₂, hlv₂, hR⟩ := hev.1 lv₁ hlv₁.1
        refine ⟨lv₂, ?_, hR⟩
        simp only [List.mem_filter]
        refine ⟨by rw [evalFroms_append_eq, evalFroms_append_eq]; exact hlv₂, ?_⟩
        have hf := evalValues_mapCols specL hR .nil filter hFilter
        rw [exprsMapCols_id] at hf
        rw [holdsAll_eq_evalValues, hf, ← holdsAll_eq_evalValues]
        exact hlv₁.2
      · intro lv₂ hlv₂
        simp only [List.mem_filter] at hlv₂
        rw [evalFroms_append_eq, evalFroms_append_eq] at hlv₂
        obtain ⟨lv₁, hlv₁, hR⟩ := hev.2 lv₂ hlv₂.1
        refine ⟨lv₁, ?_, hR⟩
        simp only [List.mem_filter]
        refine ⟨by rw [hsplit, evalFroms_append_eq, evalFroms_append_eq]; exact hlv₁, ?_⟩
        have hf := evalValues_mapCols specL hR .nil filter hFilter
        rw [exprsMapCols_id] at hf
        rw [holdsAll_eq_evalValues, ← hf, ← holdsAll_eq_evalValues]
        exact hlv₂.2
    | recWithTable et near far tt tk sk =>
      obtain ⟨eid, tc, sc, rfl, hEdge, hNode, hItems, hFilter, hPost⟩ := hspec
      dsimp only [applyTrailReplacement]
      have hstep : ∀ (lv₁ lv₂ : Level α) (r : Row α),
          RecWithTableRel S.length idx (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]) ∧
            lv₁.length + 1 = lv₂.length ∧ idx < lv₁.length →
          RecWithTableRel S.length idx (S.length + 1) (S ++ [lv₁ ++ [r]]) (S ++ [lv₂ ++ [r]]) ∧
            (lv₁ ++ [r]).length + 1 = (lv₂ ++ [r]).length ∧ idx < (lv₁ ++ [r]).length := by
        intro lv₁ lv₂ r ⟨hR, hlen, hidx⟩
        obtain ⟨_, _, _, hlv⟩ := hR
        obtain ⟨hltp, hgtp, htag, his⟩ := hlv lv₁ lv₂ (by simp) (by simp)
        refine ⟨⟨by simp, by simp, hstack_other _ _, fun la lb ha hb => ?_⟩, by simp; omega, by simp; omega⟩
        simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at ha hb
        subst ha; subst hb
        refine ⟨fun p hp => by rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]; exact hltp p hp,
          fun p hp => by
            rw [hget_snoc, hget_snoc]
            by_cases h1 : p < lv₁.length
            · simp [h1, show p + 1 < lv₂.length by omega, hgtp p hp]
            · by_cases h2 : p = lv₁.length
              · have h1' : ¬(p + 1 < lv₂.length) := by omega
                have h2' : p + 1 = lv₂.length := by omega
                rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
              · have h1' : ¬(p + 1 < lv₂.length) := by omega
                have h2' : ¬(p + 1 = lv₂.length) := by omega
                rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2'],
          fun r₁ tr hr1 hr2 => by
            have hidx2 : idx + 1 < lv₂.length := by omega
            rw [List.getElem?_append_left hidx] at hr1
            rw [List.getElem?_append_left hidx2] at hr2
            exact htag r₁ tr hr1 hr2,
          by
            have hidx2 : idx + 1 < lv₂.length := by omega
            simp [List.getElem?_append_left hidx, List.getElem?_append_left hidx2, his]⟩
      let R' : Nat → Stack α → Stack α → Prop := fun d S₁ S₂ =>
        RecWithTableRel S.length idx d S₁ S₂ ∧
        ∀ lv₁ lv₂, S₁[S.length]? = some lv₁ → S₂[S.length]? = some lv₂ →
          lv₁.length + 1 = lv₂.length ∧ idx < lv₁.length
      have spec' : MapColsSpec db none (posColPred S.length idx isTargetCol)
          (remapRecTrailWithTable S.length idx) R' :=
        { push := fun d S₁ S₂ lv h hne => ⟨(recWithTable_spec db S.length idx).push d S₁ S₂ lv h.1 hne, fun lv₁ lv₂ h1 h2 => by
            rw [List.getElem?_append_left h.1.2.1] at h1
            rw [List.getElem?_append_left (by have := h.1.1; have := h.1.2.1; omega)] at h2
            exact h.2 lv₁ lv₂ h1 h2⟩
          onStop := fun _ _ _ _ h => by cases h
          onCol := fun d S₁ S₂ g1 g2 l p c h hg hp =>
            (recWithTable_spec db S.length idx).onCol d S₁ S₂ g1 g2 l p c h.1
              (forall2_imp (fun _ _ hr => hr.1) hg) hp }
      let accMid1 := evalFroms db S [.item (.recTrail et near far eid tt tk tc 1 sk sc [] [])] accPre
      let accMid2 := (evalFroms db S [.item (.reach et near far tt tk sk), .item (.table tt)] accPre).filter
        (checkKeyEqAt idx (idx + 1) tk)
      have hmid2_len : ∀ lv ∈ evalFroms db S [.item (.reach et near far tt tk sk), .item (.table tt)] accPre,
          idx < lv.length ∧ idx + 1 < lv.length := by
        intro lv hlv
        simp only [evalFroms, List.mem_flatMap, List.mem_map] at hlv
        obtain ⟨_, ⟨lv0, hlv0, rr, _, rfl⟩, tr, _, rfl⟩ := hlv
        have := haccPre_len lv0 hlv0; simp; omega
      have hmid :
          (∀ lv₁ ∈ accMid1, ∃ lv₂ ∈ accMid2, R' (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) ∧
          (∀ lv₂ ∈ accMid2, ∃ lv₁ ∈ accMid1, R' (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) := by
        have hmkR : ∀ (lv : Level α) (rr tr : Row α), lv.length = idx →
            R' (S.length + 1) (S ++ [lv ++ [tagTargetRow tr]]) (S ++ [lv ++ [rr] ++ [tr]]) := by
          intro lv rr tr hlv
          refine ⟨⟨by simp, by simp, hstack_other _ _, fun la lb ha hb => ?_⟩, fun la lb ha hb => ?_⟩
          · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha; subst hb
            refine ⟨fun p hp => by rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega)],
              fun p hp => by rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)],
              fun r₁ tr' hr1 hr2 => by
                rw [← hlv] at hr1 hr2
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at hr1
                have h2 : (lv ++ [rr] ++ [tr])[lv.length + 1]? = some tr := by
                  rw [List.append_assoc, List.getElem?_append_right (Nat.le_succ _)]
                  simp [Nat.add_sub_cancel_left]
                rw [h2, Option.some.injEq] at hr2
                subst hr1; subst hr2; rfl,
              by
                rw [← hlv, List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
                  List.getElem?_append_right (Nat.le_succ _)]
                simp [Nat.add_sub_cancel_left]⟩
          · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha; subst hb; simp; omega
        constructor
        · intro lv₁ hlv₁
          simp only [accMid1, evalFroms, evalItem, evalValueLists, evalKeyFilters,
            evalRecTrailKeyFiltered, List.isEmpty_nil, ↓reduceIte, List.mem_flatMap, List.mem_map] at hlv₁
          obtain ⟨lv0, hlv0, r, hr, rfl⟩ := hlv₁
          have hiff := recTrail_iff_reach_join hv near far hEdge hNode
            (evalValues db (S ++ [lv0]) [] sk) (evalNamedExprs db (S ++ [lv0]) [] sc)
          obtain ⟨rr, hrr, tr, htr, rfl, hkeq⟩ := hiff.1 r hr
          refine ⟨lv0 ++ [rr] ++ [tr], ?_, hmkR lv0 rr tr (haccPre_len lv0 hlv0)⟩
          simp only [accMid2, List.mem_filter]
          refine ⟨?_, ?_⟩
          · simp only [evalFroms, evalItem, List.mem_flatMap, List.mem_map]
            exact ⟨lv0 ++ [rr], ⟨lv0, hlv0, rr, hrr, rfl⟩, tr, htr, rfl⟩
          · have hlv0len := haccPre_len lv0 hlv0
            have h1 : (lv0 ++ [rr] ++ [tr])[idx]? = some rr := by
              rw [← hlv0len, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
            have h2 : (lv0 ++ [rr] ++ [tr])[idx + 1]? = some tr := by
              rw [← hlv0len, List.append_assoc, List.getElem?_append_right (Nat.le_succ _)]
              simp [Nat.add_sub_cancel_left]
            simp only [checkKeyEqAt, h1, h2]
            exact hkeq
        · intro lv₂ hlv₂
          simp only [accMid2, List.mem_filter, evalFroms, evalItem, List.mem_flatMap, List.mem_map] at hlv₂
          obtain ⟨⟨_, ⟨lv0, hlv0, rr, hrr, rfl⟩, tr, htr, rfl⟩, hchk⟩ := hlv₂
          have hlv0len := haccPre_len lv0 hlv0
          have h1 : (lv0 ++ [rr] ++ [tr])[idx]? = some rr := by
            rw [← hlv0len, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
          have h2 : (lv0 ++ [rr] ++ [tr])[idx + 1]? = some tr := by
            rw [← hlv0len, List.append_assoc, List.getElem?_append_right (Nat.le_succ _)]
            simp [Nat.add_sub_cancel_left]
          simp only [checkKeyEqAt, h1, h2] at hchk
          have hiff := recTrail_iff_reach_join hv near far hEdge hNode
            (evalValues db (S ++ [lv0]) [] sk) (evalNamedExprs db (S ++ [lv0]) [] sc)
          have hr := hiff.2 rr hrr tr htr hchk
          refine ⟨lv0 ++ [tagTargetRow tr], ?_, hmkR lv0 rr tr hlv0len⟩
          simp only [accMid1, evalFroms, evalItem, evalValueLists, evalKeyFilters,
            evalRecTrailKeyFiltered, List.isEmpty_nil, ↓reduceIte, List.mem_flatMap, List.mem_map]
          exact ⟨lv0, hlv0, tagTargetRow tr, hr, rfl⟩
      have hplain_post' : allPlainItems (fromsMapCols (some S.length) (remapRecTrailWithTable S.length idx) S.length post) = true :=
        allPlainItems_fromsMapCols _ _ _ post hplain_post
      have specL := liftSpec S.length spec'
        (fun _ _ _ _ => Iff.rfl)
        (fun l p c hl => by simp [remapRecTrailWithTable, hl])
        (fun p c => by
          simp only [remapRecTrailWithTable, beq_self_eq_true, ↓reduceIte]
          split
          · cases stripTargetPrefix c <;> exact ⟨_, _, rfl⟩
          · split <;> exact ⟨_, _, rfl⟩)
      have hev := evalFroms_mapCols_equiv specL (by simp [LiftRel])
        (fun lv₁ lv₂ r hR => by
          simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte] at hR ⊢
          have := hstep lv₁ lv₂ r ⟨hR.2.1, hR.2.2 lv₁ lv₂ (by simp) (by simp)⟩
          exact ⟨hR.1, this.1, fun la lb ha hb => by
            simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha; subst hb; exact this.2⟩)
        post accMid1 accMid2 hplain_post hPost
        (fun lv₁ hlv₁ => by
          obtain ⟨lv₂, hlv₂, hR⟩ := hmid.1 lv₁ hlv₁
          exact ⟨lv₂, hlv₂, by simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte]; exact ⟨by omega, hR⟩⟩)
        (fun lv₂ hlv₂ => by
          obtain ⟨lv₁, hlv₁, hR⟩ := hmid.2 lv₂ hlv₂
          exact ⟨lv₁, hlv₁, by simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte]; exact ⟨by omega, hR⟩⟩)
      refine ⟨posColPred S.length idx isTargetCol, remapRecTrailWithTable S.length idx,
        LiftRel S.length R', specL, fun l p c hl => by simp [remapRecTrailWithTable, hl], hItems, rfl, ?_, ?_⟩
      · intro lv₁ hlv₁
        simp only [List.mem_filter] at hlv₁
        rw [hsplit, evalFroms_append_eq, evalFroms_append_eq] at hlv₁
        obtain ⟨lv₂, hlv₂, hR⟩ := hev.1 lv₁ hlv₁.1
        have hlv₂' : lv₂ ∈ (evalFroms db S (fromsMapCols (some S.length) (remapRecTrailWithTable S.length idx) S.length post)
            (evalFroms db S [.item (.reach et near far tt tk sk), .item (.table tt)] accPre)).filter
            (checkKeyEqAt idx (idx + 1) tk) := by
          rw [evalFroms_filter_checkKeyEq db S idx (idx + 1) tk _ _ hplain_post' hmid2_len]
          exact hlv₂
        simp only [List.mem_filter] at hlv₂'
        refine ⟨lv₂, ?_, hR⟩
        simp only [List.mem_filter, holdsAll_append, Bool.and_eq_true]
        have hlv₂_len := evalFroms_allPlain_ge db S _ _ (idx + 2) hplain_post'
          (fun x hx => by have := hmid2_len x hx; omega) lv₂ hlv₂'.1
        refine ⟨by rw [evalFroms_append_eq, evalFroms_append_eq]; exact hlv₂'.1, ?_, ?_⟩
        · rw [holdsAll_reachTargetKeyEqs_eq_check db S idx (idx + 1) tk lv₂ (by omega) (by omega)]
          exact hlv₂'.2
        · have hf := evalValues_mapCols specL hR .nil filter hFilter
          rw [holdsAll_eq_evalValues, hf, ← holdsAll_eq_evalValues]
          exact hlv₁.2
      · intro lv₂ hlv₂
        simp only [List.mem_filter, holdsAll_append, Bool.and_eq_true] at hlv₂
        rw [evalFroms_append_eq, evalFroms_append_eq] at hlv₂
        have hlv₂_len := evalFroms_allPlain_ge db S _ _ (idx + 2) hplain_post'
          (fun x hx => by have := hmid2_len x hx; omega) lv₂ hlv₂.1
        have hchk : checkKeyEqAt idx (idx + 1) tk lv₂ = true := by
          rw [← holdsAll_reachTargetKeyEqs_eq_check db S idx (idx + 1) tk lv₂ (by omega) (by omega)]
          exact hlv₂.2.1
        have hmem2 : lv₂ ∈ evalFroms db S (fromsMapCols (some S.length) (remapRecTrailWithTable S.length idx) S.length post) accMid2 := by
          rw [← evalFroms_filter_checkKeyEq db S idx (idx + 1) tk _ _ hplain_post' hmid2_len]
          exact List.mem_filter.mpr ⟨hlv₂.1, hchk⟩
        obtain ⟨lv₁, hlv₁, hR⟩ := hev.2 lv₂ hmem2
        refine ⟨lv₁, ?_, hR⟩
        simp only [List.mem_filter]
        refine ⟨by rw [hsplit, evalFroms_append_eq, evalFroms_append_eq]; exact hlv₁, ?_⟩
        have hf := evalValues_mapCols specL hR .nil filter hFilter
        rw [holdsAll_eq_evalValues, ← hf, ← holdsAll_eq_evalValues]
        exact hlv₂.2.2
    | magicKeyOnly seed et near far tt tk =>
      obtain ⟨eid, tc, rfl, hEdge, hnd, hItems, hFilter, hPost⟩ := hspec
      dsimp only [applyTrailReplacement]
      let R' : Nat → Stack α → Stack α → Prop := fun d S₁ S₂ =>
        MagicKeyOnlyRel S.length idx tk d S₁ S₂ ∧
        ∀ lv₁ lv₂, S₁[S.length]? = some lv₁ → S₂[S.length]? = some lv₂ →
          lv₁.length + 1 = lv₂.length ∧ idx < lv₁.length
      have spec' : MapColsSpec db none
          (posColPred S.length idx (fun c => isMagicKeyCol tk.length c || isTargetKeyCol tk c))
          (remapMagicKeyOnly S.length idx tk.length) R' :=
        { push := fun d S₁ S₂ lv h hne => ⟨(magicKeyOnly_spec db S.length idx tk).push d S₁ S₂ lv h.1 hne, fun lv₁ lv₂ h1 h2 => by
            rw [List.getElem?_append_left h.1.2.1] at h1
            rw [List.getElem?_append_left (by have := h.1.1; have := h.1.2.1; omega)] at h2
            exact h.2 lv₁ lv₂ h1 h2⟩
          onStop := fun _ _ _ _ h => by cases h
          onCol := fun d S₁ S₂ g1 g2 l p c h hg hp =>
            (magicKeyOnly_spec db S.length idx tk).onCol d S₁ S₂ g1 g2 l p c h.1
              (forall2_imp (fun _ _ hr => hr.1) hg) hp }
      have hstep : ∀ lv₁ lv₂ r, R' (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]) →
          R' (S.length + 1) (S ++ [lv₁ ++ [r]]) (S ++ [lv₂ ++ [r]]) := by
        intro lv₁ lv₂ r ⟨hR, hlen⟩
        obtain ⟨_, _, _, hlv⟩ := hR
        obtain ⟨hltp, hgtp, hmk, his1, his2⟩ := hlv lv₁ lv₂ (by simp) (by simp)
        obtain ⟨hlenEq, hidx⟩ := hlen lv₁ lv₂ (by simp) (by simp)
        refine ⟨⟨by simp, by simp, hstack_other _ _, fun la lb ha hb => ?_⟩, fun la lb ha hb => ?_⟩
        · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha; subst hb
          refine ⟨fun p hp => by rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]; exact hltp p hp,
            fun p hp => by
              rw [hget_snoc, hget_snoc]
              by_cases h1 : p < lv₁.length
              · simp [h1, show p + 1 < lv₂.length by omega, hgtp p hp]
              · by_cases h2 : p = lv₁.length
                · have h1' : ¬(p + 1 < lv₂.length) := by omega
                  have h2' : p + 1 = lv₂.length := by omega
                  rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
                · have h1' : ¬(p + 1 < lv₂.length) := by omega
                  have h2' : ¬(p + 1 = lv₂.length) := by omega
                  rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2'],
            fun r₁ rs rr hr1 hrs hrr => by
              have hidx2 : idx < lv₂.length := by omega
              have hidx3 : idx + 1 < lv₂.length := by omega
              rw [List.getElem?_append_left hidx] at hr1
              rw [List.getElem?_append_left hidx2] at hrs
              rw [List.getElem?_append_left hidx3] at hrr
              exact hmk r₁ rs rr hr1 hrs hrr,
            by
              have hidx2 : idx < lv₂.length := by omega
              simp [List.getElem?_append_left hidx, List.getElem?_append_left hidx2, his1],
            by
              have hidx3 : idx + 1 < lv₂.length := by omega
              simp [List.getElem?_append_left hidx, List.getElem?_append_left hidx3, his2]⟩
        · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha; subst hb; simp; omega
      let mkExprs := (List.range tk.length).map fun i => Expr.col S.length idx ("__mk" ++ toString i)
      let accMid1 := evalFroms db S [.item (.magicRecTrail seed et near far eid tt tk tc 1 [])] accPre
      let accMid2 := evalFroms db S [.item (.derived seed), .item (.reach et near far tt tk mkExprs)] accPre
      have hmid :
          (∀ lv₁ ∈ accMid1, ∃ lv₂ ∈ accMid2, R' (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) ∧
          (∀ lv₂ ∈ accMid2, ∃ lv₁ ∈ accMid1, R' (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) := by
        have hmkR : ∀ (lv : Level α) (srow : OutRow α) (r rr : Row α), lv.length = idx →
            let sk := (List.range tk.length).map fun i => lookupCell srow ("__mk" ++ toString i)
            let mrow : Row α := fun c =>
              match (List.range tk.length).find? (fun i => c == "__mk" ++ toString i) with
              | some i => sk[i]?.join | none => r c
            (∀ c ∈ tk, r ("t." ++ c) = rr ("t." ++ c)) →
            R' (S.length + 1) (S ++ [lv ++ [mrow]]) (S ++ [lv ++ [lookupCell srow] ++ [rr]]) := by
          intro lv srow r rr hlv sk mrow hagree
          refine ⟨⟨by simp, by simp, hstack_other _ _, fun la lb ha hb => ?_⟩, fun la lb ha hb => ?_⟩
          · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha; subst hb
            refine ⟨fun p hp => by rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by omega)],
              fun p hp => by rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)],
              fun r₁ rs rr' hr1 hrs hrr => by
                rw [← hlv] at hr1 hrs hrr
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at hr1
                have hs : (lv ++ [lookupCell srow] ++ [rr])[lv.length]? = some (lookupCell srow) := by
                  rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]; simp
                have hr : (lv ++ [lookupCell srow] ++ [rr])[lv.length + 1]? = some rr := by
                  rw [List.append_assoc, List.getElem?_append_right (Nat.le_succ _)]
                  simp [Nat.add_sub_cancel_left]
                rw [hs, Option.some.injEq] at hrs
                rw [hr, Option.some.injEq] at hrr
                subst hr1; subst hrs; subst hrr
                refine ⟨fun i hi => ?_, fun c hc => ?_⟩
                · exact (magicRow_mk tk.length sk r hnd i hi).trans (by simp [sk, hi])
                · exact (magicRow_target tk.length sk r ("t." ++ c) (by simp [stripTargetPrefix, String.data_append])).trans (hagree c hc),
              by rw [← hlv, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]; simp,
              by rw [← hlv, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_succ _)]; simp [Nat.add_sub_cancel_left]⟩
          · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha; subst hb; simp; omega
        constructor
        · intro lv₁ hlv₁
          simp only [accMid1, evalFroms, evalItem, evalKeyFilters, evalRecTrailKeyFiltered,
            List.isEmpty_nil, ↓reduceIte, List.mem_flatMap, List.mem_map] at hlv₁
          obtain ⟨lv0, hlv0, _, ⟨_, ⟨srow, hsrow, rfl⟩, r, hr, rfl⟩, rfl⟩ := hlv₁
          have hlv0len := haccPre_len lv0 hlv0
          let sk := (List.range tk.length).map fun i => lookupCell srow ("__mk" ++ toString i)
          have hiff := recTrail_iff_reach_keyOnly hv near far tt tk hEdge sk []
          obtain ⟨rr, hrr, hagree⟩ := hiff.1 r hr
          refine ⟨lv0 ++ [lookupCell srow] ++ [rr], ?_, hmkR lv0 srow r rr hlv0len hagree⟩
          simp only [accMid2, evalFroms, evalItem, List.mem_flatMap, List.mem_map]
          refine ⟨lv0 ++ [lookupCell srow], ⟨lv0, hlv0, lookupCell srow, ⟨srow, hsrow, rfl⟩, rfl⟩, rr, ?_, rfl⟩
          have heval : evalValues db (S ++ [lv0 ++ [lookupCell srow]]) [] mkExprs = sk := by
            simp only [mkExprs]; rw [← hlv0len]; exact evalValues_mkExprs db S lv0 (lookupCell srow) tk.length
          rw [heval]; exact hrr
        · intro lv₂ hlv₂
          simp only [accMid2, evalFroms, evalItem, List.mem_flatMap, List.mem_map] at hlv₂
          obtain ⟨_, ⟨lv0, hlv0, _, ⟨srow, hsrow, rfl⟩, rfl⟩, rr, hrr, rfl⟩ := hlv₂
          have hlv0len := haccPre_len lv0 hlv0
          let sk := (List.range tk.length).map fun i => lookupCell srow ("__mk" ++ toString i)
          have heval : evalValues db (S ++ [lv0 ++ [lookupCell srow]]) [] mkExprs = sk := by
            simp only [mkExprs]; rw [← hlv0len]; exact evalValues_mkExprs db S lv0 (lookupCell srow) tk.length
          rw [heval] at hrr
          have hiff := recTrail_iff_reach_keyOnly hv near far tt tk hEdge sk []
          obtain ⟨r, hr, hagree⟩ := hiff.2 rr hrr
          refine ⟨lv0 ++ [fun c => match (List.range tk.length).find? (fun i => c == "__mk" ++ toString i) with
            | some i => sk[i]?.join | none => r c], ?_, hmkR lv0 srow r rr hlv0len hagree⟩
          simp only [accMid1, evalFroms, evalItem, evalKeyFilters, evalRecTrailKeyFiltered,
            List.isEmpty_nil, ↓reduceIte, List.mem_flatMap, List.mem_map]
          exact ⟨lv0, hlv0, _, ⟨sk, ⟨srow, hsrow, rfl⟩, r, hr, rfl⟩, rfl⟩
      have specL := liftSpec S.length spec'
        (fun _ _ _ _ => Iff.rfl)
        (fun l p c hl => by simp [remapMagicKeyOnly, hl])
        (fun p c => by
          simp only [remapMagicKeyOnly, beq_self_eq_true, ↓reduceIte]
          split
          · split <;> exact ⟨_, _, rfl⟩
          · split <;> exact ⟨_, _, rfl⟩)
      have hev := evalFroms_mapCols_equiv specL (by simp [LiftRel])
        (fun lv₁ lv₂ r hR => by
          simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte] at hR ⊢
          exact ⟨hR.1, hstep lv₁ lv₂ r hR.2⟩)
        post accMid1 accMid2 hplain_post hPost
        (fun lv₁ hlv₁ => by
          obtain ⟨lv₂, hlv₂, hR⟩ := hmid.1 lv₁ hlv₁
          exact ⟨lv₂, hlv₂, by simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte]; exact ⟨by omega, hR⟩⟩)
        (fun lv₂ hlv₂ => by
          obtain ⟨lv₁, hlv₁, hR⟩ := hmid.2 lv₂ hlv₂
          exact ⟨lv₁, hlv₁, by simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte]; exact ⟨by omega, hR⟩⟩)
      refine ⟨posColPred S.length idx (fun c => isMagicKeyCol tk.length c || isTargetKeyCol tk c),
        remapMagicKeyOnly S.length idx tk.length, LiftRel S.length R', specL,
        fun l p c hl => by simp [remapMagicKeyOnly, hl], hItems, rfl, ?_, ?_⟩
      · intro lv₁ hlv₁
        simp only [List.mem_filter] at hlv₁
        rw [hsplit, evalFroms_append_eq, evalFroms_append_eq] at hlv₁
        obtain ⟨lv₂, hlv₂, hR⟩ := hev.1 lv₁ hlv₁.1
        refine ⟨lv₂, ?_, hR⟩
        simp only [List.mem_filter]
        refine ⟨by rw [evalFroms_append_eq, evalFroms_append_eq]; exact hlv₂, ?_⟩
        have hf := evalValues_mapCols specL hR .nil filter hFilter
        rw [holdsAll_eq_evalValues, hf, ← holdsAll_eq_evalValues]; exact hlv₁.2
      · intro lv₂ hlv₂
        simp only [List.mem_filter] at hlv₂
        rw [evalFroms_append_eq, evalFroms_append_eq] at hlv₂
        obtain ⟨lv₁, hlv₁, hR⟩ := hev.2 lv₂ hlv₂.1
        refine ⟨lv₁, ?_, hR⟩
        simp only [List.mem_filter]
        refine ⟨by rw [hsplit, evalFroms_append_eq, evalFroms_append_eq]; exact hlv₁, ?_⟩
        have hf := evalValues_mapCols specL hR .nil filter hFilter
        rw [holdsAll_eq_evalValues, ← hf, ← holdsAll_eq_evalValues]; exact hlv₂.2
    | magicWithTable seed et near far tt tk =>
      obtain ⟨eid, tc, rfl, hEdge, hNode, hnd, hItems, hFilter, hPost⟩ := hspec
      dsimp only [applyTrailReplacement]
      let R' : Nat → Stack α → Stack α → Prop := fun d S₁ S₂ =>
        MagicWithTableRel S.length idx tk d S₁ S₂ ∧
        ∀ lv₁ lv₂, S₁[S.length]? = some lv₁ → S₂[S.length]? = some lv₂ →
          lv₁.length + 2 = lv₂.length ∧ idx < lv₁.length
      have spec' : MapColsSpec db none
          (posColPred S.length idx (fun c => isMagicKeyCol tk.length c || isTargetCol c))
          (remapMagicWithTable S.length idx tk.length) R' :=
        { push := fun d S₁ S₂ lv h hne => ⟨(magicWithTable_spec db S.length idx tk).push d S₁ S₂ lv h.1 hne, fun lv₁ lv₂ h1 h2 => by
            rw [List.getElem?_append_left h.1.2.1] at h1
            rw [List.getElem?_append_left (by have := h.1.1; have := h.1.2.1; omega)] at h2
            exact h.2 lv₁ lv₂ h1 h2⟩
          onStop := fun _ _ _ _ h => by cases h
          onCol := fun d S₁ S₂ g1 g2 l p c h hg hp =>
            (magicWithTable_spec db S.length idx tk).onCol d S₁ S₂ g1 g2 l p c h.1
              (forall2_imp (fun _ _ hr => hr.1) hg) hp }
      have hstep : ∀ lv₁ lv₂ r, R' (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]) →
          R' (S.length + 1) (S ++ [lv₁ ++ [r]]) (S ++ [lv₂ ++ [r]]) := by
        intro lv₁ lv₂ r ⟨hR, hlen⟩
        obtain ⟨_, _, _, hlv⟩ := hR
        obtain ⟨hltp, hgtp, hmk, his1, his2⟩ := hlv lv₁ lv₂ (by simp) (by simp)
        obtain ⟨hlenEq, hidx⟩ := hlen lv₁ lv₂ (by simp) (by simp)
        refine ⟨⟨by simp, by simp, hstack_other _ _, fun la lb ha hb => ?_⟩, fun la lb ha hb => ?_⟩
        · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha; subst hb
          refine ⟨fun p hp => by rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]; exact hltp p hp,
            fun p hp => by
              rw [hget_snoc, hget_snoc]
              by_cases h1 : p < lv₁.length
              · simp [h1, show p + 2 < lv₂.length by omega, hgtp p hp]
              · by_cases h2 : p = lv₁.length
                · have h1' : ¬(p + 2 < lv₂.length) := by omega
                  have h2' : p + 2 = lv₂.length := by omega
                  rw [if_neg h1, if_pos h2, if_neg h1', if_pos h2']
                · have h1' : ¬(p + 2 < lv₂.length) := by omega
                  have h2' : ¬(p + 2 = lv₂.length) := by omega
                  rw [if_neg h1, if_neg h2, if_neg h1', if_neg h2'],
            fun r₁ rs tr hr1 hrs htr => by
              have hidx2 : idx < lv₂.length := by omega
              have hidx3 : idx + 2 < lv₂.length := by omega
              rw [List.getElem?_append_left hidx] at hr1
              rw [List.getElem?_append_left hidx2] at hrs
              rw [List.getElem?_append_left hidx3] at htr
              exact hmk r₁ rs tr hr1 hrs htr,
            by
              have hidx2 : idx < lv₂.length := by omega
              simp [List.getElem?_append_left hidx, List.getElem?_append_left hidx2, his1],
            by
              have hidx3 : idx + 2 < lv₂.length := by omega
              simp [List.getElem?_append_left hidx, List.getElem?_append_left hidx3, his2]⟩
        · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha; subst hb; simp; omega
      let mkExprs := (List.range tk.length).map fun i => Expr.col S.length idx ("__mk" ++ toString i)
      let accMid1 := evalFroms db S [.item (.magicRecTrail seed et near far eid tt tk tc 1 [])] accPre
      let accMid2Raw := evalFroms db S [.item (.derived seed), .item (.reach et near far tt tk mkExprs), .item (.table tt)] accPre
      let accMid2 := accMid2Raw.filter (checkKeyEqAt (idx + 1) (idx + 2) tk)
      have hmid2_len : ∀ lv ∈ accMid2Raw, idx + 1 < lv.length ∧ idx + 2 < lv.length := by
        intro lv hlv
        simp only [accMid2Raw, evalFroms, List.mem_flatMap, List.mem_map] at hlv
        obtain ⟨_, ⟨_, ⟨lv0, hlv0, _, _, rfl⟩, _, _, rfl⟩, _, _, rfl⟩ := hlv
        have := haccPre_len lv0 hlv0; simp; omega
      have hmid :
          (∀ lv₁ ∈ accMid1, ∃ lv₂ ∈ accMid2, R' (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) ∧
          (∀ lv₂ ∈ accMid2, ∃ lv₁ ∈ accMid1, R' (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂])) := by
        have hmkR : ∀ (lv : Level α) (srow : OutRow α) (rr tr : Row α), lv.length = idx →
            let sk := (List.range tk.length).map fun i => lookupCell srow ("__mk" ++ toString i)
            let mrow : Row α := fun c =>
              match (List.range tk.length).find? (fun i => c == "__mk" ++ toString i) with
              | some i => sk[i]?.join | none => tagTargetRow tr c
            R' (S.length + 1) (S ++ [lv ++ [mrow]]) (S ++ [lv ++ [lookupCell srow] ++ [rr] ++ [tr]]) := by
          intro lv srow rr tr hlv sk mrow
          refine ⟨⟨by simp, by simp, hstack_other _ _, fun la lb ha hb => ?_⟩, fun la lb ha hb => ?_⟩
          · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha; subst hb
            have hcat : lv ++ [lookupCell srow] ++ [rr] ++ [tr] = lv ++ [lookupCell srow, rr, tr] := by
              simp [List.append_assoc]
            rw [hcat]
            refine ⟨fun p hp => by rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)],
              fun p hp => by rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)],
              fun r₁ rs tr' hr1 hrs htr => by
                rw [← hlv] at hr1 hrs htr
                simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.some.injEq] at hr1 hrs
                have htr' : (lv ++ [lookupCell srow, rr, tr])[lv.length + 2]? = some tr := by
                  rw [List.getElem?_append_right (Nat.le_add_right _ 2)]
                  simp [Nat.add_sub_cancel_left]
                rw [htr', Option.some.injEq] at htr
                subst hr1; subst hrs; subst htr
                refine ⟨fun i hi => ?_, fun c rest hstrip => ?_⟩
                · exact (magicRow_mk tk.length sk (tagTargetRow tr) hnd i hi).trans (by simp [sk, hi])
                · exact (magicRow_target tk.length sk (tagTargetRow tr) c (by simp [hstrip])).trans (tagTargetRow_strip hstrip),
              by rw [← hlv, List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]; simp,
              by rw [← hlv, List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_add_right _ 2)]; simp [Nat.add_sub_cancel_left]⟩
          · simp only [List.getElem?_append_right (Nat.le_refl S.length), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at ha hb
            subst ha; subst hb; simp; omega
        constructor
        · intro lv₁ hlv₁
          simp only [accMid1, evalFroms, evalItem, evalKeyFilters, evalRecTrailKeyFiltered,
            List.isEmpty_nil, ↓reduceIte, List.mem_flatMap, List.mem_map] at hlv₁
          obtain ⟨lv0, hlv0, _, ⟨_, ⟨srow, hsrow, rfl⟩, r, hr, rfl⟩, rfl⟩ := hlv₁
          have hlv0len := haccPre_len lv0 hlv0
          let sk := (List.range tk.length).map fun i => lookupCell srow ("__mk" ++ toString i)
          have hiff := recTrail_iff_reach_join hv near far hEdge hNode sk []
          obtain ⟨rr, hrr, tr, htr, rfl, hkeq⟩ := hiff.1 r hr
          refine ⟨lv0 ++ [lookupCell srow] ++ [rr] ++ [tr], ?_, hmkR lv0 srow rr tr hlv0len⟩
          simp only [accMid2, List.mem_filter]
          refine ⟨?_, ?_⟩
          · simp only [accMid2Raw, evalFroms, evalItem, List.mem_flatMap, List.mem_map]
            refine ⟨lv0 ++ [lookupCell srow] ++ [rr],
              ⟨lv0 ++ [lookupCell srow], ⟨lv0, hlv0, lookupCell srow, ⟨srow, hsrow, rfl⟩, rfl⟩, rr, ?_, rfl⟩,
              tr, htr, rfl⟩
            have heval : evalValues db (S ++ [lv0 ++ [lookupCell srow]]) [] mkExprs = sk := by
              simp only [mkExprs]; rw [← hlv0len]; exact evalValues_mkExprs db S lv0 (lookupCell srow) tk.length
            rw [heval]; exact hrr
          · have hcat : lv0 ++ [lookupCell srow] ++ [rr] ++ [tr] = lv0 ++ [lookupCell srow, rr, tr] := by
              simp [List.append_assoc]
            rw [hcat, ← hlv0len]
            have h1 : (lv0 ++ [lookupCell srow, rr, tr])[lv0.length + 1]? = some rr := by
              rw [List.getElem?_append_right (Nat.le_succ _)]; simp [Nat.add_sub_cancel_left]
            have h2 : (lv0 ++ [lookupCell srow, rr, tr])[lv0.length + 2]? = some tr := by
              rw [List.getElem?_append_right (Nat.le_add_right _ 2)]; simp [Nat.add_sub_cancel_left]
            simp [checkKeyEqAt, h1, h2, hkeq]
        · intro lv₂ hlv₂
          simp only [accMid2, accMid2Raw, List.mem_filter, evalFroms, evalItem,
            List.mem_flatMap, List.mem_map] at hlv₂
          obtain ⟨⟨_, ⟨_, ⟨lv0, hlv0, _, ⟨srow, hsrow, rfl⟩, rfl⟩, rr, hrr, rfl⟩, tr, htr, rfl⟩, hchk⟩ := hlv₂
          have hlv0len := haccPre_len lv0 hlv0
          let sk := (List.range tk.length).map fun i => lookupCell srow ("__mk" ++ toString i)
          have heval : evalValues db (S ++ [lv0 ++ [lookupCell srow]]) [] mkExprs = sk := by
            simp only [mkExprs]; rw [← hlv0len]; exact evalValues_mkExprs db S lv0 (lookupCell srow) tk.length
          rw [heval] at hrr
          have hcat : lv0 ++ [lookupCell srow] ++ [rr] ++ [tr] = lv0 ++ [lookupCell srow, rr, tr] := by
            simp [List.append_assoc]
          rw [hcat, ← hlv0len] at hchk
          have h1 : (lv0 ++ [lookupCell srow, rr, tr])[lv0.length + 1]? = some rr := by
            rw [List.getElem?_append_right (Nat.le_succ _)]; simp [Nat.add_sub_cancel_left]
          have h2 : (lv0 ++ [lookupCell srow, rr, tr])[lv0.length + 2]? = some tr := by
            rw [List.getElem?_append_right (Nat.le_add_right _ 2)]; simp [Nat.add_sub_cancel_left]
          simp only [checkKeyEqAt, h1, h2] at hchk
          have hiff := recTrail_iff_reach_join hv near far hEdge hNode sk []
          have hr := hiff.2 rr hrr tr htr hchk
          refine ⟨lv0 ++ [fun c => match (List.range tk.length).find? (fun i => c == "__mk" ++ toString i) with
            | some i => sk[i]?.join | none => tagTargetRow tr c], ?_, hmkR lv0 srow rr tr hlv0len⟩
          simp only [accMid1, evalFroms, evalItem, evalKeyFilters, evalRecTrailKeyFiltered,
            List.isEmpty_nil, ↓reduceIte, List.mem_flatMap, List.mem_map]
          exact ⟨lv0, hlv0, _, ⟨sk, ⟨srow, hsrow, rfl⟩, tagTargetRow tr, hr, rfl⟩, rfl⟩
      have hplain_post' : allPlainItems (fromsMapCols (some S.length) (remapMagicWithTable S.length idx tk.length) S.length post) = true :=
        allPlainItems_fromsMapCols _ _ _ post hplain_post
      have specL := liftSpec S.length spec'
        (fun _ _ _ _ => Iff.rfl)
        (fun l p c hl => by simp [remapMagicWithTable, hl])
        (fun p c => by
          simp only [remapMagicWithTable, beq_self_eq_true, ↓reduceIte]
          split
          · split
            · exact ⟨_, _, rfl⟩
            · cases stripTargetPrefix c <;> exact ⟨_, _, rfl⟩
          · split <;> exact ⟨_, _, rfl⟩)
      have hev := evalFroms_mapCols_equiv specL (by simp [LiftRel])
        (fun lv₁ lv₂ r hR => by
          simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte] at hR ⊢
          exact ⟨hR.1, hstep lv₁ lv₂ r hR.2⟩)
        post accMid1 accMid2 hplain_post hPost
        (fun lv₁ hlv₁ => by
          obtain ⟨lv₂, hlv₂, hR⟩ := hmid.1 lv₁ hlv₁
          exact ⟨lv₂, hlv₂, by simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte]; exact ⟨by omega, hR⟩⟩)
        (fun lv₂ hlv₂ => by
          obtain ⟨lv₁, hlv₁, hR⟩ := hmid.2 lv₂ hlv₂
          exact ⟨lv₁, hlv₁, by simp only [LiftRel, Nat.add_one_ne_self, ↓reduceIte]; exact ⟨by omega, hR⟩⟩)
      refine ⟨posColPred S.length idx (fun c => isMagicKeyCol tk.length c || isTargetCol c),
        remapMagicWithTable S.length idx tk.length, LiftRel S.length R', specL,
        fun l p c hl => by simp [remapMagicWithTable, hl], hItems, rfl, ?_, ?_⟩
      · intro lv₁ hlv₁
        simp only [List.mem_filter] at hlv₁
        rw [hsplit, evalFroms_append_eq, evalFroms_append_eq] at hlv₁
        obtain ⟨lv₂, hlv₂, hR⟩ := hev.1 lv₁ hlv₁.1
        have hlv₂' : lv₂ ∈ (evalFroms db S (fromsMapCols (some S.length) (remapMagicWithTable S.length idx tk.length) S.length post)
            accMid2Raw).filter (checkKeyEqAt (idx + 1) (idx + 2) tk) := by
          rw [evalFroms_filter_checkKeyEq db S (idx + 1) (idx + 2) tk _ _ hplain_post' hmid2_len]
          exact hlv₂
        simp only [List.mem_filter] at hlv₂'
        refine ⟨lv₂, ?_, hR⟩
        simp only [List.mem_filter, holdsAll_append, Bool.and_eq_true]
        have hlv₂_len := evalFroms_allPlain_ge db S _ _ (idx + 3) hplain_post'
          (fun x hx => by have := hmid2_len x hx; omega) lv₂ hlv₂'.1
        refine ⟨by rw [evalFroms_append_eq, evalFroms_append_eq]; exact hlv₂'.1, ?_, ?_⟩
        · rw [holdsAll_reachTargetKeyEqs_eq_check db S (idx + 1) (idx + 2) tk lv₂ (by omega) (by omega)]
          exact hlv₂'.2
        · have hf := evalValues_mapCols specL hR .nil filter hFilter
          rw [holdsAll_eq_evalValues, hf, ← holdsAll_eq_evalValues]; exact hlv₁.2
      · intro lv₂ hlv₂
        simp only [List.mem_filter, holdsAll_append, Bool.and_eq_true] at hlv₂
        rw [evalFroms_append_eq, evalFroms_append_eq] at hlv₂
        have hlv₂_len := evalFroms_allPlain_ge db S _ _ (idx + 3) hplain_post'
          (fun x hx => by have := hmid2_len x hx; omega) lv₂ hlv₂.1
        have hchk : checkKeyEqAt (idx + 1) (idx + 2) tk lv₂ = true := by
          rw [← holdsAll_reachTargetKeyEqs_eq_check db S (idx + 1) (idx + 2) tk lv₂ (by omega) (by omega)]
          exact hlv₂.2.1
        have hmem2 : lv₂ ∈ evalFroms db S (fromsMapCols (some S.length) (remapMagicWithTable S.length idx tk.length) S.length post) accMid2 := by
          rw [← evalFroms_filter_checkKeyEq db S (idx + 1) (idx + 2) tk _ _ hplain_post' hmid2_len]
          exact List.mem_filter.mpr ⟨hlv₂.1, hchk⟩
        obtain ⟨lv₁, hlv₁, hR⟩ := hev.2 lv₂ hmem2
        refine ⟨lv₁, ?_, hR⟩
        simp only [List.mem_filter]
        refine ⟨by rw [hsplit, evalFroms_append_eq, evalFroms_append_eq]; exact hlv₁, ?_⟩
        have hf := evalValues_mapCols specL hR .nil filter hFilter
        rw [holdsAll_eq_evalValues, ← hf, ← holdsAll_eq_evalValues]; exact hlv₂.2.2

/-! ## Proof of Part 2: `reachCountDistinct_sound` -/

/-- Two `Nodup` lists with the same membership are permutations of each other. -/
private theorem perm_of_nodup_mem_iff {β : Type} [DecidableEq β] :
    ∀ {l₁ l₂ : List β}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂
  | [], l₂, _, _, hmem => by
    cases l₂ with
    | nil => exact .refl []
    | cons y _ => exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | x :: xs, l₂, h1, h2, hmem => by
    rw [List.nodup_cons] at h1
    have hx : x ∈ l₂ := (hmem x).mp List.mem_cons_self
    have hperm : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hx
    have h2' : (l₂.erase x).Nodup := h2.erase x
    have hmem' : ∀ y, y ∈ xs ↔ y ∈ l₂.erase x := by
      intro y
      constructor
      · intro hy
        have hne : y ≠ x := fun h => h1.1 (h ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr ((hmem y).mp (List.mem_cons_of_mem x hy))
      · intro hy
        have hne : y ≠ x := by
          intro heq; subst heq
          exact (List.nodup_cons.mp (hperm.nodup_iff.mp h2)).1 hy
        have hy2 : y ∈ l₂ := List.mem_of_mem_erase hy
        rcases List.mem_cons.mp ((hmem y).mpr hy2) with rfl | hxs
        · exact absurd rfl hne
        · exact hxs
    exact ((perm_of_nodup_mem_iff h1.2 h2' hmem').cons x).trans hperm.symm

/-- `uniqueBy id` of two lists with the same membership are permutations (hence equal length). -/
private theorem uniqueBy_perm_of_mem_iff {β : Type} [DecidableEq β] {l₁ l₂ : List β}
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : (uniqueBy id l₁).Perm (uniqueBy id l₂) :=
  perm_of_nodup_mem_iff (uniqueBy_id_nodup l₁) (uniqueBy_id_nodup l₂) fun x => by
    rw [mem_uniqueBy_id, mem_uniqueBy_id, hmem]

mutual
private theorem evalExpr_countDistinctOnly {db : Tables α} {S : Stack α}
    {pred : Nat → Nat → String → Bool} {f : Nat → Nat → String → Expr}
    {R : Nat → Stack α → Stack α → Prop}
    (spec : MapColsSpec db (some S.length) pred f R)
    (hf : ∀ l p c, l ≠ S.length → f l p c = .col l p c)
    {grp₁ grp₂ : List (Level α)}
    (h12 : ∀ lv₁ ∈ grp₁, ∃ lv₂ ∈ grp₂, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]))
    (h21 : ∀ lv₂ ∈ grp₂, ∃ lv₁ ∈ grp₁, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]))
    (rep₁ rep₂ : Level α) :
    ∀ e : Expr,
      isCountDistinctOnlyExpr S.length e = true →
      Expr.allCols (some S.length) pred (S.length + 1) e = true →
      evalExpr db (S ++ [rep₂]) grp₂ (Expr.mapCols (some S.length) f (S.length + 1) e) =
        evalExpr db (S ++ [rep₁]) grp₁ e
  | .col l p c, hcd, _ => by
    simp only [isCountDistinctOnlyExpr, bne_iff_ne] at hcd
    simp only [Expr.mapCols, hf l p c hcd, evalExpr, lookupCol]
    by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  | .lit _, _, _ => rfl
  | .cmp _ a b, hcd, hall => by
    simp only [isCountDistinctOnlyExpr, Bool.and_eq_true] at hcd
    simp only [Expr.allCols, Bool.and_eq_true] at hall
    simp only [Expr.mapCols, evalExpr,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ a hcd.1 hall.1,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ b hcd.2 hall.2]
  | .arith _ a b, hcd, hall => by
    simp only [isCountDistinctOnlyExpr, Bool.and_eq_true] at hcd
    simp only [Expr.allCols, Bool.and_eq_true] at hall
    simp only [Expr.mapCols, evalExpr,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ a hcd.1 hall.1,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ b hcd.2 hall.2]
  | .and a b, hcd, hall => by
    simp only [isCountDistinctOnlyExpr, Bool.and_eq_true] at hcd
    simp only [Expr.allCols, Bool.and_eq_true] at hall
    simp only [Expr.mapCols, evalExpr,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ a hcd.1 hall.1,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ b hcd.2 hall.2]
  | .or a b, hcd, hall => by
    simp only [isCountDistinctOnlyExpr, Bool.and_eq_true] at hcd
    simp only [Expr.allCols, Bool.and_eq_true] at hall
    simp only [Expr.mapCols, evalExpr,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ a hcd.1 hall.1,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ b hcd.2 hall.2]
  | .not a, hcd, hall => by
    simp only [isCountDistinctOnlyExpr] at hcd; simp only [Expr.allCols] at hall
    simp only [Expr.mapCols, evalExpr,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ a hcd hall]
  | .isNull a, hcd, hall => by
    simp only [isCountDistinctOnlyExpr] at hcd; simp only [Expr.allCols] at hall
    simp only [Expr.mapCols, evalExpr,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ a hcd hall]
  | .isNotNull a, hcd, hall => by
    simp only [isCountDistinctOnlyExpr] at hcd; simp only [Expr.allCols] at hall
    simp only [Expr.mapCols, evalExpr,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ a hcd hall]
  | .size a, hcd, hall => by
    simp only [isCountDistinctOnlyExpr] at hcd; simp only [Expr.allCols] at hall
    simp only [Expr.mapCols, evalExpr,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ a hcd hall]
  | .abs a, hcd, hall => by
    simp only [isCountDistinctOnlyExpr] at hcd; simp only [Expr.allCols] at hall
    simp only [Expr.mapCols, evalExpr,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ a hcd hall]
  | .strPred _ a b, hcd, hall => by
    simp only [isCountDistinctOnlyExpr, Bool.and_eq_true] at hcd
    simp only [Expr.allCols, Bool.and_eq_true] at hall
    simp only [Expr.mapCols, evalExpr,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ a hcd.1 hall.1,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ b hcd.2 hall.2]
  | .fn name xs, hcd, hall => by
    simp only [isCountDistinctOnlyExpr] at hcd; simp only [Expr.allCols] at hall
    simp only [Expr.mapCols, evalExpr,
      evalValues_countDistinctOnly spec hf h12 h21 rep₁ rep₂ xs hcd hall]
  | .array xs, hcd, hall => by
    simp only [isCountDistinctOnlyExpr] at hcd; simp only [Expr.allCols] at hall
    simp only [Expr.mapCols, evalExpr,
      evalValues_countDistinctOnly spec hf h12 h21 rep₁ rep₂ xs hcd hall]
  | .caseWhen arms d, hcd, hall => by
    simp only [isCountDistinctOnlyExpr, Bool.and_eq_true] at hcd
    simp only [Expr.allCols, Bool.and_eq_true] at hall
    simp only [Expr.mapCols, evalExpr,
      evalArms_countDistinctOnly spec hf h12 h21 rep₁ rep₂ arms hcd.1 hall.1,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ d hcd.2 hall.2]
  | .agg .countDistinct a, _, hall => by
    simp only [Expr.allCols] at hall
    simp only [Expr.mapCols, evalExpr, List.dropLast_concat, aggCells]
    congr 2
    apply (uniqueBy_perm_of_mem_iff _).length_eq
    intro v
    simp only [List.mem_filterMap, List.mem_map, id_eq]
    constructor
    · rintro ⟨_, ⟨lv₂, hlv₂, rfl⟩, hv⟩
      obtain ⟨lv₁, hlv₁, hR⟩ := h21 lv₂ hlv₂
      refine ⟨evalExpr db (S ++ [lv₁]) [] a, ⟨lv₁, hlv₁, rfl⟩, ?_⟩
      rw [← evalExpr_mapCols spec hR .nil a hall]; exact hv
    · rintro ⟨_, ⟨lv₁, hlv₁, rfl⟩, hv⟩
      obtain ⟨lv₂, hlv₂, hR⟩ := h12 lv₁ hlv₁
      refine ⟨evalExpr db (S ++ [lv₂]) [] (Expr.mapCols (some S.length) f (S.length + 1) a),
        ⟨lv₂, hlv₂, rfl⟩, ?_⟩
      rw [evalExpr_mapCols spec hR .nil a hall]; exact hv
  | .countStar, hcd, _ | .agg .countStar _, hcd, _ | .agg .count _, hcd, _
  | .agg .sum _, hcd, _ | .agg .avg _, hcd, _ | .agg .min _, hcd, _
  | .agg .max _, hcd, _ | .agg .collect _, hcd, _ | .agg .collectDistinct _, hcd, _
  | .agg .collectList _, hcd, _ | .exists _, hcd, _ | .sub _, hcd, _ => by
    simp [isCountDistinctOnlyExpr] at hcd

private theorem evalValues_countDistinctOnly {db : Tables α} {S : Stack α}
    {pred : Nat → Nat → String → Bool} {f : Nat → Nat → String → Expr}
    {R : Nat → Stack α → Stack α → Prop}
    (spec : MapColsSpec db (some S.length) pred f R)
    (hf : ∀ l p c, l ≠ S.length → f l p c = .col l p c)
    {grp₁ grp₂ : List (Level α)}
    (h12 : ∀ lv₁ ∈ grp₁, ∃ lv₂ ∈ grp₂, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]))
    (h21 : ∀ lv₂ ∈ grp₂, ∃ lv₁ ∈ grp₁, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]))
    (rep₁ rep₂ : Level α) :
    ∀ xs : List Expr,
      isCountDistinctOnlyExprs S.length xs = true →
      exprsAllCols (some S.length) pred (S.length + 1) xs = true →
      evalValues db (S ++ [rep₂]) grp₂ (exprsMapCols (some S.length) f (S.length + 1) xs) =
        evalValues db (S ++ [rep₁]) grp₁ xs
  | [], _, _ => rfl
  | x :: rest, hcd, hall => by
    simp only [isCountDistinctOnlyExprs, Bool.and_eq_true] at hcd
    simp only [exprsAllCols, Bool.and_eq_true] at hall
    simp only [exprsMapCols, evalValues,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ x hcd.1 hall.1,
      evalValues_countDistinctOnly spec hf h12 h21 rep₁ rep₂ rest hcd.2 hall.2]

private theorem evalArms_countDistinctOnly {db : Tables α} {S : Stack α}
    {pred : Nat → Nat → String → Bool} {f : Nat → Nat → String → Expr}
    {R : Nat → Stack α → Stack α → Prop}
    (spec : MapColsSpec db (some S.length) pred f R)
    (hf : ∀ l p c, l ≠ S.length → f l p c = .col l p c)
    {grp₁ grp₂ : List (Level α)}
    (h12 : ∀ lv₁ ∈ grp₁, ∃ lv₂ ∈ grp₂, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]))
    (h21 : ∀ lv₂ ∈ grp₂, ∃ lv₁ ∈ grp₁, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]))
    (rep₁ rep₂ : Level α) :
    ∀ arms : List (Expr × Expr),
      isCountDistinctOnlyArms S.length arms = true →
      armsAllCols (some S.length) pred (S.length + 1) arms = true →
      evalArms db (S ++ [rep₂]) grp₂ (armsMapCols (some S.length) f (S.length + 1) arms) =
        evalArms db (S ++ [rep₁]) grp₁ arms
  | [], _, _ => rfl
  | (c, v) :: rest, hcd, hall => by
    simp only [isCountDistinctOnlyArms, Bool.and_eq_true] at hcd
    simp only [armsAllCols, Bool.and_eq_true] at hall
    simp only [armsMapCols, evalArms,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ c hcd.1.1 hall.1.1,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ v hcd.1.2 hall.1.2,
      evalArms_countDistinctOnly spec hf h12 h21 rep₁ rep₂ rest hcd.2 hall.2]
end

private theorem evalItems_countDistinctOnly {db : Tables α} {S : Stack α}
    {pred : Nat → Nat → String → Bool} {f : Nat → Nat → String → Expr}
    {R : Nat → Stack α → Stack α → Prop}
    (spec : MapColsSpec db (some S.length) pred f R)
    (hf : ∀ l p c, l ≠ S.length → f l p c = .col l p c)
    {grp₁ grp₂ : List (Level α)}
    (h12 : ∀ lv₁ ∈ grp₁, ∃ lv₂ ∈ grp₂, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]))
    (h21 : ∀ lv₂ ∈ grp₂, ∃ lv₁ ∈ grp₁, R (S.length + 1) (S ++ [lv₁]) (S ++ [lv₂]))
    (rep₁ rep₂ : Level α) :
    ∀ items : List (Expr × String),
      items.all (fun p => isCountDistinctOnlyExpr S.length p.1) = true →
      itemsAllCols (some S.length) pred (S.length + 1) items = true →
      evalItems db (S ++ [rep₂]) grp₂ (itemsMapCols (some S.length) f (S.length + 1) items) =
        evalItems db (S ++ [rep₁]) grp₁ items
  | [], _, _ => rfl
  | (e, n) :: rest, hcd, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hcd
    simp only [itemsAllCols, Bool.and_eq_true] at hall
    simp only [itemsMapCols, evalItems,
      evalExpr_countDistinctOnly spec hf h12 h21 rep₁ rep₂ e hcd.1 hall.1,
      evalItems_countDistinctOnly spec hf h12 h21 rep₁ rep₂ rest hcd.2 hall.2]

theorem evalSelect_reachCountDistinctSelect {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) : ∀ q : Select,
      evalSelect db S (reachCountDistinctSelect m S.length q) = evalSelect db S q
  | .mk d items froms filter (some []) ord off lim => by
    simp only [reachCountDistinctSelect]
    split
    · rename_i hcd
      cases hfind : findTrailReplacement m S.length items froms filter with
      | none => rfl
      | some p =>
        rcases p with ⟨pos, rep⟩
        dsimp only
        have heq := applyTrailReplacement_equiv hv S d items froms filter (some []) ord off lim hfind
        cases hq' : applyTrailReplacement S.length pos rep (.mk d items froms filter (some []) ord off lim) with
        | unionAll _ _ _ =>
          cases rep <;> simp [applyTrailReplacement] at hq'
        | mk d' items' froms' filter' grp' ord' off' lim' =>
          have hmeta : d' = d ∧ grp' = some [] ∧ ord' = ord ∧ off' = off ∧ lim' = lim := by
            cases rep <;> simp [applyTrailReplacement] at hq' <;>
              obtain ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩ := hq' <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hmeta
          dsimp only at heq
          rw [hq'] at heq
          obtain ⟨pred, f, R, spec, hf, hall, rfl, h12, h21⟩ := heq
          simp only [evalSelect, List.map_cons, List.map_nil]
          rw [evalItems_countDistinctOnly spec hf h12 h21 _ _ items hcd hall]
    · rfl
  | .mk _ _ _ _ none _ _ _ => rfl
  | .mk _ _ _ _ (some (_ :: _)) _ _ _ => rfl
  | .unionAll _ _ _ => rfl

/-- **`reachCountDistinct_sound`**: replacing `*1..` trails with deduplicated
reachability inside global `COUNT(DISTINCT ...)` queries preserves `evalQuery db`
exactly on every `ValidDb m db`. -/
theorem reachCountDistinct_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Query) :
    evalQuery db (reachCountDistinct m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => evalSelect_reachCountDistinctSelect hv S q) [] q

/-! ## Proof of Part 3: `reachDistinctTop_preRows` -/

private theorem preRows_derived_perm_rd (db : Tables α)
    (d : Bool) (items : List (Expr × String)) (filter : List Expr)
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    {inner₁ inner₂ : Select}
    (hp : (evalSelect db [] inner₁).Perm (evalSelect db [] inner₂)) :
    (preRows db [] (.mk d items [.item (.derived inner₁)] filter none ord off lim)).Perm
      (preRows db [] (.mk d items [.item (.derived inner₂)] filter none ord off lim)) := by
  simp only [preRows, evalFroms, evalItem, List.flatMap_singleton, List.nil_append, List.map_map]
  have hf : ((evalSelect db [] inner₁).map fun r => [lookupCell r]).Perm
      ((evalSelect db [] inner₂).map fun r => [lookupCell r]) := hp.map _
  have hkept := hf.filter (fun lv => holdsAll db [lv] filter)
  have hout := hkept.map (fun lv => evalItems db [lv] [lv] items)
  cases d
  · exact hout
  · exact uniqueBy_id_perm hout

theorem reachDistinctSelect_preRows {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Select) :
    (preRows db [] (reachDistinctSelect m q)).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (reachDistinctSelect m q) rows = finishRows q rows := by
  cases q with
  | unionAll _ _ _ => exact ⟨.refl _, fun _ => rfl⟩
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => exact ⟨.refl _, fun _ => rfl⟩
    | true =>
      cases grp with
      | some _ => exact ⟨.refl _, fun _ => rfl⟩
      | none =>
        simp only [reachDistinctSelect]
        cases hfind : findTrailReplacement m 0 items froms filter with
        | none => exact ⟨.refl _, fun _ => rfl⟩
        | some p =>
          rcases p with ⟨pos, rep⟩
          dsimp only
          have heq := applyTrailReplacement_equiv hv [] true items froms filter none ord off lim hfind
          cases hq' : applyTrailReplacement 0 pos rep (.mk true items froms filter none ord off lim) with
          | unionAll _ _ _ =>
            cases rep <;> simp [applyTrailReplacement] at hq'
          | mk d' items' froms' filter' grp' ord' off' lim' =>
            have hmeta : d' = true ∧ grp' = none ∧ ord' = ord ∧ off' = off ∧ lim' = lim := by
              cases rep <;> simp [applyTrailReplacement] at hq' <;>
                obtain ⟨rfl, _, _, _, rfl, rfl, rfl, rfl⟩ := hq' <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hmeta
            simp only [List.length_nil] at heq
            rw [hq'] at heq
            obtain ⟨pred, f, R, spec, _, hall, rfl, h12, h21⟩ := heq
            refine ⟨?_, fun _ => rfl⟩
            simp only [preRows, ↓reduceIte]
            apply uniqueBy_perm_of_mem_iff
            intro row
            simp only [List.mem_map]
            constructor
            · rintro ⟨_, ⟨lv₂, hlv₂, rfl⟩, rfl⟩
              obtain ⟨lv₁, hlv₁, hR⟩ := h21 lv₂ hlv₂
              refine ⟨(lv₁, [lv₁]), ⟨lv₁, hlv₁, rfl⟩, ?_⟩
              exact (evalItems_mapCols spec hR (Forall2.cons hR .nil) items hall).symm
            · rintro ⟨_, ⟨lv₁, hlv₁, rfl⟩, rfl⟩
              obtain ⟨lv₂, hlv₂, hR⟩ := h12 lv₁ hlv₁
              refine ⟨(lv₂, [lv₂]), ⟨lv₂, hlv₂, rfl⟩, ?_⟩
              exact evalItems_mapCols spec hR (Forall2.cons hR .nil) items hall

/-- **`reachDistinctTop_preRows`**: replacing `*1..` trails with deduplicated
reachability in a top-level `SELECT DISTINCT` preserves `preRows` up to `List.Perm`
and leaves `finishRows` unchanged on every `ValidDb m db`. -/
theorem reachDistinctTop_preRows {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Query) :
    (preRows db [] (reachDistinctTop m q)).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (reachDistinctTop m q) rows = finishRows q rows := by
  unfold reachDistinctTop
  split
  · rename_i d items inner filter ord off lim
    split
    · rename_i iitems ifroms ifilter _
      let inner0 : Select := .mk true iitems ifroms ifilter none [] 0 none
      let inner1 : Select := reachDistinctSelect m inner0
      obtain ⟨hpi, hfi⟩ := reachDistinctSelect_preRows hv inner0
      have hinner : (evalSelect db [] inner1).Perm (evalSelect db [] inner0) := by
        rw [← finishRows_preRows db [] inner1, ← finishRows_preRows db [] inner0, hfi]
        simp only [inner0, finishRows, window, List.drop_zero, orderRows_nil]
        exact hpi
      exact ⟨preRows_derived_perm_rd db d items filter ord off lim hinner, fun _ => rfl⟩
    · exact ⟨.refl _, fun _ => rfl⟩
  · exact reachDistinctSelect_preRows hv q

end Soundness

end CypherLean.Sql

