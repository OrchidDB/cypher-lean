import CypherLean.Sql.Traverse

/-!
# Certified Subquery-to-Window Rewrite (`WindowRewrite`)

Rewrites three common SQL patterns into single-scan partitioned window aggregates
(`Item.windowAgg`), eliminating self-joins, correlated scalar subqueries, and
top-1-per-group `NOT EXISTS` anti-joins:

1. **Self-join with grouped aggregate subquery (single or composite partition keys)**:
   ```sql
   SELECT ...
   FROM T AS a
   JOIN (SELECT k1 AS a1, ..., kn AS an, <agg> AS mAlias FROM T GROUP BY k1, ..., kn) AS b
     ON a.k1 = b.a1 AND ... AND a.kn = b.an
   WHERE ...
   ```
   becomes a single scan over `Item.windowAgg T [k1, ..., kn] winFn winAlias` with
   `a.ki IS NOT NULL` for each `ki`, `(lvl, 1, ai) ↦ (lvl, 0, ki)`, and
   `(lvl, 1, mAlias) ↦ (lvl, 0, winAlias)`.

2. **Correlated scalar aggregate subquery on the same table (single or composite keys)**:
   ```sql
   SELECT ..., (SELECT <agg> FROM T AS t2 WHERE t2.k1 = t1.k1 AND ... AND t2.kn = t1.kn)
   FROM T AS t1
   WHERE ... -- guarantees each t1.ki IS NOT NULL (including through `AND`)
   ```
   becomes a single scan over `Item.windowAgg T [k1, ..., kn] winFn winAlias`, fusing
   every identical occurrence of the correlated subquery across `items` and `filter`
   into `.col lvl 0 winAlias`.

3. **`NOT EXISTS` top-1-per-group → `MAX(v) OVER (PARTITION BY ks)` (`notExistsTop1ToWindow`)**:
   ```sql
   SELECT items
   FROM T AS t0
   WHERE NOT EXISTS (SELECT 1 FROM T AS t1 WHERE t1.k = t0.k AND t1.v > t0.v) AND ...
   ```
   (where `filter` guarantees `t0.k` and `t0.v` are non-null, and supports composite
   partition keys `ks` and either `t1.v > t0.v` or `t0.v < t1.v`) becomes a single scan
   over `Item.windowAgg T ks (some (.max, v)) winAlias`, replacing the `NOT EXISTS`
   conjunct with `t0.v = winAlias`.

Rewrites 1 & 2 are proved sound (`windowRewrite_sound`) and output-name preserving
(`windowRewrite_outputNames`). Rewrite 3 is proved sound (`notExistsTop1ToWindow_sound`)
under `MaxOrderLaws α` and output-name preserving (`notExistsTop1ToWindow_outputNames`),
all with zero `sorry`.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Shared helpers -/

/-- Boolean check that a list of strings has no duplicates. -/
def allDistinct : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

/-- Flatten nested `.and` expressions into a list of conjuncts. -/
private def flattenAndExpr : Expr → List Expr
  | .and a b => flattenAndExpr a ++ flattenAndExpr b
  | e => [e]

/-- Flatten a list of conjunct expressions by expanding any nested `.and`. -/
def flattenAndList (es : List Expr) : List Expr :=
  es.flatMap flattenAndExpr

/-- Pick a fresh window column alias `"__win_0"`, `"__win_1"`, ... disjoint from `avoid`
and not referenced at `(lvl, 0, alias)` in `items` or `filter`. -/
def isWinAliasUnused (lvl : Nat) (avoid : List String) (winAlias : String)
    (items : List (Expr × String)) (filter : List Expr) : Bool :=
  avoid.all (fun k => winAlias != k) &&
  itemsAllCols none (fun l pos c => !(l == lvl && pos == 0 && c == winAlias)) 0 items &&
  exprsAllCols none (fun l pos c => !(l == lvl && pos == 0 && c == winAlias)) 0 filter

def findFreshWinAlias (lvl : Nat) (avoid : List String)
    (items : List (Expr × String)) (filter : List Expr) : Option String :=
  let rec go : Nat → Nat → Option String
    | 0, _ => none
    | fuel + 1, idx =>
      let cand := s!"__win_{idx}"
      if isWinAliasUnused lvl avoid cand items filter then some cand
      else go fuel (idx + 1)
  go 16 0

/-- Extract a window aggregate function (`none` = `COUNT(*)`, `some (fn, argCol)` = `fn(argCol)`)
from a grouped aggregate expression at level `lvl`. -/
def extractAggWinFn (lvl : Nat) : Expr → Option (Option (AggFn × String))
  | .countStar => some none
  | .agg fn (.col l 0 argCol) => if l == lvl then some (some (fn, argCol)) else none
  | _ => none

/-- True when `e` is `.col lvl 0 k`. -/
def isCol0 (lvl : Nat) (k : String) : Expr → Bool
  | .col l 0 c => l == lvl && c == k
  | _ => false

/-- True when predicate `e` can only evaluate to `true` when `(.col lvl 0 k)` is non-null.
Recurses through `.and` conjuncts. -/
def guaranteesNonNull (lvl : Nat) (k : String) : Expr → Bool
  | .isNotNull a => isCol0 lvl k a
  | .cmp _ a b => isCol0 lvl k a || isCol0 lvl k b
  | .and a b => guaranteesNonNull lvl k a || guaranteesNonNull lvl k b
  | _ => false

/-- Match a correlation equality `inner.k = outer.k` (in either operand order)
between level `lvl + 1` and level `lvl`. -/
def matchCorrEq (lvl : Nat) : Expr → Option String
  | .cmp .eq (.col l1 0 k1) (.col l2 0 k2) =>
    if (l1 == lvl + 1 && l2 == lvl && k1 == k2) ||
       (l1 == lvl && l2 == lvl + 1 && k1 == k2) then some k1
    else none
  | _ => none

/-! ## Rewrite 1: Self-join with grouped aggregate subquery → `Item.windowAgg` -/

/-- Extract a list of group-by column names `[.col lvl 0 k1, ..., .col lvl 0 kn]`. -/
def extractGroupByCols (lvl : Nat) : List Expr → Option (List String)
  | [] => some []
  | .col l 0 k :: rest =>
    if l == lvl then (extractGroupByCols lvl rest).map (k :: ·) else none
  | _ => none

/-- Match a group-by key column `.col lvl 0 k` with `k ∈ ks`. -/
def matchGroupKeyCol (lvl : Nat) (ks : List String) : Expr → Option String
  | .col l 0 k => if l == lvl && ks.contains k then some k else none
  | _ => none

/-- Parse grouped projection items into `(keyPairs, aggOpt)` where each key item
`(.col lvl 0 k, kAlias)` has `k ∈ ks` and there is at most one aggregate item. -/
def extractGroupAggAux (lvl : Nat) (ks : List String) :
    List (Expr × String) → Option (List (String × String) × Option (Option (AggFn × String) × String))
  | [] => some ([], none)
  | (e, alias) :: rest =>
    match extractGroupAggAux lvl ks rest with
    | none => none
    | some (kp, aggOpt) =>
      match matchGroupKeyCol lvl ks e with
      | some k => some ((k, alias) :: kp, aggOpt)
      | none =>
        match aggOpt, extractAggWinFn lvl e with
        | none, some wf => some (kp, some (wf, alias))
        | _, _ => none

/-- Match a grouped projection with distinct output aliases consisting of key projections
for columns in `ks` and exactly one window-compatible aggregate `(aggExpr, mAlias)`. -/
def extractGroupAgg (lvl : Nat) (ks : List String) (gItems : List (Expr × String)) :
    Option (List (String × String) × Option (AggFn × String) × String) :=
  if !allDistinct (gItems.map Prod.snd) then none
  else
    match extractGroupAggAux lvl ks gItems with
    | some (kp, some (wf, mAlias)) => some (kp, wf, mAlias)
    | _ => none

/-- Look up the base key column `k` corresponding to derived-table alias `c`. -/
def lookupKeyAlias : List (String × String) → String → Option String
  | [], _ => none
  | (k, kAlias) :: rest, c => if c == kAlias then some k else lookupKeyAlias rest c

/-- True when `e` is the join equality `t0.k = t1.kAlias` (in either operand order) at level `lvl`. -/
def isJoinEq (lvl : Nat) (k kAlias : String) : Expr → Bool
  | .cmp .eq (.col l1 p1 c1) (.col l2 p2 c2) =>
    (l1 == lvl && p1 == 0 && c1 == k && l2 == lvl && p2 == 1 && c2 == kAlias) ||
    (l1 == lvl && p1 == 1 && c1 == kAlias && l2 == lvl && p2 == 0 && c2 == k)
  | _ => false

/-- True when `e` is a join equality for some `(k, kAlias) ∈ keyPairs`. -/
def isAnyJoinEq (lvl : Nat) (keyPairs : List (String × String)) (e : Expr) : Bool :=
  keyPairs.any fun p => isJoinEq lvl p.1 p.2 e

/-- Column guard for Rewrite 1: no reference to `(lvl, 0, winAlias)`, and every reference to
`(lvl, 1, c)` is either a mapped key alias or `mAlias`. -/
def remapOk (lvl : Nat) (keyPairs : List (String × String)) (mAlias winAlias : String)
    (l pos : Nat) (c : String) : Bool :=
  if l == lvl then
    if pos == 0 then c != winAlias
    else if pos == 1 then (lookupKeyAlias keyPairs c).isSome || c == mAlias
    else true
  else true

/-- Column remapping for Rewrite 1: `(lvl, 1, kAlias) ↦ (lvl, 0, k)` and
`(lvl, 1, mAlias) ↦ (lvl, 0, winAlias)`. -/
def winRemapCol (lvl : Nat) (keyPairs : List (String × String)) (mAlias winAlias : String)
    (l pos : Nat) (c : String) : Expr :=
  if l == lvl && pos == 1 then
    match lookupKeyAlias keyPairs c with
    | some k => .col lvl 0 k
    | none => if c == mAlias then .col lvl 0 winAlias else .col l pos c
  else .col l pos c

/-- Rewrite 1: self-join with grouped aggregate subquery (single or composite keys)
→ single-scan `Item.windowAgg`. -/
def rewriteSelfJoinWindow (lvl : Nat) : Select → Option Select
  | .mk d items
      [.item (.table tbl),
       .item (.derived (.mk false gItems [.item (.table tbl2)] [] (some gKeys) [] 0 none))]
      filter none ord off lim =>
    if tbl == tbl2 then
      match extractGroupByCols lvl gKeys with
      | some ks =>
        if !ks.isEmpty then
          match extractGroupAgg lvl ks gItems with
          | some (keyPairs, winFn, mAlias) =>
            let flatFilter := flattenAndList filter
            if ks.all (fun k => keyPairs.any fun p => p.1 == k && flatFilter.any (isJoinEq lvl p.1 p.2)) then
              match findFreshWinAlias lvl ks items flatFilter with
              | some winAlias =>
                if ks.all (fun k => winAlias != k) &&
                   itemsAllCols none (remapOk lvl keyPairs mAlias winAlias) 0 items &&
                   exprsAllCols none (remapOk lvl keyPairs mAlias winAlias) 0 flatFilter then
                  let f := winRemapCol lvl keyPairs mAlias winAlias
                  let items' := itemsMapCols none f 0 items
                  let filterRem := flatFilter.filter (fun e => !isAnyJoinEq lvl keyPairs e)
                  let filter' := ks.map (fun k => .isNotNull (.col lvl 0 k)) ++
                    exprsMapCols none f 0 filterRem
                  some (.mk d items' [.item (.windowAgg tbl ks winFn winAlias)] filter' none ord off lim)
                else none
              | none => none
            else none
          | none => none
        else none
      | none => none
    else none
  | _ => none

/-! ## Rewrite 2: Correlated scalar aggregate subquery → `Item.windowAgg` -/

/-- Extract a list of correlation key columns from a list of equality conjuncts. -/
def extractCorrKeys (lvl : Nat) : List Expr → Option (List String)
  | [] => some []
  | e :: rest =>
    match matchCorrEq lvl e, extractCorrKeys lvl rest with
    | some k, some ks => some (k :: ks)
    | _, _ => none

/-- Match a correlated scalar aggregate subquery on `tbl` partitioning by `ks` (`ks ≠ []`)
at outer level `lvl`:
`SELECT <aggExpr> FROM tbl WHERE inner.k1 = outer.k1 AND ... AND inner.kn = outer.kn`
(ungrouped scalar agg, `GROUP BY ()`). -/
def matchCorrScalarAgg (lvl : Nat) (tbl : String) :
    Select → Option (List String × Option (AggFn × String))
  | .mk false [(aggExpr, _)] [.item (.table tbl2)] conds (some []) [] 0 none =>
    if tbl2 != tbl then none
    else
      let flatConds := flattenAndList conds
      if flatConds.isEmpty then none
      else
        match extractCorrKeys lvl flatConds, extractAggWinFn (lvl + 1) aggExpr with
        | some ks, some winFn => some (ks, winFn)
        | _, _ => none
  | _ => none

mutual
/-- Search an expression at the current query level (without entering nested `Select`s)
for a correlated scalar aggregate subquery whose keys are all guaranteed non-null by `filter`. -/
def findCorrSubExpr (lvl : Nat) (tbl : String) (filter : List Expr) :
    Expr → Option (List String × Option (AggFn × String))
  | .sub q =>
    match matchCorrScalarAgg lvl tbl q with
    | some (ks, wf) =>
      if !ks.isEmpty && ks.all (fun k => filter.any (guaranteesNonNull lvl k)) then some (ks, wf)
      else none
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
    List (Expr × Expr) → Option (List String × Option (AggFn × String))
  | [] => none
  | (c, v) :: rest =>
    (findCorrSubExpr lvl tbl filter c).orElse fun _ =>
    (findCorrSubExpr lvl tbl filter v).orElse fun _ =>
    findCorrSubArms lvl tbl filter rest

def findCorrSubExprs (lvl : Nat) (tbl : String) (filter : List Expr) :
    List Expr → Option (List String × Option (AggFn × String))
  | [] => none
  | e :: rest =>
    (findCorrSubExpr lvl tbl filter e).orElse fun _ => findCorrSubExprs lvl tbl filter rest
end

def findCorrSubItems (lvl : Nat) (tbl : String) (filter : List Expr) :
    List (Expr × String) → Option (List String × Option (AggFn × String))
  | [] => none
  | (e, _) :: rest =>
    (findCorrSubExpr lvl tbl filter e).orElse fun _ => findCorrSubItems lvl tbl filter rest

mutual
/-- Replace every top-level occurrence of the matching correlated scalar aggregate subquery
at level `lvl` with `.col lvl 0 winAlias`. -/
def replaceCorrSubExpr (lvl : Nat) (tbl : String) (ks : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) : Expr → Expr
  | .sub q =>
    if matchCorrScalarAgg lvl tbl q == some (ks, winFn) then .col lvl 0 winAlias
    else .sub q
  | .cmp op a b => .cmp op (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
      (replaceCorrSubExpr lvl tbl ks winFn winAlias b)
  | .arith op a b => .arith op (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
      (replaceCorrSubExpr lvl tbl ks winFn winAlias b)
  | .and a b => .and (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
      (replaceCorrSubExpr lvl tbl ks winFn winAlias b)
  | .or a b => .or (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
      (replaceCorrSubExpr lvl tbl ks winFn winAlias b)
  | .strPred op a b => .strPred op (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
      (replaceCorrSubExpr lvl tbl ks winFn winAlias b)
  | .not a => .not (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
  | .isNull a => .isNull (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
  | .isNotNull a => .isNotNull (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
  | .size a => .size (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
  | .abs a => .abs (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
  | .agg fn a => .agg fn (replaceCorrSubExpr lvl tbl ks winFn winAlias a)
  | .caseWhen arms d => .caseWhen (replaceCorrSubArms lvl tbl ks winFn winAlias arms)
      (replaceCorrSubExpr lvl tbl ks winFn winAlias d)
  | .fn name xs => .fn name (replaceCorrSubExprs lvl tbl ks winFn winAlias xs)
  | .array xs => .array (replaceCorrSubExprs lvl tbl ks winFn winAlias xs)
  | e@(.col _ _ _) | e@(.lit _) | e@.countStar | e@(.exists _) => e

def replaceCorrSubArms (lvl : Nat) (tbl : String) (ks : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (replaceCorrSubExpr lvl tbl ks winFn winAlias c, replaceCorrSubExpr lvl tbl ks winFn winAlias v) ::
      replaceCorrSubArms lvl tbl ks winFn winAlias rest

def replaceCorrSubExprs (lvl : Nat) (tbl : String) (ks : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) : List Expr → List Expr
  | [] => []
  | e :: rest => replaceCorrSubExpr lvl tbl ks winFn winAlias e ::
      replaceCorrSubExprs lvl tbl ks winFn winAlias rest
end

def replaceCorrSubItems (lvl : Nat) (tbl : String) (ks : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (replaceCorrSubExpr lvl tbl ks winFn winAlias e, n) ::
      replaceCorrSubItems lvl tbl ks winFn winAlias rest

/-- Rewrite 2: correlated scalar aggregate subquery on the same table (single or composite keys)
→ `Item.windowAgg`. Fuses all identical occurrences across `items` and `filter`. -/
def rewriteCorrSubWindow (lvl : Nat) : Select → Option Select
  | .mk d items [.item (.table tbl)] filter none ord off lim =>
    let found := (findCorrSubItems lvl tbl filter items).orElse fun _ =>
      findCorrSubExprs lvl tbl filter filter
    match found with
    | some (ks, winFn) =>
      if !ks.isEmpty && ks.all (fun k => filter.any (guaranteesNonNull lvl k)) then
        match findFreshWinAlias lvl ks items filter with
        | some winAlias =>
          if isWinAliasUnused lvl ks winAlias items filter then
            let items' := replaceCorrSubItems lvl tbl ks winFn winAlias items
            let filter' := replaceCorrSubExprs lvl tbl ks winFn winAlias filter
            some (.mk d items' [.item (.windowAgg tbl ks winFn winAlias)] filter' none ord off lim)
          else none
        | none => none
      else none
    | none => none
  | _ => none

/-! ## Combined pass (Rewrites 1 & 2) -/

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

/-! ## Rewrite 3: `NOT EXISTS` top-1-per-group → `MAX(v) OVER (PARTITION BY ks)` -/

/-- Match a strict greater-than correlation `inner.v > outer.v` or `outer.v < inner.v`
between level `lvl + 1` and level `lvl`. -/
def matchStrictGt (lvl : Nat) : Expr → Option String
  | .cmp .gt (.col l1 0 v1) (.col l2 0 v2) =>
    if l1 == lvl + 1 && l2 == lvl && v1 == v2 then some v1 else none
  | .cmp .lt (.col l1 0 v1) (.col l2 0 v2) =>
    if l1 == lvl && l2 == lvl + 1 && v1 == v2 then some v1 else none
  | _ => none

/-- Parse flattened `NOT EXISTS` inner `WHERE` conjuncts into correlation equalities `ks`
and at most one strict greater-than comparison `v`. -/
def extractTop1CondsAux (lvl : Nat) : List Expr → Option (List String × Option String)
  | [] => some ([], none)
  | e :: rest =>
    match extractTop1CondsAux lvl rest with
    | none => none
    | some (ks, vOpt) =>
      match matchCorrEq lvl e with
      | some k => some (k :: ks, vOpt)
      | none =>
        match vOpt, matchStrictGt lvl e with
        | none, some v => some (ks, some v)
        | _, _ => none

/-- Match flattened inner `WHERE` conjuncts of a top-1-per-group `NOT EXISTS` subquery:
one or more correlation equalities `ks` (`ks ≠ []`) and exactly one `inner.v > outer.v`. -/
def extractTop1Conds (lvl : Nat) (conds : List Expr) : Option (List String × String) :=
  match extractTop1CondsAux lvl conds with
  | some (ks, some v) => if ks.isEmpty then none else some (ks, v)
  | _ => none

/-- Match the inner `Select` of a top-1-per-group `NOT EXISTS` subquery on `tbl`. -/
def matchNotExistsTop1 (lvl : Nat) (tbl : String) : Select → Option (List String × String)
  | .mk false _ [.item (.table tbl2)] conds none [] 0 none =>
    if tbl2 != tbl then none
    else extractTop1Conds lvl (flattenAndList conds)
  | _ => none

/-- Match a `NOT EXISTS (...)` expression encoding top-1-per-group on `tbl`. -/
def matchNotExistsTop1Expr (lvl : Nat) (tbl : String) : Expr → Option (List String × String)
  | .not (.exists q) => matchNotExistsTop1 lvl tbl q
  | _ => none

/-- Rewrite 3: `NOT EXISTS (SELECT ... FROM tbl WHERE t1.ks = t0.ks AND t1.v > t0.v)`
→ `Item.windowAgg tbl ks (some (.max, v)) winAlias` with `t0.v = winAlias`. -/
def rewriteNotExistsTop1 (lvl : Nat) : Select → Option Select
  | .mk d items [.item (.table tbl)] filter none ord off lim =>
    let flatFilter := flattenAndList filter
    match flatFilter.findSome? (matchNotExistsTop1Expr lvl tbl) with
    | some (ks, v) =>
      if !ks.isEmpty &&
         ks.all (fun k => flatFilter.any (guaranteesNonNull lvl k)) &&
         flatFilter.any (guaranteesNonNull lvl v) then
        match findFreshWinAlias lvl (v :: ks) items flatFilter with
        | some winAlias =>
          if isWinAliasUnused lvl (v :: ks) winAlias items flatFilter then
            let filter' := flatFilter.map fun e =>
              if matchNotExistsTop1Expr lvl tbl e == some (ks, v) then
                .cmp .eq (.col lvl 0 v) (.col lvl 0 winAlias)
              else e
            some (.mk d items [.item (.windowAgg tbl ks (some (.max, v)) winAlias)] filter' none ord off lim)
          else none
        | none => none
      else none
    | none => none
  | _ => none

/-- Apply Rewrite 3 to a single `Select` node at nesting depth `lvl`. -/
def notExistsTop1Select (lvl : Nat) (q : Select) : Select :=
  match rewriteNotExistsTop1 lvl q with
  | some q' => q'
  | none => q

/-- Certified `NOT EXISTS` top-1-per-group to `MAX(...) OVER (PARTITION BY ...)` rewrite
(bottom-up over the full query). -/
def notExistsTop1ToWindow (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) notExistsTop1Select 0

/-! ## Output names preservation -/

private theorem itemsMapCols_snd (stop : Option Nat) (f : Nat → Nat → String → Expr) (d : Nat) :
    ∀ items : List (Expr × String), (itemsMapCols stop f d items).map Prod.snd = items.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (itemsMapCols_snd stop f d rest)

private theorem replaceCorrSubItems_snd (lvl : Nat) (tbl : String) (ks : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) :
    ∀ items : List (Expr × String),
      (replaceCorrSubItems lvl tbl ks winFn winAlias items).map Prod.snd = items.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (replaceCorrSubItems_snd lvl tbl ks winFn winAlias rest)

private theorem rewriteSelfJoinWindow_outputNames (lvl : Nat) (q q' : Select)
    (h : rewriteSelfJoinWindow lvl q = some q') : q'.outputNames = q.outputNames := by
  unfold rewriteSelfJoinWindow at h
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · dsimp only at h
            split at h
            · split at h
              · split at h
                · cases h; simp [Select.outputNames, itemsMapCols_snd]
                · simp at h
              · simp at h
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

private theorem rewriteNotExistsTop1_outputNames (lvl : Nat) (q q' : Select)
    (h : rewriteNotExistsTop1 lvl q = some q') : q'.outputNames = q.outputNames := by
  unfold rewriteNotExistsTop1 at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · split at h
        · split at h
          · cases h; rfl
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

private theorem notExistsTop1Select_outputNames (lvl : Nat) (q : Select) :
    (notExistsTop1Select lvl q).outputNames = q.outputNames := by
  unfold notExistsTop1Select
  cases h : rewriteNotExistsTop1 lvl q with
  | some q' => exact rewriteNotExistsTop1_outputNames lvl q q' h
  | none => rfl

theorem notExistsTop1ToWindow_outputNames (q : Query) :
    (notExistsTop1ToWindow q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ notExistsTop1Select_outputNames 0 q

/-! ## Soundness proofs -/

/-- Order laws for `Scalar.max` with respect to `Scalar.compare`:
`Scalar.compare` is antisymmetric and `Scalar.max` returns a maximal element of
any non-empty list. Holds for any linearly ordered SQL column type. -/
structure MaxOrderLaws (α : Type) [Scalar α] : Prop where
  /-- `x < y` iff `y > x`. -/
  compare_lt_iff_gt : ∀ x y : α, Scalar.compare x y = some .lt ↔ Scalar.compare y x = some .gt
  /-- If neither `x > y` nor `y > x`, then `x = y`. -/
  eq_of_not_gt : ∀ x y : α, Scalar.compare x y ≠ some .gt → Scalar.compare y x ≠ some .gt → x = y
  /-- `Scalar.max` of a non-empty list is `some m` with `m ∈ vals` and no element strictly greater. -/
  max_spec : ∀ (vals : List α), vals ≠ [] →
    ∃ m, Scalar.max vals = some m ∧ m ∈ vals ∧ ∀ w ∈ vals, Scalar.compare w m ≠ some .gt

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

/-! ### Shared helper lemmas -/

private theorem allDistinct_nodup : ∀ xs : List String, allDistinct xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, allDistinct_nodup xs h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at h
    exact Bool.noConfusion h.1

private theorem exists_none_of_all_isSome_false (r : Row α) :
    ∀ (cs : List String), cs.all (fun c => (r c).isSome) = false → ∃ c ∈ cs, r c = none
  | [], h => by simp at h
  | c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_false_iff] at h
    rcases h with hc | hcs
    · cases hr : r c with
      | none => exact ⟨c, List.mem_cons_self .., hr⟩
      | some _ => simp [hr] at hc
    · obtain ⟨c', hc', hr'⟩ := exists_none_of_all_isSome_false r cs hcs
      exact ⟨c', List.mem_cons_of_mem _ hc', hr'⟩

private theorem isTrue_andCell (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  simp only [isTrue, andCell, boolCell, truthOf]
  cases ha : a.bind Scalar.truth with
  | none =>
    cases hb : b.bind Scalar.truth with
    | none => simp [and3]
    | some vb => cases vb <;> simp [and3, Scalar.truth_ofBool]
  | some va =>
    cases va <;> cases hb : b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some vb => cases vb <;> simp [and3, Scalar.truth_ofBool]

private theorem holdsAll_flattenAndExpr (db : Tables α) (S : Stack α) :
    ∀ e : Expr, holdsAll db S (flattenAndExpr e) = isTrue (evalExpr db S [] e)
  | .and a b => by
    simp only [flattenAndExpr, holdsAll_append, holdsAll_flattenAndExpr db S a,
      holdsAll_flattenAndExpr db S b, evalExpr, isTrue_andCell]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .or _ _ | .not _
  | .isNull _ | .isNotNull _ | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _
  | .fn _ _ | .countStar | .agg _ _ | .exists _ | .sub _ | .array _ => by
    simp [flattenAndExpr, holdsAll]

private theorem holdsAll_flattenAndList (db : Tables α) (S : Stack α) :
    ∀ es : List Expr, holdsAll db S (flattenAndList es) = holdsAll db S es
  | [] => rfl
  | e :: rest => by
    simp only [flattenAndList, List.flatMap_cons, holdsAll_append,
      holdsAll_flattenAndExpr db S e, holdsAll]
    rw [← flattenAndList, holdsAll_flattenAndList db S rest]

private theorem exprsAllCols_append (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat)
    (xs ys : List Expr) :
    exprsAllCols stop p d (xs ++ ys) = (exprsAllCols stop p d xs && exprsAllCols stop p d ys) := by
  induction xs with
  | nil => simp [exprsAllCols]
  | cons e rest ih => simp [exprsAllCols, ih, Bool.and_assoc]

private theorem exprsAllCols_flattenAndExpr (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    ∀ e : Expr, e.allCols stop p d = true → exprsAllCols stop p d (flattenAndExpr e) = true
  | .and a b, h => by
    simp only [Expr.allCols, Bool.and_eq_true] at h
    simp only [flattenAndExpr, exprsAllCols_append, Bool.and_eq_true]
    exact ⟨exprsAllCols_flattenAndExpr stop p d a h.1, exprsAllCols_flattenAndExpr stop p d b h.2⟩
  | .col _ _ _, h | .lit _, h | .cmp _ _ _, h | .arith _ _ _, h | .or _ _, h | .not _, h
  | .isNull _, h | .isNotNull _, h | .caseWhen _ _, h | .size _, h | .abs _, h | .strPred _ _ _, h
  | .fn _ _, h | .countStar, h | .agg _ _, h | .exists _, h | .sub _, h | .array _, h => by
    simp [flattenAndExpr, exprsAllCols, h]

private theorem exprsAllCols_flattenAndList (stop : Option Nat) (p : Nat → Nat → String → Bool) (d : Nat) :
    ∀ es : List Expr, exprsAllCols stop p d es = true → exprsAllCols stop p d (flattenAndList es) = true
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAllCols, Bool.and_eq_true] at h
    simp only [flattenAndList, List.flatMap_cons, exprsAllCols_append, Bool.and_eq_true]
    exact ⟨exprsAllCols_flattenAndExpr stop p d e h.1, exprsAllCols_flattenAndList stop p d rest h.2⟩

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

private def winRow (rows : List (Row α)) (ks : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) (r : Row α) : Row α :=
  let key := ks.map r
  let part := rows.filter fun r' => ks.map r' == key
  let wval : Option α := evalWinFn part winFn
  fun c => if c == winAlias then wval else r c

private theorem evalWindowAgg_eq_map (rows : List (Row α)) (ks : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) :
    evalWindowAgg rows ks winFn winAlias = rows.map (winRow rows ks winFn winAlias) := rfl

private theorem winRow_self (rows : List (Row α)) (ks : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) (r : Row α) :
    winRow rows ks winFn winAlias r winAlias =
      evalWinFn (rows.filter fun r' => ks.map r' == ks.map r) winFn := by
  simp [winRow]

private theorem winRow_ne (rows : List (Row α)) (ks : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) (r : Row α)
    (c : String) (hc : c ≠ winAlias) :
    winRow rows ks winFn winAlias r c = r c := by
  simp [winRow, hc]

private theorem filter_keys_eq (rows : List (Row α)) (ks : List String) (r : Row α) :
    (rows.filter fun r' => decide (ks.map r' = ks.map r)) =
      (rows.filter fun r' => ks.map r' == ks.map r) := by
  apply List.filter_congr
  intro r' _
  by_cases h : ks.map r' = ks.map r <;> simp [h]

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

private theorem lookupCell_evalItems_of_mem (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (items : List (Expr × String)), (items.map Prod.snd).Nodup →
      ∀ {e : Expr} {a : String}, (e, a) ∈ items →
      lookupCell (evalItems db S grp items) a = evalExpr db S grp e
  | [], _, _, _, hm => by cases hm
  | (e', a') :: rest, hnd, e, a, hm => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with heq | hrest
    · cases heq
      simp [evalItems, lookupCell]
    · have hne : a' ≠ a := by
        intro h
        subst h
        exact hnd.1 (List.mem_map.mpr ⟨(e, a'), hrest, rfl⟩)
      have hbeq : (a' == a) = false := beq_false_of_ne hne
      simp only [evalItems, lookupCell, List.find?_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact lookupCell_evalItems_of_mem db S grp rest hnd.2 hrest

private theorem map_filter_map_eq_flatMap {β γ δ : Type} (xs : List β) (f : β → γ)
    (p : γ → Bool) (g : γ → δ) :
    ((xs.map f).filter p).map g = xs.flatMap fun x => if p (f x) then [g (f x)] else [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, List.flatMap_cons]
    split <;> simp [ih]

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

private theorem unusedWinAliasRel (S : Stack α) (r r_win : Row α) :
    (S ++ [[r]]).length = (S ++ [[r_win]]).length ∧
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

private theorem evalSelect_unused_winAlias (db : Tables α) (S : Stack α) (winAlias : String)
    (r r_win : Row α) (hrw : ∀ c, c ≠ winAlias → r_win c = r c) (q : Select)
    (hq : q.allCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 = true) :
    evalSelect db (S ++ [[r_win]]) q = evalSelect db (S ++ [[r]]) q := by
  have h := evalSelect_mapCols (unusedWinAliasSpec db S.length winAlias r r_win hrw)
    (unusedWinAliasRel S r r_win) q hq
  rw [Select.mapCols_id] at h
  exact h

private theorem evalExpr_unused_winAlias (db : Tables α) (S : Stack α) (winAlias : String)
    (r r_win : Row α) (hrw : ∀ c, c ≠ winAlias → r_win c = r c) (e : Expr)
    (he : e.allCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 = true) :
    evalExpr db (S ++ [[r_win]]) [] e = evalExpr db (S ++ [[r]]) [] e := by
  have h := evalExpr_mapCols (unusedWinAliasSpec db S.length winAlias r r_win hrw)
    (unusedWinAliasRel S r r_win) .nil e he
  rw [Expr.mapCols_id] at h
  exact h

private theorem evalItems_unused_winAlias (db : Tables α) (S : Stack α) (winAlias : String)
    (r r_win : Row α) (hrw : ∀ c, c ≠ winAlias → r_win c = r c) (items : List (Expr × String))
    (hi : itemsAllCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 items = true) :
    evalItems db (S ++ [[r_win]]) [[r_win]] items = evalItems db (S ++ [[r]]) [[r]] items := by
  have hR := unusedWinAliasRel S r r_win
  have h := evalItems_mapCols (unusedWinAliasSpec db S.length winAlias r r_win hrw)
    hR (.cons (by simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
      List.dropLast, List.append_nil]; exact hR) .nil) items hi
  rw [itemsMapCols_id] at h
  exact h

/-! ### Soundness of Rewrite 1 (multi-column self-join window) -/

private theorem extractGroupByCols_evalKeys (db : Tables α) (S : Stack α) (r' : Row α) :
    ∀ (gKeys : List Expr) (ks : List String),
      extractGroupByCols S.length gKeys = some ks →
      evalKeys db (S ++ [[r']]) gKeys = ks.map r'
  | [], ks, h => by simp [extractGroupByCols] at h; subst h; rfl
  | e :: rest, ks, h => by
    cases e with
    | col l p k =>
      cases p with
      | zero =>
        simp only [extractGroupByCols] at h
        split at h
        · rename_i hl
          have hl' : l = S.length := beq_iff_eq.mp hl
          cases hrest : extractGroupByCols S.length rest with
          | none => simp [hrest] at h
          | some ks' =>
            rw [hrest] at h
            cases h
            simp only [evalKeys, evalExpr, lookupCol, hl', List.map_cons,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
            exact congrArg (r' k :: ·) (extractGroupByCols_evalKeys db S r' rest ks' hrest)
        · simp at h
      | succ _ => simp [extractGroupByCols] at h
    | _ => simp [extractGroupByCols] at h

private theorem lookupKeyAlias_mem : ∀ (kp : List (String × String)) (c k : String),
    lookupKeyAlias kp c = some k → (k, c) ∈ kp
  | [], _, _, h => by simp [lookupKeyAlias] at h
  | (k', a') :: rest, c, k, h => by
    simp only [lookupKeyAlias] at h
    split at h
    · rename_i hca
      have hca' : c = a' := beq_iff_eq.mp hca
      cases h; subst hca'; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupKeyAlias_mem rest c k h)

private theorem lookupKeyAlias_none_of_forall_ne : ∀ (kp : List (String × String)) (m : String),
    (∀ p ∈ kp, p.2 ≠ m) → lookupKeyAlias kp m = none
  | [], _, _ => rfl
  | (k', a') :: rest, m, h => by
    have hne : m ≠ a' := (h (k', a') (List.mem_cons_self ..)).symm
    have hbeq : (m == a') = false := beq_false_of_ne hne
    simp only [lookupKeyAlias, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact lookupKeyAlias_none_of_forall_ne rest m (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem matchGroupKeyCol_spec (lvl : Nat) (ks : List String) (e : Expr) (k : String)
    (h : matchGroupKeyCol lvl ks e = some k) :
    e = .col lvl 0 k ∧ k ∈ ks := by
  cases e with
  | col l p c =>
    cases p with
    | zero =>
      simp only [matchGroupKeyCol] at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨by rw [hc.1], List.contains_iff_mem.mp hc.2⟩
      · simp at h
    | succ _ => simp [matchGroupKeyCol] at h
  | _ => simp [matchGroupKeyCol] at h

private theorem extractGroupAggAux_spec (lvl : Nat) (ks : List String) :
    ∀ (gItems : List (Expr × String)) (kp : List (String × String))
      (aggOpt : Option (Option (AggFn × String) × String)),
      extractGroupAggAux lvl ks gItems = some (kp, aggOpt) →
      (∀ p ∈ kp, p.1 ∈ ks ∧ (.col lvl 0 p.1, p.2) ∈ gItems) ∧
      (∀ wf mAlias, aggOpt = some (wf, mAlias) →
        ∃ aggExpr, (aggExpr, mAlias) ∈ gItems ∧ extractAggWinFn lvl aggExpr = some wf) ∧
      ((gItems.map Prod.snd).Nodup →
        ∀ wf mAlias, aggOpt = some (wf, mAlias) → ∀ p ∈ kp, p.2 ≠ mAlias)
  | [], kp, aggOpt, h => by
    simp only [extractGroupAggAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(fun _ hp => by cases hp), (fun _ _ h' => by cases h'), (fun _ _ _ h' => by cases h')⟩
  | (e, alias) :: rest, kp, aggOpt, h => by
    simp only [extractGroupAggAux] at h
    cases hrest : extractGroupAggAux lvl ks rest with
    | none => simp [hrest] at h
    | some pair =>
      rcases pair with ⟨kp', aggOpt'⟩
      simp only [hrest] at h
      have ih := extractGroupAggAux_spec lvl ks rest kp' aggOpt' hrest
      have hkp_sub : ∀ p ∈ kp', p.2 ∈ rest.map Prod.snd := fun p hp =>
        List.mem_map.mpr ⟨(.col lvl 0 p.1, p.2), (ih.1 p hp).2, rfl⟩
      cases hmk : matchGroupKeyCol lvl ks e with
      | some k =>
        simp only [hmk, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨he_eq, hk_mem⟩ := matchGroupKeyCol_spec lvl ks e k hmk
        subst he_eq
        refine ⟨?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact ⟨hk_mem, List.mem_cons_self ..⟩
          · exact ⟨(ih.1 q hq').1, List.mem_cons_of_mem _ (ih.1 q hq').2⟩
        · intro wf mAlias hagg
          obtain ⟨ae, hae_mem, hae_wf⟩ := ih.2.1 wf mAlias hagg
          exact ⟨ae, List.mem_cons_of_mem _ hae_mem, hae_wf⟩
        · intro hnd wf mAlias hagg q hq
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases List.mem_cons.mp hq with rfl | hq'
          · intro heq
            subst heq
            obtain ⟨ae, hae_mem, _⟩ := ih.2.1 wf alias hagg
            exact hnd.1 (List.mem_map.mpr ⟨(ae, alias), hae_mem, rfl⟩)
          · exact ih.2.2 hnd.2 wf mAlias hagg q hq'
      | none =>
        simp only [hmk] at h
        cases aggOpt' with
        | some _ => simp at h
        | none =>
          cases hwf : extractAggWinFn lvl e with
          | none => simp [hwf] at h
          | some wf =>
            simp only [hwf, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨?_, ?_, ?_⟩
            · intro q hq
              exact ⟨(ih.1 q hq).1, List.mem_cons_of_mem _ (ih.1 q hq).2⟩
            · intro wf' mAlias hagg
              simp only [Option.some.injEq, Prod.mk.injEq] at hagg
              obtain ⟨rfl, rfl⟩ := hagg
              exact ⟨e, List.mem_cons_self .., hwf⟩
            · intro hnd wf' mAlias hagg q hq
              simp only [Option.some.injEq, Prod.mk.injEq] at hagg
              obtain ⟨rfl, rfl⟩ := hagg
              rw [List.map_cons, List.nodup_cons] at hnd
              intro heq
              exact hnd.1 (heq ▸ hkp_sub q hq)

private theorem extractGroupAgg_eval (db : Tables α) (S : Stack α) (ks : List String)
    (keyPairs : List (String × String)) (winFn : Option (AggFn × String)) (mAlias : String)
    (gItems : List (Expr × String))
    (h : extractGroupAgg S.length ks gItems = some (keyPairs, winFn, mAlias))
    (part : List (Row α)) (r0 : Row α) (hr0 : part.headD r0 = r0) (hne_part : part ≠ []) :
    let grp := part.map fun r' => [r']
    let row := lookupCell (evalItems db (S ++ [grp.headD []]) grp gItems)
    (∀ p ∈ keyPairs, p.1 ∈ ks ∧ p.2 ≠ mAlias ∧ row p.2 = r0 p.1) ∧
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
  · simp at h
  · rename_i hdist
    have hnd : (gItems.map Prod.snd).Nodup := allDistinct_nodup _ (by simpa using hdist)
    cases haux : extractGroupAggAux S.length ks gItems with
    | none => simp [haux] at h
    | some pair =>
      rcases pair with ⟨kp', aggOpt⟩
      simp only [haux] at h
      cases aggOpt with
      | none => simp at h
      | some wm =>
        rcases wm with ⟨wf', mA'⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        subst h1; subst h2; subst h3
        have hspec := extractGroupAggAux_spec S.length ks gItems kp' (some (wf', mA')) haux
        refine ⟨?_, ?_⟩
        · intro p hp
          obtain ⟨hk_mem, hmem_g⟩ := hspec.1 p hp
          have hne_m := hspec.2.2 hnd wf' mA' rfl p hp
          refine ⟨hk_mem, hne_m, ?_⟩
          dsimp only
          rw [lookupCell_evalItems_of_mem db _ _ gItems hnd hmem_g, hhead]
          simp [evalExpr, lookupCol]
        · obtain ⟨aggExpr, hmem_g, hwf⟩ := hspec.2.1 wf' mA' rfl
          rw [lookupCell_evalItems_of_mem db _ _ gItems hnd hmem_g]
          exact evalAggWinFn_eq db S part aggExpr wf' hwf _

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

private theorem remapSpec (db : Tables α) (lvl : Nat) (ks : List String)
    (keyPairs : List (String × String)) (mAlias winAlias : String)
    (r gRow r_win : Row α)
    (hkp : ∀ p ∈ keyPairs, p.1 ∈ ks ∧ p.2 ≠ mAlias ∧ gRow p.2 = r p.1)
    (hne_wk : ∀ k ∈ ks, winAlias ≠ k)
    (hgM : gRow mAlias = r_win winAlias)
    (hrw : ∀ c, c ≠ winAlias → r_win c = r c) :
    MapColsSpec db none
      (remapOk lvl keyPairs mAlias winAlias)
      (winRemapCol lvl keyPairs mAlias winAlias)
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
          cases hlk : lookupKeyAlias keyPairs c with
          | some k =>
            have hmem := lookupKeyAlias_mem keyPairs c k hlk
            obtain ⟨hk_mem, _, hgk⟩ := hkp (k, c) hmem
            simp only [evalExpr, lookupCol, h1, h2, List.getElem?_cons_zero, List.getElem?_cons_succ]
            rw [hrw k (hne_wk k hk_mem).symm, hgk]
          | none =>
            rcases hp with hsome | hcm
            · simp [hlk] at hsome
            · subst hcm
              simp only [beq_self_eq_true, ↓reduceIte, evalExpr, lookupCol, h1, h2,
                List.getElem?_cons_zero, List.getElem?_cons_succ]
              exact hgM.symm
        | succ pos'' =>
          have hpos : (pos'' + 1 + 1 == 1) = false := by simp
          simp only [winRemapCol, beq_self_eq_true, hpos, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, evalExpr, lookupCol, h1, h2, List.getElem?_cons_succ, List.getElem?_nil]
    · have hl' : (l == lvl) = false := beq_false_of_ne hl
      simp only [winRemapCol, hl', Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol, hoth l hl]

private theorem holdsAll_filter_not_anyJoinEq (db : Tables α) (S : Stack α)
    (ks : List String) (keyPairs : List (String × String))
    (r gRow : Row α)
    (hkp : ∀ p ∈ keyPairs, p.1 ∈ ks ∧ gRow p.2 = r p.1)
    (hrk : ∀ k ∈ ks, (r k).isSome = true) (filter : List Expr) :
    holdsAll db (S ++ [[r, gRow]]) filter =
      holdsAll db (S ++ [[r, gRow]]) (filter.filter fun e => !isAnyJoinEq S.length keyPairs e) := by
  induction filter with
  | nil => rfl
  | cons e rest ih =>
    simp only [holdsAll, List.filter_cons]
    cases hje : isAnyJoinEq S.length keyPairs e with
    | true =>
      obtain ⟨p, hp_mem, hp_je⟩ := List.any_eq_true.mp hje
      obtain ⟨hk_mem, hgk⟩ := hkp p hp_mem
      have hev := isJoinEq_eval db S p.1 p.2 r gRow e hp_je
      rw [hev, hgk]
      have htrue : isTrue (cmpCell .eq (r p.1) (r p.1)) = true := by
        rw [isTrue_cmpCell_eq_iff]
        have hsome := hrk p.1 hk_mem
        cases hr : r p.1 with
        | none => simp [hr] at hsome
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

private theorem holdsAll_isNotNull_keys (db : Tables α) (S : Stack α) (r : Row α) :
    ∀ ks : List String,
      holdsAll db (S ++ [[r]]) (ks.map fun k => .isNotNull (.col S.length 0 k)) =
        ks.all fun k => (r k).isSome
  | [] => rfl
  | k :: rest => by
    simp only [List.map_cons, holdsAll, List.all_cons, evalExpr, lookupCol,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      isTrue_ofBool, holdsAll_isNotNull_keys db S r rest]

private theorem evalSelect_selfJoin_derived (db : Tables α) (S : Stack α) (tbl : String)
    (gKeys : List Expr) (ks : List String)
    (hgk : extractGroupByCols S.length gKeys = some ks) (hne : ks ≠ [])
    (gItems : List (Expr × String)) (r : Row α) :
    evalItem db S [r] (.derived (.mk false gItems [.item (.table tbl)] [] (some gKeys) [] 0 none)) =
      (groupBy (fun r' : Row α => ks.map r') (db tbl)).map fun part =>
        lookupCell (evalItems db (S ++ [(part.map fun r' => [r']).headD []]) (part.map fun r' => [r']) gItems) := by
  cases gKeys with
  | nil => simp [extractGroupByCols] at hgk; exact absurd hgk hne
  | cons gk gks =>
    simp only [evalItem, evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, holdsAll, Bool.false_eq_true, ↓reduceIte,
      orderRows_nil, window, List.drop_zero, List.map_map]
    have hft : (List.filter (fun _ : Level α => true) ((db tbl).map fun r' => [r'])) =
        (db tbl).map fun r' => [r'] := by
      induction ((db tbl).map fun r' => [r']) with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    rw [hft]
    have hgb : groupBy (fun lv : Level α => evalKeys db (S ++ [lv]) (gk :: gks))
          ((db tbl).map fun r' => [r']) =
        (groupBy (fun r' : Row α => ks.map r') (db tbl)).map (List.map fun r' => [r']) := by
      have h1 := groupBy_map (f := fun lv : Level α => evalKeys db (S ++ [lv]) (gk :: gks))
        (g := fun r' : Row α => [r']) (db tbl)
      rw [h1]
      have h2 : groupBy (fun r' : Row α => evalKeys db (S ++ [[r']]) (gk :: gks)) (db tbl) =
          groupBy (fun r' : Row α => ks.map r') (db tbl) := by
        apply groupBy_congr_fun
        intro r' _
        exact extractGroupByCols_evalKeys db S r' (gk :: gks) ks hgk
      rw [h2]
    rw [hgb, List.map_map]
    rfl

private theorem rewriteSelfJoinWindow_sound (db : Tables α) (S : Stack α) (q q' : Select)
    (h : rewriteSelfJoinWindow S.length q = some q') :
    evalSelect db S q' = evalSelect db S q := by
  unfold rewriteSelfJoinWindow at h
  split at h
  · rename_i d items tbl gItems tbl2 gKeys filter ord off lim
    split at h
    · rename_i htbl
      have htbl' : tbl = tbl2 := beq_iff_eq.mp htbl
      subst htbl'
      cases hgk : extractGroupByCols S.length gKeys with
      | none => simp [hgk] at h
      | some ks =>
        simp only [hgk] at h
        split at h
        · rename_i hne_ks
          cases hga : extractGroupAgg S.length ks gItems with
          | none => simp [hga] at h
          | some triple =>
            rcases triple with ⟨keyPairs, winFn, mAlias⟩
            simp only [hga] at h
            split at h
            · rename_i hje_all
              cases hwa : findFreshWinAlias S.length ks items (flattenAndList filter) with
              | none => simp [hwa] at h
              | some winAlias =>
                simp only [hwa] at h
                split at h
                · rename_i hguard
                  cases h
                  simp only [Bool.and_eq_true] at hguard
                  obtain ⟨⟨hne_wk_all, hitems_ok⟩, hfilter_ok⟩ := hguard
                  have hne_wk : ∀ k ∈ ks, winAlias ≠ k := fun k hk =>
                    bne_iff_ne.mp (List.all_eq_true.mp hne_wk_all k hk)
                  simp only [evalSelect]
                  let flatFilter := flattenAndList filter
                  let f := winRemapCol S.length keyPairs mAlias winAlias
                  have hout :
                      (((evalFroms db S [.item (.windowAgg tbl ks winFn winAlias)] [[]]).filter fun lv =>
                          holdsAll db (S ++ [lv])
                            (ks.map (fun k => .isNotNull (.col S.length 0 k)) ++
                              exprsMapCols none f 0 (flatFilter.filter fun e => !isAnyJoinEq S.length keyPairs e))).map fun lv =>
                          (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2
                            (itemsMapCols none f 0 items)) =
                      (((evalFroms db S
                          [.item (.table tbl),
                           .item (.derived (.mk false gItems [.item (.table tbl)] [] (some gKeys) [] 0 none))]
                          [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv =>
                          (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
                    simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                      List.nil_append, evalItem, evalWindowAgg_eq_map, List.map_map]
                    rw [List.filter_flatMap, List.map_flatMap, map_filter_map_eq_flatMap]
                    apply congrArg List.flatten
                    rw [List.map_map]
                    apply List.map_congr_left
                    intro r hr_mem
                    have hne_ks' : ks ≠ [] := by
                      intro hemp; subst hemp; simp at hne_ks
                    have hder := evalSelect_selfJoin_derived db S tbl gKeys ks hgk hne_ks' gItems r
                    simp only [evalItem] at hder
                    simp only [Function.comp]
                    rw [← List.map_map (g := fun row => [r] ++ [row]) (f := lookupCell), hder]
                    simp only [List.map_map, Function.comp_def, List.cons_append, List.nil_append]
                    let r_win := winRow (db tbl) ks winFn winAlias r
                    have hnotNull_eq :
                        holdsAll db (S ++ [[r_win]]) (ks.map fun k => .isNotNull (.col S.length 0 k)) =
                          ks.all fun k => (r k).isSome := by
                      rw [holdsAll_isNotNull_keys]
                      apply all_congr_mem
                      intro k hk
                      dsimp only [r_win]
                      rw [winRow_ne _ _ _ _ _ _ (hne_wk k hk).symm]
                    by_cases hall_some : ks.all (fun k => (r k).isSome) = true
                    · have hrk_some : ∀ k ∈ ks, (r k).isSome = true :=
                        List.all_eq_true.mp hall_some
                      let part := (db tbl).filter fun r' => ks.map r' == ks.map r
                      have hpart_eq : ((db tbl).filter fun r' => decide (ks.map r' = ks.map r)) = part :=
                        filter_keys_eq (db tbl) ks r
                      have hpart_ne : part ≠ [] := by
                        intro hemp
                        have : r ∈ part := List.mem_filter.mpr ⟨hr_mem, by simp⟩
                        rw [hemp] at this; exact List.not_mem_nil this
                      have hgb_filt := groupBy_filter_single_key (fun r' : Row α => ks.map r') (ks.map r) r
                        (db tbl).length (db tbl) (Nat.le_refl _)
                      rw [hpart_eq] at hgb_filt
                      have hpart_not_empty : part.isEmpty = false := by
                        cases hp : part with
                        | nil => exact absurd hp hpart_ne
                        | cons _ _ => rfl
                      rw [hpart_not_empty] at hgb_filt
                      simp only [Bool.false_eq_true, ↓reduceIte] at hgb_filt
                      have hfilt_eq :
                          (((groupBy (fun r' : Row α => ks.map r') (db tbl)).map fun g =>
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
                        have hga_g := extractGroupAgg_eval db S ks keyPairs winFn mAlias gItems hga g (g.headD r) hg_head hg_ne
                        by_cases hkey : ks.map (g.headD r) = ks.map r
                        · simp only [hkey, decide_true, Bool.and_true, Function.comp_def]
                        · simp only [hkey, decide_false, Bool.and_false, Function.comp_def]
                          rw [← holdsAll_flattenAndList, holdsAll_all]
                          cases hall : flatFilter.all (fun e => isTrue (evalExpr db (S ++ [[r,
                              lookupCell (evalItems db (S ++ [(g.map fun r' => [r']).headD []])
                                (g.map fun r' => [r']) gItems)]]) [] e)) with
                          | false => rfl
                          | true =>
                            exfalso
                            apply hkey
                            apply List.map_congr_left
                            intro k hk
                            have hex := List.all_eq_true.mp hje_all k hk
                            obtain ⟨p, hp_mem, hp_cond⟩ := List.any_eq_true.mp hex
                            simp only [Bool.and_eq_true, beq_iff_eq] at hp_cond
                            obtain ⟨hp1, hje_ex⟩ := hp_cond
                            obtain ⟨e_je, he_je_mem, he_je⟩ := List.any_eq_true.mp hje_ex
                            have htrue := List.all_eq_true.mp hall e_je he_je_mem
                            rw [isJoinEq_eval db S p.1 p.2 r _ e_je he_je, (hga_g.1 p hp_mem).2.2,
                              hp1, isTrue_cmpCell_eq_iff] at htrue
                            obtain ⟨w, hw1, hw2⟩ := htrue
                            rw [hw1, hw2]
                      rw [hfilt_eq]
                      have hpart_head_ks : ks.map (part.headD r) = ks.map r := by
                        cases hp : part with
                        | nil => exact absurd hp hpart_ne
                        | cons x xs =>
                          simp only [List.headD_cons]
                          have hx : x ∈ part := hp ▸ List.mem_cons_self ..
                          exact beq_iff_eq.mp (List.mem_filter.mp hx).2
                      have hpart_head_k : ∀ k ∈ ks, (part.headD r) k = r k := by
                        intro k hk
                        have := congrArg id hpart_head_ks
                        exact List.map_eq_map_iff.mp this k hk
                      have hpart_head : part.headD (part.headD r) = part.headD r := by
                        cases hp : part with | nil => exact absurd hp hpart_ne | cons _ _ => rfl
                      have hga_p := extractGroupAgg_eval db S ks keyPairs winFn mAlias gItems hga part (part.headD r) hpart_head hpart_ne
                      obtain ⟨hkp_p, hgM⟩ := hga_p
                      let gRow : Row α := lookupCell (evalItems db (S ++ [(part.map fun r' => [r']).headD []])
                        (part.map fun r' => [r']) gItems)
                      have hkp_r : ∀ p ∈ keyPairs, p.1 ∈ ks ∧ p.2 ≠ mAlias ∧ gRow p.2 = r p.1 := by
                        intro p hp
                        obtain ⟨hk_mem, hne_m, hrow⟩ := hkp_p p hp
                        exact ⟨hk_mem, hne_m, hrow.trans (hpart_head_k p.1 hk_mem)⟩
                      have hspec := remapSpec db S.length ks keyPairs mAlias winAlias r gRow r_win
                        hkp_r hne_wk (by dsimp only [r_win, gRow]; rw [winRow_self]; exact hgM)
                        (winRow_ne (db tbl) ks winFn winAlias r)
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
                            (ks.map (fun k => .isNotNull (.col S.length 0 k)) ++
                              exprsMapCols none f 0 (flatFilter.filter fun e => !isAnyJoinEq S.length keyPairs e)) =
                          holdsAll db (S ++ [[r, gRow]]) filter := by
                        rw [holdsAll_append, hnotNull_eq, hall_some, Bool.true_and]
                        rw [holdsAll_mapCols hspec hR _ (exprsAllCols_filter _ _ _ _ flatFilter hfilter_ok)]
                        rw [← holdsAll_filter_not_anyJoinEq db S ks keyPairs r gRow
                          (fun p hp => ⟨(hkp_r p hp).1, (hkp_r p hp).2.2⟩) hrk_some flatFilter]
                        exact holdsAll_flattenAndList db (S ++ [[r, gRow]]) filter
                      have hitems_match :
                          evalItems db (S ++ [[r_win]]) [[r_win]] (itemsMapCols none f 0 items) =
                          evalItems db (S ++ [[r, gRow]]) [[r, gRow]] items := by
                        apply evalItems_mapCols hspec hR
                        · exact .cons (by simpa using hR) .nil
                        · exact hitems_ok
                      change (if holdsAll db (S ++ [[r_win]]) _ then _ else []) =
                        (([r, gRow] :: []).filter fun lv => holdsAll db (S ++ [lv]) filter).map
                          (fun lv => evalItems db (S ++ [lv]) [lv] items)
                      rw [hfilt_match, hitems_match]
                      simp only [List.filter_cons, List.filter_nil]
                      split <;> simp
                    · have hall_false : ks.all (fun k => (r k).isSome) = false :=
                        Bool.eq_false_iff.mpr hall_some
                      obtain ⟨k0, hk0_mem, hrk0⟩ := exists_none_of_all_isSome_false r ks hall_false
                      have hlhs_false :
                          holdsAll db (S ++ [[r_win]])
                            (ks.map (fun k => .isNotNull (.col S.length 0 k)) ++
                              exprsMapCols none f 0 (flatFilter.filter fun e => !isAnyJoinEq S.length keyPairs e)) = false := by
                        rw [holdsAll_append, hnotNull_eq, hall_false, Bool.false_and]
                      change (if holdsAll db (S ++ [[r_win]]) _ then _ else []) = _
                      rw [hlhs_false]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      symm
                      rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
                      intro lv hlv
                      simp only [List.mem_map] at hlv
                      obtain ⟨part, _, rfl⟩ := hlv
                      rw [← holdsAll_flattenAndList, holdsAll_all, List.all_eq_true]
                      intro hall
                      have hex := List.all_eq_true.mp hje_all k0 hk0_mem
                      obtain ⟨p, _, hp_cond⟩ := List.any_eq_true.mp hex
                      simp only [Bool.and_eq_true, beq_iff_eq] at hp_cond
                      obtain ⟨hp1, hje_ex⟩ := hp_cond
                      obtain ⟨e_je, he_je_mem, he_je⟩ := List.any_eq_true.mp hje_ex
                      have ht := hall e_je he_je_mem
                      rw [isJoinEq_eval db S p.1 p.2 r _ e_je he_je, hp1, hrk0] at ht
                      simp [cmpCell, isTrue, truthOf] at ht
                  rw [hout]
                · simp at h
            · simp at h
        · simp at h
    · simp at h
  · simp at h

/-! ### Soundness of Rewrite 2 (multi-column correlated scalar aggregate window) -/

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

private theorem isCol0_replaceCorrSub (lvl : Nat) (tbl : String) (ks : List String) (k : String)
    (winFn : Option (AggFn × String)) (winAlias : String) (e : Expr)
    (h : isCol0 lvl k e = true) :
    isCol0 lvl k (replaceCorrSubExpr lvl tbl ks winFn winAlias e) = true := by
  cases e with
  | col l p c =>
    cases p with
    | zero => simpa [replaceCorrSubExpr] using h
    | succ _ => simp [isCol0] at h
  | _ => simp [isCol0] at h

private theorem guaranteesNonNull_false_of_none (db : Tables α) (S : Stack α) (k : String)
    (r : Row α) (hrk : r k = none) :
    ∀ e : Expr, guaranteesNonNull S.length k e = true →
      isTrue (evalExpr db (S ++ [[r]]) [] e) = false
  | .isNotNull a, h => by
    simp only [guaranteesNonNull] at h
    rw [evalExpr, isCol0_eval_none db S k r hrk a h]
    simp [isTrue, truthOf, Scalar.truth_ofBool]
  | .cmp _ a b, h => by
    simp only [guaranteesNonNull, Bool.or_eq_true] at h
    rcases h with ha | hb
    · rw [evalExpr, isCol0_eval_none db S k r hrk a ha]; simp [cmpCell, isTrue, truthOf]
    · rw [evalExpr, isCol0_eval_none db S k r hrk b hb]; simp [cmpCell, isTrue, truthOf]
  | .and a b, h => by
    simp only [guaranteesNonNull, Bool.or_eq_true] at h
    rw [evalExpr, isTrue_andCell]
    rcases h with ha | hb
    · rw [guaranteesNonNull_false_of_none db S k r hrk a ha, Bool.false_and]
    · rw [guaranteesNonNull_false_of_none db S k r hrk b hb, Bool.and_false]
  | .col _ _ _, h | .lit _, h | .arith _ _ _, h | .or _ _, h | .not _, h
  | .isNull _, h | .caseWhen _ _, h | .size _, h | .abs _, h | .strPred _ _ _, h
  | .fn _ _, h | .countStar, h | .agg _ _, h | .exists _, h | .sub _, h | .array _, h => by
    simp [guaranteesNonNull] at h

private theorem guaranteesNonNull_replaceCorrSub (lvl : Nat) (tbl : String) (ks : List String)
    (k : String) (winFn : Option (AggFn × String)) (winAlias : String) :
    ∀ e : Expr, guaranteesNonNull lvl k e = true →
      guaranteesNonNull lvl k (replaceCorrSubExpr lvl tbl ks winFn winAlias e) = true
  | .isNotNull a, h => by
    simp only [guaranteesNonNull] at h
    simp only [replaceCorrSubExpr, guaranteesNonNull]
    exact isCol0_replaceCorrSub lvl tbl ks k winFn winAlias a h
  | .cmp _ a b, h => by
    simp only [guaranteesNonNull, Bool.or_eq_true] at h
    simp only [replaceCorrSubExpr, guaranteesNonNull, Bool.or_eq_true]
    rcases h with ha | hb
    · exact Or.inl (isCol0_replaceCorrSub lvl tbl ks k winFn winAlias a ha)
    · exact Or.inr (isCol0_replaceCorrSub lvl tbl ks k winFn winAlias b hb)
  | .and a b, h => by
    simp only [guaranteesNonNull, Bool.or_eq_true] at h
    simp only [replaceCorrSubExpr, guaranteesNonNull, Bool.or_eq_true]
    rcases h with ha | hb
    · exact Or.inl (guaranteesNonNull_replaceCorrSub lvl tbl ks k winFn winAlias a ha)
    · exact Or.inr (guaranteesNonNull_replaceCorrSub lvl tbl ks k winFn winAlias b hb)
  | .col _ _ _, h | .lit _, h | .arith _ _ _, h | .or _ _, h | .not _, h
  | .isNull _, h | .caseWhen _ _, h | .size _, h | .abs _, h | .strPred _ _ _, h
  | .fn _ _, h | .countStar, h | .agg _ _, h | .exists _, h | .sub _, h | .array _, h => by
    simp [guaranteesNonNull] at h

private theorem matchCorrEq_eval (db : Tables α) (S : Stack α) (k : String)
    (r r' : Row α) (hrk : (r k).isSome = true) (e : Expr)
    (h : matchCorrEq S.length e = some k) :
    isTrue (evalExpr db (S ++ [[r]] ++ [[r']]) [] e) = (r' k == r k) := by
  cases hr : r k with
  | none => simp [hr] at hrk
  | some v =>
    cases e with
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
                simp only [matchCorrEq] at h
                split at h
                · rename_i hc
                  cases h
                  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
                  have h1 : (S ++ [[r], [r']])[S.length + 1]? = some [r'] := by
                    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
                  have h2 : (S ++ [[r], [r']])[S.length]? = some [r] := by
                    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                  rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
                  · simp only [evalExpr, lookupCol, List.append_assoc, List.cons_append,
                      List.nil_append, h1, h2, List.getElem?_cons_zero, hr]
                    apply Bool.eq_iff_iff.mpr
                    rw [isTrue_cmpCell_eq_iff]
                    simp [Option.some.injEq]
                  · simp only [evalExpr, lookupCol, List.append_assoc, List.cons_append,
                      List.nil_append, h1, h2, List.getElem?_cons_zero, hr]
                    apply Bool.eq_iff_iff.mpr
                    rw [cmpCell_eq_comm, isTrue_cmpCell_eq_iff]
                    simp [Option.some.injEq]
                · simp at h
              | succ _ => simp [matchCorrEq] at h
            | _ => simp [matchCorrEq] at h
          | succ _ => simp [matchCorrEq] at h
        | _ => simp [matchCorrEq] at h
      | _ => simp [matchCorrEq] at h
    | _ => simp [matchCorrEq] at h

private theorem extractCorrKeys_eval (db : Tables α) (S : Stack α) (r r' : Row α) :
    ∀ (conds : List Expr) (ks : List String),
      extractCorrKeys S.length conds = some ks →
      (∀ k ∈ ks, (r k).isSome = true) →
      holdsAll db (S ++ [[r]] ++ [[r']]) conds = (ks.map r' == ks.map r)
  | [], ks, h, _ => by
    simp only [extractCorrKeys, Option.some.injEq] at h
    subst h; rfl
  | e :: rest, ks, h, hrks => by
    simp only [extractCorrKeys] at h
    cases he : matchCorrEq S.length e with
    | none => simp [he] at h
    | some k =>
      cases hrest : extractCorrKeys S.length rest with
      | none => simp [he, hrest] at h
      | some ks' =>
        simp only [he, hrest, Option.some.injEq] at h
        subst h
        simp only [holdsAll, List.map_cons]
        rw [matchCorrEq_eval db S k r r' (hrks k (List.mem_cons_self ..)) e he]
        rw [extractCorrKeys_eval db S r r' rest ks' hrest
          (fun k' hk' => hrks k' (List.mem_cons_of_mem _ hk'))]
        by_cases h1 : r' k = r k <;> by_cases h2 : ks'.map r' = ks'.map r <;> simp [h1, h2]

private theorem evalSelect_corrScalarAgg (db : Tables α) (S : Stack α) (tbl : String)
    (ks : List String) (winFn : Option (AggFn × String)) (r : Row α)
    (hrks : ∀ k ∈ ks, (r k).isSome = true) (q : Select)
    (h : matchCorrScalarAgg S.length tbl q = some (ks, winFn)) :
    (match evalSelect db (S ++ [[r]]) q with
     | row :: _ => (row.head?).bind (·.2)
     | [] => none) =
    evalWinFn ((db tbl).filter fun r' => ks.map r' == ks.map r) winFn := by
  unfold matchCorrScalarAgg at h
  split at h
  · rename_i aggExpr _ tbl2 conds
    split at h
    · simp at h
    · rename_i htbl
      have htbl' : tbl2 = tbl := by simpa using htbl
      cases htbl'
      dsimp only at h
      split at h
      · simp at h
      · cases hck : extractCorrKeys S.length (flattenAndList conds) with
        | none => simp [hck] at h
        | some ks' =>
          cases hwf : extractAggWinFn (S.length + 1) aggExpr with
          | none => simp [hck, hwf] at h
          | some wf' =>
            simp only [hck, hwf, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            subst h1; subst h2
            simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.nil_append, evalItem, Bool.false_eq_true, ↓reduceIte,
              orderRows_nil, window, List.drop_zero, evalItems, List.map_cons, List.map_nil,
              List.head?_cons, Option.bind_some]
            have hkept : (((db tbl).map fun r' => [r']).filter fun lv =>
                holdsAll db (S ++ [[r]] ++ [lv]) conds) =
                ((db tbl).filter fun r' => ks'.map r' == ks'.map r).map fun r' => [r'] := by
              rw [List.filter_map]
              congr 1
              apply List.filter_congr
              intro r' _
              simp only [Function.comp_apply]
              rw [← holdsAll_flattenAndList]
              exact extractCorrKeys_eval db S r r' (flattenAndList conds) ks' hck hrks
            rw [hkept]
            have hagg_eq : extractAggWinFn (S ++ [[r]]).length aggExpr = some wf' := by
              simpa [List.length_append] using hwf
            exact evalAggWinFn_eq db (S ++ [[r]]) ((db tbl).filter fun r' => ks'.map r' == ks'.map r)
              aggExpr wf' hagg_eq _
  · simp at h

mutual
private theorem evalExpr_replaceCorrSub (db : Tables α) (S : Stack α) (tbl : String)
    (ks : List String) (winFn : Option (AggFn × String)) (winAlias : String)
    (r : Row α) (hrks : ∀ k ∈ ks, (r k).isSome = true)
    (grp1 grp2 : List (Level α))
    (hgrp : (grp1 = [] ∧ grp2 = []) ∨
      (grp1 = [[r]] ∧ grp2 = [[winRow (db tbl) ks winFn winAlias r]])) :
    ∀ e : Expr, e.allCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 = true →
      evalExpr db (S ++ [[winRow (db tbl) ks winFn winAlias r]]) grp2
        (replaceCorrSubExpr S.length tbl ks winFn winAlias e) =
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
        exact winRow_ne (db tbl) ks winFn winAlias r c h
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
      evalExpr_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp a h.1,
      evalExpr_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr, evalExpr,
      evalExpr_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp a h]
  | .agg fn a, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr, evalExpr]
    rcases hgrp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp only [List.map_cons, List.map_nil,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast,
        List.append_nil]
      congr 1; congr 1
      exact evalExpr_replaceCorrSub db S tbl ks winFn winAlias r hrks [] [] (Or.inl ⟨rfl, rfl⟩) a h
  | .caseWhen arms d, h => by
    simp only [Expr.allCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubExpr, evalExpr,
      evalArms_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp arms h.1,
      evalExpr_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp d h.2]
  | .fn _ xs, h | .array xs, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr, evalExpr,
      evalValues_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp xs h]
  | .exists q, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr, evalExpr]
    rw [evalSelect_unused_winAlias db S winAlias r _ (winRow_ne (db tbl) ks winFn winAlias r) q h]
  | .sub q, h => by
    simp only [Expr.allCols] at h
    simp only [replaceCorrSubExpr]
    by_cases hm : (matchCorrScalarAgg S.length tbl q == some (ks, winFn)) = true
    · rw [if_pos hm]
      have hm' : matchCorrScalarAgg S.length tbl q = some (ks, winFn) := beq_iff_eq.mp hm
      simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      rw [winRow_self]
      exact (evalSelect_corrScalarAgg db S tbl ks winFn r hrks q hm').symm
    · rw [if_neg hm]
      simp only [evalExpr]
      rw [evalSelect_unused_winAlias db S winAlias r _ (winRow_ne (db tbl) ks winFn winAlias r) q h]

private theorem evalArms_replaceCorrSub (db : Tables α) (S : Stack α) (tbl : String)
    (ks : List String) (winFn : Option (AggFn × String)) (winAlias : String)
    (r : Row α) (hrks : ∀ k ∈ ks, (r k).isSome = true)
    (grp1 grp2 : List (Level α))
    (hgrp : (grp1 = [] ∧ grp2 = []) ∨
      (grp1 = [[r]] ∧ grp2 = [[winRow (db tbl) ks winFn winAlias r]])) :
    ∀ arms : List (Expr × Expr),
      armsAllCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 arms = true →
      evalArms db (S ++ [[winRow (db tbl) ks winFn winAlias r]]) grp2
        (replaceCorrSubArms S.length tbl ks winFn winAlias arms) =
      evalArms db (S ++ [[r]]) grp1 arms
  | [], _ => rfl
  | (c, val) :: rest, h => by
    simp only [armsAllCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubArms, evalArms,
      evalExpr_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp c h.1.1,
      evalExpr_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp val h.1.2,
      evalArms_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp rest h.2]

private theorem evalValues_replaceCorrSub (db : Tables α) (S : Stack α) (tbl : String)
    (ks : List String) (winFn : Option (AggFn × String)) (winAlias : String)
    (r : Row α) (hrks : ∀ k ∈ ks, (r k).isSome = true)
    (grp1 grp2 : List (Level α))
    (hgrp : (grp1 = [] ∧ grp2 = []) ∨
      (grp1 = [[r]] ∧ grp2 = [[winRow (db tbl) ks winFn winAlias r]])) :
    ∀ xs : List Expr,
      exprsAllCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 xs = true →
      evalValues db (S ++ [[winRow (db tbl) ks winFn winAlias r]]) grp2
        (replaceCorrSubExprs S.length tbl ks winFn winAlias xs) =
      evalValues db (S ++ [[r]]) grp1 xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAllCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubExprs, evalValues,
      evalExpr_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp e h.1,
      evalValues_replaceCorrSub db S tbl ks winFn winAlias r hrks grp1 grp2 hgrp rest h.2]
end

private theorem holdsAll_replaceCorrSub (db : Tables α) (S : Stack α) (tbl : String)
    (ks : List String) (winFn : Option (AggFn × String)) (winAlias : String)
    (r : Row α) (hrks : ∀ k ∈ ks, (r k).isSome = true) :
    ∀ es : List Expr,
      exprsAllCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 es = true →
      holdsAll db (S ++ [[winRow (db tbl) ks winFn winAlias r]])
        (replaceCorrSubExprs S.length tbl ks winFn winAlias es) =
      holdsAll db (S ++ [[r]]) es
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAllCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubExprs, holdsAll,
      evalExpr_replaceCorrSub db S tbl ks winFn winAlias r hrks [] [] (Or.inl ⟨rfl, rfl⟩) e h.1,
      holdsAll_replaceCorrSub db S tbl ks winFn winAlias r hrks rest h.2]

private theorem evalItems_replaceCorrSub (db : Tables α) (S : Stack α) (tbl : String)
    (ks : List String) (winFn : Option (AggFn × String)) (winAlias : String)
    (r : Row α) (hrks : ∀ k ∈ ks, (r k).isSome = true) :
    ∀ its : List (Expr × String),
      itemsAllCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 its = true →
      evalItems db (S ++ [[winRow (db tbl) ks winFn winAlias r]]) [[winRow (db tbl) ks winFn winAlias r]]
        (replaceCorrSubItems S.length tbl ks winFn winAlias its) =
      evalItems db (S ++ [[r]]) [[r]] its
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp only [itemsAllCols, Bool.and_eq_true] at h
    simp only [replaceCorrSubItems, evalItems,
      evalExpr_replaceCorrSub db S tbl ks winFn winAlias r hrks _ _ (Or.inr ⟨rfl, rfl⟩) e h.1,
      evalItems_replaceCorrSub db S tbl ks winFn winAlias r hrks rest h.2]

private theorem replaceCorrSubExprs_mem (lvl : Nat) (tbl : String) (ks : List String)
    (winFn : Option (AggFn × String)) (winAlias : String) {e : Expr} :
    ∀ {es : List Expr}, e ∈ es →
      replaceCorrSubExpr lvl tbl ks winFn winAlias e ∈ replaceCorrSubExprs lvl tbl ks winFn winAlias es
  | [], h => by cases h
  | x :: xs, h => by
    simp only [replaceCorrSubExprs, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr (replaceCorrSubExprs_mem lvl tbl ks winFn winAlias h)

private theorem rewriteCorrSubWindow_sound (db : Tables α) (S : Stack α) (q q' : Select)
    (h : rewriteCorrSubWindow S.length q = some q') :
    evalSelect db S q' = evalSelect db S q := by
  unfold rewriteCorrSubWindow at h
  split at h
  · rename_i d items tbl filter ord off lim
    dsimp only at h
    split at h
    · rename_i ks winFn _
      split at h
      · rename_i hnn_cond
        simp only [Bool.and_eq_true] at hnn_cond
        obtain ⟨_, hnn_all⟩ := hnn_cond
        split at h
        · rename_i winAlias _
          split at h
          · rename_i hunused
            cases h
            simp only [isWinAliasUnused, Bool.and_eq_true] at hunused
            obtain ⟨⟨hne_wk_all, hitems_ok⟩, hfilter_ok⟩ := hunused
            have hne_wk : ∀ k ∈ ks, winAlias ≠ k := fun k hk =>
              bne_iff_ne.mp (List.all_eq_true.mp hne_wk_all k hk)
            simp only [evalSelect]
            have hout :
                (((evalFroms db S [.item (.windowAgg tbl ks winFn winAlias)] [[]]).filter fun lv =>
                    holdsAll db (S ++ [lv]) (replaceCorrSubExprs S.length tbl ks winFn winAlias filter)).map
                    fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2
                      (replaceCorrSubItems S.length tbl ks winFn winAlias items)) =
                (((evalFroms db S [.item (.table tbl)] [[]]).filter fun lv =>
                    holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])).map
                    (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
              simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.nil_append, evalItem, evalWindowAgg_eq_map, List.map_map]
              rw [map_filter_map_eq_flatMap, map_filter_map_eq_flatMap]
              apply congrArg List.flatten
              apply List.map_congr_left
              intro r _
              by_cases hall_some : ks.all (fun k => (r k).isSome) = true
              · have hrks : ∀ k ∈ ks, (r k).isSome = true := List.all_eq_true.mp hall_some
                have hf := holdsAll_replaceCorrSub db S tbl ks winFn winAlias r hrks filter hfilter_ok
                have hi := evalItems_replaceCorrSub db S tbl ks winFn winAlias r hrks items hitems_ok
                simp [hf, hi]
              · obtain ⟨k0, hk0_mem, hrk0⟩ :=
                  exists_none_of_all_isSome_false r ks (Bool.eq_false_iff.mpr hall_some)
                obtain ⟨e_nn, he_nn_mem, he_nn⟩ :=
                  List.any_eq_true.mp (List.all_eq_true.mp hnn_all k0 hk0_mem)
                have hf1 : holdsAll db (S ++ [[r]]) filter = false := by
                  rw [holdsAll_all]
                  cases hall : filter.all (fun e => isTrue (evalExpr db (S ++ [[r]]) [] e)) with
                  | false => rfl
                  | true =>
                    exfalso
                    have ht := List.all_eq_true.mp hall e_nn he_nn_mem
                    have hf := guaranteesNonNull_false_of_none db S k0 r hrk0 e_nn he_nn
                    rw [hf] at ht; cases ht
                have hf2 : holdsAll db (S ++ [[winRow (db tbl) ks winFn winAlias r]])
                    (replaceCorrSubExprs S.length tbl ks winFn winAlias filter) = false := by
                  rw [holdsAll_all]
                  cases hall : (replaceCorrSubExprs S.length tbl ks winFn winAlias filter).all
                      (fun e => isTrue (evalExpr db (S ++ [[winRow (db tbl) ks winFn winAlias r]]) [] e)) with
                  | false => rfl
                  | true =>
                    exfalso
                    have hmem' := replaceCorrSubExprs_mem S.length tbl ks winFn winAlias he_nn_mem
                    have ht := List.all_eq_true.mp hall _ hmem'
                    have hnn' := guaranteesNonNull_replaceCorrSub S.length tbl ks k0 winFn winAlias e_nn he_nn
                    have hrwk : winRow (db tbl) ks winFn winAlias r k0 = none := by
                      rw [winRow_ne _ _ _ _ _ _ (hne_wk k0 hk0_mem).symm, hrk0]
                    have hf := guaranteesNonNull_false_of_none db S k0 _ hrwk _ hnn'
                    rw [hf] at ht; cases ht
                simp [hf1, hf2]
            rw [hout]
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-! ### Top-level soundness for `windowRewrite` -/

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

/-! ### Soundness of Rewrite 3 (`notExistsTop1ToWindow`) -/

private theorem max_eq_some_iff (hl : MaxOrderLaws α) (vals : List α) (rv : α) (hrv : rv ∈ vals) :
    Scalar.max vals = some rv ↔ ∀ w ∈ vals, Scalar.compare w rv ≠ some .gt := by
  have hne : vals ≠ [] := by rintro rfl; cases hrv
  obtain ⟨m, hmax, hm_mem, hm_ge⟩ := hl.max_spec vals hne
  rw [hmax]
  constructor
  · intro heq; cases heq; exact hm_ge
  · intro hrv_ge
    have : m = rv := hl.eq_of_not_gt m rv (hrv_ge m hm_mem) (hm_ge rv hrv)
    rw [this]

private def isGtOpt (x : Option α) (rv : α) : Bool :=
  match x with
  | some w => Scalar.compare w rv == some .gt
  | none => false

private theorem matchStrictGt_eval (hl : MaxOrderLaws α) (db : Tables α) (S : Stack α)
    (v : String) (r r' : Row α) (rv : α) (hrv : r v = some rv) (e : Expr)
    (h : matchStrictGt S.length e = some v) :
    isTrue (evalExpr db (S ++ [[r]] ++ [[r']]) [] e) = isGtOpt (r' v) rv := by
  have h1 : (S ++ [[r], [r']])[S.length + 1]? = some [r'] := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
  have h2 : (S ++ [[r], [r']])[S.length]? = some [r] := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  cases e with
  | cmp op e1 e2 =>
    cases op with
    | gt =>
      cases e1 with
      | col l1 p1 v1 =>
        cases p1 with
        | zero =>
          cases e2 with
          | col l2 p2 v2 =>
            cases p2 with
            | zero =>
              simp only [matchStrictGt] at h
              split at h
              · rename_i hc
                cases h
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
                simp only [evalExpr, lookupCol, List.append_assoc, List.cons_append,
                  List.nil_append, h1, h2, List.getElem?_cons_zero, hrv]
                cases hrv' : r' v with
                | none => simp [cmpCell, isTrue, truthOf, isGtOpt]
                | some w =>
                  simp only [cmpCell, cmpVal, isGtOpt]
                  cases hc' : Scalar.compare w rv with
                  | none => simp [isTrue, truthOf]
                  | some o => cases o <;> simp [isTrue, truthOf, Scalar.truth_ofBool]
              · simp at h
            | succ _ => simp [matchStrictGt] at h
          | _ => simp [matchStrictGt] at h
        | succ _ => simp [matchStrictGt] at h
      | _ => simp [matchStrictGt] at h
    | lt =>
      cases e1 with
      | col l1 p1 v1 =>
        cases p1 with
        | zero =>
          cases e2 with
          | col l2 p2 v2 =>
            cases p2 with
            | zero =>
              simp only [matchStrictGt] at h
              split at h
              · rename_i hc
                cases h
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
                simp only [evalExpr, lookupCol, List.append_assoc, List.cons_append,
                  List.nil_append, h1, h2, List.getElem?_cons_zero, hrv]
                cases hrv' : r' v with
                | none => simp [cmpCell, isTrue, truthOf, isGtOpt]
                | some w =>
                  simp only [cmpCell, cmpVal, isGtOpt]
                  apply Bool.eq_iff_iff.mpr
                  have hiff := hl.compare_lt_iff_gt rv w
                  cases hc1 : Scalar.compare rv w <;> cases hc2 : Scalar.compare w rv <;>
                    simp [isTrue, truthOf, Scalar.truth_ofBool] at hiff ⊢
                  · rename_i o1; cases o1 <;> simp_all
                  · rename_i o2; cases o2 <;> simp_all
                  · rename_i o1 o2; cases o1 <;> cases o2 <;> simp_all
              · simp at h
            | succ _ => simp [matchStrictGt] at h
          | _ => simp [matchStrictGt] at h
        | succ _ => simp [matchStrictGt] at h
      | _ => simp [matchStrictGt] at h
    | _ => simp [matchStrictGt] at h
  | _ => simp [matchStrictGt] at h

private theorem extractTop1CondsAux_eval (hl : MaxOrderLaws α) (db : Tables α) (S : Stack α)
    (r r' : Row α) :
    ∀ (conds : List Expr) (ks : List String) (vOpt : Option String),
      extractTop1CondsAux S.length conds = some (ks, vOpt) →
      (∀ k ∈ ks, (r k).isSome = true) →
      (match vOpt with
       | none => holdsAll db (S ++ [[r]] ++ [[r']]) conds = (ks.map r' == ks.map r)
       | some v => ∀ rv : α, r v = some rv →
           holdsAll db (S ++ [[r]] ++ [[r']]) conds = ((ks.map r' == ks.map r) && isGtOpt (r' v) rv))
  | [], ks, vOpt, h, _ => by
    simp only [extractTop1CondsAux, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | e :: rest, ks, vOpt, h, hrks => by
    simp only [extractTop1CondsAux] at h
    cases hrest : extractTop1CondsAux S.length rest with
    | none => simp [hrest] at h
    | some pair =>
      rcases pair with ⟨ks', vOpt'⟩
      simp only [hrest] at h
      cases heq : matchCorrEq S.length e with
      | some k =>
        simp only [heq, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have ih := extractTop1CondsAux_eval hl db S r r' rest ks' vOpt' hrest
          (fun k' hk' => hrks k' (List.mem_cons_of_mem _ hk'))
        have hm := matchCorrEq_eval db S k r r' (hrks k (List.mem_cons_self ..)) e heq
        cases vOpt' with
        | none =>
          simp only [holdsAll, hm, ih, List.map_cons]
          by_cases h1 : r' k = r k <;> by_cases h2 : ks'.map r' = ks'.map r <;> simp [h1, h2]
        | some v =>
          intro rv hrv
          simp only [holdsAll, hm, ih rv hrv, List.map_cons]
          by_cases h1 : r' k = r k <;> by_cases h2 : ks'.map r' = ks'.map r <;> simp [h1, h2, Bool.and_assoc]
      | none =>
        simp only [heq] at h
        cases vOpt' with
        | some _ => simp at h
        | none =>
          cases hgt : matchStrictGt S.length e with
          | none => simp [hgt] at h
          | some v =>
            simp only [hgt, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            subst h1; subst h2
            intro rv hrv
            have ih := extractTop1CondsAux_eval hl db S r r' rest ks' none hrest hrks
            have hm := matchStrictGt_eval hl db S v r r' rv hrv e hgt
            rw [holdsAll, hm, ih, Bool.and_comm]

private theorem isEmpty_map_eq {β γ : Type} (f : β → γ) (xs : List β) :
    (xs.map f).isEmpty = xs.isEmpty := by
  cases xs <;> rfl

private theorem evalSelect_notExistsTop1 (hl : MaxOrderLaws α) (db : Tables α) (S : Stack α)
    (tbl : String) (ks : List String) (v winAlias : String)
    (hne_wv : winAlias ≠ v)
    (r : Row α) (hr_mem : r ∈ db tbl)
    (hrks : ∀ k ∈ ks, (r k).isSome = true) (rv : α) (hrv : r v = some rv)
    (q : Select) (h : matchNotExistsTop1 S.length tbl q = some (ks, v)) :
    isTrue (evalExpr db (S ++ [[r]]) [] (.not (.exists q))) =
      isTrue (evalExpr db (S ++ [[winRow (db tbl) ks (some (.max, v)) winAlias r]]) []
        (.cmp .eq (.col S.length 0 v) (.col S.length 0 winAlias))) := by
  unfold matchNotExistsTop1 at h
  split at h
  · rename_i subItems tbl2 conds
    split at h
    · simp at h
    · rename_i htbl
      have htbl' : tbl2 = tbl := by simpa using htbl
      cases htbl'
      unfold extractTop1Conds at h
      cases haux : extractTop1CondsAux S.length (flattenAndList conds) with
      | none => simp [haux] at h
      | some pair =>
        rcases pair with ⟨ks', vOpt⟩
        simp only [haux] at h
        cases vOpt with
        | none => simp at h
        | some v' =>
          simp only at h
          split at h
          · simp at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨h1, h2⟩ := h
            subst h1; subst h2
            have hlhs : isTrue (evalExpr db (S ++ [[r]]) [] (.not (.exists
                (.mk false subItems [.item (.table tbl)] conds none [] 0 none)))) =
                ((db tbl).filter fun r' => (ks'.map r' == ks'.map r) && isGtOpt (r' v') rv).isEmpty := by
              simp only [evalExpr, notCell, boolCell, truthOf, Option.some_bind,
                Scalar.truth_ofBool, not3, Option.map, isTrue_ofBool, Bool.not_not]
              simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.nil_append, evalItem, Bool.false_eq_true, ↓reduceIte,
                orderRows_nil, window, List.drop_zero, isEmpty_map_eq]
              rw [List.filter_map, isEmpty_map_eq]
              congr 1
              apply List.filter_congr
              intro r' _
              simp only [Function.comp_apply]
              rw [← holdsAll_flattenAndList]
              exact extractTop1CondsAux_eval hl db S r r' (flattenAndList conds) ks' (some v') haux hrks rv hrv
            rw [hlhs]
            let part := (db tbl).filter fun r' => ks'.map r' == ks'.map r
            let vals := (part.map fun r' => r' v').filterMap id
            have hrhs : isTrue (evalExpr db (S ++ [[winRow (db tbl) ks' (some (.max, v')) winAlias r]]) []
                (.cmp .eq (.col S.length 0 v') (.col S.length 0 winAlias))) =
                decide (Scalar.max vals = some rv) := by
              simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero]
              rw [winRow_ne _ _ _ _ _ _ hne_wv.symm, hrv, winRow_self]
              simp only [evalWinFn, aggCells]
              apply Bool.eq_iff_iff.mpr
              rw [isTrue_cmpCell_eq_iff, decide_eq_true_eq]
              constructor
              · rintro ⟨w, hw1, hw2⟩; cases hw1; exact hw2
              · intro hm; exact ⟨rv, rfl, hm⟩
            rw [hrhs]
            have hrv_mem : rv ∈ vals := by
              refine List.mem_filterMap.mpr ⟨some rv, ?_, rfl⟩
              exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr_mem, by simp⟩, hrv⟩
            apply Bool.eq_iff_iff.mpr
            rw [decide_eq_true_eq, max_eq_some_iff hl vals rv hrv_mem, List.isEmpty_iff,
              List.filter_eq_nil_iff]
            constructor
            · intro hnil w hw
              obtain ⟨opt, hopt_mem, hopt_id⟩ := List.mem_filterMap.mp hw
              obtain ⟨r', hr'_part, hr'_v⟩ := List.mem_map.mp hopt_mem
              simp only [id] at hopt_id
              subst hopt_id
              have hr'_db := (List.mem_filter.mp hr'_part).1
              have hr'_key := (List.mem_filter.mp hr'_part).2
              have hnot := hnil r' hr'_db
              simp only [hr'_key, Bool.true_and, hr'_v, isGtOpt, beq_iff_eq] at hnot
              exact hnot
            · intro hmax r' hr'_db hcond
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨hkey, hgt⟩ := hcond
              cases hrv' : r' v' with
              | none => simp [hrv', isGtOpt] at hgt
              | some w =>
                simp only [hrv', isGtOpt, beq_iff_eq] at hgt
                have hw_mem : w ∈ vals := List.mem_filterMap.mpr
                  ⟨some w, List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨hr'_db, hkey⟩, hrv'⟩, rfl⟩
                exact hmax w hw_mem hgt
  · simp at h

private theorem guaranteesNonNull_not_matchNotExists (lvl : Nat) (tbl k : String) (e : Expr)
    (h : guaranteesNonNull lvl k e = true) :
    matchNotExistsTop1Expr lvl tbl e = none := by
  cases e <;> simp [guaranteesNonNull] at h <;> rfl

private theorem holdsAll_replaceNotExists (hl : MaxOrderLaws α) (db : Tables α) (S : Stack α)
    (tbl : String) (ks : List String) (v winAlias : String)
    (hne_wv : winAlias ≠ v)
    (r : Row α) (hr_mem : r ∈ db tbl)
    (hrks : ∀ k ∈ ks, (r k).isSome = true) (rv : α) (hrv : r v = some rv) :
    ∀ es : List Expr,
      exprsAllCols none (fun l pos c => !(l == S.length && pos == 0 && c == winAlias)) 0 es = true →
      holdsAll db (S ++ [[winRow (db tbl) ks (some (.max, v)) winAlias r]])
        (es.map fun e =>
          if matchNotExistsTop1Expr S.length tbl e == some (ks, v) then
            .cmp .eq (.col S.length 0 v) (.col S.length 0 winAlias)
          else e) =
      holdsAll db (S ++ [[r]]) es
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAllCols, Bool.and_eq_true] at h
    simp only [List.map_cons, holdsAll]
    rw [holdsAll_replaceNotExists hl db S tbl ks v winAlias hne_wv r hr_mem hrks rv hrv rest h.2]
    congr 1
    by_cases hm : (matchNotExistsTop1Expr S.length tbl e == some (ks, v)) = true
    · rw [if_pos hm]
      have hm' : matchNotExistsTop1Expr S.length tbl e = some (ks, v) := beq_iff_eq.mp hm
      cases e with
      | not inner =>
        cases inner with
        | «exists» q =>
          exact (evalSelect_notExistsTop1 hl db S tbl ks v winAlias hne_wv r hr_mem hrks rv hrv q hm').symm
        | _ => simp [matchNotExistsTop1Expr] at hm'
      | _ => simp [matchNotExistsTop1Expr] at hm'
    · rw [if_neg hm]
      rw [evalExpr_unused_winAlias db S winAlias r _ (winRow_ne (db tbl) ks (some (.max, v)) winAlias r) e h.1]

private theorem rewriteNotExistsTop1_sound (hl : MaxOrderLaws α) (db : Tables α) (S : Stack α)
    (q q' : Select) (h : rewriteNotExistsTop1 S.length q = some q') :
    evalSelect db S q' = evalSelect db S q := by
  unfold rewriteNotExistsTop1 at h
  split at h
  · rename_i d items tbl filter ord off lim
    dsimp only at h
    split at h
    · rename_i ks v _
      split at h
      · rename_i hnn_cond
        simp only [Bool.and_eq_true] at hnn_cond
        obtain ⟨⟨_, hnn_ks⟩, hnn_v⟩ := hnn_cond
        split at h
        · rename_i winAlias _
          split at h
          · rename_i hunused
            cases h
            let flatFilter := flattenAndList filter
            simp only [isWinAliasUnused, Bool.and_eq_true] at hunused
            obtain ⟨⟨hne_all, hitems_ok⟩, hfilter_ok⟩ := hunused
            have hne_avoid : ∀ c ∈ v :: ks, winAlias ≠ c := fun c hc =>
              bne_iff_ne.mp (List.all_eq_true.mp hne_all c hc)
            have hne_wv : winAlias ≠ v := hne_avoid v (List.mem_cons_self ..)
            let filter' := flatFilter.map fun e =>
              if matchNotExistsTop1Expr S.length tbl e == some (ks, v) then
                .cmp .eq (.col S.length 0 v) (.col S.length 0 winAlias)
              else e
            simp only [evalSelect]
            have hout :
                (((evalFroms db S [.item (.windowAgg tbl ks (some (.max, v)) winAlias)] [[]]).filter fun lv =>
                    holdsAll db (S ++ [lv]) filter').map fun lv => (lv, [lv])).map
                    (fun p => evalItems db (S ++ [p.1]) p.2 items) =
                (((evalFroms db S [.item (.table tbl)] [[]]).filter fun lv =>
                    holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])).map
                    (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
              simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                List.nil_append, evalItem, evalWindowAgg_eq_map, List.map_map]
              rw [map_filter_map_eq_flatMap, map_filter_map_eq_flatMap]
              apply congrArg List.flatten
              apply List.map_congr_left
              intro r hr_mem
              by_cases hall_some : (v :: ks).all (fun c => (r c).isSome) = true
              · have hall_c : ∀ c ∈ v :: ks, (r c).isSome = true := List.all_eq_true.mp hall_some
                have hrks : ∀ k ∈ ks, (r k).isSome = true := fun k hk =>
                  hall_c k (List.mem_cons_of_mem _ hk)
                have hrv_some : (r v).isSome = true := hall_c v (List.mem_cons_self ..)
                cases hrv : r v with
                | none => simp [hrv] at hrv_some
                | some rv =>
                  have hf : holdsAll db (S ++ [[winRow (db tbl) ks (some (.max, v)) winAlias r]]) filter' =
                      holdsAll db (S ++ [[r]]) filter := by
                    rw [← holdsAll_flattenAndList db (S ++ [[r]]) filter]
                    exact holdsAll_replaceNotExists hl db S tbl ks v winAlias hne_wv r hr_mem hrks rv hrv flatFilter hfilter_ok
                  have hi : evalItems db (S ++ [[winRow (db tbl) ks (some (.max, v)) winAlias r]])
                        [[winRow (db tbl) ks (some (.max, v)) winAlias r]] items =
                      evalItems db (S ++ [[r]]) [[r]] items :=
                    evalItems_unused_winAlias db S winAlias r _
                      (winRow_ne (db tbl) ks (some (.max, v)) winAlias r) items hitems_ok
                  simp [hf, hi]
              · obtain ⟨c0, hc0_mem, hrc0⟩ :=
                  exists_none_of_all_isSome_false r (v :: ks) (Bool.eq_false_iff.mpr hall_some)
                have hnn_c0 : flatFilter.any (guaranteesNonNull S.length c0) = true := by
                  rcases List.mem_cons.mp hc0_mem with rfl | hk0
                  · exact hnn_v
                  · exact List.all_eq_true.mp hnn_ks c0 hk0
                obtain ⟨e_nn, he_nn_mem, he_nn⟩ := List.any_eq_true.mp hnn_c0
                have hf1 : holdsAll db (S ++ [[r]]) filter = false := by
                  rw [← holdsAll_flattenAndList, holdsAll_all]
                  cases hall : flatFilter.all (fun e => isTrue (evalExpr db (S ++ [[r]]) [] e)) with
                  | false => rfl
                  | true =>
                    exfalso
                    have ht := List.all_eq_true.mp hall e_nn he_nn_mem
                    have hf := guaranteesNonNull_false_of_none db S c0 r hrc0 e_nn he_nn
                    rw [hf] at ht; cases ht
                have hf2 : holdsAll db (S ++ [[winRow (db tbl) ks (some (.max, v)) winAlias r]]) filter' = false := by
                  rw [holdsAll_all]
                  cases hall : filter'.all (fun e => isTrue (evalExpr db (S ++ [[winRow (db tbl) ks (some (.max, v)) winAlias r]]) [] e)) with
                  | false => rfl
                  | true =>
                    exfalso
                    have hnotm := guaranteesNonNull_not_matchNotExists S.length tbl c0 e_nn he_nn
                    have he_nn_in' : e_nn ∈ filter' := by
                      apply List.mem_map.mpr
                      refine ⟨e_nn, he_nn_mem, ?_⟩
                      simp [hnotm]
                    have ht := List.all_eq_true.mp hall e_nn he_nn_in'
                    have hrwc0 : winRow (db tbl) ks (some (.max, v)) winAlias r c0 = none := by
                      rw [winRow_ne _ _ _ _ _ _ (hne_avoid c0 hc0_mem).symm, hrc0]
                    have hf := guaranteesNonNull_false_of_none db S c0 _ hrwc0 e_nn he_nn
                    rw [hf] at ht; cases ht
                simp [hf1, hf2]
            rw [hout]
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

private theorem notExistsTop1Select_sound (hl : MaxOrderLaws α) (db : Tables α) (S : Stack α)
    (q : Select) :
    evalSelect db S (notExistsTop1Select S.length q) = evalSelect db S q := by
  unfold notExistsTop1Select
  cases h : rewriteNotExistsTop1 S.length q with
  | some q' => exact rewriteNotExistsTop1_sound hl db S q q' h
  | none => rfl

theorem notExistsTop1ToWindow_sound (hl : MaxOrderLaws α) (db : Tables α) (q : Query) :
    evalQuery db (notExistsTop1ToWindow q) = evalQuery db q := by
  simpa [evalQuery, notExistsTop1ToWindow] using
    evalSelect_transformBottomUp (db := db)
      (onItem := fun _ it => it)
      (onSelect := notExistsTop1Select)
      (fun _ _ _ => rfl)
      (notExistsTop1Select_sound hl db)
      [] q

end Soundness

end CypherLean.Sql
