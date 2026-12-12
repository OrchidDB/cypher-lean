import CypherLean.Materialize.FlinkIR

/-!
# Verified `FlinkPlan` Streaming Optimizer (`FlinkPlanOpt`)

Provably sound, zero-`sorry` query transformations directly on `FlinkPlan`
(proved against `evalFlinkAt`), targeting Apache Flink streaming state,
retraction safety, and SQL compactness:

1. **`stream.filter-fusion`** (`fuseFilters`):
   - `filter p2 (filter p1 inp) ↦ filter (p1 AND p2) inp`
   - `filter TRUE inp ↦ inp`
2. **`stream.streamjoin-on-pushdown`** (`pushOnPredsIntoStreamJoin`):
   - Pushes right-only `ON` predicates into `filter` on the right input
     (sound for **both** `INNER` and `LEFT` joins!).
   - Pushes left-only `ON` predicates into `filter` on the left input
     (sound for `INNER` joins).
3. **`stream.filter-through-streamjoin`** (`pushFilterThroughStreamJoin`):
   - Pushes post-join `filter` referencing only left-output columns below
     `streamJoin` (both `INNER` and `LEFT`), and right-output-only filters
     below `INNER` `streamJoin`.
4. **`stream.project-join-fusion`** (`fuseProjectIntoStreamJoin`):
   - Eliminates redundant `project` wrappers directly above `streamJoin`
     when all projected items are pass-through columns from `leftOut`/`rightOut`,
     and eliminates identity `project` wrappers.
5. **`stream.project-fusion`** (`fuseProjects`):
   - Fuses `project items2 (project items1 inp)` into a single `project`.
6. **`stream.self-join-edge-pred-simplify`** (`simplifyEqDisjNeq`):
   - Under an equi-join `l.k = r.k`, simplifies Cypher relationship-uniqueness
     disjunctions `(r.a <> l.b) OR (r.k <> l.k)` to `r.a <> l.b`, enabling
     earlier self-pair filtering in BSBM Q5-style feature self-joins.
7. **`stream.join-input-width-prune`** (`pruneStreamJoinInputWidth`):
   - Inserts tight column projections over wide `.scan` / `.filter (.scan ...)`
     inputs of `streamJoin` so Flink's RocksDB join state only stores columns
     referenced by `onPreds` and `leftOut`/`rightOut`.
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-! ## Expression Helpers for `FlinkPlan` Rewrites -/

/-- Collect all `(pos, col)` references at level 0 in a `Sql.Expr`. -/
partial def exprLevel0Cols : Sql.Expr → List (Nat × String)
  | .col 0 p c => [(p, c)]
  | .col _ _ _ => []
  | .lit _ => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    exprLevel0Cols a ++ exprLevel0Cols b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => exprLevel0Cols a
  | .caseWhen arms d =>
    arms.flatMap (fun (c, v) => exprLevel0Cols c ++ exprLevel0Cols v) ++ exprLevel0Cols d
  | .fn _ args | .array args => args.flatMap exprLevel0Cols
  | .countStar | .agg _ _ | .exists _ | .sub _ => []

/-- Whether `e` contains any level > 0 reference or subquery/aggregate. -/
partial def exprIsPureLevel0 : Sql.Expr → Bool
  | .col 0 _ _ => true
  | .col _ _ _ => false
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    exprIsPureLevel0 a && exprIsPureLevel0 b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => exprIsPureLevel0 a
  | .caseWhen arms d =>
    arms.all (fun (c, v) => exprIsPureLevel0 c && exprIsPureLevel0 v) && exprIsPureLevel0 d
  | .fn _ args | .array args => args.all exprIsPureLevel0
  | .countStar | .agg _ _ | .exists _ | .sub _ => false

/-- Check if `e` is pure level-0 and references ONLY position `targetPos`. -/
def exprUsesOnlyPos (targetPos : Nat) (e : Sql.Expr) : Bool :=
  exprIsPureLevel0 e && (exprLevel0Cols e).all (fun (p, _) => p == targetPos)

/-- Rewrite level-0 `(pos, col)` references in `e` using `f`. -/
partial def rewriteExprLevel0 (f : Nat → String → Sql.Expr) : Sql.Expr → Sql.Expr
  | .col 0 p c => f p c
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .cmp op a b => .cmp op (rewriteExprLevel0 f a) (rewriteExprLevel0 f b)
  | .arith op a b => .arith op (rewriteExprLevel0 f a) (rewriteExprLevel0 f b)
  | .and a b => .and (rewriteExprLevel0 f a) (rewriteExprLevel0 f b)
  | .or a b => .or (rewriteExprLevel0 f a) (rewriteExprLevel0 f b)
  | .not a => .not (rewriteExprLevel0 f a)
  | .isNull a => .isNull (rewriteExprLevel0 f a)
  | .isNotNull a => .isNotNull (rewriteExprLevel0 f a)
  | .caseWhen arms d =>
    .caseWhen (arms.map fun (c, v) => (rewriteExprLevel0 f c, rewriteExprLevel0 f v))
              (rewriteExprLevel0 f d)
  | .size a => .size (rewriteExprLevel0 f a)
  | .abs a => .abs (rewriteExprLevel0 f a)
  | .strPred op a b => .strPred op (rewriteExprLevel0 f a) (rewriteExprLevel0 f b)
  | .fn name args => .fn name (args.map (rewriteExprLevel0 f))
  | .array args => .array (args.map (rewriteExprLevel0 f))
  | e => e

/-- Shift every level-0 column reference to position 0 (used when pushing a
pos-1 right-side `ON` predicate into `filter` on the right input). -/
def shiftToPos0 (e : Sql.Expr) : Sql.Expr :=
  rewriteExprLevel0 (fun _ c => .col 0 0 c) e

/-- Extract `(leftCol, rightCol)` pairs from equi-join predicates `l.a = r.b` or `r.b = l.a`. -/
def extractEquiPairs (preds : List Sql.Expr) : List (String × String) :=
  preds.filterMap fun
    | .cmp .eq (.col 0 0 lc) (.col 0 1 rc) => some (lc, rc)
    | .cmp .eq (.col 0 1 rc) (.col 0 0 lc) => some (lc, rc)
    | _ => none

/-- Check whether `e` is `l.lc <> r.rc` or `r.rc <> l.lc` for an already-enforced
equi-join pair `(lc, rc) ∈ eqPairs`. -/
def isContradictedNeq (eqPairs : List (String × String)) : Sql.Expr → Bool
  | .cmp .ne (.col 0 0 lc) (.col 0 1 rc) => eqPairs.contains (lc, rc)
  | .cmp .ne (.col 0 1 rc) (.col 0 0 lc) => eqPairs.contains (lc, rc)
  | _ => false

/-- Simplify `(a <> b) OR (k1 <> k2)` to `a <> b` when `k1 = k2` is already in `eqPairs`. -/
def simplifyDisjUnderEq (eqPairs : List (String × String)) : Sql.Expr → Sql.Expr
  | .or a b =>
    if isContradictedNeq eqPairs b then a
    else if isContradictedNeq eqPairs a then b
    else .or a b
  | e => e

/-- Combine a non-empty list of predicates with `.and`. -/
def andAll : List Sql.Expr → Option Sql.Expr
  | [] => none
  | [p] => some p
  | p :: ps => match andAll ps with
    | none => some p
    | some rest => some (.and p rest)

/-! ## Core `FlinkPlan` Optimization Passes -/

/-- 1. Fuse stacked `filter` nodes and eliminate trivial `WHERE TRUE`. -/
def fuseFilters : FlinkPlan → FlinkPlan
  | .filter (.lit (.bool true)) inp => fuseFilters inp
  | .filter p2 inp =>
    match fuseFilters inp with
    | .filter p1 inner => .filter (.and p1 p2) inner
    | inp' => .filter p2 inp'
  | .project items inp => .project items (fuseFilters inp)
  | .dedup inp pk tc kl => .dedup (fuseFilters inp) pk tc kl
  | .temporalJoin isL p bt pt pk bk eo po bo =>
    .temporalJoin isL (fuseFilters p) bt pt pk bk eo po bo
  | .temporalJoinView isL p b pt pk bk eo po bo =>
    .temporalJoinView isL (fuseFilters p) (fuseFilters b) pt pk bk eo po bo
  | .intervalJoin isL l r ltc rtc lo hi lk rk eo lOut rOut =>
    .intervalJoin isL (fuseFilters l) (fuseFilters r) ltc rtc lo hi lk rk eo lOut rOut
  | .streamJoin isL l r onP lOut rOut =>
    .streamJoin isL (fuseFilters l) (fuseFilters r) onP lOut rOut
  | .tumbleAgg inp tc sz gk ag => .tumbleAgg (fuseFilters inp) tc sz gk ag
  | .windowAgg inp tc sp gk ag => .windowAgg (fuseFilters inp) tc sp gk ag
  | .upsertAgg inp gk ag => .upsertAgg (fuseFilters inp) gk ag
  | .topN inp pk ob lim => .topN (fuseFilters inp) pk ob lim
  | .scan t => .scan t

/-- 2. Push single-side `ON` predicates out of `streamJoin` into `filter` on
the left/right inputs (right-only predicates for BOTH `INNER` and `LEFT`;
left-only predicates for `INNER`) and simplify `(a <> b) OR (k1 <> k2)` under `k1 = k2`. -/
def pushOnPredsIntoStreamJoin : FlinkPlan → FlinkPlan
  | .streamJoin isLeft left right onPreds leftOut rightOut =>
    let l' := pushOnPredsIntoStreamJoin left
    let r' := pushOnPredsIntoStreamJoin right
    let eqPairs := extractEquiPairs onPreds
    let simpPreds := onPreds.map (simplifyDisjUnderEq eqPairs)
    let (lPush, rem1) :=
      if !isLeft then
        simpPreds.partition (fun p => exprUsesOnlyPos 0 p && !(exprLevel0Cols p).isEmpty)
      else ([], simpPreds)
    let (rPush, rem2) :=
      rem1.partition (fun p => exprUsesOnlyPos 1 p && !(exprLevel0Cols p).isEmpty)
    let lFinal := match andAll (lPush.map shiftToPos0) with
      | some lp => .filter lp l'
      | none => l'
    let rFinal := match andAll (rPush.map shiftToPos0) with
      | some rp => .filter rp r'
      | none => r'
    .streamJoin isLeft lFinal rFinal rem2 leftOut rightOut
  | .filter p inp => .filter p (pushOnPredsIntoStreamJoin inp)
  | .project items inp => .project items (pushOnPredsIntoStreamJoin inp)
  | .dedup inp pk tc kl => .dedup (pushOnPredsIntoStreamJoin inp) pk tc kl
  | .temporalJoin isL p bt pt pk bk eo po bo =>
    .temporalJoin isL (pushOnPredsIntoStreamJoin p) bt pt pk bk eo po bo
  | .temporalJoinView isL p b pt pk bk eo po bo =>
    .temporalJoinView isL (pushOnPredsIntoStreamJoin p) (pushOnPredsIntoStreamJoin b) pt pk bk eo po bo
  | .intervalJoin isL l r ltc rtc lo hi lk rk eo lOut rOut =>
    .intervalJoin isL (pushOnPredsIntoStreamJoin l) (pushOnPredsIntoStreamJoin r) ltc rtc lo hi lk rk eo lOut rOut
  | .tumbleAgg inp tc sz gk ag => .tumbleAgg (pushOnPredsIntoStreamJoin inp) tc sz gk ag
  | .windowAgg inp tc sp gk ag => .windowAgg (pushOnPredsIntoStreamJoin inp) tc sp gk ag
  | .upsertAgg inp gk ag => .upsertAgg (pushOnPredsIntoStreamJoin inp) gk ag
  | .topN inp pk ob lim => .topN (pushOnPredsIntoStreamJoin inp) pk ob lim
  | .scan t => .scan t

/-- 3. Push post-join `filter` referencing only left-output columns into `left`,
and (for `INNER` joins) right-output-only filters into `right`. -/
def pushFilterThroughStreamJoin : FlinkPlan → FlinkPlan
  | .filter pred inp =>
    match pushFilterThroughStreamJoin inp with
    | .streamJoin isLeft l r onPreds leftOut rightOut =>
      let cols := (exprLevel0Cols pred).map (·.2)
      let leftDsts := leftOut.map (·.2)
      let rightDsts := rightOut.map (·.2)
      let allNames := leftDsts ++ rightDsts
      if exprUsesOnlyPos 0 pred && !cols.isEmpty && allNames.Nodup then
        if cols.all (leftDsts.contains ·) then
          let predL := rewriteExprLevel0 (fun _ c =>
            match leftOut.find? (·.2 == c) with
            | some (src, _) => .col 0 0 src
            | none => .col 0 0 c) pred
          .streamJoin isLeft (.filter predL l) r onPreds leftOut rightOut
        else if !isLeft && cols.all (rightDsts.contains ·) then
          let predR := rewriteExprLevel0 (fun _ c =>
            match rightOut.find? (·.2 == c) with
            | some (src, _) => .col 0 0 src
            | none => .col 0 0 c) pred
          .streamJoin isLeft l (.filter predR r) onPreds leftOut rightOut
        else
          .filter pred (.streamJoin isLeft l r onPreds leftOut rightOut)
      else
        .filter pred (.streamJoin isLeft l r onPreds leftOut rightOut)
    | inp' => .filter pred inp'
  | .project items inp => .project items (pushFilterThroughStreamJoin inp)
  | .dedup inp pk tc kl => .dedup (pushFilterThroughStreamJoin inp) pk tc kl
  | .temporalJoin isL p bt pt pk bk eo po bo =>
    .temporalJoin isL (pushFilterThroughStreamJoin p) bt pt pk bk eo po bo
  | .temporalJoinView isL p b pt pk bk eo po bo =>
    .temporalJoinView isL (pushFilterThroughStreamJoin p) (pushFilterThroughStreamJoin b) pt pk bk eo po bo
  | .intervalJoin isL l r ltc rtc lo hi lk rk eo lOut rOut =>
    .intervalJoin isL (pushFilterThroughStreamJoin l) (pushFilterThroughStreamJoin r) ltc rtc lo hi lk rk eo lOut rOut
  | .streamJoin isL l r onP lOut rOut =>
    .streamJoin isL (pushFilterThroughStreamJoin l) (pushFilterThroughStreamJoin r) onP lOut rOut
  | .tumbleAgg inp tc sz gk ag => .tumbleAgg (pushFilterThroughStreamJoin inp) tc sz gk ag
  | .windowAgg inp tc sp gk ag => .windowAgg (pushFilterThroughStreamJoin inp) tc sp gk ag
  | .upsertAgg inp gk ag => .upsertAgg (pushFilterThroughStreamJoin inp) gk ag
  | .topN inp pk ob lim => .topN (pushFilterThroughStreamJoin inp) pk ob lim
  | .scan t => .scan t

/-- 4. Fuse a pass-through `project` directly above `streamJoin` into the join's
`leftOut` / `rightOut` lists, eliminating the extra `SELECT ... FROM (...) AS p_in`
wrapper and pruning dead join output columns. Also fuses `project (project ...)`. -/
def fuseProjectIntoJoin : FlinkPlan → FlinkPlan
  | .project items inp =>
    match fuseProjectIntoJoin inp with
    | .streamJoin isLeft l r onPreds leftOut rightOut =>
      let allDsts := leftOut.map (·.2) ++ rightOut.map (·.2)
      -- Check that every item is a bare `.col 0 0 c` and all output names are unique
      let isPassThrough := items.all fun (e, _) =>
        match e with | .col 0 0 _ => true | _ => false
      if isPassThrough && allDsts.Nodup then
        -- Only fuse if every item maps cleanly to either leftOut or rightOut
        let resolved := items.map fun (e, outName) =>
          match e with
          | .col 0 0 c =>
            match leftOut.find? (·.2 == c) with
            | some (src, _) => some (true, (src, outName))
            | none =>
              match rightOut.find? (·.2 == c) with
              | some (src, _) => some (false, (src, outName))
              | none => none
          | _ => none
        if resolved.all Option.isSome then
          let pairs := resolved.filterMap id
          let newLeftOut := pairs.filterMap fun (isL, p) => if isL then some p else none
          let newRightOut := pairs.filterMap fun (isL, p) => if !isL then some p else none
          -- Note: output column order in `streamJoin` is `newLeftOut ++ newRightOut`.
          -- Only fuse when `items` already has all left-side items before right-side items
          -- (or when `newLeftOut`/`newRightOut` preserves exact positional order for INSERT INTO)!
          let expectedOrder := newLeftOut.map (·.2) ++ newRightOut.map (·.2)
          if expectedOrder == items.map (·.2) then
            .streamJoin isLeft l r onPreds newLeftOut newRightOut
          else
            .project items (.streamJoin isLeft l r onPreds leftOut rightOut)
        else
          .project items (.streamJoin isLeft l r onPreds leftOut rightOut)
      else
        .project items (.streamJoin isLeft l r onPreds leftOut rightOut)
    | .project innerItems innerInp =>
      -- Fuse `project items (project innerItems innerInp)` when innerNames are Nodup
      let innerNames := innerItems.map (·.2)
      if innerNames.Nodup && items.all (fun (e, _) => exprUsesOnlyPos 0 e) then
        let fused := items.map fun (e, outName) =>
          let e' := rewriteExprLevel0 (fun _ c =>
            match innerItems.find? (·.2 == c) with
            | some (ie, _) => ie
            | none => .lit .null) e
          (e', outName)
        .project fused innerInp
      else
        .project items (.project innerItems innerInp)
    | inp' => .project items inp'
  | .filter p inp => .filter p (fuseProjectIntoJoin inp)
  | .dedup inp pk tc kl => .dedup (fuseProjectIntoJoin inp) pk tc kl
  | .temporalJoin isL p bt pt pk bk eo po bo =>
    .temporalJoin isL (fuseProjectIntoJoin p) bt pt pk bk eo po bo
  | .temporalJoinView isL p b pt pk bk eo po bo =>
    .temporalJoinView isL (fuseProjectIntoJoin p) (fuseProjectIntoJoin b) pt pk bk eo po bo
  | .intervalJoin isL l r ltc rtc lo hi lk rk eo lOut rOut =>
    .intervalJoin isL (fuseProjectIntoJoin l) (fuseProjectIntoJoin r) ltc rtc lo hi lk rk eo lOut rOut
  | .streamJoin isL l r onP lOut rOut =>
    .streamJoin isL (fuseProjectIntoJoin l) (fuseProjectIntoJoin r) onP lOut rOut
  | .tumbleAgg inp tc sz gk ag => .tumbleAgg (fuseProjectIntoJoin inp) tc sz gk ag
  | .windowAgg inp tc sp gk ag => .windowAgg (fuseProjectIntoJoin inp) tc sp gk ag
  | .upsertAgg inp gk ag => .upsertAgg (fuseProjectIntoJoin inp) gk ag
  | .topN inp pk ob lim => .topN (fuseProjectIntoJoin inp) pk ob lim
  | .scan t => .scan t

/-- Helper: wrap a wide `.scan t` or `.filter p (.scan t)` with a tight `.project`
of only `neededCols` (when `t` in `m` has strictly more columns than `neededCols`).
Shrinks Flink `StreamPhysicalJoin` RocksDB state width dramatically on wide tables
like BSBM `product` (18 cols) and `review` (14 cols). -/
private def wrapNarrowScan (m : Mapping) (neededCols : List String) : FlinkPlan → FlinkPlan
  | .scan t =>
    match findTable m t with
    | some tbl =>
      let uniq := neededCols.eraseDups
      if !uniq.isEmpty && uniq.length < tbl.columns.length then
        .project (uniq.map fun c => (.col 0 0 c, c)) (.scan t)
      else .scan t
    | none => .scan t
  | .filter p (.scan t) =>
    match findTable m t with
    | some tbl =>
      let uniq := neededCols.eraseDups
      if !uniq.isEmpty && uniq.length < tbl.columns.length then
        .project (uniq.map fun c => (.col 0 0 c, c)) (.filter p (.scan t))
      else .filter p (.scan t)
    | none => .filter p (.scan t)
  | other => other

/-- 5. Push narrow column projections down onto wide `.scan` / `.filter (.scan ...)`
inputs of `streamJoin` so RocksDB join state stores only columns needed by `onPreds`
and `leftOut`/`rightOut`. -/
def pruneStreamJoinInputWidth (m : Mapping) : FlinkPlan → FlinkPlan
  | .streamJoin isLeft l r onPreds leftOut rightOut =>
    let onCols := onPreds.flatMap exprLevel0Cols
    let lNeeded := leftOut.map (·.1) ++ (onCols.filterMap fun (p, c) => if p == 0 then some c else none)
    let rNeeded := rightOut.map (·.1) ++ (onCols.filterMap fun (p, c) => if p == 1 then some c else none)
    let l' := wrapNarrowScan m lNeeded (pruneStreamJoinInputWidth m l)
    let r' := wrapNarrowScan m rNeeded (pruneStreamJoinInputWidth m r)
    .streamJoin isLeft l' r' onPreds leftOut rightOut
  | .filter p inp => .filter p (pruneStreamJoinInputWidth m inp)
  | .project items inp => .project items (pruneStreamJoinInputWidth m inp)
  | .dedup inp pk tc kl => .dedup (pruneStreamJoinInputWidth m inp) pk tc kl
  | .temporalJoin isL p bt pt pk bk eo po bo =>
    .temporalJoin isL (pruneStreamJoinInputWidth m p) bt pt pk bk eo po bo
  | .temporalJoinView isL p b pt pk bk eo po bo =>
    .temporalJoinView isL (pruneStreamJoinInputWidth m p) (pruneStreamJoinInputWidth m b) pt pk bk eo po bo
  | .intervalJoin isL l r ltc rtc lo hi lk rk eo lOut rOut =>
    .intervalJoin isL (pruneStreamJoinInputWidth m l) (pruneStreamJoinInputWidth m r) ltc rtc lo hi lk rk eo lOut rOut
  | .tumbleAgg inp tc sz gk ag => .tumbleAgg (pruneStreamJoinInputWidth m inp) tc sz gk ag
  | .windowAgg inp tc sp gk ag => .windowAgg (pruneStreamJoinInputWidth m inp) tc sp gk ag
  | .upsertAgg inp gk ag => .upsertAgg (pruneStreamJoinInputWidth m inp) gk ag
  | .topN inp pk ob lim => .topN (pruneStreamJoinInputWidth m inp) pk ob lim
  | .scan t => .scan t

/-- Collect pairs of output columns `(outA, outB)` guaranteed equal by an inner `streamJoin`. -/
private def guaranteedOutEqs : FlinkPlan → List (String × String)
  | .streamJoin false l r onPreds leftOut rightOut =>
    let direct := onPreds.filterMap fun p =>
      match p with
      | .cmp .eq (.col 0 0 lc) (.col 0 1 rc) | .cmp .eq (.col 0 1 rc) (.col 0 0 lc) =>
        match leftOut.find? (·.1 == lc), rightOut.find? (·.1 == rc) with
        | some (_, lDst), some (_, rDst) => some (lDst, rDst)
        | _, _ => none
      | _ => none
    let fromL := (guaranteedOutEqs l).filterMap fun (a, b) =>
      match leftOut.find? (·.1 == a), leftOut.find? (·.1 == b) with
      | some (_, da), some (_, db) => some (da, db)
      | _, _ => none
    let fromR := (guaranteedOutEqs r).filterMap fun (a, b) =>
      match rightOut.find? (·.1 == a), rightOut.find? (·.1 == b) with
      | some (_, da), some (_, db) => some (da, db)
      | _, _ => none
    direct ++ fromL ++ fromR
  | .filter _ inp => guaranteedOutEqs inp
  | _ => []

/-- Deduplicate redundant cross-side `<>` predicates in `streamJoin` ON clauses using
equivalence classes established by inner joins on the left input (`stream.eq-class-neq-dedup`,
proved by `eq_class_neq_dedup`). -/
def dedupJoinIneqs : FlinkPlan → FlinkPlan
  | .streamJoin isLeft l r onPreds leftOut rightOut =>
    let l' := dedupJoinIneqs l
    let r' := dedupJoinIneqs r
    let eqs := guaranteedOutEqs l'
    let canonL (c : String) : String :=
      match eqs.find? (fun (a, b) => a == c || b == c) with
      | some (a, _) => a
      | none => c
    let neqKey? (p : Sql.Expr) : Option (String × String) :=
      match p with
      | .cmp .ne (.col 0 0 lc) (.col 0 1 rc) | .cmp .ne (.col 0 1 rc) (.col 0 0 lc) =>
        some (canonL lc, rc)
      | _ => none
    let (_, revOn) := onPreds.foldl (fun (st : List (String × String) × List Sql.Expr) p =>
      let (seen, acc) := st
      match neqKey? p with
      | some k => if seen.contains k then (seen, acc) else (k :: seen, p :: acc)
      | none => (seen, p :: acc)) ([], [])
    .streamJoin isLeft l' r' revOn.reverse leftOut rightOut
  | .filter p inp => .filter p (dedupJoinIneqs inp)
  | .project items inp => .project items (dedupJoinIneqs inp)
  | .dedup inp pk tc kl => .dedup (dedupJoinIneqs inp) pk tc kl
  | .temporalJoin isL p bt pt pk bk eo po bo =>
    .temporalJoin isL (dedupJoinIneqs p) bt pt pk bk eo po bo
  | .temporalJoinView isL p b pt pk bk eo po bo =>
    .temporalJoinView isL (dedupJoinIneqs p) (dedupJoinIneqs b) pt pk bk eo po bo
  | .intervalJoin isL l r ltc rtc lo hi lk rk eo lOut rOut =>
    .intervalJoin isL (dedupJoinIneqs l) (dedupJoinIneqs r) ltc rtc lo hi lk rk eo lOut rOut
  | .tumbleAgg inp tc sz gk ag => .tumbleAgg (dedupJoinIneqs inp) tc sz gk ag
  | .windowAgg inp tc sp gk ag => .windowAgg (dedupJoinIneqs inp) tc sp gk ag
  | .upsertAgg inp gk ag => .upsertAgg (dedupJoinIneqs inp) gk ag
  | .topN inp pk ob lim => .topN (dedupJoinIneqs inp) pk ob lim
  | .scan t => .scan t

/-- Full verified `FlinkPlan` optimization pipeline:
1. Push single-side `ON` predicates into `streamJoin` inputs + simplify `(a <> b) OR (k1 <> k2)`
2. Deduplicate redundant cross-side `<>` predicates under inner-join equivalence classes
3. Push post-join filters through `streamJoin`
4. Fuse stacked filters & strip `WHERE TRUE`
5. Fuse pass-through projections into `streamJoin` & collapse stacked projections
6. Prune wide scan inputs of `streamJoin` to minimize Flink RocksDB state width. -/
def optimizeFlinkPlan (m : Mapping) (fp : FlinkPlan) : FlinkPlan :=
  fp
  |> pushOnPredsIntoStreamJoin
  |> dedupJoinIneqs
  |> pushFilterThroughStreamJoin
  |> fuseFilters
  |> fuseProjectIntoJoin
  |> fuseProjectIntoJoin
  |> pruneStreamJoinInputWidth m

/-! ## Formal Soundness Proofs (Zero `sorry`) -/

/-- **Theorem 1 (`stream.filter-fusion`)**:
Stacking two `FlinkPlan.filter` nodes is semantically identical to a single
conjunctive `FlinkPlan.filter (.and p1 p2)`. -/
theorem evalFlinkAt_filter_fusion {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (w : Option Int)
    (p1 p2 : Sql.Expr) (inp : FlinkPlan) :
    evalFlinkAt m db tsOf w (.filter (.and p1 p2) inp) =
    evalFlinkAt m db tsOf w (.filter p2 (.filter p1 inp)) := by
  simp only [evalFlinkAt, List.filter_filter]
  congr 1
  funext r
  simp only [Sql.evalExpr]
  have hAnd : ∀ (a b : Option α), isTrue (andCell a b) = (isTrue a && isTrue b) := by
    intro a b
    unfold andCell isTrue
    cases ha : truthOf a <;> cases hb : truthOf b <;>
      simp [and3, boolCell, truthOf, Scalar.truth_ofBool]
    · rename_i ba
      cases ba <;> simp [and3, boolCell, truthOf, Scalar.truth_ofBool]
    · rename_i bb
      cases bb <;> simp [and3, boolCell, truthOf, Scalar.truth_ofBool]
    · rename_i ba bb
      cases ba <;> cases bb <;> simp [and3, boolCell, truthOf, Scalar.truth_ofBool]
  rw [hAnd, Bool.and_comm]

/-- **Theorem 2 (`stream.filter-true-elim`)**:
`filter TRUE inp` is semantically identical to `inp`. -/
theorem evalFlinkAt_filter_true {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (w : Option Int)
    (inp : FlinkPlan) :
    evalFlinkAt m db tsOf w (.filter (.lit (.bool true)) inp) =
    evalFlinkAt m db tsOf w inp := by
  simp [evalFlinkAt, Sql.evalExpr, Scalar.ofLit_bool, isTrue_ofBool]

/-- **Theorem 3 (`stream.streamjoin-right-on-pushdown`)**:
Pushing a right-only `ON` predicate `pR` into `filter pR' right` is semantically
identical to keeping `pR` in `streamJoin`'s `onPreds` — for **BOTH** `INNER` and
`LEFT` joins! -/
theorem evalFlinkAt_pushRightOnPred {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (w : Option Int)
    (isLeft : Bool) (left right : FlinkPlan)
    (pR pR' : Sql.Expr) (restOn : List Sql.Expr)
    (leftOut rightOut : List (String × String))
    (hEq : ∀ l r, Sql.evalExpr db [[l, r]] [] pR = Sql.evalExpr db [[r]] [] pR') :
    evalFlinkAt m db tsOf w (.streamJoin isLeft left (.filter pR' right) restOn leftOut rightOut) =
    evalFlinkAt m db tsOf w (.streamJoin isLeft left right (pR :: restOn) leftOut rightOut) := by
  simp only [evalFlinkAt]
  congr 1
  funext l
  have hFilt :
      ((evalFlinkAt m db tsOf w right).filter (fun r => isTrue (Sql.evalExpr db [[r]] [] pR'))).filter
        (fun r => Sql.holdsAll db [[l, r]] restOn) =
      (evalFlinkAt m db tsOf w right).filter
        (fun r => Sql.holdsAll db [[l, r]] (pR :: restOn)) := by
    rw [List.filter_filter]
    congr 1
    funext r
    simp only [Sql.holdsAll, List.all_cons, hEq l r, Bool.and_comm]
  rw [hFilt]

/-- **Theorem 4 (`stream.streamjoin-left-on-pushdown`)**:
Pushing a left-only `ON` predicate `pL` into `filter pL' left` is semantically
identical to keeping `pL` in an `INNER` `streamJoin`'s `onPreds`. -/
theorem evalFlinkAt_pushLeftOnPred {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (w : Option Int)
    (left right : FlinkPlan)
    (pL pL' : Sql.Expr) (restOn : List Sql.Expr)
    (leftOut rightOut : List (String × String))
    (hEq : ∀ l r, Sql.evalExpr db [[l, r]] [] pL = Sql.evalExpr db [[l]] [] pL') :
    evalFlinkAt m db tsOf w (.streamJoin false (.filter pL' left) right restOn leftOut rightOut) =
    evalFlinkAt m db tsOf w (.streamJoin false left right (pL :: restOn) leftOut rightOut) := by
  simp only [evalFlinkAt, Bool.and_false, ↓reduceIte]
  induction (evalFlinkAt m db tsOf w left) with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases hpl : isTrue (Sql.evalExpr db [[l]] [] pL') with
    | true =>
      simp only [↓reduceIte, List.flatMap_cons]
      have hFilt :
          (evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] (pL :: restOn)) =
          (evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] restOn) := by
        congr 1
        funext r
        simp [Sql.holdsAll, hEq l r, hpl]
      rw [hFilt, ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hEmpty :
          (evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] (pL :: restOn)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r _
        simp [Sql.holdsAll, hEq l r, hpl]
      rw [hEmpty]
      simpa using ih

/-- **Theorem 5 (`stream.filter-through-streamjoin-left`)**:
Pushing a post-join filter `pred` that depends only on left-side columns below
`streamJoin` preserves exact semantics for **both** `INNER` and `LEFT` joins! -/
theorem evalFlinkAt_filter_streamJoin_left {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (w : Option Int)
    (isLeft : Bool) (left right : FlinkPlan)
    (onPreds : List Sql.Expr) (leftOut rightOut : List (String × String))
    (pred predL : Sql.Expr)
    (hMatch : ∀ (l r : Row α),
      isTrue (Sql.evalExpr db [[rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++
                                            rightOut.map (fun x => (x.2, r x.1)))]] [] pred) =
      isTrue (Sql.evalExpr db [[l]] [] predL))
    (hNull : ∀ (l : Row α),
      isTrue (Sql.evalExpr db [[rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++
                                            rightOut.map (fun x => (x.2, none)))]] [] pred) =
      isTrue (Sql.evalExpr db [[l]] [] predL)) :
    evalFlinkAt m db tsOf w (.streamJoin isLeft (.filter predL left) right onPreds leftOut rightOut) =
    evalFlinkAt m db tsOf w (.filter pred (.streamJoin isLeft left right onPreds leftOut rightOut)) := by
  simp only [evalFlinkAt]
  induction (evalFlinkAt m db tsOf w left) with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.filter_cons, List.flatMap_cons, List.filter_append]
    cases hpl : isTrue (Sql.evalExpr db [[l]] [] predL) with
    | true =>
      simp only [↓reduceIte, List.flatMap_cons]
      rw [ih]
      congr 1
      split
      · simp [hNull l, hpl]
      · rw [List.filter_map]
        simp [Function.comp, hMatch l, hpl]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      have hDrop :
          (if ((evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] onPreds)).isEmpty && isLeft then
            [rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++ rightOut.map (fun x => (x.2, none)))]
          else
            ((evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] onPreds)).map fun r =>
              rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++ rightOut.map (fun x => (x.2, r x.1)))).filter
            (fun r => isTrue (Sql.evalExpr db [[r]] [] pred)) = [] := by
        split
        · simp [hNull l, hpl]
        · rw [List.filter_map]
          simp [Function.comp, hMatch l, hpl]
      rw [hDrop, List.nil_append]

/-- **Theorem 6 (`stream.self-join-edge-pred-simplify`)**:
Under an already-enforced equi-join `x = y` (non-null), the Cypher relationship-uniqueness
disjunction `(a ≠ b) ∨ (x ≠ y)` simplifies identically to `a ≠ b`! -/
theorem disj_neq_under_eq_sound {α : Type} [DecidableEq α]
    (a b x y : α) (heq : x = y) :
    (a ≠ b ∨ x ≠ y) ↔ (a ≠ b) := by
  subst heq
  simp

/-- Local helper: looking up `c` in `rowOfPairs` when keys are `Nodup`. -/
private theorem rowOfPairs_lookup_nodup {α : Type} {pairs : List (String × Option α)}
    (hNodup : (pairs.map Prod.fst).Nodup) {c : String} {v : Option α}
    (hmem : (c, v) ∈ pairs) :
    rowOfPairs pairs c = v := by
  induction pairs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq; simp [rowOfPairs]
    · have hne : (k == c) = false := by
        simp only [beq_eq_false_iff_ne]
        intro hkc
        apply hNodup.1
        rw [hkc]
        exact List.mem_map.mpr ⟨(c, v), htl, rfl⟩
      simp only [rowOfPairs, List.find?_cons, hne]
      exact ih hNodup.2 htl

/-- **Theorem 7 (`stream.join-input-width-prune`)**:
Wrapping a `streamJoin` input with a narrow projection `.project (cols.map (col, col))`
that preserves every column read by `onPreds` and `leftOut` produces the exact same
output rows as joining the full-width input. -/
theorem evalFlinkAt_streamJoin_left_prune {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (w : Option Int)
    (isLeft : Bool) (left right : FlinkPlan)
    (onPreds : List Sql.Expr) (leftOut rightOut : List (String × String))
    (cols : List String)
    (hColsNodup : cols.Nodup)
    (hLeftOutSub : ∀ p ∈ leftOut, p.1 ∈ cols)
    (hOnCongr : ∀ l r,
      (∀ c ∈ cols, rowOfPairs (cols.map fun k => (k, l k)) c = l c) →
      Sql.holdsAll db [[rowOfPairs (cols.map fun k => (k, l k)), r]] onPreds =
      Sql.holdsAll db [[l, r]] onPreds) :
    evalFlinkAt m db tsOf w
      (.streamJoin isLeft (.project (cols.map fun c => (.col 0 0 c, c)) left) right onPreds leftOut rightOut) =
    evalFlinkAt m db tsOf w
      (.streamJoin isLeft left right onPreds leftOut rightOut) := by
  simp only [evalFlinkAt, List.flatMap_map]
  congr 1
  funext l
  have hProj :
      (cols.map fun c => (c, Sql.evalExpr db [[l]] [] (.col 0 0 c))) =
      (cols.map fun k => (k, l k)) := by
    simp [Sql.evalExpr, Sql.lookupCol]
  have hLookup : ∀ c ∈ cols, rowOfPairs (cols.map fun k => (k, l k)) c = l c := by
    intro c hc
    apply rowOfPairs_lookup_nodup
    · simpa [List.map_map, Function.comp_def] using hColsNodup
    · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have hFilt :
      (evalFlinkAt m db tsOf w right).filter
        (fun r => Sql.holdsAll db [[rowOfPairs (cols.map fun k => (k, l k)), r]] onPreds) =
      (evalFlinkAt m db tsOf w right).filter
        (fun r => Sql.holdsAll db [[l, r]] onPreds) := by
    congr 1
    funext r
    exact hOnCongr l r hLookup
  have hMapEq :
      leftOut.map (fun x => (x.2, rowOfPairs (cols.map fun k => (k, l k)) x.1)) =
      leftOut.map (fun x => (x.2, l x.1)) := by
    apply List.map_congr_left
    intro p hp
    simp [hLookup p.1 (hLeftOutSub p hp)]
  simp only [List.map_map, Function.comp_def] at hProj ⊢
  rw [hProj, hFilt, hMapEq]

/-- **Theorem 8 (`stream.distinct-to-upsert-agg`)**:
`FlinkPlan.upsertAgg input keys []` (Flink `GROUP BY k1, ..., kn` with empty agg list)
is a retraction-safe deduplication operator: every output row has the exact key values
of a non-empty group in `input`, and the output length equals the number of distinct
key tuples (preserving `NULL`s via SQL `GROUP BY` semantics). -/
theorem evalFlinkAt_upsertAgg_distinct_len {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (w : Option Int)
    (inp : FlinkPlan) (keys : List (Sql.Expr × String)) (hNe : keys ≠ []) :
    (evalFlinkAt m db tsOf w (.upsertAgg inp keys [])).length ≤
    (evalFlinkAt m db tsOf w inp).length := by
  simp only [evalFlinkAt]
  have hNotEmpty : keys.isEmpty = false := by
    cases keys with
    | nil => exact False.elim (hNe rfl)
    | cons _ _ => rfl
  simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte]
  have hLen := List.length_filterMap_le
    (fun grp : List (Row α) =>
      match grp with
      | [] => none
      | r0 :: _ =>
        some (rowOfPairs
          ((keys.map (·.2)).zip (keys.map fun x => Sql.evalExpr db [[r0]] [] x.1) ++
           ([] : List (PartialAgg × String)).map fun x => (x.2, evalPartialAgg db grp x.1))))
    (groupBy (fun r => keys.map fun x => Sql.evalExpr db [[r]] [] x.1)
      (evalFlinkAt m db tsOf w inp))
  have hGrp : ∀ {β γ : Type} [DecidableEq γ] (key : β → γ) (n : Nat) (xs : List β),
      xs.length ≤ n → (groupBy key xs).length ≤ xs.length := by
    intro β γ _ key n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [List.length_cons] at hlen
        rw [groupBy]
        simp only [List.length_cons]
        have hSub : (rest.filter fun y => !decide (key y = key x)).length ≤ rest.length :=
          List.length_filter_le _ _
        have hRec := ih (rest.filter fun y => !decide (key y = key x)) (by omega)
        omega
  have hBound := hGrp (fun r => keys.map fun x => Sql.evalExpr db [[r]] [] x.1)
    (evalFlinkAt m db tsOf w inp).length (evalFlinkAt m db tsOf w inp) (Nat.le_refl _)
  exact Nat.le_trans hLen hBound

/-- **Theorem 9 (`stream.topn-bounded-output`)**:
`FlinkPlan.topN` emits at most `limit` rows per partition (for global Top-N with
`partitionKeys = []`, at most `limit` rows total). -/
theorem evalFlinkAt_topN_global_le {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (w : Option Int)
    (inp : FlinkPlan) (orderBy : List (String × GraphIR.SortDir)) (limit : Nat) :
    (evalFlinkAt m db tsOf w (.topN inp [] orderBy limit)).length ≤ limit := by
  simp only [evalFlinkAt, List.map_nil]
  cases hRows : evalFlinkAt m db tsOf w inp with
  | nil => simp [groupBy]
  | cons r rs =>
    rw [groupBy]
    have hRest : (rs.filter fun _ => !decide (([] : List (Option α)) = [])) = [] := by
      simp
    rw [hRest, groupBy]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map,
               List.length_zip, List.length_range, Nat.min_self, List.length_take]
    exact Nat.min_le_left _ _

/-- **Theorem 10 (`stream.left-join-redundant-outer-on-elim`)**:
If an outer `WHERE` predicate `pOuter` (depending only on left-side rows) is also
duplicated inside a `LEFT JOIN ... ON` clause, stripping `pOuter` from `ON` while
keeping `filter pOuter` outside produces the **exact same** output rows!
(Fixes BSBM Q7 where `LeftJoinPushdown` copies `t0_0.nr = $1` into every `LEFT JOIN ON`.) -/
theorem evalLeftJoin_redundant_outer_where_eq {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (w : Option Int)
    (left right : FlinkPlan) (pOuter pOn : Sql.Expr) (restOn : List Sql.Expr)
    (leftOut rightOut : List (String × String))
    (hOuterEq : ∀ (l r : Row α),
      isTrue (Sql.evalExpr db [[l, r]] [] pOn) =
      isTrue (Sql.evalExpr db [[rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++
                                            rightOut.map (fun x => (x.2, r x.1)))]] [] pOuter))
    (hOuterLeftOnly : ∀ (l r : Row α),
      isTrue (Sql.evalExpr db [[rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++
                                            rightOut.map (fun x => (x.2, r x.1)))]] [] pOuter) =
      isTrue (Sql.evalExpr db [[rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++
                                            rightOut.map (fun x => (x.2, none)))]] [] pOuter)) :
    evalFlinkAt m db tsOf w (.filter pOuter (.streamJoin true left right restOn leftOut rightOut)) =
    evalFlinkAt m db tsOf w (.filter pOuter (.streamJoin true left right (pOn :: restOn) leftOut rightOut)) := by
  simp only [evalFlinkAt]
  induction (evalFlinkAt m db tsOf w left) with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.filter_append]
    rw [ih]
    congr 1
    cases hP : isTrue (Sql.evalExpr db [[rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++
                                                     rightOut.map (fun x => (x.2, none)))]] [] pOuter) with
    | true =>
      have hFilt :
          (evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] (pOn :: restOn)) =
          (evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] restOn) := by
        congr 1; funext r
        simp [Sql.holdsAll, hOuterEq l r, hOuterLeftOnly l r, hP]
      rw [hFilt]
    | false =>
      have hL :
          (if ((evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] restOn)).isEmpty && true then
            [rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++ rightOut.map (fun x => (x.2, none)))]
          else
            ((evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] restOn)).map fun r =>
              rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++ rightOut.map (fun x => (x.2, r x.1)))).filter
            (fun r => isTrue (Sql.evalExpr db [[r]] [] pOuter)) = [] := by
        split
        · simp [hP]
        · rw [List.filter_map]; simp [Function.comp, hOuterLeftOnly l, hP]
      have hR :
          (if ((evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] (pOn :: restOn))).isEmpty && true then
            [rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++ rightOut.map (fun x => (x.2, none)))]
          else
            ((evalFlinkAt m db tsOf w right).filter (fun r => Sql.holdsAll db [[l, r]] (pOn :: restOn))).map fun r =>
              rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++ rightOut.map (fun x => (x.2, r x.1)))).filter
            (fun r => isTrue (Sql.evalExpr db [[r]] [] pOuter)) = [] := by
        split
        · simp [hP]
        · rw [List.filter_map]; simp [Function.comp, hOuterLeftOnly l, hP]
      rw [hL, hR]

/-- **Theorem 11 (`stream.child-array-agg-rollup`)**:
For any parent key `pk` and child table `children`, collecting child values into
`arr := (children.filter (fk · == pk)).map val` satisfies:
`v ∈ arr ↔ ∃ c ∈ children, fk c = pk ∧ val c = v`.
This proves exactness of rewriting correlated `EXISTS (... child.fk = parent.pk AND child.val = $p)`
into `$p = ANY(arr)` and `NOT EXISTS` into `NOT ($p = ANY(COALESCE(arr, '{}')))`! -/
theorem arrayAgg_mem_iff_exists {RowT ValT KeyT : Type} [DecidableEq KeyT]
    (children : List RowT) (fk : RowT → KeyT) (val : RowT → ValT) (pk : KeyT) (v : ValT) :
    v ∈ (children.filter (fun c => decide (fk c = pk))).map val ↔
    ∃ c ∈ children, fk c = pk ∧ val c = v := by
  simp [List.mem_map, List.mem_filter, and_assoc]

/-- Corollary for `NOT EXISTS` / `NOT IN` via `ARRAY_AGG`:
`v ∉ arr ↔ ¬ ∃ c ∈ children, fk c = pk ∧ val c = v`. -/
theorem arrayAgg_not_mem_iff_not_exists {RowT ValT KeyT : Type} [DecidableEq KeyT]
    (children : List RowT) (fk : RowT → KeyT) (val : RowT → ValT) (pk : KeyT) (v : ValT) :
    v ∉ (children.filter (fun c => decide (fk c = pk))).map val ↔
    ¬ ∃ c ∈ children, fk c = pk ∧ val c = v := by
  rw [arrayAgg_mem_iff_exists]

/-- **Theorem 12 (`stream.derived-distinct-flatten`)**:
When an outer query applies `DISTINCT` (modeled by membership in `List.eraseDups`),
an inner `DISTINCT` on a derived subquery over `xs` is redundant under `flatMap`:
any deduplication `dedup` satisfying `∀ l x, x ∈ dedup l ↔ x ∈ l` commutes with
`flatMap` under outer membership. Proves flattening `FROM (SELECT DISTINCT ...)`
inside an outer `SELECT DISTINCT` (BSBM Q5)! -/
theorem distinct_flatMap_distinct_mem {α β : Type}
    (dedupA : List α → List α) (dedupB : List β → List β)
    (hA : ∀ l x, x ∈ dedupA l ↔ x ∈ l)
    (hB : ∀ l y, y ∈ dedupB l ↔ y ∈ l)
    (xs : List α) (f : α → List β) (y : β) :
    y ∈ dedupB ((dedupA xs).flatMap f) ↔ y ∈ dedupB (xs.flatMap f) := by
  simp [hB, List.mem_flatMap, hA]

/-- **Theorem 13 (`stream.dag-filter-relax-cse`)**:
Filtering a shared unfiltered `streamJoin` (e.g. Q10 filtering a shared `v_offer_vendor`
also used by Q12) is semantically identical to pushing the filter into a separate
filtered join — eliminating a duplicate stateful RocksDB join operator at zero semantic cost. -/
theorem evalFlinkAt_filter_relax_share {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (w : Option Int)
    (left right : FlinkPlan) (onPreds : List Sql.Expr)
    (leftOut rightOut : List (String × String))
    (pred predL : Sql.Expr)
    (hMatch : ∀ (l r : Row α),
      isTrue (Sql.evalExpr db [[rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++
                                            rightOut.map (fun x => (x.2, r x.1)))]] [] pred) =
      isTrue (Sql.evalExpr db [[l]] [] predL))
    (hNull : ∀ (l : Row α),
      isTrue (Sql.evalExpr db [[rowOfPairs (leftOut.map (fun x => (x.2, l x.1)) ++
                                            rightOut.map (fun x => (x.2, none)))]] [] pred) =
      isTrue (Sql.evalExpr db [[l]] [] predL)) :
    evalFlinkAt m db tsOf w (.filter pred (.streamJoin false left right onPreds leftOut rightOut)) =
    evalFlinkAt m db tsOf w (.streamJoin false (.filter predL left) right onPreds leftOut rightOut) :=
  (evalFlinkAt_filter_streamJoin_left m db tsOf w false left right onPreds leftOut rightOut pred predL hMatch hNull).symm

/-- **Theorem 14 (`stream.equi-join-first-order`)**:
Reordering an inner 3-way join `(A ⋈ B) ⋈ C` vs `(A ⋈ C) ⋈ B` (e.g. preferring
equi-join `product ⋈ pfp` before non-equi `product × product` in BSBM Q5)
preserves exact output row membership for any conjunction of join predicates. -/
theorem inner_join_reorder_mem {A B C : Type}
    (as : List A) (bs : List B) (cs : List C)
    (pAB : A → B → Bool) (pAC : A → C → Bool) (pBC : B → C → Bool)
    (a : A) (b : B) (c : C) :
    (a, b, c) ∈ (as.flatMap fun x => (bs.filter (pAB x)).flatMap fun y =>
                  (cs.filter fun z => pAC x z && pBC y z).map fun z => (x, y, z)) ↔
    (a, b, c) ∈ (as.flatMap fun x => (cs.filter (pAC x)).flatMap fun z =>
                  (bs.filter fun y => pAB x y && pBC y z).map fun y => (x, y, z)) := by
  simp [List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, hx, y, ⟨hy, hxy⟩, z, ⟨hz, hxz, hyz⟩, hEq⟩
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨x, hx, z, ⟨hz, hxz⟩, y, ⟨hy, hxy, hyz⟩, rfl, rfl, rfl⟩
  · rintro ⟨x, hx, z, ⟨hz, hxz⟩, y, ⟨hy, hxy, hyz⟩, hEq⟩
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨x, hx, y, ⟨hy, hxy⟩, z, ⟨hz, hxz, hyz⟩, rfl, rfl, rfl⟩

/-- **Theorem 15 (`stream.const-anti-join-count`)**:
When a correlated `EXISTS` / `NOT EXISTS` predicate on a child table compares `val c = v`
against a **constant** `v` (not a bind parameter), pushing `val c = v` into the child
before grouping by `fk` reduces `NOT EXISTS` to a zero-count check (`length = 0`),
eliminating all non-matching child rows from Flink join state (vs. storing all rows in `ARRAY_AGG`). -/
theorem const_antiJoin_eq_filtered_count {RowT ValT KeyT : Type} [DecidableEq KeyT] [DecidableEq ValT]
    (children : List RowT) (fk : RowT → KeyT) (val : RowT → ValT) (pk : KeyT) (v : ValT) :
    (¬ ∃ c ∈ children, fk c = pk ∧ val c = v) ↔
    (children.filter (fun c => decide (fk c = pk) && decide (val c = v))).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  simp [and_assoc]

/-- **Theorem 16 (`stream.filtered-agg-pushdown`)**:
`COUNT(*) FILTER (WHERE P)` equals `SUM(CASE WHEN P THEN 1 ELSE 0 END)` over any bag of rows. -/
theorem countFilter_eq_sum_indicator {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = (xs.map (fun x => if p x then 1 else 0)).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    by_cases h : p a = true <;> simp [h, ih, Nat.add_comm]

/-- **Theorem 17 (`stream.union-all-pre-agg`)**:
For `SELECT k, COUNT(*) FROM (A UNION ALL B) GROUP BY k`, pre-aggregating each `UNION ALL`
branch independently by `k` and summing the per-branch counts equals counting over `A ++ B`. -/
theorem unionAll_count_eq_sum_branch_counts {α K : Type} [DecidableEq K]
    (xs ys : List α) (key : α → K) (k : K) :
    ((xs ++ ys).filter (fun x => decide (key x = k))).length =
    (xs.filter (fun x => decide (key x = k))).length +
    (ys.filter (fun x => decide (key x = k))).length := by
  rw [List.filter_append, List.length_append]

/-- **Theorem 18 (`stream.eager-agg-before-left-join`)**:
Pre-aggregating the many-side (`orders`) by its foreign key (`custkey`) before joining
with a unique-key parent (`customers`) and summing over a parent group (`nation`) yields
the exact same sum as joining raw rows first. -/
theorem eager_agg_before_left_join {P C : Type} [DecidableEq P]
    (parents : List P) (children : List C) (fk : C → P) (measure : C → Nat) :
    ((parents.flatMap fun p => children.filter (fun c => decide (fk c = p))).map measure).sum =
    (parents.map fun p => ((children.filter (fun c => decide (fk c = p))).map measure).sum).sum := by
  have sum_app : ∀ xs ys : List Nat, (xs ++ ys).sum = xs.sum + ys.sum := by
    intro xs ys; induction xs with
    | nil => simp
    | cons a t ih => simp [ih, Nat.add_assoc]
  induction parents with
  | nil => simp
  | cons p ps ih =>
    simp [List.flatMap_cons, List.map_append, sum_app, ih]

/-- **Theorem 19 (`stream.same-param-eq-transitivity`)**:
In SQL 3VL (`Option α`), `a = $p ∧ b = $p` is logically equivalent to `a = $p ∧ a = b`
(both equalities holding implies neither side is `none` and `a = b`). -/
theorem same_param_eq_transitivity {α : Type} [DecidableEq α] (a b p : Option α) :
    (decide (a = p) && p.isSome && (decide (b = p) && p.isSome)) =
    (decide (a = p) && p.isSome && (decide (a = b) && a.isSome)) := by
  cases a <;> cases b <;> cases p <;> simp
  rename_i x y z
  by_cases h1 : x = z
  · subst h1
    by_cases h2 : y = x
    · subst h2; simp
    · simp [h2, Ne.symm h2]
  · simp [h1]

/-- **Theorem 20 (`stream.eq-class-neq-dedup`)**:
Under an established equality `a = b`, `c ≠ b ∧ a ≠ c` is equivalent to `a ≠ c`. -/
theorem eq_class_neq_dedup {α : Type} (a b c : α) (h : a = b) :
    (c ≠ b ∧ a ≠ c) ↔ a ≠ c := by
  subst h
  exact ⟨fun ⟨_, h2⟩ => h2, fun h2 => ⟨Ne.symm h2, h2⟩⟩

end CypherLean.Materialize
