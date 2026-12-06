import CypherLean.Materialize.FlinkIR

/-!
# Partial Materialization Query Splitter (`Sql.Select` → Flink SQL + PostgreSQL)

Splits a relational `Sql.Select` plan into:
1. A Flink SQL continuous pipeline (`FlinkPlan`) + materialized sink (`SinkSpec`)
   that:
   - Starts from an `appendStream` table with an active `ROWTIME` attribute,
   - Pushes down single-stream / absorbed-side `WHERE` predicates,
   - Converts joins against `versionedTable`s on their complete `PRIMARY KEY`
     into Flink Event-Time Temporal Joins (`FOR SYSTEM_TIME AS OF`),
   - **Avoids stream-to-stream joins**: any second `appendStream` (or `static`
     table, non-PK join, `recTrail`, `reach`, `lateral`, `unnest`) is left in
     the residual PostgreSQL query,
   - Enriches the materialized table with extra metadata columns (stream PKs,
     event-time column, and residual join keys) beyond what the user selected,
   - Optionally splits `GROUP BY` queries into Flink tumbling-window
     pre-aggregation (`TABLE(TUMBLE(...))`) + PostgreSQL rollup re-aggregation
     (`COUNT`, `SUM`, `MIN`, `MAX`, `AVG`), or unwindowed `upsertAgg`.
2. A residual PostgreSQL `Sql.Select` reading from the materialized sink table
   plus any remaining unmaterialized tables, handling residual joins, rollups,
   `DISTINCT`, `ORDER BY`, `OFFSET`, and `LIMIT`.
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-- Configuration for partial materialization splitting. -/
structure SplitConfig where
  /-- Physical name of the materialized PostgreSQL table written by Flink. -/
  sinkTable : String := "flink_mat_0"
  /-- If `some ms` (`ms > 0`), pre-aggregate eligible `GROUP BY` queries using a
  Flink `TUMBLE` window TVF of `ms` milliseconds and roll up in PostgreSQL. -/
  tumbleWindowMs : Option Nat := none
  /-- Optional generalized Windowing TVF (`TUMBLE`, `HOP`, `CUMULATE`).
  Takes precedence over `tumbleWindowMs` when set. -/
  windowSpec : Option WindowSpec := none
  /-- If `true` and no window is configured, materialize eligible `GROUP BY`
  queries as unwindowed Flink `upsertAgg` (with synthesized sink PK). -/
  allowUpsertAgg : Bool := false
  /-- If `true`, allow stream-to-stream joins inside Flink (preferring bounded
  `intervalJoin` when event-time range bounds are present, falling back to
  regular `streamJoin` with composite PK synthesis). -/
  allowStreamToStreamJoin : Bool := false
  /-- Push column pruning below Flink joins immediately (disabled during phase 1 of
  `compileMultiQuery` so sink coalescing sees unpruned join schemas, then run after coalescing). -/
  pruneColumns : Bool := true
  /-- Allow a mutable `versionedTable` (or an `appendStream` without watermark) with a
  `PRIMARY KEY` to drive a retract-capable Flink pipeline (`streamJoin`, `upsertAgg`,
  and PK-keyed upsert sinks) when no watermarked `appendStream` is present. -/
  allowMutableDrive : Bool := false
  /-- When `true`, joins against mutable `versionedTable`s compile to retract-capable
  `streamJoin` (exact current-state SQL semantics under `UPDATE`/`DELETE`) rather than
  point-in-time `FOR SYSTEM_TIME AS OF` temporal joins. -/
  exactCurrentState : Bool := false
  /-- Push unfiltered `ORDER BY ... LIMIT K` (`K ≤ 200`) into Flink `FlinkPlan.topN`
  so Flink maintains only the top K rows incrementally in a tiny PK-upsert sink. -/
  pushTopN : Bool := false
  deriving Repr, DecidableEq

/-! ## Expression inspection and rewriting helpers -/

/-- Whether an expression is Flink-safe (no subqueries, no `EXISTS`, no aggregates). -/
partial def isFlinkSafeExpr : Sql.Expr → Bool
  | .col _ _ _ | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    isFlinkSafeExpr a && isFlinkSafeExpr b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => isFlinkSafeExpr a
  | .caseWhen arms d =>
    arms.all (fun (c, v) => isFlinkSafeExpr c && isFlinkSafeExpr v) && isFlinkSafeExpr d
  | .fn name args =>
    if name == "__pg_param" || name == "now" || name == "current_timestamp" ||
       name == "current_date" || name == "random" then
      false
    else args.all isFlinkSafeExpr
  | .array args => args.all isFlinkSafeExpr
  | .countStar | .agg _ _ | .exists _ | .sub _ => false

mutual
/-- Collect all level-0 `(pos, col)` references in an expression (including inside subqueries). -/
partial def collectLevel0Cols : Sql.Expr → List (Nat × String)
  | .col 0 p c => [(p, c)]
  | .col _ _ _ | .lit _ | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    collectLevel0Cols a ++ collectLevel0Cols b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
    collectLevel0Cols a
  | .caseWhen arms d =>
    arms.flatMap (fun (c, v) => collectLevel0Cols c ++ collectLevel0Cols v) ++ collectLevel0Cols d
  | .fn _ args | .array args => args.flatMap collectLevel0Cols
  | .exists q | .sub q => collectLevel0Select q

partial def collectLevel0Select : Sql.Select → List (Nat × String)
  | .unionAll _ a b => collectLevel0Select a ++ collectLevel0Select b
  | .mk _ items _ filter grp _ _ _ =>
    items.flatMap (fun (e, _) => collectLevel0Cols e) ++
    filter.flatMap collectLevel0Cols ++
    (grp.getD []).flatMap collectLevel0Cols
end

/-- Does an expression only reference level-0 positions satisfying `pred`? -/
partial def exprOnlyUses (pred : Nat → Bool) : Sql.Expr → Bool
  | .col 0 p _ => pred p
  | .col _ _ _ => false
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    exprOnlyUses pred a && exprOnlyUses pred b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => exprOnlyUses pred a
  | .caseWhen arms d =>
    arms.all (fun (c, v) => exprOnlyUses pred c && exprOnlyUses pred v) && exprOnlyUses pred d
  | .fn _ args | .array args => args.all (exprOnlyUses pred)
  | .countStar | .agg _ _ | .exists _ | .sub _ => false

mutual
/-- Rewrite level-0 column references `(pos, col)` via `f pos col` (including inside subqueries). -/
partial def rewriteLevel0Expr (f : Nat → String → Sql.Expr) : Sql.Expr → Sql.Expr
  | .col 0 p c => f p c
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .cmp op a b => .cmp op (rewriteLevel0Expr f a) (rewriteLevel0Expr f b)
  | .arith op a b => .arith op (rewriteLevel0Expr f a) (rewriteLevel0Expr f b)
  | .and a b => .and (rewriteLevel0Expr f a) (rewriteLevel0Expr f b)
  | .or a b => .or (rewriteLevel0Expr f a) (rewriteLevel0Expr f b)
  | .not a => .not (rewriteLevel0Expr f a)
  | .isNull a => .isNull (rewriteLevel0Expr f a)
  | .isNotNull a => .isNotNull (rewriteLevel0Expr f a)
  | .caseWhen arms d =>
    .caseWhen (arms.map fun (c, v) => (rewriteLevel0Expr f c, rewriteLevel0Expr f v))
      (rewriteLevel0Expr f d)
  | .size a => .size (rewriteLevel0Expr f a)
  | .abs a => .abs (rewriteLevel0Expr f a)
  | .strPred op a b => .strPred op (rewriteLevel0Expr f a) (rewriteLevel0Expr f b)
  | .fn name args => .fn name (args.map (rewriteLevel0Expr f))
  | .countStar => .countStar
  | .agg fn a => .agg fn (rewriteLevel0Expr f a)
  | .exists q => .exists (rewriteLevel0Select f q)
  | .sub q => .sub (rewriteLevel0Select f q)
  | .array xs => .array (xs.map (rewriteLevel0Expr f))

partial def rewriteLevel0Select (f : Nat → String → Sql.Expr) : Sql.Select → Sql.Select
  | .unionAll ns a b => .unionAll ns (rewriteLevel0Select f a) (rewriteLevel0Select f b)
  | .mk d items froms filter grp ord off lim =>
    .mk d
      (items.map fun (e, n) => (rewriteLevel0Expr f e, n))
      froms
      (filter.map (rewriteLevel0Expr f))
      (grp.map fun ks => ks.map (rewriteLevel0Expr f))
      ord off lim
end

/-- Split a conjunction tree `a AND b` into a flat list of conjuncts. -/
partial def splitConjuncts : Sql.Expr → List Sql.Expr
  | .and a b => splitConjuncts a ++ splitConjuncts b
  | e => [e]

/-- Deduplicate a list preserving first-occurrence order. -/
private def dedupList [DecidableEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Column name inside the Flink pipeline for `(pos, col)`:
the driving stream keeps its native column names; joined tables are prefixed
with `__t<pos>_` to avoid collisions. -/
def matColName (drivePos : Nat) (pos : Nat) (col : String) : String :=
  if pos == drivePos then col else s!"__t{pos}_{col}"

/-- Compute the starting `From` position of each entry in `froms`. -/
def indexFroms (froms : List Sql.From) (startPos : Nat := 0) : List (Nat × Sql.From) :=
  match froms with
  | [] => []
  | f :: rest => (startPos, f) :: indexFroms rest (startPos + f.width)

/-- Check if an expression is a PK equality `probeExpr = bPos.pkCol` (or symmetric)
where `probeExpr` is Flink-safe and only references absorbed positions. -/
def matchPkEq (absorbed : List Nat) (bPos : Nat) (pkCol : String) (e : Sql.Expr) : Option Sql.Expr :=
  match e with
  | .cmp .eq a (.col 0 p c) =>
    if p == bPos && c == pkCol && isFlinkSafeExpr a && exprOnlyUses absorbed.contains a then
      some a
    else none
  | .cmp .eq (.col 0 p c) b =>
    if p == bPos && c == pkCol && isFlinkSafeExpr b && exprOnlyUses absorbed.contains b then
      some b
    else none
  | _ => none

/-- Extract probe key expressions for every `pkCol ∈ bPk` from a list of conjuncts,
returning `(probeKeyExprs, remainingConjuncts)` if all PK columns are matched. -/
def extractTemporalJoinKeys (absorbed : List Nat) (bPos : Nat) (bPk : List String)
    (conjuncts : List Sql.Expr) : Option (List Sql.Expr × List Sql.Expr) :=
  let rec go (pks : List String) (rem : List Sql.Expr) (acc : List Sql.Expr) :
      Option (List Sql.Expr × List Sql.Expr) :=
    match pks with
    | [] => some (acc.reverse, rem)
    | pk :: rest =>
      match rem.findIdx? (fun e => (matchPkEq absorbed bPos pk e).isSome) with
      | none => none
      | some idx =>
        match rem[idx]? with
        | none => none
        | some eqExpr =>
          match matchPkEq absorbed bPos pk eqExpr with
          | none => none
          | some probeExpr =>
            let rem' := rem.eraseIdx idx
            go rest rem' (probeExpr :: acc)
  go bPk conjuncts []

/-- Look up a column's `Ty` and `nullable` flag from `Mapping`. -/
def lookupColSchema (m : Mapping) (tableName colName : String) : Ty × Bool :=
  match findTable m tableName with
  | some t =>
    match t.columns.find? (·.name == colName) with
    | some c => (c.type, c.nullable)
    | none => (.text, true)
  | none => (.text, true)

/-- Collect level-0 column references inside a residual `Sql.Item`. -/
def collectItemCols : Sql.Item → List (Nat × String)
  | .unnest e => collectLevel0Cols e
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
    sk.flatMap collectLevel0Cols ++
    sc.flatMap (fun p => collectLevel0Cols p.2) ++
    prior.flatMap (fun xs => xs.flatMap collectLevel0Cols) ++
    kf.flatMap (fun p => collectLevel0Cols p.2)
  | .reach _ _ _ _ _ sk => sk.flatMap collectLevel0Cols
  | _ => []

/-- Collect level-0 column references inside a residual `Sql.From` item. -/
def collectFromCols : Sql.From → List (Nat × String)
  | .item i => collectItemCols i
  | .leftJoin is on => is.flatMap collectItemCols ++ collectLevel0Cols on

/-- Rewrite level-0 column references inside a residual `Sql.Item`. -/
def rewriteItem (f : Nat → String → Sql.Expr) : Sql.Item → Sql.Item
  | .unnest e => .unnest (rewriteLevel0Expr f e)
  | .recTrail et near far eid tt tk tc minD sk sc prior kf =>
    .recTrail et near far eid tt tk tc minD
      (sk.map (rewriteLevel0Expr f))
      (sc.map fun (n, e) => (n, rewriteLevel0Expr f e))
      (prior.map fun xs => xs.map (rewriteLevel0Expr f))
      (kf.map fun (i, e) => (i, rewriteLevel0Expr f e))
  | .reach et near far tt tk sk =>
    .reach et near far tt tk (sk.map (rewriteLevel0Expr f))
  | i => i

/-- Rewrite level-0 column references inside a residual `Sql.From` item. -/
def rewriteFrom (f : Nat → String → Sql.Expr) : Sql.From → Sql.From
  | .item i => .item (rewriteItem f i)
  | .leftJoin is on => .leftJoin (is.map (rewriteItem f)) (rewriteLevel0Expr f on)

/-! ## Decomposable aggregate splitting (Flink partial agg → Postgres rollup) -/

/-- Structural equality on `Sql.Expr` for matching `SELECT` items against `GROUP BY` keys. -/
partial def exprBeq : Sql.Expr → Sql.Expr → Bool
  | .col l1 p1 c1, .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2
  | .lit v1, .lit v2 => v1 == v2
  | .cmp o1 a1 b1, .cmp o2 a2 b2 => o1 == o2 && exprBeq a1 a2 && exprBeq b1 b2
  | .arith o1 a1 b1, .arith o2 a2 b2 => o1 == o2 && exprBeq a1 a2 && exprBeq b1 b2
  | .and a1 b1, .and a2 b2 => exprBeq a1 a2 && exprBeq b1 b2
  | .or a1 b1, .or a2 b2 => exprBeq a1 a2 && exprBeq b1 b2
  | .not a1, .not a2 => exprBeq a1 a2
  | .isNull a1, .isNull a2 => exprBeq a1 a2
  | .isNotNull a1, .isNotNull a2 => exprBeq a1 a2
  | .size a1, .size a2 => exprBeq a1 a2
  | .abs a1, .abs a2 => exprBeq a1 a2
  | .strPred o1 a1 b1, .strPred o2 a2 b2 => o1 == o2 && exprBeq a1 a2 && exprBeq b1 b2
  | .countStar, .countStar => true
  | .agg f1 a1, .agg f2 a2 => f1 == f2 && exprBeq a1 a2
  | _, _ => false

/-- Plan a single `SELECT` item for Flink partial-aggregation + Postgres rollup.
Returns `(flinkPartialAggs, postgresRollupExpr, sinkColumns)`. -/
def decomposeAggItem (idx : Nat) (isGlobal : Bool)
    (groupKeys : List (Sql.Expr × String))
    (rewriteToFlink : Sql.Expr → Sql.Expr)
    (item : Sql.Expr × String) :
    Option (List (PartialAgg × String) × (Sql.Expr × String) × List Column) :=
  let (e, outName) := item
  -- 1) Does `e` match one of the GROUP BY keys?
  match groupKeys.find? (fun (ke, _) => exprBeq ke e) with
  | some (_, kName) =>
    some ([], (.col 0 0 kName, outName), [])
  | none =>
    -- 2) Decomposable algebraic aggregate?
    match e with
    | .countStar =>
      let col := s!"__cnt_{idx}"
      let pgExpr :=
        if isGlobal then
          .caseWhen [(.isNull (.agg .sum (.col 0 0 col)), .lit (.int 0))]
            (.agg .sum (.col 0 0 col))
        else
          .agg .sum (.col 0 0 col)
      some ([(.countStar, col)], (pgExpr, outName), [{ name := col, type := .int64, nullable := false }])
    | .agg .countStar _ =>
      let col := s!"__cnt_{idx}"
      let pgExpr :=
        if isGlobal then
          .caseWhen [(.isNull (.agg .sum (.col 0 0 col)), .lit (.int 0))]
            (.agg .sum (.col 0 0 col))
        else
          .agg .sum (.col 0 0 col)
      some ([(.countStar, col)], (pgExpr, outName), [{ name := col, type := .int64, nullable := false }])
    | .agg .count arg =>
      if isFlinkSafeExpr arg then
        let col := s!"__cnt_{idx}"
        let pgExpr :=
          if isGlobal then
            .caseWhen [(.isNull (.agg .sum (.col 0 0 col)), .lit (.int 0))]
              (.agg .sum (.col 0 0 col))
          else
            .agg .sum (.col 0 0 col)
        some ([(.count (rewriteToFlink arg), col)], (pgExpr, outName),
          [{ name := col, type := .int64, nullable := false }])
      else none
    | .agg .sum arg =>
      if isFlinkSafeExpr arg then
        let col := s!"__sum_{idx}"
        some ([(.sum (rewriteToFlink arg), col)], (.agg .sum (.col 0 0 col), outName),
          [{ name := col, type := .int64, nullable := true }])
      else none
    | .agg .min arg =>
      if isFlinkSafeExpr arg then
        let col := s!"__min_{idx}"
        some ([(.min (rewriteToFlink arg), col)], (.agg .min (.col 0 0 col), outName),
          [{ name := col, type := .int64, nullable := true }])
      else none
    | .agg .max arg =>
      if isFlinkSafeExpr arg then
        let col := s!"__max_{idx}"
        some ([(.max (rewriteToFlink arg), col)], (.agg .max (.col 0 0 col), outName),
          [{ name := col, type := .int64, nullable := true }])
      else none
    | .agg .avg arg =>
      -- Decompose AVG(x) → Flink computes (SUM(x), COUNT(x)), Postgres computes SUM(s) / SUM(c).
      if isFlinkSafeExpr arg then
        let sCol := s!"__avg_sum_{idx}"
        let cCol := s!"__avg_cnt_{idx}"
        let arg' := rewriteToFlink arg
        let pgExpr :=
          .caseWhen [(.cmp .eq (.agg .sum (.col 0 0 cCol)) (.lit (.int 0)), .lit .null)]
            (.arith .div (.agg .sum (.col 0 0 sCol)) (.agg .sum (.col 0 0 cCol)))
        some ([(.sum arg', sCol), (.count arg', cCol)], (pgExpr, outName),
          [{ name := sCol, type := .double, nullable := true },
           { name := cCol, type := .int64, nullable := false }])
      else none
    | _ => none

/-- Detect if a `Sql.From` item is a `SELECT DISTINCT ... FROM <streamTable>` derived table
over an `appendStream` with a `primaryKey` and `watermark`, eligible to be compiled into
a Flink deduplicated Versioned View (`FlinkPlan.dedup`) for `FOR SYSTEM_TIME AS OF`! -/
def matchDistinctStreamView (m : Mapping) : Sql.From → Option (String × StreamMeta)
  | .item (.derived (.mk true _ [.item (.table t)] [] none [] 0 none)) =>
    let sm := tableStreamMeta m t
    if sm.kind == .appendStream && !sm.primaryKey.isEmpty && sm.watermark.isSome then
      some (t, sm)
    else none
  | _ => none

/-- Extract an integer literal from an expression (handling negative ints). -/
def asIntLit : Sql.Expr → Option Int
  | .lit (.int i) => some i
  | _ => none

/-- Match an event-time bound between `rPos.rTime` and `lPos.lTime`:
- `r.rt >= l.lt + k` or `r.rt >= l.lt - k` → lower bound `(true, delta)`
- `r.rt <= l.lt + k` or `r.rt <= l.lt - k` → upper bound `(false, delta)` -/
def matchIntervalBound (absPositions : List Nat) (lTime : String) (rPos : Nat) (rTime : String)
    (e : Sql.Expr) : Option (Bool × Int) :=
  let isLTime : Sql.Expr → Bool
    | .col 0 p c => absPositions.contains p && c == lTime
    | _ => false
  let isRTime : Sql.Expr → Bool
    | .col 0 p c => p == rPos && c == rTime
    | _ => false
  let lTimeOffset : Sql.Expr → Option Int
    | .arith .add a b => if isLTime a then asIntLit b else none
    | .arith .sub a b => if isLTime a then (asIntLit b).map (- ·) else none
    | x => if isLTime x then some 0 else none
  match e with
  | .cmp .ge a b =>
    if isRTime a then (lTimeOffset b).map (true, ·) else none
  | .cmp .le a b =>
    if isRTime a then (lTimeOffset b).map (false, ·) else none
  | _ => none

/-- Extract `(lowerMs, upperMs, remainingConjuncts)` for an event-time interval join
if both a lower and upper time bound exist in `conjuncts`. -/
def extractIntervalBounds (absPositions : List Nat) (lTime : String) (rPos : Nat) (rTime : String)
    (conjuncts : List Sql.Expr) : Option (Int × Int × List Sql.Expr) :=
  let rec go (xs : List Sql.Expr) (lo? hi? : Option Int) (rem : List Sql.Expr) :
      Option (Int × Int × List Sql.Expr) :=
    match xs with
    | [] =>
      match lo?, hi? with
      | some lo, some hi => if lo ≤ hi then some (lo, hi, rem.reverse) else none
      | _, _ => none
    | e :: rest =>
      match matchIntervalBound absPositions lTime rPos rTime e with
      | some (true, lo) => go rest (some lo) hi? rem
      | some (false, hi) => go rest lo? (some hi) rem
      | none => go rest lo? hi? (e :: rem)
  go conjuncts none none []

/-- Extract equi-join pairs `(leftExpr, rightExpr)` between absorbed positions and `rPos`. -/
def extractStreamJoinKeys (absPositions : List Nat) (rPos : Nat) (conjuncts : List Sql.Expr) :
    List Sql.Expr × List Sql.Expr × List Sql.Expr :=
  conjuncts.foldl (fun (lks, rks, rem) e =>
    match e with
    | .cmp .eq a b =>
      if isFlinkSafeExpr a && exprOnlyUses absPositions.contains a &&
         isFlinkSafeExpr b && exprOnlyUses (· == rPos) b then
        (lks ++ [a], rks ++ [b], rem)
      else if isFlinkSafeExpr b && exprOnlyUses absPositions.contains b &&
              isFlinkSafeExpr a && exprOnlyUses (· == rPos) a then
        (lks ++ [b], rks ++ [a], rem)
      else (lks, rks, rem ++ [e])
    | _ => (lks, rks, rem ++ [e])) ([], [], [])

/-- Strip redundant rollup `SUM`/`MIN`/`MAX` wrappers when reading directly from an
already-grouped Flink `upsertAgg` sink table (1 row per group key → no `GROUP BY` needed!). -/
private partial def stripRollupAgg : Sql.Expr → Sql.Expr
  | .agg _ a => stripRollupAgg a
  | .caseWhen arms d =>
    .caseWhen (arms.map fun (c, v) => (stripRollupAgg c, stripRollupAgg v)) (stripRollupAgg d)
  | .cmp op a b => .cmp op (stripRollupAgg a) (stripRollupAgg b)
  | .arith op a b => .arith op (stripRollupAgg a) (stripRollupAgg b)
  | .isNull a => .isNull (stripRollupAgg a)
  | .isNotNull a => .isNotNull (stripRollupAgg a)
  | e => e

/-- Collect column names referenced at `(lvl=0, pos=targetPos)` in an expression. -/
private def colsAtPos (targetPos : Nat) (e : Sql.Expr) : List String :=
  (collectLevel0Cols e).filterMap fun (p, c) => if p == targetPos then some c else none

/-- **Projection Pushdown (Column Pruning) inside `FlinkPlan`**:
Prunes unused output columns from `temporalJoin`, `temporalJoinView`, `intervalJoin`,
and `streamJoin` so unused columns are dropped *at* the join instead of carried through
Flink RocksDB state and network shuffles. Always preserves active time columns and PKs. -/
def pruneFlinkPlan (needed : List String) : FlinkPlan → FlinkPlan
  | .scan t => .scan t
  | .filter pred input =>
    let need' := dedupList (needed ++ colsAtPos 0 pred)
    .filter pred (pruneFlinkPlan need' input)
  | .project items input =>
    let keptItems := items.filter fun (_, outName) => needed.isEmpty || needed.contains outName
    let finalItems := if keptItems.isEmpty then items else keptItems
    let childNeed := dedupList (finalItems.flatMap fun (e, _) => colsAtPos 0 e)
    .project finalItems (pruneFlinkPlan childNeed input)
  | .temporalJoin isLeft probe bTbl rt pk bk ex po bo =>
    let poKept := po.filter fun (src, dst) =>
      needed.isEmpty || needed.contains dst || src == rt
    let boKept := bo.filter fun (_, dst) =>
      needed.isEmpty || needed.contains dst
    let pNeed := dedupList (rt :: poKept.map (·.1) ++ pk.flatMap (colsAtPos 0) ++ ex.flatMap (colsAtPos 0))
    .temporalJoin isLeft (pruneFlinkPlan pNeed probe) bTbl rt pk bk ex poKept boKept
  | .temporalJoinView isLeft probe build rt pk bk ex po bo =>
    let poKept := po.filter fun (src, dst) =>
      needed.isEmpty || needed.contains dst || src == rt
    let boKept := bo.filter fun (_, dst) =>
      needed.isEmpty || needed.contains dst
    let pNeed := dedupList (rt :: poKept.map (·.1) ++ pk.flatMap (colsAtPos 0) ++ ex.flatMap (colsAtPos 0))
    .temporalJoinView isLeft (pruneFlinkPlan pNeed probe) build rt pk bk ex poKept boKept
  | .intervalJoin isLeft left right lt rt lo hi lk rk ex loOut roOut =>
    let lKept := loOut.filter fun (src, dst) =>
      needed.isEmpty || needed.contains dst || src == lt
    let rKept := roOut.filter fun (src, dst) =>
      needed.isEmpty || needed.contains dst || src == rt
    let lNeed := dedupList (lt :: lKept.map (·.1) ++ lk.flatMap (colsAtPos 0) ++ ex.flatMap (colsAtPos 0))
    let rNeed := dedupList (rt :: rKept.map (·.1) ++ rk.flatMap (colsAtPos 0) ++ ex.flatMap (colsAtPos 1))
    .intervalJoin isLeft (pruneFlinkPlan lNeed left) (pruneFlinkPlan rNeed right) lt rt lo hi lk rk ex lKept rKept
  | .streamJoin isLeft left right onPreds loOut roOut =>
    let lKept0 := loOut.filter fun (_, dst) => needed.isEmpty || needed.contains dst
    let rKept := roOut.filter fun (_, dst) => needed.isEmpty || needed.contains dst
    let lKept := if lKept0.isEmpty && rKept.isEmpty then loOut.take 1 else lKept0
    let lNeed := dedupList (lKept.map (·.1) ++ onPreds.flatMap (colsAtPos 0))
    let rNeed := dedupList (rKept.map (·.1) ++ onPreds.flatMap (colsAtPos 1))
    .streamJoin isLeft (pruneFlinkPlan lNeed left) (pruneFlinkPlan rNeed right) onPreds lKept rKept
  | .tumbleAgg input rt sz gk ag =>
    let aggCols := ag.flatMap fun (a, _) =>
      match a with
      | .countStar => []
      | .count e | .sum e | .min e | .max e => colsAtPos 0 e
    let childNeed := dedupList (rt :: gk.flatMap (fun (e, _) => colsAtPos 0 e) ++ aggCols)
    .tumbleAgg (pruneFlinkPlan childNeed input) rt sz gk ag
  | .windowAgg input rt sp gk ag =>
    let aggCols := ag.flatMap fun (a, _) =>
      match a with
      | .countStar => []
      | .count e | .sum e | .min e | .max e => colsAtPos 0 e
    let childNeed := dedupList (rt :: gk.flatMap (fun (e, _) => colsAtPos 0 e) ++ aggCols)
    .windowAgg (pruneFlinkPlan childNeed input) rt sp gk ag
  | .upsertAgg input gk ag =>
    let aggCols := ag.flatMap fun (a, _) =>
      match a with
      | .countStar => []
      | .count e | .sum e | .min e | .max e => colsAtPos 0 e
    let childNeed := dedupList (gk.flatMap (fun (e, _) => colsAtPos 0 e) ++ aggCols)
    .upsertAgg (pruneFlinkPlan childNeed input) gk ag
  | .dedup input pk rt kl => .dedup input pk rt kl
  | .topN input pk ob lim =>
    let childNeed :=
      if needed.isEmpty then []
      else dedupList ((needed.filter (· != "__rn")) ++ pk ++ ob.map (·.1))
    .topN (pruneFlinkPlan childNeed input) pk ob lim

/-! ## Main splitter -/

/-- Split a `Sql.Select` into a Flink SQL continuous query + sink DDL + residual PostgreSQL query.
If the query has no `appendStream` table (or is a `unionAll`), returns `flink := none`
and leaves the entire query in PostgreSQL. -/
def splitSelect (cfg : SplitConfig) (m : Mapping) (q : Sql.Select) : SplitPlan :=
  match q with
  | .unionAll _ _ _ => { flink := none, postgres := q }
  | .mk distinct items froms filter groupBy orderBy offset limit =>
    let indexed := indexFroms froms
    -- 1. Find the first appendStream table with a watermark as the driving stream.
    --    If none exists and `cfg.allowMutableDrive` is enabled, fall back to a mutable
    --    `versionedTable` (or unwatermarked `appendStream`) with a non-empty PRIMARY KEY.
    let driveOpt : Option (Nat × String × StreamMeta × Bool) :=
      match indexed.findSome? (fun (pos, f) =>
        match f with
        | .item (.table t) =>
          let sm := tableStreamMeta m t
          if sm.kind == .appendStream && sm.watermark.isSome then
            some (pos, t, sm, false)
          else none
        | _ => none) with
      | some d => some d
      | none =>
        if cfg.allowMutableDrive then
          indexed.findSome? fun (pos, f) =>
            match f with
            | .item (.table t) =>
              let sm := tableStreamMeta m t
              if sm.kind != .static && !sm.primaryKey.isEmpty then
                some (pos, t, sm, sm.kind != .appendStream || sm.watermark.isNone)
              else none
            | _ => none
        else none
    match driveOpt with
    | none =>
      -- Recursive fallback for derived-table wrappers (e.g. HAVING or aggregated WITH CTEs):
      -- `SELECT ... FROM (SELECT ... GROUP BY ...) AS _sub WHERE ...`
      match froms with
      | [.item (.derived innerQ)] =>
        let innerSp := splitSelect cfg m innerQ
        match innerSp.flink with
        | some f =>
          { flink := some f
            postgres := .mk distinct items [.item (.derived innerSp.postgres)] filter groupBy orderBy offset limit }
        | none => { flink := none, postgres := q }
      | _ => { flink := none, postgres := q }
    | some (drivePos, driveTable, driveSm, driveIsMutable) =>
      let driveWm := driveSm.watermark.getD { column := "" }
      let hasDriveWm := driveSm.watermark.isSome && !driveIsMutable
      let flatConjuncts := filter.flatMap splitConjuncts
      -- Helper: rewrite level-0 cols from absorbed positions to single Flink row (0, 0, matColName).
      let rewriteAbsorbed (e : Sql.Expr) : Sql.Expr :=
        rewriteLevel0Expr (fun p c => .col 0 0 (matColName drivePos p c)) e
      -- 2. Start Flink plan with scan + pushed single-stream filters.
      let (drivePreds, remAfterDrive) := flatConjuncts.partition fun e =>
        isFlinkSafeExpr e && exprOnlyUses (· == drivePos) e
      let baseScan : FlinkPlan := .scan driveTable
      let planAfterDrive : FlinkPlan :=
        drivePreds.foldl (fun acc p => .filter (rewriteAbsorbed p) acc) baseScan
      let driveCols : List String :=
        match findTable m driveTable with
        | some tbl => tbl.columns.map (·.name)
        | none => []
      -- 3. Absorb eligible joins:
      --    - Append-only probe + versionedTable (point-in-time) → `temporalJoin` (`FOR SYSTEM_TIME AS OF`).
      --    - Mutable probe (or `exactCurrentState` or unwatermarked versionedTable) → retract-capable `streamJoin`!
      --    - Static tables stay in PostgreSQL.
      let initState : FlinkPlan × List (Nat × String) × List String × List Sql.Expr × List (Nat × Sql.From) × Bool :=
        (planAfterDrive, [(drivePos, driveTable)], driveCols, remAfterDrive, [], false)
      let (planAfterJoins, absorbedTbls, _, remFilters, remFromsRev, usedStreamJoin) :=
        indexed.foldl (fun (st : FlinkPlan × List (Nat × String) × List String × List Sql.Expr × List (Nat × Sql.From) × Bool) (entry : Nat × Sql.From) =>
          let (curPlan, absTbls, curCols, curRem, keptFroms, usedSJ) := st
          let (pos, f) := entry
          if pos == drivePos then st
          else
            let absPositions := absTbls.map (·.1)
            match f with
            | .item (.table bTable) =>
              let bSm := tableStreamMeta m bTable
              if hasDriveWm && !cfg.exactCurrentState && !usedSJ && isVersionedTable m bTable then
                let bPk := bSm.primaryKey
                match extractTemporalJoinKeys absPositions pos bPk curRem with
                | some (probeKeyExprs, remAfterKeys) =>
                  let bCols := (findTable m bTable).map (fun t => t.columns.map (·.name)) |>.getD []
                  let probeOut := curCols.map fun c => (c, c)
                  let buildOut := bCols.map fun c => (c, matColName drivePos pos c)
                  let probeKeysRewritten := probeKeyExprs.map rewriteAbsorbed
                  let joined := FlinkPlan.temporalJoin false curPlan bTable driveWm.column
                    probeKeysRewritten bPk [] probeOut buildOut
                  let absTbls' := absTbls ++ [(pos, bTable)]
                  let absPos' := absTbls'.map (·.1)
                  let (pushNow, remAfterPush) := remAfterKeys.partition fun e =>
                    isFlinkSafeExpr e && exprOnlyUses absPos'.contains e
                  let joined' := pushNow.foldl (fun acc p => .filter (rewriteAbsorbed p) acc) joined
                  let curCols' := curCols ++ buildOut.map (·.2)
                  (joined', absTbls', curCols', remAfterPush, keptFroms, usedSJ)
                | none => (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
              else if hasDriveWm && !usedSJ && isAppendStream m bTable && bSm.watermark.isSome && cfg.allowStreamToStreamJoin then
                -- Stream × Stream join in Flink! Prefer bounded `intervalJoin` when time bounds exist,
                -- otherwise fall back to regular `streamJoin`.
                let bWm := bSm.watermark.getD { column := "" }
                let bCols := (findTable m bTable).map (fun t => t.columns.map (·.name)) |>.getD []
                let probeOut := curCols.map fun c => (c, c)
                let buildOut := bCols.map fun c => (c, matColName drivePos pos c)
                let curCols' := curCols ++ buildOut.map (·.2)
                match extractIntervalBounds absPositions driveWm.column pos bWm.column curRem with
                | some (lo, hi, remAfterBounds) =>
                  let (lks, rks, remAfterKeys) := extractStreamJoinKeys absPositions pos remAfterBounds
                  if !lks.isEmpty then
                    let lks' := lks.map rewriteAbsorbed
                    let rks' := rks.map (rewriteLevel0Expr fun _ c => .col 0 0 c)
                    let joined := FlinkPlan.intervalJoin false curPlan (.scan bTable)
                      driveWm.column bWm.column lo hi lks' rks' [] probeOut buildOut
                    let absTbls' := absTbls ++ [(pos, bTable)]
                    let absPos' := absTbls'.map (·.1)
                    let (pushNow, remAfterPush) := remAfterKeys.partition fun e =>
                      isFlinkSafeExpr e && exprOnlyUses absPos'.contains e
                    let joined' := pushNow.foldl (fun acc p => .filter (rewriteAbsorbed p) acc) joined
                    (joined', absTbls', curCols', remAfterPush, keptFroms, usedSJ)
                  else
                    (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
                | none =>
                  let (onPreds, remAfterOn) := curRem.partition fun e =>
                    isFlinkSafeExpr e && exprOnlyUses (fun p => p == pos || absPositions.contains p) e
                  if !onPreds.isEmpty then
                    let onRewritten := onPreds.map (rewriteLevel0Expr fun p c =>
                      if p == pos then .col 0 1 c else .col 0 0 (matColName drivePos p c))
                    let joined := FlinkPlan.streamJoin false curPlan (.scan bTable) onRewritten probeOut buildOut
                    let absTbls' := absTbls ++ [(pos, bTable)]
                    (joined, absTbls', curCols', remAfterOn, keptFroms, true)
                  else
                    (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
              else if (driveIsMutable || cfg.exactCurrentState || usedSJ || !hasDriveWm) &&
                      bSm.kind != .static && !bSm.primaryKey.isEmpty then
                -- Retract-capable changelog `streamJoin` for mutable tables (exact current-state SQL semantics)!
                let (onPreds, remAfterOn) := curRem.partition fun e =>
                  isFlinkSafeExpr e && exprOnlyUses (fun p => p == pos || absPositions.contains p) e
                if !onPreds.isEmpty then
                  let bCols := (findTable m bTable).map (fun t => t.columns.map (·.name)) |>.getD []
                  let probeOut := curCols.map fun c => (c, c)
                  let buildOut := bCols.map fun c => (c, matColName drivePos pos c)
                  let onRewritten := onPreds.map (rewriteLevel0Expr fun p c =>
                    if p == pos then .col 0 1 c else .col 0 0 (matColName drivePos p c))
                  let joined := FlinkPlan.streamJoin false curPlan (.scan bTable) onRewritten probeOut buildOut
                  let absTbls' := absTbls ++ [(pos, bTable)]
                  let curCols' := curCols ++ buildOut.map (·.2)
                  (joined, absTbls', curCols', remAfterOn, keptFroms, true)
                else
                  (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
              else
                (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
            | .item (.derived (.mk true _ [.item (.table bTable)] [] none [] 0 none)) =>
              -- `SELECT DISTINCT ... FROM <appendStream>` → promote to Flink Deduplicated Versioned View
              -- and join via `FOR SYSTEM_TIME AS OF` (`temporalJoinView`)!
              if hasDriveWm && !usedSJ then
                match matchDistinctStreamView m f with
                | some (_, bSm) =>
                  let bWm := bSm.watermark.getD { column := "" }
                  match extractTemporalJoinKeys absPositions pos bSm.primaryKey curRem with
                  | some (probeKeyExprs, remAfterKeys) =>
                    let bCols := (findTable m bTable).map (fun t => t.columns.map (·.name)) |>.getD []
                    let probeOut := curCols.map fun c => (c, c)
                    let buildOut := bCols.map fun c => (c, matColName drivePos pos c)
                    let probeKeysRewritten := probeKeyExprs.map rewriteAbsorbed
                    let buildView := FlinkPlan.dedup (.scan bTable) bSm.primaryKey bWm.column true
                    let joined := FlinkPlan.temporalJoinView false curPlan buildView driveWm.column
                      probeKeysRewritten bSm.primaryKey [] probeOut buildOut
                    let absTbls' := absTbls ++ [(pos, bTable)]
                    let absPos' := absTbls'.map (·.1)
                    let (pushNow, remAfterPush) := remAfterKeys.partition fun e =>
                      isFlinkSafeExpr e && exprOnlyUses absPos'.contains e
                    let joined' := pushNow.foldl (fun acc p => .filter (rewriteAbsorbed p) acc) joined
                    let curCols' := curCols ++ buildOut.map (·.2)
                    (joined', absTbls', curCols', remAfterPush, keptFroms, usedSJ)
                  | none => (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
                | none => (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
              else
                (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
            | .leftJoin [.table bTable] onExpr =>
              let bSm := tableStreamMeta m bTable
              if hasDriveWm && !cfg.exactCurrentState && !usedSJ && isVersionedTable m bTable then
                let bPk := bSm.primaryKey
                let onConjs := splitConjuncts onExpr
                match extractTemporalJoinKeys absPositions pos bPk onConjs with
                | some (probeKeyExprs, extraOn) =>
                  let allExtraSafe := extraOn.all fun e =>
                    isFlinkSafeExpr e && exprOnlyUses (fun p => p == pos || absPositions.contains p) e
                  if allExtraSafe then
                    let bCols := (findTable m bTable).map (fun t => t.columns.map (·.name)) |>.getD []
                    let probeOut := curCols.map fun c => (c, c)
                    let buildOut := bCols.map fun c => (c, matColName drivePos pos c)
                    let probeKeysRewritten := probeKeyExprs.map rewriteAbsorbed
                    let extraRewritten := extraOn.map (rewriteLevel0Expr fun p c =>
                      if p == pos then .col 0 1 c else .col 0 0 (matColName drivePos p c))
                    let joined := FlinkPlan.temporalJoin true curPlan bTable driveWm.column
                      probeKeysRewritten bPk extraRewritten probeOut buildOut
                    let absTbls' := absTbls ++ [(pos, bTable)]
                    let curCols' := curCols ++ buildOut.map (·.2)
                    (joined, absTbls', curCols', curRem, keptFroms, usedSJ)
                  else
                    (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
                | none => (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
              else if (driveIsMutable || cfg.exactCurrentState || usedSJ || !hasDriveWm) &&
                      bSm.kind != .static && !bSm.primaryKey.isEmpty then
                let onConjs := splitConjuncts onExpr
                let allSafe := onConjs.all fun e =>
                  isFlinkSafeExpr e && exprOnlyUses (fun p => p == pos || absPositions.contains p) e
                if allSafe && !onConjs.isEmpty then
                  let bCols := (findTable m bTable).map (fun t => t.columns.map (·.name)) |>.getD []
                  let probeOut := curCols.map fun c => (c, c)
                  let buildOut := bCols.map fun c => (c, matColName drivePos pos c)
                  let onRewritten := onConjs.map (rewriteLevel0Expr fun p c =>
                    if p == pos then .col 0 1 c else .col 0 0 (matColName drivePos p c))
                  let joined := FlinkPlan.streamJoin true curPlan (.scan bTable) onRewritten probeOut buildOut
                  let absTbls' := absTbls ++ [(pos, bTable)]
                  let curCols' := curCols ++ buildOut.map (·.2)
                  (joined, absTbls', curCols', curRem, keptFroms, true)
                else
                  (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
              else
                (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
            | .leftJoin [.derived (.mk false [(.col 0 0 fkCol, fkAlias), (.countStar, cntAlias)] [.item (.table bTable)] [] (some [.col 0 0 gkCol]) [] 0 none)] onExpr =>
              -- Absorb `LEFT JOIN (SELECT fk, COUNT(*) FROM child GROUP BY fk)` directly into Flink
              -- as `streamJoin true curPlan (upsertAgg (scan child) ...)`!
              let bSm := tableStreamMeta m bTable
              if fkCol == gkCol && bSm.kind != .static && !bSm.primaryKey.isEmpty &&
                 (cfg.allowMutableDrive || cfg.allowUpsertAgg) then
                let onConjs := splitConjuncts onExpr
                let allSafe := onConjs.all fun e =>
                  isFlinkSafeExpr e && exprOnlyUses (fun p => p == pos || absPositions.contains p) e
                if allSafe && !onConjs.isEmpty then
                  let aggPlan := FlinkPlan.upsertAgg (.scan bTable) [(.col 0 0 fkCol, fkAlias)] [(.countStar, cntAlias)]
                  let probeOut := curCols.map fun c => (c, c)
                  let buildOut := [(fkAlias, matColName drivePos pos fkAlias), (cntAlias, matColName drivePos pos cntAlias)]
                  let onRewritten := onConjs.map (rewriteLevel0Expr fun p c =>
                    if p == pos then .col 0 1 c else .col 0 0 (matColName drivePos p c))
                  let joined := FlinkPlan.streamJoin true curPlan aggPlan onRewritten probeOut buildOut
                  let absTbls' := absTbls ++ [(pos, bTable)]
                  let curCols' := curCols ++ buildOut.map (·.2)
                  (joined, absTbls', curCols', curRem, keptFroms, true)
                else
                  (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
              else
                (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
            | _ => (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ)
        ) initState
      let remFroms := remFromsRev.reverse
      let absPositions := absorbedTbls.map (·.1)
      let planIsAppendOnly := hasDriveWm && !usedStreamJoin
      -- 4. Check for Tumble-Window Pre-Aggregation or Upsert Aggregation when all FROMs & WHEREs are absorbed.
      let aggSplit? : Option SplitPlan :=
        match groupBy with
        | some grpExprs =>
          if remFroms.isEmpty && remFilters.isEmpty &&
             grpExprs.all (fun e => isFlinkSafeExpr e && exprOnlyUses absPositions.contains e) then
            let grpNamed : List (Sql.Expr × String) :=
              (grpExprs.zip (List.range grpExprs.length)).map fun (e, i) => (e, s!"__g_{i}")
            let flinkGrpKeys : List (Sql.Expr × String) :=
              grpNamed.map fun (e, n) => (rewriteAbsorbed e, n)
            let isGlobal := grpExprs.isEmpty
            let decomposed? := (items.zip (List.range items.length)).mapM fun (it, i) =>
              decomposeAggItem i isGlobal grpNamed rewriteAbsorbed it
            match decomposed? with
            | none => none
            | some parts =>
              let partialAggs := parts.flatMap (·.1)
              let pgItems := parts.map (·.2.1)
              let aggSinkCols := parts.flatMap (·.2.2)
              let grpSinkCols : List Column := grpNamed.map fun (e, n) =>
                let (ty, nul) :=
                  match e with
                  | .col 0 p c =>
                    match absorbedTbls.find? (·.1 == p) with
                    | some (_, tblName) => lookupColSchema m tblName c
                    | none => (.text, true)
                  | _ => (.text, true)
                { name := n, type := ty, nullable := nul }
              let effWindow : Option WindowSpec :=
                if !planIsAppendOnly then none
                else
                  match cfg.windowSpec with
                  | some ws => some ws
                  | none => cfg.tumbleWindowMs.map WindowSpec.tumble
              match effWindow with
              | some (.tumble sz) =>
                if sz > 0 then
                  let rawFp := FlinkPlan.tumbleAgg planAfterJoins driveWm.column sz flinkGrpKeys partialAggs
                  let fp := if cfg.pruneColumns then pruneFlinkPlan [] rawFp else rawFp
                  let winCols : List Column := [
                    { name := "window_start", type := .timestamp, nullable := false },
                    { name := "window_end", type := .timestamp, nullable := false },
                    { name := "window_time", type := .timestamp, nullable := false }
                  ]
                  let pkCols := ["window_start", "window_end"] ++ grpNamed.map (·.2)
                  let sink : SinkSpec := {
                    tableName := cfg.sinkTable
                    columns := winCols ++ grpSinkCols ++ aggSinkCols
                    primaryKey := pkCols
                    eventTimeCol := some "window_time"
                    changelog := .appendOnly
                  }
                  let pgGroupBy : Option (List Sql.Expr) :=
                    some (grpNamed.map fun (_, n) => .col 0 0 n)
                  let pgSelect : Sql.Select :=
                    .mk distinct pgItems [.item (.table cfg.sinkTable)] [] pgGroupBy orderBy offset limit
                  some { flink := some (fp, sink), postgres := pgSelect }
                else none
              | some ws =>
                if ws.isValid then
                  let rawFp := FlinkPlan.windowAgg planAfterJoins driveWm.column ws flinkGrpKeys partialAggs
                  let fp := if cfg.pruneColumns then pruneFlinkPlan [] rawFp else rawFp
                  let winCols : List Column := [
                    { name := "window_start", type := .timestamp, nullable := false },
                    { name := "window_end", type := .timestamp, nullable := false },
                    { name := "window_time", type := .timestamp, nullable := false }
                  ]
                  let pkCols := ["window_start", "window_end"] ++ grpNamed.map (·.2)
                  let sink : SinkSpec := {
                    tableName := cfg.sinkTable
                    columns := winCols ++ grpSinkCols ++ aggSinkCols
                    primaryKey := pkCols
                    eventTimeCol := some "window_time"
                    changelog := .appendOnly
                  }
                  let pgGroupBy : Option (List Sql.Expr) :=
                    some (grpNamed.map fun (_, n) => .col 0 0 n)
                  let pgSelect : Sql.Select :=
                    .mk distinct pgItems [.item (.table cfg.sinkTable)] [] pgGroupBy orderBy offset limit
                  some { flink := some (fp, sink), postgres := pgSelect }
                else none
              | none =>
                if cfg.allowUpsertAgg || !planIsAppendOnly then
                  let rawFp := FlinkPlan.upsertAgg planAfterJoins flinkGrpKeys partialAggs
                  let fp := if cfg.pruneColumns then pruneFlinkPlan [] rawFp else rawFp
                  let (pkCols, extraPkCols) :=
                    if grpNamed.isEmpty then
                      (["__pk"], [{ name := "__pk", type := .int64, nullable := false }])
                    else
                      (grpNamed.map (·.2), [])
                  let sink : SinkSpec := {
                    tableName := cfg.sinkTable
                    columns := extraPkCols ++ grpSinkCols ++ aggSinkCols
                    primaryKey := pkCols
                    eventTimeCol := none
                    changelog := .upsert pkCols
                  }
                  -- Already 1 row per group key in Flink `upsertAgg` → NO redundant GROUP BY in serving DB!
                  let directItems := pgItems.map fun (e, n) => (stripRollupAgg e, n)
                  let pgSelect : Sql.Select :=
                    .mk distinct directItems [.item (.table cfg.sinkTable)] [] none orderBy offset limit
                  some { flink := some (fp, sink), postgres := pgSelect }
                else none
          else none
        | none => none
      match aggSplit? with
      | some sp => sp
      | none =>
        -- 5. Standard partial materialization: carry all required cols + PKs + event_time.
        let referencedCols : List (Nat × String) :=
          items.flatMap (fun (e, _) => collectLevel0Cols e) ++
          remFilters.flatMap collectLevel0Cols ++
          remFroms.flatMap (fun (_, f) => collectFromCols f) ++
          (groupBy.getD []).flatMap collectLevel0Cols
        let absorbedRefs := referencedCols.filter fun (p, _) => absPositions.contains p
        -- Track positions that came from a `LEFT JOIN` (their columns are always nullable and not in PK).
        let leftJoinedPositions : List Nat :=
          indexed.filterMap fun (pos, f) =>
            match f with
            | .leftJoin _ _ => some pos
            | _ => none
        -- Synthesize extra metadata columns:
        -- - If `usedStreamJoin`: carry PKs of non-left-joined absorbed tables so Flink can maintain a composite upsert PK.
        -- - Otherwise: carry PKs of absorbed appendStreams (and the driving table) + event_time if present.
        let extraMetaCols : List (Nat × String) :=
          absorbedTbls.flatMap (fun (p, tName) =>
            let sm := tableStreamMeta m tName
            if !leftJoinedPositions.contains p && (usedStreamJoin || p == drivePos || sm.kind == .appendStream) then
              sm.primaryKey.map (fun pk => (p, pk))
            else []) ++
          (if hasDriveWm && !usedStreamJoin then [(drivePos, driveWm.column)] else [])
        let carriedPairs := dedupList (extraMetaCols ++ absorbedRefs)
        let projItems : List (Sql.Expr × String) :=
          carriedPairs.map fun (p, c) =>
            let mc := matColName drivePos p c
            (.col 0 0 mc, mc)
        let rawProjFp := FlinkPlan.project projItems planAfterJoins
        let baseSinkCols : List Column :=
          carriedPairs.map fun (p, c) =>
            let mc := matColName drivePos p c
            let (ty, nul) :=
              if c == "__cnt" then (.int64, true)
              else
                match absorbedTbls.find? (·.1 == p) with
                | some (_, tblName) => lookupColSchema m tblName c
                | none => (.text, true)
            { name := mc, type := ty, nullable := nul || leftJoinedPositions.contains p }
        -- Push unfiltered `ORDER BY ... LIMIT K` (K ≤ 200) into Flink `TopN`!
        let topNOrd? : Option (List (String × GraphIR.SortDir) × Nat) :=
          if cfg.pushTopN && !distinct && remFroms.isEmpty && remFilters.isEmpty &&
             groupBy.isNone && offset == 0 && !orderBy.isEmpty then
            match limit with
            | some lim =>
              if lim > 0 && lim <= 200 then
                match orderBy.mapM (fun (ord, dir, _) =>
                  match items[ord]? with
                  | some (.col 0 p c, _) =>
                    if absPositions.contains p then some (matColName drivePos p c, dir) else none
                  | _ => none) with
                | some ob => some (ob, lim)
                | none => none
              else none
            | none => none
          else none
        let (rawFp, sinkCols) : FlinkPlan × List Column :=
          match topNOrd? with
          | some (ob, lim) =>
            (FlinkPlan.topN rawProjFp [] ob lim,
             baseSinkCols ++ [{ name := "__rn", type := .int64, nullable := false }])
          | none => (rawProjFp, baseSinkCols)
        let flinkPlan := if cfg.pruneColumns then pruneFlinkPlan (sinkCols.map (·.name)) rawFp else rawFp
        let inferredSinkMeta := (flinkPlan.inferMeta m).toOption
        let sink : SinkSpec := {
          tableName := cfg.sinkTable
          columns := sinkCols
          primaryKey := (inferredSinkMeta.map (·.primaryKey)).getD driveSm.primaryKey
          eventTimeCol := inferredSinkMeta.bind (·.eventTime.timeCol?)
          changelog := (inferredSinkMeta.map (·.changelog)).getD .appendOnly
        }
        -- Map each remaining From's old start position to its new position (starting at 1).
        let rec buildPosMap (entries : List (Nat × Sql.From)) (nextPos : Nat) : List (Nat × Nat) :=
          match entries with
          | [] => []
          | (oldStart, f) :: rest =>
            let pairs := (List.range f.width).map fun off => (oldStart + off, nextPos + off)
            pairs ++ buildPosMap rest (nextPos + f.width)
        let posMap := buildPosMap remFroms 1
        let rewritePg (e : Sql.Expr) : Sql.Expr :=
          rewriteLevel0Expr (fun p c =>
            if absPositions.contains p then
              .col 0 0 (matColName drivePos p c)
            else
              match posMap.find? (·.1 == p) with
              | some (_, newP) => .col 0 newP c
              | none => .col 0 p c) e
        let pgFroms : List Sql.From :=
          .item (.table cfg.sinkTable) :: remFroms.map (fun (_, f) => rewriteFrom (fun p c =>
            if absPositions.contains p then .col 0 0 (matColName drivePos p c)
            else match posMap.find? (·.1 == p) with
              | some (_, newP) => .col 0 newP c
              | none => .col 0 p c) f)
        let pgItems := items.map fun (e, n) => (rewritePg e, n)
        let pgFilter := remFilters.map rewritePg
        let pgGroupBy := groupBy.map fun ks => ks.map rewritePg
        let pgSelect : Sql.Select :=
          .mk distinct pgItems pgFroms pgFilter pgGroupBy orderBy offset limit
        { flink := some (flinkPlan, sink), postgres := pgSelect }

end CypherLean.Materialize
