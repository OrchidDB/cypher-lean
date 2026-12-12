import CypherLean.Materialize.FlinkIR
import CypherLean.Optimize.Cost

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
  /-- Skip single-table `project`-only sinks (no joins, no aggregation, no TopN) since
  PostgreSQL already serves indexed single-table reads in ~0.02 ms without CDC duplication. -/
  skipSingleTableProject : Bool := true
  /-- Hard cap on the number of stateful regular `streamJoin` operators per Flink plan
  (`0` = unlimited). Excess joins stay in PostgreSQL to prevent RocksDB state blowup. -/
  maxStreamJoinDepth : Nat := 0
  /-- Estimated regular join state rows per plan, including intermediate inputs.
  Zero disables the budget. A positive value requires estimates for joined inputs. -/
  maxRegularJoinStateRows : Nat := 0
  /-- Only lower a join into a `FOR SYSTEM_TIME AS OF` temporal join when it is exactly
  equivalent to the current-state SQL join: every build-side column the query touches is
  immutable after insert and the build table is never hard-deleted. -/
  exactTemporalJoins : Bool := false
  /-- Only emit a sink when it beats PostgreSQL serving the query from its source tables:
  aggregates, append-only Top-N and denormalized joins whose residual filter/order spans
  several tables. Single-table reads, retracting Top-N and retracting `MIN`/`MAX`/
  `COUNT(DISTINCT)` stay in PostgreSQL. -/
  requireBenefit : Bool := false
  /-- With `requireBenefit`: an aggregate over a mutable (retracting) table is only worth a sink
  when the table is known to hold at least this many rows (`0` disables the check; tables
  without an estimate are kept). Append-only streams grow without bound and always qualify. -/
  minAggregateRows : Nat := 0
  /-- With `requireBenefit`: minimum `(inputRows * filterSel) / outputGroups` compression ratio
  required to materialize an unwindowed `upsertAgg` over a mutable table (`0` disables). -/
  minAggReductionRatio : Nat := 0
  /-- Maximum peak multiplicity (children per parent key) allowed for `jsonbObjAgg` rollups
  (`0` = unlimited). Guards against multi-MB JSONB cells on skewed keys. -/
  maxJsonbFanout : Nat := 200
  /-- Roll up bounded 1:N dependent entities & partitioned Top-N sinks into single-row
  keyed JSONB arrays (`PRIMARY KEY (keyCol)`, `__json_items JSONB`) unrolled in PostgreSQL
  via `LATERAL jsonb_array_elements(...)` (enabling pre-sorted sort elimination). -/
  rollupDependentEntities : Bool := false
  /-- Opt-in wire-format rollup: rolls up 1:N scalar child columns (e.g. BSBM Q2
  `productfeature`) into `ARRAY_AGG(...)` on a 1-row-per-parent PK sink so the client
  expands the array in memory instead of repeating wide parent columns over TCP. -/
  wireRollup : Bool := false
  /-- Optional query name (used to match query-specific `BatchAccessStats` hints in `Statistics`). -/
  queryName : Option String := none
  /-- Allow `SELECT DISTINCT` pushdown into Flink `upsertAgg` (`GROUP BY`) even when
  projected columns are nullable (safe in Flink SQL `GROUP BY` semantics; disabled by
  default for PostgreSQL PK sinks which require `NOT NULL` PK columns). -/
  allowNullableDistinct : Bool := false
  deriving Repr, DecidableEq

/-! ## Expression inspection and rewriting helpers -/

/-- Check whether an expression restricts `(pos, col)` exclusively to declared monotonic
terminal state values in `Statistics.terminalStates`. -/
private partial def isTerminalExpr (stats : Statistics) (tbl : String) (pos : Nat) : Sql.Expr → Bool
  | .cmp .eq (.col 0 p c) (.lit (.string v))
  | .cmp .eq (.lit (.string v)) (.col 0 p c) =>
    p == pos && stats.isTerminalValue tbl c v
  | .or a b => isTerminalExpr stats tbl pos a && isTerminalExpr stats tbl pos b
  | .and a b => isTerminalExpr stats tbl pos a || isTerminalExpr stats tbl pos b
  | _ => false

/-- True when a mutable `versionedTable` scan can be **promoted to append-only** with exact
SQL semantics: the table is never hard-deleted (`!sm.hardDeletes`), and either
1. every column referenced by the query is immutable (`sm.isImmutableCol c`), OR
2. `preds` restricts rows to a declared monotonic terminal state (`Statistics.terminalStates`). -/
private def isPromotedAppendOnly (m : Mapping) (stats : Statistics) (tbl : String)
    (pos : Nat) (usedCols : List String) (preds : List Sql.Expr) : Bool :=
  let sm := tableStreamMeta m tbl
  if sm.kind == .appendStream then true
  else if sm.kind == .versionedTable && !sm.hardDeletes then
    let allImmutable := !usedCols.isEmpty && usedCols.all sm.isImmutableCol
    let terminalFilt := preds.any (isTerminalExpr stats tbl pos)
    allImmutable || terminalFilt
  else false

/-- Match a batch-key filter `col = ANY($param)` on an absorbed table position. -/
private def matchBatchAnyFilter (absPositions : List Nat) : Sql.Expr → Option (Nat × String)
  | .fn "__pg_quant" [.col 0 p c, _, .lit (.string "= ANY")] =>
    if absPositions.contains p then some (p, c) else none
  | _ => none

/-- PostgreSQL cast type needed when unrolling a column from `jsonb_array_elements` via `->>`.
Returns `some none` for plain text (no cast needed), `some (some pgTy)` for scalar types,
and `none` for unsupported/array types. -/
private def pgUnrollCastType (col : Column) : Option (Option String) :=
  match col.sqlType with
  | some st =>
    if st.endsWith "[]" then none
    else if st == "text" || st == "varchar" || st == "character varying" then some none
    else some (some st)
  | none =>
    match col.type with
    | .text => some none
    | .int64 => some (some "bigint")
    | .double => some (some "double precision")
    | .boolean => some (some "boolean")
    | .timestamp => some (some "timestamp")
    | _ => none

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
       name == "current_date" || name == "random" || name.startsWith "__pg_" ||
       name == "jsonb_build_object" || name == "jsonb_typeof" || name == "split_part" ||
       name == "array_position" || name == "bool_or" || name == "bool_and" ||
       name == "array_agg" || name == "jsonb_agg" || name == "string_agg" ||
       name == "to_jsonb" || name == "concat_ws" || name == "like_escape" then
      false
    else args.all isFlinkSafeExpr
  | .array args => args.all isFlinkSafeExpr
  | .countStar | .agg _ _ | .exists _ | .sub _ => false

mutual
/-- Collect all level-0 `(pos, col)` references in an expression (including inside subqueries:
levels are absolute, so a correlated reference to the outermost query is level 0 at any depth). -/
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
  | .mk _ items froms filter grp _ _ _ =>
    let fromCols := froms.flatMap fun
      | .item (.lateral q') => collectLevel0Select q'
      | .item (.unnest e) => collectLevel0Cols e
      | .leftJoin is on =>
        (is.flatMap fun
          | .lateral q' => collectLevel0Select q'
          | .unnest e => collectLevel0Cols e
          | _ => []) ++ collectLevel0Cols on
      | _ => []
    items.flatMap (fun (e, _) => collectLevel0Cols e) ++
    fromCols ++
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
/-- Rewrite level-0 column references `(pos, col)` via `f pos col` (including inside subqueries:
levels are absolute, so a subquery's own columns are never level 0). -/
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
    let rwIt : Sql.Item → Sql.Item
      | .lateral q' => .lateral (rewriteLevel0Select f q')
      | .unnest e => .unnest (rewriteLevel0Expr f e)
      | i => i
    .mk d
      (items.map fun (e, n) => (rewriteLevel0Expr f e, n))
      (froms.map fun fr => match fr with
        | .item i => .item (rwIt i)
        | .leftJoin is on => .leftJoin (is.map rwIt) (rewriteLevel0Expr f on))
      (filter.map (rewriteLevel0Expr f))
      (grp.map fun ks => ks.map (rewriteLevel0Expr f))
      ord off lim
end

mutual
/-- Collect `(pos, col)` references to the scope `depth` levels above `e`'s own level
(`depth = 0` is the current query), descending into subqueries. -/
partial def refsAtDepth (depth : Nat) : Sql.Expr → List (Nat × String)
  | .col l p c => if l == depth then [(p, c)] else []
  | .lit _ | .countStar => []
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    refsAtDepth depth a ++ refsAtDepth depth b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => refsAtDepth depth a
  | .caseWhen arms d =>
    arms.flatMap (fun (c, v) => refsAtDepth depth c ++ refsAtDepth depth v) ++ refsAtDepth depth d
  | .fn _ args | .array args => args.flatMap (refsAtDepth depth)
  | .exists q | .sub q => refsAtDepthSelect (depth + 1) q

partial def refsAtDepthItem (depth : Nat) : Sql.Item → List (Nat × String)
  | .derived q | .lateral q => refsAtDepthSelect (depth + 1) q
  | .unnest e => refsAtDepth depth e
  | i => if depth == 0 then collectItemColsShallow i else []

partial def refsAtDepthSelect (depth : Nat) : Sql.Select → List (Nat × String)
  | .unionAll _ a b => refsAtDepthSelect depth a ++ refsAtDepthSelect depth b
  | .mk _ items froms filter grp _ _ _ =>
    items.flatMap (fun (e, _) => refsAtDepth depth e) ++
    froms.flatMap (fun f => match f with
      | .item i => refsAtDepthItem depth i
      | .leftJoin is on => is.flatMap (refsAtDepthItem depth) ++ refsAtDepth depth on) ++
    filter.flatMap (refsAtDepth depth) ++
    (grp.getD []).flatMap (refsAtDepth depth)

/-- Level-0 references inside graph-only items (`recTrail`, `reach`); conservative. -/
partial def collectItemColsShallow : Sql.Item → List (Nat × String)
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
    sk.flatMap (refsAtDepth 0) ++ sc.flatMap (fun p => refsAtDepth 0 p.2) ++
    prior.flatMap (fun xs => xs.flatMap (refsAtDepth 0)) ++ kf.flatMap (fun p => refsAtDepth 0 p.2)
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => sk.flatMap (refsAtDepth 0)
  | _ => []
end

/-- Split a conjunction tree `a AND b` into a flat list of conjuncts. -/
def splitConjuncts : Sql.Expr → List Sql.Expr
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
  -- The build column may be on either side (`dim.pk = event.fk` or `event.fk = dim.pk`).
  let side (bc other : Sql.Expr) : Option Sql.Expr :=
    match bc with
    | .col 0 p c =>
      if p == bPos && c == pkCol && isFlinkSafeExpr other && exprOnlyUses absorbed.contains other then
        some other
      else none
    | _ => none
  match e with
  | .cmp .eq a b => (side b a).orElse fun _ => side a b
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

/-- Estimated rows PostgreSQL reads from `sm`'s table per call when `boundCols` are bound by
equality to parameters: the table's rows divided by the distinct values of the bound leading
columns of its best index (no usable index: the whole table). `none` without a row estimate. -/
def perCallRows (sm : StreamMeta) (boundCols : List String) : Option Nat :=
  sm.estimatedRows.map fun n =>
    let selectivity (cs : List String) : Nat := cs.foldl (fun acc c =>
      match sm.distinctValues.lookup c with
      | some d => if d > 1 then acc * d else acc
      | none => acc) 1
    let pkSel : Nat := if !sm.primaryKey.isEmpty && sm.primaryKey.all boundCols.contains then n else 1
    let divisor : Nat :=
      if sm.indexes.isEmpty then max pkSel (selectivity boundCols)
      else max pkSel (sm.indexes.foldl (fun best idx =>
        max best (selectivity (idx.takeWhile boundCols.contains))) 1)
    n / max divisor 1

/-- Declared SQL type of a source column, when the mapping carries it. -/
def lookupColSqlType (m : Mapping) (tableName colName : String) : Option String :=
  (findTable m tableName).bind fun t => (t.columns.find? (·.name == colName)).bind (·.sqlType)

/-- `CAST(e AS ty)` in a PostgreSQL serving query (rendered by the plain renderer only). -/
def pgCast (e : Sql.Expr) (ty : String) : Sql.Expr :=
  .fn "__pg_cast" [e, .lit (.string ty)]

/-- Collect level-0 column references inside a residual `Sql.Item`. -/
def collectItemCols : Sql.Item → List (Nat × String)
  | .unnest e => collectLevel0Cols e
  | .lateral q => collectLevel0Select q
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
    sk.flatMap collectLevel0Cols ++
    sc.flatMap (fun p => collectLevel0Cols p.2) ++
    prior.flatMap (fun xs => xs.flatMap collectLevel0Cols) ++
    kf.flatMap (fun p => collectLevel0Cols p.2)
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => sk.flatMap collectLevel0Cols
  | _ => []

/-- Collect level-0 column references inside a residual `Sql.From` item. -/
def collectFromCols : Sql.From → List (Nat × String)
  | .item i => collectItemCols i
  | .leftJoin is on => is.flatMap collectItemCols ++ collectLevel0Cols on

/-- Rewrite level-0 column references inside a residual `Sql.Item`. -/
def rewriteItem (f : Nat → String → Sql.Expr) : Sql.Item → Sql.Item
  | .unnest e => .unnest (rewriteLevel0Expr f e)
  | .lateral q => .lateral (rewriteLevel0Select f q)
  | .recTrail et near far eid tt tk tc minD sk sc prior kf =>
    .recTrail et near far eid tt tk tc minD
      (sk.map (rewriteLevel0Expr f))
      (sc.map fun (n, e) => (n, rewriteLevel0Expr f e))
      (prior.map fun xs => xs.map (rewriteLevel0Expr f))
      (kf.map fun (i, e) => (i, rewriteLevel0Expr f e))
  | .reach et near far tt tk sk =>
    .reach et near far tt tk (sk.map (rewriteLevel0Expr f))
  | .minDepthReach et near far tt tk sk =>
    .minDepthReach et near far tt tk (sk.map (rewriteLevel0Expr f))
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
  | .fn n1 a1, .fn n2 a2 => n1 == n2 && a1.length == a2.length && (a1.zip a2).all fun (x, y) => exprBeq x y
  | _, _ => false

/-- Type of a simple scalar expression: a column (typed by `colTy`), or integer arithmetic /
`CASE` over integer operands. `none` when the type is not certain. -/
partial def simpleExprTy (colTy : Nat → String → Option Ty) : Sql.Expr → Option Ty
  | .col 0 p c => colTy p c
  | .lit (.int _) => some .int64
  | .arith op a b =>
    if op != .div && op != .pow && simpleExprTy colTy a == some .int64 &&
       simpleExprTy colTy b == some .int64 then some .int64 else none
  | .abs a => if simpleExprTy colTy a == some .int64 then some .int64 else none
  | .caseWhen arms d =>
    if simpleExprTy colTy d == some .int64 &&
       arms.all (fun (_, v) => simpleExprTy colTy v == some .int64) then some .int64 else none
  | _ => none

/-- Plan a single `SELECT` item for Flink partial-aggregation + Postgres rollup.
Returns `(flinkPartialAggs, postgresRollupExpr, sinkColumns)`. -/
partial def decomposeAggItem (idx : Nat) (isGlobal : Bool) (allowCountDistinct : Bool)
    (groupKeys : List (Sql.Expr × String))
    (rewriteToFlink : Sql.Expr → Sql.Expr)
    (item : Sql.Expr × String)
    (exprTy : Sql.Expr → Option Ty := fun _ => some .int64)
    (exactTypes : Bool := false)
    (exprSqlType : Sql.Expr → Option String := fun _ => none) :
    Option (List (PartialAgg × String) × (Sql.Expr × String) × List Column) :=
  let (e0, outName) := item
  -- A cast around an aggregate (`count(*)::integer`) is applied to the PostgreSQL rollup.
  let (e, outerCast) : Sql.Expr × Option String :=
    match e0 with
    | .fn "__pg_cast" [inner, .lit (.string ty)] => (inner, some ty)
    | _ => (e0, none)
  let castOut (r : Option (List (PartialAgg × String) × (Sql.Expr × String) × List Column)) :=
    r.map fun (aggs, (pe, n), cols) =>
      (aggs, ((match outerCast with | some ty => pgCast pe ty | none => pe), n), cols)
  -- PostgreSQL `count` is `bigint`; the rollup `SUM` of partial counts is `numeric`.
  let cntOut (pe : Sql.Expr) : Sql.Expr := if exactTypes then pgCast pe "bigint" else pe
  castOut <|
  -- 1) Does `e` match one of the GROUP BY keys?
  match groupKeys.find? (fun (ke, _) => exprBeq ke e) with
  | some (_, kName) =>
    some ([], (.col 0 0 kName, outName), [])
  | none =>
    -- 1b) `COALESCE(agg, defLit)` (lowered to `CASE WHEN agg IS NOT NULL THEN agg ELSE defLit END`):
    --     decompose `agg` and re-wrap the PG rollup expression in `COALESCE(..., defLit)`.
    match e with
    | .caseWhen [(.isNotNull a1, a2)] (.lit defLit) =>
      if exprBeq a1 a2 then
        (decomposeAggItem idx isGlobal allowCountDistinct groupKeys rewriteToFlink (a1, outName)
            exprTy exactTypes exprSqlType).map fun (aggs, (pe, n), cols) =>
          (aggs, (.caseWhen [(.isNotNull pe, pe)] (.lit defLit), n), cols)
      else none
    | _ =>
    if outerCast.isSome && !(match e with | .countStar | .agg _ _ => true | _ => false) then none else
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
      some ([(.countStar, col)], (cntOut pgExpr, outName), [{ name := col, type := .int64, nullable := false }])
    | .agg .countStar _ =>
      let col := s!"__cnt_{idx}"
      let pgExpr :=
        if isGlobal then
          .caseWhen [(.isNull (.agg .sum (.col 0 0 col)), .lit (.int 0))]
            (.agg .sum (.col 0 0 col))
        else
          .agg .sum (.col 0 0 col)
      some ([(.countStar, col)], (cntOut pgExpr, outName), [{ name := col, type := .int64, nullable := false }])
    | .agg .count arg =>
      if isFlinkSafeExpr arg then
        let col := s!"__cnt_{idx}"
        let pgExpr :=
          if isGlobal then
            .caseWhen [(.isNull (.agg .sum (.col 0 0 col)), .lit (.int 0))]
              (.agg .sum (.col 0 0 col))
          else
            .agg .sum (.col 0 0 col)
        some ([(.count (rewriteToFlink arg), col)], (cntOut pgExpr, outName),
          [{ name := col, type := .int64, nullable := false }])
      else none
    | .agg .countDistinct arg =>
      if allowCountDistinct && isFlinkSafeExpr arg then
        let col := s!"__cntd_{idx}"
        let pgExpr :=
          if isGlobal then
            .caseWhen [(.isNull (.agg .sum (.col 0 0 col)), .lit (.int 0))]
              (.agg .sum (.col 0 0 col))
          else
            .agg .sum (.col 0 0 col)
        some ([(.countDistinct (rewriteToFlink arg), col)], (cntOut pgExpr, outName),
          [{ name := col, type := .int64, nullable := false }])
      else none
    | .agg .sum arg =>
      -- Exact mode: only integer sums (Flink BIGINT = PostgreSQL integer sum); `numeric`
      -- columns would be summed in floating point and stay in PostgreSQL instead.
      if isFlinkSafeExpr arg && (!exactTypes || exprTy arg == some .int64) then
        let col := s!"__sum_{idx}"
        -- PostgreSQL: sum(int2/int4) is bigint, sum(int8) is numeric.
        let sumTy : String :=
          match exprSqlType arg with
          | some t => if t == "int2" || t == "int4" || t == "smallint" || t == "integer" || t == "int" then "bigint" else "numeric"
          | none => "numeric"
        let pe : Sql.Expr := .agg .sum (.col 0 0 col)
        some ([(.sum (rewriteToFlink arg), col)], ((if exactTypes then pgCast pe sumTy else pe), outName),
          [{ name := col, type := .int64, nullable := true, sqlType := if exactTypes then some sumTy else none }])
      else none
    | .agg .min arg =>
      if isFlinkSafeExpr arg && (!exactTypes || (exprTy arg).isSome) then
        let col := s!"__min_{idx}"
        some ([(.min (rewriteToFlink arg), col)], (.agg .min (.col 0 0 col), outName),
          [{ name := col, type := (if exactTypes then (exprTy arg).getD .int64 else .int64), nullable := true,
             sqlType := if exactTypes then exprSqlType arg else none }])
      else none
    | .agg .max arg =>
      if isFlinkSafeExpr arg && (!exactTypes || (exprTy arg).isSome) then
        let col := s!"__max_{idx}"
        some ([(.max (rewriteToFlink arg), col)], (.agg .max (.col 0 0 col), outName),
          [{ name := col, type := (if exactTypes then (exprTy arg).getD .int64 else .int64), nullable := true,
             sqlType := if exactTypes then exprSqlType arg else none }])
      else none
    | .agg .avg arg =>
      -- Decompose AVG(x) → Flink computes (SUM(x), COUNT(x)), Postgres computes SUM(s) / SUM(c).
      -- Not in exact mode: a one-row-per-group read divides two integers.
      if isFlinkSafeExpr arg && !exactTypes then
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
    | .fn "__pg_count_star_filter" [pred] =>
      if isFlinkSafeExpr pred then
        let col := s!"__cntf_{idx}"
        let pgExpr :=
          if isGlobal then
            .caseWhen [(.isNull (.agg .sum (.col 0 0 col)), .lit (.int 0))] (.agg .sum (.col 0 0 col))
          else .agg .sum (.col 0 0 col)
        some ([(.filtered .countStar (rewriteToFlink pred), col)], (cntOut pgExpr, outName),
          [{ name := col, type := .int64, nullable := false }])
      else none
    | .fn "__pg_distinct_count" [arg] =>
      if allowCountDistinct && isFlinkSafeExpr arg then
        let col := s!"__cntd_{idx}"
        let pgExpr :=
          if isGlobal then
            .caseWhen [(.isNull (.agg .sum (.col 0 0 col)), .lit (.int 0))] (.agg .sum (.col 0 0 col))
          else .agg .sum (.col 0 0 col)
        some ([(.countDistinct (rewriteToFlink arg), col)], (cntOut pgExpr, outName),
          [{ name := col, type := .int64, nullable := false }])
      else none
    | .fn "__pg_filter_count" [arg, pred] =>
      if isFlinkSafeExpr arg && isFlinkSafeExpr pred then
        let col := s!"__cntf_{idx}"
        let pgExpr :=
          if isGlobal then
            .caseWhen [(.isNull (.agg .sum (.col 0 0 col)), .lit (.int 0))] (.agg .sum (.col 0 0 col))
          else .agg .sum (.col 0 0 col)
        some ([(.filtered (.count (rewriteToFlink arg)) (rewriteToFlink pred), col)], (cntOut pgExpr, outName),
          [{ name := col, type := .int64, nullable := false }])
      else none
    | .fn "__pg_filter_sum" [arg, pred] =>
      if isFlinkSafeExpr arg && isFlinkSafeExpr pred && (!exactTypes || exprTy arg == some .int64) then
        let col := s!"__sumf_{idx}"
        let pe : Sql.Expr := .agg .sum (.col 0 0 col)
        some ([(.filtered (.sum (rewriteToFlink arg)) (rewriteToFlink pred), col)], (pe, outName),
          [{ name := col, type := (exprTy arg).getD .double, nullable := true }])
      else none
    | .fn "__pg_distinct___pg_filter_count" [arg, pred] =>
      if allowCountDistinct && isFlinkSafeExpr arg && isFlinkSafeExpr pred then
        let col := s!"__cntdf_{idx}"
        let pgExpr :=
          if isGlobal then
            .caseWhen [(.isNull (.agg .sum (.col 0 0 col)), .lit (.int 0))] (.agg .sum (.col 0 0 col))
          else .agg .sum (.col 0 0 col)
        some ([(.filtered (.countDistinct (rewriteToFlink arg)) (rewriteToFlink pred), col)], (cntOut pgExpr, outName),
          [{ name := col, type := .int64, nullable := false }])
      else none
    | .caseWhen [(.isNotNull (.agg .sum arg), .agg .sum arg2)] fallback =>
      if exprBeq arg arg2 && isFlinkSafeExpr arg && (collectLevel0Cols fallback).isEmpty && (!exactTypes || exprTy arg == some .int64) then
        let col := s!"__sum_{idx}"
        let pe : Sql.Expr := .agg .sum (.col 0 0 col)
        let coalesced := Sql.Expr.caseWhen [(.isNotNull pe, pe)] fallback
        some ([(.sum (rewriteToFlink arg), col)], (coalesced, outName),
          [{ name := col, type := (exprTy arg).getD .double, nullable := true }])
      else none
    | .agg .collect arg | .agg .collectList arg =>
      if isFlinkSafeExpr arg then
        let col := s!"__arr_{idx}"
        some ([(.arrayAgg (rewriteToFlink arg), col)], (.col 0 0 col, outName),
          [{ name := col, type := .list ((exprTy arg).getD .text), nullable := true }])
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

/-- Parse a SQL `INTERVAL` string (e.g. `"10 second"`, `"5 minutes"`, `"1 hour"`, `"2 days"`)
into milliseconds for Flink event-time interval joins. -/
def parseIntervalMs (s : String) : Option Int :=
  let parts := (s.trim.splitOn " ").filter (· != "")
  match parts with
  | [numStr, unitStr] =>
    match numStr.toInt? with
    | some n =>
      let u := unitStr.toLower
      if u.startsWith "millisec" || u == "ms" then some n
      else if u.startsWith "sec" then some (n * 1000)
      else if u.startsWith "min" then some (n * 60000)
      else if u.startsWith "hour" then some (n * 3600000)
      else if u.startsWith "day" then some (n * 86400000)
      else none
    | none => none
  | _ => none

/-- Extract an integer or `INTERVAL` millisecond offset from an expression. -/
def asIntervalOffsetMs : Sql.Expr → Option Int
  | .lit (.int i) => some i
  | .fn "__pg_interval" [.lit (.string s)] => parseIntervalMs s
  | _ => none

/-- Match an event-time bound between `rPos.rTime` and `lPos.lTime`:
- `r.rt >= l.lt + k` or `l.lt + k <= r.rt` → lower bound `(true, delta)`
- `r.rt <= l.lt + k` or `l.lt + k >= r.rt` → upper bound `(false, delta)` -/
def matchIntervalBound (absPositions : List Nat) (lTime : String) (rPos : Nat) (rTime : String)
    (e : Sql.Expr) : Option (Bool × Int) :=
  let isLTime : Sql.Expr → Bool
    | .col 0 p c => absPositions.contains p && c == lTime
    | _ => false
  let isRTime : Sql.Expr → Bool
    | .col 0 p c => p == rPos && c == rTime
    | _ => false
  let lTimeOffset : Sql.Expr → Option Int
    | .arith .add a b => if isLTime a then asIntervalOffsetMs b else none
    | .arith .sub a b => if isLTime a then (asIntervalOffsetMs b).map (- ·) else none
    | x => if isLTime x then some 0 else none
  match e with
  | .cmp .ge a b =>
    if isRTime a then (lTimeOffset b).map (true, ·)
    else if isRTime b then (lTimeOffset a).map (false, ·)
    else none
  | .cmp .le a b =>
    if isRTime a then (lTimeOffset b).map (false, ·)
    else if isRTime b then (lTimeOffset a).map (true, ·)
    else none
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
  | .fn n args => .fn n (args.map stripRollupAgg)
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

private def partialAggCols0 : PartialAgg → List String
  | .countStar => []
  | .count e | .countDistinct e | .sum e | .min e | .max e | .arrayAgg e => colsAtPos 0 e
  | .jsonbObjAgg fs ob =>
    (fs.flatMap fun (_, e) => colsAtPos 0 e) ++ (ob.flatMap fun (e, _) => colsAtPos 0 e)
  | .rowArrayAgg _ fs ob =>
    (fs.flatMap fun (_, _, e) => colsAtPos 0 e) ++ (ob.flatMap fun (e, _) => colsAtPos 0 e)
  | .filtered inner pred => partialAggCols0 inner ++ colsAtPos 0 pred

/-- **Projection Pushdown (Column Pruning) inside `FlinkPlan`**:
Prunes unused output columns from `temporalJoin`, `temporalJoinView`, `intervalJoin`,
and `streamJoin` so unused columns are dropped *at* the join instead of carried through
Flink RocksDB state and network shuffles. Always preserves active time columns and PKs. -/
def pruneFlinkPlan (m : Mapping) (needed : List String) : FlinkPlan → FlinkPlan
  | .scan t => .scan t
  | .filter pred input =>
    let need' := dedupList (needed ++ colsAtPos 0 pred)
    .filter pred (pruneFlinkPlan m need' input)
  | .project items input =>
    let keptItems := items.filter fun (_, outName) => needed.isEmpty || needed.contains outName
    let finalItems := if keptItems.isEmpty then items else keptItems
    let childNeed := dedupList (finalItems.flatMap fun (e, _) => colsAtPos 0 e)
    .project finalItems (pruneFlinkPlan m childNeed input)
  | .temporalJoin isLeft probe bTbl rt pk bk ex po bo =>
    let poKept := po.filter fun (src, dst) =>
      needed.isEmpty || needed.contains dst || src == rt
    let boKept := bo.filter fun (_, dst) =>
      needed.isEmpty || needed.contains dst
    let pNeed := dedupList (rt :: poKept.map (·.1) ++ pk.flatMap (colsAtPos 0) ++ ex.flatMap (colsAtPos 0))
    .temporalJoin isLeft (pruneFlinkPlan m pNeed probe) bTbl rt pk bk ex poKept boKept
  | .temporalJoinView isLeft probe build rt pk bk ex po bo =>
    let poKept := po.filter fun (src, dst) =>
      needed.isEmpty || needed.contains dst || src == rt
    let boKept := bo.filter fun (_, dst) =>
      needed.isEmpty || needed.contains dst
    let pNeed := dedupList (rt :: poKept.map (·.1) ++ pk.flatMap (colsAtPos 0) ++ ex.flatMap (colsAtPos 0))
    .temporalJoinView isLeft (pruneFlinkPlan m pNeed probe) build rt pk bk ex poKept boKept
  | .intervalJoin isLeft left right lt rt lo hi lk rk ex loOut roOut =>
    let lKept := loOut.filter fun (src, dst) =>
      needed.isEmpty || needed.contains dst || src == lt
    let rKept := roOut.filter fun (src, dst) =>
      needed.isEmpty || needed.contains dst || src == rt
    let lNeed := dedupList (lt :: lKept.map (·.1) ++ lk.flatMap (colsAtPos 0) ++ ex.flatMap (colsAtPos 0))
    let rNeed := dedupList (rt :: rKept.map (·.1) ++ rk.flatMap (colsAtPos 0) ++ ex.flatMap (colsAtPos 1))
    .intervalJoin isLeft (pruneFlinkPlan m lNeed left) (pruneFlinkPlan m rNeed right) lt rt lo hi lk rk ex lKept rKept
  | .streamJoin isLeft left right onPreds loOut roOut =>
    -- Key columns stay: the output key (see `inferMeta`) is the left key, plus the right key
    -- when a left row can match several right rows.
    let keyOf (p : FlinkPlan) : List String := ((p.inferMeta m).toOption.map (·.primaryKey)).getD []
    let lKey := keyOf left
    let rKey := keyOf right
    let rightUnique := joinBindsKey onPreds 1 rKey
    let lKept0 := loOut.filter fun (src, dst) => needed.isEmpty || needed.contains dst || lKey.contains src
    let rKept := roOut.filter fun (src, dst) =>
      needed.isEmpty || needed.contains dst || (!rightUnique && rKey.contains src)
    let lKept := if lKept0.isEmpty && rKept.isEmpty then loOut.take 1 else lKept0
    let lNeed := dedupList (lKept.map (·.1) ++ onPreds.flatMap (colsAtPos 0))
    let rNeed := dedupList (rKept.map (·.1) ++ onPreds.flatMap (colsAtPos 1))
    .streamJoin isLeft (pruneFlinkPlan m lNeed left) (pruneFlinkPlan m rNeed right) onPreds lKept rKept
  | .tumbleAgg input rt sz gk ag =>
    let aggCols := ag.flatMap fun (a, _) => partialAggCols0 a
    let childNeed := dedupList (rt :: gk.flatMap (fun (e, _) => colsAtPos 0 e) ++ aggCols)
    .tumbleAgg (pruneFlinkPlan m childNeed input) rt sz gk ag
  | .windowAgg input rt sp gk ag =>
    let aggCols := ag.flatMap fun (a, _) => partialAggCols0 a
    let childNeed := dedupList (rt :: gk.flatMap (fun (e, _) => colsAtPos 0 e) ++ aggCols)
    .windowAgg (pruneFlinkPlan m childNeed input) rt sp gk ag
  | .upsertAgg input gk ag =>
    let aggCols := ag.flatMap fun (a, _) => partialAggCols0 a
    let childNeed := dedupList (gk.flatMap (fun (e, _) => colsAtPos 0 e) ++ aggCols)
    .upsertAgg (pruneFlinkPlan m childNeed input) gk ag
  | .dedup input pk rt kl => .dedup input pk rt kl
  | .topN input pk ob lim =>
    let childNeed :=
      if needed.isEmpty then []
      else dedupList ((needed.filter (· != "__rn")) ++ pk ++ ob.map (·.1))
    .topN (pruneFlinkPlan m childNeed input) pk ob lim

/-! ## Parameterized filter, EXISTS semi/anti-join, and DISTINCT helpers -/

/-- Match a residual equality filter `col = param` (or symmetric) on an absorbed column
where the other side references no level-0 columns (e.g. a bind parameter `$1`). -/
private def matchParamEq (absPositions : List Nat) (e : Sql.Expr) : Option (Nat × String × Sql.Expr) :=
  match e with
  | .cmp .eq (.col 0 p c) rhs =>
    if absPositions.contains p && (collectLevel0Cols rhs).isEmpty then some (p, c, rhs) else none
  | .cmp .eq lhs (.col 0 p c) =>
    if absPositions.contains p && (collectLevel0Cols lhs).isEmpty then some (p, c, lhs) else none
  | _ => none

/-- Parameterized filter on an absorbed column:
- `eq`: `col = param` (NULL rows never match; 1 group per call)
- `optEq`: `param IS NULL OR col = param` (NULL rows MUST be preserved when `param IS NULL`;
  multiple groups match when `param IS NULL`, so PG keeps the rollup `SUM`/`GROUP BY`)
- `timeBound`: `ts >= bound` / `ts > bound` (NULL rows never match; rolled up by hour bucket
  `FLOOR(ts TO HOUR)` in Flink `upsertAgg` or 1h `tumbleAgg` on append-only streams). -/
private inductive ParamFilterKind where
  | eq (pos : Nat) (col : String) (rhs : Sql.Expr)
  | optEq (pos : Nat) (col : String) (nullParam : Sql.Expr) (rhs : Sql.Expr)
  | timeBound (pos : Nat) (col : String) (op : CmpOp) (bound : Sql.Expr)

private def ParamFilterKind.colPair : ParamFilterKind → Nat × String
  | .eq p c _ | .optEq p c _ _ | .timeBound p c _ _ => (p, c)

private def ParamFilterKind.isOptional : ParamFilterKind → Bool
  | .optEq _ _ _ _ => true
  | _ => false

private def ParamFilterKind.isTimeBound : ParamFilterKind → Bool
  | .timeBound _ _ _ _ => true
  | _ => false

/-- Match `col = param`, optional `param IS NULL OR col = param`, or a timestamp lower-bound
`ts >= bound` / `ts > bound` (e.g. `shipped_at >= now() - interval '90 days'`). -/
private def matchParamFilter (isTimestampCol : Nat → String → Bool) (absPositions : List Nat)
    (e : Sql.Expr) : Option ParamFilterKind :=
  match matchParamEq absPositions e with
  | some (p, c, rhs) => some (.eq p c rhs)
  | none =>
    match e with
    | .or (.isNull pNull) other =>
      if (collectLevel0Cols pNull).isEmpty then
        (matchParamEq absPositions other).map fun (p, c, rhs) => .optEq p c pNull rhs
      else none
    | .or other (.isNull pNull) =>
      if (collectLevel0Cols pNull).isEmpty then
        (matchParamEq absPositions other).map fun (p, c, rhs) => .optEq p c pNull rhs
      else none
    | .cmp .ge (.col 0 p c) bound =>
      if absPositions.contains p && isTimestampCol p c && (collectLevel0Cols bound).isEmpty then
        some (.timeBound p c .ge bound)
      else none
    | .cmp .gt (.col 0 p c) bound =>
      if absPositions.contains p && isTimestampCol p c && (collectLevel0Cols bound).isEmpty then
        some (.timeBound p c .gt bound)
      else none
    | .cmp .le bound (.col 0 p c) =>
      if absPositions.contains p && isTimestampCol p c && (collectLevel0Cols bound).isEmpty then
        some (.timeBound p c .ge bound)
      else none
    | .cmp .lt bound (.col 0 p c) =>
      if absPositions.contains p && isTimestampCol p c && (collectLevel0Cols bound).isEmpty then
        some (.timeBound p c .gt bound)
      else none
    | .cmp .lt (.col 0 p c) bound =>
      if absPositions.contains p && isTimestampCol p c && (collectLevel0Cols bound).isEmpty then
        some (.timeBound p c .lt bound)
      else none
    | .cmp .le (.col 0 p c) bound =>
      if absPositions.contains p && isTimestampCol p c && (collectLevel0Cols bound).isEmpty then
        some (.timeBound p c .le bound)
      else none
    | .cmp .gt bound (.col 0 p c) =>
      if absPositions.contains p && isTimestampCol p c && (collectLevel0Cols bound).isEmpty then
        some (.timeBound p c .lt bound)
      else none
    | .cmp .ge bound (.col 0 p c) =>
      if absPositions.contains p && isTimestampCol p c && (collectLevel0Cols bound).isEmpty then
        some (.timeBound p c .le bound)
      else none
    | _ => none

/-- Check whether an expression inside a level-1 subquery references only `(lvl=1, pos=0)` columns
and uses only Flink-safe operators (no level-0 refs, no nested subqueries, no params). -/
private partial def isPureLevel1FlinkSafe : Sql.Expr → Bool
  | .col lvl pos _ => lvl == 1 && pos == 0
  | .lit _ => true
  | .cmp _ a b => isPureLevel1FlinkSafe a && isPureLevel1FlinkSafe b
  | .arith _ a b => isPureLevel1FlinkSafe a && isPureLevel1FlinkSafe b
  | .and a b => isPureLevel1FlinkSafe a && isPureLevel1FlinkSafe b
  | .or a b => isPureLevel1FlinkSafe a && isPureLevel1FlinkSafe b
  | .not a => isPureLevel1FlinkSafe a
  | .isNull a => isPureLevel1FlinkSafe a
  | .isNotNull a => isPureLevel1FlinkSafe a
  | .caseWhen arms d =>
    arms.all (fun (c, v) => isPureLevel1FlinkSafe c && isPureLevel1FlinkSafe v) && isPureLevel1FlinkSafe d
  | .abs a => isPureLevel1FlinkSafe a
  | .strPred _ a b => isPureLevel1FlinkSafe a && isPureLevel1FlinkSafe b
  | _ => false

/-- Shift `(lvl=1, pos=0, c)` to `(lvl=0, pos=0, c)` for a child Flink scan filter. -/
private partial def shiftLevel1To0 : Sql.Expr → Sql.Expr
  | .col 1 0 c => .col 0 0 c
  | .cmp op a b => .cmp op (shiftLevel1To0 a) (shiftLevel1To0 b)
  | .arith op a b => .arith op (shiftLevel1To0 a) (shiftLevel1To0 b)
  | .and a b => .and (shiftLevel1To0 a) (shiftLevel1To0 b)
  | .or a b => .or (shiftLevel1To0 a) (shiftLevel1To0 b)
  | .not a => .not (shiftLevel1To0 a)
  | .isNull a => .isNull (shiftLevel1To0 a)
  | .isNotNull a => .isNotNull (shiftLevel1To0 a)
  | .caseWhen arms d =>
    .caseWhen (arms.map fun (c, v) => (shiftLevel1To0 c, shiftLevel1To0 v)) (shiftLevel1To0 d)
  | .abs a => .abs (shiftLevel1To0 a)
  | .strPred op a b => .strPred op (shiftLevel1To0 a) (shiftLevel1To0 b)
  | e => e

/-- Try to extract a correlated `EXISTS` / `NOT EXISTS` subquery into:
`(isNot, childTable, corrPairs [(parentPos, parentCol, childCol)], pureChildPreds)`. -/
private def extractCorrelatedExists (m : Mapping) (absPositions : List Nat) (e : Sql.Expr) :
    Option (Bool × String × List (Nat × String × String) × List Sql.Expr) :=
  let (isNot, subQ?) :=
    match e with
    | .exists q => (false, some q)
    | .not (.exists q) => (true, some q)
    | _ => (false, none)
  match subQ? with
  | some (.mk _ _ [.item (.table cTable)] cFilters none [] 0 none) =>
    let cSm := tableStreamMeta m cTable
    if cSm.kind == .static || cSm.primaryKey.isEmpty then none
    else
      let flat := cFilters.flatMap splitConjuncts
      let rec classify (xs : List Sql.Expr) (corr : List (Nat × String × String)) (pureC : List Sql.Expr) :
          Option (List (Nat × String × String) × List Sql.Expr) :=
        match xs with
        | [] => some (corr.reverse, pureC.reverse)
        | x :: rest =>
          match x with
          | .cmp .eq (.col 0 p pc) (.col 1 0 cc) =>
            if absPositions.contains p then classify rest ((p, pc, cc) :: corr) pureC else none
          | .cmp .eq (.col 1 0 cc) (.col 0 p pc) =>
            if absPositions.contains p then classify rest ((p, pc, cc) :: corr) pureC else none
          | _ =>
            if isPureLevel1FlinkSafe x then classify rest corr (shiftLevel1To0 x :: pureC)
            else none
      match classify flat [] [] with
      | some (corr, pureC) =>
        if corr.isEmpty then none else some (isNot, cTable, corr, pureC)
      | none => none
  | _ => none

private partial def exprHasNoCols : Sql.Expr → Bool
  | .col _ _ _ => false
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => exprHasNoCols a && exprHasNoCols b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => exprHasNoCols a
  | .fn _ args | .array args => args.all exprHasNoCols
  | _ => false

/-- Try to extract a parameterized correlated `EXISTS` / `NOT EXISTS` subquery over a
keyed child table:
- `EXISTS (SELECT _ FROM child WHERE parent.pk = child.fk AND child.val = paramExpr)`
- `NOT EXISTS (SELECT _ FROM child WHERE parent.pk = child.fk AND (child.val = paramExpr OR paramExpr IS NULL))`
  (3VL `NOT IN` lowering).
Returns `(isNot, hasNullGuard, parentPos, parentCol, childTable, childFk, childVal, paramExpr)`. -/
private def extractParamChildExists (m : Mapping) (absPositions : List Nat) (e : Sql.Expr) :
    Option (Bool × Bool × Nat × String × String × String × String × Sql.Expr) :=
  let (isNot, subQ?) :=
    match e with
    | .exists q => (false, some q)
    | .not (.exists q) => (true, some q)
    | _ => (false, none)
  match subQ? with
  | some (.mk _ _ [.item (.table cTable)] cFilters none [] 0 none) =>
    let cSm := tableStreamMeta m cTable
    if cSm.kind == .static || cSm.primaryKey.isEmpty then none
    else
      let flat := cFilters.flatMap splitConjuncts
      match flat with
      | [c1, c2] =>
        let matchCorr : Sql.Expr → Option (Nat × String × String)
          | .cmp .eq (.col 0 p pc) (.col 1 0 cc) => if absPositions.contains p then some (p, pc, cc) else none
          | .cmp .eq (.col 1 0 cc) (.col 0 p pc) => if absPositions.contains p then some (p, pc, cc) else none
          | _ => none
        let matchValEq : Sql.Expr → Option (String × Sql.Expr)
          | .cmp .eq (.col 1 0 vc) pe => if exprHasNoCols pe then some (vc, pe) else none
          | .cmp .eq pe (.col 1 0 vc) => if exprHasNoCols pe then some (vc, pe) else none
          | _ => none
        let matchVal (ex : Sql.Expr) : Option (Bool × String × Sql.Expr) :=
          match matchValEq ex with
          | some (vc, pe) => some (false, vc, pe)
          | none =>
            match ex with
            | .or a (.isNull p2) =>
              match matchValEq a with
              | some (vc, pe) => if exprBeq pe p2 then some (true, vc, pe) else none
              | none => none
            | .or (.isNull p2) a =>
              match matchValEq a with
              | some (vc, pe) => if exprBeq pe p2 then some (true, vc, pe) else none
              | none => none
            | _ => none
        match matchCorr c1, matchVal c2 with
        | some (p, pc, fk), some (ng, vc, pe) =>
          if fk != vc && (!ng || isNot) then some (isNot, ng, p, pc, cTable, fk, vc, pe) else none
        | _, _ =>
          match matchCorr c2, matchVal c1 with
          | some (p, pc, fk), some (ng, vc, pe) =>
            if fk != vc && (!ng || isNot) then some (isNot, ng, p, pc, cTable, fk, vc, pe) else none
          | _, _ => none
      | _ => none
  | _ => none

/-- Collect all unique `(parentPos, parentCol, childTable, childFk, childVal)` keys for
parameterized child `EXISTS`/`NOT EXISTS` predicates anywhere inside `e` (including `AND`/`OR`). -/
private partial def collectParamChildKeys (m : Mapping) (absPositions : List Nat) (e : Sql.Expr) :
    List (Nat × String × String × String × String) :=
  match extractParamChildExists m absPositions e with
  | some (_, _, p, pc, ct, fk, vc, _) => [(p, pc, ct, fk, vc)]
  | none =>
    match e with
    | .and a b | .or a b => collectParamChildKeys m absPositions a ++ collectParamChildKeys m absPositions b
    | .not a => collectParamChildKeys m absPositions a
    | _ => []

/-- Rewrite parameterized child `EXISTS` / `NOT EXISTS` (including 3VL `NOT IN` with
`OR ($p IS NULL)`) inside `e` into PostgreSQL array-membership checks reading the
Flink-materialized `ARRAY_AGG` column at `(0, drivePos, arrCol)`. -/
private partial def rewriteParamChildExists (m : Mapping) (absPositions : List Nat) (drivePos : Nat)
    (arrMap : List ((Nat × String × String × String × String) × String)) (e : Sql.Expr) : Sql.Expr :=
  match extractParamChildExists m absPositions e with
  | some (isNot, hasNullGuard, p, pc, ct, fk, vc, pe) =>
    match arrMap.find? (fun (k, _) => k == (p, pc, ct, fk, vc)) with
    | some (_, arrCol) =>
      let elemTy := match (lookupColSchema m ct vc).1 with
        | .int64 => "bigint"
        | .double => "double precision"
        | .boolean => "boolean"
        | .timestamp => "timestamp"
        | .date => "date"
        | _ => "text"
      let arrContains := .fn "__pg_arr_contains" [.col 0 drivePos arrCol, pe, .lit (.string elemTy)]
      if !isNot then
        arrContains
      else if !hasNullGuard then
        .not (.fn "coalesce" [arrContains, .lit (.bool false)])
      else
        -- 3VL-exact `NOT IN`: false if `pe` is in `arr` OR (`pe IS NULL` AND `arr` is non-empty)
        .not (.or
          (.fn "coalesce" [arrContains, .lit (.bool false)])
          (.and (.isNull pe) (.cmp .gt (.fn "coalesce" [.fn "cardinality" [.col 0 drivePos arrCol], .lit (.int 0)]) (.lit (.int 0)))))
    | none => e
  | none =>
    match e with
    | .and a b => .and (rewriteParamChildExists m absPositions drivePos arrMap a)
                       (rewriteParamChildExists m absPositions drivePos arrMap b)
    | .or a b => .or (rewriteParamChildExists m absPositions drivePos arrMap a)
                     (rewriteParamChildExists m absPositions drivePos arrMap b)
    | .not a => .not (rewriteParamChildExists m absPositions drivePos arrMap a)
    | other => other

/-- Flatten a derived `SELECT [DISTINCT] ... FROM t1, t2 ...` subquery inside an outer
`SELECT DISTINCT` query (`stream.derived-distinct-flatten`, proved exact by
`distinct_flatMap_distinct_mem`). Enables absorbing BSBM Q5's nested feature self-join. -/
private partial def flattenDerivedDistinctSelect : Sql.Select → Sql.Select
  | q@(.mk true _ _ _ _ _ _ _) =>
    -- Find the first `.item (.derived sub)` whose `sub` has no groupBy/orderBy/limit/offset
    -- and whose `subItems` are all bare `.col 0 p c` references.
    let rec shiftLvl0 (delta : Nat) : Sql.Expr → Sql.Expr
      | .col 0 p c => .col 0 (p + delta) c
      | .col l p c => .col l p c
      | .lit v => .lit v
      | .cmp op a b => .cmp op (shiftLvl0 delta a) (shiftLvl0 delta b)
      | .arith op a b => .arith op (shiftLvl0 delta a) (shiftLvl0 delta b)
      | .and a b => .and (shiftLvl0 delta a) (shiftLvl0 delta b)
      | .or a b => .or (shiftLvl0 delta a) (shiftLvl0 delta b)
      | .not a => .not (shiftLvl0 delta a)
      | .isNull a => .isNull (shiftLvl0 delta a)
      | .isNotNull a => .isNotNull (shiftLvl0 delta a)
      | .caseWhen arms d => .caseWhen (arms.map fun (c, v) => (shiftLvl0 delta c, shiftLvl0 delta v)) (shiftLvl0 delta d)
      | .size a => .size (shiftLvl0 delta a)
      | .abs a => .abs (shiftLvl0 delta a)
      | .strPred op a b => .strPred op (shiftLvl0 delta a) (shiftLvl0 delta b)
      | .fn n args => .fn n (args.map (shiftLvl0 delta))
      | .array args => .array (args.map (shiftLvl0 delta))
      | e => e
    let rec step (fuel : Nat) (cur : Sql.Select) : Sql.Select :=
      match fuel, cur with
      | 0, s => s
      | fuel' + 1, .mk true its fs flt gb ob off lim =>
        -- First recursively flatten any nested derived subqueries inside `.item (.derived ...)`
        let fsInner := fs.map fun f =>
          match f with
          | .item (.derived (.mk d sIts sFs sFlt none [] 0 none)) =>
            if d then .item (.derived (step fuel' (.mk true sIts sFs sFlt none [] 0 none)))
            else .item (.derived (step fuel' (.mk true sIts sFs sFlt none [] 0 none)))
          | other => other
        let idxOpt := (fsInner.zip (List.range fsInner.length)).findSome? fun (f, idx) =>
          match f with
          | .item (.derived (.mk _ sIts sFs sFlt none [] 0 none)) =>
            if !sFs.isEmpty && sFs.all (fun sf => match sf with | .item (.table _) => true | _ => false) &&
               sIts.all (fun (e, _) => match e with | .col 0 _ _ => true | _ => false) then
              some (idx, sIts, sFs, sFlt)
            else none
          | _ => none
        match idxOpt with
        | none => .mk true its fsInner flt gb ob off lim
        | some (dIdx, sIts, sFs, sFlt) =>
          let k := sFs.length
          let newFs := fsInner.take dIdx ++ sFs ++ fsInner.drop (dIdx + 1)
          let remapPos (p : Nat) (c : String) : Sql.Expr :=
            if p < dIdx then .col 0 p c
            else if p == dIdx then
              match sIts.find? (·.2 == c) with
              | some (.col 0 sp sc, _) => .col 0 (dIdx + sp) sc
              | _ => .col 0 p c
            else .col 0 (p + k - 1) c
          let remapExpr (e : Sql.Expr) : Sql.Expr := rewriteLevel0Expr remapPos e
          let newIts := its.map fun (e, n) => (remapExpr e, n)
          let newFlt := flt.map remapExpr ++ sFlt.map (shiftLvl0 dIdx)
          let newGb := gb.map fun gs => gs.map remapExpr
          step fuel' (.mk true newIts newFs newFlt newGb ob off lim)
      | _, s => s
    step 4 q
  | q => q

/-- From `drivePos`, the FROM entries reachable by event-time temporal joins on their build
table's complete PRIMARY KEY, in an order where each key reads only earlier entries. -/
def temporalDecorationOrder (m : Mapping) (conjuncts : List Sql.Expr)
    (indexed : List (Nat × Sql.From)) (drivePos : Nat) : List (Nat × Sql.From) :=
  let keyed (abs : List Nat) (entry : Nat × Sql.From) : Bool :=
    match entry with
    | (pos, .item (.table b)) =>
      isVersionedTable m b &&
        (extractTemporalJoinKeys abs pos (tableStreamMeta m b).primaryKey conjuncts).isSome
    | (pos, .leftJoin [.table b] on) =>
      isVersionedTable m b &&
        (extractTemporalJoinKeys abs pos (tableStreamMeta m b).primaryKey (splitConjuncts on)).isSome
    | _ => false
  let rec go (fuel : Nat) (abs : List Nat) (rest acc : List (Nat × Sql.From)) : List (Nat × Sql.From) :=
    match fuel with
    | 0 => acc.reverse
    | fuel + 1 =>
      match rest.find? (keyed abs) with
      | some e => go fuel (abs ++ [e.1]) (rest.filter (·.1 != e.1)) (e :: acc)
      | none => acc.reverse
  go indexed.length [drivePos] (indexed.filter (·.1 != drivePos)) []

/-! ## Main splitter -/

mutual
/-- True when an expression contains no column references, aggregates, or subqueries,
so its value is independent of the enclosing evaluation stack and group. -/
def isConstExpr : Sql.Expr → Bool
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    isConstExpr a && isConstExpr b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => isConstExpr a
  | .caseWhen arms d => isConstArms arms && isConstExpr d
  | .fn _ xs => isConstExprs xs
  | .array xs => isConstExprs xs
  | .col _ _ _ | .countStar | .agg _ _ | .exists _ | .sub _ => false

def isConstExprs : List Sql.Expr → Bool
  | [] => true
  | e :: es => isConstExpr e && isConstExprs es

def isConstArms : List (Sql.Expr × Sql.Expr) → Bool
  | [] => true
  | (c, v) :: rest => isConstExpr c && isConstExpr v && isConstArms rest
end

/-- Pull `col = ANY($param)` predicates out of plain, `DISTINCT`, or key-grouped derived subqueries
into the enclosing `WHERE` when the column is projected unchanged (and in `GROUP BY` when grouped).
This lets Flink materialize the derived subquery or its join without trapping a bind-parameter
array filter inside the inner CTE/subquery (e.g. `ListStationVersions`, `MfgOrderProgressBatch`). -/
def pullBatchAnyFromDerived (q : Sql.Select) : Sql.Select :=
  match q with
  | .mk distinct items froms filter groupBy orderBy offset limit =>
    let indexed := indexFroms froms
    let (newFromsRev, pulledRev) := indexed.foldl (fun (accF, accP) (pos, f) =>
      match f with
      | .item (.derived (.mk idist iItems iFroms iFilters iGrp [] 0 none)) =>
        let flatIF := iFilters.flatMap splitConjuncts
        let (pulledHere, keptHere) := flatIF.foldl (fun (pAcc, kAcc) cond =>
          match cond with
          | .fn "__pg_quant" [.col 0 ip ic, paramE, .lit (.string "= ANY")] =>
            let outName? := (iItems.find? fun (ie, oname) =>
              exprBeq ie (.col 0 ip ic) &&
              match iItems.find? (fun p => p.2 == oname) with
              | some (ie', _) => exprBeq ie' (.col 0 ip ic)
              | none => false).map Prod.snd
            let grpOk := match iGrp with
              | none => true
              | some gks => gks.any fun gk => exprBeq gk (.col 0 ip ic)
            match outName? with
            | some oname =>
              if grpOk && isConstExpr paramE then
                (pAcc ++ [.fn "__pg_quant" [.col 0 pos oname, paramE, .lit (.string "= ANY")]], kAcc)
              else (pAcc, kAcc ++ [cond])
            | none => (pAcc, kAcc ++ [cond])
          | _ => (pAcc, kAcc ++ [cond])) ([], [])
        if pulledHere.isEmpty then (f :: accF, accP)
        else
          let inner' := Sql.Select.mk idist iItems iFroms keptHere iGrp [] 0 none
          (.item (.derived inner') :: accF, accP ++ pulledHere)
      | _ => (f :: accF, accP)) ([], [])
    if pulledRev.isEmpty then q
    else .mk distinct items newFromsRev.reverse (filter ++ pulledRev) groupBy orderBy offset limit
  | _ => q

private partial def isGuaranteedNonNullExpr (m : Mapping) (absorbedTbls : List (Nat × String)) : Sql.Expr → Bool
  | .lit v => v != .null
  | .col 0 p c =>
    match absorbedTbls.find? (fun (q : Nat × String) => q.1 == p) with
    | some (_, tblName) => !(lookupColSchema m tblName c).2
    | none => false
  | .fn "coalesce" args => args.any (isGuaranteedNonNullExpr m absorbedTbls)
  | .fn "__pg_cast" [inner, _] => isGuaranteedNonNullExpr m absorbedTbls inner
  | .fn "lower" [a] | .fn "upper" [a] | .fn "trim" [a] | .fn "btrim" [a] => isGuaranteedNonNullExpr m absorbedTbls a
  | .fn "date_trunc" [_, a] => isGuaranteedNonNullExpr m absorbedTbls a
  | .caseWhen arms defE =>
    arms.all (fun (_, t) => isGuaranteedNonNullExpr m absorbedTbls t) && isGuaranteedNonNullExpr m absorbedTbls defE
  | _ => false

/-- Core splitter (structurally recursive on `q`). -/
private def splitSelectCore (cfg : SplitConfig) (m : Mapping) (q : Sql.Select) (stats : Statistics := {}) : SplitPlan :=
  match q with
  | .unionAll _ _ _ => { flink := none, postgres := q }
  | .mk distinct items froms filter groupBy orderBy offset limit =>
    let indexed := indexFroms froms
    -- 1. Find the first appendStream table with a watermark as the driving stream.
    --    If none exists and `cfg.allowMutableDrive` is enabled, fall back to a mutable
    --    `versionedTable` (or unwatermarked `appendStream`) with a non-empty PRIMARY KEY.
    let distinctOnKeys : List Sql.Expr := filter.flatMap fun e =>
      match e with
      | .fn "__pg_distinct_on" ks => ks
      | _ => []
    let cleanFilter := filter.filter fun e =>
      match e with
      | .fn "__pg_distinct_on" _ => false
      | _ => true
    let flatConjuncts0 := cleanFilter.flatMap splitConjuncts
    -- The drive is an event table: the one that the most other tables decorate through
    -- event-time temporal joins (first in FROM order on ties).
    let eventDrive : Option (Nat × String × StreamMeta × Bool) :=
      (indexed.filterMap fun (pos, f) =>
        match f with
        | .item (.table t) =>
          let sm := tableStreamMeta m t
          if sm.isEventTable then
            some ((temporalDecorationOrder m flatConjuncts0 indexed pos).length, pos, t, sm)
          else none
        | _ => none).foldl (fun best c =>
          match best with
          | some b => if c.1 > b.1 then some c else some b
          | none => some c) none |>.map fun (_, pos, t, sm) => (pos, t, sm, false)
    let driveOpt : Option (Nat × String × StreamMeta × Bool) :=
      match eventDrive.orElse fun _ => indexed.findSome? (fun (pos, f) =>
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
        let innerSp := splitSelectCore cfg m innerQ stats
        match innerSp.flink with
        | some f =>
          { flink := some f
            postgres := .mk distinct items [.item (.derived innerSp.postgres)] filter groupBy orderBy offset limit }
        | none => { flink := none, postgres := q }
      | _ => { flink := none, postgres := q }
    | some (drivePos, driveTable, driveSm, driveIsMutable) =>
      let driveWm := driveSm.watermark.getD { column := "" }
      let hasDriveWm := driveSm.watermark.isSome && !driveIsMutable
      -- An event table with deletes drives a changelog (deletes retract at the row's own time).
      let driveAppendOnly := driveSm.kind == .appendStream
      let flatConjuncts := cleanFilter.flatMap splitConjuncts
      -- Every (pos, col) this query touches at its own level (including correlated references).
      let queryRefs : List (Nat × String) := refsAtDepthSelect 0 q
      -- A temporal join against `bTable` at `bPos` is exactly the current-state join when
      -- nothing it reads can change after insert and its rows are never deleted.
      let temporalExact (bPos : Nat) (bTable : String) : Bool :=
        if !cfg.exactTemporalJoins then true
        else
          let bSm := tableStreamMeta m bTable
          let used := (queryRefs.filter (·.1 == bPos)).map (·.2) ++ bSm.primaryKey ++
            (bSm.watermark.map (·.column)).toList
          !bSm.hardDeletes && used.all bSm.isImmutableCol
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
      let initState : FlinkPlan × List (Nat × String) × List String × List Sql.Expr × List (Nat × Sql.From) × Bool × Nat :=
        (planAfterDrive, [(drivePos, driveTable)], driveCols, remAfterDrive, [], false, 0)
      let canAddStreamJoin (sjCount : Nat) : Bool :=
        cfg.maxStreamJoinDepth == 0 || sjCount < cfg.maxStreamJoinDepth
      let fitsJoinBudget := FlinkPlan.withinRegularJoinBudget m cfg.maxRegularJoinStateRows
      -- A regular join keeps both sides in state: neither may carry an event table's rows
      -- without a declared retention (that state would grow with all history).
      let sidesOk (l r : FlinkPlan) : Bool := (joinSideTtl m l).isSome && (joinSideTtl m r).isSome
      -- Absorption order: the drive, then every table it reaches by event-time temporal joins
      -- (transitively: event -> state -> state), then inner table joins ordered by ascending
      -- `stats`-estimated post-filter size (selective / 1:1 joins first, expanding 1:N last),
      -- then remaining items (LEFT JOINs, derived, etc.) in FROM order.
      let innerJoinCost (p : Nat) (tName : String) : Float :=
        let baseR := (stats.tableRows? m tName).getD 10000.0
        let tblPreds := flatConjuncts.filter fun e => isFlinkSafeExpr e && exprOnlyUses (· == p) e
        let sel := stats.filterSelectivity tName (tblPreds.map (rewriteLevel0Expr fun _ c => .col 0 0 c))
        let fanout : Float :=
          flatConjuncts.foldl (fun best e =>
            match e with
            | .cmp .eq (.col 0 p1 c1) (.col 0 p2 c2) =>
              if p1 == p then
                match stats.colMultiplicity? m tName c1 with
                | some (avg, _) => min best avg
                | none => best
              else if p2 == p then
                match stats.colMultiplicity? m tName c2 with
                | some (avg, _) => min best avg
                | none => best
              else best
            | _ => best) 100.0
        baseR * sel * fanout
      let sortByCost (xs : List (Nat × Sql.From)) : List (Nat × Sql.From) :=
        if stats.tables.isEmpty then xs
        else
          let (inners, others) := xs.partition fun (_, f) => match f with | .item (.table _) => true | _ => false
          let sortedInners := inners.mergeSort fun a b =>
            let ca := match a with | (p, .item (.table t)) => innerJoinCost p t | _ => 1e18
            let cb := match b with | (p, .item (.table t)) => innerJoinCost p t | _ => 1e18
            ca <= cb
          sortedInners ++ others
      -- Equi-join-first greedy ordering (`stream.equi-join-first-order`):
      -- Always absorb an inner table connected via an equi-join predicate (`=`) to an
      -- already-absorbed table (preferring smallest `estimatedRows`) before non-equi joins
      -- (`<>`, `<`, `>`), preventing Cartesian `product × product` blowups in BSBM Q5!
      let hasEquiEdge (absPos : List Nat) (candPos : Nat) : Bool :=
        flatConjuncts.any fun e =>
          match e with
          | .cmp .eq (.col 0 p1 _) (.col 0 p2 _) =>
            (p1 == candPos && absPos.contains p2) || (p2 == candPos && absPos.contains p1)
          | _ => false
      let estRowsOf (f : Sql.From) : Nat :=
        match f with
        | .item (.table t) => ((tableStreamMeta m t).estimatedRows).getD 1000000
        | _ => 10000000
      let rec equiOrder (absPos : List Nat) (rem : List (Nat × Sql.From)) (fuel : Nat) : List (Nat × Sql.From) :=
        match fuel, rem with
        | 0, xs => xs
        | _, [] => []
        | fuel' + 1, xs =>
          let (inners, others) := xs.partition fun (_, f) => match f with | .item (.table _) => true | _ => false
          let connected := inners.filter fun (p, _) => hasEquiEdge absPos p
          match connected with
          | [] => xs
          | _ =>
            let sortedConn := connected.mergeSort fun a b => estRowsOf a.2 <= estRowsOf b.2
            match sortedConn.head? with
            | none => xs
            | some best =>
              let rest := xs.filter fun x => x.1 != best.1
              best :: equiOrder (best.1 :: absPos) rest fuel'
      let ordered : List (Nat × Sql.From) :=
        if hasDriveWm && !cfg.exactCurrentState then
          let deco := temporalDecorationOrder m flatConjuncts indexed drivePos
          let decoPos := deco.map (·.1)
          let rest := indexed.filter fun (p, _) => p != drivePos && !decoPos.contains p
          let restOrd := equiOrder (drivePos :: decoPos) (sortByCost rest) rest.length
          indexed.filter (·.1 == drivePos) ++ deco ++ restOrd
        else
          let rest := indexed.filter (·.1 != drivePos)
          let restOrd := equiOrder [drivePos] (sortByCost rest) rest.length
          indexed.filter (·.1 == drivePos) ++ restOrd
      -- Guard against M:N Cartesian stream-join blowups when stats show high fan-out on both sides.
      let isManyToManyBlowup (absTbls : List (Nat × String)) (bPos : Nat) (bTable : String)
          (onPreds : List Sql.Expr) : Bool :=
        !stats.tables.isEmpty &&
        onPreds.any fun e =>
          match e with
          | .cmp .eq (.col 0 p1 c1) (.col 0 p2 c2) =>
            let pair? :=
              if p1 == bPos then (absTbls.find? (·.1 == p2)).map fun (_, lt) => (lt, c2, c1)
              else if p2 == bPos then (absTbls.find? (·.1 == p1)).map fun (_, lt) => (lt, c1, c2)
              else none
            match pair? with
            | some (lt, lc, rc) =>
              match stats.joinCardinality? m lt bTable lc rc with
              | some (_, lFan, rFan) => lFan > 20.0 && rFan > 20.0
              | none => false
            | none => false
          | _ => false
      let (planAfterJoins, absorbedTbls, curColsAfterJoins, remFilters, remFromsRev, usedStreamJoin, sjCountAfterJoins) :=
        ordered.foldl (fun (st : FlinkPlan × List (Nat × String) × List String × List Sql.Expr × List (Nat × Sql.From) × Bool × Nat) (entry : Nat × Sql.From) =>
          let (curPlan, absTbls, curCols, curRem, keptFroms, usedSJ, sjCount) := st
          let (pos, f) := entry
          if pos == drivePos then st
          else
            let absPositions := absTbls.map (·.1)
            match f with
            | .item (.table bTable) =>
              let bSm := tableStreamMeta m bTable
              let keep := (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ, sjCount)
              let bCols := (findTable m bTable).map (fun t => t.columns.map (·.name)) |>.getD []
              let probeOut := curCols.map fun c => (c, c)
              let buildOut := bCols.map fun c => (c, matColName drivePos pos c)
              let curCols' := curCols ++ buildOut.map (·.2)
              -- Regular join: both sides kept in state, so only when neither side carries an
              -- event table's rows without a declared retention.
              let regular : FlinkPlan × List (Nat × String) × List String × List Sql.Expr × List (Nat × Sql.From) × Bool × Nat :=
                if bSm.kind != .static && !bSm.primaryKey.isEmpty && canAddStreamJoin sjCount &&
                    sidesOk curPlan (.scan bTable) then
                  let (onPreds, remAfterOn) := curRem.partition fun e =>
                    isFlinkSafeExpr e && exprOnlyUses (fun p => p == pos || absPositions.contains p) e
                  if !onPreds.isEmpty && !isManyToManyBlowup absTbls pos bTable onPreds then
                    let onRewritten := onPreds.map (rewriteLevel0Expr fun p c =>
                      if p == pos then .col 0 1 c else .col 0 0 (matColName drivePos p c))
                    let joined := FlinkPlan.streamJoin false curPlan (.scan bTable) onRewritten probeOut buildOut
                    if fitsJoinBudget joined then
                      (joined, absTbls ++ [(pos, bTable)], curCols', remAfterOn, keptFroms, true, sjCount + 1)
                    else keep
                  else keep
                else keep
              -- Event decorated with state: event-time temporal join on the state's PRIMARY KEY.
              let temporal? : Option (List Sql.Expr × List Sql.Expr) :=
                if hasDriveWm && !cfg.exactCurrentState && !usedSJ && isVersionedTable m bTable &&
                    temporalExact pos bTable then
                  extractTemporalJoinKeys absPositions pos bSm.primaryKey curRem
                else none
              match temporal? with
              | some (probeKeyExprs, remAfterKeys) =>
                let joined := FlinkPlan.temporalJoin false curPlan bTable driveWm.column
                  (probeKeyExprs.map rewriteAbsorbed) bSm.primaryKey [] probeOut buildOut
                let absTbls' := absTbls ++ [(pos, bTable)]
                let absPos' := absTbls'.map (·.1)
                let (pushNow, remAfterPush) := remAfterKeys.partition fun e =>
                  isFlinkSafeExpr e && exprOnlyUses absPos'.contains e
                let joined' := pushNow.foldl (fun acc p => .filter (rewriteAbsorbed p) acc) joined
                (joined', absTbls', curCols', remAfterPush, keptFroms, usedSJ, sjCount)
              | none =>
              if hasDriveWm && driveAppendOnly && !usedSJ && isAppendStream m bTable &&
                  bSm.watermark.isSome && cfg.allowStreamToStreamJoin then
                -- Event x event: a bounded `intervalJoin` when the query bounds the two times.
                let bWm := bSm.watermark.getD { column := "" }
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
                    (joined', absTbls', curCols', remAfterPush, keptFroms, usedSJ, sjCount)
                  else regular
                | none => regular
              else regular
            | .item (.derived (.mk true _ [.item (.table bTable)] [] none [] 0 none)) =>
              -- `SELECT DISTINCT ... FROM <appendStream>` → promote to Flink Deduplicated Versioned View
              -- and join via `FOR SYSTEM_TIME AS OF` (`temporalJoinView`)!
              if hasDriveWm && !usedSJ && temporalExact pos bTable then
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
                    (joined', absTbls', curCols', remAfterPush, keptFroms, usedSJ, sjCount)
                  | none => (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ, sjCount)
                | none => (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ, sjCount)
              else
                (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ, sjCount)
            | .leftJoin [.table bTable] onExpr =>
              let bSm := tableStreamMeta m bTable
              let keep := (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ, sjCount)
              -- Strip `ON` conjuncts already enforced by outer `WHERE` (`curRem`) that only
              -- reference already-absorbed left-side tables (`evalLeftJoin_redundant_outer_where_eq`).
              let onConjs := (splitConjuncts onExpr).filter fun c =>
                !(exprOnlyUses absPositions.contains c && curRem.any (exprBeq c ·))
              let bCols := (findTable m bTable).map (fun t => t.columns.map (·.name)) |>.getD []
              let probeOut := curCols.map fun c => (c, c)
              let buildOut := bCols.map fun c => (c, matColName drivePos pos c)
              let curCols' := curCols ++ buildOut.map (·.2)
              let onSafe (e : Sql.Expr) : Bool :=
                isFlinkSafeExpr e && exprOnlyUses (fun p => p == pos || absPositions.contains p) e
              let regular : FlinkPlan × List (Nat × String) × List String × List Sql.Expr × List (Nat × Sql.From) × Bool × Nat :=
                if bSm.kind != .static && !bSm.primaryKey.isEmpty && canAddStreamJoin sjCount &&
                    sidesOk curPlan (.scan bTable) && !onConjs.isEmpty && onConjs.all onSafe then
                  let onRewritten := onConjs.map (rewriteLevel0Expr fun p c =>
                    if p == pos then .col 0 1 c else .col 0 0 (matColName drivePos p c))
                  let joined := FlinkPlan.streamJoin true curPlan (.scan bTable) onRewritten probeOut buildOut
                  if fitsJoinBudget joined then
                    (joined, absTbls ++ [(pos, bTable)], curCols', curRem, keptFroms, true, sjCount + 1)
                  else keep
                else keep
              let temporal? : Option (List Sql.Expr × List Sql.Expr) :=
                if hasDriveWm && !cfg.exactCurrentState && !usedSJ && isVersionedTable m bTable &&
                    temporalExact pos bTable then
                  (extractTemporalJoinKeys absPositions pos bSm.primaryKey onConjs).filter
                    fun (_, extraOn) => extraOn.all onSafe
                else none
              match temporal? with
              | some (probeKeyExprs, extraOn) =>
                let extraRewritten := extraOn.map (rewriteLevel0Expr fun p c =>
                  if p == pos then .col 0 1 c else .col 0 0 (matColName drivePos p c))
                let joined := FlinkPlan.temporalJoin true curPlan bTable driveWm.column
                  (probeKeyExprs.map rewriteAbsorbed) bSm.primaryKey extraRewritten probeOut buildOut
                (joined, absTbls ++ [(pos, bTable)], curCols', curRem, keptFroms, usedSJ, sjCount)
              | none => regular
            | .leftJoin [.derived (.mk false [(.col 0 0 fkCol, fkAlias), (.countStar, cntAlias)] [.item (.table bTable)] [] (some [.col 0 0 gkCol]) [] 0 none)] onExpr =>
              -- Absorb `LEFT JOIN (SELECT fk, COUNT(*) FROM child GROUP BY fk)` directly into Flink
              -- as `streamJoin true curPlan (upsertAgg (scan child) ...)`!
              let bSm := tableStreamMeta m bTable
              if fkCol == gkCol && bSm.kind != .static && !bSm.primaryKey.isEmpty &&
                 (cfg.allowMutableDrive || cfg.allowUpsertAgg) && (joinSideTtl m curPlan).isSome &&
                 canAddStreamJoin sjCount then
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
                  if fitsJoinBudget joined then
                    (joined, absTbls', curCols', curRem, keptFroms, true, sjCount + 1)
                  else
                    (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ, sjCount)
                else
                  (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ, sjCount)
              else
                (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ, sjCount)
            | _ => (curPlan, absTbls, curCols, curRem, entry :: keptFroms, usedSJ, sjCount)
        ) initState
      -- Joins left to PostgreSQL keep their original FROM order.
      let remFroms := remFromsRev.reverse.mergeSort (fun a b => a.1 ≤ b.1)
      let absPositions := absorbedTbls.map (·.1)
      -- 3b. Absorb correlated `EXISTS` / `NOT EXISTS` into Flink streaming semi-join / anti-join!
      --     `EXISTS` → INNER `streamJoin` against `upsertAgg(child, childKeys)` (1 row/key → exact multiplicity).
      --     `NOT EXISTS` → LEFT `streamJoin` against `upsertAgg(child, childKeys)` + `WHERE __anti_i IS NULL`.
      let (planAfterExists, remFilters, usedStreamJoin, _) :=
        if cfg.allowMutableDrive || cfg.allowUpsertAgg then
          (remFilters.zip (List.range remFilters.length)).foldl
            (fun (acc : FlinkPlan × List Sql.Expr × Bool × Nat) (entry : Sql.Expr × Nat) =>
              let (curP, keptF, usedSJ, sjCount) := acc
              let (e, idx) := entry
              match (if canAddStreamJoin sjCount && ((joinSideTtl m curP).isSome || cfg.allowStreamToStreamJoin) then
                       extractCorrelatedExists m absPositions e
                     else none) with
              | some (isNot, cTable, corrPairs, pureChildPreds) =>
                let childKeys := dedupList (corrPairs.map fun (_, _, cc) => cc)
                let baseChild := pureChildPreds.foldl (fun p cp => .filter cp p) (.scan cTable)
                let nonNullChild := childKeys.foldl (fun p ck => .filter (.isNotNull (.col 0 0 ck)) p) baseChild
                let childDedup := FlinkPlan.upsertAgg nonNullChild
                  (childKeys.map fun ck => (.col 0 0 ck, ck))
                  [(.countStar, "__ex_cnt")]
                let onPreds := corrPairs.map fun (p, pc, cc) =>
                  Sql.Expr.cmp .eq (.col 0 0 (matColName drivePos p pc)) (.col 0 1 cc)
                let probeOut := curColsAfterJoins.map fun c => (c, c)
                if !isNot then
                  -- Streaming semi-join (rightOut = [] preserves left PK & row multiplicity!)
                  let sj := FlinkPlan.streamJoin false curP childDedup onPreds probeOut []
                  if fitsJoinBudget sj then (sj, keptF, true, sjCount + 1)
                  else (curP, keptF ++ [e], usedSJ, sjCount)
                else
                  -- Streaming anti-join (LEFT JOIN + IS NULL on non-null build key)
                  match childKeys.head? with
                  | some firstCk =>
                    let antiCol := s!"__anti_{idx}"
                    let lj := FlinkPlan.streamJoin true curP childDedup onPreds probeOut [(firstCk, antiCol)]
                    let filtered := FlinkPlan.filter (.isNull (.col 0 0 antiCol)) lj
                    let projBack := FlinkPlan.project (curColsAfterJoins.map fun c => (.col 0 0 c, c)) filtered
                    if fitsJoinBudget lj then (projBack, keptF, true, sjCount + 1)
                    else (curP, keptF ++ [e], usedSJ, sjCount)
                  | none => (curP, keptF ++ [e], usedSJ, sjCount)
              | none => (curP, keptF ++ [e], usedSJ, sjCount))
            (planAfterJoins, [], usedStreamJoin, sjCountAfterJoins)
        else
          (planAfterJoins, remFilters, usedStreamJoin, sjCountAfterJoins)
      let planAfterJoins := planAfterExists
      -- 3c. Absorb parameterized correlated `EXISTS` / `NOT EXISTS` over keyed child tables
      --     via Flink `ARRAY_AGG` child-set rollup (`stream.child-array-agg-rollup`, proved exact
      --     by `arrayAgg_mem_iff_exists` / `arrayAgg_not_mem_iff_not_exists`).
      --     Converts BSBM Q1, Q3, Q4 `EXISTS`/`NOT EXISTS (SELECT ... pfp WHERE ... = $p)`
      --     into single-table array membership checks `$p = ANY(mat.__arr_...)`!
      let (planAfterJoins, _curColsAfterJoins, remFilters, usedStreamJoin, extraArrSinkCols) :=
        if cfg.allowMutableDrive || cfg.allowUpsertAgg then
          let rawKeys := dedupList (remFilters.flatMap (collectParamChildKeys m absPositions))
          let (pAcc, cAcc, arrMap, uSJ, arrCols) :=
            rawKeys.foldl
              (fun (st : FlinkPlan × List String × List ((Nat × String × String × String × String) × String) × Bool × List (String × Ty))
                   (k : Nat × String × String × String × String) =>
                let (curP, curC, aMap, _uS, aCols) := st
                let (pPos, pCol, cTbl, cFk, cVal) := k
                let arrCol := s!"__arr_{cTbl}_{cVal}"
                if curC.contains arrCol then st
                else
                  let valTy := (lookupColSchema m cTbl cVal).1
                  let childScan := FlinkPlan.filter (.isNotNull (.col 0 0 cFk)) (.scan cTbl)
                  let aggPlan := FlinkPlan.upsertAgg childScan [(.col 0 0 cFk, cFk)] [(.arrayAgg (.col 0 0 cVal), arrCol)]
                  let onPred := Sql.Expr.cmp .eq (.col 0 0 (matColName drivePos pPos pCol)) (.col 0 1 cFk)
                  let probeOut := curC.map fun c => (c, c)
                  let lj := FlinkPlan.streamJoin true curP aggPlan [onPred] probeOut [(arrCol, arrCol)]
                  if fitsJoinBudget lj then
                    (lj, curC ++ [arrCol], aMap ++ [(k, arrCol)], true, aCols ++ [(arrCol, Ty.list valTy)])
                  else st)
              (planAfterJoins, curColsAfterJoins, [], usedStreamJoin, [])
          if arrMap.isEmpty then
            (planAfterJoins, curColsAfterJoins, remFilters, usedStreamJoin, [])
          else
            let remF' := remFilters.map (rewriteParamChildExists m absPositions drivePos arrMap)
            (pAcc, cAcc, remF', uSJ, arrCols)
        else
          (planAfterJoins, curColsAfterJoins, remFilters, usedStreamJoin, [])
      let planIsAppendOnly := hasDriveWm && driveAppendOnly && !usedStreamJoin
      -- Column-projected immutability & terminal-state changelog -> append-only promotion:
      -- When every absorbed table is either `appendStream` or a never-deleted `versionedTable`
      -- whose referenced columns are all immutable (or filtered to a declared terminal state),
      -- the changelog emits no effective retractions on this query's output!
      let allQueryLevel0Cols : List (Nat × String) :=
        (items.flatMap fun (e, _) => collectLevel0Cols e) ++
        (cleanFilter.flatMap collectLevel0Cols) ++
        ((groupBy.getD []).flatMap collectLevel0Cols) ++
        (remFroms.flatMap fun (_, f) => collectFromCols f)
      let allAbsPromotedAppend : Bool :=
        !absorbedTbls.isEmpty && !usedStreamJoin && absorbedTbls.all fun (p, t) =>
          let colsForP := (allQueryLevel0Cols.filterMap fun (cp, cc) => if cp == p then some cc else none).eraseDups
          let predsForP := if p == drivePos then drivePreds else flatConjuncts0
          isPromotedAppendOnly m stats t p colsForP predsForP
      let effAppendOnly : Bool := planIsAppendOnly || allAbsPromotedAppend
      -- Track positions that came from a `LEFT JOIN` (their columns are always nullable and not in PK).
      let leftJoinedPositions : List Nat :=
        indexed.filterMap fun (pos, f) =>
          match f with
          | .leftJoin _ _ => some pos
          | _ => none
      -- Check if all residual filters are simple equality predicates `col = param` on absorbed cols,
      -- optional-parameter predicates `($1 IS NULL OR col = $1)`, or timestamp lower bounds `ts >= now() - ...`.
      let isTimestampCol (p : Nat) (c : String) : Bool :=
        match absorbedTbls.find? (fun (q : Nat × String) => q.1 == p) with
        | some (_, tblName) => (lookupColSchema m tblName c).1 == .timestamp
        | none => false
      let paramEqMatches? : Option (List (Nat × String × Sql.Expr)) :=
        if remFilters.isEmpty then some []
        else remFilters.mapM (matchParamEq absPositions)
      let paramFilterMatches? : Option (List ParamFilterKind) :=
        if remFilters.isEmpty then some []
        else remFilters.mapM (matchParamFilter isTimestampCol absPositions)
      -- 4. Check for Tumble-Window Pre-Aggregation, Upsert Aggregation (including parameterized
      --    `WHERE col = $1`, optional `WHERE ($1 IS NULL OR col = $1)`, and hour-bucketed rolling
      --    time-window rollups `WHERE ts >= now() - interval '...'`), or Streaming `SELECT DISTINCT`.
      let aggSplit? : Option SplitPlan :=
        if !distinctOnKeys.isEmpty then none else
        match groupBy with
        | some grpExprs =>
          let effWindow : Option WindowSpec :=
            if !planIsAppendOnly || !remFilters.isEmpty then none
            else
              match cfg.windowSpec with
              | some ws => some ws
              | none => cfg.tumbleWindowMs.map WindowSpec.tumble
          let canUseParamFilter := effWindow.isNone && (cfg.allowUpsertAgg || !planIsAppendOnly) && paramFilterMatches?.isSome
          if remFroms.isEmpty && (remFilters.isEmpty || canUseParamFilter) &&
             grpExprs.all (fun e => isFlinkSafeExpr e && exprOnlyUses absPositions.contains e) then
            let paramFilters := paramFilterMatches?.getD []
            let hasOptParam := paramFilters.any ParamFilterKind.isOptional
            let hasTimeBound := paramFilters.any ParamFilterKind.isTimeBound
            let needsPgRollup := hasOptParam || hasTimeBound
            let optColPairs := dedupList (paramFilters.filterMap fun pf =>
              if pf.isOptional then some pf.colPair else none)
            let timeBoundPairs := dedupList (paramFilters.filterMap fun pf =>
              if pf.isTimeBound then some pf.colPair else none)
            let reqEqOnlyPairs := dedupList (paramFilters.filterMap fun pf =>
              match pf with
              | .eq p c _ => if optColPairs.contains (p, c) then none else some (p, c)
              | .timeBound p c _ _ => if optColPairs.contains (p, c) then none else some (p, c)
              | .optEq _ _ _ _ => none)
            -- Extra equality/optional-equality/time-bound filter columns not already in `grpExprs`.
            let extraParamExprs : List (Nat × String) :=
              dedupList (paramFilters.filterMap fun pf =>
                let (p, c) := pf.colPair
                let ce := Sql.Expr.col 0 p c
                if grpExprs.any (exprBeq ce) && !pf.isTimeBound then none else some (p, c))
            let origGrpNamed : List (Sql.Expr × String) :=
              (grpExprs.zip (List.range grpExprs.length)).map fun (e, i) => (e, s!"__g_{i}")
            let lookupCol (p : Nat) (c : String) : Ty × Bool × Option String :=
              match absorbedTbls.find? (fun (q : Nat × String) => q.1 == p) with
              | some (_, tblName) =>
                let (ty, nul) := lookupColSchema m tblName c
                (ty, nul || leftJoinedPositions.contains p, lookupColSqlType m tblName c)
              | none => (.text, true, none)
            -- Adaptive time-bucket granularity from `Statistics`:
            -- - High-volume streams (`>= 5M` rows, `>= 200x` compression): `minute` (60s)
            -- - Low-volume tables (`< 10k` rows): `day` (86400s) for higher compression
            -- - Default (or no stats): `hour` (3600s).
            let driveSel0 : Float := stats.filterSelectivity driveTable drivePreds
            let origGrpColNames : List String := grpExprs.filterMap fun e =>
              match e with | .col 0 p c => if p == drivePos then some c else none | _ => none
            let (tbUnit, tbMs) : String × Nat :=
              match stats.tableRows? m driveTable with
              | some r =>
                if r >= 5000000.0 &&
                   ((stats.groupCardinality? m driveTable origGrpColNames driveSel0).map (·.2) |>.getD 0.0) >= 200.0 then
                  ("minute", 60000)
                else if r < 10000.0 then
                  ("day", 86400000)
                else
                  ("hour", 3600000)
              | none => ("hour", 3600000)
            -- Build extra group specs: `(origPair, gName, optNullFlagName?, flinkKeys, sinkCols)`
            let extraSpecs? : Option (List ((Nat × String) × String × Option String × List (Sql.Expr × String) × List Column)) :=
              (extraParamExprs.zip (List.range extraParamExprs.length)).mapM fun ((p, c), j) =>
                let idx := grpExprs.length + j
                let gName := s!"__g_{idx}"
                let ce := Sql.Expr.col 0 p c
                let (ty, nul, sqlTy) := lookupCol p c
                let isTb := timeBoundPairs.contains (p, c)
                let isOpt := optColPairs.contains (p, c)
                if isTb then
                  -- Time-bounded rollup: adaptive bucket (`FLOOR(ts TO <tbUnit>)` in Flink, `date_trunc('<tbUnit>', ts)` in PG).
                  let tbName := s!"__tb_{idx}"
                  let bucketExpr : Sql.Expr := .fn "date_trunc" [.lit (.string tbUnit), ce]
                  some ((p, c), tbName, none,
                    [(rewriteAbsorbed bucketExpr, tbName)],
                    [{ name := tbName, type := .timestamp, nullable := false, sqlType := sqlTy }])
                else if isOpt && nul then
                  -- Nullable optional-param column: preserve NULL rows in a NOT NULL composite PK
                  -- when canonical string representation matches between Flink and Postgres.
                  if ty == .text || ty == .int64 || ty == .boolean then
                    let nName := s!"__g_{idx}_null"
                    let nullFlagExpr : Sql.Expr :=
                      .caseWhen [(.isNull ce, .lit (.bool true))] (.lit (.bool false))
                    let valStrExpr : Sql.Expr :=
                      .caseWhen [(.isNull ce, .lit (.string ""))] (.fn "__flink_cast_str" [ce])
                    some ((p, c), gName, some nName,
                      [(rewriteAbsorbed nullFlagExpr, nName), (rewriteAbsorbed valStrExpr, gName)],
                      [{ name := nName, type := .boolean, nullable := false, sqlType := some "boolean" },
                       { name := gName, type := .text, nullable := false, sqlType := some "text" }])
                  else none
                else
                  -- Non-nullable or required-equality (guarded by IS NOT NULL in Flink).
                  some ((p, c), gName, none,
                    [(rewriteAbsorbed ce, gName)],
                    [{ name := gName, type := ty, nullable := false, sqlType := sqlTy }])
            match extraSpecs? with
            | none => none
            | some extraSpecs =>
            -- Also check if any existing `grpExprs` column is nullable AND used in an optional param.
            let optOnNullableGrp := optColPairs.any fun (p, c) =>
              grpExprs.any (exprBeq (.col 0 p c)) && (lookupCol p c).2.1
            if optOnNullableGrp then none else
            let grpNamed : List (Sql.Expr × String) :=
              origGrpNamed ++ extraSpecs.map fun ((p, c), gName, _, _, _) => (.col 0 p c, gName)
            let flinkGrpKeys : List (Sql.Expr × String) :=
              origGrpNamed.map (fun (e, n) => (rewriteAbsorbed e, n)) ++
              extraSpecs.flatMap (fun (_, _, _, fks, _) => fks)
            let isGlobal := grpExprs.isEmpty
            let allowCD := effWindow.isNone && (cfg.allowUpsertAgg || !planIsAppendOnly)
            let exprTy := simpleExprTy fun p c =>
              (absorbedTbls.find? (fun (q : Nat × String) => q.1 == p)).map fun (_, t) => (lookupColSchema m t c).1
            let decomposed? := (items.zip (List.range items.length)).mapM fun (it, i) =>
              decomposeAggItem i isGlobal allowCD grpNamed rewriteAbsorbed it exprTy cfg.requireBenefit
                (fun (e : Sql.Expr) => match e with
                  | .col 0 p c => (absorbedTbls.find? (fun (q : Nat × String) => q.1 == p)).bind
                      fun (_, t) => lookupColSqlType m t c
                  | _ => none)
            -- Retracting MIN / MAX / COUNT(DISTINCT) keep every input value per group in state.
            -- Promoted append-only scans (immutable columns / terminal state) have zero retractions!
            let heavyOnRetract (parts : List (List (PartialAgg × String) × (Sql.Expr × String) × List Column)) : Bool :=
              cfg.requireBenefit && !effAppendOnly && parts.any fun p => p.1.any fun (a, _) =>
                match a with
                | .min _ | .max _ | .countDistinct _ => true
                | _ => false
            -- Rows PostgreSQL aggregates per call of the source query: uses `Statistics`
            -- selectivity (MCVs, histograms, nulls) when available, falling back to uniform `rows / ndv`.
            let strictEqPairs := dedupList (paramFilters.filterMap fun pf =>
              match pf with | .eq p c _ => some (p, c) | _ => none)
            let driveSel : Float := stats.filterSelectivity driveTable drivePreds
            let estPerCallRows? : Option Nat :=
              match stats.tableRows? m driveTable with
              | some baseR =>
                let paramSel : Float := strictEqPairs.foldl (fun acc (_, c) =>
                  match (stats.table? driveTable).bind (·.column? c) with
                  | some cs => acc * cs.selectivityEq baseR none
                  | none =>
                    match driveSm.distinctValues.find? (·.1 == c) with
                    | some (_, ndv) => if ndv == 0 then acc else acc / ndv.toFloat
                    | none => acc) 1.0
                let est := baseR * driveSel * paramSel
                some est.toUInt64.toNat
              | none => perCallRows driveSm (dedupList (strictEqPairs.map (·.2)))
            let tooSmall : Bool :=
              cfg.requireBenefit && !planIsAppendOnly && cfg.minAggregateRows > 0 &&
                absorbedTbls.length == 1 &&
                match estPerCallRows? with
                | some n => n < cfg.minAggregateRows
                | none => false
            let lowCompression : Bool :=
              cfg.requireBenefit && !planIsAppendOnly && cfg.minAggReductionRatio > 0 &&
                absorbedTbls.length == 1 &&
                let grpCols := grpExprs.filterMap fun e => match e with
                  | .col 0 p c => if p == drivePos then some c else none
                  | _ => none
                match stats.groupCardinality? m driveTable grpCols driveSel with
                | some (_, ratio) => ratio < cfg.minAggReductionRatio.toFloat
                | none => false
            match decomposed? with
            | none => none
            | some parts =>
              if heavyOnRetract parts || tooSmall || lowCompression then none else
              let partialAggs := parts.flatMap (·.1)
              let pgItems := parts.map (·.2.1)
              let aggSinkCols := parts.flatMap (·.2.2)
              let origGrpSinkCols : List Column := origGrpNamed.map fun (e, n) =>
                let (ty, nul) :=
                  match e with
                  | .col 0 p c =>
                    match absorbedTbls.find? (fun (q : Nat × String) => q.1 == p) with
                    | some (_, tblName) => lookupColSchema m tblName c
                    | none => (.text, true)
                  | _ => (.text, !isGuaranteedNonNullExpr m absorbedTbls e)
                let isReqParamCol := reqEqOnlyPairs.any fun (pp, pc) => exprBeq e (.col 0 pp pc)
                let hasNotNullFilter := flatConjuncts0.any fun fc =>
                  match fc with
                  | .isNotNull inner => exprBeq inner e
                  | _ => false
                let sqlTy : Option String :=
                  match e with
                  | .col 0 p c => (absorbedTbls.find? (fun (q : Nat × String) => q.1 == p)).bind
                      fun (_, t) => lookupColSqlType m t c
                  | _ => none
                { name := n, type := ty, nullable := if isReqParamCol || hasNotNullFilter || isGuaranteedNonNullExpr m absorbedTbls e then false else nul, sqlType := sqlTy }
              let grpSinkCols : List Column :=
                origGrpSinkCols ++ extraSpecs.flatMap (fun (_, _, _, _, cols) => cols)
              -- Rewrite residual param filters to sink columns.
              let findSinkKey (p : Nat) (c : String) : Option (String × Option String) :=
                match extraSpecs.find? (fun (pc, _, _, _, _) => pc == (p, c)) with
                | some (_, gName, nName?, _, _) => some (gName, nName?)
                | none =>
                  (origGrpNamed.find? (fun (ke, _) => exprBeq ke (.col 0 p c))).map fun (_, gName) => (gName, none)
              let pgParamFilters : List Sql.Expr :=
                paramFilters.filterMap fun pf =>
                  match pf with
                  | .eq p c rhs =>
                    (findSinkKey p c).map fun (gName, nName?) =>
                      match nName? with
                      | some nName => .and (.not (.col 0 0 nName)) (.cmp .eq (.col 0 0 gName) (pgCast rhs "text"))
                      | none => .cmp .eq (.col 0 0 gName) rhs
                  | .optEq p c pNull rhs =>
                    (findSinkKey p c).map fun (gName, nName?) =>
                      let eqPred :=
                        match nName? with
                        | some nName => .and (.not (.col 0 0 nName)) (.cmp .eq (.col 0 0 gName) (pgCast rhs "text"))
                        | none => .cmp .eq (.col 0 0 gName) rhs
                      .or (.isNull pNull) eqPred
                  | .timeBound p c op bound =>
                    (findSinkKey p c).map fun (tbName, _) =>
                      match op with
                      | .lt => .cmp .lt (.col 0 0 tbName) bound
                      | .le => .cmp .le (.col 0 0 tbName) (.fn "date_trunc" [.lit (.string tbUnit), bound])
                      | _ => .cmp .ge (.col 0 0 tbName) (.fn "date_trunc" [.lit (.string tbUnit), bound])
              -- On append-only watermarked streams with time-bounds on the event-time column
              -- and no other filters, prefer a bounded `tumbleAgg` (append-only, watermark-gated)!
              let autoTumbleBounds? : Option (List (CmpOp × Sql.Expr)) :=
                if planIsAppendOnly && hasTimeBound && !paramFilters.isEmpty &&
                   paramFilters.all (fun pf => match pf with
                     | .timeBound p c _ _ => p == drivePos && c == driveWm.column
                     | _ => false) then
                  some (paramFilters.filterMap fun pf => match pf with
                    | .timeBound _ _ op bound => some (op, bound)
                    | _ => none)
                else none
              match effWindow, autoTumbleBounds? with
              | _, some bounds =>
                let origFlinkKeys := origGrpNamed.map fun (e, n) => (rewriteAbsorbed e, n)
                let rawFp := FlinkPlan.tumbleAgg planAfterJoins driveWm.column tbMs origFlinkKeys partialAggs
                let fp := if cfg.pruneColumns then pruneFlinkPlan m [] rawFp else rawFp
                let winCols : List Column := [
                  { name := "window_start", type := .timestamp, nullable := false },
                  { name := "window_end", type := .timestamp, nullable := false },
                  { name := "window_time", type := .timestamp, nullable := false }
                ]
                let pkCols := ["window_start", "window_end"] ++ origGrpNamed.map (·.2)
                let sink : SinkSpec := {
                  tableName := cfg.sinkTable
                  columns := winCols ++ origGrpSinkCols ++ aggSinkCols
                  primaryKey := pkCols
                  eventTimeCol := some "window_time"
                  changelog := .appendOnly
                }
                let pgGroupBy : Option (List Sql.Expr) :=
                  some (origGrpNamed.map fun (_, n) => .col 0 0 n)
                let winFilters : List Sql.Expr := bounds.map fun (op, bound) =>
                  match op with
                  | .lt | .le => Sql.Expr.cmp .lt (.col 0 0 "window_start") bound
                  | _ => Sql.Expr.cmp .gt (.col 0 0 "window_end") bound
                let pgSelect : Sql.Select :=
                  .mk distinct pgItems [.item (.table cfg.sinkTable)] winFilters pgGroupBy orderBy offset limit
                some { flink := some (fp, sink), postgres := pgSelect }
              | some (.tumble sz), none =>
                if sz > 0 then
                  let rawFp := FlinkPlan.tumbleAgg planAfterJoins driveWm.column sz flinkGrpKeys partialAggs
                  let fp := if cfg.pruneColumns then pruneFlinkPlan m [] rawFp else rawFp
                  let winCols : List Column := [
                    { name := "window_start", type := .timestamp, nullable := false },
                    { name := "window_end", type := .timestamp, nullable := false },
                    { name := "window_time", type := .timestamp, nullable := false }
                  ]
                  let pkCols := ["window_start", "window_end"] ++ flinkGrpKeys.map (·.2)
                  let sink : SinkSpec := {
                    tableName := cfg.sinkTable
                    columns := winCols ++ grpSinkCols ++ aggSinkCols
                    primaryKey := pkCols
                    eventTimeCol := some "window_time"
                    changelog := .appendOnly
                  }
                  let pgGroupBy : Option (List Sql.Expr) :=
                    some (origGrpNamed.map fun (_, n) => .col 0 0 n)
                  let pgSelect : Sql.Select :=
                    .mk distinct pgItems [.item (.table cfg.sinkTable)] [] pgGroupBy orderBy offset limit
                  some { flink := some (fp, sink), postgres := pgSelect }
                else none
              | some ws, none =>
                if ws.isValid then
                  let rawFp := FlinkPlan.windowAgg planAfterJoins driveWm.column ws flinkGrpKeys partialAggs
                  let fp := if cfg.pruneColumns then pruneFlinkPlan m [] rawFp else rawFp
                  let winCols : List Column := [
                    { name := "window_start", type := .timestamp, nullable := false },
                    { name := "window_end", type := .timestamp, nullable := false },
                    { name := "window_time", type := .timestamp, nullable := false }
                  ]
                  let pkCols := ["window_start", "window_end"] ++ flinkGrpKeys.map (·.2)
                  let sink : SinkSpec := {
                    tableName := cfg.sinkTable
                    columns := winCols ++ grpSinkCols ++ aggSinkCols
                    primaryKey := pkCols
                    eventTimeCol := some "window_time"
                    changelog := .appendOnly
                  }
                  let pgGroupBy : Option (List Sql.Expr) :=
                    some (origGrpNamed.map fun (_, n) => .col 0 0 n)
                  let pgSelect : Sql.Select :=
                    .mk distinct pgItems [.item (.table cfg.sinkTable)] [] pgGroupBy orderBy offset limit
                  some { flink := some (fp, sink), postgres := pgSelect }
                else none
              | none, none =>
                if cfg.allowUpsertAgg || !planIsAppendOnly then
                  -- Guard ONLY required-equality and time-bound columns with IS NOT NULL (optional params keep NULL rows!).
                  let guardedInput := reqEqOnlyPairs.foldl
                    (fun acc (p, c) => .filter (.isNotNull (.col 0 0 (matColName drivePos p c))) acc)
                    planAfterJoins
                  -- Never emit an upsert JDBC sink whose PRIMARY KEY contains a genuinely nullable GROUP BY column!
                  if grpSinkCols.any (·.nullable) then none else
                  let rawFp := FlinkPlan.upsertAgg guardedInput flinkGrpKeys partialAggs
                  let fp := if cfg.pruneColumns then pruneFlinkPlan m [] rawFp else rawFp
                  let (pkCols, extraPkCols) :=
                    if flinkGrpKeys.isEmpty then
                      (["__pk"], [{ name := "__pk", type := .int64, nullable := false }])
                    else
                      (flinkGrpKeys.map (·.2), [])
                  let sink : SinkSpec := {
                    tableName := cfg.sinkTable
                    columns := extraPkCols ++ grpSinkCols ++ aggSinkCols
                    primaryKey := pkCols
                    eventTimeCol := none
                    changelog := .upsert pkCols
                  }
                  let (finalPgItems, finalPgGroupBy) :=
                    if needsPgRollup then
                      (pgItems, some (origGrpNamed.map fun (_, n) => .col 0 0 n))
                    else if isGlobal && (!pgParamFilters.isEmpty || cfg.requireBenefit) then
                      (pgItems, some [])
                    else
                      (pgItems.map fun (e, n) => (stripRollupAgg e, n), none)
                  let pgSelect : Sql.Select :=
                    .mk distinct finalPgItems [.item (.table cfg.sinkTable)] pgParamFilters finalPgGroupBy orderBy offset limit
                  some { flink := some (fp, sink), postgres := pgSelect }
                else none
          else none
        | none =>
          -- Streaming `SELECT DISTINCT` pushdown into Flink `upsertAgg` (`GROUP BY`),
          -- including parameterized equality predicates (`WHERE po.nr = $1`) lifted as
          -- `GROUP BY` + `TopN` partition keys (`stream.distinct-topn-upsert-agg`)!
          if distinct && remFroms.isEmpty && (remFilters.isEmpty || paramEqMatches?.isSome) && !items.isEmpty &&
             (cfg.allowUpsertAgg || !planIsAppendOnly) then
            let paramEqs := paramEqMatches?.getD []
            let allDistinctSafe := items.all fun (e, _) =>
              match e with
              | .col 0 p c =>
                absPositions.contains p &&
                (cfg.allowNullableDistinct || !paramEqs.isEmpty ||
                  (!leftJoinedPositions.contains p &&
                   match absorbedTbls.find? (fun (q : Nat × String) => q.1 == p) with
                   | some (_, tblName) => !(lookupColSchema m tblName c).2
                   | none => false))
              | _ => false
            if allDistinctSafe then
              let userAliases := items.map (·.2)
              let useUserAliases := cfg.allowNullableDistinct && paramEqs.isEmpty && userAliases.Nodup && userAliases.all (!·.isEmpty)
              let baseGrpNamed : List (Sql.Expr × String) :=
                (items.zip (List.range items.length)).map fun ((e, outName), i) =>
                  (e, if useUserAliases then outName else s!"__d_{i}")
              let paramGrpNamed : List (Sql.Expr × String) :=
                (paramEqs.zip (List.range paramEqs.length)).map fun ((p, c, _), i) =>
                  (.col 0 p c, s!"__dp_{i}")
              let grpNamed := baseGrpNamed ++ paramGrpNamed
              let flinkGrpKeys := grpNamed.map fun (e, n) => (rewriteAbsorbed e, n)
              let grpSinkCols : List Column := grpNamed.map fun (e, n) =>
                let ty := match e with
                  | .col 0 p c =>
                    match absorbedTbls.find? (fun (q : Nat × String) => q.1 == p) with
                    | some (_, tblName) => (lookupColSchema m tblName c).1
                    | none => .text
                  | _ => .text
                let sqlTy : Option String :=
                  match e with
                  | .col 0 p c => (absorbedTbls.find? (fun (q : Nat × String) => q.1 == p)).bind
                      fun (_, t) => lookupColSqlType m t c
                  | _ => none
                { name := n, type := ty, nullable := false, sqlType := sqlTy }
              let rawAggFp := FlinkPlan.upsertAgg planAfterJoins flinkGrpKeys []
              let partCols := paramGrpNamed.map (·.2)
              -- Compose `DISTINCT` + `ORDER BY ... LIMIT K` into `topN (upsertAgg ...)`!
              let distinctTopN? : Option (List (String × GraphIR.SortDir) × Nat) :=
                if cfg.pushTopN && offset == 0 && !orderBy.isEmpty then
                  match limit with
                  | some lim =>
                    if lim > 0 && lim <= 200 then
                      match orderBy.mapM (fun (ord, dir, _) =>
                        match baseGrpNamed[ord]? with
                        | some (_, dName) => some (dName, dir)
                        | none => none) with
                      | some ob => some (ob, lim)
                      | none => none
                    else none
                  | none => none
                else none
              match distinctTopN?, partCols with
              | some (ob, lim), [partCol] =>
                let obDet := ob ++ (baseGrpNamed.map (·.2) |>.filter (fun c => !ob.any (·.1 == c))).map (·, .asc)
                let topNFp := FlinkPlan.topN rawAggFp [partCol] obDet lim
                let fp := if cfg.pruneColumns then pruneFlinkPlan m [] topNFp else topNFp
                let sink : SinkSpec := {
                  tableName := cfg.sinkTable
                  columns := grpSinkCols ++ [{ name := "__rn", type := .int64, nullable := false }]
                  primaryKey := [partCol, "__rn"]
                  eventTimeCol := none
                  changelog := .upsert [partCol, "__rn"]
                }
                let basePgItems := (items.zip baseGrpNamed).map fun ((_, outName), (_, dName)) => (.col 0 0 dName, outName)
                -- Order by the PK's `__rn` column (hidden `__ord_rn` item) instead of the original
                -- sort key: PostgreSQL serves `WHERE partCol = $1 ORDER BY __rn ASC` via a pure PK
                -- Index Scan with ZERO `Sort` node, ZERO `LATERAL`, and ZERO JSONB/TOAST overhead!
                let pgItems := basePgItems ++ [(.col 0 0 "__rn", "__ord_rn")]
                let pgOrderBy := [(basePgItems.length, GraphIR.SortDir.asc, GraphIR.NullsOrder.last)]
                let pgParamFilters := (paramEqs.zip paramGrpNamed).map fun ((_, _, pExpr), (_, dpName)) =>
                  Sql.Expr.cmp .eq (.col 0 0 dpName) pExpr
                let pgSelect : Sql.Select :=
                  .mk false pgItems [.item (.table cfg.sinkTable)] pgParamFilters none pgOrderBy offset none
                some { flink := some (fp, sink), postgres := pgSelect }
              | _, _ =>
                let (rawFp, sinkCols, pkCols, pgOrderBy, pgLimit) :
                    FlinkPlan × List Column × List String × List (Nat × GraphIR.SortDir × GraphIR.NullsOrder) × Option Nat :=
                  match distinctTopN? with
                  | some (ob, lim) =>
                    let obDet := ob ++ (baseGrpNamed.map (·.2) |>.filter (fun c => !ob.any (·.1 == c))).map (·, .asc)
                    (FlinkPlan.topN rawAggFp partCols obDet lim,
                     grpSinkCols ++ [{ name := "__rn", type := .int64, nullable := false }],
                     partCols ++ ["__rn"],
                     orderBy,
                     none)
                  | none =>
                    (rawAggFp, grpSinkCols, grpNamed.map (·.2), orderBy, limit)
                let fp := if cfg.pruneColumns then pruneFlinkPlan m [] rawFp else rawFp
                let sink : SinkSpec := {
                  tableName := cfg.sinkTable
                  columns := sinkCols
                  primaryKey := pkCols
                  eventTimeCol := none
                  changelog := .upsert pkCols
                }
                let pgItems := (items.zip baseGrpNamed).map fun ((_, outName), (_, dName)) => (.col 0 0 dName, outName)
                let pgParamFilters := (paramEqs.zip paramGrpNamed).map fun ((_, _, pExpr), (_, dpName)) =>
                  Sql.Expr.cmp .eq (.col 0 0 dpName) pExpr
                let pgSelect : Sql.Select :=
                  .mk false pgItems [.item (.table cfg.sinkTable)] pgParamFilters none pgOrderBy offset pgLimit
                some { flink := some (fp, sink), postgres := pgSelect }
            else none
          else none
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
                match extraArrSinkCols.find? (·.1 == c) with
                | some (_, arrTy) => (arrTy, true)
                | none =>
                  match absorbedTbls.find? (fun (q : Nat × String) => q.1 == p) with
                  | some (_, tblName) => lookupColSchema m tblName c
                  | none => (.text, true)
            let sqlTy : Option String :=
              (absorbedTbls.find? (fun (q : Nat × String) => q.1 == p)).bind fun (_, t) => lookupColSqlType m t c
            { name := mc, type := ty, nullable := nul || leftJoinedPositions.contains p, sqlType := sqlTy }
        -- Push global OR partitioned `ORDER BY ... LIMIT K` (K ≤ 200) into Flink `TopN`,
        -- OR bounded `DISTINCT ON (k1, ...) ... ORDER BY k1, ..., ord [DESC|ASC]` into `TopN(limit=1)`!
        let distinctOnTopN? : Option (List String × List (String × GraphIR.SortDir) × Nat) :=
          if !distinctOnKeys.isEmpty && cfg.pushTopN && remFroms.isEmpty && paramEqMatches?.isSome &&
             groupBy.isNone && offset == 0 && limit.isNone && !orderBy.isEmpty then
            let dCols? : Option (List String) := distinctOnKeys.mapM fun ke =>
              match ke with
              | .col 0 p c => if absPositions.contains p then some (matColName drivePos p c) else none
              | _ => none
            let ordCols? : Option (List (Nat × String × String × GraphIR.SortDir)) :=
              orderBy.mapM fun (ord, dir, _) =>
                match items[ord]? with
                | some (.col 0 p c, _) =>
                  if absPositions.contains p then some (p, c, matColName drivePos p c, dir) else none
                | _ => none
            match dCols?, ordCols? with
            | some dCols, some ordCols =>
              let prefixCols := (ordCols.take dCols.length).map (·.2.2.1)
              let trailing := ordCols.drop dCols.length
              if !trailing.isEmpty && dCols.all prefixCols.contains && prefixCols.all dCols.contains then
                -- Bounded O(1)/key check: append-only, or no hard deletes + immutable trailing order cols.
                let bounded :=
                  planIsAppendOnly ||
                  (absorbedTbls.all (fun (_, tName) => !(tableStreamMeta m tName).hardDeletes) &&
                   trailing.all fun (p, c, _, _) =>
                     match absorbedTbls.find? (fun (q : Nat × String) => q.1 == p) with
                     | some (_, tName) => (tableStreamMeta m tName).isImmutableCol c
                     | none => false)
                if bounded then
                  let paramCols := (paramEqMatches?.getD []).map fun (p, c, _) => matColName drivePos p c
                  let partCols := dedupList (dCols ++ paramCols)
                  let ob := trailing.map fun (_, _, mc, dir) => (mc, dir)
                  some (partCols, ob, 1)
                else none
              else none
            | _, _ => none
          else none
        let topNOrd? : Option (List String × List (String × GraphIR.SortDir) × Nat) :=
          if !distinctOnKeys.isEmpty then distinctOnTopN?
          else if cfg.pushTopN && !distinct && remFroms.isEmpty && paramEqMatches?.isSome &&
             groupBy.isNone && offset == 0 && !orderBy.isEmpty then
            match limit with
            | some lim =>
              if lim > 0 && lim <= 200 then
                let partCols := dedupList ((paramEqMatches?.getD []).map fun (p, c, _) => matColName drivePos p c)
                match orderBy.mapM (fun (ord, dir, _) =>
                  match items[ord]? with
                  | some (.col 0 p c, _) =>
                    if absPositions.contains p then some (matColName drivePos p c, dir) else none
                  | _ => none) with
                | some ob => some (partCols, ob, lim)
                | none => none
              else none
            | none => none
          else none
        let (rawFp, sinkCols) : FlinkPlan × List Column :=
          match topNOrd? with
          | some (partCols, ob, lim) =>
            let guardedProj := partCols.foldl
              (fun acc pc => .filter (.isNotNull (.col 0 0 pc)) acc)
              rawProjFp
            let adjCols := baseSinkCols.map fun col =>
              if partCols.contains col.name then { col with nullable := false } else col
            -- Append driving table PK columns as deterministic tie-breakers so Flink TopN
            -- and PostgreSQL ROW_NUMBER() always select the same row when ordering keys tie.
            let drivePkCols := match absorbedTbls.find? (fun (q : Nat × String) => q.1 == drivePos) with
              | some (_, driveTbl) =>
                match m.tables.find? (fun (t : Table) => t.name == driveTbl) with
                | some t => (t.stream.getD {}).primaryKey.filter fun pk =>
                    baseSinkCols.any (·.name == pk) && !ob.any (·.1 == pk) && !partCols.contains pk
                | none => []
              | none => []
            let obDet := ob ++ drivePkCols.map (·, .asc)
            (FlinkPlan.topN guardedProj partCols obDet lim,
             adjCols ++ [{ name := "__rn", type := .int64, nullable := false }])
          | none => (rawProjFp, baseSinkCols)
        -- Guard against poor flat `project` plans: do NOT materialize a multi-table `streamJoin`
        -- into a flat wide table when the residual PG query has a non-indexable dynamic LIKE/ILIKE
        -- (forces a full seq-scan over a wider materialized table and blows up RocksDB join state!).
        let rec exprHasDynLike : Sql.Expr → Bool
          | .fn n _ => n == "__pg_like" || n == "__pg_ilike" || n == "__pg_regex" || n == "__pg_iregex"
          | .and a b | .or a b => exprHasDynLike a || exprHasDynLike b
          | .not a => exprHasDynLike a
          | _ => false
        -- Benefit model: a flat (non-aggregated) sink only pays off when PostgreSQL could not
        -- serve the query from one index on its source tables: an interval join (event
        -- correlation), or a join whose residual filter / ORDER BY spans several tables.
        let orderPositions : List Nat := orderBy.flatMap fun (ord, _, _) =>
          match items[ord]? with
          | some (e, _) => (collectLevel0Cols e).map (·.1)
          | none => []
        let accessPositions : List Nat :=
          dedupList ((remFilters.flatMap collectLevel0Cols).map (·.1) ++ orderPositions ++
            (remFroms.flatMap fun (_, f) => collectFromCols f).map (·.1))
        let crossTableAccess := (accessPositions.filter absPositions.contains).length ≥ 2
        let joinedInFlink := absorbedTbls.length ≥ 2
        -- A parameter-bound index on any joined table narrows the call to a few rows, which
        -- PostgreSQL joins through its indexes: pre-joining in Flink only adds join state.
        -- However, if `Statistics.batches` declares a GraphQL/DataLoader batch (`= ANY($ids)`)
        -- on an absorbed key column, scale the per-call work by `expectedBatchSize` and consider
        -- rolling the 1:N child rows up into a single JSONB array keyed by the batch key!
        let batchMatches := remFilters.filterMap (matchBatchAnyFilter absPositions)
        let batchHints : List (Nat × String × String × BatchAccessStats) :=
          batchMatches.filterMap fun (p, c) =>
            (absorbedTbls.find? (·.1 == p)).bind fun (_, tbl) =>
              (stats.batchHint? tbl c cfg.queryName).map fun bh => (p, tbl, c, bh)
        let batchMaxSize : Nat :=
          batchHints.foldl (fun acc (_, _, _, bh) => max acc (max 1 bh.expectedBatchSize)) 1
        let boundEqs := remFilters.filterMap (matchParamEq absPositions)
        let narrowCall : Bool := cfg.minAggregateRows > 0 && absorbedTbls.any fun (p, t) =>
          match perCallRows (tableStreamMeta m t)
              (dedupList ((boundEqs.filter (·.1 == p)).map (·.2.1))) with
          | some n => n * batchMaxSize < cfg.minAggregateRows
          | none => false
        -- Check whether a batch-keyed JSONB rollup (`upsertAgg` + `jsonbObjAgg`) is eligible:
        -- collapses a multi-row 1:N batch fetch (`WHERE fk = ANY($ids)`) into 1 PK-indexed row
        -- per parent key, unrolled in PostgreSQL via `CROSS JOIN LATERAL jsonb_array_elements(...)`.
        let batchRollupCandidate? : Option (Nat × String × String × BatchAccessStats) :=
          if topNOrd?.isSome || !remFroms.isEmpty || planIsAppendOnly then none
          else batchHints.find? fun (bp, bTbl, bKeyCol, bh) =>
            if bh.rollupMode == "flat" then false
            else
              let sinkKeyName := matColName drivePos bp bKeyCol
              let hasKey := baseSinkCols.any (·.name == sinkKeyName)
              let nonKeyCols := baseSinkCols.filter (·.name != sinkKeyName)
              let unrollable := !nonKeyCols.isEmpty && nonKeyCols.all fun c => (pgUnrollCastType c).isSome
              -- For `auto` mode, only unroll JSONB in PG when Flink absorbs a multi-table join
              -- (single-table PG unroll is slower than an index scan unless `directJsonb` or explicit `rollup`).
              let shapeOk : Bool := joinedInFlink || bh.directJsonb || bh.rollupMode == "rollup"
              let multOk : Bool :=
                match stats.colMultiplicity? m bTbl bKeyCol with
                | some (avg, peak) =>
                  let fanoutOk := cfg.maxJsonbFanout == 0 || peak <= cfg.maxJsonbFanout.toFloat
                  fanoutOk && (bh.rollupMode == "rollup" || bh.directJsonb || (avg > 0.0 && avg <= 20.0))
                | none => bh.rollupMode == "rollup" || bh.directJsonb
              hasKey && unrollable && shapeOk && multOk
        let batchBeneficial : Bool :=
          batchRollupCandidate?.isSome || (joinedInFlink && batchMaxSize > 1)
        let flatBeneficial :=
          (!distinctOnKeys.isEmpty && topNOrd?.isSome) ||
          planAfterJoins.hasIntervalJoin ||
          batchBeneficial ||
          (joinedInFlink && crossTableAccess && !narrowCall && (topNOrd?.isNone || effAppendOnly))
        if !distinctOnKeys.isEmpty && topNOrd?.isNone then
          { flink := none, postgres := q }
        else if cfg.requireBenefit && !flatBeneficial then
          { flink := none, postgres := q }
        else if topNOrd?.isNone && usedStreamJoin && remFilters.any exprHasDynLike then
          { flink := none, postgres := q }
        else if topNOrd?.isNone && cfg.skipSingleTableProject && absorbedTbls.length <= 1 && !usedStreamJoin && batchRollupCandidate?.isNone then
          -- Never duplicate a single PostgreSQL table into a flat Flink `project` sink!
          { flink := none, postgres := q }
        else
        match batchRollupCandidate? with
        | some (bp, _, bKeyCol, bh) =>
          let sinkKeyName := matColName drivePos bp bKeyCol
          let jsonColName := bh.field.getD "__json_items"
          let nonKeyCols := baseSinkCols.filter (·.name != sinkKeyName)
          let keyColSpec := (baseSinkCols.find? (·.name == sinkKeyName)).getD
            { name := sinkKeyName, type := .text, nullable := false }
          let guardedProj := FlinkPlan.filter (.isNotNull (.col 0 0 sinkKeyName)) rawProjFp
          let objFields := nonKeyCols.map fun col => (col.name, Sql.Expr.col 0 0 col.name)
          let aggPlan : FlinkPlan := .upsertAgg guardedProj
            [(.col 0 0 sinkKeyName, sinkKeyName)]
            [(.jsonbObjAgg objFields, jsonColName)]
          let rollupSinkCols : List Column := [
            { keyColSpec with nullable := false },
            { name := jsonColName, type := .jsonb, nullable := true, sqlType := some "jsonb" }
          ]
          let rollupSink : SinkSpec := {
            tableName := cfg.sinkTable
            columns := rollupSinkCols
            primaryKey := [sinkKeyName]
            eventTimeCol := none
            changelog := .upsert [sinkKeyName]
          }
          if !rollupSink.isValid then
            { flink := none, postgres := q }
          else if bh.directJsonb then
            -- Direct JSONB serving (no PG unroll): 1 PK-indexed lookup returning `(key, jsonb_col)`!
            let rewriteDirectPg (e : Sql.Expr) : Sql.Expr :=
              rewriteLevel0Expr (fun p c =>
                if absPositions.contains p then .col 0 0 (matColName drivePos p c) else .col 0 p c) e
            let pgSelect : Sql.Select :=
              .mk false
                [(.col 0 0 sinkKeyName, sinkKeyName), (.col 0 0 jsonColName, jsonColName)]
                [.item (.table cfg.sinkTable)]
                (remFilters.map rewriteDirectPg)
                none [] offset limit
            { flink := some (aggPlan, rollupSink), postgres := pgSelect }
          else
            let rewriteRollupPg (e : Sql.Expr) : Sql.Expr :=
              rewriteLevel0Expr (fun p c =>
                if absPositions.contains p then
                  let mName := matColName drivePos p c
                  if mName == sinkKeyName then
                    .col 0 0 sinkKeyName
                  else
                    let rawText : Sql.Expr := .fn "__pg_jsonb_text" [.col 0 1 "val", .lit (.string mName)]
                    match (nonKeyCols.find? (·.name == mName)).bind pgUnrollCastType with
                    | some (some pgTy) => .fn "__pg_cast" [rawText, .lit (.string pgTy)]
                    | _ => rawText
                else .col 0 p c) e
            let pgFroms : List Sql.From := [
              .item (.table cfg.sinkTable),
              .item (.unnest (.fn "__pg_jsonb_elements" [.col 0 0 jsonColName]))
            ]
            let pgItems := items.map fun (e, n) => (rewriteRollupPg e, n)
            let pgFilter := remFilters.map rewriteRollupPg
            let pgSelect : Sql.Select :=
              .mk distinct pgItems pgFroms pgFilter none orderBy offset limit
            { flink := some (aggPlan, rollupSink), postgres := pgSelect }
        | none =>
        let flinkPlan := if cfg.pruneColumns then pruneFlinkPlan m (sinkCols.map (·.name)) rawFp else rawFp
        let inferredSinkMeta := (flinkPlan.inferMeta m).toOption
        let sink : SinkSpec := {
          tableName := cfg.sinkTable
          columns := sinkCols
          primaryKey := (inferredSinkMeta.map (·.primaryKey)).getD driveSm.primaryKey
          eventTimeCol := inferredSinkMeta.bind (·.eventTime.timeCol?)
          changelog := (inferredSinkMeta.map (·.changelog)).getD .appendOnly
        }
        -- An updating sink needs a key among its columns; a join with no key (e.g. a LEFT JOIN
        -- that may match several rows) stays in PostgreSQL.
        if !sink.isValid || !sink.primaryKey.all (sinkCols.map (·.name)).contains then
          { flink := none, postgres := q }
        else
        -- PostgreSQL buffer + TOAST cost model for keyed 1:N JSONB nested-row rollups:
        -- 1. Never roll up when `sinkKeyName` is already the leading PK column (clustered B-tree scan
        --    like Q2 `PK (nr, prod, feat)` or Top-N `PK (partCol, __rn)` — flat scan is faster & has no LATERAL).
        -- 2. Estimate inline JSONB payload (`K * (rowBytes + 8 * numCols)`) against PostgreSQL's
        --    2000-byte `TOAST_TUPLE_THRESHOLD`; reject rollups that spill to TOAST or lose on buffer+CPU cost.
        let estColBytes (col : Column) : Float :=
          match col.type with
          | .int64 | .double | .timestamp | .date => 8.0
          | .boolean => 1.0
          | .text =>
            let lc := col.name.toLower
            let hasSub (sub : String) : Bool := (lc.splitOn sub).length > 1
            if hasSub "comment" || hasSub "text" || hasSub "body" || hasSub "desc" then 512.0
            else 32.0
          | _ => 32.0
        let keyed1NRollup? : Option (String × List Column × List (Sql.Expr × GraphIR.SortDir) × Bool) :=
          if !cfg.rollupDependentEntities || topNOrd?.isSome || !remFroms.isEmpty || groupBy.isSome || offset != 0 then none
          else
            boundEqs.findSome? fun (bp, bKeyCol, _) =>
              let sinkKeyName := matColName drivePos bp bKeyCol
              -- Guard 1: skip if `sinkKeyName` is already the leading PK column (clustered scan: Q2, Q9, Q12).
              if sink.primaryKey.head? == some sinkKeyName then none
              else
                let nonKeyCols := baseSinkCols.filter (·.name != sinkKeyName)
                if baseSinkCols.any (·.name == sinkKeyName) && !nonKeyCols.isEmpty &&
                   nonKeyCols.all (fun c => (pgUnrollCastType c).isSome) then
                  let ordExprs? : Option (List (Sql.Expr × GraphIR.SortDir)) :=
                    if orderBy.isEmpty then some []
                    else orderBy.mapM fun (ord, dir, _) =>
                      match items[ord]? with
                      | some (.col 0 p c, _) =>
                        if absPositions.contains p then some (.col 0 0 (matColName drivePos p c), dir) else none
                      | _ => none
                  let (ordDet, elimSort) : List (Sql.Expr × GraphIR.SortDir) × Bool :=
                    match ordExprs? with
                    | some ordExprs =>
                      let es := !orderBy.isEmpty
                      let od :=
                        if ordExprs.isEmpty then []
                        else
                          let pkTies := sink.primaryKey.filter fun pk =>
                            pk != sinkKeyName && baseSinkCols.any (·.name == pk) &&
                            !ordExprs.any (fun (e, _) => match e with | .col 0 0 c => c == pk | _ => false)
                          ordExprs ++ pkTies.map fun pk => (Sql.Expr.col 0 0 pk, GraphIR.SortDir.asc)
                      (od, es)
                    | none => ([], false)
                  -- Guard 2: PostgreSQL buffer + TOAST + unroll CPU cost model.
                  let keyTbl := match absorbedTbls.find? (fun (q : Nat × String) => q.1 == bp) with
                    | some (_, t) => t
                    | none => ""
                  let avgK : Float :=
                    match stats.colMultiplicity? m keyTbl bKeyCol with
                    | some (avg, _) => if avg > 1.0 then avg else 1.0
                    | none => 8.0
                  let rowBytes : Float := nonKeyCols.foldl (fun acc c => acc + estColBytes c) 0.0
                  let jsonBytes : Float := avgK * (rowBytes + 8.0 * nonKeyCols.length.toFloat)
                  let toastBufs : Float :=
                    if jsonBytes <= 2000.0 then 0.0
                    else 3.0 + 2.0 * Float.ceil ((0.6 * jsonBytes) / 2000.0)
                  let flatCost : Float := 3.0 + avgK + (if elimSort then 1.5 * avgK else 0.0)
                  let rollupCost : Float := 4.0 + toastBufs + 0.15 * avgK * nonKeyCols.length.toFloat
                  if jsonBytes <= 2000.0 && rollupCost < flatCost then
                    some (sinkKeyName, nonKeyCols, ordDet, elimSort)
                  else none
                else none
        let sinkPkProjected : Bool :=
          !sink.primaryKey.isEmpty &&
          sink.primaryKey.all fun pkCol =>
            items.any fun (e, _) =>
              match e with
              | .col 0 p c => absPositions.contains p && matColName drivePos p c == pkCol
              | _ => false
        match keyed1NRollup? with
        | some (sinkKeyName, nonKeyCols, ordDet, elimSort) =>
          let keyColSpec := (baseSinkCols.find? (·.name == sinkKeyName)).getD
            { name := sinkKeyName, type := .int64, nullable := false }
          let guardedProj := FlinkPlan.filter (.isNotNull (.col 0 0 sinkKeyName)) rawProjFp
          let udtName := s!"{cfg.sinkTable}_item_t"
          let objFields := nonKeyCols.map fun col => (col.name, col.type, Sql.Expr.col 0 0 col.name)
          let udtFields := nonKeyCols.map fun col => (col.name, col.type)
          let aggPlan : FlinkPlan := .upsertAgg guardedProj
            [(.col 0 0 sinkKeyName, sinkKeyName)]
            [(.rowArrayAgg udtName objFields ordDet, "__udt_items")]
          let rollupSinkCols : List Column := [
            { keyColSpec with nullable := false },
            { name := "__udt_items", type := .jsonb, nullable := true, sqlType := some s!"{udtName}[]" }
          ]
          let rollupSink : SinkSpec := {
            tableName := cfg.sinkTable
            columns := rollupSinkCols
            primaryKey := [sinkKeyName]
            eventTimeCol := none
            changelog := .upsert [sinkKeyName]
            udtTypes := [(udtName, udtFields)]
          }
          let rewriteRollupPg (e : Sql.Expr) : Sql.Expr :=
            rewriteLevel0Expr (fun p c =>
              if absPositions.contains p then
                let mName := matColName drivePos p c
                if mName == sinkKeyName then .col 0 0 sinkKeyName
                else .col 0 1 mName
              else .col 0 p c) e
          let pgFroms : List Sql.From := [
            .item (.table cfg.sinkTable),
            .item (.unnest (.fn "__pg_tvf" [.lit (.string "unnest"), .col 0 0 "__udt_items"]))
          ]
          let pgItems := items.map fun (e, n) => (rewriteRollupPg e, n)
          let pgFilter := remFilters.map rewriteRollupPg
          let pgDistinct := if distinct && sinkPkProjected then false else distinct
          let pgOrderBy := if elimSort then [] else orderBy
          let pgSelect : Sql.Select :=
            .mk pgDistinct pgItems pgFroms pgFilter none pgOrderBy offset limit
          { flink := some (aggPlan, rollupSink), postgres := pgSelect }
        | none =>
        -- Opt-in wire-format 1:N scalar array rollup (`cfg.wireRollup = true`, e.g. BSBM Q2):
        -- When `drivePos` is 1:1 with the parameter-bound key `bKeyCol` (`driveSm.primaryKey == [bKeyCol]`),
        -- `sink` is 1:N (`sink.primaryKey.length > 1`), and `items` projects exactly 1 scalar column
        -- from a joined table (`p != drivePos`), roll up that child column via `ARRAY_AGG` into a
        -- 1-row-per-parent sink (`PRIMARY KEY (bKeyCol)`) so the client expands the array in memory
        -- instead of repeating wide parent columns 20x over TCP!
        let wireArrayRollup? : Option (String × Nat × String × String × Ty) :=
          if !cfg.wireRollup || topNOrd?.isSome || !remFroms.isEmpty || groupBy.isSome || !orderBy.isEmpty || limit.isSome || offset != 0 then none
          else
            match boundEqs.find? (fun (bp, bKeyCol, _) => bp == drivePos && driveSm.primaryKey == [bKeyCol]) with
            | none => none
            | some (_, bKeyCol, _) =>
              if sink.primaryKey.length <= 1 then none
              else
                let nonDriveItemCols : List (Nat × String) :=
                  dedupList ((items.flatMap fun (e, _) => collectLevel0Cols e).filter fun (p, _) => p != drivePos)
                let remFilterUsesNonDrive : Bool :=
                  (remFilters.flatMap collectLevel0Cols).any fun (p, _) => p != drivePos
                match nonDriveItemCols, remFilterUsesNonDrive with
                | [(cp, cc)], false =>
                  let childMc := matColName drivePos cp cc
                  match baseSinkCols.find? (·.name == childMc) with
                  | some colSpec =>
                    match colSpec.type with
                    | .list _ | .jsonb => none
                    | scalarTy => some (bKeyCol, cp, cc, childMc, scalarTy)
                  | none => none
                | _, _ => none
        match wireArrayRollup? with
        | some (bKeyCol, cp, cc, childMc, scalarTy) =>
          let arrColName := s!"__arr_{cc}"
          let driveKeepCols := dedupList (bKeyCol :: ((items.flatMap fun (e, _) => collectLevel0Cols e).filterMap fun (p, c) =>
            if p == drivePos then some c else none))
          let grpKeys := driveKeepCols.map fun c => (Sql.Expr.col 0 0 c, c)
          let guardedProj := FlinkPlan.filter (.isNotNull (.col 0 0 bKeyCol)) rawProjFp
          let aggPlan : FlinkPlan := .upsertAgg guardedProj grpKeys [(.arrayAgg (.col 0 0 childMc), arrColName)]
          let driveColSpecs : List Column := driveKeepCols.map fun c =>
            let base := (baseSinkCols.find? (·.name == c)).getD { name := c, type := .text, nullable := true }
            if c == bKeyCol then { base with nullable := false } else base
          let arrSinkCols : List Column := driveColSpecs ++ [{ name := arrColName, type := .list scalarTy, nullable := true }]
          let arrSink : SinkSpec := {
            tableName := cfg.sinkTable
            columns := arrSinkCols
            primaryKey := [bKeyCol]
            eventTimeCol := none
            changelog := .upsert [bKeyCol]
          }
          let rewriteWirePg (e : Sql.Expr) : Sql.Expr :=
            rewriteLevel0Expr (fun p c =>
              if p == cp && c == cc then .col 0 0 arrColName
              else .col 0 0 (matColName drivePos p c)) e
          let pgItems := items.map fun (e, n) =>
            let e' := rewriteWirePg e
            let n' := match e with
              | .col 0 p c => if p == cp && c == cc then arrColName else n
              | _ => n
            (e', n')
          let pgFilter := remFilters.map rewriteWirePg
          let pgSelect : Sql.Select :=
            .mk false pgItems [.item (.table cfg.sinkTable)] pgFilter none [] offset none
          { flink := some (aggPlan, arrSink), postgres := pgSelect }
        | none =>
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
        let basePgItems := items.map fun (e, n) => (rewritePg e, n)
        let pgFilter := remFilters.map rewritePg
        let pgGroupBy := groupBy.map fun ks => ks.map rewritePg
        -- For partitioned Top-N sinks (`PK (partCols..., __rn)`), rewrite `ORDER BY` to
        -- `ORDER BY t0_0.__rn ASC` (and drop `LIMIT`) so PostgreSQL serves the Top-K via a
        -- pure PK Index Scan with ZERO `Sort`, ZERO `LATERAL`, and ZERO JSONB/TOAST!
        let (pgItems, pgOrderBy, pgLimit) :=
          if topNOrd?.isSome && remFroms.isEmpty && groupBy.isNone && offset == 0 then
            (basePgItems ++ [(.col 0 0 "__rn", "__ord_rn")],
             [(basePgItems.length, GraphIR.SortDir.asc, GraphIR.NullsOrder.last)],
             none)
          else
            (basePgItems, orderBy, limit)
        -- Drop redundant `DISTINCT` when querying a single sink whose full PK is projected.
        let pgDistinct := if distinct && remFroms.isEmpty && groupBy.isNone && sinkPkProjected then false else distinct
        let pgSelect : Sql.Select :=
          .mk pgDistinct pgItems pgFroms pgFilter pgGroupBy pgOrderBy offset pgLimit
        { flink := some (flinkPlan, sink), postgres := pgSelect }

/-- Same-parameter equality transitivity (`col1 = $k ∧ col2 = $k ⇔ col1 = $k ∧ col1 = col2`):
when two columns are equated to the exact same parameter `$k` in `WHERE`, replacing the
second `col2 = $k` with the implied join equality `col1 = col2` is 3VL-exact and turns
cross-joins / multi-key partitions (e.g. BSBM Q5 `po.nr = $1 AND pfp2.product = $1`) into
equi-joins with a single partition key. -/
private def inferSameParamEqualities : Sql.Select → Sql.Select
  | .mk d items froms filter grp ord off lim =>
    let rec flattenAnds : Sql.Expr → List Sql.Expr
      | .and a b => flattenAnds a ++ flattenAnds b
      | e => [e]
    let flatFilter := filter.flatMap flattenAnds
    let extractColParam (e : Sql.Expr) : Option (Nat × String × String) :=
      match e with
      | .cmp .eq (.col 0 p c) (.fn "__pg_param" [_, .lit (.string k), _]) => some (p, c, k)
      | .cmp .eq (.fn "__pg_param" [_, .lit (.string k), _]) (.col 0 p c) => some (p, c, k)
      | _ => none
    let (_, revFilter) := flatFilter.foldl (fun (st : List (String × Nat × String) × List Sql.Expr) pred =>
      let (seen, acc) := st
      match extractColParam pred with
      | some (p, c, k) =>
        match seen.find? (fun (k', _, _) => k' == k) with
        | some (_, p0, c0) =>
          if p0 == p && c0 == c then (seen, acc)
          else (seen, .cmp .eq (.col 0 p0 c0) (.col 0 p c) :: acc)
        | none => ((k, p, c) :: seen, pred :: acc)
      | none => (seen, pred :: acc)) ([], [])
    .mk d items froms revFilter.reverse grp ord off lim
  | other => other

/-- Recognize PostgreSQL `DISTINCT ON (k1, ...) ... ORDER BY k1, ..., ts [DESC|ASC]`
(lowered by `PgLower` as `SELECT outCols FROM (SELECT outCols, __pg_win("row_number", partKeys, ordExprs, ordDirs) AS __don_rn FROM t ...) WHERE __don_rn = 1`)
and compile directly into Flink's Stream Deduplication operator (`FlinkPlan.dedup`,
1 row per key in RocksDB state)! -/
private def trySplitDistinctOn (cfg : SplitConfig) (m : Mapping) (q : Sql.Select) : Option SplitPlan :=
  let extracted? : Option (String × List (Sql.Expr × String) × List (Sql.Expr × String) × List Sql.Expr × List Sql.Expr × List Sql.Expr × List Sql.Expr × Nat × Option Nat) :=
    match q with
    | .mk false outerItems [.item (.derived (.mk false innerItems [.item (.table tbl)] innerFilter none [] 0 none))]
          [.cmp .eq (.col 0 0 "__don_rn") (.lit (.int 1))] none [] offset limit =>
      match innerItems.reverse with
      | (.fn "__pg_win" [.lit (.string "row_number"), .array partKeys, .array ordExprs, .array ordDirs], "__don_rn") :: revBaseItems =>
        some (tbl, revBaseItems.reverse, outerItems, innerFilter, partKeys, ordExprs, ordDirs, offset, limit)
      | _ => none
    | .mk false items [.item (.table tbl)] filters none [] offset limit =>
      let isDonWin : Sql.Expr → Option (List Sql.Expr × List Sql.Expr × List Sql.Expr)
        | .cmp .eq (.fn "__pg_win" [.lit (.string "row_number"), .array partKeys, .array ordExprs, .array ordDirs]) (.lit (.int 1)) =>
          some (partKeys, ordExprs, ordDirs)
        | _ => none
      let rec findDon (acc : List Sql.Expr) : List Sql.Expr → Option (List Sql.Expr × List Sql.Expr × List Sql.Expr × List Sql.Expr)
        | [] => none
        | e :: es =>
          match isDonWin e with
          | some (pk, oe, od) => some (pk, oe, od, acc.reverse ++ es)
          | none => findDon (e :: acc) es
      match findDon [] filters with
      | some (partKeys, ordExprs, ordDirs, otherFilters) =>
        let outerItems := items.map fun (_, n) => (.col 0 0 n, n)
        some (tbl, items, outerItems, otherFilters, partKeys, ordExprs, ordDirs, offset, limit)
      | none => none
    | _ => none
  match extracted? with
  | none => none
  | some (tbl, baseItems, outerItems, innerFilter, partKeys, ordExprs, ordDirs, offset, limit) =>
    let sm := tableStreamMeta m tbl
    if sm.kind == .static || sm.primaryKey.isEmpty then none else
    let partCols? := partKeys.mapM fun e => match e with | .col 0 0 c => some c | _ => none
    let ordPairs := ordExprs.zip ordDirs
    let timeOrd? := (ordPairs.reverse.find? fun (e, _) =>
      match e with
      | .col 0 0 c => !(partCols?.getD []).contains c
      | _ => false).orElse (fun () => ordPairs.reverse.head?)
    match partCols?, timeOrd? with
    | some pCols, some (.col 0 0 timeCol, .lit (.string dirStr)) =>
      if pCols.isEmpty then none else
      let keepLast := dirStr.toLower.startsWith "desc"
      let baseScan : FlinkPlan := innerFilter.foldl (fun acc p => .filter p acc) (.scan tbl)
      let dedupPlan := FlinkPlan.dedup baseScan pCols timeCol keepLast
      let projCols? : Option (List ((String × String) × Column)) := baseItems.mapM fun (e, outName) =>
        match e with
        | .col 0 0 c =>
          let (ty, nul) := lookupColSchema m tbl c
          some ((c, outName), { name := outName, type := ty, nullable := nul && !pCols.contains c : Column })
        | _ => none
      match projCols? with
      | some pairs =>
        let projItems := pairs.map fun ((src, dst), _) => (.col 0 0 src, dst)
        let sinkCols := pairs.map (·.2)
        let pkInSink := pCols.all fun pk => sinkCols.any (·.name == pk)
        if !pkInSink then none else
        let fp := FlinkPlan.project projItems dedupPlan
        let sink : SinkSpec := {
          tableName := cfg.sinkTable
          columns := sinkCols
          primaryKey := pCols
          changelog := .upsert pCols
          eventTimeCol := none
        }
        let pgSelect : Sql.Select :=
          .mk false outerItems [.item (.table cfg.sinkTable)] [] none [] offset limit
        some { flink := some (fp, sink), postgres := pgSelect }
      | none => none
    | _, _ => none

/-- Handle `SELECT outerItems FROM (innerAgg WITH GROUP BY) WHERE outerFilter [ORDER BY ...] [LIMIT ...]`
(e.g. PostgreSQL `HAVING`, Cypher `WITH ... WHERE ... RETURN ... ORDER BY ... LIMIT`, and
nested aggregations like Nexmark Q4 `AVG(MAX(price))`) by splitting `innerAgg` into a Flink
`upsertAgg` sink and keeping the outer `HAVING` / `ORDER BY` / `LIMIT` (or outer agg) cleanly
over the materialized sink! -/
private def trySplitDerivedAggWrapper (cfg : SplitConfig) (m : Mapping) (stats : Statistics) :
    Sql.Select → Option SplitPlan
  | .mk outerDist outerItems [.item (.derived innerQ@(.mk false _ _ _ (some _) _ _ _))]
        outerFilter outerGrp outerOrd outerOff outerLim =>
    let spInner := splitSelectCore cfg m (inferSameParamEqualities (flattenDerivedDistinctSelect (pullBatchAnyFromDerived innerQ))) stats
    match spInner.flink with
    | some (fpInner, sinkInner) =>
      -- Rewrite outer query to read directly from the materialized inner query!
      let outerPg : Sql.Select :=
        .mk outerDist outerItems [.item (.derived spInner.postgres)]
          outerFilter outerGrp outerOrd outerOff outerLim
      some { flink := some (fpInner, sinkInner), postgres := outerPg }
    | none => none
  | _ => none

/-- **PK-Unique Join-to-`EXISTS` Rewrite** (100% bag-exact from schema PK):
When an inner join table `cTbl` at `cPos` has a 2-column primary key `(fk, val)`,
is NOT referenced in `SELECT` / `ORDER BY` / `GROUP BY`, and appears in `WHERE` ONLY in:
  1. an equi-join `cPos.fk = pPos.pCol` (`pPos ≠ cPos`), and
  2. a constant/parameter equality `cPos.val = paramExpr` (`exprHasNoCols paramExpr`),
then each `pPos` row matches AT MOST 1 row in `cTbl`. Replacing the join with
`EXISTS (SELECT 1 FROM cTbl WHERE cTbl.fk = pPos.pCol AND cTbl.val = paramExpr)` is
unconditionally bag-exact and lets `stream.child-array-agg-rollup` absorb it into the
shared parent sink (e.g., unifying BSBM Q3 onto `bsbm_mat_0` with Q1 & Q4!). -/
private partial def rewritePkUniqueJoinToExists (m : Mapping) : Sql.Select → Sql.Select
  | q@(.mk d items froms filter none ord off lim) =>
    let allSimpleTables := froms.length >= 2 && froms.all fun f => match f with | .item (.table _) => true | _ => false
    if !allSimpleTables then q
    else
      let flatFilter := filter.flatMap splitConjuncts
      let itemCols := items.flatMap fun (e, _) => collectLevel0Cols e
      let cand? : Option (Nat × String × Nat × String × String × String × Sql.Expr × List Sql.Expr) :=
        (List.range froms.length).findSome? fun cPos =>
          match froms[cPos]? with
          | some (Sql.From.item (Sql.Item.table cTbl)) =>
            let sm := tableStreamMeta m cTbl
            match sm.primaryKey with
            | [pk1, pk2] =>
              if itemCols.any (·.1 == cPos) then none
              else
                let (usesC, otherPreds) := flatFilter.partition fun e =>
                  (collectLevel0Cols e).any (·.1 == cPos)
                match usesC with
                | [e1, e2] =>
                  let matchJoin : Sql.Expr → Option (String × Nat × String)
                    | .cmp .eq (.col 0 p1 c1) (.col 0 p2 c2) =>
                      if p1 == cPos && p2 != cPos then some (c1, p2, c2)
                      else if p2 == cPos && p1 != cPos then some (c2, p1, c1)
                      else none
                    | _ => none
                  let matchParam : Sql.Expr → Option (String × Sql.Expr)
                    | .cmp .eq (.col 0 p1 c1) rhs => if p1 == cPos && exprHasNoCols rhs then some (c1, rhs) else none
                    | .cmp .eq lhs (.col 0 p1 c1) => if p1 == cPos && exprHasNoCols lhs then some (c1, lhs) else none
                    | _ => none
                  let pair? :=
                    match matchJoin e1, matchParam e2 with
                    | some (fk, pPos, pCol), some (val, pe) => some (fk, pPos, pCol, val, pe)
                    | _, _ =>
                      match matchJoin e2, matchParam e1 with
                      | some (fk, pPos, pCol), some (val, pe) => some (fk, pPos, pCol, val, pe)
                      | _, _ => none
                  match pair? with
                  | some (fk, pPos, pCol, val, pe) =>
                    if (fk == pk1 && val == pk2) || (fk == pk2 && val == pk1) then
                      some (cPos, cTbl, pPos, pCol, fk, val, pe, otherPreds)
                    else none
                  | none => none
                | _ => none
            | _ => none
          | _ => none
      match cand? with
      | none => q
      | some (cPos, cTbl, pPos, pCol, fk, val, pe, otherPreds) =>
        let shiftPos (p : Nat) : Nat := if p > cPos then p - 1 else p
        let rec shiftExpr : Sql.Expr → Sql.Expr
          | .col 0 p c => .col 0 (shiftPos p) c
          | .col l p c => .col l p c
          | .lit v => .lit v
          | .cmp op a b => .cmp op (shiftExpr a) (shiftExpr b)
          | .arith op a b => .arith op (shiftExpr a) (shiftExpr b)
          | .and a b => .and (shiftExpr a) (shiftExpr b)
          | .or a b => .or (shiftExpr a) (shiftExpr b)
          | .not a => .not (shiftExpr a)
          | .isNull a => .isNull (shiftExpr a)
          | .isNotNull a => .isNotNull (shiftExpr a)
          | .caseWhen arms el => .caseWhen (arms.map fun (c, v) => (shiftExpr c, shiftExpr v)) (shiftExpr el)
          | .size a => .size (shiftExpr a)
          | .abs a => .abs (shiftExpr a)
          | .strPred op a b => .strPred op (shiftExpr a) (shiftExpr b)
          | .fn n args => .fn n (args.map shiftExpr)
          | .array args => .array (args.map shiftExpr)
          | .exists (.mk sd si sf sfl sg so soff slim) =>
            .exists (.mk sd (si.map fun (e, n) => (shiftExpr e, n)) sf (sfl.map shiftExpr) sg so soff slim)
          | .sub (.mk sd si sf sfl sg so soff slim) =>
            .sub (.mk sd (si.map fun (e, n) => (shiftExpr e, n)) sf (sfl.map shiftExpr) sg so soff slim)
          | e => e
        let newFroms := froms.eraseIdx cPos
        let newItems := items.map fun (e, n) => (shiftExpr e, n)
        let pPos' := shiftPos pPos
        let existsPred : Sql.Expr :=
          .exists (.mk false [(.lit (.int 1), "_one")] [.item (.table cTbl)]
            [.cmp .eq (.col 1 0 fk) (.col 0 pPos' pCol), .cmp .eq (.col 1 0 val) pe] none [] 0 none)
        let newFilter := otherPreds.map shiftExpr ++ [existsPred]
        rewritePkUniqueJoinToExists m (.mk d newItems newFroms newFilter none ord off lim)
  | other => other

/-- Split a `Sql.Select` into a Flink SQL continuous query + sink DDL + residual PostgreSQL query.
Handles `DISTINCT ON` → Flink Stream Deduplication, `HAVING` / derived-agg wrappers,
`= ANY($ids)` batch-filter pull-up, derived `DISTINCT` flattening, PK-unique join-to-EXISTS,
and same-parameter equality transitivity. -/
def splitSelect (cfg : SplitConfig) (m : Mapping) (q : Sql.Select) (stats : Statistics := {}) : SplitPlan :=
  match trySplitDistinctOn cfg m q with
  | some sp => sp
  | none =>
    match trySplitDerivedAggWrapper cfg m stats q with
    | some sp => sp
    | none =>
      splitSelectCore cfg m (rewritePkUniqueJoinToExists m (inferSameParamEqualities (flattenDerivedDistinctSelect (pullBatchAnyFromDerived q)))) stats

end CypherLean.Materialize
