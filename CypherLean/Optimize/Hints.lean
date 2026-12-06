import CypherLean.Statistics
import CypherLean.Optimize.Cost
import CypherLean.Render
import CypherLean.Materialize.FlinkIR

/-!
# PostgreSQL (`pg_hint_plan`) and Flink SQL (`/*+ ... */`) Optimizer Hints

This module models optimizer hints for PostgreSQL (`pg_hint_plan`) and Apache
Flink SQL (`/*+ ... */`), provides statistics-driven hint selection using
`Statistics` and `Cost.Scope`, and wraps `Sql.Query` in `HintedQuery` so that
attaching hints never alters query semantics (`attachPgHints_eval_eq`).

Table aliases for top-level PostgreSQL `SELECT` queries follow `Render.lean`'s
naming convention (`t0_0`, `t0_1`, ... for level 0, position `pos`).
-/

namespace CypherLean.Optimize.Hints

open CypherLean

/-! ## PostgreSQL `pg_hint_plan` Hints -/

/-- A single `pg_hint_plan` optimizer hint for PostgreSQL. -/
inductive PgHint where
  /-- Force a hash join across `tables`: `HashJoin(t0_0 t0_1)`. -/
  | hashJoin (tables : List String)
  /-- Force a nested-loop join across `tables`: `NestLoop(t0_0 t0_1)`. -/
  | nestLoop (tables : List String)
  /-- Force a merge join across `tables`: `MergeJoin(t0_0 t0_1)`. -/
  | mergeJoin (tables : List String)
  /-- Forbid a hash join across `tables`: `NoHashJoin(t0_0 t0_1)`. -/
  | noHashJoin (tables : List String)
  /-- Forbid a nested-loop join across `tables`: `NoNestLoop(t0_0 t0_1)`. -/
  | noNestLoop (tables : List String)
  /-- Forbid a merge join across `tables`: `NoMergeJoin(t0_0 t0_1)`. -/
  | noMergeJoin (tables : List String)
  /-- Force join order across `order`: `Leading((t0_0 t0_1 ...))`. -/
  | leading (order : List String)
  /-- Force a bushy join tree across `aliases`: `Leading(((t0_0 t0_1) (t0_2 t0_3)))`. -/
  | leadingTree (tree : Cost.JoinTree) (aliases : List String)
  /-- Force a sequential scan on `table`: `SeqScan(t0_0)`. -/
  | seqScan (table : String)
  /-- Force an index scan on `table`, optionally naming an index: `IndexScan(t0_0 [idx])`. -/
  | indexScan (table : String) (index? : Option String := none)
  /-- Force an index-only scan on `table`, optionally naming an index: `IndexOnlyScan(t0_0 [idx])`. -/
  | indexOnlyScan (table : String) (index? : Option String := none)
  /-- Override row-count estimate: `Rows(t0_0 t0_1 #100)`. -/
  | rows (tables : List String) (op : String) (val : Nat)
  /-- Request parallel workers for `table`: `Parallel(t0_0 4)`. -/
  | parallel (table : String) (workers : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Render a `Cost.JoinTree` as a nested `pg_hint_plan` join-order expression,
e.g. `((t0_0 t0_1) (t0_2 t0_3))`. -/
def renderJoinTree (aliases : List String) : Cost.JoinTree → String
  | .leaf i => aliases.getD i s!"t0_{i}"
  | .node l r => s!"({renderJoinTree aliases l} {renderJoinTree aliases r})"

/-- Render one `PgHint` in `pg_hint_plan` syntax. -/
def renderPgHint : PgHint → String
  | .hashJoin tables => s!"HashJoin({String.intercalate " " tables})"
  | .nestLoop tables => s!"NestLoop({String.intercalate " " tables})"
  | .mergeJoin tables => s!"MergeJoin({String.intercalate " " tables})"
  | .noHashJoin tables => s!"NoHashJoin({String.intercalate " " tables})"
  | .noNestLoop tables => s!"NoNestLoop({String.intercalate " " tables})"
  | .noMergeJoin tables => s!"NoMergeJoin({String.intercalate " " tables})"
  | .leading order => s!"Leading(({String.intercalate " " order}))"
  | .leadingTree tree aliases => s!"Leading({renderJoinTree aliases tree})"
  | .seqScan table => s!"SeqScan({table})"
  | .indexScan table none => s!"IndexScan({table})"
  | .indexScan table (some idx) => s!"IndexScan({table} {idx})"
  | .indexOnlyScan table none => s!"IndexOnlyScan({table})"
  | .indexOnlyScan table (some idx) => s!"IndexOnlyScan({table} {idx})"
  | .rows tables op val => s!"Rows({String.intercalate " " tables} {op}{val})"
  | .parallel table workers => s!"Parallel({table} {workers})"

/-- Render a `pg_hint_plan` comment block (`/*+ ... */\n`), or `""` when empty. -/
def renderPgHintBlock (hints : List PgHint) : String :=
  if hints.isEmpty then ""
  else "/*+ " ++ String.intercalate " " (hints.map renderPgHint) ++ " */\n"

theorem renderPgHintBlock_nil : renderPgHintBlock [] = "" := rfl

/-! ## Flink SQL Optimizer Hints -/

/-- A single Flink SQL query/join/state optimizer hint (`/*+ ... */`). -/
inductive FlinkHint where
  /-- Broadcast join hint: `BROADCAST(t1)`. -/
  | broadcast (tables : List String)
  /-- Shuffle hash join hint: `SHUFFLE_HASH(t1)`. -/
  | shuffleHash (tables : List String)
  /-- Shuffle merge join hint: `SHUFFLE_MERGE(t1)`. -/
  | shuffleMerge (tables : List String)
  /-- Nested-loop join hint: `NEST_LOOP(t1)`. -/
  | nestLoop (tables : List String)
  /-- Lookup join hint: `LOOKUP('table'='t1', 'async'='true', ...)`. -/
  | lookup
      (table : String)
      (async : Bool := true)
      (retryMaxAttempts : Option Nat := none)
      (cacheType : Option String := none)
  /-- Per-input state TTL hint: `STATE_TTL('t0'='1h', 't1'='1h')`. -/
  | stateTtl (entries : List (String × String))
  /-- Mini-batch aggregation hint: `MINI_BATCH('interval'='5s', 'size'='5000')`. -/
  | miniBatch (interval : String) (size : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Render one `FlinkHint` in Flink SQL hint syntax. -/
def renderFlinkHint : FlinkHint → String
  | .broadcast tables => s!"BROADCAST({String.intercalate ", " tables})"
  | .shuffleHash tables => s!"SHUFFLE_HASH({String.intercalate ", " tables})"
  | .shuffleMerge tables => s!"SHUFFLE_MERGE({String.intercalate ", " tables})"
  | .nestLoop tables => s!"NEST_LOOP({String.intercalate ", " tables})"
  | .lookup table async retryMaxAttempts cacheType =>
    let base := [s!"'table'='{table}'", s!"'async'='{if async then "true" else "false"}'"]
    let retry := match retryMaxAttempts with
      | some n => [s!"'retry-max-attempts'='{n}'"]
      | none => []
    let cache := match cacheType with
      | some ct => [s!"'cache'='{ct}'"]
      | none => []
    s!"LOOKUP({String.intercalate ", " (base ++ retry ++ cache)})"
  | .stateTtl entries =>
    let pairs := entries.map fun (k, v) => s!"'{k}'='{v}'"
    s!"STATE_TTL({String.intercalate ", " pairs})"
  | .miniBatch interval size =>
    s!"MINI_BATCH('interval'='{interval}', 'size'='{size}')"

/-- Render a Flink SQL hint comment (`/*+ ... */`), or `""` when empty. -/
def renderFlinkHintBlock (hints : List FlinkHint) : String :=
  if hints.isEmpty then ""
  else "/*+ " ++ String.intercalate ", " (hints.map renderFlinkHint) ++ " */"

theorem renderFlinkHintBlock_nil : renderFlinkHintBlock [] = "" := rfl

/-! ## Statistics-Driven PostgreSQL Hint Selection -/

/-- Rendered PostgreSQL alias for top-level `FROM` position `pos` (matching `Render.lean`). -/
private def topAlias (pos : Nat) : String := s!"t0_{pos}"

/-- Collect all conjuncts from `filters` plus any `LEFT JOIN ... ON` expressions in `froms`. -/
private def collectConjuncts (froms : List Sql.From) (filters : List Sql.Expr) : List Sql.Expr :=
  let onExprs := froms.filterMap fun
    | .leftJoin _ on => some on
    | .item _ => none
  (filters ++ onExprs).flatMap Sql.flattenAnd

/-- Whether an expression is an equality filter on a single column at `(lvl = 0, pos)`. -/
private def isSingleTableEq (pos : Nat) : Sql.Expr → Bool
  | .cmp .eq (.col 0 p _) (.lit _) | .cmp .eq (.lit _) (.col 0 p _) => p == pos
  | .cmp .eq (.col 0 p _) (.fn "__pg_param" _) | .cmp .eq (.fn "__pg_param" _) (.col 0 p _) => p == pos
  | .fn "__pg_quant" [.col 0 p _, _, .lit (.string "= ANY")] => p == pos
  | _ => false

/-- Extract equi-join key column pairs `(pos, col)` from conjuncts connecting `pos₁` and `pos₂`. -/
private def equiJoinKeys (pos₁ pos₂ : Nat) (conjuncts : List Sql.Expr) : List (Nat × String) :=
  conjuncts.flatMap fun
    | .cmp .eq (.col 0 p₁ c₁) (.col 0 p₂ c₂) =>
      if (p₁ == pos₁ && p₂ == pos₂) || (p₁ == pos₂ && p₂ == pos₁) then
        [(p₁, c₁), (p₂, c₂)]
      else []
    | _ => []

/-- Choose `pg_hint_plan` hints for a top-level `Sql.Select` using `stats` and `m`.
- Emits `indexScan` for large base tables (`≥ 10000` rows) with selective equality filters (`sel ≤ 0.05`),
  and `seqScan` for small (`≤ 500` rows) or unselective (`sel ≥ 0.5`) tables.
- Emits join-algorithm hints (`nestLoop`, `mergeJoin`, or `hashJoin`) for adjacent base-table
  pairs connected by an equi-join predicate.
- Emits `leading` when two or more base tables appear in the top-level `FROM`. -/
def choosePgHints (stats : Statistics) (m : Mapping) (q : Sql.Select) : List PgHint :=
  match q with
  | .unionAll _ _ _ => []
  | .mk _ items froms filters _ orderBy _ _ =>
    let tables := Cost.fromTables froms
    let sc : Cost.Scope := { stats := stats, lvl := 0, tables := tables }
    let conjuncts := collectConjuncts froms filters
    -- Base tables at top-level FROM positions: (pos, tableName, renderedAlias)
    let baseTables : List (Nat × String × String) :=
      (tables.zipIdx).filterMap fun
        | (some tbl, pos) => some (pos, tbl, topAlias pos)
        | (none, _) => none
    -- Single-table selectivity & filtered row estimate for position `pos`
    let tableInfo (pos : Nat) (tbl : String) : Option (Float × Float × Bool) := do
      let baseRows ← stats.tableRows? m tbl
      let own := conjuncts.filter fun e =>
        match Cost.colRefs 0 e with
        | some refs => !refs.isEmpty && refs.all (·.1 == pos)
        | none => false
      let sel := (own.map sc.selectivity).foldl (· * ·) 1.0
      let hasEq := own.any (isSingleTableEq pos)
      pure (baseRows, sel, hasEq)
    -- 1. Scan hints
    let scanHints : List PgHint :=
      baseTables.filterMap fun (pos, tbl, al) =>
        match tableInfo pos tbl with
        | some (baseRows, sel, hasEq) =>
          if baseRows >= 10000.0 && hasEq && sel <= 0.05 then
            some (.indexScan al)
          else if baseRows <= 500.0 || sel >= 0.5 then
            some (.seqScan al)
          else
            none
        | none => none
    -- 2. Join algorithm hints for adjacent base table pairs with equi-join predicates
    let orderCols : List (Nat × String) :=
      orderBy.filterMap fun (idx, _, _) =>
        match items[idx]? with
        | some (.col 0 p c, _) => some (p, c)
        | _ => none
    let joinHints : List PgHint :=
      (baseTables.zip baseTables.tail).filterMap fun ((p₁, t₁, a₁), (p₂, t₂, a₂)) =>
        let jKeys := equiJoinKeys p₁ p₂ conjuncts
        if jKeys.isEmpty then
          none
        else
          let orderedOnJoinKey := orderCols.any fun oc => jKeys.contains oc
          match tableInfo p₁ t₁, tableInfo p₂ t₂ with
          | some (r₁, s₁, _), some (r₂, s₂, _) =>
            let f₁ := r₁ * s₁
            let f₂ := r₂ * s₂
            let smaller := min f₁ f₂
            let larger := max f₁ f₂
            if smaller <= 100.0 && larger >= 10000.0 then
              some (.nestLoop [a₁, a₂])
            else if f₁ >= 10000.0 && f₂ >= 10000.0 && orderedOnJoinKey then
              some (.mergeJoin [a₁, a₂])
            else
              some (.hashJoin [a₁, a₂])
          | _, _ =>
            some (.hashJoin [a₁, a₂])
    -- 3. Leading join-order hint when >= 2 base tables
    let leadingHints : List PgHint :=
      if baseTables.length >= 2 then
        [.leading (baseTables.map (·.2.2))]
      else
        []
    scanHints ++ joinHints ++ leadingHints

/-- Choose bushy `pg_hint_plan` hints for a top-level `Sql.Select` using
`Statistics.bushyJoinTree`:
- Emits `indexScan` / `seqScan` scan hints for base tables.
- Emits per-node join-algorithm hints (`nestLoop`, `mergeJoin`, or `hashJoin`)
  for every internal node of the bushy `Cost.JoinTree`.
- Emits a bushy `Leading(((...)))` hint via `PgHint.leadingTree` when two or
  more base tables appear in the top-level `FROM`. -/
def choosePgBushyHints (stats : Statistics) (m : Mapping) (q : Sql.Select) : List PgHint :=
  match q with
  | .unionAll _ _ _ => []
  | .mk _ items froms filters _ orderBy _ _ =>
    let tables := Cost.fromTables froms
    let sc : Cost.Scope := { stats := stats, lvl := 0, tables := tables }
    let conjuncts := collectConjuncts froms filters
    let baseTables : List (Nat × String × String) :=
      (tables.zipIdx).filterMap fun
        | (some tbl, pos) => some (pos, tbl, topAlias pos)
        | (none, _) => none
    let tableInfo (pos : Nat) (tbl : String) : Option (Float × Float × Bool) := do
      let baseRows ← stats.tableRows? m tbl
      let own := conjuncts.filter fun e =>
        match Cost.colRefs 0 e with
        | some refs => !refs.isEmpty && refs.all (·.1 == pos)
        | none => false
      let sel := (own.map sc.selectivity).foldl (· * ·) 1.0
      let hasEq := own.any (isSingleTableEq pos)
      pure (baseRows, sel, hasEq)
    let scanHints : List PgHint :=
      baseTables.filterMap fun (pos, tbl, al) =>
        match tableInfo pos tbl with
        | some (baseRows, sel, hasEq) =>
          if baseRows >= 10000.0 && hasEq && sel <= 0.05 then
            some (.indexScan al)
          else if baseRows <= 500.0 || sel >= 0.5 then
            some (.seqScan al)
          else
            none
        | none => none
    if baseTables.length < 2 then
      scanHints
    else
      let posToIdx (pos : Nat) : Option Nat :=
        (baseTables.zipIdx).findSome? fun ((p, _, _), idx) =>
          if p == pos then some idx else none
      let remappedConjuncts : List Sql.Expr :=
        conjuncts.map fun e =>
          e.mapCols (some 0) (fun l p c =>
            if l == 0 then .col 0 ((posToIdx p).getD p) c else .col l p c) 1
      let site : Sql.JoinSite :=
        { lvl := 0, tables := baseTables.map (·.2.1), filter := remappedConjuncts }
      let tree := stats.bushyJoinTree site
      let aliases := baseTables.map (·.2.2)
      let orderCols : List (Nat × String) :=
        orderBy.filterMap fun (idx, _, _) =>
          match items[idx]? with
          | some (.col 0 p c, _) => some (p, c)
          | _ => none
      let subsetCard (idxs : List Nat) : Option Float := do
        let origPos := idxs.filterMap fun i => baseTables[i]?.map (·.1)
        let rows ← idxs.mapM fun i =>
          match baseTables[i]? with
          | some (pos, tbl, _) => do
            let (r, _, _) ← tableInfo pos tbl
            pure r
          | none => none
        let applies := conjuncts.filter fun e =>
          match Cost.colRefs 0 e with
          | some refs => !refs.isEmpty && refs.all (fun (p, _) => origPos.contains p)
          | none => false
        let sel := (applies.map sc.selectivity).foldl (· * ·) 1.0
        pure (rows.foldl (· * ·) 1.0 * sel)
      let rec nodeJoinHints : Cost.JoinTree → List PgHint
        | .leaf _ => []
        | .node l r =>
          let leftIdxs := l.leaves
          let rightIdxs := r.leaves
          let leftPos := leftIdxs.filterMap fun i => baseTables[i]?.map (·.1)
          let rightPos := rightIdxs.filterMap fun i => baseTables[i]?.map (·.1)
          let nodeAliases := (leftIdxs ++ rightIdxs).map fun i => aliases.getD i (topAlias i)
          let crossKeys : List (Nat × String) :=
            leftPos.flatMap fun p₁ => rightPos.flatMap fun p₂ => equiJoinKeys p₁ p₂ conjuncts
          let orderedOnJoinKey := orderCols.any fun oc => crossKeys.contains oc
          let jHint : PgHint :=
            match subsetCard leftIdxs, subsetCard rightIdxs with
            | some cL, some cR =>
              let smaller := min cL cR
              let larger := max cL cR
              if smaller <= 100.0 && larger >= 10000.0 then
                .nestLoop nodeAliases
              else if cL >= 10000.0 && cR >= 10000.0 && orderedOnJoinKey then
                .mergeJoin nodeAliases
              else
                .hashJoin nodeAliases
            | _, _ => .hashJoin nodeAliases
          nodeJoinHints l ++ nodeJoinHints r ++ [jHint]
      scanHints ++ nodeJoinHints tree ++ [.leadingTree tree aliases]

/-! ## Statistics-Driven Flink SQL Hint Selection -/

/-- Representative source table name of a `FlinkPlan` (for hint targeting). -/
private def planTableName? : Materialize.FlinkPlan → Option String
  | .scan t => some t
  | .filter _ i | .project _ i | .dedup i _ _ _ | .tumbleAgg i _ _ _ _
  | .windowAgg i _ _ _ _ | .upsertAgg i _ _ | .topN i _ _ _ => planTableName? i
  | .temporalJoin _ p _ _ _ _ _ _ _ | .temporalJoinView _ p _ _ _ _ _ _ _ => planTableName? p
  | .intervalJoin _ l _ _ _ _ _ _ _ _ _ _ | .streamJoin _ l _ _ _ _ => planTableName? l

/-- Estimated row count of a `FlinkPlan`, preferring `Statistics` over `StreamMeta`. -/
private def planEstimatedRows? (stats : Statistics) (m : Mapping) :
    Materialize.FlinkPlan → Option Float
  | .scan t => stats.tableRows? m t
  | .filter _ i | .project _ i | .dedup i _ _ _ | .topN i _ _ _ => planEstimatedRows? stats m i
  | .temporalJoin _ p _ _ _ _ _ _ _ | .temporalJoinView _ p _ _ _ _ _ _ _ =>
    planEstimatedRows? stats m p
  | p => (p.estimatedRows m).map (·.toFloat)

/-- Format a millisecond duration as a compact Flink SQL duration string (e.g. `1h`, `30s`). -/
private def formatTtlMs (ms : Nat) : String :=
  if ms >= 86400000 && ms % 86400000 == 0 then s!"{ms / 86400000}d"
  else if ms >= 3600000 && ms % 3600000 == 0 then s!"{ms / 3600000}h"
  else if ms >= 60000 && ms % 60000 == 0 then s!"{ms / 60000}min"
  else if ms >= 1000 && ms % 1000 == 0 then s!"{ms / 1000}s"
  else s!"{ms}ms"

/-- Choose Flink SQL optimizer hints (`BROADCAST`, `SHUFFLE_HASH`, `LOOKUP`, `STATE_TTL`)
by walking a `Materialize.FlinkPlan` using `stats` and `m`. -/
def chooseFlinkHints (stats : Statistics) (m : Mapping) : Materialize.FlinkPlan → List FlinkHint
  | .scan _ => []
  | .filter _ i | .project _ i | .dedup i _ _ _ | .tumbleAgg i _ _ _ _
  | .windowAgg i _ _ _ _ | .topN i _ _ _ =>
    chooseFlinkHints stats m i
  | .streamJoin _ l r _ _ _ =>
    let leftHints := chooseFlinkHints stats m l
    let rightHints := chooseFlinkHints stats m r
    let leftTbl := (planTableName? l).getD "l"
    let rightTbl := (planTableName? r).getD "r"
    let joinHint : FlinkHint :=
      match planEstimatedRows? stats m r with
      | some rows => if rows <= 10000.0 then .broadcast [rightTbl] else .shuffleHash [rightTbl]
      | none => .shuffleHash [rightTbl]
    let ttlEntries : List (String × String) :=
      (match Materialize.joinSideTtl m l with
        | some (some ms) => [(leftTbl, formatTtlMs ms)]
        | _ => []) ++
      (match Materialize.joinSideTtl m r with
        | some (some ms) => [(rightTbl, formatTtlMs ms)]
        | _ => [])
    let ttlHints : List FlinkHint :=
      if ttlEntries.isEmpty then [] else [.stateTtl ttlEntries]
    leftHints ++ rightHints ++ [joinHint] ++ ttlHints
  | .intervalJoin _ l r _ _ _ _ _ _ _ _ _ =>
    let leftHints := chooseFlinkHints stats m l
    let rightHints := chooseFlinkHints stats m r
    let rightTbl := (planTableName? r).getD "r"
    let joinHint : FlinkHint :=
      match planEstimatedRows? stats m r with
      | some rows => if rows <= 10000.0 then .broadcast [rightTbl] else .shuffleHash [rightTbl]
      | none => .shuffleHash [rightTbl]
    leftHints ++ rightHints ++ [joinHint]
  | .temporalJoin _ probe buildTable _ _ _ _ _ _ =>
    let probeHints := chooseFlinkHints stats m probe
    let isSmall := (stats.tableRows? m buildTable).any (· <= 10000.0)
    let lookupHints : List FlinkHint :=
      if Materialize.isVersionedTable m buildTable || isSmall then
        [.lookup buildTable true none (some "PARTIAL")]
      else
        []
    probeHints ++ lookupHints
  | .temporalJoinView _ probe build _ _ _ _ _ _ =>
    let probeHints := chooseFlinkHints stats m probe
    let buildHints := chooseFlinkHints stats m build
    let lookupHints : List FlinkHint :=
      match planTableName? build with
      | some bt =>
        if (planEstimatedRows? stats m build).any (· <= 10000.0) then
          [.lookup bt true none (some "PARTIAL")]
        else []
      | none => []
    probeHints ++ buildHints ++ lookupHints
  | .upsertAgg input _ _ =>
    let inputHints := chooseFlinkHints stats m input
    let ttlHints : List FlinkHint :=
      match Materialize.joinSideTtl m input with
      | some (some ms) =>
        [.stateTtl [((planTableName? input).getD "input", formatTtlMs ms)]]
      | _ => []
    inputHints ++ ttlHints

/-! ## Hinted Query Wrapper and Semantic Preservation -/

/-- A `Sql.Query` paired with optional PostgreSQL and Flink SQL optimizer hints.
Hints are purely physical/planner directives and do not alter query semantics. -/
structure HintedQuery where
  query : Sql.Query
  pgHints : List PgHint := []
  flinkHints : List FlinkHint := []

/-- Attach statistics-driven `pg_hint_plan` hints to a `Sql.Query` without modifying it. -/
def attachPgHints (stats : Statistics) (m : Mapping) (q : Sql.Query) : HintedQuery :=
  { query := q, pgHints := choosePgHints stats m q }

/-- Render a `HintedQuery` to PostgreSQL SQL, prepending its `pg_hint_plan` comment block. -/
def renderPostgresHinted (m : Mapping) (hq : HintedQuery) : Except String String := do
  let sql ← Sql.renderPostgres m hq.query
  pure (renderPgHintBlock hq.pgHints ++ sql)

/-- Attaching PostgreSQL optimizer hints preserves exact query evaluation semantics. -/
theorem attachPgHints_eval_eq {α : Type} [Scalar α] [DecidableEq α]
    (stats : Statistics) (m : Mapping) (db : Tables α) (q : Sql.Query) :
    Sql.evalQuery db (attachPgHints stats m q).query = Sql.evalQuery db q :=
  rfl

end CypherLean.Optimize.Hints
