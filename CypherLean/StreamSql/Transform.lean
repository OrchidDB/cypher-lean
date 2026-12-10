import CypherLean.StreamSql.IR

/-!
# De-Event-Streaming & Bidirectional Flink ↔ Spark ↔ PostgreSQL Transformations

Transforms `CypherLean.StreamSql.IR` scripts and queries between streaming Flink SQL
and batch Spark SQL / PostgreSQL:

1. **De-Event-Streaming (`deStreamScript`, `deStreamQuery`)**:
   - Extracts table metadata (`WATERMARK`, `PRIMARY KEY`, `PROCTIME()` columns) from DDL
   - Strips streaming DDL constructs (`WATERMARK`, `PROCTIME()`, `METADATA`, Kafka connectors)
   - Rewrites Windowing TVFs (`TUMBLE`, `HOP`, `CUMULATE`, `SESSION`) to pure batch SQL
   - Rewrites legacy group windows (`GROUP BY TUMBLE(...)`, `TUMBLE_START`, `HOP_END`, ...)
   - Rewrites `FOR SYSTEM_TIME AS OF` temporal joins to batch as-of joins (or dimension joins for `PROCTIME`)
   - Rewrites `MATCH_RECOGNIZE` CEP clauses to batch SQL window-function queries
   - Rewrites `PROCTIME()`, `CURRENT_WATERMARK(...)`, streaming hints, and dialect functions
   - Optionally converts deduplication subqueries to Spark `QUALIFY`

2. **Streamification (`sparkToFlinkScript`, `sparkToFlinkQuery`)**:
   - Rewrites Spark `QUALIFY` to Flink-compatible subqueries
   - Rewrites Spark `window(ts, size [, slide])` to Flink `TUMBLE` / `HOP` Windowing TVFs
   - Rewrites Spark `LATERAL VIEW [OUTER] explode(...)` to Flink `UNNEST(...)`
   - Converts Spark `CREATE TABLE ... USING ...` to Flink `CREATE TABLE ... WITH (...)`
     with optional `WATERMARK` injection
   - Normalizes Spark functions (`NVL`, `RLIKE`, `concat_ws(sep, collect_list(x))`) to Flink SQL
-/

namespace CypherLean.StreamSql.Transform

open CypherLean.StreamSql

/-! ## Configuration & Table Metadata Catalog -/

inductive DedupMode where
  | subquery
  | qualify
  deriving BEq, Repr, DecidableEq, Inhabited

/-- Configuration for de-event-streaming Flink SQL to batch Spark SQL / PostgreSQL. -/
structure DeStreamConfig where
  target : Dialect := .spark
  /-- Optional batch snapshot cutoff timestamp (e.g. `"2026-01-01 00:00:00"`).
  When set, adds `ts <= TIMESTAMP '...'` predicates to window/stream scans and replaces `CURRENT_WATERMARK`. -/
  watermarkCutoff? : Option String := none
  /-- Explicit table → version timestamp column overrides for `FOR SYSTEM_TIME AS OF`. -/
  versionCols : List (String × String) := []
  /-- Strip Flink-only streaming hints (`STATE_TTL`, `LOOKUP`, `MINI_BATCH`, etc.). -/
  stripStreamingHints : Bool := true
  /-- Strip streaming connector `WITH (...)` options in `CREATE TABLE`. -/
  stripConnectorOptions : Bool := true
  /-- Default batch format for Spark `CREATE TABLE ... USING <fmt>`. -/
  batchTableFormat : String := "parquet"
  /-- Emit Spark `QUALIFY` for `ROW_NUMBER() = 1` deduplication when targeting Spark. -/
  dedupMode : DedupMode := .subquery
  deriving Repr, Inhabited

/-- Configuration for converting Spark SQL to Flink SQL. -/
structure StreamifyConfig where
  /-- Default Flink connector for converted `CREATE TABLE` DDLs. -/
  defaultConnector : String := "filesystem"
  /-- Optional `(tableName, eventTimeCol, boundedOutOfOrderness)` watermark specs to inject. -/
  watermarks : List (String × String × IntervalLit) := []
  deriving Repr, Inhabited

/-- Metadata collected from `CREATE TABLE` statements in a script. -/
structure TableMeta where
  name : String
  watermarkCol? : Option String := none
  primaryKey : List String := []
  proctimeCols : List String := []
  deriving Repr, Inhabited

abbrev StreamCatalog := List TableMeta

def extractCatalog (script : Script) : StreamCatalog :=
  script.filterMap fun
    | .createTable ct =>
      let procCols := ct.columns.filterMap fun
        | .computed n .proctime => some n
        | _ => none
      some {
        name := ct.name
        watermarkCol? := ct.watermark?.map (·.column)
        primaryKey := ct.primaryKey
        proctimeCols := procCols
      }
    | _ => none

def StreamCatalog.findTable (cat : StreamCatalog) (name : String) : Option TableMeta :=
  let base := match name.splitOn "." with
    | [_, t] => t
    | [_, _, t] => t
    | _ => name
  cat.find? fun m => m.name == name || m.name == base

def StreamCatalog.isProctimeCol (cat : StreamCatalog) (colName : String) : Bool :=
  cat.any fun m => m.proctimeCols.contains colName

def resolveVersionCol (cfg : DeStreamConfig) (cat : StreamCatalog) (tableName : String) : String :=
  match cfg.versionCols.find? (·.1 == tableName) with
  | some (_, c) => c
  | none =>
    match cat.findTable tableName with
    | some m => m.watermarkCol?.getD "update_time"
    | none => "update_time"

/-! ## Helper Constructors for Window Bucket Arithmetic -/

private def epochFloorMsExpr (target : Dialect) (tsExpr : Expr) (stepMs : Nat) (offsetMsExpr? : Option Expr := none) : Expr :=
  let ms := max 1 stepMs
  if ms % 1000 == 0 then
    let sec := ms / 1000
    let secLit := Expr.lit (.int sec)
    let base := match target with
      | .spark =>
        let ux := Expr.fn "unix_timestamp" false [tsExpr] none [] none
        .binOp "*" (.fn "floor" false [.binOp "/" ux secLit] none [] none) secLit
      | _ =>
        let ep := Expr.fn "EXTRACT" false [.lit (.string "EPOCH"), tsExpr] none [] none
        .binOp "*" (.fn "FLOOR" false [.binOp "/" ep secLit] none [] none) secLit
    let shifted := match offsetMsExpr? with
      | some off => .binOp "+" base off
      | none => base
    .fn "to_timestamp" false [shifted] none [] none
  else
    -- Sub-second millisecond precision
    let msLit := Expr.lit (.int ms)
    let baseMs := match target with
      | .spark =>
        let um := Expr.fn "unix_millis" false [tsExpr] none [] none
        .binOp "*" (.fn "floor" false [.binOp "/" um msLit] none [] none) msLit
      | _ =>
        let epMs := Expr.binOp "*" (.fn "EXTRACT" false [.lit (.string "EPOCH"), tsExpr] none [] none) (.lit (.int 1000))
        .binOp "*" (.fn "FLOOR" false [.binOp "/" epMs msLit] none [] none) msLit
    let shiftedMs := match offsetMsExpr? with
      | some off => .binOp "+" baseMs off
      | none => baseMs
    match target with
    | .spark => .fn "timestamp_millis" false [shiftedMs] none [] none
    | _ => .fn "to_timestamp" false [.binOp "/" shiftedMs (.lit (.float "1000.0"))] none [] none

private def epochFloorExpr (target : Dialect) (tsExpr : Expr) (secs : Nat) : Expr :=
  epochFloorMsExpr target tsExpr (max 1 secs * 1000) none

private def epochFloorShiftExpr (target : Dialect) (tsExpr : Expr) (stepSecs : Nat) (offsetExpr : Expr) : Expr :=
  epochFloorMsExpr target tsExpr (max 1 stepSecs * 1000) (some offsetExpr)

private def tumbleStartExpr (target : Dialect) (tsExpr : Expr) (size : IntervalLit) : Expr :=
  match target with
  | .spark => .fieldAccess (.sparkWindow tsExpr size none) "start"
  | _ => epochFloorExpr target tsExpr size.toSeconds

private def tumbleEndExpr (target : Dialect) (tsExpr : Expr) (size : IntervalLit) : Expr :=
  match target with
  | .spark => .fieldAccess (.sparkWindow tsExpr size none) "end"
  | _ => .binOp "+" (epochFloorExpr target tsExpr size.toSeconds) (.interval size)

private def oneMsInterval : IntervalLit := { amount := 1, unit := .millisecond }

private def filterHints (cfg : DeStreamConfig) (hints : List QueryHint) : List QueryHint :=
  if !cfg.stripStreamingHints then hints
  else
    let flinkOnly := ["STATE_TTL", "LOOKUP", "MINI_BATCH", "SHUFFLE_HASH", "OPTIONS"]
    hints.filter fun h =>
      let u := h.name.toUpper
      if cfg.target == .postgres then false
      else !flinkOnly.contains u

private def isStreamingConnector (opts : List (String × String)) : Bool :=
  match opts.find? (fun p => p.1.toLower == "connector") with
  | some (_, v) =>
    ["kafka", "upsert-kafka", "kinesis", "pulsar", "datagen", "print", "blackhole",
     "filesystem", "cdc", "postgres-cdc", "mysql-cdc", "mongodb-cdc"].contains v.toLower
  | none => false

/-! ## `MATCH_RECOGNIZE` De-Event-Streaming Lowering -/

/-- Flatten a fixed sequence pattern like `A B C` into variable names if quantifier-free. -/
private def flatSeqVars? : PatternTerm → Option (List String)
  | .var v => some [v]
  | .seq ts =>
    ts.foldlM (fun acc t =>
      match t with
      | .var v => some (acc ++ [v])
      | _ => none) []
  | _ => none

/-- Rewrite a `MATCH_RECOGNIZE` expression referencing `A.col` / `B.col` / `PREV(B.col)`
using `LEAD(col, offset)` for fixed-sequence patterns. -/
private partial def rewriteMrSeqExpr (varOffsets : List (String × Nat))
    (partBy : List Expr) (ordBy : List OrderItem) : Expr → Expr
  | .col (some v) c =>
    match varOffsets.find? (·.1 == v) with
    | some (_, 0) => .col none c
    | some (_, k) =>
      .fn "LEAD" false [.col none c, .lit (.int k)] none [] (some { partitionBy := partBy, orderBy := ordBy })
    | none => .col (some v) c
  | .fn name dist args filt ord over =>
    let u := name.toUpper
    if (u == "FIRST" || u == "LAST") && args.length == 1 then
      rewriteMrSeqExpr varOffsets partBy ordBy args[0]!
    else if u == "PREV" && args.length >= 1 then
      match args[0]! with
      | .col (some v) c =>
        let baseOff : Nat := (varOffsets.find? (·.1 == v)).map (·.2) |>.getD 0
        let step : Nat := match args with | _ :: .lit (.int n) :: _ => n.toNat | _ => 1
        if baseOff >= step then
          let eff := baseOff - step
          if eff == 0 then .col none c
          else .fn "LEAD" false [.col none c, .lit (.int eff)] none [] (some { partitionBy := partBy, orderBy := ordBy })
        else
          .fn "LAG" false [.col none c, .lit (.int (step - baseOff))] none [] (some { partitionBy := partBy, orderBy := ordBy })
      | other => rewriteMrSeqExpr varOffsets partBy ordBy other
    else
      .fn name dist (args.map (rewriteMrSeqExpr varOffsets partBy ordBy))
        (filt.map (rewriteMrSeqExpr varOffsets partBy ordBy)) ord over
  | .binOp op a b => .binOp op (rewriteMrSeqExpr varOffsets partBy ordBy a) (rewriteMrSeqExpr varOffsets partBy ordBy b)
  | .unOp op a => .unOp op (rewriteMrSeqExpr varOffsets partBy ordBy a)
  | .isNull a neg => .isNull (rewriteMrSeqExpr varOffsets partBy ordBy a) neg
  | .between a lo hi neg =>
    .between (rewriteMrSeqExpr varOffsets partBy ordBy a)
             (rewriteMrSeqExpr varOffsets partBy ordBy lo)
             (rewriteMrSeqExpr varOffsets partBy ordBy hi) neg
  | .caseWhen s arms els =>
    .caseWhen (s.map (rewriteMrSeqExpr varOffsets partBy ordBy))
      (arms.map fun (c, r) => (rewriteMrSeqExpr varOffsets partBy ordBy c, rewriteMrSeqExpr varOffsets partBy ordBy r))
      (els.map (rewriteMrSeqExpr varOffsets partBy ordBy))
  | e => e

/-- Strip pattern variable qualifier `A.col` → `col` for single-row classification. -/
private partial def stripVarQual : Expr → Expr
  | .col (some _) c => .col none c
  | .binOp op a b => .binOp op (stripVarQual a) (stripVarQual b)
  | .unOp op a => .unOp op (stripVarQual a)
  | .isNull a neg => .isNull (stripVarQual a) neg
  | .between a lo hi neg => .between (stripVarQual a) (stripVarQual lo) (stripVarQual hi) neg
  | .fn n d args f o ov => .fn n d (args.map stripVarQual) (f.map stripVarQual) o ov
  | .caseWhen s arms els =>
    .caseWhen (s.map stripVarQual) (arms.map fun (c, r) => (stripVarQual c, stripVarQual r)) (els.map stripVarQual)
  | e => e

/-- Lower `MATCH_RECOGNIZE` into a batch SQL derived query using window functions. -/
private def lowerMatchRecognize (input : Relation) (spec : MatchRecognizeSpec) (alias? : Option String) : Relation :=
  let outAlias := alias?.getD "__mr"
  match flatSeqVars? spec.pattern with
  | some vars =>
    -- Fixed-length sequence pattern (e.g., `PATTERN (A B)` or `PATTERN (A B C)`):
    -- Evaluate all pattern steps in one window pass using `LEAD(..., k)`!
    let varOffsets := vars.zipIdx
    let rw := rewriteMrSeqExpr varOffsets spec.partitionBy spec.orderBy
    let definePreds := spec.defines.map fun (_, cond) => rw cond
    let withinPred? := match spec.within?, spec.orderBy with
      | some iv, ord0 :: _ =>
        let lastIdx := vars.length - 1
        if lastIdx > 0 then
          let tStart := ord0.expr
          let tEnd := Expr.fn "LEAD" false [ord0.expr, .lit (.int lastIdx)] none []
            (some { partitionBy := spec.partitionBy, orderBy := spec.orderBy })
          some (Expr.binOp "<=" (.binOp "-" tEnd tStart) (.interval iv))
        else none
      | _, _ => none
    let allPreds := definePreds ++ (withinPred?.map (fun p => [p]) |>.getD [])
    let combinedPred := match allPreds with
      | [] => Expr.lit (.bool true)
      | p :: ps => ps.foldl (fun acc x => .binOp "AND" acc x) p
    let partItems := spec.partitionBy.map fun e => (e, (none : Option String))
    let measureItems := spec.measures.map fun (e, a) => (rw e, some a)
    let innerItems := partItems ++ measureItems ++ [(combinedPred, some "__mr_match")]
    let innerQ := Query.select [] false [] false [] innerItems [input] none [] none none [] [] none none
    let outerItems := (spec.partitionBy.map fun e => (e, (none : Option String))) ++
                      (spec.measures.map fun (_, a) => (Expr.col none a, some a))
    let outerQ := Query.select [] false [] false [] outerItems
      [.derived false innerQ (some "__mr_win") []]
      (some (.binOp "=" (.col none "__mr_match") (.lit (.bool true))))
      [] none none [] [] none none
    .derived false outerQ (some outAlias) []
  | none =>
    -- General / quantified pattern (e.g., `A B+ C`):
    -- Classify each row by DEFINE arms, assign run-length session groups via LAG + SUM,
    -- and aggregate FIRST/LAST measures per match group.
    let classCase := Expr.caseWhen none
      (spec.defines.map fun (v, cond) => (stripVarQual cond, .lit (.string v)))
      (some (.lit .null))
    let step1Items := [(.star none, none), (classCase, some "__mr_var")]
    let step1Q := Query.select [] false [] false [] step1Items [input] none [] none none [] [] none none
    let lagVar := Expr.fn "LAG" false [.col none "__mr_var"] none []
      (some { partitionBy := spec.partitionBy, orderBy := spec.orderBy })
    let boundary := Expr.caseWhen none
      [(.binOp "OR" (.isNull lagVar false) (.binOp "<>" (.col none "__mr_var") lagVar), .lit (.int 1))]
      (some (.lit (.int 0)))
    let step2Items := [(.star none, none), (boundary, some "__mr_chg")]
    let step2Q := Query.select [] false [] false [] step2Items
      [.derived false step1Q (some "__mr_s1") []]
      (some (.isNull (.col none "__mr_var") true)) [] none none [] [] none none
    let grpSum := Expr.fn "SUM" false [.col none "__mr_chg"] none []
      (some {
        partitionBy := spec.partitionBy,
        orderBy := spec.orderBy,
        frame? := some { unit := .rows, startBound := .unboundedPreceding, endBound? := some .currentRow }
      })
    let step3Items := [(.star none, none), (grpSum, some "__mr_grp")]
    let step3Q := Query.select [] false [] false [] step3Items
      [.derived false step2Q (some "__mr_s2") []] none [] none none [] [] none none
    let partCols := spec.partitionBy
    let aggMeasure (e : Expr) : Expr :=
      match e with
      | .fn n _ [arg] _ _ _ =>
        match n.toUpper with
        | "FIRST" => .fn "MIN" false [stripVarQual arg] none [] none
        | "LAST" => .fn "MAX" false [stripVarQual arg] none [] none
        | _ => stripVarQual e
      | _ => stripVarQual e
    let outerItems := (partCols.map fun e => (e, (none : Option String))) ++
                      (spec.measures.map fun (e, a) => (aggMeasure e, some a))
    let outerQ := Query.select [] false [] false [] outerItems
      [.derived false step3Q (some "__mr_s3") []]
      none (partCols ++ [.col none "__mr_grp"]) none none [] [] none none
    .derived false outerQ (some outAlias) []

/-! ## Core De-Event-Streaming Rewriter -/

/-- Check if an `asOfExpr` refers to processing time (`PROCTIME()` or a proctime column). -/
private def isProcTimeAsOf (cat : StreamCatalog) : Expr → Bool
  | .proctime => true
  | .col _ c =>
    let l := c.toLower
    l == "proc_time" || l == "proctime" || cat.isProctimeCol c
  | _ => false

/-- Optionally rewrite `SELECT ... FROM (SELECT *, ROW_NUMBER() OVER (...) AS rn FROM src) WHERE rn = 1`
into Spark `QUALIFY ROW_NUMBER() OVER (...) = 1`. -/
private def tryLiftDedupToQualify (q : Query) : Query :=
  match q with
  | .select ctes rec hints dist distOn items [.derived false (.select [] false [] false [] innerItems innerFroms innerWhere [] none none [] [] none none) _ []] (some (.binOp "=" (.col _ rnCol) (.lit (.int 1)))) [] none none [] ord lim off =>
    match innerItems.find? (fun p => p.2 == some rnCol) with
    | some (winExpr@(.fn fnName _ _ _ _ (some _)), _) =>
      if fnName.toUpper == "ROW_NUMBER" then
        .select ctes rec hints dist distOn items innerFroms innerWhere [] none
          (some (.binOp "=" winExpr (.lit (.int 1)))) [] ord lim off
      else q
    | _ => q
  | _ => q

/-- Collect `(probeAlias, buildAlias)` pairs from event-time temporal joins in a relation tree
so outer `SELECT`/`WHERE`/`GROUP BY` qualifiers can be rewritten to `__asof_out`. -/
private partial def collectTemporalAliases (cat : StreamCatalog) : Relation → List String
  | .temporalJoin _ probe buildTable buildAlias? asOfExpr _ =>
    if isProcTimeAsOf cat asOfExpr then []
    else
      let bAlias := buildAlias?.getD buildTable
      let pAlias := match probe with
        | .table n none _ => n
        | .table _ (some a) _ => a
        | .derived _ _ (some a) _ => a
        | _ => "__probe"
      [pAlias, bAlias] ++ collectTemporalAliases cat probe
  | .join _ l r _ _ => collectTemporalAliases cat l ++ collectTemporalAliases cat r
  | _ => []

/-- Rewrite table qualifiers `alias.col` → `__asof_out.col` for lowered temporal joins. -/
private partial def rewriteQualifiers (aliases : List String) (newAlias : String) : Expr → Expr
  | .col (some tbl) c =>
    if aliases.contains tbl then .col (some newAlias) c else .col (some tbl) c
  | .star (some tbl) =>
    if aliases.contains tbl then .star (some newAlias) else .star (some tbl)
  | .cast e ty isTry => .cast (rewriteQualifiers aliases newAlias e) ty isTry
  | .binOp op a b => .binOp op (rewriteQualifiers aliases newAlias a) (rewriteQualifiers aliases newAlias b)
  | .unOp op a => .unOp op (rewriteQualifiers aliases newAlias a)
  | .isNull a neg => .isNull (rewriteQualifiers aliases newAlias a) neg
  | .isBool a v neg => .isBool (rewriteQualifiers aliases newAlias a) v neg
  | .isDistinctFrom a b neg => .isDistinctFrom (rewriteQualifiers aliases newAlias a) (rewriteQualifiers aliases newAlias b) neg
  | .inList a neg xs => .inList (rewriteQualifiers aliases newAlias a) neg (xs.map (rewriteQualifiers aliases newAlias))
  | .between a lo hi neg =>
    .between (rewriteQualifiers aliases newAlias a) (rewriteQualifiers aliases newAlias lo) (rewriteQualifiers aliases newAlias hi) neg
  | .like a p ic neg rg => .like (rewriteQualifiers aliases newAlias a) (rewriteQualifiers aliases newAlias p) ic neg rg
  | .caseWhen s arms els =>
    .caseWhen (s.map (rewriteQualifiers aliases newAlias))
      (arms.map fun (c, r) => (rewriteQualifiers aliases newAlias c, rewriteQualifiers aliases newAlias r))
      (els.map (rewriteQualifiers aliases newAlias))
  | .arrayLit xs => .arrayLit (xs.map (rewriteQualifiers aliases newAlias))
  | .mapLit xs => .mapLit (xs.map (rewriteQualifiers aliases newAlias))
  | .tuple xs => .tuple (xs.map (rewriteQualifiers aliases newAlias))
  | .subscript b i => .subscript (rewriteQualifiers aliases newAlias b) (rewriteQualifiers aliases newAlias i)
  | .fieldAccess b f => .fieldAccess (rewriteQualifiers aliases newAlias b) f
  | .fn n d args f o ov =>
    .fn n d (args.map (rewriteQualifiers aliases newAlias))
      (f.map (rewriteQualifiers aliases newAlias))
      (o.map fun oi => { oi with expr := rewriteQualifiers aliases newAlias oi.expr })
      (ov.map fun w => { w with
        partitionBy := w.partitionBy.map (rewriteQualifiers aliases newAlias),
        orderBy := w.orderBy.map fun oi => { oi with expr := rewriteQualifiers aliases newAlias oi.expr } })
  | .countStar f ov => .countStar (f.map (rewriteQualifiers aliases newAlias)) ov
  | e => e

mutual

private partial def deStreamExpr (cfg : DeStreamConfig) (cat : StreamCatalog) : Expr → Expr
  | .proctime =>
    match cfg.target with
    | .spark => .fn "current_timestamp" false [] none [] none
    | _ => .fn "CURRENT_TIMESTAMP" false [] none [] none
  | .currentWatermark col =>
    match cfg.watermarkCutoff? with
    | some ts => .cast (.lit (.string ts)) (.timestamp none false) false
    | none => .fn "MAX" false [deStreamExpr cfg cat col] none [] (some {})
  | .legacyWin kind tsExpr params =>
    let ts := deStreamExpr cfg cat tsExpr
    let iv0 : IntervalLit := match (params[0]? : Option Expr) with
      | some (.interval iv) => iv
      | _ => { amount := 1, unit := .minute }
    let iv1 : IntervalLit := match (params[1]? : Option Expr) with
      | some (.interval iv) => iv
      | _ => iv0
    match kind with
    | .tumbleStart => tumbleStartExpr cfg.target ts iv0
    | .tumbleEnd => tumbleEndExpr cfg.target ts iv0
    | .tumbleRowtime | .tumbleProctime =>
      .binOp "-" (tumbleEndExpr cfg.target ts iv0) (.interval oneMsInterval)
    | .hopStart => tumbleStartExpr cfg.target ts iv0
    | .hopEnd => .binOp "+" (tumbleStartExpr cfg.target ts iv0) (.interval iv1)
    | .hopRowtime | .hopProctime =>
      .binOp "-" (.binOp "+" (tumbleStartExpr cfg.target ts iv0) (.interval iv1)) (.interval oneMsInterval)
    | .cumulateStart => tumbleStartExpr cfg.target ts iv1
    | .cumulateEnd => tumbleEndExpr cfg.target ts iv0
    | .sessionStart => ts
    | .sessionEnd => .binOp "+" ts (.interval iv0)
    | .sessionRowtime => .binOp "-" (.binOp "+" ts (.interval iv0)) (.interval oneMsInterval)
  | .groupWindow kind tsExpr =>
    let ts := deStreamExpr cfg cat tsExpr
    match kind with
    | .tumble size => tumbleStartExpr cfg.target ts size
    | .hop slide _ => tumbleStartExpr cfg.target ts slide
    | .cumulate step _ => tumbleStartExpr cfg.target ts step
    | .session _ => ts
  | .sparkWindow ts size slide? =>
    let ts' := deStreamExpr cfg cat ts
    match cfg.target with
    | .spark | .sparkStreaming => .sparkWindow ts' size slide?
    | .flink => .groupWindow (match slide? with | some sl => .hop sl size | none => .tumble size) ts'
    | _ => tumbleStartExpr cfg.target ts' size
  | .sparkSessionWindow ts gap =>
    let ts' := deStreamExpr cfg cat ts
    match cfg.target with
    | .spark | .sparkStreaming => .sparkSessionWindow ts' gap
    | .flink => .groupWindow (.session gap) ts'
    | _ => ts'
  | .cast e ty isTry =>
    .cast (deStreamExpr cfg cat e) ty (if cfg.target == .postgres then false else isTry)
  | .binOp op a b => .binOp op (deStreamExpr cfg cat a) (deStreamExpr cfg cat b)
  | .unOp op a => .unOp op (deStreamExpr cfg cat a)
  | .isNull a neg => .isNull (deStreamExpr cfg cat a) neg
  | .isBool a val neg => .isBool (deStreamExpr cfg cat a) val neg
  | .isDistinctFrom a b neg => .isDistinctFrom (deStreamExpr cfg cat a) (deStreamExpr cfg cat b) neg
  | .inList a neg xs => .inList (deStreamExpr cfg cat a) neg (xs.map (deStreamExpr cfg cat))
  | .inSubquery a neg q => .inSubquery (deStreamExpr cfg cat a) neg (deStreamQuery cfg cat q)
  | .between a lo hi neg =>
    .between (deStreamExpr cfg cat a) (deStreamExpr cfg cat lo) (deStreamExpr cfg cat hi) neg
  | .like a pat icase neg isRegex =>
    .like (deStreamExpr cfg cat a) (deStreamExpr cfg cat pat) icase neg isRegex
  | .caseWhen s arms els =>
    .caseWhen (s.map (deStreamExpr cfg cat))
      (arms.map fun (c, r) => (deStreamExpr cfg cat c, deStreamExpr cfg cat r))
      (els.map (deStreamExpr cfg cat))
  | .exists q neg => .exists (deStreamQuery cfg cat q) neg
  | .subquery q => .subquery (deStreamQuery cfg cat q)
  | .arrayLit xs => .arrayLit (xs.map (deStreamExpr cfg cat))
  | .mapLit xs => .mapLit (xs.map (deStreamExpr cfg cat))
  | .tuple xs => .tuple (xs.map (deStreamExpr cfg cat))
  | .subscript base idx => .subscript (deStreamExpr cfg cat base) (deStreamExpr cfg cat idx)
  | .fieldAccess base f => .fieldAccess (deStreamExpr cfg cat base) f
  | .countStar filt over =>
    .countStar (filt.map (deStreamExpr cfg cat)) (over.map (deStreamOver cfg cat))
  | .fn name dist args filt ord over =>
    let args' := args.map (deStreamExpr cfg cat)
    let filt' := filt.map (deStreamExpr cfg cat)
    let ord' := ord.map fun o => { o with expr := deStreamExpr cfg cat o.expr }
    let over' := over.map (deStreamOver cfg cat)
    let u := name.toUpper
    -- Dialect function normalization
    if u == "IFNULL" || u == "NVL" then
      .fn "COALESCE" false args' filt' ord' over'
    else if u == "IF" && args'.length == 3 && cfg.target == .postgres then
      .caseWhen none [(args'[0]!, args'[1]!)] (some args'[2]!)
    else if u == "LISTAGG" then
      let val := args'[0]?.getD (.lit .null)
      let sep := args'[1]?.getD (.lit (.string ","))
      match cfg.target with
      | .spark | .sparkStreaming => .fn "concat_ws" false [sep, .fn "collect_list" dist [val] filt' ord' over'] none [] none
      | .flink => .fn "LISTAGG" dist args' filt' ord' over'
      | _ => .fn "STRING_AGG" dist [val, sep] filt' ord' over'
    else if u == "TO_TIMESTAMP" && cfg.target.isSpark && args'.length == 1 then
      .fn "to_timestamp" false args' filt' ord' over'
    else if u == "UNIX_TIMESTAMP" && cfg.target == .postgres && args'.length == 1 then
      .fn "EXTRACT" false [.lit (.string "EPOCH"), args'[0]!] none [] none
    else if u == "FROM_UNIXTIME" && cfg.target == .postgres && args'.length >= 1 then
      .fn "to_timestamp" false [args'[0]!] none [] none
    else if u == "DATE_FORMAT" && cfg.target == .postgres && args'.length == 2 then
      .fn "TO_CHAR" false args' filt' ord' over'
    else if u == "TO_CHAR" && cfg.target.isSpark && args'.length == 2 then
      .fn "date_format" false args' filt' ord' over'
    else if u == "CARDINALITY" && cfg.target.isSpark && args'.length == 1 then
      .fn "size" false args' filt' ord' over'
    else if u == "SIZE" && cfg.target == .postgres && args'.length == 1 then
      .fn "cardinality" false args' filt' ord' over'
    else if u == "ARRAY_CONCAT" && cfg.target.isSpark then
      .fn "concat" false args' filt' ord' over'
    else if u == "ARRAY_CONCAT" && cfg.target == .postgres then
      .fn "array_cat" false args' filt' ord' over'
    else if u == "ARRAY_REVERSE" && cfg.target.isSpark && args'.length == 1 then
      .fn "reverse" false args' filt' ord' over'
    else if u == "ARRAY_CONTAINS" && cfg.target == .postgres && args'.length == 2 then
      .binOp "=" args'[1]! (.fn "ANY" false [args'[0]!] none [] none)
    else if u == "CHAR_LENGTH" && cfg.target.isSpark && args'.length == 1 then
      .fn "length" false args' filt' ord' over'
    else if u == "SPLIT_INDEX" && cfg.target.isSpark && args'.length == 3 then
      .subscript (.fn "split" false [args'[0]!, args'[1]!] none [] none) args'[2]!
    else if u == "CONVERT_TZ" && cfg.target.isSpark && args'.length == 3 then
      .fn "from_utc_timestamp" false [.fn "to_utc_timestamp" false [args'[0]!, args'[1]!] none [] none, args'[2]!] none [] none
    else
      .fn name dist args' filt' ord' over'
  | e => e

private partial def deStreamOver (cfg : DeStreamConfig) (cat : StreamCatalog) (ov : WindowOver) : WindowOver :=
  { ov with
    partitionBy := ov.partitionBy.map (deStreamExpr cfg cat)
    orderBy := ov.orderBy.map fun o => { o with expr := deStreamExpr cfg cat o.expr } }

/-- De-event-stream a Windowing TVF (`TUMBLE`, `HOP`, `CUMULATE`, `SESSION`) into pure batch SQL. -/
private partial def deStreamWindowTvf (cfg : DeStreamConfig) (cat : StreamCatalog)
    (kind : WindowTvfKind) (input : Relation) (timeCol : String)
    (partCols : List String) (alias? : Option String) : Relation :=
  let src := deStreamRel cfg cat input
  let srcAlias := "__win_src"
  let wrappedSrc := match src with
    | .table n none h => Relation.table n (some srcAlias) h
    | .table n (some a) h => Relation.table n (some a) h
    | .derived l q none ca => Relation.derived l q (some srcAlias) ca
    | other => other
  let effAlias := match wrappedSrc with
    | .table _ (some a) _ => a
    | .derived _ _ (some a) _ => a
    | _ => srcAlias
  let tsRef := Expr.col (some effAlias) timeCol
  let cutoffWhere? := cfg.watermarkCutoff?.map fun ts =>
    Expr.binOp "<=" tsRef (.cast (.lit (.string ts)) (.timestamp none false) false)
  let outAlias := alias?.getD "__win"
  match kind with
  | .tumble size =>
    let ws := tumbleStartExpr cfg.target tsRef size
    let we := tumbleEndExpr cfg.target tsRef size
    let wt := Expr.binOp "-" we (.interval oneMsInterval)
    let items := [
      (.star (some effAlias), none),
      (ws, some "window_start"),
      (we, some "window_end"),
      (wt, some "window_time")
    ]
    let q := Query.select [] false [] false [] items [wrappedSrc] cutoffWhere? [] none none [] [] none none
    .derived false q (some outAlias) []
  | .hop slide size =>
    let slideSec := max 1 slide.toSeconds
    let sizeSec := max slideSec size.toSeconds
    let k := max 1 (sizeSec / slideSec)
    let genRel := match cfg.target with
      | .spark =>
        let seqCall := Expr.fn "sequence" false [.lit (.int 0), .lit (.int (k - 1))] none [] none
        Relation.tableFunc true false "explode" [seqCall] false (some "__hop") ["__i"]
      | _ =>
        Relation.tableFunc true false "generate_series" [.lit (.int 0), .lit (.int (k - 1))] false (some "__hop") ["__i"]
    let joined := Relation.join .cross wrappedSrc genRel none []
    let shiftNeg := Expr.unOp "-" (.binOp "*" (.col (some "__hop") "__i") (.lit (.int slideSec)))
    let ws := epochFloorShiftExpr cfg.target tsRef slideSec shiftNeg
    let we := Expr.binOp "+" ws (.interval size)
    let wt := Expr.binOp "-" we (.interval oneMsInterval)
    let items := [
      (.star (some effAlias), none),
      (ws, some "window_start"),
      (we, some "window_end"),
      (wt, some "window_time")
    ]
    let q := Query.select [] false [] false [] items [joined] cutoffWhere? [] none none [] [] none none
    .derived false q (some outAlias) []
  | .cumulate step maxSize =>
    let stepSec := max 1 step.toSeconds
    let maxSec := max stepSec maxSize.toSeconds
    let k := max 1 (maxSec / stepSec)
    let genRel := match cfg.target with
      | .spark =>
        let seqCall := Expr.fn "sequence" false [.lit (.int 1), .lit (.int k)] none [] none
        Relation.tableFunc true false "explode" [seqCall] false (some "__cum") ["__i"]
      | _ =>
        Relation.tableFunc true false "generate_series" [.lit (.int 1), .lit (.int k)] false (some "__cum") ["__i"]
    let joined := Relation.join .cross wrappedSrc genRel none []
    let ws := epochFloorExpr cfg.target tsRef maxSec
    let weOffset := Expr.binOp "*" (.col (some "__cum") "__i") (.lit (.int stepSec))
    let we := epochFloorShiftExpr cfg.target tsRef maxSec weOffset
    let wt := Expr.binOp "-" we (.interval oneMsInterval)
    let inWindow := Expr.binOp "<" tsRef we
    let wherePred := match cutoffWhere? with
      | some c => some (.binOp "AND" c inWindow)
      | none => some inWindow
    let items := [
      (.star (some effAlias), none),
      (ws, some "window_start"),
      (we, some "window_end"),
      (wt, some "window_time")
    ]
    let q := Query.select [] false [] false [] items [joined] wherePred [] none none [] [] none none
    .derived false q (some outAlias) []
  | .session gap =>
    let pExprs := partCols.map fun c => Expr.col (some effAlias) c
    let ord := [{ expr := tsRef, dir := .asc, nulls := .default }]
    let prevTs := Expr.fn "LAG" false [tsRef] none [] (some { partitionBy := pExprs, orderBy := ord })
    let s1Items := [(.star (some effAlias), none), (prevTs, some "__prev_ts")]
    let s1Q := Query.select [] false [] false [] s1Items [wrappedSrc] cutoffWhere? [] none none [] [] none none
    let ts1 := Expr.col none timeCol
    let pExprs1 := partCols.map fun c => Expr.col none c
    let ord1 := [{ expr := ts1, dir := .asc, nulls := .default }]
    let newSess := Expr.caseWhen none
      [(.binOp "OR" (.isNull (.col none "__prev_ts") false)
                    (.binOp ">" ts1 (.binOp "+" (.col none "__prev_ts") (.interval gap))),
        .lit (.int 1))]
      (some (.lit (.int 0)))
    let sessId := Expr.fn "SUM" false [newSess] none [] (some {
      partitionBy := pExprs1,
      orderBy := ord1,
      frame? := some { unit := .rows, startBound := .unboundedPreceding, endBound? := some .currentRow }
    })
    let s2Items := [(.star none, none), (sessId, some "__sess_id")]
    let s2Q := Query.select [] false [] false [] s2Items [.derived false s1Q (some "__sess_s1") []]
      none [] none none [] [] none none
    let sessPart := pExprs1 ++ [.col none "__sess_id"]
    let ws := Expr.fn "MIN" false [ts1] none [] (some { partitionBy := sessPart })
    let maxTs := Expr.fn "MAX" false [ts1] none [] (some { partitionBy := sessPart })
    let we := Expr.binOp "+" maxTs (.interval gap)
    let wt := Expr.binOp "-" we (.interval oneMsInterval)
    let s3Items := [
      (.star none, none),
      (ws, some "window_start"),
      (we, some "window_end"),
      (wt, some "window_time")
    ]
    let s3Q := Query.select [] false [] false [] s3Items [.derived false s2Q (some "__sess_s2") []]
      none [] none none [] [] none none
    .derived false s3Q (some outAlias) []

private partial def deStreamRel (cfg : DeStreamConfig) (cat : StreamCatalog) : Relation → Relation
  | .table name alias? hints =>
    .table name alias? (filterHints cfg hints)
  | .derived lateral q alias? colAliases =>
    .derived lateral (deStreamQuery cfg cat q) alias? colAliases
  | .join kind left right on? usingCols =>
    let l' := deStreamRel cfg cat left
    let r' := deStreamRel cfg cat right
    let on' := on?.map (deStreamExpr cfg cat)
    .join kind l' r' on' usingCols
  | .temporalJoin kind probe buildTable buildAlias? asOfExpr on? =>
    let probe' := deStreamRel cfg cat probe
    let bAlias := buildAlias?.getD buildTable
    let on' := on?.map (deStreamExpr cfg cat)
    if isProcTimeAsOf cat asOfExpr then
      -- Processing-time lookup join → standard dimension table join
      .join kind probe' (.table buildTable buildAlias? []) on' []
    else
      -- Event-time temporal join → batch as-of join with synthetic `__probe_row_id`
      -- so duplicate `(probe_ts, key)` rows never collapse!
      let versionCol := resolveVersionCol cfg cat buildTable
      let asOf' := deStreamExpr cfg cat asOfExpr
      let verCond := Expr.binOp "<=" (.col (some bAlias) versionCol) asOf'
      let fullOn := match on' with
        | some cond => some (.binOp "AND" cond verCond)
        | none => some verCond
      let probeAlias := match probe' with
        | .table n none _ => n
        | .table _ (some a) _ => a
        | .derived _ _ (some a) _ => a
        | _ => "__probe"
      let probeIdExpr := match cfg.target with
        | .spark => Expr.fn "monotonically_increasing_id" false [] none [] none
        | _ => Expr.fn "ROW_NUMBER" false [] none [] (some {})
      let taggedProbeQ := Query.select [] false [] false []
        [(.star none, none), (probeIdExpr, some "__probe_row_id")]
        [probe'] none [] none none [] [] none none
      let taggedProbe := Relation.derived false taggedProbeQ (some probeAlias) []
      let rnExpr := Expr.fn "ROW_NUMBER" false [] none [] (some {
        partitionBy := [.col (some probeAlias) "__probe_row_id"]
        orderBy := [{ expr := .col (some bAlias) versionCol, dir := .desc, nulls := .last }]
      })
      let joined := Relation.join kind taggedProbe (.table buildTable (some bAlias) []) fullOn []
      let innerItems := [
        (.star (some probeAlias), none),
        (.star (some bAlias), none),
        (rnExpr, some "__asof_rn")
      ]
      let innerQ := Query.select [] false [] false [] innerItems [joined] none [] none none [] [] none none
      let rnFilter := match kind with
        | .left => Expr.binOp "OR" (.binOp "=" (.col none "__asof_rn") (.lit (.int 1)))
                                   (.isNull (.col none "__asof_rn") false)
        | _ => Expr.binOp "=" (.col none "__asof_rn") (.lit (.int 1))
      let outerQ := Query.select [] false [] false [] [(.star none, none)]
        [.derived false innerQ (some "__asof") []] (some rnFilter) [] none none [] [] none none
      .derived false outerQ (some "__asof_out") []
  | .windowTvf kind input timeCol partCols alias? =>
    deStreamWindowTvf cfg cat kind input timeCol partCols alias?
  | .matchRecognize input spec alias? =>
    let input' := deStreamRel cfg cat input
    let spec' := { spec with
      partitionBy := spec.partitionBy.map (deStreamExpr cfg cat)
      orderBy := spec.orderBy.map fun o => { o with expr := deStreamExpr cfg cat o.expr }
      measures := spec.measures.map fun (e, a) => (deStreamExpr cfg cat e, a)
      defines := spec.defines.map fun (v, e) => (v, deStreamExpr cfg cat e)
    }
    lowerMatchRecognize input' spec' alias?
  | .tableFunc lateral outer name args withOrd alias? colAliases =>
    let args' := args.map (deStreamExpr cfg cat)
    let u := name.toUpper
    if u == "UNNEST" && cfg.target.isSpark then
      .tableFunc true outer "explode" args' false alias? colAliases
    else if u == "UNNEST" && cfg.target == .postgres then
      .tableFunc true outer "unnest" args' withOrd alias? colAliases
    else if (u == "EXPLODE" || u == "EXPLODE_OUTER") && cfg.target == .postgres then
      .tableFunc true (outer || u == "EXPLODE_OUTER") "unnest" args' withOrd alias? colAliases
    else
      .tableFunc lateral outer name args' withOrd alias? colAliases

partial def deStreamQuery (cfg : DeStreamConfig) (cat : StreamCatalog) : Query → Query
  | .select ctes rec hints dist distOn items froms where? groupBy having? qualify? windows ord lim off =>
    let temporalAliases := froms.flatMap (collectTemporalAliases cat)
    let rwQual (e : Expr) : Expr :=
      if temporalAliases.isEmpty then e else rewriteQualifiers temporalAliases "__asof_out" e
    let ctes' := ctes.map fun c => { c with query := deStreamQuery cfg cat c.query }
    let hints' := filterHints cfg hints
    let items' := items.map fun (e, a) => (rwQual (deStreamExpr cfg cat e), a)
    let froms' := froms.map (deStreamRel cfg cat)
    let where' := where?.map fun e => rwQual (deStreamExpr cfg cat e)
    let groupBy' := groupBy.map fun e => rwQual (deStreamExpr cfg cat e)
    let having' := having?.map fun e => rwQual (deStreamExpr cfg cat e)
    let qualify' := qualify?.map fun e => rwQual (deStreamExpr cfg cat e)
    let windows' := windows.map fun w => { w with spec := deStreamOver cfg cat w.spec }
    let ord' := ord.map fun o => { o with expr := rwQual (deStreamExpr cfg cat o.expr) }
    let lim' := lim.map (deStreamExpr cfg cat)
    let off' := off.map (deStreamExpr cfg cat)
    let q' := Query.select ctes' rec hints' dist (distOn.map fun e => rwQual (deStreamExpr cfg cat e))
      items' froms' where' groupBy' having' qualify' windows' ord' lim' off'
    if cfg.target == .spark && cfg.dedupMode == .qualify then
      tryLiftDedupToQualify q'
    else q'
  | .setOp op l r ord lim off =>
    .setOp op (deStreamQuery cfg cat l) (deStreamQuery cfg cat r)
      (ord.map fun o => { o with expr := deStreamExpr cfg cat o.expr })
      (lim.map (deStreamExpr cfg cat)) (off.map (deStreamExpr cfg cat))
  | .values rows =>
    .values (rows.map fun r => r.map (deStreamExpr cfg cat))

end

/-- De-event-stream a single `Stmt`. -/
def deStreamStmt (cfg : DeStreamConfig) (cat : StreamCatalog) : Stmt → Option Stmt
  | .setOption k v =>
    let kl := k.toLower
    if kl.startsWith "pipeline." || kl.startsWith "table.exec." ||
       kl.startsWith "execution." || kl.startsWith "state." then
      some (.comment s!"stripped streaming SET '{k}' = '{v}'")
    else
      some (.setOption k v)
  | .createTable ct =>
    let cols' := ct.columns.filterMap fun
      | .physical n ty nn => some (.physical n ty nn)
      | .computed _ .proctime => none
      | .computed n e => some (.computed n (deStreamExpr cfg cat e))
      | .metadata _ _ _ _ => none
    let withOpts' := if cfg.stripConnectorOptions && isStreamingConnector ct.withOptions then [] else ct.withOptions
    let usingFmt := match cfg.target with
      | .spark => ct.usingFormat? <|> some cfg.batchTableFormat
      | _ => none
    let (pk', pkNotEnf) := match cfg.target with
      | .spark | .sparkStreaming => ([], false) -- Parquet/Kafka tables in Spark do not enforce PKs
      | .flink => (ct.primaryKey, ct.pkNotEnforced)
      | _ => (ct.primaryKey, false)
    some (.createTable {
      ct with
      columns := cols'
      watermark? := none
      primaryKey := pk'
      pkNotEnforced := pkNotEnf
      usingFormat? := usingFmt
      withOptions := withOpts'
      asQuery? := ct.asQuery?.map (deStreamQuery cfg cat)
    })
  | .createView cv =>
    some (.createView { cv with query := deStreamQuery cfg cat cv.query })
  | .insertInto ins =>
    some (.insertInto { ins with query := deStreamQuery cfg cat ins.query })
  | .updateStmt u => some (.updateStmt u)
  | .deleteStmt del => some (.deleteStmt del)
  | .query q =>
    some (.query (deStreamQuery cfg cat q))
  | .comment t => some (.comment t)

/-- Rewrite `window_start` / `window_end` / `window_time` references in a query into
native Spark Structured Streaming `window(ts, size [, slide])` or `session_window(ts, gap)`
expressions (preserving streaming semantics without batch `explode(sequence)` or `LAG`/`SUM`). -/
private partial def rewriteWinCols (winExpr : Expr) : Expr → Expr
  | .col _ "window_start" => .fieldAccess winExpr "start"
  | .col _ "window_end" => .fieldAccess winExpr "end"
  | .col _ "window_time" => .binOp "-" (.fieldAccess winExpr "end") (.interval oneMsInterval)
  | .cast e ty isTry => .cast (rewriteWinCols winExpr e) ty isTry
  | .binOp op a b => .binOp op (rewriteWinCols winExpr a) (rewriteWinCols winExpr b)
  | .unOp op a => .unOp op (rewriteWinCols winExpr a)
  | .isNull a neg => .isNull (rewriteWinCols winExpr a) neg
  | .between a lo hi neg => .between (rewriteWinCols winExpr a) (rewriteWinCols winExpr lo) (rewriteWinCols winExpr hi) neg
  | .caseWhen s arms els =>
    .caseWhen (s.map (rewriteWinCols winExpr))
      (arms.map fun (c, r) => (rewriteWinCols winExpr c, rewriteWinCols winExpr r))
      (els.map (rewriteWinCols winExpr))
  | .fn n d args f o ov =>
    .fn n d (args.map (rewriteWinCols winExpr)) (f.map (rewriteWinCols winExpr))
      (o.map fun oi => { oi with expr := rewriteWinCols winExpr oi.expr }) ov
  | e => e

/-- Stream-preserving Flink SQL → Spark Structured Streaming SQL rewrite for a `Query`:
translates `FROM TABLE(TUMBLE/HOP/SESSION(...)) GROUP BY window_start, window_end, ...`
directly into native Spark Structured Streaming `window(ts, size [, slide])` / `session_window(ts, gap)`. -/
private def liftFlinkTvfToSparkStreaming (q : Query) : Query :=
  match q with
  | .select ctes rec hints dist distOn items [.windowTvf kind inp timeCol _ alias?] where? groupBy having? qualify? windows ord lim off =>
    let winExpr? : Option Expr := match kind with
      | .tumble sz => some (.sparkWindow (.col none timeCol) sz none)
      | .hop sl sz => some (.sparkWindow (.col none timeCol) sz (some sl))
      | .session gap => some (.sparkSessionWindow (.col none timeCol) gap)
      | .cumulate _ _ => none
    match winExpr? with
    | some winExpr =>
      if groupBy.isEmpty then q
      else
        let srcRel := match inp, alias? with
          | .table n none h, some a => Relation.table n (some a) h
          | other, _ => other
        let items' := items.map fun (e, a?) =>
          match e, a? with
          | .col _ "window_start", none => (.fieldAccess winExpr "start", some "window_start")
          | .col _ "window_end", none => (.fieldAccess winExpr "end", some "window_end")
          | .col _ "window_time", none => (.binOp "-" (.fieldAccess winExpr "end") (.interval oneMsInterval), some "window_time")
          | other, a => (rewriteWinCols winExpr other, a)
        let hasWinGb := groupBy.any fun
          | .col _ "window_start" | .col _ "window_end" | .col _ "window_time" => true
          | _ => false
        let nonWinGb := groupBy.filter fun
          | .col _ "window_start" | .col _ "window_end" | .col _ "window_time" => false
          | _ => true
        let groupBy' := if hasWinGb then winExpr :: nonWinGb else groupBy
        let having' := having?.map (rewriteWinCols winExpr)
        Query.select ctes rec hints dist distOn items' [srcRel] where? groupBy' having' qualify? windows ord lim off
    | none => q
  | other => other

/-- Convert a Flink SQL `Stmt` into Spark Structured Streaming SQL (preserving watermarks & streaming connectors). -/
def flinkToSparkStreamingStmt (cfg : DeStreamConfig) (cat : StreamCatalog) : Stmt → Option Stmt
  | .createTable ct =>
    let cols' := ct.columns.filterMap fun
      | .physical n ty nn => some (.physical n ty nn)
      | .computed _ .proctime => none
      | .computed n e => some (.computed n (deStreamExpr { cfg with target := .sparkStreaming } cat e))
      | .metadata _ _ _ _ => none
    let conn := (ct.withOptions.find? (fun p => p.1.toLower == "connector")).map (·.2.toLower)
    let usingFmt := match conn with
      | some "kafka" | some "upsert-kafka" => some "kafka"
      | some "kinesis" => some "kinesis"
      | some "delta" => some "delta"
      | some other => some other
      | none => ct.usingFormat? <|> some "delta"
    let sparkOpts := ct.withOptions.filterMap fun (k, v) =>
      match k.toLower with
      | "connector" => none
      | "topic" => some ("subscribe", v)
      | "properties.bootstrap.servers" => some ("kafka.bootstrap.servers", v)
      | _ => some (k, v)
    some (.createTable {
      ct with
      columns := cols'
      watermark? := ct.watermark? -- preserved as `WATERMARK col DELAY OF ...`!
      primaryKey := []
      pkNotEnforced := false
      usingFormat? := usingFmt
      withOptions := sparkOpts
      asQuery? := ct.asQuery?.map fun q =>
        deStreamQuery { cfg with target := .sparkStreaming } cat (liftFlinkTvfToSparkStreaming q)
    })
  | .createView cv =>
    some (.createView { cv with
      query := deStreamQuery { cfg with target := .sparkStreaming } cat (liftFlinkTvfToSparkStreaming cv.query) })
  | .insertInto ins =>
    some (.insertInto { ins with
      query := deStreamQuery { cfg with target := .sparkStreaming } cat (liftFlinkTvfToSparkStreaming ins.query) })
  | .query q =>
    some (.query (deStreamQuery { cfg with target := .sparkStreaming } cat (liftFlinkTvfToSparkStreaming q)))
  | other => deStreamStmt { cfg with target := .sparkStreaming } cat other

/-- Stream-preserving Flink SQL → Spark Structured Streaming SQL conversion. -/
def flinkToSparkStreamingScript (cfg : DeStreamConfig := { target := .sparkStreaming }) (script : Script) : Script :=
  let cat := extractCatalog script
  script.filterMap (flinkToSparkStreamingStmt cfg cat)

/-- De-event-stream a full Flink SQL script into batch Spark SQL or PostgreSQL IR. -/
def deStreamScript (cfg : DeStreamConfig) (script : Script) : Script :=
  let cat := extractCatalog script
  script.filterMap (deStreamStmt cfg cat)

/-- Check whether a relation stays inside the strictly verified de-event-streaming profile
(rejecting general NFA/quantified `MATCH_RECOGNIZE` or `ALL ROWS PER MATCH`). -/
private partial def checkStrictRel : Relation → Except String Unit
  | .table _ _ _ => pure ()
  | .derived _ q _ _ => checkStrictQuery q
  | .join _ l r _ _ => do checkStrictRel l; checkStrictRel r
  | .temporalJoin _ p _ _ _ _ => checkStrictRel p
  | .windowTvf _ inp _ _ _ => checkStrictRel inp
  | .matchRecognize inp spec _ => do
    checkStrictRel inp
    if spec.rowsPerMatch == .allRows then
      throw "unsupported in strict mode: MATCH_RECOGNIZE ALL ROWS PER MATCH"
    if (flatSeqVars? spec.pattern).isNone then
      throw "unsupported in strict mode: quantified/NFA MATCH_RECOGNIZE pattern (only fixed sequences are exact)"
  | .tableFunc _ _ _ _ _ _ _ => pure ()
where
  checkStrictQuery : Query → Except String Unit
    | .select ctes _ _ _ _ _ froms _ _ _ _ _ _ _ _ => do
      for c in ctes do checkStrictQuery c.query
      for f in froms do checkStrictRel f
    | .setOp _ l r _ _ _ => do checkStrictQuery l; checkStrictQuery r
    | .values _ => pure ()

/-- Strict checked de-event-streaming: rejects heuristic approximations with an explicit error. -/
def deStreamScriptChecked (cfg : DeStreamConfig) (script : Script) : Except String Script := do
  for st in script do
    match st with
    | .query q => checkStrictRel.checkStrictQuery q
    | .createView cv => checkStrictRel.checkStrictQuery cv.query
    | .insertInto ins => checkStrictRel.checkStrictQuery ins.query
    | .updateStmt _ | .deleteStmt _ => pure ()
    | .createTable ct =>
      if let some q := ct.asQuery? then checkStrictRel.checkStrictQuery q
    | _ => pure ()
  pure (deStreamScript cfg script)

/-! ## Spark SQL → Flink SQL Streamification ("or vice versa") -/

/-- Find a Spark `window(ts, size [, slide])` or `session_window(ts, gap)` call inside `GROUP BY`. -/
private def findSparkWindowInGroupBy (groupBy : List Expr) : Option (Expr × WindowTvfKind) :=
  groupBy.findSome? fun
    | .sparkWindow ts sz none => some (ts, .tumble sz)
    | .sparkWindow ts sz (some sl) => some (ts, .hop sl sz)
    | .sparkSessionWindow ts gap => some (ts, .session gap)
    | _ => none

/-- Lower Spark `QUALIFY <pred>` into a Flink-compatible subquery:
`SELECT <out> FROM (SELECT <in>, <winExpr> AS __qualify_val FROM ...) WHERE __qualify_val <op> <rhs>`. -/
private def lowerQualifyForFlink (q : Query) : Query :=
  match q with
  | .select ctes rec hints dist distOn items froms where? groupBy having? (some qualPred) windows ord lim off =>
    let (extraItem?, outerWhere) := match qualPred with
      | .binOp op lhs@(.fn _ _ _ _ _ (some _)) rhs =>
        (some (lhs, some "__qualify_val"), Expr.binOp op (.col none "__qualify_val") rhs)
      | .binOp op lhs rhs@(.fn _ _ _ _ _ (some _)) =>
        (some (rhs, some "__qualify_val"), Expr.binOp op lhs (.col none "__qualify_val"))
      | other =>
        (some (other, some "__qualify_ok"), Expr.binOp "=" (.col none "__qualify_ok") (.lit (.bool true)))
    let innerItems := items ++ (extraItem?.map (fun x => [x]) |>.getD [])
    let innerQ := Query.select [] false hints dist distOn innerItems froms where? groupBy having? none windows [] none none
    let outerItems := items.zipIdx.map fun ((e, a?), idx) =>
      match a? with
      | some a => (Expr.col none a, (none : Option String))
      | none =>
        match e with
        | .star _ => (Expr.star none, none)
        | .col _ c => (Expr.col none c, none)
        | _ => (Expr.col none s!"_col_{idx}", none)
    Query.select ctes rec [] false [] outerItems
      [.derived false innerQ (some "__qualify_src") []]
      (some outerWhere) [] none none [] ord lim off
  | other => other

/-- Rewrite Spark `GROUP BY window(ts, size [, slide])` or `session_window(ts, gap)` into Flink Windowing TVF
`FROM TABLE(TUMBLE/HOP/SESSION(TABLE src, DESCRIPTOR(ts), ...)) GROUP BY window_start, window_end, ...`. -/
private def liftSparkWindowToFlinkTvf (q : Query) : Query :=
  match q with
  | .select ctes rec hints dist distOn items [singleFrom] where? groupBy having? qualify? windows ord lim off =>
    match findSparkWindowInGroupBy groupBy with
    | some (.col _ tsCol, tvfKind) =>
      let tvfRel := Relation.windowTvf tvfKind singleFrom tsCol [] none
      let newGroupBy := groupBy.flatMap fun
        | .sparkWindow _ _ _ | .sparkSessionWindow _ _ => [Expr.col none "window_start", Expr.col none "window_end"]
        | other => [other]
      let rwItem : Expr × Option String → Expr × Option String
        | (.fieldAccess (.sparkWindow _ _ _) "start", a) => (.col none "window_start", a)
        | (.fieldAccess (.sparkWindow _ _ _) "end", a) => (.col none "window_end", a)
        | (.sparkWindow _ _ _, a) => (.col none "window_start", a)
        | (.fieldAccess (.sparkSessionWindow _ _) "start", a) => (.col none "window_start", a)
        | (.fieldAccess (.sparkSessionWindow _ _) "end", a) => (.col none "window_end", a)
        | (.sparkSessionWindow _ _, a) => (.col none "window_start", a)
        | (e, a) => (e, a)
      Query.select ctes rec hints dist distOn (items.map rwItem) [tvfRel] where? newGroupBy having? qualify? windows ord lim off
    | _ => q
  | other => other

mutual

private partial def sparkToFlinkExpr : Expr → Expr
  | .fieldAccess (.sparkWindow _ _ _) "start" => .col none "window_start"
  | .fieldAccess (.sparkWindow _ _ _) "end" => .col none "window_end"
  | .fieldAccess (.sparkSessionWindow _ _) "start" => .col none "window_start"
  | .fieldAccess (.sparkSessionWindow _ _) "end" => .col none "window_end"
  | .sparkWindow ts sz none => .groupWindow (.tumble sz) (sparkToFlinkExpr ts)
  | .sparkWindow ts sz (some sl) => .groupWindow (.hop sl sz) (sparkToFlinkExpr ts)
  | .sparkSessionWindow ts gap => .groupWindow (.session gap) (sparkToFlinkExpr ts)
  | .cast e ty isTry => .cast (sparkToFlinkExpr e) ty isTry
  | .binOp op a b => .binOp op (sparkToFlinkExpr a) (sparkToFlinkExpr b)
  | .unOp op a => .unOp op (sparkToFlinkExpr a)
  | .isNull a neg => .isNull (sparkToFlinkExpr a) neg
  | .isBool a val neg => .isBool (sparkToFlinkExpr a) val neg
  | .isDistinctFrom a b neg => .isDistinctFrom (sparkToFlinkExpr a) (sparkToFlinkExpr b) neg
  | .inList a neg xs => .inList (sparkToFlinkExpr a) neg (xs.map sparkToFlinkExpr)
  | .inSubquery a neg q => .inSubquery (sparkToFlinkExpr a) neg (sparkToFlinkQuery q)
  | .between a lo hi neg => .between (sparkToFlinkExpr a) (sparkToFlinkExpr lo) (sparkToFlinkExpr hi) neg
  | .like a pat icase neg isRegex => .like (sparkToFlinkExpr a) (sparkToFlinkExpr pat) icase neg isRegex
  | .caseWhen s arms els =>
    .caseWhen (s.map sparkToFlinkExpr)
      (arms.map fun (c, r) => (sparkToFlinkExpr c, sparkToFlinkExpr r))
      (els.map sparkToFlinkExpr)
  | .exists q neg => .exists (sparkToFlinkQuery q) neg
  | .subquery q => .subquery (sparkToFlinkQuery q)
  | .arrayLit xs => .arrayLit (xs.map sparkToFlinkExpr)
  | .mapLit xs => .mapLit (xs.map sparkToFlinkExpr)
  | .tuple xs => .tuple (xs.map sparkToFlinkExpr)
  | .subscript b i => .subscript (sparkToFlinkExpr b) (sparkToFlinkExpr i)
  | .fieldAccess b f => .fieldAccess (sparkToFlinkExpr b) f
  | .countStar filt over =>
    .countStar (filt.map sparkToFlinkExpr) (over.map sparkToFlinkOver)
  | .fn name dist args filt ord over =>
    let args' := args.map sparkToFlinkExpr
    let filt' := filt.map sparkToFlinkExpr
    let ord' := ord.map fun o => { o with expr := sparkToFlinkExpr o.expr }
    let over' := over.map sparkToFlinkOver
    let u := name.toUpper
    if u == "NVL" || u == "IFNULL" then
      .fn "COALESCE" false args' filt' ord' over'
    else if u == "CONCAT_WS" then
      match args' with
      | [sep, .fn innerN innerDist [val] innerF innerO innerOv] =>
        if innerN.toUpper == "COLLECT_LIST" || innerN.toUpper == "COLLECT_SET" then
          .fn "LISTAGG" innerDist [val, sep] innerF innerO innerOv
        else .fn name dist args' filt' ord' over'
      | _ => .fn name dist args' filt' ord' over'
    else if u == "CURRENT_TIMESTAMP" then
      .fn "CURRENT_TIMESTAMP" false [] none [] none
    else if u == "SIZE" && args'.length == 1 then
      .fn "CARDINALITY" false args' filt' ord' over'
    else if u == "TO_CHAR" && args'.length == 2 then
      .fn "DATE_FORMAT" false args' filt' ord' over'
    else if u == "LENGTH" && args'.length == 1 then
      .fn "CHAR_LENGTH" false args' filt' ord' over'
    else if u == "STRING_AGG" && args'.length == 2 then
      .fn "LISTAGG" dist args' filt' ord' over'
    else
      .fn name dist args' filt' ord' over'
  | e => e

private partial def sparkToFlinkOver (ov : WindowOver) : WindowOver :=
  { ov with
    partitionBy := ov.partitionBy.map sparkToFlinkExpr
    orderBy := ov.orderBy.map fun o => { o with expr := sparkToFlinkExpr o.expr } }

private partial def sparkToFlinkRel : Relation → Relation
  | .table name alias? hints => .table name alias? hints
  | .derived lat q alias? ca => .derived lat (sparkToFlinkQuery q) alias? ca
  | .join kind left right on? usingCols =>
    let l' := sparkToFlinkRel left
    let r' := sparkToFlinkRel right
    -- Spark `LATERAL VIEW OUTER explode(...)` → Flink `LEFT JOIN UNNEST(...) ON TRUE`
    match r' with
    | .tableFunc _ true "UNNEST" _ _ _ _ =>
      .join .left l' r' (some (.lit (.bool true))) []
    | _ =>
      .join kind l' r' (on?.map sparkToFlinkExpr) usingCols
  | .temporalJoin kind p b ba asOf on? =>
    .temporalJoin kind (sparkToFlinkRel p) b ba (sparkToFlinkExpr asOf) (on?.map sparkToFlinkExpr)
  | .windowTvf kind inp tc pc alias? =>
    .windowTvf kind (sparkToFlinkRel inp) tc pc alias?
  | .matchRecognize inp spec alias? =>
    .matchRecognize (sparkToFlinkRel inp) spec alias?
  | .tableFunc _ outer name args withOrd alias? colAliases =>
    let args' := args.map sparkToFlinkExpr
    let u := name.toUpper
    if u == "EXPLODE" || u == "EXPLODE_OUTER" then
      .tableFunc false (outer || u == "EXPLODE_OUTER") "UNNEST" args' withOrd alias? colAliases
    else
      .tableFunc false outer name args' withOrd alias? colAliases

partial def sparkToFlinkQuery : Query → Query
  | .select ctes rec hints dist distOn items froms where? groupBy having? qualify? windows ord lim off =>
    let q0 := Query.select
      (ctes.map fun c => { c with query := sparkToFlinkQuery c.query })
      rec hints dist (distOn.map sparkToFlinkExpr)
      items (froms.map sparkToFlinkRel)
      (where?.map sparkToFlinkExpr) groupBy (having?.map sparkToFlinkExpr)
      (qualify?.map sparkToFlinkExpr)
      (windows.map fun w => { w with spec := sparkToFlinkOver w.spec })
      (ord.map fun o => { o with expr := sparkToFlinkExpr o.expr })
      (lim.map sparkToFlinkExpr) (off.map sparkToFlinkExpr)
    let q1 := liftSparkWindowToFlinkTvf q0
    -- Rewrite remaining expressions (after TVF lifting saw `.sparkWindow`)
    let q2 := match q1 with
      | .select c r h d do_ its fs w gb hv ql ws ob lm of_ =>
        Query.select c r h d do_
          (its.map fun (e, a) => (sparkToFlinkExpr e, a))
          fs w (gb.map sparkToFlinkExpr) hv ql ws ob lm of_
      | other => other
    lowerQualifyForFlink q2
  | .setOp op l r ord lim off =>
    .setOp op (sparkToFlinkQuery l) (sparkToFlinkQuery r)
      (ord.map fun o => { o with expr := sparkToFlinkExpr o.expr })
      (lim.map sparkToFlinkExpr) (off.map sparkToFlinkExpr)
  | .values rows =>
    .values (rows.map fun r => r.map sparkToFlinkExpr)

end

/-- Convert a Spark SQL `Stmt` to Flink SQL. -/
def sparkToFlinkStmt (cfg : StreamifyConfig) : Stmt → Stmt
  | .createTable ct =>
    let fmt := ct.usingFormat?.getD "parquet"
    let withOpts := if ct.withOptions.isEmpty then
      [("connector", cfg.defaultConnector), ("format", fmt)]
    else ct.withOptions
    let wm? := ct.watermark? <|>
      ((cfg.watermarks.find? (·.1 == ct.name)).map fun (_, col, bound) =>
        { column := col, expr := .binOp "-" (.col none col) (.interval bound) })
    .createTable {
      ct with
      orReplace := false
      usingFormat? := none
      withOptions := withOpts
      watermark? := wm?
      pkNotEnforced := !ct.primaryKey.isEmpty
      asQuery? := ct.asQuery?.map sparkToFlinkQuery
    }
  | .createView cv => .createView { cv with orReplace := false, query := sparkToFlinkQuery cv.query }
  | .insertInto ins => .insertInto { ins with query := sparkToFlinkQuery ins.query }
  | .updateStmt u => .updateStmt u
  | .deleteStmt del => .deleteStmt del
  | .setOption k v => .setOption k v
  | .query q => .query (sparkToFlinkQuery q)
  | .comment t => .comment t

/-- Convert a full Spark SQL script into Flink SQL IR. -/
def sparkToFlinkScript (cfg : StreamifyConfig := {}) (script : Script) : Script :=
  script.map (sparkToFlinkStmt cfg)

/-! ## High-Level Conversion Dispatcher -/

/-- Transform a parsed `Script` from `srcDialect` to `dstDialect`. -/
def convertScript (srcDialect dstDialect : Dialect) (script : Script)
    (deCfg : DeStreamConfig := { target := dstDialect })
    (stCfg : StreamifyConfig := {}) : Script :=
  match srcDialect, dstDialect with
  | .flink, .spark => deStreamScript { deCfg with target := .spark } script
  | .flink, .sparkStreaming => flinkToSparkStreamingScript { deCfg with target := .sparkStreaming } script
  | .flink, .postgres => deStreamScript { deCfg with target := .postgres } script
  | .spark, .flink => sparkToFlinkScript stCfg script
  | .sparkStreaming, .flink => sparkToFlinkScript stCfg script
  | .sparkStreaming, .spark => deStreamScript { deCfg with target := .spark } script
  | .sparkStreaming, .postgres => deStreamScript { deCfg with target := .postgres } script
  | .postgres, .flink => sparkToFlinkScript stCfg script
  | .spark, .postgres => deStreamScript { deCfg with target := .postgres } script
  | .postgres, .spark => deStreamScript { deCfg with target := .spark } script
  | .ksql, .ksql => script
  | .ksql, .sparkStreaming => flinkToSparkStreamingScript { deCfg with target := .sparkStreaming } script
  | .ksql, .flink => sparkToFlinkScript stCfg script
  | _, .ksql => sparkToFlinkScript stCfg script
  | _, .flink => sparkToFlinkScript stCfg script
  | .flink, dst => deStreamScript { deCfg with target := dst } script
  | _, dst => deStreamScript { deCfg with target := dst } script

end CypherLean.StreamSql.Transform
