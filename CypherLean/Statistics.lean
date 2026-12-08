import CypherLean.Mapping

/-!
# Optional table statistics

A statistics document sits next to a mapping and describes the data the mapping
reads: row counts, column distributions and relationship fan-out. It is written
in the same S-expression form as the mapping:

```
(map
  (tables (list
    (map (name "people") (rows 1000000)
      (indexes (list (list "tenant" "id")))
      (columns (list
        (map (name "tenant") (distinct 12) (nulls 0)
          (frequent (list (list 1 400000)))
          (histogram (list 0 10 20 40 80))))))))
  (relationships (list
    (map (relationship "FOLLOWS") (edges 5000000) (sources 800000) (targets 900000)))))
```

Every field except table and relationship names is optional. `frequent` lists
common values with their row counts. `histogram` lists equi-depth bucket bounds
in ascending order. `indexes` lists column sets with an index; a table that
lists none is assumed to have whatever index a plan needs.

Statistics only rank plans the optimizer has already proved equivalent
(`Sql.optimizeWith_correct` holds for every `Sql.PlanChoice`); the estimates
that fill in a `PlanChoice` live in `Optimize/Cost.lean`. They are never part of a correctness
argument: stale or wrong numbers can choose a slower plan, never a different
result. The document is still checked against the mapping, so a statistics file
written for another schema is reported instead of silently ignored.
-/

namespace CypherLean

/-- A value in a statistics document. -/
inductive StatValue where
  | num (value : Float)
  | text (value : String)
  | bool (value : Bool)
  deriving Repr, Inhabited

def StatValue.ofWire : WireValue → Except String StatValue
  | .num n => pure (.num n.toFloat)
  | .str s => pure (.text s)
  | .bool b => pure (.bool b)
  | _ => throw "statistics value must be a number, string or boolean"

instance : FromWire StatValue := ⟨StatValue.ofWire⟩

/-- `a < b` for values of the same kind; `none` across kinds. -/
def StatValue.lt? : StatValue → StatValue → Option Bool
  | .num a, .num b => some (a < b)
  | .text a, .text b => some (a < b)
  | .bool a, .bool b => some (!a && b)
  | _, _ => none

def StatValue.eq? : StatValue → StatValue → Option Bool
  | .num a, .num b => some (a == b)
  | .text a, .text b => some (a == b)
  | .bool a, .bool b => some (a == b)
  | _, _ => none

structure ColumnStats where
  name : String
  distinct : Option Nat := none
  nulls : Option Nat := none
  /-- Common values with their row counts (captures skew / MCVs). -/
  frequent : List (StatValue × Nat) := []
  /-- Equi-depth bucket bounds, ascending. -/
  histogram : List StatValue := []
  /-- Measured average rows per non-null distinct key (multiplicity / fan-out). -/
  avgMultiplicity : Option Float := none
  /-- Measured maximum rows for any single key (peak fan-out / hot-key skew). -/
  maxMultiplicity : Option Nat := none
  /-- Measured 99th-percentile rows per key. -/
  p99Multiplicity : Option Nat := none
  deriving Repr

structure TableStats where
  name : String
  rows : Option Nat := none
  columns : List ColumnStats := []
  /-- Column sets with an index. -/
  indexes : List (List String) := []
  /-- Optional changelog write rate (rows/sec). -/
  writeRatePerSec : Option Float := none
  /-- Optional fraction of writes that are UPDATE/DELETE vs INSERT (`0.0..1.0`). -/
  updateRatio : Option Float := none
  deriving Repr

structure RelationshipStats where
  relationship : String
  edges : Option Nat := none
  /-- Distinct source keys. -/
  sources : Option Nat := none
  /-- Distinct target keys. -/
  targets : Option Nat := none
  deriving Repr

/-- Workload-level batch-access hint (e.g. GraphQL DataLoader `WHERE key = ANY($ids)`).
Lives in `Statistics` so every optimizer and entry point (SQL-to-SQL cost model,
Cypher/SPARQL/Gremlin lowering, and Flink materialization) shares it. -/
structure BatchAccessStats where
  /-- Optional query name; when `none`, applies to any query batch-filtering `table.keyColumn`. -/
  query : Option String := none
  /-- Source table carrying the batch-lookup key column. -/
  table : String
  /-- Column matched by `= ANY($ids)` (e.g. parent foreign key for `loadByParent` or PK for `loadByID`). -/
  keyColumn : String
  /-- Typical number of keys fetched per batch call (e.g. 50 for a list page). -/
  expectedBatchSize : Nat := 1
  /-- Optional parent entity group name (e.g. `"station"`) for coalescing sibling child rollups. -/
  group : Option String := none
  /-- Optional parent table anchoring the coalesced group sink (e.g. `"step"`). -/
  parentTable : Option String := none
  /-- Optional parent primary key column in `parentTable` (defaults to `"id"` when `parentTable` is set). -/
  parentKey : Option String := none
  /-- Optional JSONB field name when coalesced into a parent-keyed rollup sink. -/
  field : Option String := none
  /-- Rollup strategy: `"auto"` (use multiplicity stats), `"rollup"` (force JSONB rollup), or `"flat"`. -/
  rollupMode : String := "auto"
  /-- When `true`, caller reads the rolled-up `JSONB` column directly (no PG `jsonb_array_elements` unroll). -/
  directJsonb : Bool := false
  deriving Repr, Inhabited

/-- Monotonic terminal-state declaration for a table column (e.g. `status IN ('completed', 'failed')`
on a never-deleted table). Filtering to terminal states turns a CDC changelog into an append-only stream. -/
structure TerminalStateHint where
  table : String
  column : String
  values : List String := []
  deriving Repr, Inhabited

structure Statistics where
  tables : List TableStats := []
  relationships : List RelationshipStats := []
  batches : List BatchAccessStats := []
  terminalStates : List TerminalStateHint := []
  deriving Repr

/-- An optional field: absent or `null` gives `none`. -/
private def optField [FromWire β] (v : WireValue) (name : String) : Except String (Option β) :=
  match v.getObjVal? name with
  | .error _ | .ok .null => pure none
  | .ok x => (fromWire? x).map some |>.mapError (s!"{name}: " ++ ·)

private def optFloatField (v : WireValue) (name : String) : Except String (Option Float) :=
  match v.getObjVal? name with
  | .error _ | .ok .null => pure none
  | .ok (.num n) => pure (some n.toFloat)
  | .ok _ => throw s!"{name}: expected number"

private def listField [FromWire β] (v : WireValue) (name : String) : Except String (List β) :=
  return (← optField v name).getD []

instance : FromWire ColumnStats where
  fromWire? v := do
    let frequent : List (List WireValue) ← listField v "frequent"
    let frequent ← frequent.mapM fun
      | [value, count] => do pure (← StatValue.ofWire value, ← count.getNat?)
      | _ => throw "frequent: each entry is (list value rows)"
    pure { name := ← v.getObjValAs? String "name", distinct := ← optField v "distinct",
           nulls := ← optField v "nulls", frequent, histogram := ← listField v "histogram",
           avgMultiplicity := ← optFloatField v "avgMultiplicity",
           maxMultiplicity := ← optField v "maxMultiplicity",
           p99Multiplicity := ← optField v "p99Multiplicity" }

instance : FromWire TableStats where
  fromWire? v := do
    pure { name := ← v.getObjValAs? String "name", rows := ← optField v "rows",
           columns := ← listField v "columns", indexes := ← listField v "indexes",
           writeRatePerSec := ← optFloatField v "writeRatePerSec",
           updateRatio := ← optFloatField v "updateRatio" }

instance : FromWire RelationshipStats where
  fromWire? v := do
    pure { relationship := ← v.getObjValAs? String "relationship", edges := ← optField v "edges",
           sources := ← optField v "sources", targets := ← optField v "targets" }

instance : FromWire BatchAccessStats where
  fromWire? v := do
    let mode := (← optField v "rollupMode").getD "auto"
    if mode != "auto" && mode != "rollup" && mode != "flat" then
      throw s!"rollupMode: expected 'auto', 'rollup', or 'flat', got '{mode}'"
    pure { query := ← optField v "query",
           table := ← v.getObjValAs? String "table",
           keyColumn := ← v.getObjValAs? String "keyColumn",
           expectedBatchSize := (← optField v "expectedBatchSize").getD 1,
           group := ← optField v "group",
           parentTable := ← optField v "parentTable",
           parentKey := ← optField v "parentKey",
           field := ← optField v "field",
           rollupMode := mode,
           directJsonb := (← optField v "directJsonb").getD false }

instance : FromWire TerminalStateHint where
  fromWire? v := do
    pure { table := ← v.getObjValAs? String "table",
           column := ← v.getObjValAs? String "column",
           values := ← listField v "values" }

instance : FromWire Statistics where
  fromWire? v := do
    pure { tables := ← listField v "tables",
           relationships := ← listField v "relationships",
           batches := ← listField v "batches",
           terminalStates := ← listField v "terminalStates" }

/-- Check that the document describes the mapping's tables, columns and
relationships. Numbers are not checked against each other: statistics may be
stale, and stale numbers only affect plan choice. -/
def Statistics.validate (s : Statistics) (m : Mapping) : Except String Unit := do
  for t in s.tables do
    let some table := m.tables.find? (·.name == t.name)
      | throw s!"statistics: table {t.name} is not in the mapping"
    for c in t.columns do
      unless table.columns.any (·.name == c.name) do
        throw s!"statistics: table {t.name} has no column {c.name}"
      unless (c.histogram.zip c.histogram.tail).all (fun (a, b) => !((b.lt? a).getD true)) do
        throw s!"statistics: histogram of {t.name}.{c.name} must be ascending values of one kind"
    for ix in t.indexes do
      for col in ix do
        unless table.columns.any (·.name == col) do
          throw s!"statistics: index on {t.name} names unknown column {col}"
  for r in s.relationships do
    unless m.edges.any (·.relationship == r.relationship) do
      throw s!"statistics: relationship {r.relationship} is not in the mapping"
  for b in s.batches do
    let some table := m.tables.find? (·.name == b.table)
      | throw s!"statistics: batch hint table {b.table} is not in the mapping"
    unless table.columns.any (·.name == b.keyColumn) do
      throw s!"statistics: batch hint table {b.table} has no column {b.keyColumn}"
    if let some pt := b.parentTable then
      let some ptable := m.tables.find? (·.name == pt)
        | throw s!"statistics: batch hint parentTable {pt} is not in the mapping"
      let pk := b.parentKey.getD "id"
      unless ptable.columns.any (·.name == pk) do
        throw s!"statistics: batch hint parentTable {pt} has no column {pk}"
  for ts in s.terminalStates do
    let some table := m.tables.find? (·.name == ts.table)
      | throw s!"statistics: terminalStates table {ts.table} is not in the mapping"
    unless table.columns.any (·.name == ts.column) do
      throw s!"statistics: terminalStates table {ts.table} has no column {ts.column}"

def Statistics.table? (s : Statistics) (name : String) : Option TableStats :=
  s.tables.find? (·.name == name)

/-- Look up the most specific `BatchAccessStats` for `(table, keyColumn)` and optional `queryName?`.
Prefers an entry matching `queryName?`, then falls back to a table-wide entry (`query = none`). -/
def Statistics.batchHint? (s : Statistics) (table : String) (keyColumn : String)
    (queryName? : Option String := none) : Option BatchAccessStats :=
  let exact := queryName?.bind fun qn =>
    s.batches.find? fun b => b.table == table && b.keyColumn == keyColumn && b.query == some qn
  exact.orElse fun _ =>
    s.batches.find? fun b => b.table == table && b.keyColumn == keyColumn && b.query.isNone

/-- Look up a `BatchAccessStats` entry by query name alone (useful when the query joins multiple tables). -/
def Statistics.batchHintByQuery? (s : Statistics) (queryName : String) : Option BatchAccessStats :=
  s.batches.find? fun b => b.query == some queryName

/-- Whether `(table, column) = val` is declared a monotonic terminal state in `Statistics.terminalStates`. -/
def Statistics.isTerminalValue (s : Statistics) (table : String) (column : String) (val : String) : Bool :=
  s.terminalStates.any fun ts => ts.table == table && ts.column == column && ts.values.contains val

/-- Expected batch size for `WHERE table.keyColumn = ANY($ids)` (defaults to `defaultSize` when absent). -/
def Statistics.expectedBatchSize (s : Statistics) (table : String) (keyColumn : String)
    (queryName? : Option String := none) (defaultSize : Nat := 1) : Nat :=
  match s.batchHint? table keyColumn queryName? with
  | some b => max 1 b.expectedBatchSize
  | none => defaultSize

def TableStats.column? (t : TableStats) (name : String) : Option ColumnStats :=
  t.columns.find? (·.name == name)

/-- Non-null row count for a column given the table's total row count. -/
def ColumnStats.nonNullRows (c : ColumnStats) (totalRows : Float) : Float :=
  max 0.0 (totalRows - (c.nulls.getD 0).toFloat)

/-- Null fraction (`0.0..1.0`) for a column. -/
def ColumnStats.nullFraction (c : ColumnStats) (totalRows : Float) : Float :=
  if totalRows <= 0.0 then 0.0
  else min 1.0 (max 0.0 ((c.nulls.getD 0).toFloat / totalRows))

/-- Per-key multiplicity `(avgMultiplicity, peakMultiplicity)` for a column:
- `avg`: measured `avgMultiplicity`, else `nonNullRows / distinct` when `distinct > 0`, else `1.0`.
- `peak`: measured `maxMultiplicity`, else `p99Multiplicity`, else `max avg (max frequent count)`. -/
def ColumnStats.multiplicity (c : ColumnStats) (totalRows : Float) : Float × Float :=
  let nonNull := c.nonNullRows totalRows
  let avg : Float :=
    match c.avgMultiplicity with
    | some a => max 0.0 a
    | none =>
      match c.distinct with
      | some d => if d == 0 then 0.0 else max 1.0 (nonNull / d.toFloat)
      | none => 1.0
  let maxFreq : Float :=
    c.frequent.foldl (fun acc (_, n) => max acc n.toFloat) 0.0
  let peak : Float :=
    match c.maxMultiplicity with
    | some mx => mx.toFloat
    | none =>
      match c.p99Multiplicity with
      | some p99 => max p99.toFloat maxFreq
      | none => max avg maxFreq
  (avg, peak)

/-- Equality selectivity (`0.0..1.0`) for `col = val` (literal) or `col = $param` (`val? = none`). -/
def ColumnStats.selectivityEq (c : ColumnStats) (totalRows : Float) (val? : Option StatValue) : Float :=
  if totalRows <= 0.0 then 0.0
  else
    let nonNull := c.nonNullRows totalRows
    match val? with
    | some v =>
      let matchingRows : Float :=
        match c.frequent.find? (fun (x, _) => (x.eq? v).getD false) with
        | some (_, n) => n.toFloat
        | none =>
          let freqRows := (c.frequent.foldl (fun acc (p : StatValue × Nat) => acc + p.2) 0).toFloat
          match c.distinct with
          | some d =>
            let rest := d - c.frequent.length
            if rest == 0 then 0.0 else max 0.0 (nonNull - freqRows) / rest.toFloat
          | none => totalRows * 0.1
      min 1.0 (max 0.0 (matchingRows / totalRows))
    | none =>
      -- Parameterized equality `col = $1`: expected matching fraction = avgMultiplicity / totalRows.
      match c.avgMultiplicity with
      | some a => min 1.0 (max 0.0 (a / totalRows))
      | none =>
        match c.distinct with
        | some d => if d == 0 then 0.0 else min 1.0 (max 0.0 ((nonNull / d.toFloat) / totalRows))
        | none => 0.1

/-! ## Data Skew Analysis & Heavy-Hitter Detection

Skew metrics classify columns and identify hot keys ("heavy hitters") and
NULL-skewed columns from `Statistics`. These metrics drive verified skew-aware
query rewrites (`Optimize/SkewRewrite.lean`): stale or inaccurate skew numbers
can only affect performance, never query results. -/

/-- Qualitative classification of value-frequency skew on a column. -/
inductive SkewClass where
  | uniform
  | moderate
  | heavy
  | extreme
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Configurable thresholds for data-skew detection and skew-driven query rewrites. -/
structure SkewThresholds where
  /-- Minimum fraction of table rows (`0.0..1.0`) a single value must hold to be a heavy hitter. -/
  minHeavyFrac : Float := 0.05
  /-- Minimum ratio `valueRows / avgMultiplicity` for a value to be considered skewed. -/
  minSkewRatio : Float := 5.0
  /-- Minimum table row count before skew rewrites trigger (avoids splitting tiny tables). -/
  minTableRows : Nat := 1000
  /-- Minimum NULL fraction (`0.0..1.0`) to trigger NULL-skew join pre-filtering. -/
  minNullFrac : Float := 0.20
  /-- Maximum number of heavy-hitter hot keys to split into the hot branch. -/
  maxHotKeys : Nat := 8
  deriving Repr, Inhabited

/-- Convert a `StatValue` to an exact non-NULL `GraphIR.Lit` when possible.
Only exact integers, strings, and booleans are converted so that every emitted
literal is guaranteed non-NULL by `Scalar` (`ofLit_int_isSome`, `ofLit_string_isSome`,
`ofLit_bool`). -/
def StatValue.toLit? : StatValue → Option GraphIR.Lit
  | .bool b => some (.bool b)
  | .text s => some (.string s)
  | .num f =>
    if f.isFinite && !f.isNaN && f == Float.floor f && f >= -9.0e15 && f <= 9.0e15 then
      some (.int f.toInt64.toInt)
    else
      none

/-- Peak-to-average multiplicity ratio (`peak / max 1.0 avg`) measuring value skew.
A uniform column has `skewRatio ≈ 1.0`; heavy-hitter / Zipfian columns have `skewRatio >> 1`. -/
def ColumnStats.skewRatio (c : ColumnStats) (totalRows : Float) : Float :=
  let (avg, peak) := c.multiplicity totalRows
  if peak <= 0.0 then 1.0 else peak / max 1.0 avg

/-- Fraction of table rows covered by the single most frequent value (`0.0..1.0`). -/
def ColumnStats.topValueFraction (c : ColumnStats) (totalRows : Float) : Float :=
  if totalRows <= 0.0 then 0.0
  else
    let (_, peak) := c.multiplicity totalRows
    min 1.0 (max 0.0 (peak / totalRows))

/-- Heavy-hitter `(value, rowCount)` pairs from `c.frequent` whose frequency meets both
`minHeavyFrac * totalRows` and `minSkewRatio * avgMultiplicity`, sorted descending by
row count and capped at `cfg.maxHotKeys`. -/
def ColumnStats.heavyHitters (c : ColumnStats) (totalRows : Float)
    (cfg : SkewThresholds := {}) : List (StatValue × Nat) :=
  if totalRows < cfg.minTableRows.toFloat || totalRows <= 0.0 then []
  else
    let (avg, _) := c.multiplicity totalRows
    let minByFrac := cfg.minHeavyFrac * totalRows
    let minByRatio := cfg.minSkewRatio * max 1.0 avg
    let hot := c.frequent.filter fun (_, cnt) =>
      let cf := cnt.toFloat
      cf >= minByFrac && cf >= minByRatio
    let sorted := hot.mergeSort (fun a b => a.2 >= b.2)
    sorted.take cfg.maxHotKeys

/-- Non-NULL `GraphIR.Lit` values for the heavy hitters of column `c`. -/
def ColumnStats.heavyHitterLits (c : ColumnStats) (totalRows : Float)
    (cfg : SkewThresholds := {}) : List GraphIR.Lit :=
  (c.heavyHitters totalRows cfg).filterMap fun (v, _) => v.toLit?

/-- Whether column `c` exhibits NULL skew (high `nullFraction` on a non-trivial table). -/
def ColumnStats.hasNullSkew (c : ColumnStats) (totalRows : Float)
    (cfg : SkewThresholds := {}) : Bool :=
  totalRows >= cfg.minTableRows.toFloat && c.nullFraction totalRows >= cfg.minNullFrac

/-- Qualitative skew classification of column `c`. -/
def ColumnStats.skewClass (c : ColumnStats) (totalRows : Float)
    (cfg : SkewThresholds := {}) : SkewClass :=
  let ratio := c.skewRatio totalRows
  let topFrac := c.topValueFraction totalRows
  if topFrac >= 0.25 || ratio >= 50.0 then .extreme
  else if topFrac >= cfg.minHeavyFrac && ratio >= cfg.minSkewRatio then .heavy
  else if ratio >= 2.0 then .moderate
  else .uniform

/-- Structured skew report for a single `(table, column)` pair. -/
structure ColumnSkewReport where
  table : String
  column : String
  totalRows : Nat
  skewClass : SkewClass
  skewRatio : Float
  nullFraction : Float
  hasNullSkew : Bool
  heavyHitters : List (StatValue × Nat)
  deriving Repr

/-- Summarize all skewed columns (either heavy hitters or NULL skew) across `Statistics`. -/
def Statistics.skewSummary (s : Statistics) (cfg : SkewThresholds := {}) : List ColumnSkewReport :=
  s.tables.flatMap fun t =>
    let rows := t.rows.getD 0
    let rf := rows.toFloat
    t.columns.filterMap fun c =>
      let hh := c.heavyHitters rf cfg
      let ns := c.hasNullSkew rf cfg
      if hh.isEmpty && !ns then none
      else some {
        table := t.name
        column := c.name
        totalRows := rows
        skewClass := c.skewClass rf cfg
        skewRatio := c.skewRatio rf
        nullFraction := c.nullFraction rf
        hasNullSkew := ns
        heavyHitters := hh
      }

/-- Look up heavy-hitter literals for `table.column` from `Statistics`. -/
def Statistics.heavyHitterLits (s : Statistics) (table col : String)
    (cfg : SkewThresholds := {}) : List GraphIR.Lit :=
  match s.table? table with
  | none => []
  | some t =>
    match t.column? col with
    | none => []
    | some c => c.heavyHitterLits (t.rows.getD 0).toFloat cfg

/-- Whether `table.column` has NULL skew according to `Statistics`. -/
def Statistics.hasNullSkew (s : Statistics) (table col : String)
    (cfg : SkewThresholds := {}) : Bool :=
  match s.table? table with
  | none => false
  | some t =>
    match t.column? col with
    | none => false
    | some c => c.hasNullSkew (t.rows.getD 0).toFloat cfg

end CypherLean
