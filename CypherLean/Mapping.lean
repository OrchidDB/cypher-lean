import CypherLean.Basic

/-!
# Table-backed graph mappings and the property graph they denote

`graphOf` is the meaning of a mapping: each row of a node table is a node
whose identity is its label and key tuple; each row of an edge table is an
edge, identified by its relationship type and id tuple, between the node
identities named by its endpoint key columns.

`ValidDb` is the data precondition of the correctness theorem: node key
columns and edge id columns are non-NULL and unique in their tables, as a
primary key guarantees.
-/

namespace CypherLean

structure Column where
  name : String
  type : Ty
  nullable : Bool
  /-- The column's declared SQL type in the source database (e.g. `uuid`, `timestamptz`,
  a user enum), when known. Materialized tables reuse it so serving queries keep the
  source's parameter and result types. -/
  sqlType : Option String := none
  deriving Repr

instance : ToWire Column where
  toWire v := WireValue.mkObj
    ([("name", toWire v.name), ("type", toWire v.type), ("nullable", toWire v.nullable)] ++
      (match v.sqlType with | some t => [("sqlType", toWire t)] | none => []))

instance : FromWire Column where
  fromWire? value := do
    let name ← value.getObjValAs? String "name"
    let type ← value.getObjValAs? Ty "type"
    let nullable ← value.getObjValAs? Bool "nullable"
    let sqlType := (value.getObjValAs? (Option String) "sqlType").toOption.join
    pure { name, type, nullable, sqlType }

/-- How a physical table behaves in a streaming / partial-materialization topology.
- `static`: resident in PostgreSQL only (not ingested through Flink).
- `appendStream`: append-only event stream in Flink with an event-time column and watermark.
- `versionedTable`: distinct / primary-keyed changelog or upsert table in Flink with an
  event-time column, eligible as the build side of `FOR SYSTEM_TIME AS OF` temporal joins. -/
inductive TableKind where
  | static
  | appendStream
  | versionedTable
  deriving Repr, DecidableEq

wire_enum TableKind [static, appendStream, versionedTable]

/-- Watermark declaration for a Flink streaming table:
`WATERMARK FOR <column> AS <column> - <outOfOrdernessMs as an interval>`. -/
structure WatermarkSpec where
  column : String
  outOfOrdernessMs : Nat := 0
  /-- When set, `column` is not a table column but the source connector's metadata field of
  this name (e.g. CDC `op_ts`, the change's commit time): a state table's version time. -/
  metadata : Option String := none
  /-- When set, `column` is a computed column with this Flink SQL expression over the
  table's columns (e.g. ``COALESCE(`modified`, `created`)``). -/
  computed : Option String := none
  deriving Repr, DecidableEq

instance : ToWire WatermarkSpec where
  toWire w := WireValue.mkObj
    ([("column", toWire w.column), ("outOfOrdernessMs", toWire w.outOfOrdernessMs)] ++
      (match w.metadata with | some md => [("metadata", toWire md)] | none => []) ++
      (match w.computed with | some e => [("computed", toWire e)] | none => []))

instance : FromWire WatermarkSpec where
  fromWire? j := do
    let column ← j.getObjValAs? String "column"
    let outOfOrdernessMs := (j.getObjValAs? Nat "outOfOrdernessMs").toOption.getD 0
    let metadata := (j.getObjValAs? (Option String) "metadata").toOption.join
    let computed := (j.getObjValAs? (Option String) "computed").toOption.join
    pure { column, outOfOrdernessMs, metadata, computed }

/-- Optional streaming metadata attached to a `Table` in `Mapping`. -/
structure StreamMeta where
  kind : TableKind := .static
  /-- Primary key columns (for Flink `PRIMARY KEY (...) NOT ENFORCED`, versioned tables, and upsert sinks). -/
  primaryKey : List String := []
  /-- Event-time column and watermark strategy (when the table has a Flink `ROWTIME` attribute). -/
  watermark : Option WatermarkSpec := none
  /-- Columns the workload may change after insert (`UPDATE ... SET`, `ON CONFLICT DO UPDATE SET`,
  trigger assignments). `none` means unknown: every column is treated as mutable. -/
  mutableColumns : Option (List String) := none
  /-- Whether rows of this table may be hard-deleted (`DELETE` / `TRUNCATE`). -/
  hardDeletes : Bool := true
  /-- Estimated row count (e.g. `pg_class.reltuples`), when known. -/
  estimatedRows : Option Nat := none
  /-- Estimated distinct values per column (e.g. from `pg_stats.n_distinct`), when known. -/
  distinctValues : List (String × Nat) := []
  /-- Column lists of the table's plain btree indexes (PK first), when known. -/
  indexes : List (List String) := []
  /-- How long the application needs this table's rows to take part in joins after their last
  change (milliseconds), when declared. Bounds Flink join state for an event table through a
  `STATE_TTL` hint; without it an event table never forms a regular-join side. -/
  retentionMs : Option Nat := none
  deriving Repr, DecidableEq

/-- An event table: rows are facts that are never updated (deletes only retract them), stamped
with an immutable event time. Its row count grows with history, so Flink must not keep its rows
in regular-join state (unless `retentionMs` bounds them); it is decorated with state tables
through event-time temporal joins instead. -/
def StreamMeta.isEventTable (s : StreamMeta) : Bool :=
  match s.watermark with
  | none => false
  | some wm => wm.computed.isNone && wm.metadata.isNone &&
      (s.kind == .appendStream || s.mutableColumns == some [])

/-- Whether `col` is never changed after its row is inserted. -/
def StreamMeta.isImmutableCol (s : StreamMeta) (col : String) : Bool :=
  match s.mutableColumns with
  | some cs => !cs.contains col
  | none => s.kind == .appendStream

instance : ToWire StreamMeta where
  toWire s := WireValue.mkObj
    [("kind", toWire s.kind), ("primaryKey", toWire s.primaryKey), ("watermark", toWire s.watermark),
     ("mutableColumns", toWire s.mutableColumns), ("hardDeletes", toWire s.hardDeletes),
     ("estimatedRows", toWire s.estimatedRows),
     ("distinctValues", WireValue.mkObj (s.distinctValues.map fun (c, n) => (c, toWire n))),
     ("indexes", toWire s.indexes), ("retentionMs", toWire s.retentionMs)]

instance : FromWire StreamMeta where
  fromWire? j := do
    let kind := (j.getObjValAs? TableKind "kind").toOption.getD .static
    let primaryKey := (j.getObjValAs? (List String) "primaryKey").toOption.getD []
    let watermark := (j.getObjValAs? (Option WatermarkSpec) "watermark").toOption.join
    let mutableColumns := (j.getObjValAs? (Option (List String)) "mutableColumns").toOption.join
    let hardDeletes := (j.getObjValAs? Bool "hardDeletes").toOption.getD true
    let estimatedRows := (j.getObjValAs? (Option Nat) "estimatedRows").toOption.join
    let distinctValues : List (String × Nat) :=
      match j.getObjVal? "distinctValues" with
      | .ok (.obj kvs) => kvs.filterMap fun (k, v) => (fromWire? (α := Nat) v).toOption.map (k, ·)
      | _ => []
    let indexes := (j.getObjValAs? (List (List String)) "indexes").toOption.getD []
    let retentionMs := (j.getObjValAs? (Option Nat) "retentionMs").toOption.join
    pure { kind, primaryKey, watermark, mutableColumns, hardDeletes, estimatedRows, distinctValues, indexes,
           retentionMs }

/-- Comparison operator for single-column `CHECK` constraints. -/
inductive CheckOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq

/-- Declarative single-column `CHECK` constraint harvested from SQL `CREATE TABLE` DDL. -/
inductive CheckConstraint where
  | intCmp (col : String) (op : CheckOp) (val : Int)
  | strNeq (col : String) (val : String)
  | strIn (col : String) (vals : List String)
  deriving Repr, DecidableEq

def CheckConstraint.col : CheckConstraint → String
  | .intCmp c _ _ => c
  | .strNeq c _ => c
  | .strIn c _ => c

/-- Kind of columnar, search, or range index declared on a physical table in `Mapping`.
Used by `Cost.lean` (anchor selection, join ordering, `PREWHERE`/predicate scoring) and
storage-aware rewrite passes without coupling `Sql.Select` to engine-specific operators. -/
inductive ColumnarIndexKind where
  | btree
  | bkd
  | inverted
  | bloom
  | ngramBloom
  | bitmap
  | fst
  | zoneMap
  | starTree
  | vectorAnn
  | custom
  deriving Repr, DecidableEq

wire_enum ColumnarIndexKind [btree, bkd, inverted, bloom, ngramBloom, bitmap, fst, zoneMap, starTree, vectorAnn, custom]

/-- A single index or custom index method declared on a table in `Mapping`. -/
structure ColumnarIndexSpec where
  name : String
  kind : ColumnarIndexKind
  columns : List String
  /-- Optional declarative pattern tag (e.g. `"fts_match"`, `"knn_l2"`) for `access.custom-index-method`. -/
  pattern : Option String := none
  deriving Repr, DecidableEq

instance : ToWire ColumnarIndexSpec where
  toWire idx := WireValue.mkObj
    ([("name", toWire idx.name), ("kind", toWire idx.kind), ("columns", toWire idx.columns)] ++
      (match idx.pattern with | some p => [("pattern", toWire p)] | none => []))

instance : FromWire ColumnarIndexSpec where
  fromWire? j := do
    let name ← j.getObjValAs? String "name"
    let kind ← j.getObjValAs? ColumnarIndexKind "kind"
    let columns ← j.getObjValAs? (List String) "columns"
    let pattern := (j.getObjValAs? (Option String) "pattern").toOption.join
    pure { name, kind, columns, pattern }

/-- Optional columnar, search, and physical-layout metadata attached to a `Table` in `Mapping`.
Enables index-aware costing (BKD/range/inverted/Bloom/bitmap/FST/zone-map/ANN), sort-key prefix
exploitation, shard colocation, `LowCardinality` dictionary awareness, and storage rollup routing. -/
structure ColumnarMeta where
  /-- Physical sorting/clustering key prefix (e.g. ClickHouse `ORDER BY`, Doris/StarRocks key). -/
  sortKey : List String := []
  /-- Partitioning columns (time/range/list partitioning). -/
  partitionKey : List String := []
  /-- Sharding/bucketing columns for colocated shard joins & local `GROUP BY`. -/
  shardKey : List String := []
  /-- Number of shards/buckets (must match across tables for colocation). -/
  shardCount : Option Nat := none
  /-- Declared columnar, search, range (BKD), skipping, or custom indexes. -/
  indexes : List ColumnarIndexSpec := []
  /-- Columns stored with global / `LowCardinality` dictionary encoding. -/
  lowCardinalityCols : List String := []
  /-- When set, the table is an `AggregatingMergeTree` / Aggregate-Key table pre-aggregated by these keys. -/
  preAggregatedKeys : Option (List String) := none
  /-- Storage-level pre-sorted or pre-aggregated projections `(projectionName, keyColumns)`. -/
  projections : List (String × List String) := []
  deriving Repr, DecidableEq

def ColumnarMeta.isSortKeyPrefix (cm : ColumnarMeta) (cols : List String) : Bool :=
  !cols.isEmpty && cols.length ≤ cm.sortKey.length &&
    (cols.zip cm.sortKey).all fun (a, b) => a == b

def ColumnarMeta.hasLeadingSortKey (cm : ColumnarMeta) (col : String) : Bool :=
  cm.sortKey.head? == some col

def ColumnarMeta.hasIndexOn (cm : ColumnarMeta) (col : String) (kinds : List ColumnarIndexKind) : Bool :=
  cm.indexes.any fun idx =>
    kinds.contains idx.kind && (idx.columns.head? == some col || idx.columns.contains col)

def ColumnarMeta.isLowCardinality (cm : ColumnarMeta) (col : String) : Bool :=
  cm.lowCardinalityCols.contains col

def ColumnarMeta.isColocatedWith (a b : ColumnarMeta) (aCols bCols : List String) : Bool :=
  !a.shardKey.isEmpty && a.shardKey == aCols && b.shardKey == bCols &&
    a.shardCount.isSome && a.shardCount == b.shardCount

def ColumnarMeta.matchingCustomIndex (cm : ColumnarMeta) (col : String) (pat : String) : Option ColumnarIndexSpec :=
  cm.indexes.find? fun idx =>
    idx.kind == .custom && idx.columns.contains col && idx.pattern == some pat

instance : ToWire ColumnarMeta where
  toWire cm := WireValue.mkObj
    [("sortKey", toWire cm.sortKey), ("partitionKey", toWire cm.partitionKey),
     ("shardKey", toWire cm.shardKey), ("shardCount", toWire cm.shardCount),
     ("indexes", toWire cm.indexes), ("lowCardinalityCols", toWire cm.lowCardinalityCols),
     ("preAggregatedKeys", toWire cm.preAggregatedKeys),
     ("projections", WireValue.mkObj (cm.projections.map fun (n, ks) => (n, toWire ks)))]

instance : FromWire ColumnarMeta where
  fromWire? j := do
    let sortKey := (j.getObjValAs? (List String) "sortKey").toOption.getD []
    let partitionKey := (j.getObjValAs? (List String) "partitionKey").toOption.getD []
    let shardKey := (j.getObjValAs? (List String) "shardKey").toOption.getD []
    let shardCount := (j.getObjValAs? (Option Nat) "shardCount").toOption.join
    let indexes := (j.getObjValAs? (List ColumnarIndexSpec) "indexes").toOption.getD []
    let lowCardinalityCols := (j.getObjValAs? (List String) "lowCardinalityCols").toOption.getD []
    let preAggregatedKeys := (j.getObjValAs? (Option (List String)) "preAggregatedKeys").toOption.join
    let projections : List (String × List String) :=
      match j.getObjVal? "projections" with
      | .ok (.obj kvs) => kvs.filterMap fun (k, v) => (fromWire? (α := List String) v).toOption.map (k, ·)
      | _ => []
    pure { sortKey, partitionKey, shardKey, shardCount, indexes, lowCardinalityCols, preAggregatedKeys, projections }

structure Table where
  name : String
  columns : List Column
  stream : Option StreamMeta := none
  checkConstraints : List CheckConstraint := []
  columnar : Option ColumnarMeta := none
  deriving Repr

instance : ToWire Table where
  toWire t :=
    let base := [("name", toWire t.name), ("columns", toWire t.columns)]
    let withStream := match t.stream with
      | none => base
      | some s => base ++ [("stream", toWire s)]
    let withCol := match t.columnar with
      | none => withStream
      | some cm => withStream ++ [("columnar", toWire cm)]
    WireValue.mkObj withCol

instance : FromWire Table where
  fromWire? j := do
    let name ← j.getObjValAs? String "name"
    let columns ← j.getObjValAs? (List Column) "columns"
    let stream := (j.getObjValAs? (Option StreamMeta) "stream").toOption.join
    let columnar := (j.getObjValAs? (Option ColumnarMeta) "columnar").toOption.join
    pure { name, columns, stream, columnar }

structure SubtypeSpec where
  column : String
  values : List (String × String)
  deriving Repr, DecidableEq

instance : FromWire SubtypeSpec where
  fromWire? value := do
    pure ⟨← value.getObjValAs? _ "column", ← value.getObjValAs? _ "values"⟩

structure NodeMapping where
  label : String
  table : String
  key : List String
  properties : List (String × String)
  subtypes : Option SubtypeSpec := none
  deriving Repr, DecidableEq

instance : FromWire NodeMapping where
  fromWire? j := do
    let label ← j.getObjValAs? String "label"
    let table ← j.getObjValAs? String "table"
    let key ← j.getObjValAs? (List String) "key"
    let properties ← j.getObjValAs? (List (String × String)) "properties"
    let subtypes : Option SubtypeSpec ←
      match j.getObjVal? "subtypes" with
      | .ok .null => pure none
      | .ok v => some <$> fromWire? v
      | .error _ => pure none
    pure { label, table, key, properties, subtypes }

structure EdgeMapping where
  relationship : String
  table : String
  sourceLabel : String
  targetLabel : String
  sourceKey : List String
  targetKey : List String
  id : List String
  properties : List (String × String)
  /-- Declared: following these relationships never returns to a node, so the
  relationship table has a topological order (`EdgeShape`). -/
  acyclic : Bool := false
  /-- Declared: no relationship ends at a node where another one starts, so no
  trail has more than one relationship (`EdgeShape`). -/
  unchained : Bool := false
  deriving Repr, DecidableEq

instance : FromWire EdgeMapping where
  fromWire? value := do
    let flag (name : String) : Except String Bool :=
      match value.getObjVal? name with
      | .ok .null | .error _ => pure false
      | .ok v => fromWire? v
    pure ⟨← value.getObjValAs? _ "relationship",
      ← value.getObjValAs? _ "table",
      ← value.getObjValAs? _ "sourceLabel",
      ← value.getObjValAs? _ "targetLabel",
      ← value.getObjValAs? _ "sourceKey",
      ← value.getObjValAs? _ "targetKey",
      ← value.getObjValAs? _ "id",
      ← value.getObjValAs? _ "properties",
      ← flag "acyclic",
      ← flag "unchained"⟩

inductive Side where
  | source | target
  deriving Repr, DecidableEq

instance : FromWire Side where
  fromWire? value := do
    let tag ← value.getStr?
    match tag with
    | "source" => pure .source
    | "target" => pure .target
    | other => throw s!"unknown Side constructor {other}"

/-- Expressions of computed relationships, over the two endpoint rows. -/
inductive PExpr where
  | col (side : Side) (column : String)
  | lit (value : GraphIR.Lit)
  | cmp (op : CmpOp) (a b : PExpr)
  | arith (op : ArithOp) (a b : PExpr)
  | abs (a : PExpr)
  | and (a b : PExpr)
  | or (a b : PExpr)
  | not (a : PExpr)
  /-- Built-in PostgreSQL function or user-defined scalar UDF declared in `Mapping.functions`. -/
  | fn (name : String) (args : List PExpr)
  deriving Repr

private partial def decodePExpr (value : WireValue) : Except String PExpr := do
  let (tag, fields) ← value.tagged?
  match tag with
  | "col" => pure (.col (← fields.getObjValAs? _ "side") (← fields.getObjValAs? _ "column"))
  | "lit" => pure (.lit (← fields.getObjValAs? _ "value"))
  | "cmp" => pure (.cmp
      (← fields.getObjValAs? _ "op")
      (← decodePExpr (← fields.getObjVal? "a"))
      (← decodePExpr (← fields.getObjVal? "b")))
  | "arith" => pure (.arith
      (← fields.getObjValAs? _ "op")
      (← decodePExpr (← fields.getObjVal? "a"))
      (← decodePExpr (← fields.getObjVal? "b")))
  | "abs" => pure (.abs (← decodePExpr (← fields.getObjVal? "a")))
  | "and" => pure (.and
      (← decodePExpr (← fields.getObjVal? "a"))
      (← decodePExpr (← fields.getObjVal? "b")))
  | "or" => pure (.or
      (← decodePExpr (← fields.getObjVal? "a"))
      (← decodePExpr (← fields.getObjVal? "b")))
  | "not" => pure (.not (← decodePExpr (← fields.getObjVal? "a")))
  | "fn" => pure (.fn
      (← fields.getObjValAs? _ "name")
      (← (WireValue.decodeList decodePExpr) (← fields.getObjVal? "args")))
  | other => throw s!"unknown PExpr constructor {other}"

instance : FromWire PExpr := ⟨decodePExpr⟩

mutual
def PExpr.beq : PExpr → PExpr → Bool
  | .col s1 c1, .col s2 c2 => s1 == s2 && c1 == c2
  | .lit l1, .lit l2 => l1 == l2
  | .cmp o1 a1 b1, .cmp o2 a2 b2 => o1 == o2 && PExpr.beq a1 a2 && PExpr.beq b1 b2
  | .arith o1 a1 b1, .arith o2 a2 b2 => o1 == o2 && PExpr.beq a1 a2 && PExpr.beq b1 b2
  | .abs a1, .abs a2 => PExpr.beq a1 a2
  | .and a1 b1, .and a2 b2 => PExpr.beq a1 a2 && PExpr.beq b1 b2
  | .or a1 b1, .or a2 b2 => PExpr.beq a1 a2 && PExpr.beq b1 b2
  | .not a1, .not a2 => PExpr.beq a1 a2
  | .fn n1 xs1, .fn n2 xs2 => n1 == n2 && PExpr.beqList xs1 xs2
  | _, _ => false

def PExpr.beqList : List PExpr → List PExpr → Bool
  | [], [] => true
  | x :: xs, y :: ys => PExpr.beq x y && PExpr.beqList xs ys
  | _, _ => false
end

mutual
def PExpr.decEq : (a b : PExpr) → Decidable (a = b)
  | .col s1 c1, .col s2 c2 =>
    match _root_.decEq s1 s2, _root_.decEq c1 c2 with
    | .isTrue h1, .isTrue h2 => .isTrue (h1 ▸ h2 ▸ rfl)
    | .isFalse h, _ => .isFalse fun e => h (PExpr.col.inj e).1
    | _, .isFalse h => .isFalse fun e => h (PExpr.col.inj e).2
  | .lit l1, .lit l2 =>
    match _root_.decEq l1 l2 with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (PExpr.lit.inj e)
  | .cmp o1 a1 b1, .cmp o2 a2 b2 =>
    match _root_.decEq o1 o2, PExpr.decEq a1 a2, PExpr.decEq b1 b2 with
    | .isTrue h1, .isTrue h2, .isTrue h3 => .isTrue (h1 ▸ h2 ▸ h3 ▸ rfl)
    | .isFalse h, _, _ => .isFalse fun e => h (PExpr.cmp.inj e).1
    | _, .isFalse h, _ => .isFalse fun e => h (PExpr.cmp.inj e).2.1
    | _, _, .isFalse h => .isFalse fun e => h (PExpr.cmp.inj e).2.2
  | .arith o1 a1 b1, .arith o2 a2 b2 =>
    match _root_.decEq o1 o2, PExpr.decEq a1 a2, PExpr.decEq b1 b2 with
    | .isTrue h1, .isTrue h2, .isTrue h3 => .isTrue (h1 ▸ h2 ▸ h3 ▸ rfl)
    | .isFalse h, _, _ => .isFalse fun e => h (PExpr.arith.inj e).1
    | _, .isFalse h, _ => .isFalse fun e => h (PExpr.arith.inj e).2.1
    | _, _, .isFalse h => .isFalse fun e => h (PExpr.arith.inj e).2.2
  | .abs a1, .abs a2 =>
    match PExpr.decEq a1 a2 with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (PExpr.abs.inj e)
  | .and a1 b1, .and a2 b2 =>
    match PExpr.decEq a1 a2, PExpr.decEq b1 b2 with
    | .isTrue h1, .isTrue h2 => .isTrue (h1 ▸ h2 ▸ rfl)
    | .isFalse h, _ => .isFalse fun e => h (PExpr.and.inj e).1
    | _, .isFalse h => .isFalse fun e => h (PExpr.and.inj e).2
  | .or a1 b1, .or a2 b2 =>
    match PExpr.decEq a1 a2, PExpr.decEq b1 b2 with
    | .isTrue h1, .isTrue h2 => .isTrue (h1 ▸ h2 ▸ rfl)
    | .isFalse h, _ => .isFalse fun e => h (PExpr.or.inj e).1
    | _, .isFalse h => .isFalse fun e => h (PExpr.or.inj e).2
  | .not a1, .not a2 =>
    match PExpr.decEq a1 a2 with
    | .isTrue h => .isTrue (h ▸ rfl)
    | .isFalse h => .isFalse fun e => h (PExpr.not.inj e)
  | .fn n1 xs1, .fn n2 xs2 =>
    match _root_.decEq n1 n2, PExpr.decEqList xs1 xs2 with
    | .isTrue h1, .isTrue h2 => .isTrue (h1 ▸ h2 ▸ rfl)
    | .isFalse h, _ => .isFalse fun e => h (PExpr.fn.inj e).1
    | _, .isFalse h => .isFalse fun e => h (PExpr.fn.inj e).2
  | .col _ _, .lit _ | .col _ _, .cmp _ _ _ | .col _ _, .arith _ _ _ | .col _ _, .abs _ | .col _ _, .and _ _ | .col _ _, .or _ _ | .col _ _, .not _ | .col _ _, .fn _ _
  | .lit _, .col _ _ | .lit _, .cmp _ _ _ | .lit _, .arith _ _ _ | .lit _, .abs _ | .lit _, .and _ _ | .lit _, .or _ _ | .lit _, .not _ | .lit _, .fn _ _
  | .cmp _ _ _, .col _ _ | .cmp _ _ _, .lit _ | .cmp _ _ _, .arith _ _ _ | .cmp _ _ _, .abs _ | .cmp _ _ _, .and _ _ | .cmp _ _ _, .or _ _ | .cmp _ _ _, .not _ | .cmp _ _ _, .fn _ _
  | .arith _ _ _, .col _ _ | .arith _ _ _, .lit _ | .arith _ _ _, .cmp _ _ _ | .arith _ _ _, .abs _ | .arith _ _ _, .and _ _ | .arith _ _ _, .or _ _ | .arith _ _ _, .not _ | .arith _ _ _, .fn _ _
  | .abs _, .col _ _ | .abs _, .lit _ | .abs _, .cmp _ _ _ | .abs _, .arith _ _ _ | .abs _, .and _ _ | .abs _, .or _ _ | .abs _, .not _ | .abs _, .fn _ _
  | .and _ _, .col _ _ | .and _ _, .lit _ | .and _ _, .cmp _ _ _ | .and _ _, .arith _ _ _ | .and _ _, .abs _ | .and _ _, .or _ _ | .and _ _, .not _ | .and _ _, .fn _ _
  | .or _ _, .col _ _ | .or _ _, .lit _ | .or _ _, .cmp _ _ _ | .or _ _, .arith _ _ _ | .or _ _, .abs _ | .or _ _, .and _ _ | .or _ _, .not _ | .or _ _, .fn _ _
  | .not _, .col _ _ | .not _, .lit _ | .not _, .cmp _ _ _ | .not _, .arith _ _ _ | .not _, .abs _ | .not _, .and _ _ | .not _, .or _ _ | .not _, .fn _ _
  | .fn _ _, .col _ _ | .fn _ _, .lit _ | .fn _ _, .cmp _ _ _ | .fn _ _, .arith _ _ _ | .fn _ _, .abs _ | .fn _ _, .and _ _ | .fn _ _, .or _ _ | .fn _ _, .not _ =>
    .isFalse (by intro h; cases h)

def PExpr.decEqList : (a b : List PExpr) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse (by intro h; cases h)
  | _ :: _, [] => .isFalse (by intro h; cases h)
  | x :: xs, y :: ys =>
    match PExpr.decEq x y, PExpr.decEqList xs ys with
    | .isTrue h1, .isTrue h2 => .isTrue (h1 ▸ h2 ▸ rfl)
    | .isFalse h, _ => .isFalse fun e => h (List.cons.inj e).1
    | _, .isFalse h => .isFalse fun e => h (List.cons.inj e).2
end

instance : DecidableEq PExpr := PExpr.decEq

/-- A PostgreSQL scalar function (built-in or user-defined) declared in the mapping. -/
structure FunctionDecl where
  name : String
  sqlName : String
  argTypes : List Ty
  returnType : Ty
  deriving Repr, DecidableEq

wire_struct FunctionDecl [name, sqlName, argTypes, returnType]

/-- An argument of a PostgreSQL set-returning table function. -/
structure TableFnArg where
  column : String
  paramName : Option String := none
  defaultValue : Option GraphIR.Lit := none
  optional : Bool := false
  deriving Repr, DecidableEq

instance : ToWire TableFnArg where
  toWire value := WireValue.mkObj
    [("column", toWire value.column),
      ("paramName", toWire value.paramName),
      ("defaultValue", toWire value.defaultValue),
      ("optional", toWire value.optional)]

instance : FromWire TableFnArg where
  fromWire? j := do
    let column ← j.getObjValAs? String "column"
    let paramName := (j.getObjValAs? (Option String) "paramName").toOption.join
    let defaultValue := (j.getObjValAs? (Option GraphIR.Lit) "defaultValue").toOption.join
    let optional := (j.getObjValAs? Bool "optional").toOption.getD false
    pure ⟨column, paramName, defaultValue, optional⟩

/-- A logical table backed by a PostgreSQL set-returning table function. -/
structure TableFunctionDecl where
  table : String
  sqlFunction : String
  arguments : List TableFnArg
  deriving Repr, DecidableEq

wire_struct TableFunctionDecl [table, sqlFunction, arguments]

/-- Window functions for dependent tables mapped to PostgreSQL `OVER (...)`. -/
inductive WindowFn where
  | rowNumber
  | rank
  | denseRank
  | lag (column : String) (offset : Nat)
  | lead (column : String) (offset : Nat)
  | sum (column : String)
  | avg (column : String)
  | min (column : String)
  | max (column : String)
  | count (column : Option String)
  deriving Repr, DecidableEq

instance : ToWire WindowFn where
  toWire
    | .rowNumber => .str "rowNumber"
    | .rank => .str "rank"
    | .denseRank => .str "denseRank"
    | .lag field0 field1 =>
      WireValue.tag "lag" [("column", toWire field0), ("offset", toWire field1)]
    | .lead field0 field1 =>
      WireValue.tag "lead" [("column", toWire field0), ("offset", toWire field1)]
    | .sum field0 =>
      WireValue.tag "sum" [("column", toWire field0)]
    | .avg field0 =>
      WireValue.tag "avg" [("column", toWire field0)]
    | .min field0 =>
      WireValue.tag "min" [("column", toWire field0)]
    | .max field0 =>
      WireValue.tag "max" [("column", toWire field0)]
    | .count field0 =>
      WireValue.tag "count" [("column", toWire field0)]

instance : FromWire WindowFn where
  fromWire? value := do
    let (tag, fields) ← value.tagged?
    match tag with
    | "rowNumber" => pure .rowNumber
    | "rank" => pure .rank
    | "denseRank" => pure .denseRank
    | "lag" => pure (.lag (← fields.getObjValAs? _ "column") (← fields.getObjValAs? _ "offset"))
    | "lead" => pure (.lead (← fields.getObjValAs? _ "column") (← fields.getObjValAs? _ "offset"))
    | "sum" => pure (.sum (← fields.getObjValAs? _ "column"))
    | "avg" => pure (.avg (← fields.getObjValAs? _ "column"))
    | "min" => pure (.min (← fields.getObjValAs? _ "column"))
    | "max" => pure (.max (← fields.getObjValAs? _ "column"))
    | "count" => pure (.count (← fields.getObjValAs? _ "column"))
    | other => throw s!"unknown WindowFn constructor {other}"

structure WindowCol where
  alias : String
  fn : WindowFn
  partitionBy : List String
  orderBy : List (String × GraphIR.SortDir)
  deriving Repr, DecidableEq

wire_struct WindowCol [alias, fn, partitionBy, orderBy]

/-- A dependent table computed from a base table via PostgreSQL window functions. -/
structure DependentTable where
  name : String
  sourceTable : String
  passThrough : List String
  windows : List WindowCol
  deriving Repr, DecidableEq

wire_struct DependentTable [name, sourceTable, passThrough, windows]

/-- A relationship defined by a predicate between its endpoints rather than
by a table. With `orderBy`/`limit`, each source keeps only its first
`limit` targets in that order (ascending keys, NULLs last). -/
structure ComputedEdge where
  relationship : String
  sourceLabel : String
  targetLabel : String
  predicate : PExpr
  properties : List (String × PExpr)
  orderBy : List (PExpr × GraphIR.SortDir)
  limit : Option Nat
  deriving Repr, DecidableEq

instance : FromWire ComputedEdge where
  fromWire? value := do
    pure ⟨← value.getObjValAs? _ "relationship",
      ← value.getObjValAs? _ "sourceLabel",
      ← value.getObjValAs? _ "targetLabel",
      ← value.getObjValAs? _ "predicate",
      ← value.getObjValAs? _ "properties",
      ← value.getObjValAs? _ "orderBy",
      ← value.getObjValAs? _ "limit"⟩

structure Mapping where
  nodes : List NodeMapping
  edges : List EdgeMapping
  computed : List ComputedEdge
  tables : List Table
  functions : List FunctionDecl := []
  tableFunctions : List TableFunctionDecl := []
  dependentTables : List DependentTable := []
  deriving Repr

instance : FromWire Mapping where
  fromWire? j := do
    let nodes ← j.getObjValAs? (List NodeMapping) "nodes"
    let edges ← j.getObjValAs? (List EdgeMapping) "edges"
    let computed := (j.getObjValAs? (List ComputedEdge) "computed").toOption.getD []
    let tables ← j.getObjValAs? (List Table) "tables"
    let functions := (j.getObjValAs? (List FunctionDecl) "functions").toOption.getD []
    let tableFunctions := (j.getObjValAs? (List TableFunctionDecl) "tableFunctions").toOption.getD []
    let dependentTables := (j.getObjValAs? (List DependentTable) "dependentTables").toOption.getD []
    pure ⟨nodes, edges, computed, tables, functions, tableFunctions, dependentTables⟩

/-- A physical row: a nullable cell per column name. -/
abbrev Row (α : Type) := String → Option α
abbrev Tables (α : Type) := String → List (Row α)

structure GNode (α : Type) where
  label : String
  key : List (Option α)
  props : List (String × Option α)
  extraLabels : List String := []
  deriving DecidableEq

def GNode.hasLabel (n : GNode α) (l : String) : Bool :=
  n.label == l || n.extraLabels.contains l

def nodeLabelMatch : GraphIR.LabelExpr → GNode α → Bool
  | .any, _ => true
  | .anyOf ls, n => ls.any (n.hasLabel ·)
  | .allOf ls, n => ls.all (n.hasLabel ·)
  | .not l, n => !nodeLabelMatch l n

def NodeMapping.allLabels (nm : NodeMapping) : List String :=
  nm.label :: match nm.subtypes with
    | none => []
    | some sub => sub.values.map Prod.fst

/-- Whether a `LabelExpr` can possibly match some node produced by `nm`. -/
def NodeMapping.canMatch (nm : NodeMapping) : GraphIR.LabelExpr → Bool
  | .any => true
  | .anyOf ls => ls.any (nm.allLabels.contains ·)
  | .allOf ls => ls.all (nm.allLabels.contains ·)
  | .not inner =>
    match nm.subtypes with
    | none => !nm.canMatch inner
    | some _ => true

structure GEdge (α : Type) where
  type : String
  id : List (Option α)
  srcLabel : String
  dstLabel : String
  src : List (Option α)
  dst : List (Option α)
  props : List (String × Option α)
  deriving DecidableEq

structure PGraph (α : Type) where
  nodes : List (GNode α)
  edges : List (GEdge α)

/-- A missing property reads as NULL (`PropertyMissing::NullOnMissing`). -/
def lookupProp (props : List (String × Option α)) (name : String) : Option α :=
  match props.find? (·.1 == name) with
  | some p => p.2
  | none => none

def edgeOf (em : EdgeMapping) (row : Row α) : GEdge α :=
  ⟨em.relationship, em.id.map row, em.sourceLabel, em.targetLabel, em.sourceKey.map row,
    em.targetKey.map row, em.properties.map fun p => (p.1, row p.2)⟩

section
variable [Scalar α] [DecidableEq α]

def NodeMapping.extraLabelsOf (nm : NodeMapping) (row : Row α) : List String :=
  match nm.subtypes with
  | none => []
  | some sub =>
    sub.values.filterMap fun (lbl, val) =>
      if isTrue (cmpCell .eq (row sub.column) (Scalar.ofLit (.string val))) then some lbl else none

def nodeOf (nm : NodeMapping) (row : Row α) : GNode α :=
  ⟨nm.label, nm.key.map row, nm.properties.map fun p => (p.1, row p.2), nm.extraLabelsOf row⟩

mutual
def evalP (s t : Row α) : PExpr → Option α
  | .col .source c => s c
  | .col .target c => t c
  | .lit l => Scalar.ofLit l
  | .cmp op a b => cmpCell op (evalP s t a) (evalP s t b)
  | .arith op a b => arithCell op (evalP s t a) (evalP s t b)
  | .abs a => (evalP s t a).bind Scalar.abs
  | .and a b => andCell (evalP s t a) (evalP s t b)
  | .or a b => orCell (evalP s t a) (evalP s t b)
  | .not a => notCell (evalP s t a)
  | .fn name args => Scalar.evalFn name.toLower (evalPList s t args)

def evalPList (s t : Row α) : List PExpr → List (Option α)
  | [] => []
  | e :: es => evalP s t e :: evalPList s t es
end

/-- The targets a computed relationship keeps for one source row. -/
def rankTargets (ce : ComputedEdge) (s : Row α) (ts : List (Row α)) : List (Row α) :=
  let ts := ts.filter fun t => isTrue (evalP s t ce.predicate)
  let ts := if ce.orderBy.isEmpty then ts else
    sortBy (fun x y => cmpKeys (ce.orderBy.map fun k => (k.2, .last))
      (ce.orderBy.map fun k => evalP s x k.1) (ce.orderBy.map fun k => evalP s y k.1) == .lt) ts
  match ce.limit with
  | some n => ts.take n
  | none => ts

theorem mem_rankTargets {ce : ComputedEdge} {s t : Row α} {ts : List (Row α)} (h : t ∈ rankTargets ce s ts) :
    t ∈ ts ∧ isTrue (evalP s t ce.predicate) = true := by
  unfold rankTargets at h
  simp only at h
  have h1 : ∀ ts2 : List (Row α), t ∈ (match ce.limit with
      | some n => ts2.take n
      | none => ts2) → t ∈ ts2 := by
    intro ts2 h; split at h
    · exact List.mem_of_mem_take h
    · exact h
  have h2 := h1 _ h
  have h3 : t ∈ ts.filter fun t => isTrue (evalP s t ce.predicate) := by
    split at h2
    · exact h2
    · exact mem_sortBy.mp h2
  simpa using h3

def computedEdgeOf (ce : ComputedEdge) (ns nt : NodeMapping) (s t : Row α) : GEdge α :=
  ⟨ce.relationship, ns.key.map s ++ nt.key.map t, ce.sourceLabel, ce.targetLabel, ns.key.map s,
    nt.key.map t, ce.properties.map fun p => (p.1, evalP s t p.2)⟩

def computedEdges (m : Mapping) (db : Tables α) (ce : ComputedEdge) : List (GEdge α) :=
  (m.nodes.filter (·.label == ce.sourceLabel)).flatMap fun ns => (db ns.table).flatMap fun s =>
    (m.nodes.filter (·.label == ce.targetLabel)).flatMap fun nt =>
      (rankTargets ce s (db nt.table)).map (computedEdgeOf ce ns nt s)

def graphOf (m : Mapping) (db : Tables α) : PGraph α :=
  ⟨m.nodes.flatMap fun nm => (db nm.table).map (nodeOf nm),
   (m.edges.flatMap fun em => (db em.table).map (edgeOf em)) ++ m.computed.flatMap (computedEdges m db)⟩

end

/-- Identity comparison: equal arity and every component non-NULL and equal. -/
def keyEq [DecidableEq α] (a b : List (Option α)) : Bool :=
  a.length == b.length && (a.zip b).all fun p => match p with
    | (some x, some y) => decide (x = y)
    | _ => false

/-- The declared shape of a relationship table: an `unchained` table has no
relationship whose target is another one's source, and an `acyclic` table has a
topological order, a rank that strictly increases from source to target. -/
def EdgeShape (em : EdgeMapping) (rows : List (Row α)) : Prop :=
  (em.unchained = true → ∀ r₁ ∈ rows, ∀ r₂ ∈ rows,
    (∀ x ∈ em.targetKey.map r₁, x.isSome) → em.targetKey.map r₁ ≠ em.sourceKey.map r₂) ∧
  (em.acyclic = true → ∃ rank : List (Option α) → Int, ∀ r ∈ rows,
    rank (em.sourceKey.map r) < rank (em.targetKey.map r))

/-- A trail over `et` from `near` to `far` columns, with relationship ids `eid`,
follows an edge mapping declared `acyclic` in either direction. -/
def Mapping.acyclicTrail (m : Mapping) (et : String) (near far eid : List String) : Bool :=
  m.edges.any fun em => em.acyclic && em.table == et && em.id == eid &&
    ((near == em.sourceKey && far == em.targetKey) || (near == em.targetKey && far == em.sourceKey))

/-- Primary-key discipline and the declared relationship shapes of the mapped tables. -/
def ValidDb (m : Mapping) (db : Tables α) : Prop :=
  (∀ nm ∈ m.nodes, (∀ row ∈ db nm.table, ∀ c ∈ nm.key, (row c).isSome) ∧
    (db nm.table).Pairwise fun r s => nm.key.map r ≠ nm.key.map s) ∧
  (∀ em ∈ m.edges, (∀ row ∈ db em.table, ∀ c ∈ em.id, (row c).isSome) ∧
    ((db em.table).Pairwise fun r s => em.id.map r ≠ em.id.map s) ∧
    EdgeShape em (db em.table))

end CypherLean
