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
in ascending order. `indexes` lists column sets with an index. Mapping node keys
and relationship ids are treated as indexed even when not listed.

Statistics only rank plans the optimizer has already proved equivalent
(`Sql.optimizeWith_correct` holds for every plan choice). They are never part of a correctness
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
  /-- Common values with their row counts. -/
  frequent : List (StatValue × Nat) := []
  /-- Equi-depth bucket bounds, ascending. -/
  histogram : List StatValue := []
  deriving Repr

structure TableStats where
  name : String
  rows : Option Nat := none
  columns : List ColumnStats := []
  /-- Column sets with an index. -/
  indexes : List (List String) := []
  deriving Repr

structure RelationshipStats where
  relationship : String
  edges : Option Nat := none
  /-- Distinct source keys. -/
  sources : Option Nat := none
  /-- Distinct target keys. -/
  targets : Option Nat := none
  deriving Repr

structure Statistics where
  tables : List TableStats := []
  relationships : List RelationshipStats := []
  deriving Repr

/-- An optional field: absent or `null` gives `none`. -/
private def optField [FromWire β] (v : WireValue) (name : String) : Except String (Option β) :=
  match v.getObjVal? name with
  | .error _ | .ok .null => pure none
  | .ok x => (fromWire? x).map some |>.mapError (s!"{name}: " ++ ·)

private def listField [FromWire β] (v : WireValue) (name : String) : Except String (List β) :=
  return (← optField v name).getD []

instance : FromWire ColumnStats where
  fromWire? v := do
    let frequent : List (List WireValue) ← listField v "frequent"
    let frequent ← frequent.mapM fun
      | [value, count] => do pure (← StatValue.ofWire value, ← count.getNat?)
      | _ => throw "frequent: each entry is (list value rows)"
    pure { name := ← v.getObjValAs? String "name", distinct := ← optField v "distinct",
           nulls := ← optField v "nulls", frequent, histogram := ← listField v "histogram" }

instance : FromWire TableStats where
  fromWire? v := do
    pure { name := ← v.getObjValAs? String "name", rows := ← optField v "rows",
           columns := ← listField v "columns", indexes := ← listField v "indexes" }

instance : FromWire RelationshipStats where
  fromWire? v := do
    pure { relationship := ← v.getObjValAs? String "relationship", edges := ← optField v "edges",
           sources := ← optField v "sources", targets := ← optField v "targets" }

instance : FromWire Statistics where
  fromWire? v := do
    pure { tables := ← listField v "tables", relationships := ← listField v "relationships" }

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

def Statistics.table? (s : Statistics) (name : String) : Option TableStats :=
  s.tables.find? (·.name == name)

def TableStats.column? (t : TableStats) (name : String) : Option ColumnStats :=
  t.columns.find? (·.name == name)

/-! ## Estimates

Every estimate is `none` when the document does not say enough, and a plan
choice without estimates keeps the default plan. -/

/-- Relationships followed per node when walking edge table `et` from the
endpoint stored in `fromCols`: relationships whose `fromCols` are not `NULL`,
divided by the distinct `fromCols` keys. Relationship counts come first, then
table and column counts. A composite key has at least as many distinct values as
its most distinct column. -/
def Statistics.degree? (s : Statistics) (m : Mapping) (et : String) (fromCols : List String) :
    Option Float := do
  let em ← m.edges.find? fun em =>
    em.table == et && (em.sourceKey == fromCols || em.targetKey == fromCols)
  let rel := s.relationships.find? (·.relationship == em.relationship)
  let table := s.table? et
  let columns := fromCols.filterMap fun c => table.bind (·.column? c)
  let nulls := (columns.filterMap (·.nulls)).max?.getD 0
  let edges ← ((rel.bind (·.edges)).orElse fun _ => table.bind (·.rows)).map (· - nulls)
  let fromSource := em.sourceKey == fromCols
  let keys ← (rel.bind fun r => if fromSource then r.sources else r.targets).orElse fun _ =>
    (columns.filterMap (·.distinct)).max?
  if keys == 0 then none else some (edges.toFloat / keys.toFloat)

/-- Ask a recursive `EXISTS` backwards when relationships fan in less than they
fan out: backward reachability from the bound target then explores fewer
relationships per step than forward reachability from the source. Without
estimates for both directions, or on a tie, the forward plan stays. The
optimizer has proved both directions return the same rows
(`Sql.reachDirection_sound`), so this choice affects only cost. -/
def Statistics.reachChooser (s : Statistics) (m : Mapping) :
    String → List String → List String → String → List String → Bool :=
  fun et near far _ _ =>
    match s.degree? m et near, s.degree? m et far with
    | some forward, some backward => backward < forward
    | _, _ => false

end CypherLean
