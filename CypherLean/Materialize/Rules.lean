import Lean.Data.Json
import CypherLean.Materialize.FlinkDag

/-!
# Enforceable Flink Streaming Rules & Static Plan Validation

Checks a compiled `FlinkDag` against configurable streaming safety and resource rules:
- **Primary-key discipline** (`requirePrimaryKeyOnUpsert`): every updating/upsert sink has a non-empty `NOT NULL` PK.
- **Event-time watermarks** (`requireWatermarkOnAppend`): every captured `appendStream` declares a `WATERMARK`.
- **Bounded stream-join state** (`noUnboundedAppendStreamJoin`): flags regular `streamJoin` involving an `appendStream`
  that has no `retentionMs` / TTL configured.
- **Join depth budget** (`maxStreamJoinDepth`): caps nested regular `streamJoin` depth per sink.
- **Retract-heavy aggregates** (`noRetractMinMax`, `noRetractCountDistinct`): flags `MIN`/`MAX`/`COUNT(DISTINCT)`
  over updating/retracting streams (unbounded per-group retract heap).
- **Bounded JSONB rollups** (`noUnboundedJsonbRollup`): disallows `jsonbObjAgg` over `appendStream` (unbounded fanout).
- **Bounded Top-N** (`noMutableTopN`): flags `topN` over updating streams with hard deletes or mutable sort columns.
- **Resource budgets** (`maxCapturedTables`, `maxSinks`): caps Postgres CDC replication slots and sink count.

Supports three enforcement modes (`warn`, `reject`, `error`):
- `warn`: keep all sinks, emit violations in `RuleReport`.
- `reject`: identify violating sinks so callers can drop them back to PostgreSQL.
- `error`: mark the plan as failed when any violation occurs.
-/

namespace CypherLean.Materialize

open Lean

/-- Enforcement mode for streaming rules. -/
inductive RuleMode where
  | warn
  | reject
  | error
  deriving Repr, DecidableEq

def RuleMode.toString : RuleMode → String
  | .warn => "warn"
  | .reject => "reject"
  | .error => "error"

def RuleMode.ofString : String → RuleMode
  | "reject" => .reject
  | "error" => .error
  | _ => .warn

/-- Configurable streaming safety & resource rules. -/
structure StreamingRules where
  mode : RuleMode := .warn
  requirePrimaryKeyOnUpsert : Bool := true
  requireWatermarkOnAppend : Bool := true
  noUnboundedAppendStreamJoin : Bool := true
  maxStreamJoinDepth : Nat := 0
  noRetractMinMax : Bool := true
  noRetractCountDistinct : Bool := true
  noUnboundedJsonbRollup : Bool := true
  noMutableTopN : Bool := true
  maxCapturedTables : Nat := 0
  maxSinks : Nat := 0
  deriving Repr, DecidableEq

/-- A single rule violation discovered on a sink, table, or DAG. -/
structure RuleViolation where
  rule : String
  severity : String
  sink : Option String := none
  table : Option String := none
  message : String
  deriving Repr

/-- Structured report produced by `checkStreamingRules`. -/
structure RuleReport where
  mode : RuleMode
  passed : Bool
  rejectedSinks : List String
  violations : List RuleViolation
  deriving Repr

/-- Collect all base table names scanned inside a `DagOp` subgraph rooted at `nodeId`. -/
private partial def dagSubgraphTables (dag : FlinkDag) (nodeId : Nat) : List String :=
  match dag.nodes[nodeId]? with
  | none => []
  | some (.scan t) => [t]
  | some (.filter _ i) | some (.project _ i) | some (.dedup i _ _ _)
  | some (.tumbleAgg i _ _ _ _) | some (.windowAgg i _ _ _ _)
  | some (.upsertAgg i _ _) | some (.topN i _ _ _) => dagSubgraphTables dag i
  | some (.temporalJoin _ p b _ _ _ _ _ _) => b :: dagSubgraphTables dag p
  | some (.temporalJoinView _ p b _ _ _ _ _ _) => dagSubgraphTables dag p ++ dagSubgraphTables dag b
  | some (.intervalJoin _ l r _ _ _ _ _ _ _ _ _) => dagSubgraphTables dag l ++ dagSubgraphTables dag r
  | some (.streamJoin _ l r _ _ _) => dagSubgraphTables dag l ++ dagSubgraphTables dag r

/-- Whether a `DagOp` subgraph produces an updating/retracting stream (not `appendOnly`). -/
private partial def dagNodeIsUpdating (m : Mapping) (dag : FlinkDag) (nodeId : Nat) : Bool :=
  match dag.nodes[nodeId]? with
  | none => false
  | some (.scan t) => (tableStreamMeta m t).kind != .appendStream
  | some (.filter _ i) | some (.project _ i) => dagNodeIsUpdating m dag i
  | some (.dedup _ _ _ keepLast) => keepLast
  | some (.tumbleAgg _ _ _ _ _) | some (.windowAgg _ _ _ _ _) => false
  | some (.upsertAgg _ _ _) | some (.topN _ _ _ _) => true
  | some (.temporalJoin _ p _ _ _ _ _ _ _) => dagNodeIsUpdating m dag p
  | some (.temporalJoinView _ p _ _ _ _ _ _ _) => dagNodeIsUpdating m dag p
  | some (.intervalJoin _ l r _ _ _ _ _ _ _ _ _) =>
    dagNodeIsUpdating m dag l || dagNodeIsUpdating m dag r
  | some (.streamJoin isLeft l r _ _ _) =>
    isLeft || dagNodeIsUpdating m dag l || dagNodeIsUpdating m dag r

/-- Count nested regular `streamJoin` depth in a `DagOp` subgraph. -/
private partial def dagStreamJoinDepth (dag : FlinkDag) (nodeId : Nat) : Nat :=
  match dag.nodes[nodeId]? with
  | none | some (.scan _) => 0
  | some (.filter _ i) | some (.project _ i) | some (.dedup i _ _ _)
  | some (.tumbleAgg i _ _ _ _) | some (.windowAgg i _ _ _ _)
  | some (.upsertAgg i _ _) | some (.topN i _ _ _) => dagStreamJoinDepth dag i
  | some (.temporalJoin _ p _ _ _ _ _ _ _) => dagStreamJoinDepth dag p
  | some (.temporalJoinView _ p b _ _ _ _ _ _) =>
    Nat.max (dagStreamJoinDepth dag p) (dagStreamJoinDepth dag b)
  | some (.intervalJoin _ l r _ _ _ _ _ _ _ _ _) =>
    Nat.max (dagStreamJoinDepth dag l) (dagStreamJoinDepth dag r)
  | some (.streamJoin _ l r _ _ _) =>
    1 + Nat.max (dagStreamJoinDepth dag l) (dagStreamJoinDepth dag r)

/-- Walk a `DagOp` subgraph rooted at `nodeId`, collecting rule violations for `sinkName`. -/
private partial def checkNodeRules (rules : StreamingRules) (m : Mapping) (dag : FlinkDag)
    (sinkName : String) (nodeId : Nat) : List RuleViolation :=
  match dag.nodes[nodeId]? with
  | none | some (.scan _) => []
  | some (.filter _ i) | some (.project _ i) | some (.dedup i _ _ _)
  | some (.tumbleAgg i _ _ _ _) | some (.windowAgg i _ _ _ _) =>
    checkNodeRules rules m dag sinkName i
  | some (.temporalJoin _ p _ _ _ _ _ _ _) =>
    checkNodeRules rules m dag sinkName p
  | some (.temporalJoinView _ p b _ _ _ _ _ _) =>
    checkNodeRules rules m dag sinkName p ++ checkNodeRules rules m dag sinkName b
  | some (.intervalJoin _ l r _ _ _ _ _ _ _ _ _) =>
    checkNodeRules rules m dag sinkName l ++ checkNodeRules rules m dag sinkName r
  | some (.streamJoin _ l r _ _ _) =>
    let childVs := checkNodeRules rules m dag sinkName l ++ checkNodeRules rules m dag sinkName r
    let here : List RuleViolation :=
      if rules.noUnboundedAppendStreamJoin then
        let tbls := (dagSubgraphTables dag l ++ dagSubgraphTables dag r).eraseDups
        tbls.filterMap fun t =>
          let sm := tableStreamMeta m t
          if sm.kind == .appendStream && sm.retentionMs.isNone then
            some {
              rule := "noUnboundedAppendStreamJoin"
              severity := "error"
              sink := some sinkName
              table := some t
              message := s!"regular streamJoin on appendStream '{t}' without retentionMs has unbounded RocksDB state"
            }
          else none
      else []
    here ++ childVs
  | some (.upsertAgg i _ aggs) =>
    let childVs := checkNodeRules rules m dag sinkName i
    let isUpd := dagNodeIsUpdating m dag i
    let srcTbls := (dagSubgraphTables dag i).eraseDups
    let aggVs : List RuleViolation := aggs.flatMap fun (a, outCol) =>
      match a with
      | .min _ | .max _ =>
        if rules.noRetractMinMax && isUpd then
          [{ rule := "noRetractMinMax", severity := "error", sink := some sinkName,
             message := s!"MIN/MAX ('{outCol}') over updating stream requires unbounded retract heap" }]
        else []
      | .countDistinct _ =>
        if rules.noRetractCountDistinct && isUpd then
          [{ rule := "noRetractCountDistinct", severity := "error", sink := some sinkName,
             message := s!"COUNT(DISTINCT) ('{outCol}') over updating stream keeps all distinct values in retract state" }]
        else []
      | .jsonbObjAgg _ =>
        if rules.noUnboundedJsonbRollup &&
           srcTbls.any (fun t => (tableStreamMeta m t).kind == .appendStream) then
          [{ rule := "noUnboundedJsonbRollup", severity := "error", sink := some sinkName,
             message := s!"JSONB rollup ('{outCol}') over appendStream has unbounded per-key fanout" }]
        else []
      | _ => []
    aggVs ++ childVs
  | some (.topN i _ orderBy _) =>
    let childVs := checkNodeRules rules m dag sinkName i
    let isUpd := dagNodeIsUpdating m dag i
    let srcTbls := (dagSubgraphTables dag i).eraseDups
    let here : List RuleViolation :=
      if rules.noMutableTopN && isUpd then
        let badTbl := srcTbls.any fun t =>
          let sm := tableStreamMeta m t
          sm.hardDeletes || orderBy.any (fun (c, _) => !sm.isImmutableCol c)
        if badTbl then
          [{ rule := "noMutableTopN", severity := "error", sink := some sinkName,
             message := "topN over updating stream with hard deletes or mutable sort keys has unbounded retract state" }]
        else []
      else []
    here ++ childVs

/-- Validate a compiled `FlinkDag` against `StreamingRules`. -/
def checkStreamingRules (rules : StreamingRules) (m : Mapping) (dag : FlinkDag) : RuleReport :=
  let sinkVs : List RuleViolation := dag.sinks.flatMap fun s =>
    let sName := s.spec.tableName
    let pkVs : List RuleViolation :=
      if rules.requirePrimaryKeyOnUpsert then
        match s.spec.changelog with
        | .upsert pk =>
          let badPk := pk.isEmpty || pk.any fun k =>
            match s.spec.columns.find? (·.name == k) with
            | some col => col.nullable
            | none => true
          if badPk then
            [{ rule := "requirePrimaryKeyOnUpsert", severity := "error", sink := some sName,
               message := s!"upsert sink '{sName}' must have a non-empty NOT NULL primary key" }]
          else []
        | .retract =>
          [{ rule := "requirePrimaryKeyOnUpsert", severity := "error", sink := some sName,
             message := s!"retract sink '{sName}' has no primary key for JDBC upsert" }]
        | .appendOnly => []
      else []
    let depthVs : List RuleViolation :=
      if rules.maxStreamJoinDepth > 0 then
        let d := dagStreamJoinDepth dag s.nodeId
        if d > rules.maxStreamJoinDepth then
          [{ rule := "maxStreamJoinDepth", severity := "error", sink := some sName,
             message := s!"sink '{sName}' has regular streamJoin depth {d} > maxStreamJoinDepth ({rules.maxStreamJoinDepth})" }]
        else []
      else []
    pkVs ++ depthVs ++ checkNodeRules rules m dag sName s.nodeId
  let capturedTbls := (dag.sinks.flatMap fun s => dagSubgraphTables dag s.nodeId).eraseDups
  let wmVs : List RuleViolation :=
    if rules.requireWatermarkOnAppend then
      capturedTbls.filterMap fun t =>
        let sm := tableStreamMeta m t
        if sm.kind == .appendStream && sm.watermark.isNone then
          some {
            rule := "requireWatermarkOnAppend"
            severity := "warning"
            table := some t
            message := s!"captured appendStream '{t}' has no WATERMARK declared"
          }
        else none
    else []
  let capVs : List RuleViolation :=
    if rules.maxCapturedTables > 0 && capturedTbls.length > rules.maxCapturedTables then
      [{ rule := "maxCapturedTables", severity := "error",
         message := s!"captured tables ({capturedTbls.length}) exceeds maxCapturedTables ({rules.maxCapturedTables})" }]
    else []
  let maxSinkVs : List RuleViolation :=
    if rules.maxSinks > 0 && dag.sinks.length > rules.maxSinks then
      [{ rule := "maxSinks", severity := "error",
         message := s!"sink count ({dag.sinks.length}) exceeds maxSinks ({rules.maxSinks})" }]
    else []
  let allVs := sinkVs ++ wmVs ++ capVs ++ maxSinkVs
  let rejectedSinks :=
    if rules.mode == .reject then
      (allVs.filterMap fun v => if v.severity == "error" then v.sink else none).eraseDups
    else []
  let hasErrors := allVs.any (·.severity == "error")
  let passed :=
    match rules.mode with
    | .warn => true
    | .reject => !allVs.any (fun v => v.severity == "error" && v.sink.isNone)
    | .error => !hasErrors
  { mode := rules.mode, passed, rejectedSinks, violations := allVs }

/-- Serialize `RuleReport` to JSON for `FlinkWorkload` output. -/
def RuleReport.toJson (r : RuleReport) : Json :=
  Json.mkObj [
    ("mode", Json.str r.mode.toString),
    ("passed", Json.bool r.passed),
    ("violationCount", Json.num r.violations.length),
    ("rejectedSinks", Json.arr (r.rejectedSinks.map Json.str).toArray),
    ("violations", Json.arr (r.violations.map fun v =>
      Json.mkObj ([
        ("rule", Json.str v.rule),
        ("severity", Json.str v.severity),
        ("message", Json.str v.message)
      ] ++
      (match v.sink with | some s => [("sink", Json.str s)] | none => []) ++
      (match v.table with | some t => [("table", Json.str t)] | none => []))).toArray)
  ]

end CypherLean.Materialize
