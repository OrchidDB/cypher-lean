import CypherLean.Materialize.FlinkIR

/-!
# Non-Deterministic Update (NDU) Static Analyzer & Join State Layout Classifier

This module provides two static analyses over `FlinkPlan`:

1. **`stream.ndu-resolve` (`checkNduSafe`)**:
   Statically detects Flink Non-Deterministic Update (NDU) hazards where a
   non-deterministic expression (e.g., `RAND`, `NOW`, `CURRENT_TIMESTAMP`,
   `PROCTIME`, `UUID`) is evaluated over an updating (`upsert` / `retract`)
   changelog stream in filters, projections, join predicates, or group keys.

2. **`stream.join-state-layout` (`classifyJoinSideLayout`, `analyzeJoinStateLayouts`)**:
   Classifies each join input's Flink RocksDB state layout based on primary-key
   alignment (`pkState` → `ValueState`, `prefixPkState` → bounded-fanout `MapState`,
   `nonPkState` → general multi-row `MapState`) and recommends a `STATE_TTL`.
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-! ## Component 1: Non-Deterministic Update (`stream.ndu-resolve`) -/

/-- Whether a SQL function name is non-deterministic in Flink SQL streaming execution. -/
def isNonDetFnName (name : String) : Bool :=
  match name.toLower with
  | "rand" | "random" | "now" | "current_timestamp" | "current_date"
  | "current_time" | "proctime" | "uuid" => true
  | _ => false

mutual
/-- Structurally recursive check that no non-deterministic function call (`.fn name _`
with `isNonDetFnName name`) appears anywhere in `e`. -/
def isExprDeterministic : Sql.Expr → Bool
  | .col _ _ _ | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    isExprDeterministic a && isExprDeterministic b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
    isExprDeterministic a
  | .caseWhen arms otherwise =>
    isArmsDeterministic arms && isExprDeterministic otherwise
  | .fn name args =>
    !isNonDetFnName name && isExprsDeterministic args
  | .array items =>
    isExprsDeterministic items
  | .exists _ | .sub _ => true

/-- Whether every expression in a list is deterministic. -/
def isExprsDeterministic : List Sql.Expr → Bool
  | [] => true
  | e :: es => isExprDeterministic e && isExprsDeterministic es

/-- Whether every condition and result expression in `CASE WHEN` arms is deterministic. -/
def isArmsDeterministic : List (Sql.Expr × Sql.Expr) → Bool
  | [] => true
  | (c, v) :: rest =>
    isExprDeterministic c && isExprDeterministic v && isArmsDeterministic rest
end

/-- Whether a changelog mode emits retractions/updates (`upsert` or `retract`). -/
def ChangelogMode.isUpdating : ChangelogMode → Bool
  | .appendOnly => false
  | .upsert _ | .retract => true

/-- Infer `StreamPlanMeta` while statically enforcing Flink's Non-Deterministic Update
(NDU) safety rules on filters, projections, joins, and aggregations over updating streams. -/
def checkNduSafe (m : Mapping) : FlinkPlan → Except String StreamPlanMeta
  | p@(.scan _) => p.inferMeta m
  | p@(.filter pred input) => do
    let iMeta ← checkNduSafe m input
    if iMeta.changelog.isUpdating && !isExprDeterministic pred then
      throw "NDU violation: non-deterministic filter predicate on updating stream"
    p.inferMeta m
  | p@(.project items input) => do
    let iMeta ← checkNduSafe m input
    if iMeta.changelog.isUpdating && !(items.all (isExprDeterministic ∘ Prod.fst)) then
      throw "NDU violation: non-deterministic projection expression on updating stream"
    p.inferMeta m
  | p@(.dedup input _ _ _) => do
    let _ ← checkNduSafe m input
    p.inferMeta m
  | p@(.topN input _ _ _) => do
    let _ ← checkNduSafe m input
    p.inferMeta m
  | p@(.tumbleAgg input _ _ groupKeys _) => do
    let iMeta ← checkNduSafe m input
    if iMeta.changelog.isUpdating && !(groupKeys.all (isExprDeterministic ∘ Prod.fst)) then
      throw "NDU violation: non-deterministic group key in tumbleAgg on updating stream"
    p.inferMeta m
  | p@(.windowAgg input _ _ groupKeys _) => do
    let iMeta ← checkNduSafe m input
    if iMeta.changelog.isUpdating && !(groupKeys.all (isExprDeterministic ∘ Prod.fst)) then
      throw "NDU violation: non-deterministic group key in windowAgg on updating stream"
    p.inferMeta m
  | p@(.upsertAgg input groupKeys _) => do
    let iMeta ← checkNduSafe m input
    if iMeta.changelog.isUpdating && !(groupKeys.all (isExprDeterministic ∘ Prod.fst)) then
      throw "NDU violation: non-deterministic group key in upsertAgg on updating stream"
    p.inferMeta m
  | p@(.streamJoin _ left right onPreds _ _) => do
    let lMeta ← checkNduSafe m left
    let rMeta ← checkNduSafe m right
    if (lMeta.changelog.isUpdating || rMeta.changelog.isUpdating) &&
        !(onPreds.all isExprDeterministic) then
      throw "NDU violation: non-deterministic join predicate in streamJoin on updating stream"
    p.inferMeta m
  | p@(.intervalJoin _ left right _ _ _ _ leftKeys rightKeys extraOn _ _) => do
    let lMeta ← checkNduSafe m left
    let rMeta ← checkNduSafe m right
    if (lMeta.changelog.isUpdating || rMeta.changelog.isUpdating) &&
        !((leftKeys ++ rightKeys ++ extraOn).all isExprDeterministic) then
      throw "NDU violation: non-deterministic join predicate in intervalJoin on updating stream"
    p.inferMeta m
  | p@(.temporalJoin _ probe buildTable _ probeKeys _ extraOn _ _) => do
    let pMeta ← checkNduSafe m probe
    let bUpdating := (tableStreamMeta m buildTable).kind == .versionedTable
    if (pMeta.changelog.isUpdating || bUpdating) &&
        !((probeKeys ++ extraOn).all isExprDeterministic) then
      throw "NDU violation: non-deterministic join predicate in temporalJoin on updating stream"
    p.inferMeta m
  | p@(.temporalJoinView _ probe build _ probeKeys _ extraOn _ _) => do
    let pMeta ← checkNduSafe m probe
    let bMeta ← checkNduSafe m build
    if (pMeta.changelog.isUpdating || bMeta.changelog.isUpdating) &&
        !((probeKeys ++ extraOn).all isExprDeterministic) then
      throw "NDU violation: non-deterministic join predicate in temporalJoinView on updating stream"
    p.inferMeta m

/-- Any plan accepted by `checkNduSafe` is accepted with the exact same `StreamPlanMeta`
by `FlinkPlan.inferMeta`. -/
theorem checkNduSafe_implies_inferMeta {m : Mapping} {p : FlinkPlan} {meta : StreamPlanMeta}
    (h : checkNduSafe m p = .ok meta) :
    p.inferMeta m = .ok meta := by
  cases p with
  | scan table =>
    exact h
  | filter pred input =>
    unfold checkNduSafe at h
    cases hi : checkNduSafe m input with
    | error e => simp [bind, Except.bind, hi] at h
    | ok iMeta =>
      simp only [bind, Except.bind, hi] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · exact h
  | project items input =>
    unfold checkNduSafe at h
    cases hi : checkNduSafe m input with
    | error e => simp [bind, Except.bind, hi] at h
    | ok iMeta =>
      simp only [bind, Except.bind, hi] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · exact h
  | dedup input partitionKeys timeCol keepLast =>
    unfold checkNduSafe at h
    cases hi : checkNduSafe m input with
    | error e => simp [bind, Except.bind, hi] at h
    | ok iMeta => simpa [bind, Except.bind, hi] using h
  | topN input partitionKeys orderBy limit =>
    unfold checkNduSafe at h
    cases hi : checkNduSafe m input with
    | error e => simp [bind, Except.bind, hi] at h
    | ok iMeta => simpa [bind, Except.bind, hi] using h
  | tumbleAgg input timeCol windowSizeMs groupKeys aggs =>
    unfold checkNduSafe at h
    cases hi : checkNduSafe m input with
    | error e => simp [bind, Except.bind, hi] at h
    | ok iMeta =>
      simp only [bind, Except.bind, hi] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · exact h
  | windowAgg input timeCol spec groupKeys aggs =>
    unfold checkNduSafe at h
    cases hi : checkNduSafe m input with
    | error e => simp [bind, Except.bind, hi] at h
    | ok iMeta =>
      simp only [bind, Except.bind, hi] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · exact h
  | upsertAgg input groupKeys aggs =>
    unfold checkNduSafe at h
    cases hi : checkNduSafe m input with
    | error e => simp [bind, Except.bind, hi] at h
    | ok iMeta =>
      simp only [bind, Except.bind, hi] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · exact h
  | streamJoin isLeft left right onPreds leftOut rightOut =>
    unfold checkNduSafe at h
    cases hl : checkNduSafe m left with
    | error e => simp [bind, Except.bind, hl] at h
    | ok lMeta =>
      cases hr : checkNduSafe m right with
      | error e => simp [bind, Except.bind, hl, hr] at h
      | ok rMeta =>
        simp only [bind, Except.bind, hl, hr] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · exact h
  | intervalJoin isLeft left right leftTimeCol rightTimeCol lowerMs upperMs
      leftKeys rightKeys extraOn leftOut rightOut =>
    unfold checkNduSafe at h
    cases hl : checkNduSafe m left with
    | error e => simp [bind, Except.bind, hl] at h
    | ok lMeta =>
      cases hr : checkNduSafe m right with
      | error e => simp [bind, Except.bind, hl, hr] at h
      | ok rMeta =>
        simp only [bind, Except.bind, hl, hr] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · exact h
  | temporalJoin isLeft probe buildTable probeTimeCol probeKeys buildKeys extraOn
      probeOut buildOut =>
    unfold checkNduSafe at h
    cases hp : checkNduSafe m probe with
    | error e => simp [bind, Except.bind, hp] at h
    | ok pMeta =>
      simp only [bind, Except.bind, hp] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · exact h
  | temporalJoinView isLeft probe build probeTimeCol probeKeys buildKeys extraOn
      probeOut buildOut =>
    unfold checkNduSafe at h
    cases hp : checkNduSafe m probe with
    | error e => simp [bind, Except.bind, hp] at h
    | ok pMeta =>
      cases hb : checkNduSafe m build with
      | error e => simp [bind, Except.bind, hp, hb] at h
      | ok bMeta =>
        simp only [bind, Except.bind, hp, hb] at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · exact h

/-- An NDU-safe `filter` over an updating stream must have a deterministic predicate. -/
theorem checkNduSafe_filter_det {m : Mapping} {pred : Sql.Expr} {input : FlinkPlan}
    {meta : StreamPlanMeta}
    (h : checkNduSafe m (.filter pred input) = .ok meta)
    (hUpd : meta.changelog.isUpdating = true) :
    isExprDeterministic pred = true := by
  unfold checkNduSafe at h
  cases hi : checkNduSafe m input with
  | error e => simp [bind, Except.bind, hi] at h
  | ok iMeta =>
    simp only [bind, Except.bind, hi] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hndu
      have hInf : input.inferMeta m = .ok iMeta := checkNduSafe_implies_inferMeta hi
      have hEq : iMeta = meta := by
        have hFilter : input.inferMeta m = .ok meta := h
        rw [hInf] at hFilter
        exact Except.ok.inj hFilter
      subst hEq
      cases hDet : isExprDeterministic pred with
      | true => rfl
      | false =>
        exfalso
        apply hndu
        simp [hUpd, hDet]

/-- An NDU-safe `project` over an updating input stream must have deterministic
projection expressions. -/
theorem checkNduSafe_project_det {m : Mapping} {items : List (Sql.Expr × String)}
    {input : FlinkPlan} {meta iMeta : StreamPlanMeta}
    (h : checkNduSafe m (.project items input) = .ok meta)
    (hIn : input.inferMeta m = .ok iMeta)
    (hUpd : iMeta.changelog.isUpdating = true) :
    items.all (isExprDeterministic ∘ Prod.fst) = true := by
  unfold checkNduSafe at h
  cases hi : checkNduSafe m input with
  | error e => simp [bind, Except.bind, hi] at h
  | ok iMeta' =>
    simp only [bind, Except.bind, hi] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hndu
      have hInf : input.inferMeta m = .ok iMeta' := checkNduSafe_implies_inferMeta hi
      rw [hIn] at hInf
      have hEq : iMeta = iMeta' := Except.ok.inj hInf
      subst hEq
      cases hDet : items.all (isExprDeterministic ∘ Prod.fst) with
      | true => rfl
      | false =>
        exfalso
        apply hndu
        simp [hUpd, hDet]

/-! ## Component 2: Flink Join State Layout Classifier (`stream.join-state-layout`) -/

/-- Flink RocksDB state layout for a join input side based on primary-key alignment. -/
inductive JoinStateLayout where
  /-- Join key contains the full primary key: 1 row per key (`ValueState`, O(1) lookup). -/
  | pkState (pk : List String)
  /-- Join key is a non-empty prefix/subset of the primary key: bounded-fanout `MapState`. -/
  | prefixPkState (matched : List String) (fullPk : List String)
  /-- No primary key alignment: general multi-row `MapState` (requires `STATE_TTL`). -/
  | nonPkState
  deriving Repr, DecidableEq

/-- Classify the RocksDB state layout of join side `tbl` given the columns equated
in the join key (`joinKeyCols`). -/
def classifyJoinSideLayout (m : Mapping) (tbl : String) (joinKeyCols : List String) :
    JoinStateLayout :=
  let pk := (tableStreamMeta m tbl).primaryKey
  if !pk.isEmpty && pk.all joinKeyCols.contains then
    .pkState pk
  else
    let matched := pk.filter joinKeyCols.contains
    if !pk.isEmpty && !matched.isEmpty then
      .prefixPkState matched pk
    else
      .nonPkState

/-- Recommended `STATE_TTL` string for a classified join state layout. -/
def JoinStateLayout.recommendedTtl : JoinStateLayout → Option String
  | .pkState _ => none
  | .prefixPkState _ _ => some "24h"
  | .nonPkState => some "1h"

private def exprColNames (es : List Sql.Expr) : List String :=
  es.filterMap fun
    | .col _ _ c => some c
    | _ => none

private def streamJoinSideCols (preds : List Sql.Expr) (side : Nat) : List String :=
  preds.flatMap fun
    | .cmp .eq (.col 0 0 l) (.col 0 1 r) | .cmp .eq (.col 0 1 r) (.col 0 0 l) =>
      [if side == 0 then l else r]
    | _ => []

private def classifySideTables (m : Mapping) (tables : List String) (keyCols : List String) :
    List (String × JoinStateLayout × Option String) :=
  tables.map fun tbl =>
    let layout := classifyJoinSideLayout m tbl keyCols
    (tbl, layout, layout.recommendedTtl)

/-- Walk a `FlinkPlan` and classify every join input (`temporalJoin`, `streamJoin`,
`intervalJoin`) with its RocksDB `JoinStateLayout` and recommended `STATE_TTL`. -/
def analyzeJoinStateLayouts (m : Mapping) :
    FlinkPlan → List (String × JoinStateLayout × Option String)
  | .scan _ => []
  | .filter _ input | .project _ input | .dedup input _ _ _
  | .tumbleAgg input _ _ _ _ | .windowAgg input _ _ _ _
  | .upsertAgg input _ _ | .topN input _ _ _ =>
    analyzeJoinStateLayouts m input
  | .temporalJoin _ probe buildTable _ probeKeys buildKeys _ _ _ =>
    let probeEntries := classifySideTables m probe.rowSources (exprColNames probeKeys)
    let buildLayout := classifyJoinSideLayout m buildTable buildKeys
    let buildEntry := (buildTable, buildLayout, buildLayout.recommendedTtl)
    probeEntries ++ [buildEntry] ++ analyzeJoinStateLayouts m probe
  | .temporalJoinView _ probe build _ probeKeys buildKeys _ _ _ =>
    let probeEntries := classifySideTables m probe.rowSources (exprColNames probeKeys)
    let buildEntries := classifySideTables m build.rowSources buildKeys
    probeEntries ++ buildEntries ++
      analyzeJoinStateLayouts m probe ++ analyzeJoinStateLayouts m build
  | .intervalJoin _ left right _ _ _ _ leftKeys rightKeys _ _ _ =>
    let leftEntries := classifySideTables m left.rowSources (exprColNames leftKeys)
    let rightEntries := classifySideTables m right.rowSources (exprColNames rightKeys)
    leftEntries ++ rightEntries ++
      analyzeJoinStateLayouts m left ++ analyzeJoinStateLayouts m right
  | .streamJoin _ left right onPreds _ _ =>
    let leftEntries := classifySideTables m left.rowSources (streamJoinSideCols onPreds 0)
    let rightEntries := classifySideTables m right.rowSources (streamJoinSideCols onPreds 1)
    leftEntries ++ rightEntries ++
      analyzeJoinStateLayouts m left ++ analyzeJoinStateLayouts m right

/-- When a table has a non-empty primary key `pk` and the join key equals `pk`,
`classifyJoinSideLayout` classifies it as `JoinStateLayout.pkState pk`. -/
theorem classifyJoinSideLayout_pk_eq {m : Mapping} {tbl : String}
    {pk joinKeyCols : List String}
    (hPk : pk = (tableStreamMeta m tbl).primaryKey)
    (hNe : pk ≠ [])
    (hEq : joinKeyCols = pk) :
    classifyJoinSideLayout m tbl joinKeyCols = .pkState pk := by
  unfold classifyJoinSideLayout
  rw [← hPk, hEq]
  have hNotEmpty : (!pk.isEmpty) = true := by
    cases pk with
    | nil => exact absurd rfl hNe
    | cons _ _ => rfl
  have hAll : pk.all pk.contains = true := by
    rw [List.all_eq_true]
    intro x hx
    exact List.contains_iff_mem.mpr hx
  simp [hNotEmpty, hAll]

/-- When a table has an empty primary key, `classifyJoinSideLayout` classifies it
as `JoinStateLayout.nonPkState`. -/
theorem classifyJoinSideLayout_empty_pk {m : Mapping} {tbl : String}
    {joinKeyCols : List String}
    (hEmpty : (tableStreamMeta m tbl).primaryKey = []) :
    classifyJoinSideLayout m tbl joinKeyCols = .nonPkState := by
  unfold classifyJoinSideLayout
  simp [hEmpty]

end CypherLean.Materialize
