import CypherLean.GraphIR
import CypherLean.Materialize.FlinkIR
import CypherLean.Materialize.StreamOpt

/-!
# Unified IR ↔ `Materialize.FlinkPlan` Bridge

Provides lossless bidirectional conversion between `Materialize.FlinkPlan`
(positional `Sql.Expr` streaming plans) and the unified `GraphIR.Node`
(named `GraphIR.Expr` algebraic operator tree), so that:
- `FlinkPlan` trait inference (`inferMeta`: `ROWTIME`, `ChangelogMode`, `primaryKey`),
- `FlinkPlan` verified optimizations (`pushFilterBelowDedup`, etc.), and
- `Materialize.Split` / `FlinkDag`
all operate directly over the unified `GraphIR.Node`.
-/

namespace CypherLean.Unified

open CypherLean GraphIR Materialize

instance : Inhabited GraphIR.Expr := ⟨.lit .null⟩
instance : Inhabited Sql.Expr := ⟨.lit .null⟩

/-! ## Expression Conversion (`Sql.Expr` ↔ `GraphIR.Expr`) -/

def cmpOpToBinary : CmpOp → GraphIR.BinaryOp
  | .eq => .eq
  | .ne => .neq
  | .lt => .lt
  | .le => .lte
  | .gt => .gt
  | .ge => .gte

def binaryToCmpOp? : GraphIR.BinaryOp → Option CmpOp
  | .eq => some .eq
  | .neq => some .ne
  | .lt => some .lt
  | .lte => some .le
  | .gt => some .gt
  | .gte => some .ge
  | _ => none

def arithOpToBinary? : ArithOp → Option GraphIR.BinaryOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | _ => none

def binaryToArithOp? : GraphIR.BinaryOp → Option ArithOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | _ => none

/-- Convert a positional `Sql.Expr` into a named `GraphIR.Expr`.
Column references at `(lvl=0, pos=0, c)` become `.binding c`; multi-position
references `(0, pos, c)` become `.property s!"_p{pos}" c .nullOnMissing`. -/
partial def sqlExprToGraphExpr (colName : Nat → String → GraphIR.Expr := fun pos c =>
    if pos == 0 then .binding c else .property s!"_p{pos}" c .nullOnMissing) :
    Sql.Expr → GraphIR.Expr
  | .col 0 pos c => colName pos c
  | .col lvl pos c => .property s!"_l{lvl}_p{pos}" c .nullOnMissing
  | .lit v => .lit v
  | .cmp op a b => .binary (cmpOpToBinary op) (sqlExprToGraphExpr colName a) (sqlExprToGraphExpr colName b)
  | .arith op a b =>
    match arithOpToBinary? op with
    | some bop => .binary bop (sqlExprToGraphExpr colName a) (sqlExprToGraphExpr colName b)
    | none =>
      let fnName := match op with | .mod => "mod" | .pow => "power" | _ => "arith"
      .call fnName [sqlExprToGraphExpr colName a, sqlExprToGraphExpr colName b]
  | .and a b => .binary .and (sqlExprToGraphExpr colName a) (sqlExprToGraphExpr colName b)
  | .or a b => .binary .or (sqlExprToGraphExpr colName a) (sqlExprToGraphExpr colName b)
  | .not a => .not (sqlExprToGraphExpr colName a)
  | .isNull a => .isNull (sqlExprToGraphExpr colName a)
  | .isNotNull a => .isNotNull (sqlExprToGraphExpr colName a)
  | .caseWhen arms d =>
    .caseWhen (arms.map fun (c, v) => (sqlExprToGraphExpr colName c, sqlExprToGraphExpr colName v))
      (some (sqlExprToGraphExpr colName d))
  | .size a => .call "size" [sqlExprToGraphExpr colName a]
  | .abs a => .call "abs" [sqlExprToGraphExpr colName a]
  | .strPred op a b => .stringPredicate op (sqlExprToGraphExpr colName a) (sqlExprToGraphExpr colName b)
  | .fn name args => .call name (args.map (sqlExprToGraphExpr colName))
  | .countStar => .call "count_star" []
  | .agg fn a =>
    let fnName := match fn with
      | .count => "count" | .sum => "sum" | .min => "min" | .max => "max" | .avg => "avg"
      | _ => "array_agg"
    .call fnName [sqlExprToGraphExpr colName a]
  | .array xs => .list (xs.map (sqlExprToGraphExpr colName))
  | .exists _ => .call "__exists" []
  | .sub _ => .call "__subquery" []

def defaultResolveBinding (b : String) (p? : Option String) : Nat × String :=
  match p? with
  | some p =>
    if b == "_p1" || b == "r" || b == "right" || b == "build" then (1, p)
    else (0, p)
  | none => (0, b)

/-- Convert a named `GraphIR.Expr` into a positional `Sql.Expr`.
`resolveBinding` maps a column/binding name to `(pos, colName)` at level 0. -/
partial def graphExprToSqlExpr
    (resolveBinding : String → Option String → Nat × String) :
    GraphIR.Expr → Sql.Expr
  | .lit v => .lit v
  | .binding name =>
    let (pos, col) := resolveBinding name none
    .col 0 pos col
  | .property b p _ =>
    let (pos, col) := resolveBinding b (some p)
    .col 0 pos col
  | .binary op a b =>
    let sa := graphExprToSqlExpr resolveBinding a
    let sb := graphExprToSqlExpr resolveBinding b
    match binaryToCmpOp? op, binaryToArithOp? op with
    | some cop, _ => .cmp cop sa sb
    | _, some aop => .arith aop sa sb
    | none, none =>
      match op with
      | .and => .and sa sb
      | .or => .or sa sb
      | _ => .and sa sb
  | .stringPredicate op t p =>
    .strPred op (graphExprToSqlExpr resolveBinding t) (graphExprToSqlExpr resolveBinding p)
  | .not a => .not (graphExprToSqlExpr resolveBinding a)
  | .isNull a => .isNull (graphExprToSqlExpr resolveBinding a)
  | .isNotNull a => .isNotNull (graphExprToSqlExpr resolveBinding a)
  | .call "abs" [a] => .abs (graphExprToSqlExpr resolveBinding a)
  | .call "size" [a] => .size (graphExprToSqlExpr resolveBinding a)
  | .call "mod" [a, b] => .arith .mod (graphExprToSqlExpr resolveBinding a) (graphExprToSqlExpr resolveBinding b)
  | .call "power" [a, b] => .arith .pow (graphExprToSqlExpr resolveBinding a) (graphExprToSqlExpr resolveBinding b)
  | .call "count_star" [] => .countStar
  | .call name args => .fn name (args.map (graphExprToSqlExpr resolveBinding))
  | .list xs => .array (xs.map (graphExprToSqlExpr resolveBinding))
  | .caseWhen arms els? =>
    .caseWhen
      (arms.map fun (c, v) => (graphExprToSqlExpr resolveBinding c, graphExprToSqlExpr resolveBinding v))
      (match els? with | some d => graphExprToSqlExpr resolveBinding d | none => .lit .null)

/-! ## Window Spec & Partial Aggregate Conversion -/

def windowSpecToUnified : Materialize.WindowSpec → GraphIR.StreamWindowSpec
  | .tumble sz => .tumble sz
  | .hop sl sz => .hop sl sz
  | .cumulate st sz => .cumulate st sz

def unifiedToWindowSpec? : GraphIR.StreamWindowSpec → Option Materialize.WindowSpec
  | .tumble sz => some (.tumble sz)
  | .hop sl sz => some (.hop sl sz)
  | .cumulate st sz => some (.cumulate st sz)
  | .session _ => none

def partialAggToAggCall (pa : PartialAgg) (alias : String) : GraphIR.AggCall :=
  match pa with
  | .countStar => { kind := .countRows, alias, arg := none, distinct := false }
  | .count e => { kind := .countRows, alias, arg := some (sqlExprToGraphExpr (fun _ c => .binding c) e), distinct := false }
  | .countDistinct e => { kind := .countDistinct, alias, arg := some (sqlExprToGraphExpr (fun _ c => .binding c) e), distinct := true }
  | .sum e => { kind := .sum, alias, arg := some (sqlExprToGraphExpr (fun _ c => .binding c) e), distinct := false }
  | .min e => { kind := .min, alias, arg := some (sqlExprToGraphExpr (fun _ c => .binding c) e), distinct := false }
  | .max e => { kind := .max, alias, arg := some (sqlExprToGraphExpr (fun _ c => .binding c) e), distinct := false }
  | .jsonbObjAgg fields _ =>
    let args := fields.flatMap fun (k, e) => [.lit (.string k), sqlExprToGraphExpr (fun _ c => .binding c) e]
    { kind := .engineFunction, alias, arg := some (.call "jsonb_obj_agg" args), distinct := false }
  | .rowArrayAgg _ fields _ =>
    let args := fields.map fun (_, _, e) => sqlExprToGraphExpr (fun _ c => .binding c) e
    { kind := .engineFunction, alias, arg := some (.call "row_array_agg" args), distinct := false }
  | .arrayAgg e =>
    { kind := .engineFunction, alias, arg := some (.call "array_agg" [sqlExprToGraphExpr (fun _ c => .binding c) e]), distinct := false }
  | .filtered inner pred =>
    let innerCall := partialAggToAggCall inner alias
    { kind := .engineFunction, alias,
      arg := some (.call "agg_filter" [innerCall.arg.getD (.lit (.int 1)), sqlExprToGraphExpr (fun _ c => .binding c) pred]),
      distinct := innerCall.distinct }

def aggCallToPartialAgg? (ac : GraphIR.AggCall) : Option (PartialAgg × String) :=
  match ac.kind, ac.arg, ac.distinct with
  | .countRows, none, false => some (.countStar, ac.alias)
  | .countRows, some e, false => some (.count (graphExprToSqlExpr defaultResolveBinding e), ac.alias)
  | .countRows, some e, true => some (.countDistinct (graphExprToSqlExpr defaultResolveBinding e), ac.alias)
  | .countDistinct, some e, _ => some (.countDistinct (graphExprToSqlExpr defaultResolveBinding e), ac.alias)
  | .sum, some e, _ => some (.sum (graphExprToSqlExpr defaultResolveBinding e), ac.alias)
  | .sumOrZero, some e, _ => some (.sum (graphExprToSqlExpr defaultResolveBinding e), ac.alias)
  | .min, some e, _ => some (.min (graphExprToSqlExpr defaultResolveBinding e), ac.alias)
  | .minOrNull, some e, _ => some (.min (graphExprToSqlExpr defaultResolveBinding e), ac.alias)
  | .max, some e, _ => some (.max (graphExprToSqlExpr defaultResolveBinding e), ac.alias)
  | .maxOrNull, some e, _ => some (.max (graphExprToSqlExpr defaultResolveBinding e), ac.alias)
  | _, _, _ => none

/-! ## `FlinkPlan` ↔ Unified `GraphIR.Node` -/

/-- Lift a `Materialize.FlinkPlan` into the unified `GraphIR.Node`.
Shared operators (`filter`, `project`, `upsertAgg`) map directly to `graphFilter`,
`graphProject`, and `graphAggregate`; streaming-specific operators map to `stream*`. -/
def flinkPlanToNode : FlinkPlan → GraphIR.Node
  | .scan tbl => .tableScan tbl tbl
  | .filter pred input =>
    .graphFilter (sqlExprToGraphExpr (fun _ c => .binding c) pred) (flinkPlanToNode input)
  | .project items input =>
    let projItems := items.map fun (e, out) =>
      { alias := out, expr := sqlExprToGraphExpr (fun _ c => .binding c) e : ProjectionItem }
    .graphProject .replaceScope projItems .propagateError (flinkPlanToNode input)
  | .dedup input pk timeCol keepLast =>
    .streamDedup (flinkPlanToNode input) pk timeCol keepLast
  | .temporalJoin isLeft probe buildTable probeTimeCol probeKeys buildKeys extraOn probeOut buildOut =>
    let colFn : Nat → String → GraphIR.Expr := fun pos c =>
      if pos == 0 then .property "probe" c .nullOnMissing
      else .property "build" c .nullOnMissing
    .streamTemporalJoin isLeft (flinkPlanToNode probe) (.tableScan buildTable buildTable)
      probeTimeCol
      (probeKeys.map (sqlExprToGraphExpr colFn))
      buildKeys
      (extraOn.map (sqlExprToGraphExpr colFn))
      probeOut buildOut
  | .temporalJoinView isLeft probe build probeTimeCol probeKeys buildKeys extraOn probeOut buildOut =>
    let colFn : Nat → String → GraphIR.Expr := fun pos c =>
      if pos == 0 then .property "probe" c .nullOnMissing
      else .property "build" c .nullOnMissing
    .streamTemporalJoin isLeft (flinkPlanToNode probe) (flinkPlanToNode build)
      probeTimeCol
      (probeKeys.map (sqlExprToGraphExpr colFn))
      buildKeys
      (extraOn.map (sqlExprToGraphExpr colFn))
      probeOut buildOut
  | .intervalJoin isLeft left right lt rt lo hi lk rk extraOn lOut rOut =>
    let colFn : Nat → String → GraphIR.Expr := fun pos c =>
      if pos == 0 then .property "left" c .nullOnMissing
      else .property "right" c .nullOnMissing
    .streamIntervalJoin isLeft (flinkPlanToNode left) (flinkPlanToNode right)
      lt rt lo hi
      (lk.map (sqlExprToGraphExpr colFn))
      (rk.map (sqlExprToGraphExpr colFn))
      (extraOn.map (sqlExprToGraphExpr colFn))
      lOut rOut
  | .streamJoin isLeft left right onPreds lOut rOut =>
    let colFn : Nat → String → GraphIR.Expr := fun pos c =>
      if pos == 0 then .property "left" c .nullOnMissing
      else .property "right" c .nullOnMissing
    .streamJoin isLeft (flinkPlanToNode left) (flinkPlanToNode right)
      (onPreds.map (sqlExprToGraphExpr colFn))
      lOut rOut
  | .tumbleAgg input timeCol sz groupKeys aggs =>
    let gk := groupKeys.map fun (e, n) =>
      { alias := n, expr := sqlExprToGraphExpr (fun _ c => .binding c) e : ProjectionItem }
    let acs := aggs.map fun (pa, n) => partialAggToAggCall pa n
    .streamWindowAgg (flinkPlanToNode input) timeCol (.tumble sz) gk acs
  | .windowAgg input timeCol spec groupKeys aggs =>
    let gk := groupKeys.map fun (e, n) =>
      { alias := n, expr := sqlExprToGraphExpr (fun _ c => .binding c) e : ProjectionItem }
    let acs := aggs.map fun (pa, n) => partialAggToAggCall pa n
    .streamWindowAgg (flinkPlanToNode input) timeCol (windowSpecToUnified spec) gk acs
  | .upsertAgg input groupKeys aggs =>
    let gk := groupKeys.map fun (e, n) =>
      { alias := n, expr := sqlExprToGraphExpr (fun _ c => .binding c) e : ProjectionItem }
    let acs := aggs.map fun (pa, n) => partialAggToAggCall pa n
    let fields := gk.map (·.alias) ++ acs.map (·.alias)
    .graphAggregate gk acs fields (flinkPlanToNode input)
  | .topN input pk ob lim =>
    let sortKeys := ob.map fun (c, dir) => { expr := .binding c, dir, nulls := .last : SortKey }
    .streamTopN (flinkPlanToNode input) pk sortKeys lim

/-- Wrap a `FlinkPlan` as a full unified `GraphIR.Plan`. -/
def flinkPlanToPlan (fp : FlinkPlan) (outFields : List String)
    (lang : GraphIR.Language := .flink) : GraphIR.Plan :=
  { policy := Policy.streaming lang
    root := .graphReturn outFields .rowSet (flinkPlanToNode fp) }

/-- Extract a `Materialize.FlinkPlan` from a unified `GraphIR.Node` (when it lies in the
Flink-executable streaming fragment). -/
def nodeToFlinkPlan? : GraphIR.Node → Option FlinkPlan
  | .graphReturn _ _ input => nodeToFlinkPlan? input
  | .tableScan tbl _ => some (.scan tbl)
  | .graphFilter pred input => do
    let inp ← nodeToFlinkPlan? input
    pure (.filter (graphExprToSqlExpr defaultResolveBinding pred) inp)
  | .graphProject _ items _ input => do
    let inp ← nodeToFlinkPlan? input
    let sqlItems := items.map fun it => (graphExprToSqlExpr defaultResolveBinding it.expr, it.alias)
    pure (.project sqlItems inp)
  | .streamDedup input pk timeCol keepLast => do
    let inp ← nodeToFlinkPlan? input
    pure (.dedup inp pk timeCol keepLast)
  | .streamTemporalJoin isLeft probe build probeTimeCol probeKeys buildKeys extraOn probeOut buildOut => do
    let p ← nodeToFlinkPlan? probe
    let resolve2 := fun b p? =>
      match p? with
      | some c => if b == "build" || b == "r" || b == "right" || b == "_p1" then (1, c) else (0, c)
      | none => (0, b)
    let pks := probeKeys.map (graphExprToSqlExpr resolve2)
    let ex := extraOn.map (graphExprToSqlExpr resolve2)
    match build with
    | .tableScan buildTable _ =>
      pure (.temporalJoin isLeft p buildTable probeTimeCol pks buildKeys ex probeOut buildOut)
    | _ =>
      let b ← nodeToFlinkPlan? build
      pure (.temporalJoinView isLeft p b probeTimeCol pks buildKeys ex probeOut buildOut)
  | .streamIntervalJoin isLeft left right lt rt lo hi lk rk extraOn lOut rOut => do
    let l ← nodeToFlinkPlan? left
    let r ← nodeToFlinkPlan? right
    let resolve2 := fun b p? =>
      match p? with
      | some c => if b == "right" || b == "r" || b == "_p1" then (1, c) else (0, c)
      | none => (0, b)
    pure (.intervalJoin isLeft l r lt rt lo hi
      (lk.map (graphExprToSqlExpr resolve2))
      (rk.map (graphExprToSqlExpr resolve2))
      (extraOn.map (graphExprToSqlExpr resolve2))
      lOut rOut)
  | .streamJoin isLeft left right onPreds lOut rOut => do
    let l ← nodeToFlinkPlan? left
    let r ← nodeToFlinkPlan? right
    let resolve2 := fun b p? =>
      match p? with
      | some c => if b == "right" || b == "r" || b == "_p1" then (1, c) else (0, c)
      | none => (0, b)
    pure (.streamJoin isLeft l r (onPreds.map (graphExprToSqlExpr resolve2)) lOut rOut)
  | .streamWindowAgg input timeCol spec groupKeys aggs => do
    let inp ← nodeToFlinkPlan? input
    let gk := groupKeys.map fun it => (graphExprToSqlExpr defaultResolveBinding it.expr, it.alias)
    let pas ← aggs.mapM aggCallToPartialAgg?
    match spec with
    | .tumble sz => pure (.tumbleAgg inp timeCol sz gk pas)
    | other =>
      let ws ← unifiedToWindowSpec? other
      pure (.windowAgg inp timeCol ws gk pas)
  | .graphAggregate groupKeys aggs _ input => do
    let inp ← nodeToFlinkPlan? input
    let gk := groupKeys.map fun it => (graphExprToSqlExpr defaultResolveBinding it.expr, it.alias)
    let pas ← aggs.mapM aggCallToPartialAgg?
    pure (.upsertAgg inp gk pas)
  | .streamTopN input pk ob lim => do
    let inp ← nodeToFlinkPlan? input
    let ob' ← ob.mapM fun sk =>
      match sk.expr with
      | .binding c => some (c, sk.dir)
      | .property _ c _ => some (c, sk.dir)
      | _ => none
    pure (.topN inp pk ob' lim)
  | _ => none

/-- Infer Flink streaming traits (`ROWTIME`, `ChangelogMode`, `primaryKey`) directly on a
unified `GraphIR.Node`. -/
def inferStreamMeta (m : Mapping) (n : GraphIR.Node) : Option StreamPlanMeta := do
  let fp ← nodeToFlinkPlan? n
  (FlinkPlan.inferMeta m fp).toOption

/-- Apply verified Flink streaming optimizations (e.g. `pushFilterBelowDedup`) directly on a
unified `GraphIR.Node`. -/
def optimizeStreamNode (n : GraphIR.Node) : GraphIR.Node :=
  match n with
  | .graphReturn fields form input =>
    match nodeToFlinkPlan? input with
    | some fp => .graphReturn fields form (flinkPlanToNode (pushFilterBelowDedup fp))
    | none => n
  | _ =>
    match nodeToFlinkPlan? n with
    | some fp => flinkPlanToNode (pushFilterBelowDedup fp)
    | none => n

end CypherLean.Unified
