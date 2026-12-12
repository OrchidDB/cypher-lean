import CypherLean.Materialize.Split
import CypherLean.Materialize.FlinkPlanOpt

/-!
# Multi-Query Flink DAG IR, Common Subplan Elimination, and Sink Coalescing

Compiles multiple `Sql.Select` queries into **one unified, optimized Flink SQL DAG**
(`FlinkDag`) plus a list of residual PostgreSQL queries (`MultiSplitPlan`):

1. **Common Subplan Elimination (CSE / Hash-Consing)**:
   Identical `scan`, `filter`, `project`, `temporalJoin`, `tumbleAgg`, and
   `upsertAgg` subplans across queries share a single `NodeId` in `FlinkDag.nodes`.
   Nodes with fan-out ≥ 2 are rendered as `CREATE TEMPORARY VIEW`s feeding a
   single `BEGIN STATEMENT SET; ... END;` Flink job.
2. **Column-Union Sink Coalescing**:
   Multiple `project` sinks over the same upstream `FlinkPlan` merge into a single
   shared materialized PostgreSQL table carrying the union of their columns
   (preserving PKs and event time).
3. **Disjunctive Filter Merging** (optional, enabled by default):
   Two filtered streams `filter P1 base` and `filter P2 base` over the same base
   merge into a single `filter (P1 OR P2) base` sink, pushing `P1` and `P2` into
   each query's residual PostgreSQL `WHERE` clause.
4. **Tumble-Window Aggregate Coalescing**:
   Multiple `tumbleAgg` sinks sharing `(input, timeCol, windowSizeMs, groupKeys)`
   merge into one Flink tumbling-window operator and one shared sink table,
   deduplicating identical `PartialAgg`s across queries.
-/

namespace CypherLean.Materialize

open CypherLean Sql

abbrev NodeId := Nat

/-! ## Complete structural equality for CSE -/

mutual
partial def sqlExprBeq : Sql.Expr → Sql.Expr → Bool
  | .col l1 p1 c1, .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2
  | .lit v1, .lit v2 => v1 == v2
  | .cmp o1 a1 b1, .cmp o2 a2 b2 => o1 == o2 && sqlExprBeq a1 a2 && sqlExprBeq b1 b2
  | .arith o1 a1 b1, .arith o2 a2 b2 => o1 == o2 && sqlExprBeq a1 a2 && sqlExprBeq b1 b2
  | .and a1 b1, .and a2 b2 => sqlExprBeq a1 a2 && sqlExprBeq b1 b2
  | .or a1 b1, .or a2 b2 => sqlExprBeq a1 a2 && sqlExprBeq b1 b2
  | .not a1, .not a2 => sqlExprBeq a1 a2
  | .isNull a1, .isNull a2 => sqlExprBeq a1 a2
  | .isNotNull a1, .isNotNull a2 => sqlExprBeq a1 a2
  | .caseWhen arms1 d1, .caseWhen arms2 d2 =>
    sqlExprPairListBeq arms1 arms2 && sqlExprBeq d1 d2
  | .size a1, .size a2 => sqlExprBeq a1 a2
  | .abs a1, .abs a2 => sqlExprBeq a1 a2
  | .strPred o1 a1 b1, .strPred o2 a2 b2 => o1 == o2 && sqlExprBeq a1 a2 && sqlExprBeq b1 b2
  | .fn n1 xs1, .fn n2 xs2 => n1 == n2 && sqlExprListBeq xs1 xs2
  | .countStar, .countStar => true
  | .agg f1 a1, .agg f2 a2 => f1 == f2 && sqlExprBeq a1 a2
  | .array xs1, .array xs2 => sqlExprListBeq xs1 xs2
  | _, _ => false

partial def sqlExprListBeq : List Sql.Expr → List Sql.Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => sqlExprBeq a b && sqlExprListBeq as bs
  | _, _ => false

partial def sqlExprPairListBeq : List (Sql.Expr × Sql.Expr) → List (Sql.Expr × Sql.Expr) → Bool
  | [], [] => true
  | (a1, b1) :: xs, (a2, b2) :: ys =>
    sqlExprBeq a1 a2 && sqlExprBeq b1 b2 && sqlExprPairListBeq xs ys
  | _, _ => false
end

def sqlNamedExprListBeq : List (Sql.Expr × String) → List (Sql.Expr × String) → Bool
  | [], [] => true
  | (e1, n1) :: xs, (e2, n2) :: ys =>
    n1 == n2 && sqlExprBeq e1 e2 && sqlNamedExprListBeq xs ys
  | _, _ => false

def partialAggBeq : PartialAgg → PartialAgg → Bool
  | .countStar, .countStar => true
  | .count a, .count b => sqlExprBeq a b
  | .countDistinct a, .countDistinct b => sqlExprBeq a b
  | .sum a, .sum b => sqlExprBeq a b
  | .min a, .min b => sqlExprBeq a b
  | .max a, .max b => sqlExprBeq a b
  | .jsonbObjAgg fs1 ob1, .jsonbObjAgg fs2 ob2 =>
    fs1.length == fs2.length &&
      (fs1.zip fs2).all (fun ((k1, e1), (k2, e2)) => k1 == k2 && sqlExprBeq e1 e2) &&
    ob1.length == ob2.length &&
      (ob1.zip ob2).all fun ((e1, d1), (e2, d2)) => d1 == d2 && sqlExprBeq e1 e2
  | .rowArrayAgg t1 fs1 ob1, .rowArrayAgg t2 fs2 ob2 =>
    t1 == t2 && fs1.length == fs2.length &&
      (fs1.zip fs2).all (fun ((k1, ty1, e1), (k2, ty2, e2)) => k1 == k2 && ty1 == ty2 && sqlExprBeq e1 e2) &&
    ob1.length == ob2.length &&
      (ob1.zip ob2).all fun ((e1, d1), (e2, d2)) => d1 == d2 && sqlExprBeq e1 e2
  | .arrayAgg a, .arrayAgg b => sqlExprBeq a b
  | .filtered a1 p1, .filtered a2 p2 => partialAggBeq a1 a2 && sqlExprBeq p1 p2
  | _, _ => false

def partialAggNamedListBeq : List (PartialAgg × String) → List (PartialAgg × String) → Bool
  | [], [] => true
  | (a1, n1) :: xs, (a2, n2) :: ys =>
    n1 == n2 && partialAggBeq a1 a2 && partialAggNamedListBeq xs ys
  | _, _ => false

def flinkPlanBeq : FlinkPlan → FlinkPlan → Bool
  | .scan t1, .scan t2 => t1 == t2
  | .filter p1 i1, .filter p2 i2 => sqlExprBeq p1 p2 && flinkPlanBeq i1 i2
  | .project it1 i1, .project it2 i2 => sqlNamedExprListBeq it1 it2 && flinkPlanBeq i1 i2
  | .temporalJoin l1 p1 b1 rt1 pk1 bk1 ex1 po1 bo1,
    .temporalJoin l2 p2 b2 rt2 pk2 bk2 ex2 po2 bo2 =>
    l1 == l2 && b1 == b2 && rt1 == rt2 && bk1 == bk2 &&
    po1 == po2 && bo1 == bo2 &&
    sqlExprListBeq pk1 pk2 && sqlExprListBeq ex1 ex2 && flinkPlanBeq p1 p2
  | .tumbleAgg i1 rt1 sz1 gk1 ag1, .tumbleAgg i2 rt2 sz2 gk2 ag2 =>
    rt1 == rt2 && sz1 == sz2 &&
    sqlNamedExprListBeq gk1 gk2 && partialAggNamedListBeq ag1 ag2 && flinkPlanBeq i1 i2
  | .upsertAgg i1 gk1 ag1, .upsertAgg i2 gk2 ag2 =>
    sqlNamedExprListBeq gk1 gk2 && partialAggNamedListBeq ag1 ag2 && flinkPlanBeq i1 i2
  | .dedup i1 pk1 rt1 kl1, .dedup i2 pk2 rt2 kl2 =>
    pk1 == pk2 && rt1 == rt2 && kl1 == kl2 && flinkPlanBeq i1 i2
  | .temporalJoinView l1 p1 b1 rt1 pk1 bk1 ex1 po1 bo1,
    .temporalJoinView l2 p2 b2 rt2 pk2 bk2 ex2 po2 bo2 =>
    l1 == l2 && rt1 == rt2 && bk1 == bk2 && po1 == po2 && bo1 == bo2 &&
    sqlExprListBeq pk1 pk2 && sqlExprListBeq ex1 ex2 && flinkPlanBeq p1 p2 && flinkPlanBeq b1 b2
  | .intervalJoin l1 p1 r1 lt1 rt1 lo1 hi1 lk1 rk1 ex1 po1 bo1,
    .intervalJoin l2 p2 r2 lt2 rt2 lo2 hi2 lk2 rk2 ex2 po2 bo2 =>
    l1 == l2 && lt1 == lt2 && rt1 == rt2 && lo1 == lo2 && hi1 == hi2 &&
    po1 == po2 && bo1 == bo2 &&
    sqlExprListBeq lk1 lk2 && sqlExprListBeq rk1 rk2 && sqlExprListBeq ex1 ex2 &&
    flinkPlanBeq p1 p2 && flinkPlanBeq r1 r2
  | .streamJoin l1 p1 r1 on1 po1 bo1, .streamJoin l2 p2 r2 on2 po2 bo2 =>
    l1 == l2 && po1 == po2 && bo1 == bo2 && sqlExprListBeq on1 on2 &&
    flinkPlanBeq p1 p2 && flinkPlanBeq r1 r2
  | .windowAgg i1 rt1 sp1 gk1 ag1, .windowAgg i2 rt2 sp2 gk2 ag2 =>
    rt1 == rt2 && sp1 == sp2 && sqlNamedExprListBeq gk1 gk2 &&
    partialAggNamedListBeq ag1 ag2 && flinkPlanBeq i1 i2
  | .topN i1 pk1 ob1 lim1, .topN i2 pk2 ob2 lim2 =>
    pk1 == pk2 && ob1 == ob2 && lim1 == lim2 && flinkPlanBeq i1 i2
  | _, _ => false

/-! ## Shared Flink DAG Representation -/

/-- A node operation in a shared Flink DAG, referencing upstream nodes by `NodeId`. -/
inductive DagOp where
  | scan (table : String)
  | filter (pred : Sql.Expr) (input : NodeId)
  | project (items : List (Sql.Expr × String)) (input : NodeId)
  | temporalJoin
      (isLeft : Bool)
      (probe : NodeId)
      (buildTable : String)
      (probeTimeCol : String)
      (probeKeys : List Sql.Expr)
      (buildKeys : List String)
      (extraOn : List Sql.Expr)
      (probeOut : List (String × String))
      (buildOut : List (String × String))
  | tumbleAgg
      (input : NodeId)
      (timeCol : String)
      (windowSizeMs : Nat)
      (groupKeys : List (Sql.Expr × String))
      (aggs : List (PartialAgg × String))
  | upsertAgg
      (input : NodeId)
      (groupKeys : List (Sql.Expr × String))
      (aggs : List (PartialAgg × String))
  | dedup
      (input : NodeId)
      (partitionKeys : List String)
      (timeCol : String)
      (keepLast : Bool)
  | temporalJoinView
      (isLeft : Bool)
      (probe : NodeId)
      (build : NodeId)
      (probeTimeCol : String)
      (probeKeys : List Sql.Expr)
      (buildKeys : List String)
      (extraOn : List Sql.Expr)
      (probeOut : List (String × String))
      (buildOut : List (String × String))
  | intervalJoin
      (isLeft : Bool)
      (left : NodeId)
      (right : NodeId)
      (leftTimeCol : String)
      (rightTimeCol : String)
      (lowerMs : Int)
      (upperMs : Int)
      (leftKeys : List Sql.Expr)
      (rightKeys : List Sql.Expr)
      (extraOn : List Sql.Expr)
      (leftOut : List (String × String))
      (rightOut : List (String × String))
  | streamJoin
      (isLeft : Bool)
      (left : NodeId)
      (right : NodeId)
      (onPreds : List Sql.Expr)
      (leftOut : List (String × String))
      (rightOut : List (String × String))
  | windowAgg
      (input : NodeId)
      (timeCol : String)
      (spec : WindowSpec)
      (groupKeys : List (Sql.Expr × String))
      (aggs : List (PartialAgg × String))
  | topN
      (input : NodeId)
      (partitionKeys : List String)
      (orderBy : List (String × GraphIR.SortDir))
      (limit : Nat)

def dagOpBeq : DagOp → DagOp → Bool
  | .scan t1, .scan t2 => t1 == t2
  | .filter p1 i1, .filter p2 i2 => i1 == i2 && sqlExprBeq p1 p2
  | .project it1 i1, .project it2 i2 => i1 == i2 && sqlNamedExprListBeq it1 it2
  | .temporalJoin l1 p1 b1 rt1 pk1 bk1 ex1 po1 bo1,
    .temporalJoin l2 p2 b2 rt2 pk2 bk2 ex2 po2 bo2 =>
    l1 == l2 && p1 == p2 && b1 == b2 && rt1 == rt2 && bk1 == bk2 &&
    po1 == po2 && bo1 == bo2 && sqlExprListBeq pk1 pk2 && sqlExprListBeq ex1 ex2
  | .tumbleAgg i1 rt1 sz1 gk1 ag1, .tumbleAgg i2 rt2 sz2 gk2 ag2 =>
    i1 == i2 && rt1 == rt2 && sz1 == sz2 &&
    sqlNamedExprListBeq gk1 gk2 && partialAggNamedListBeq ag1 ag2
  | .upsertAgg i1 gk1 ag1, .upsertAgg i2 gk2 ag2 =>
    i1 == i2 && sqlNamedExprListBeq gk1 gk2 && partialAggNamedListBeq ag1 ag2
  | .dedup i1 pk1 rt1 kl1, .dedup i2 pk2 rt2 kl2 =>
    i1 == i2 && pk1 == pk2 && rt1 == rt2 && kl1 == kl2
  | .temporalJoinView l1 p1 b1 rt1 pk1 bk1 ex1 po1 bo1,
    .temporalJoinView l2 p2 b2 rt2 pk2 bk2 ex2 po2 bo2 =>
    l1 == l2 && p1 == p2 && b1 == b2 && rt1 == rt2 && bk1 == bk2 &&
    po1 == po2 && bo1 == bo2 && sqlExprListBeq pk1 pk2 && sqlExprListBeq ex1 ex2
  | .intervalJoin l1 p1 r1 lt1 rt1 lo1 hi1 lk1 rk1 ex1 po1 bo1,
    .intervalJoin l2 p2 r2 lt2 rt2 lo2 hi2 lk2 rk2 ex2 po2 bo2 =>
    l1 == l2 && p1 == p2 && r1 == r2 && lt1 == lt2 && rt1 == rt2 &&
    lo1 == lo2 && hi1 == hi2 && po1 == po2 && bo1 == bo2 &&
    sqlExprListBeq lk1 lk2 && sqlExprListBeq rk1 rk2 && sqlExprListBeq ex1 ex2
  | .streamJoin l1 p1 r1 on1 po1 bo1, .streamJoin l2 p2 r2 on2 po2 bo2 =>
    l1 == l2 && p1 == p2 && r1 == r2 && po1 == po2 && bo1 == bo2 && sqlExprListBeq on1 on2
  | .windowAgg i1 rt1 sp1 gk1 ag1, .windowAgg i2 rt2 sp2 gk2 ag2 =>
    i1 == i2 && rt1 == rt2 && sp1 == sp2 &&
    sqlNamedExprListBeq gk1 gk2 && partialAggNamedListBeq ag1 ag2
  | .topN i1 pk1 ob1 lim1, .topN i2 pk2 ob2 lim2 =>
    i1 == i2 && pk1 == pk2 && ob1 == ob2 && lim1 == lim2
  | _, _ => false

/-- Upstream `NodeId` inputs of a `DagOp`. -/
def DagOp.inputs : DagOp → List NodeId
  | .scan _ => []
  | .filter _ i => [i]
  | .project _ i => [i]
  | .temporalJoin _ p _ _ _ _ _ _ _ => [p]
  | .tumbleAgg i _ _ _ _ => [i]
  | .upsertAgg i _ _ => [i]
  | .dedup i _ _ _ => [i]
  | .temporalJoinView _ p b _ _ _ _ _ _ => [p, b]
  | .intervalJoin _ l r _ _ _ _ _ _ _ _ _ => [l, r]
  | .streamJoin _ l r _ _ _ => [l, r]
  | .windowAgg i _ _ _ _ => [i]
  | .topN i _ _ _ => [i]

/-- A materialized PostgreSQL sink fed by `nodeId` in the Flink DAG. -/
structure DagSink where
  nodeId : NodeId
  spec : SinkSpec

/-- A topologically-ordered, deduplicated Flink SQL DAG.
Invariant: for every node at index `i`, every `j ∈ (nodes[i]).inputs` satisfies `j < i`. -/
structure FlinkDag where
  nodes : Array DagOp := #[]
  sinks : List DagSink := []

/-- Result of compiling multiple `Sql.Select` queries into one optimized Flink DAG
plus residual PostgreSQL queries (1-to-1 with the input queries). -/
structure MultiSplitPlan where
  dag : FlinkDag
  postgresQueries : List Sql.Select

/-! ## Hash-Consing (Common Subplan Elimination) -/

/-- Find an existing structurally-identical `DagOp` in `dag.nodes`. -/
def FlinkDag.findOp? (dag : FlinkDag) (op : DagOp) : Option NodeId :=
  dag.nodes.findIdx? (dagOpBeq · op)

/-- Helper: merge two `(src, dst)` projection lists when every shared `dst` maps to the
same `src` (so widening a shared `streamJoin` node preserves all existing column lookups). -/
private def mergeJoinOut? (existing added : List (String × String)) : Option (List (String × String)) :=
  added.foldlM (fun acc (s, d) =>
    match acc.find? (·.2 == d) with
    | some (s0, _) => if s0 == s then some acc else none
    | none => some (acc ++ [(s, d)])) existing

/-- Intern a `DagOp` into `dag`, returning its existing `NodeId` if already present
(CSE) or appending it as a new node. For `.streamJoin` with identical
`(isLeft, lId, rId, onPreds)` whose column mappings are compatible (no `dst` conflict)
and which is not directly a positional sink root, unifies the two joins into one shared
DAG node (`stream.dag-subjoin-cse`), eliminating duplicate RocksDB join state! -/
def FlinkDag.intern (dag : FlinkDag) (op : DagOp) : FlinkDag × NodeId :=
  match dag.findOp? op with
  | some id => (dag, id)
  | none =>
    match op with
    | .streamJoin isLeft lId rId onPreds leftOut rightOut =>
      let sinkNodeIds := dag.sinks.map (·.nodeId)
      let matchIdx? := (List.range dag.nodes.size).findSome? fun idx =>
        if sinkNodeIds.contains idx then none
        else
          match dag.nodes[idx]? with
          | some (DagOp.streamJoin isL2 l2 r2 on2 lOut2 rOut2) =>
            if isL2 == isLeft && l2 == lId && r2 == rId && sqlExprListBeq on2 onPreds then
              match mergeJoinOut? lOut2 leftOut, mergeJoinOut? rOut2 rightOut with
              | some lMerged, some rMerged =>
                let allDsts := lMerged.map (·.2) ++ rMerged.map (·.2)
                if allDsts.Nodup then some (idx, lMerged, rMerged) else none
              | _, _ => none
            else none
          | _ => none
      match matchIdx? with
      | some (idx, lMerged, rMerged) =>
        let updatedOp := DagOp.streamJoin isLeft lId rId onPreds lMerged rMerged
        ({ dag with nodes := dag.nodes.set! idx updatedOp }, idx)
      | none =>
        -- Filter-relaxation CSE (`stream.dag-filter-relax-cse`):
        -- If `isLeft == false` and `lId` (or `rId`) is a `.filter p base`, check if an
        -- existing unfiltered non-sink `.streamJoin false lBase rBase onPreds ...` already
        -- exists in `dag`. If so, share it and emit a stateless `.filter` on top!
        let unwrapFilter (nid : NodeId) : NodeId × Option Sql.Expr :=
          match dag.nodes[nid]? with
          | some (DagOp.filter p base) => (base, some p)
          | _ => (nid, none)
        let (lBase, lPred?) := unwrapFilter lId
        let (rBase, rPred?) := unwrapFilter rId
        let relaxMatch? :=
          if !isLeft && (lPred?.isSome || rPred?.isSome) then
            (List.range dag.nodes.size).findSome? fun idx =>
              if sinkNodeIds.contains idx then none
              else
                match dag.nodes[idx]? with
                | some (DagOp.streamJoin false l2 r2 on2 lOut2 rOut2) =>
                  if l2 == lBase && r2 == rBase && sqlExprListBeq on2 onPreds then
                    -- Ensure all columns referenced by lPred?/rPred? are carried out of the shared join
                    let lPredCols : List String := match lPred? with | some p => (exprLevel0Cols p).map (·.2) | none => []
                    let rPredCols : List String := match rPred? with | some p => (exprLevel0Cols p).map (·.2) | none => []
                    let lExtra : List (String × String) := lPredCols.map fun c => (c, c)
                    let rExtra : List (String × String) := rPredCols.map fun c => (c, s!"__fr_{c}")
                    match mergeJoinOut? lOut2 (leftOut ++ lExtra), mergeJoinOut? rOut2 (rightOut ++ rExtra) with
                    | some lMerged, some rMerged =>
                      let allDsts := lMerged.map (·.2) ++ rMerged.map (·.2)
                      if allDsts.Nodup then
                        let pLRew : Option Sql.Expr := lPred?.map (rewriteExprLevel0 fun _ c =>
                          match lMerged.find? (·.1 == c) with | some (_, d) => .col 0 0 d | none => .col 0 0 c)
                        let pRRew : Option Sql.Expr := rPred?.map (rewriteExprLevel0 fun _ c =>
                          match rMerged.find? (·.1 == c) with | some (_, d) => .col 0 0 d | none => .col 0 0 c)
                        let combPred? : Option Sql.Expr := match pLRew, pRRew with
                          | some a, some b => some (Sql.Expr.and a b)
                          | some a, none => some a
                          | none, some b => some b
                          | none, none => none
                        combPred?.map fun cp => (idx, lMerged, rMerged, cp)
                      else none
                    | _, _ => none
                  else none
                | _ => none
          else none
        match relaxMatch? with
        | some (idx, lMerged, rMerged, cp) =>
          let updatedOp := DagOp.streamJoin false lBase rBase onPreds lMerged rMerged
          let dag1 := { dag with nodes := dag.nodes.set! idx updatedOp }
          let fId := dag1.nodes.size
          ({ dag1 with nodes := dag1.nodes.push (.filter cp idx) }, fId)
        | none =>
          let id := dag.nodes.size
          ({ dag with nodes := dag.nodes.push op }, id)
    | _ =>
      let id := dag.nodes.size
      ({ dag with nodes := dag.nodes.push op }, id)

/-- Insert a `FlinkPlan` bottom-up into `dag` with automatic CSE. -/
def FlinkDag.insertPlan (dag : FlinkDag) : FlinkPlan → FlinkDag × NodeId
  | .scan t => dag.intern (.scan t)
  | .filter pred input =>
    let (dag1, inId) := dag.insertPlan input
    dag1.intern (.filter pred inId)
  | .project items input =>
    let (dag1, inId) := dag.insertPlan input
    dag1.intern (.project items inId)
  | .temporalJoin isLeft probe buildTable probeTimeCol probeKeys buildKeys extraOn probeOut buildOut =>
    let (dag1, pId) := dag.insertPlan probe
    dag1.intern (.temporalJoin isLeft pId buildTable probeTimeCol probeKeys buildKeys extraOn probeOut buildOut)
  | .tumbleAgg input timeCol windowSizeMs groupKeys aggs =>
    let (dag1, inId) := dag.insertPlan input
    dag1.intern (.tumbleAgg inId timeCol windowSizeMs groupKeys aggs)
  | .upsertAgg input groupKeys aggs =>
    let (dag1, inId) := dag.insertPlan input
    dag1.intern (.upsertAgg inId groupKeys aggs)
  | .dedup input pk rt keepLast =>
    let (dag1, inId) := dag.insertPlan input
    dag1.intern (.dedup inId pk rt keepLast)
  | .temporalJoinView isLeft probe build rt pk bk ex po bo =>
    let (dag1, pId) := dag.insertPlan probe
    let (dag2, bId) := dag1.insertPlan build
    dag2.intern (.temporalJoinView isLeft pId bId rt pk bk ex po bo)
  | .intervalJoin isLeft left right lt rt lo hi lk rk ex po bo =>
    let (dag1, lId) := dag.insertPlan left
    let (dag2, rId) := dag1.insertPlan right
    dag2.intern (.intervalJoin isLeft lId rId lt rt lo hi lk rk ex po bo)
  | .streamJoin isLeft left right onPreds po bo =>
    let (dag1, lId) := dag.insertPlan left
    let (dag2, rId) := dag1.insertPlan right
    dag2.intern (.streamJoin isLeft lId rId onPreds po bo)
  | .windowAgg input rt spec gk ag =>
    let (dag1, inId) := dag.insertPlan input
    dag1.intern (.windowAgg inId rt spec gk ag)
  | .topN input pk ob lim =>
    let (dag1, inId) := dag.insertPlan input
    dag1.intern (.topN inId pk ob lim)

/-- Count how many downstream nodes and sinks reference each `NodeId` (fan-out).
Nodes with fan-out ≥ 2 are rendered as shared `CREATE TEMPORARY VIEW`s in Flink SQL. -/
def FlinkDag.refCounts (dag : FlinkDag) : Array Nat :=
  let init := Array.replicate dag.nodes.size 0
  let afterNodes := dag.nodes.foldl (fun counts op =>
    op.inputs.foldl (fun cs id =>
      if h : id < cs.size then cs.set id (cs[id] + 1) else cs) counts) init
  dag.sinks.foldl (fun cs s =>
    if h : s.nodeId < cs.size then cs.set s.nodeId (cs[s.nodeId] + 1) else cs) afterNodes

/-- Reconstruct the `FlinkPlan` denoted by `id` in `dag` (using `fuel` for termination). -/
def FlinkDag.toPlanAux (dag : FlinkDag) : Nat → NodeId → Option FlinkPlan
  | 0, _ => none
  | fuel + 1, id =>
    match dag.nodes[id]? with
    | none => none
    | some (.scan t) => some (.scan t)
    | some (.filter pred inId) => do
      let inp ← dag.toPlanAux fuel inId
      pure (.filter pred inp)
    | some (.project items inId) => do
      let inp ← dag.toPlanAux fuel inId
      pure (.project items inp)
    | some (.temporalJoin isLeft pId bTbl rt pk bk ex po bo) => do
      let inp ← dag.toPlanAux fuel pId
      pure (.temporalJoin isLeft inp bTbl rt pk bk ex po bo)
    | some (.tumbleAgg inId rt sz gk ag) => do
      let inp ← dag.toPlanAux fuel inId
      pure (.tumbleAgg inp rt sz gk ag)
    | some (.upsertAgg inId gk ag) => do
      let inp ← dag.toPlanAux fuel inId
      pure (.upsertAgg inp gk ag)
    | some (.dedup inId pk rt keepLast) => do
      let inp ← dag.toPlanAux fuel inId
      pure (.dedup inp pk rt keepLast)
    | some (.temporalJoinView isLeft pId bId rt pk bk ex po bo) => do
      let p ← dag.toPlanAux fuel pId
      let b ← dag.toPlanAux fuel bId
      pure (.temporalJoinView isLeft p b rt pk bk ex po bo)
    | some (.intervalJoin isLeft lId rId lt rt lo hi lk rk ex po bo) => do
      let l ← dag.toPlanAux fuel lId
      let r ← dag.toPlanAux fuel rId
      pure (.intervalJoin isLeft l r lt rt lo hi lk rk ex po bo)
    | some (.streamJoin isLeft lId rId onPreds po bo) => do
      let l ← dag.toPlanAux fuel lId
      let r ← dag.toPlanAux fuel rId
      pure (.streamJoin isLeft l r onPreds po bo)
    | some (.windowAgg inId rt spec gk ag) => do
      let inp ← dag.toPlanAux fuel inId
      pure (.windowAgg inp rt spec gk ag)
    | some (.topN inId pk ob lim) => do
      let inp ← dag.toPlanAux fuel inId
      pure (.topN inp pk ob lim)

def FlinkDag.toPlan (dag : FlinkDag) (id : NodeId) : Option FlinkPlan :=
  dag.toPlanAux (id + 1) id

/-- All source table names referenced by `scan` and `temporalJoin` nodes in `dag` (deduplicated). -/
def FlinkDag.sourceTables (dag : FlinkDag) : List String :=
  dag.nodes.foldl (fun acc op =>
    let add (xs : List String) (t : String) := if xs.contains t then xs else xs ++ [t]
    match op with
    | .scan t => add acc t
    | .temporalJoin _ _ bTbl _ _ _ _ _ _ => add acc bTbl
    | _ => acc) []

/-! ## Single-Pass DAG Operational Semantics -/

/-- Evaluate a single `DagOp` given the DAG nodes and already-computed outputs of earlier nodes `env`. -/
def evalDagOp {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (dagNodes : Array DagOp) (env : Array (List (Row α))) : DagOp → List (Row α)
  | .scan table => db table
  | .filter pred inId =>
    let rows := env.getD inId []
    rows.filter fun r => isTrue (Sql.evalExpr db [[r]] [] pred)
  | .project items inId =>
    let rows := env.getD inId []
    rows.map fun r =>
      rowOfPairs (items.map fun (e, name) => (name, Sql.evalExpr db [[r]] [] e))
  | .temporalJoin isLeft pId buildTable probeTimeCol probeKeys buildKeys extraOn probeOut buildOut =>
    let buildTimeCol := (tableStreamMeta m buildTable).watermark.map (·.column)
    let pRows := env.getD pId []
    pRows.flatMap fun p =>
      let pkVals := probeKeys.map fun e => Sql.evalExpr db [[p]] [] e
      let probeTs := tsOf (p probeTimeCol)
      let candidates := temporalLookup (db buildTable) buildKeys pkVals buildTimeCol tsOf probeTs
      let matched := candidates.filter fun b => Sql.holdsAll db [[p, b]] extraOn
      if matched.isEmpty && isLeft then
        [rowOfPairs (probeOut.map (fun (src, dst) => (dst, p src)) ++
                     buildOut.map (fun (_, dst) => (dst, none)))]
      else
        matched.map fun b =>
          rowOfPairs (probeOut.map (fun (src, dst) => (dst, p src)) ++
                      buildOut.map (fun (src, dst) => (dst, b src)))
  | .tumbleAgg inId timeCol windowSizeMs groupKeys aggs =>
    let rows := env.getD inId []
    let stamped : List (Int × Int × List (Option α) × Row α) :=
      rows.filterMap fun r =>
        match tsOf (r timeCol) with
        | some t =>
          let ws := winStart t windowSizeMs
          let we := ws + Int.ofNat windowSizeMs
          let gVals := groupKeys.map fun (e, _) => Sql.evalExpr db [[r]] [] e
          some (ws, we, gVals, r)
        | none => none
    let groups := groupBy (fun x => (x.1, x.2.1, x.2.2.1)) stamped
    groups.filterMap fun grp =>
      match grp with
      | [] => none
      | (ws, we, gVals, _) :: _ =>
        if windowClosed watermark we then
          let gRows := grp.map (·.2.2.2)
          let keyPairs := (groupKeys.map (·.2)).zip gVals
          let aggPairs := aggs.map fun (a, name) => (name, evalPartialAgg db gRows a)
          some (rowOfPairs (
            [("window_start", Scalar.ofLit (.int ws)),
             ("window_end", Scalar.ofLit (.int we)),
             ("window_time", Scalar.ofLit (.int (we - 1)))] ++
            keyPairs ++ aggPairs))
        else none
  | .upsertAgg inId groupKeys aggs =>
    let rows := env.getD inId []
    if groupKeys.isEmpty then
      let aggPairs := aggs.map fun (a, name) => (name, evalPartialAgg db rows a)
      [rowOfPairs ([("__pk", Scalar.ofLit (.int 1))] ++ aggPairs)]
    else
      let groups := groupBy (fun r => groupKeys.map fun (e, _) => Sql.evalExpr db [[r]] [] e) rows
      groups.filterMap fun grp =>
        match grp with
        | [] => none
        | r0 :: _ =>
          let gVals := groupKeys.map fun (e, _) => Sql.evalExpr db [[r0]] [] e
          let keyPairs := (groupKeys.map (·.2)).zip gVals
          let aggPairs := aggs.map fun (a, name) => (name, evalPartialAgg db grp a)
          some (rowOfPairs (keyPairs ++ aggPairs))
  | .dedup inId partitionKeys timeCol keepLast =>
    let rows := env.getD inId []
    let groups := groupBy (fun r => partitionKeys.map r) rows
    groups.filterMap fun grp =>
      grp.foldl (fun best r =>
        match best, tsOf (r timeCol) with
        | none, some rt => some (rt, r)
        | some (bestT, _), some rt =>
          if keepLast then (if bestT ≤ rt then some (rt, r) else best)
          else (if rt < bestT then some (rt, r) else best)
        | none, none => some (0, r)
        | some _, none => best) none |>.map (·.2)
  | .temporalJoinView isLeft pId bId probeTimeCol probeKeys buildKeys extraOn probeOut buildOut =>
    let (buildRows, buildTimeCol) :=
      match dagNodes[bId]? with
      | some (.dedup rawId _ btc true) => (env.getD rawId [], some btc)
      | _ => (env.getD bId [], none)
    evalTemporalJoinRows db tsOf isLeft (env.getD pId []) buildRows
      probeTimeCol buildTimeCol probeKeys buildKeys extraOn probeOut buildOut
  | .intervalJoin isLeft lId rId leftTimeCol rightTimeCol lowerMs upperMs leftKeys rightKeys extraOn leftOut rightOut =>
    let lRows := env.getD lId []
    let rRows := env.getD rId []
    lRows.flatMap fun l =>
      let lKeyVals := leftKeys.map fun e => Sql.evalExpr db [[l]] [] e
      let lTs := tsOf (l leftTimeCol)
      let matched := rRows.filter fun r =>
        let rKeyVals := rightKeys.map fun e => Sql.evalExpr db [[r]] [] e
        let keyOk := keyEq lKeyVals rKeyVals
        let timeOk :=
          match lTs, tsOf (r rightTimeCol) with
          | some lt, some rt => decide (lt + lowerMs ≤ rt && rt ≤ lt + upperMs)
          | _, _ => false
        keyOk && timeOk && Sql.holdsAll db [[l, r]] extraOn
      if matched.isEmpty && isLeft then
        [rowOfPairs (leftOut.map (fun (src, dst) => (dst, l src)) ++
                     rightOut.map (fun (_, dst) => (dst, none)))]
      else
        matched.map fun r =>
          rowOfPairs (leftOut.map (fun (src, dst) => (dst, l src)) ++
                      rightOut.map (fun (src, dst) => (dst, r src)))
  | .streamJoin isLeft lId rId onPreds leftOut rightOut =>
    let lRows := env.getD lId []
    let rRows := env.getD rId []
    lRows.flatMap fun l =>
      let matched := rRows.filter fun r => Sql.holdsAll db [[l, r]] onPreds
      if matched.isEmpty && isLeft then
        [rowOfPairs (leftOut.map (fun (src, dst) => (dst, l src)) ++
                     rightOut.map (fun (_, dst) => (dst, none)))]
      else
        matched.map fun r =>
          rowOfPairs (leftOut.map (fun (src, dst) => (dst, l src)) ++
                      rightOut.map (fun (src, dst) => (dst, r src)))
  | .windowAgg inId timeCol spec groupKeys aggs =>
    let rows := env.getD inId []
    let stamped : List (Int × Int × List (Option α) × Row α) :=
      rows.flatMap fun r =>
        match tsOf (r timeCol) with
        | some t =>
          let gVals := groupKeys.map fun (e, _) => Sql.evalExpr db [[r]] [] e
          (spec.windowsFor t).map fun (ws, we) => (ws, we, gVals, r)
        | none => []
    let groups := groupBy (fun x => (x.1, x.2.1, x.2.2.1)) stamped
    groups.filterMap fun grp =>
      match grp with
      | [] => none
      | (ws, we, gVals, _) :: _ =>
        if windowClosed watermark we then
          let gRows := grp.map (·.2.2.2)
          let keyPairs := (groupKeys.map (·.2)).zip gVals
          let aggPairs := aggs.map fun (a, name) => (name, evalPartialAgg db gRows a)
          some (rowOfPairs (
            [("window_start", Scalar.ofLit (.int ws)),
             ("window_end", Scalar.ofLit (.int we)),
             ("window_time", Scalar.ofLit (.int (we - 1)))] ++
            keyPairs ++ aggPairs))
        else none
  | .topN inId partitionKeys orderBy limit =>
    let rows := env.getD inId []
    let groups := groupBy (fun r => partitionKeys.map r) rows
    let sortDirs := orderBy.map fun (_, d) => (d, GraphIR.NullsOrder.last)
    groups.flatMap fun grp =>
      let sorted := sortBy (fun a b =>
        cmpKeys sortDirs (orderBy.map fun (c, _) => a c) (orderBy.map fun (c, _) => b c) == .lt) grp
      let top := sorted.take limit
      (top.zip (List.range top.length)).map fun (r, idx) =>
        fun c => if c == "__rn" then some (Scalar.ofNat (idx + 1)) else r c

/-- Evaluate every node in `dag` once in topological order. -/
def evalDagAt {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (dag : FlinkDag) : Array (List (Row α)) :=
  dag.nodes.foldl (fun env op => env.push (evalDagOp m db tsOf watermark dag.nodes env op)) #[]

/-- Materialize all sinks of `dag` into `db`. -/
def withMaterializedDag {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (dag : FlinkDag) : Tables α :=
  let env := evalDagAt m db tsOf watermark dag
  dag.sinks.foldl (fun curDb s => withMaterialized curDb s.spec.tableName (env.getD s.nodeId [])) db

/-- Evaluate a `MultiSplitPlan` at `watermark`:
1. Execute the single unified `FlinkDag` once and write all materialized sinks into Postgres.
2. Evaluate each residual PostgreSQL query against the updated database. -/
def evalMultiSplitAt {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (mp : MultiSplitPlan) : List (List (Sql.OutRow α)) :=
  let db' := withMaterializedDag m db tsOf watermark mp.dag
  mp.postgresQueries.map (Sql.evalQuery db')

/-! ## Multi-Query Optimization: Sink Coalescing & DAG Compilation -/

/-- Configuration for multi-query partial materialization. -/
structure MultiSplitConfig where
  /-- Prefix for shared materialized sink tables. -/
  sinkPrefix : String := "flink_mat_"
  /-- Optional tumbling window size (ms) for `GROUP BY` queries. -/
  tumbleWindowMs : Option Nat := none
  /-- Optional generalized Windowing TVF (`TUMBLE`, `HOP`, `CUMULATE`). -/
  windowSpec : Option WindowSpec := none
  /-- Allow unwindowed `upsertAgg` when no window is configured. -/
  allowUpsertAgg : Bool := false
  /-- Allow stream-to-stream joins inside Flink (`intervalJoin` / `streamJoin`). -/
  allowStreamToStreamJoin : Bool := false
  /-- Merge two filtered streams `filter P1 base` and `filter P2 base` into one
  `filter (P1 OR P2) base` sink, pushing `P1`/`P2` into residual Postgres `WHERE`. -/
  mergeDisjunctiveFilters : Bool := true
  /-- Allow mutable `versionedTable`s (receiving `UPDATE`/`DELETE`) with a PRIMARY KEY
  to drive retract-capable Flink pipelines (`streamJoin`, `upsertAgg`, PK-upsert sinks). -/
  allowMutableDrive : Bool := false
  /-- Use retract-capable `streamJoin` instead of point-in-time `temporalJoin` when joining
  mutable `versionedTable`s for exact current-state SQL semantics under `UPDATE`/`DELETE`. -/
  exactCurrentState : Bool := false
  /-- Push unfiltered `ORDER BY ... LIMIT K` (`K ≤ 200`) into Flink `TopN`. -/
  pushTopN : Bool := false
  skipSingleTableProject : Bool := true
  maxStreamJoinDepth : Nat := 0
  maxRegularJoinStateRows : Nat := 0
  materializeResidualCounts : Bool := false
  rollupDependentEntities : Bool := false
  wireRollup : Bool := false
  /-- Opt-in wire-format blob compression: packs read-only wide PK/Top-N/UDT payloads into
  pre-compressed `BYTEA` (`STORAGE EXTERNAL`) columns, offloading decompression to the client
  via `clientResiduals`. -/
  compressBlobs : Bool := false
  /-- Opt-in label-ordered inverted covering index (`PRIMARY KEY (keyCol, ordCol, pk) INCLUDE (...)`),
  `integer[]` array narrowing, and wide non-filter `text` column splitting for `ORDER BY ... LIMIT K`
  queries over array-membership predicates (e.g. BSBM Q1/Q3/Q4). -/
  invertOrderIndex : Bool := false
  /-- Cost-model fanout budget for promoting 1-key `invertOrderIndex` to a 2-key composite
  covering Index-Only table `(key1, key2, ordCol, pk) INCLUDE (...)` (`0` = disabled; e.g. `100`
  enables composite `(producttype, productfeature, label, nr)` when `fanout1 * fanout2 <= 100`). -/
  maxCompositeInvertFanout : Nat := 0
  exactTemporalJoins : Bool := false
  requireBenefit : Bool := false
  minAggregateRows : Nat := 0
  minAggReductionRatio : Nat := 0
  maxJsonbFanout : Nat := 200
  deriving Repr, DecidableEq

/-- Per-query `SplitConfig` derived from a `MultiSplitConfig`. -/
def MultiSplitConfig.toSplit (cfg : MultiSplitConfig) (sinkTable : String)
    (queryName : Option String := none) : SplitConfig := {
  sinkTable := sinkTable
  tumbleWindowMs := cfg.tumbleWindowMs
  windowSpec := cfg.windowSpec
  allowUpsertAgg := cfg.allowUpsertAgg
  allowStreamToStreamJoin := cfg.allowStreamToStreamJoin
  pruneColumns := false
  allowMutableDrive := cfg.allowMutableDrive
  exactCurrentState := cfg.exactCurrentState
  pushTopN := cfg.pushTopN
  skipSingleTableProject := cfg.skipSingleTableProject
  maxStreamJoinDepth := cfg.maxStreamJoinDepth
  maxRegularJoinStateRows := cfg.maxRegularJoinStateRows
  exactTemporalJoins := cfg.exactTemporalJoins
  requireBenefit := cfg.requireBenefit
  minAggregateRows := cfg.minAggregateRows
  minAggReductionRatio := cfg.minAggReductionRatio
  maxJsonbFanout := cfg.maxJsonbFanout
  rollupDependentEntities := cfg.rollupDependentEntities
  wireRollup := cfg.wireRollup
  queryName := queryName
}

/-- True if `q` references table `tbl` anywhere in its `FROM` tree. -/
private partial def selectReferencesTable (tbl : String) : Sql.Select → Bool
  | .unionAll _ a b => selectReferencesTable tbl a || selectReferencesTable tbl b
  | .mk _ _ froms _ _ _ _ _ =>
    froms.any fun fr => match fr with
      | .item (.table t) => t == tbl
      | .item (.derived sub) => selectReferencesTable tbl sub
      | .leftJoin is _ => is.any fun i => match i with
        | .table t => t == tbl
        | .derived sub => selectReferencesTable tbl sub
        | _ => false
      | _ => false

/-- Replace table name `oldTbl` with `newTbl` and optionally rename level-0 pos-0 columns
and prepend extra `WHERE` predicates in a residual PostgreSQL `Sql.Select`. -/
partial def rewriteResidualSelect (oldTbl newTbl : String)
    (colRenames : List (String × String) := [])
    (extraWhere : List Sql.Expr := []) : Sql.Select → Sql.Select
  | .unionAll ns a b =>
    .unionAll ns
      (rewriteResidualSelect oldTbl newTbl colRenames extraWhere a)
      (rewriteResidualSelect oldTbl newTbl colRenames extraWhere b)
  | .mk d items froms filter grp ord off lim =>
    let hasDirectOld := froms.any fun f => match f with
      | .item (.table t) => t == oldTbl
      | _ => false
    if !hasDirectOld then
      let rewriteDerived (sub : Sql.Select) : Sql.Select :=
        if selectReferencesTable oldTbl sub then
          rewriteResidualSelect oldTbl newTbl colRenames extraWhere sub
        else sub
      let froms' := froms.map fun f => match f with
        | .item (.derived sub) => .item (.derived (rewriteDerived sub))
        | .leftJoin [.derived sub] onExpr => .leftJoin [.derived (rewriteDerived sub)] onExpr
        | other => other
      .mk d items froms' filter grp ord off lim
    else
      let renameCol (p : Nat) (c : String) : Sql.Expr :=
        if p == 0 then
          match colRenames.find? (·.1 == c) with
          | some (_, c') => .col 0 0 c'
          | none => .col 0 0 c
        else .col 0 p c
      let froms' := froms.map fun f =>
        match f with
        | .item (.table t) =>
          if t == oldTbl then .item (.table newTbl) else .item (.table t)
        | other => rewriteFrom renameCol other
      let items' := items.map fun (e, n) => (rewriteLevel0Expr renameCol e, n)
      let filter' := extraWhere ++ filter.map (rewriteLevel0Expr renameCol)
      let grp' := grp.map fun ks => ks.map (rewriteLevel0Expr renameCol)
      .mk d items' froms' filter' grp' ord off lim

/-- Merge two lists of `Column`s by name, preserving order and avoiding duplicates. -/
private def mergeSinkCols (a b : List Column) : List Column :=
  b.foldl (fun acc c => if acc.any (·.name == c.name) then acc else acc ++ [c]) a

/-- Merge two lists of `FlinkPlan.project` items by output column name. -/
private def mergeProjItems (a b : List (Sql.Expr × String)) : List (Sql.Expr × String) :=
  b.foldl (fun acc it => if acc.any (·.2 == it.2) then acc else acc ++ [it]) a

/-- Extract `(preds, base)` from a stack of `FlinkPlan.filter`s above `base`. -/
private def peelFilters : FlinkPlan → List Sql.Expr × FlinkPlan
  | .filter p inner =>
    let (ps, base) := peelFilters inner
    (ps ++ [p], base)
  | other => ([], other)

/-- Combine a list of conjuncts into a single `Sql.Expr` (or `none` if empty). -/
private def conjoinExprs : List Sql.Expr → Option Sql.Expr
  | [] => none
  | [e] => some e
  | e :: es =>
    match conjoinExprs es with
    | none => some e
    | some rest => some (.and e rest)

/-- Wrap `base` with a single `FlinkPlan.filter` if `pred? = some p`. -/
private def wrapFilter (base : FlinkPlan) : Option Sql.Expr → FlinkPlan
  | none => base
  | some p => .filter p base

/-- Strip a `__t<digits>_` prefix from a materialized join column name to look up its base type. -/
private def stripMatPrefix (col : String) : String :=
  if col.startsWith "__t" then
    let rest := col.drop 3
    let afterDigits := rest.dropWhile Char.isDigit
    if afterDigits.startsWith "_" then afterDigits.drop 1 else col
  else col

/-- Ensure all level-0 pos-0 columns referenced in `e` are present in a `project`
item list and sink column list. -/
private def ensureCarriedCols (m : Mapping) (e : Sql.Expr)
    (proj : List (Sql.Expr × String)) (cols : List Column) :
    List (Sql.Expr × String) × List Column :=
  let needed := (collectLevel0Cols e).filterMap fun (p, c) => if p == 0 then some c else none
  needed.foldl (fun (pAcc, cAcc) col =>
    if pAcc.any (·.2 == col) then (pAcc, cAcc)
    else
      let baseCol := stripMatPrefix col
      let ty := (m.tables.findSome? fun t => t.columns.find? (·.name == baseCol)).map (·.type) |>.getD .text
      (pAcc ++ [(.col 0 0 col, col)], cAcc ++ [{ name := col, type := ty, nullable := true }]))
    (proj, cols)

/-- An accumulator entry representing a coalesced sink during multi-query optimization.
`queryIdxs` records which input queries read from this sink (along with their residual `Select`s). -/
private structure CoalescedSink where
  plan : FlinkPlan
  sink : SinkSpec
  /-- Optional filter predicates already peeled when this sink is a `project` over a `filter`-stack. -/
  hasDisjunctiveMerge : Bool := false

/-- Simplify `p1 OR p2` using integer range subsumption and syntactic equality.
Returns `(mergedPred, needP1Residual, needP2Residual)`:
when `p1` subsumes `p2` (e.g. `amount > 35 OR amount >= 60 → amount > 35`),
`needP1Residual = false` so Query 1 drops its redundant residual `WHERE`! -/
def simplifyOr (p1 p2 : Sql.Expr) : Sql.Expr × Bool × Bool :=
  if sqlExprBeq p1 p2 then (p1, false, false)
  else
    match p1, p2 with
    | .cmp .gt e1 (.lit (.int a)), .cmp .gt e2 (.lit (.int b)) =>
      if sqlExprBeq e1 e2 then
        if a ≤ b then (p1, false, true) else (p2, true, false)
      else (.or p1 p2, true, true)
    | .cmp .gt e1 (.lit (.int a)), .cmp .ge e2 (.lit (.int b)) =>
      if sqlExprBeq e1 e2 then
        if a < b then (p1, false, true) else (p2, true, false)
      else (.or p1 p2, true, true)
    | .cmp .ge e1 (.lit (.int a)), .cmp .gt e2 (.lit (.int b)) =>
      if sqlExprBeq e1 e2 then
        if a ≤ b then (p1, false, true) else (p2, true, false)
      else (.or p1 p2, true, true)
    | .cmp .ge e1 (.lit (.int a)), .cmp .ge e2 (.lit (.int b)) =>
      if sqlExprBeq e1 e2 then
        if a ≤ b then (p1, false, true) else (p2, true, false)
      else (.or p1 p2, true, true)
    | .cmp .lt e1 (.lit (.int a)), .cmp .lt e2 (.lit (.int b)) =>
      if sqlExprBeq e1 e2 then
        if b ≤ a then (p1, false, true) else (p2, true, false)
      else (.or p1 p2, true, true)
    | .cmp .le e1 (.lit (.int a)), .cmp .le e2 (.lit (.int b)) =>
      if sqlExprBeq e1 e2 then
        if b ≤ a then (p1, false, true) else (p2, true, false)
      else (.or p1 p2, true, true)
    | _, _ => (.or p1 p2, true, true)

/-- Check if every group-key expression in `sub` appears in `sup`. -/
private def groupKeysSubset (sub sup : List (Sql.Expr × String)) : Bool :=
  sub.all fun (e, _) => sup.any fun (e', _) => sqlExprBeq e e'

/-- Selectivity guard for disjunctive filter coalescing (`P1 OR P2`):
refuses to merge a highly selective slice (e.g. 0.1%) with a broad slice (e.g. 90%),
which would force the selective query to scan a 900x larger materialized table. -/
private def disjunctiveCoalesceOk (stats : Statistics) (basePlan : FlinkPlan)
    (p1 p2 : Sql.Expr) : Bool :=
  if stats.tables.isEmpty then true
  else
    match basePlan with
    | .scan t =>
      let s1 := stats.filterSelectivity t [p1]
      let s2 := stats.filterSelectivity t [p2]
      let sUnion := s1 + s2 - s1 * s2
      let sMin := min s1 s2
      sMin <= 0.0 || sUnion / sMin <= 10.0
    | _ => true

/-- Try to merge a candidate `(candPlan, candSink, candPg)` into an existing `CoalescedSink`
at index `idx`, returning the updated `CoalescedSink`, updated `candPg`, and optional
extra `WHERE` predicate to push into earlier queries that already point at `existing`. -/
private def tryCoalesceSink (cfg : MultiSplitConfig) (m : Mapping) (stats : Statistics)
    (existing : CoalescedSink) (candPlan : FlinkPlan) (candSink : SinkSpec) (candPg : Sql.Select) :
    Option (CoalescedSink × Sql.Select × List Sql.Expr) :=
  match existing.plan, candPlan with
  -- Case 1: Both are `project` over upstream plans!
  | .project proj1 in1, .project proj2 in2 =>
    -- Case 1a: Identical upstream plan → Column-Union Sink Merging!
    if flinkPlanBeq in1 in2 then
      let mergedProj := mergeProjItems proj1 proj2
      let mergedCols := mergeSinkCols existing.sink.columns candSink.columns
      let mergedSink := { existing.sink with columns := mergedCols }
      let candPg' := rewriteResidualSelect candSink.tableName existing.sink.tableName [] [] candPg
      some ({ existing with plan := .project mergedProj in1, sink := mergedSink }, candPg', [])
    else if cfg.mergeDisjunctiveFilters then
      -- Case 1b: Disjunctive Filter Merging (`filter P1 base` + `filter P2 base` → `filter (P1 OR P2) base`)!
      let (ps1, base1) := peelFilters in1
      let (ps2, base2) := peelFilters in2
      if flinkPlanBeq base1 base2 then
        match conjoinExprs ps1, conjoinExprs ps2 with
        | some p1, some p2 =>
          if !disjunctiveCoalesceOk stats base1 p1 p2 then none else
          let (combinedPred, need1, need2) := simplifyOr p1 p2
          let mergedProj0 := mergeProjItems proj1 proj2
          let mergedCols0 := mergeSinkCols existing.sink.columns candSink.columns
          let (mergedProj1, mergedCols1) :=
            if need1 then ensureCarriedCols m p1 mergedProj0 mergedCols0 else (mergedProj0, mergedCols0)
          let (mergedProj2, mergedCols2) :=
            if need2 then ensureCarriedCols m p2 mergedProj1 mergedCols1 else (mergedProj1, mergedCols1)
          let mergedSink := { existing.sink with columns := mergedCols2 }
          let mergedPlan := FlinkPlan.project mergedProj2 (.filter combinedPred base1)
          let candExtra := if need2 then [p2] else []
          let candPg' := rewriteResidualSelect candSink.tableName existing.sink.tableName [] candExtra candPg
          let extraForExisting := if need1 && !existing.hasDisjunctiveMerge then [p1] else []
          some ({ plan := mergedPlan, sink := mergedSink, hasDisjunctiveMerge := existing.hasDisjunctiveMerge || need1 },
                candPg', extraForExisting)
        | none, some p2 =>
          -- `existing` is unfiltered `base1`, `cand` is `filter p2 base1` → reuse unfiltered sink + Postgres `WHERE p2`!
          let mergedProj0 := mergeProjItems proj1 proj2
          let mergedCols0 := mergeSinkCols existing.sink.columns candSink.columns
          let (mergedProj1, mergedCols1) := ensureCarriedCols m p2 mergedProj0 mergedCols0
          let mergedSink := { existing.sink with columns := mergedCols1 }
          let candPg' := rewriteResidualSelect candSink.tableName existing.sink.tableName [] [p2] candPg
          some ({ existing with plan := .project mergedProj1 base1, sink := mergedSink }, candPg', [])
        | _, _ => none
      else
        -- Case 1c: Both are `temporalJoin` over filtered probes of the SAME base stream!
        -- Merge `temporalJoin (filter P1 base) dim` + `temporalJoin (filter P2 base) dim`
        -- into `temporalJoin (filter (P1 OR P2) base) dim` + per-query residual Postgres WHERE!
        match in1, in2 with
        | .temporalJoin l1 p1 b1 rt1 pk1 bk1 ex1 po1 bo1,
          .temporalJoin l2 p2 b2 rt2 pk2 bk2 ex2 po2 bo2 =>
          if l1 == l2 && b1 == b2 && rt1 == rt2 && bk1 == bk2 &&
             po1 == po2 && bo1 == bo2 && sqlExprListBeq pk1 pk2 && sqlExprListBeq ex1 ex2 then
            let (ps1, tBase1) := peelFilters p1
            let (ps2, tBase2) := peelFilters p2
            if flinkPlanBeq tBase1 tBase2 then
              match conjoinExprs ps1, conjoinExprs ps2 with
              | some pred1, some pred2 =>
                if !disjunctiveCoalesceOk stats tBase1 pred1 pred2 then none else
                let (combinedPred, need1, need2) := simplifyOr pred1 pred2
                let mergedJoin := FlinkPlan.temporalJoin l1 (.filter combinedPred tBase1) b1 rt1 pk1 bk1 ex1 po1 bo1
                let mergedProj0 := mergeProjItems proj1 proj2
                let mergedCols0 := mergeSinkCols existing.sink.columns candSink.columns
                let (mergedProj1, mergedCols1) :=
                  if need1 then ensureCarriedCols m pred1 mergedProj0 mergedCols0 else (mergedProj0, mergedCols0)
                let (mergedProj2, mergedCols2) :=
                  if need2 then ensureCarriedCols m pred2 mergedProj1 mergedCols1 else (mergedProj1, mergedCols1)
                let mergedSink := { existing.sink with columns := mergedCols2 }
                let candExtra := if need2 then [pred2] else []
                let candPg' := rewriteResidualSelect candSink.tableName existing.sink.tableName [] candExtra candPg
                let extraForExisting := if need1 && !existing.hasDisjunctiveMerge then [pred1] else []
                some ({ plan := .project mergedProj2 mergedJoin, sink := mergedSink, hasDisjunctiveMerge := existing.hasDisjunctiveMerge || need1 },
                      candPg', extraForExisting)
              | _, _ => none
            else none
          else none
        -- Case 1d: Both are `streamJoin` over filtered left probes of the SAME mutable stream!
        | .streamJoin l1 p1 r1 on1 lo1 ro1, .streamJoin l2 p2 r2 on2 lo2 ro2 =>
          if l1 == l2 && lo1 == lo2 && ro1 == ro2 && sqlExprListBeq on1 on2 && flinkPlanBeq r1 r2 then
            let (ps1, sBase1) := peelFilters p1
            let (ps2, sBase2) := peelFilters p2
            if flinkPlanBeq sBase1 sBase2 then
              match conjoinExprs ps1, conjoinExprs ps2 with
              | some pred1, some pred2 =>
                if !disjunctiveCoalesceOk stats sBase1 pred1 pred2 then none else
                let (combinedPred, need1, need2) := simplifyOr pred1 pred2
                let mergedJoin := FlinkPlan.streamJoin l1 (.filter combinedPred sBase1) r1 on1 lo1 ro1
                let mergedProj0 := mergeProjItems proj1 proj2
                let mergedCols0 := mergeSinkCols existing.sink.columns candSink.columns
                let (mergedProj1, mergedCols1) :=
                  if need1 then ensureCarriedCols m pred1 mergedProj0 mergedCols0 else (mergedProj0, mergedCols0)
                let (mergedProj2, mergedCols2) :=
                  if need2 then ensureCarriedCols m pred2 mergedProj1 mergedCols1 else (mergedProj1, mergedCols1)
                let mergedSink := { existing.sink with columns := mergedCols2 }
                let candExtra := if need2 then [pred2] else []
                let candPg' := rewriteResidualSelect candSink.tableName existing.sink.tableName [] candExtra candPg
                let extraForExisting := if need1 && !existing.hasDisjunctiveMerge then [pred1] else []
                some ({ plan := .project mergedProj2 mergedJoin, sink := mergedSink, hasDisjunctiveMerge := existing.hasDisjunctiveMerge || need1 },
                      candPg', extraForExisting)
              | _, _ => none
            else none
          else none
        | _, _ => none
    else none
  -- Case 2: Both are `tumbleAgg` on the SAME `(input, timeCol)`:
  --   Supports BOTH **Window-Size GCD Coalescing** (`Nat.gcd sz1 sz2`, e.g. 60s + 300s → 60s)
  --   AND **Group-Key Subsumption** (`gk1 ⊆ gk2` or `gk2 ⊆ gk1`, e.g. `(user_id)` + `(user_id, region)` → `(user_id, region)`)!
  | .tumbleAgg in1 rt1 sz1 gk1 ag1, .tumbleAgg in2 rt2 sz2 gk2 ag2 =>
    let gSz := Nat.gcd sz1 sz2
    let keysCompatible := groupKeysSubset gk2 gk1 || groupKeysSubset gk1 gk2
    if rt1 == rt2 && gSz > 0 && flinkPlanBeq in1 in2 && keysCompatible then
      -- Build the finer group-key list by keeping `gk1`'s names intact and appending any new keys from `gk2`.
      let (mergedGks, keyRenames, colsAfterKeys) :=
        gk2.foldl (fun (accGks, accRen, accCols) (e2, name2) =>
          match accGks.find? (fun (e1, _) => sqlExprBeq e1 e2) with
          | some (_, name1) =>
            let accRen' := if name1 == name2 then accRen else (name2, name1) :: accRen
            (accGks, accRen', accCols)
          | none =>
            let freshName :=
              if accGks.any (·.2 == name2) then s!"{name2}_k{accGks.length}" else name2
            let accRen' := if freshName == name2 then accRen else (name2, freshName) :: accRen
            let colSchema :=
              (candSink.columns.find? (·.name == name2)).map (fun c => { c with name := freshName })
              |>.getD { name := freshName, type := .text, nullable := true }
            (accGks ++ [(e2, freshName)], accRen', accCols ++ [colSchema]))
          (gk1, [], existing.sink.columns)
      -- Deduplicate identical PartialAggs; rename any colliding output names from `ag2`.
      let (mergedAggs, aggRenames, mergedCols) :=
        ag2.foldl (fun (accAggs, accRen, accCols) (pa, name2) =>
          match accAggs.find? (fun (pa1, _) => partialAggBeq pa1 pa) with
          | some (_, name1) =>
            let accRen' := if name1 == name2 then accRen else (name2, name1) :: accRen
            (accAggs, accRen', accCols)
          | none =>
            let freshName :=
              if accAggs.any (·.2 == name2) then s!"{name2}_m{accAggs.length}" else name2
            let accRen' := if freshName == name2 then accRen else (name2, freshName) :: accRen
            let colSchema :=
              (candSink.columns.find? (·.name == name2)).map (fun c => { c with name := freshName })
              |>.getD { name := freshName, type := .int64, nullable := true }
            (accAggs ++ [(pa, freshName)], accRen', accCols ++ [colSchema]))
          (ag1, keyRenames, colsAfterKeys)
      let mergedPlan := FlinkPlan.tumbleAgg in1 rt1 gSz mergedGks mergedAggs
      let mergedPk := ["window_start", "window_end"] ++ mergedGks.map (·.2)
      -- Order sink columns to match exact SELECT output order:
      -- [window_start, window_end, window_time] ++ mergedGks ++ mergedAggs (Flink INSERT matches by position!)
      let orderedNames := ["window_start", "window_end", "window_time"] ++
        mergedGks.map (·.2) ++ mergedAggs.map (·.2)
      let orderedCols := orderedNames.filterMap fun n => mergedCols.find? (·.name == n)
      let mergedSink := { existing.sink with columns := orderedCols, primaryKey := mergedPk }
      let candPg' := rewriteResidualSelect candSink.tableName existing.sink.tableName aggRenames [] candPg
      some ({ existing with plan := mergedPlan, sink := mergedSink }, candPg', [])
    else none
  -- Case 3: Both are `upsertAgg` on the SAME `input` and equivalent `groupKeys`:
  --   Merge their `PartialAgg` lists into one shared PK-upsert sink table!
  | .upsertAgg in1 gk1 ag1, .upsertAgg in2 gk2 ag2 =>
    let sameKeys := gk1.length == gk2.length && groupKeysSubset gk1 gk2 && groupKeysSubset gk2 gk1
    if flinkPlanBeq in1 in2 && sameKeys then
      let keyRenames : List (String × String) :=
        gk2.filterMap fun (e2, name2) =>
          match gk1.find? (fun (e1, _) => sqlExprBeq e1 e2) with
          | some (_, name1) => if name1 == name2 then none else some (name2, name1)
          | none => none
      let (mergedAggs, aggRenames, mergedCols) :=
        ag2.foldl (fun (accAggs, accRen, accCols) (pa, name2) =>
          match accAggs.find? (fun (pa1, _) => partialAggBeq pa1 pa) with
          | some (_, name1) =>
            let accRen' := if name1 == name2 then accRen else (name2, name1) :: accRen
            (accAggs, accRen', accCols)
          | none =>
            let freshName :=
              if accAggs.any (·.2 == name2) then s!"{name2}_m{accAggs.length}" else name2
            let accRen' := if freshName == name2 then accRen else (name2, freshName) :: accRen
            let colSchema :=
              (candSink.columns.find? (·.name == name2)).map (fun c => { c with name := freshName })
              |>.getD { name := freshName, type := .int64, nullable := true }
            (accAggs ++ [(pa, freshName)], accRen', accCols ++ [colSchema]))
          (ag1, keyRenames, existing.sink.columns)
      let mergedPlan := FlinkPlan.upsertAgg in1 gk1 mergedAggs
      let pkNames := if gk1.isEmpty then ["__pk"] else gk1.map (·.2)
      let orderedNames := pkNames ++ mergedAggs.map (·.2)
      let orderedCols := orderedNames.filterMap fun n => mergedCols.find? (·.name == n)
      let mergedSink := { existing.sink with columns := orderedCols, primaryKey := pkNames }
      let candPg' := rewriteResidualSelect candSink.tableName existing.sink.tableName aggRenames [] candPg
      some ({ existing with plan := mergedPlan, sink := mergedSink }, candPg', [])
    else none
  | _, _ => none

/-- Opt-in wire-format rollup for multi-branch `LEFT JOIN` over derived subqueries sharing the same
parameter equality (e.g., BSBM Q7 `product LEFT JOIN (review ⋈ person) LEFT JOIN (offer ⋈ vendor)`):
coalesces all branches into ONE 1-row-per-parent sink `(pk PK, parentCols..., __json_b1, __json_b2)`
so PostgreSQL serves 1 PK lookup returning 1 wire row (plus any dynamic filter parameter like `$2`),
and the client expands the `LEFT JOIN` Cartesian product in memory (`--expand-arrays`). -/
private def tryWireRollupMultiLeftJoin (cfg : MultiSplitConfig) (m : Mapping)
    (sinks : Array CoalescedSink) (q : Sql.Select) : Option (Array CoalescedSink × Sql.Select) :=
  if !cfg.wireRollup then none
  else match q with
  | .mk false _ [.item (.derived sub0), .leftJoin [.derived sub1] _, .leftJoin [.derived sub2] _] [] none [] 0 none =>
    let parentInfo? : Option (String × String × Sql.Expr × List (String × String)) := match sub0 with
      | .mk false pItems [.item (.table pTbl)] pFilters none [] 0 none =>
        match pFilters.flatMap splitConjuncts with
        | [.cmp .eq (.col 0 0 pkCol) pParam] | [.cmp .eq pParam (.col 0 0 pkCol)] =>
          if (tableStreamMeta m pTbl).primaryKey == [pkCol] then
            let pCols := pItems.filterMap fun (e, n) => match e with | Sql.Expr.col 0 0 c => some (c, n) | _ => none
            if pCols.length == pItems.length then some (pTbl, pkCol, pParam, pCols) else none
          else none
        | _ => none
      | _ => none
    let branchInfo? (sub : Sql.Select) (pParam : Sql.Expr) : Option (FlinkPlan × List Column × String × List (String × String) × String × Sql.Expr) := match sub with
      | .mk false cItems [.item (.table sTbl)] cFilters none [] 0 none =>
        match sinks.find? (fun (cs : CoalescedSink) => cs.sink.tableName == sTbl) with
        | none => none
        | some cs =>
          let flatF := cFilters.flatMap splitConjuncts
          let fkPred? := flatF.find? fun (e : Sql.Expr) => match e with
            | .cmp .eq (.col 0 0 _) rhs => sqlExprBeq rhs pParam
            | .cmp .eq lhs (.col 0 0 _) => sqlExprBeq lhs pParam
            | _ => false
          let fkCol? := fkPred?.bind fun (e : Sql.Expr) => match e with
            | .cmp .eq (.col 0 0 fk) _ => some fk
            | .cmp .eq _ (.col 0 0 fk) => some fk
            | _ => none
          match fkCol? with
          | none => none
          | some fkCol =>
            let extraF := flatF.filter fun e => match fkPred? with | some fp => !sqlExprBeq e fp | none => true
            let extraParam? : Option (String × Sql.Expr) :=
              match extraF with
              | [] => some ("", Sql.Expr.lit (.int 0))
              | [.cmp .gt (.col 0 0 fc) rhs] => some (fc, rhs)
              | _ => none
            match extraParam? with
            | none => none
            | some (filtCol, filtParam) =>
              let projCols := cItems.filterMap fun (e, n) => match e with | Sql.Expr.col 0 0 c => some (c, n) | _ => none
              if projCols.length == cItems.length then
                some (cs.plan, cs.sink.columns, fkCol, projCols, filtCol, filtParam)
              else none
      | _ => none
    match parentInfo? with
    | none => none
    | some (pTbl, pkCol, pParam, pCols) =>
      match branchInfo? sub1 pParam, branchInfo? sub2 pParam with
      | some (fp1, bCols1, fk1, cols1, fcol1, fparam1), some (fp2, bCols2, fk2, cols2, fcol2, fparam2) =>
        let newIdx := sinks.size
        let sinkName := s!"{cfg.sinkPrefix}{newIdx}"
        let udt1Name := s!"{sinkName}_b1_t"
        let udt2Name := s!"{sinkName}_b2_t"
        let lookupBranchTy (bCols : List Column) (c : String) : Ty :=
          match bCols.find? (·.name == c) with
          | some col => col.type
          | none => .text
        let buildAgg (fp : FlinkPlan) (bCols : List Column) (fk : String) (cols : List (String × String))
            (fcol : String) (uName : String) (colName : String) : FlinkPlan × List (String × Ty) :=
          let fields0 := cols.map fun (c, n) => (n, lookupBranchTy bCols c, Sql.Expr.col 0 0 c)
          let fields := if fcol.isEmpty || cols.any (·.1 == fcol) then fields0
                        else fields0 ++ [(fcol, lookupBranchTy bCols fcol, Sql.Expr.col 0 0 fcol)]
          let uFields := fields.map fun (n, ty, _) => (n, ty)
          (FlinkPlan.upsertAgg (FlinkPlan.filter (.isNotNull (.col 0 0 fk)) fp)
            [(.col 0 0 fk, fk)] [(.rowArrayAgg uName fields, colName)], uFields)
        let (agg1, uFields1) := buildAgg fp1 bCols1 fk1 cols1 fcol1 udt1Name "__udt_b1"
        let (agg2, uFields2) := buildAgg fp2 bCols2 fk2 cols2 fcol2 udt2Name "__udt_b2"
        let pKeepCols : List String := (pkCol :: pCols.map (·.1)).eraseDups
        let pScan := FlinkPlan.project (pKeepCols.map fun c => (Sql.Expr.col 0 0 c, c)) (.scan pTbl)
        let j1 := FlinkPlan.streamJoin true pScan agg1
          [.cmp .eq (.col 0 0 pkCol) (.col 0 1 fk1)]
          (pKeepCols.map fun c => (c, c))
          [("__udt_b1", "__udt_b1")]
        let j2 := FlinkPlan.streamJoin true j1 agg2
          [.cmp .eq (.col 0 0 pkCol) (.col 0 1 fk2)]
          ((pKeepCols ++ ["__udt_b1"]).map fun c => (c, c))
          [("__udt_b2", "__udt_b2")]
        let pColSpecs : List Column := pKeepCols.map fun c =>
          let (ty, nul) := lookupColSchema m pTbl c
          { name := c, type := ty, nullable := if c == pkCol then false else nul }
        let sinkCols : List Column := pColSpecs ++ [
          { name := "__udt_b1", type := .jsonb, nullable := true, sqlType := some s!"{udt1Name}[]" : Column },
          { name := "__udt_b2", type := .jsonb, nullable := true, sqlType := some s!"{udt2Name}[]" : Column }
        ]
        let sink : SinkSpec := {
          tableName := sinkName
          columns := sinkCols
          primaryKey := [pkCol]
          eventTimeCol := none
          changelog := .upsert [pkCol]
          udtTypes := [(udt1Name, uFields1), (udt2Name, uFields2)]
        }
        let paramItems : List (Sql.Expr × String) :=
          (if !fcol1.isEmpty then [(.fn "__pg_cast" [fparam1, .lit (.string "timestamp")], s!"__param_gt_{fcol1}")] else []) ++
          (if !fcol2.isEmpty then [(.fn "__pg_cast" [fparam2, .lit (.string "timestamp")], s!"__param_gt_{fcol2}")] else [])
        let outItems : List (Sql.Expr × String) :=
          (pCols.map fun (c, n) => (Sql.Expr.col 0 0 c, n)) ++
          [(Sql.Expr.col 0 0 "__udt_b1", "__udt_b1"), (Sql.Expr.col 0 0 "__udt_b2", "__udt_b2")] ++
          paramItems
        let pgSelect : Sql.Select :=
          .mk false outItems [.item (.table sinkName)] [.cmp .eq (.col 0 0 pkCol) pParam] none [] 0 none
        some (sinks.push { plan := j2, sink := sink }, pgSelect)
      | _, _ => none
  | _ => none

/-- Opt-in wire-format rollup for `matSink CROSS JOIN childTable WHERE childTable.fk = matSink.col AND matSink.pk = $1`
(e.g., BSBM Q9 `bsbm_mat_3 CROSS JOIN review WHERE review.person = bsbm_mat_3.__t1_nr AND bsbm_mat_3.nr = $1`):
rolls up `childTable` by `fk` into a compact `PRIMARY KEY (fk)` JSONB sink (`__json_items`),
returning 1 wire row instead of ~22 duplicated parent rows (expanded in Java via `--expand-arrays`). -/
private def tryWireRollupCrossJoinChild (cfg : MultiSplitConfig) (m : Mapping)
    (sinks : Array CoalescedSink) (q : Sql.Select) : Option (Array CoalescedSink × Sql.Select) :=
  if !cfg.wireRollup then none
  else match q with
  | .mk false items [.item (.table matTbl), .item (.table childTbl)] filters none [] 0 none =>
    let childSm := tableStreamMeta m childTbl
    if childSm.kind == .static || childSm.primaryKey.isEmpty then none
    else
      let flatF := filters.flatMap splitConjuncts
      let joinPred? := flatF.find? fun e => match e with
        | .cmp .eq (.col 0 1 _) (.col 0 0 _) | .cmp .eq (.col 0 0 _) (.col 0 1 _) => true
        | _ => false
      match joinPred? with
      | none => none
      | some jp =>
        let (fkCol, parentCol) := match jp with
          | .cmp .eq (.col 0 1 fk) (.col 0 0 pc) => (fk, pc)
          | .cmp .eq (.col 0 0 pc) (.col 0 1 fk) => (fk, pc)
          | _ => ("", "")
        let otherF := flatF.filter fun e => !sqlExprBeq e jp
        if fkCol.isEmpty || !otherF.all (fun e => (collectLevel0Cols e).all (·.1 == 0)) then none
        else
          let childItemCols := items.filterMap fun (e, n) =>
            match e with | .col 0 1 c => some (c, n) | _ => none
          let parentItems := items.filter fun (e, _) => (collectLevel0Cols e).all (·.1 == 0)
          if childItemCols.isEmpty || parentItems.isEmpty || childItemCols.length + parentItems.length != items.length then none
          else
            let newIdx := sinks.size
            let sinkName := s!"{cfg.sinkPrefix}{newIdx}"
            let udtName := s!"{sinkName}_item_t"
            let fields0 := childItemCols.map fun (c, n) =>
              let (cTy, _) := lookupColSchema m childTbl c
              (n, cTy, Sql.Expr.col 0 0 c)
            let uFields := fields0.map fun (n, ty, _) => (n, ty)
            let aggPlan : FlinkPlan :=
              .upsertAgg (.filter (.isNotNull (.col 0 0 fkCol)) (.scan childTbl))
                [(.col 0 0 fkCol, fkCol)] [(.rowArrayAgg udtName fields0, "__udt_items")]
            let (fkTy, _) := lookupColSchema m childTbl fkCol
            let sinkCols : List Column := [
              { name := fkCol, type := fkTy, nullable := false },
              { name := "__udt_items", type := .jsonb, nullable := true, sqlType := some s!"{udtName}[]" }
            ]
            let sink : SinkSpec := {
              tableName := sinkName
              columns := sinkCols
              primaryKey := [fkCol]
              eventTimeCol := none
              changelog := .upsert [fkCol]
              udtTypes := [(udtName, uFields)]
            }
            let pgSelect : Sql.Select :=
              .mk false (parentItems ++ [(.col 0 1 "__udt_items", "__udt_items")])
                [.item (.table matTbl), .item (.table sinkName)]
                ([.cmp .eq (.col 0 1 fkCol) (.col 0 0 parentCol)] ++ otherF)
                none [] 0 none
            some (sinks.push { plan := aggPlan, sink := sink }, pgSelect)
  | _ => none

private partial def registerQuery (cfg : MultiSplitConfig) (m : Mapping)
    (sinks : Array CoalescedSink) (pgs : Array (Option Nat × Sql.Select))
    (q : Sql.Select) (stats : Statistics := {}) : Array CoalescedSink × Array (Option Nat × Sql.Select) × Sql.Select :=
  match q with
  | .unionAll ns a b =>
    let (s1, p1, a') := registerQuery cfg m sinks pgs a stats
    let (s2, p2, b') := registerQuery cfg m s1 p1 b stats
    (s2, p2, .unionAll ns a' b')
  | _ =>
    let qCfg : SplitConfig := cfg.toSplit s!"{cfg.sinkPrefix}{sinks.size}"
    let sp := splitSelect qCfg m q stats
    match sp.flink with
    | none =>
      -- Recurse into uncorrelated derived FROM / LEFT JOIN subqueries (e.g. BSBM Q7)!
      -- Also handle `SELECT k, COUNT(*) FROM (A UNION ALL B) GROUP BY k` by pre-aggregating
      -- each UNION ALL branch independently (`stream.union-all-pre-agg`, proved by
      -- `unionAll_count_eq_sum_branch_counts`)!
      match sp.postgres with
      | .mk false [(.col 0 0 kCol, kAlias), (.countStar, cntAlias)]
            [.item (.derived (.unionAll uNames brA brB))] [] (some [.col 0 0 gkCol]) ord off lim =>
        if kCol == gkCol && uNames.contains kCol then
          let keyIdx := uNames.findIdx (· == kCol)
          let mkBranchAgg (br : Sql.Select) : Option Sql.Select :=
            match br with
            | .mk false bItems bFroms bFilter none [] 0 none =>
              match bItems[keyIdx]? with
              | some (kExpr, _) =>
                some (.mk false [(kExpr, kCol), (.countStar, "__b_cnt")] bFroms bFilter (some [kExpr]) [] 0 none)
              | none => none
            | _ => none
          match mkBranchAgg brA, mkBranchAgg brB with
          | some aggA, some aggB =>
            let (s1, p1, aggA') := registerQuery cfg m sinks pgs aggA stats
            let (s2, p2, aggB') := registerQuery cfg m s1 p1 aggB stats
            let u' := Sql.Select.unionAll [kCol, "__b_cnt"] aggA' aggB'
            let outerQ : Sql.Select :=
              .mk false [(.col 0 0 kCol, kAlias), (.agg .sum (.col 0 0 "__b_cnt"), cntAlias)]
                [.item (.derived u')] [] (some [.col 0 0 kCol]) ord off lim
            (s2, p2, outerQ)
          | _, _ => (sinks, pgs, sp.postgres)
        else (sinks, pgs, sp.postgres)
      | .mk d items froms filter grp ord off lim =>
        let (s', p', revFroms) := froms.foldl (fun (ss, pp, acc) fr =>
          match fr with
          | .item (.derived sub) =>
            let (ss', pp', sub') := registerQuery cfg m ss pp sub stats
            (ss', pp', .item (.derived sub') :: acc)
          | .leftJoin [.derived sub] onExpr =>
            let (ss', pp', sub') := registerQuery cfg m ss pp sub stats
            (ss', pp', .leftJoin [.derived sub'] onExpr :: acc)
          | other => (ss, pp, other :: acc)) (sinks, pgs, [])
        let baseQ := Sql.Select.mk d items revFroms.reverse filter grp ord off lim
        match tryWireRollupMultiLeftJoin cfg m s' baseQ with
        | some (s'', q'') => (s'', p', q'')
        | none => (s', p', baseQ)
      | other => (sinks, pgs, other)
    | some (fp, sink) =>
      let rec tryAll (idx : Nat) : Option (Nat × CoalescedSink × Sql.Select × List Sql.Expr) :=
        if h : idx < sinks.size then
          match (tryCoalesceSink cfg m stats sinks[idx] fp sink sp.postgres).filter
              (fun (updated, _, _) => updated.plan.withinRegularJoinBudget m cfg.maxRegularJoinStateRows) with
          | some (updated, pg', extraForExisting) => some (idx, updated, pg', extraForExisting)
          | none => tryAll (idx + 1)
        else none
      match tryAll 0 with
      | some (idx, updated, pg', extraForExisting) =>
        let sinks' := if h : idx < sinks.size then sinks.set idx updated else sinks
        let pgs' :=
          if extraForExisting.isEmpty then pgs
          else
            pgs.map fun (owner?, pq) =>
              if owner? == some idx || (owner?.isNone && selectReferencesTable updated.sink.tableName pq) then
                (owner?, rewriteResidualSelect updated.sink.tableName updated.sink.tableName [] extraForExisting pq)
              else (owner?, pq)
        match tryWireRollupCrossJoinChild cfg m sinks' pg' with
        | some (sinks'', pg'') => (sinks'', pgs', pg'')
        | none => (sinks', pgs', pg')
      | none =>
        let newIdx := sinks.size
        let newSinkName := s!"{cfg.sinkPrefix}{newIdx}"
        let renameStr (s : String) : String :=
          if s.startsWith sink.tableName then newSinkName ++ s.drop sink.tableName.length else s
        let renamedAgg : PartialAgg → PartialAgg
          | .rowArrayAgg tn fs ob => .rowArrayAgg (renameStr tn) fs ob
          | a => a
        let renamedFp : FlinkPlan := match fp with
          | .upsertAgg inp gks aggs => .upsertAgg inp gks (aggs.map fun (a, n) => (renamedAgg a, n))
          | other => other
        let renamedSink : SinkSpec := {
          sink with
          tableName := newSinkName
          columns := sink.columns.map fun c => { c with sqlType := c.sqlType.map renameStr }
          udtTypes := sink.udtTypes.map fun (uName, fs) => (renameStr uName, fs)
        }
        let pg' := rewriteResidualSelect sink.tableName newSinkName [] [] sp.postgres
        let sinks1 := sinks.push { plan := renamedFp, sink := renamedSink }
        match tryWireRollupCrossJoinChild cfg m sinks1 pg' with
        | some (sinks2, pg2) => (sinks2, pgs, pg2)
        | none => (sinks1, pgs, pg')

/-- Check whether a derived `LEFT JOIN` child is an independent grouped aggregate over a single
source table whose first output column is the single `GROUP BY` key `fk`. -/
private def matchGroupedChild (child : Sql.Select) : Option (String × String) :=
  match child with
  | .mk false ((.col 0 0 fk, keyName) :: restItems) [.item (.table _)] _ (some [.col 0 0 gk]) [] 0 none =>
    if fk == gk && !restItems.isEmpty then some (fk, keyName) else none
  | _ => none

/-- Shift all column scope levels in an expression by `delta` (`+1` or `-1`). -/
private partial def shiftExprLvl (delta : Int) : Sql.Expr → Sql.Expr
  | .col l p c =>
    let l' : Int := (l : Int) + delta
    .col (if l' < 0 then 0 else l'.toNat) p c
  | .lit v => .lit v
  | .cmp op a b => .cmp op (shiftExprLvl delta a) (shiftExprLvl delta b)
  | .arith op a b => .arith op (shiftExprLvl delta a) (shiftExprLvl delta b)
  | .and a b => .and (shiftExprLvl delta a) (shiftExprLvl delta b)
  | .or a b => .or (shiftExprLvl delta a) (shiftExprLvl delta b)
  | .not a => .not (shiftExprLvl delta a)
  | .isNull a => .isNull (shiftExprLvl delta a)
  | .isNotNull a => .isNotNull (shiftExprLvl delta a)
  | .abs a => .abs (shiftExprLvl delta a)
  | .size a => .size (shiftExprLvl delta a)
  | .strPred op a b => .strPred op (shiftExprLvl delta a) (shiftExprLvl delta b)
  | .caseWhen arms d =>
    .caseWhen (arms.map fun (c, v) => (shiftExprLvl delta c, shiftExprLvl delta v)) (shiftExprLvl delta d)
  | .fn n args => .fn n (args.map (shiftExprLvl delta))
  | .array xs => .array (xs.map (shiftExprLvl delta))
  | .countStar => .countStar
  | .agg fn a => .agg fn (shiftExprLvl delta a)
  | .exists q => .exists (shiftSelectLvl delta q)
  | .sub q => .sub (shiftSelectLvl delta q)
where
  shiftItemLvl (delta : Int) : Sql.Item → Sql.Item
    | .derived q => .derived q
    | .lateral q => .lateral (shiftSelectLvl delta q)
    | .unnest e => .unnest (shiftExprLvl delta e)
    | i => i
  shiftSelectLvl (delta : Int) : Sql.Select → Sql.Select
    | .unionAll ns a b => .unionAll ns (shiftSelectLvl delta a) (shiftSelectLvl delta b)
    | .mk d items froms filter grp ord off lim =>
      .mk d
        (items.map fun (e, n) => (shiftExprLvl delta e, n))
        (froms.map fun fr => match fr with
          | .item i => .item (shiftItemLvl delta i)
          | .leftJoin is on => .leftJoin (is.map (shiftItemLvl delta)) (shiftExprLvl delta on))
        (filter.map (shiftExprLvl delta))
        (grp.map fun ks => ks.map (shiftExprLvl delta))
        ord off lim

/-- Shift `(lvl=1, pos=0, c)` to `(lvl=0, pos=0, c)` inside a child expression. -/
private partial def shiftSubExprTo0 : Sql.Expr → Sql.Expr
  | .col 1 0 c => .col 0 0 c
  | .cmp op a b => .cmp op (shiftSubExprTo0 a) (shiftSubExprTo0 b)
  | .arith op a b => .arith op (shiftSubExprTo0 a) (shiftSubExprTo0 b)
  | .and a b => .and (shiftSubExprTo0 a) (shiftSubExprTo0 b)
  | .or a b => .or (shiftSubExprTo0 a) (shiftSubExprTo0 b)
  | .not a => .not (shiftSubExprTo0 a)
  | .isNull a => .isNull (shiftSubExprTo0 a)
  | .isNotNull a => .isNotNull (shiftSubExprTo0 a)
  | .caseWhen arms d =>
    .caseWhen (arms.map fun (c, v) => (shiftSubExprTo0 c, shiftSubExprTo0 v)) (shiftSubExprTo0 d)
  | .abs a => .abs (shiftSubExprTo0 a)
  | .strPred op a b => .strPred op (shiftSubExprTo0 a) (shiftSubExprTo0 b)
  | .fn n args => .fn n (args.map shiftSubExprTo0)
  | e => e

/-- Collect `(pos, col)` references at `lvl = 1` inside an expression. -/
private partial def collectLevel1Cols : Sql.Expr → List (Nat × String)
  | .col 1 p c => [(p, c)]
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    collectLevel1Cols a ++ collectLevel1Cols b
  | .not a | .isNull a | .isNotNull a | .abs a | .size a | .agg _ a => collectLevel1Cols a
  | .caseWhen arms d =>
    arms.flatMap (fun (c, v) => collectLevel1Cols c ++ collectLevel1Cols v) ++ collectLevel1Cols d
  | .fn _ args | .array args => args.flatMap collectLevel1Cols
  | _ => []

/-- Check whether an expression contains any aggregate node (`COUNT`, `SUM`, etc.). -/
private partial def exprHasAgg : Sql.Expr → Bool
  | .countStar | .agg _ _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => exprHasAgg a || exprHasAgg b
  | .not a | .isNull a | .isNotNull a | .abs a | .size a => exprHasAgg a
  | .caseWhen arms d => arms.any (fun (c, v) => exprHasAgg c || exprHasAgg v) || exprHasAgg d
  | .fn _ args | .array args => args.any exprHasAgg
  | _ => false

/-- Parse alternating `('k1', e1, 'k2', e2, ...)` arguments of `jsonb_build_object(...)`. -/
private def parseJsonbBuildObjectPairs : List Sql.Expr → Option (List (String × Sql.Expr))
  | [] => some []
  | .lit (.string k) :: e :: rest =>
    (parseJsonbBuildObjectPairs rest).map fun tail => (k, e) :: tail
  | _ => none

/-- Materialize a correlated scalar subquery
`(SELECT jsonb_agg(jsonb_build_object('k1', e1, ...)) FROM child WHERE child.fk = outer.col [AND ...])`
into a single-table Flink `upsertAgg` sink `(fk PK, __json_items TEXT)` using `JSON_ARRAYAGG(JSON_OBJECT(...))`
when `child` is a bounded-fanout `versionedTable` (never `appendStream`). -/
private def tryMaterializeJsonbAggSubquery (cfg : MultiSplitConfig) (m : Mapping)
    (stats : Statistics) (sinks : Array CoalescedSink) (innerQ : Sql.Select) : Option (Array CoalescedSink × Sql.Select) :=
  match innerQ with
  | .mk false [(itemExpr, outName)] [.item (.table childTbl)] childFilters (some []) [] 0 none =>
    let childSm := tableStreamMeta m childTbl
    if childSm.kind != .versionedTable || childSm.primaryKey.isEmpty then none else
    -- Strip optional outer CAST(... AS jsonb).
    let rawAgg := match itemExpr with
      | .fn "__pg_cast" [x, _] => x
      | x => x
    match rawAgg with
    | .fn "jsonb_agg" [.fn "jsonb_build_object" objArgs] =>
      match parseJsonbBuildObjectPairs objArgs with
      | some pairs =>
        if pairs.isEmpty then none else
        let flat := childFilters.flatMap splitConjuncts
        -- Find correlation `child.fk = outerExpr` (`lvl=1, pos=0` equated to a pure `lvl=0` expr).
        let corrOpt : Option (String × Sql.Expr × List Sql.Expr) :=
          match flat.findIdx? (fun e => match e with
            | .cmp .eq (.col 1 0 _) rhs => !(collectLevel0Cols rhs).isEmpty && (collectLevel1Cols rhs).isEmpty
            | .cmp .eq lhs (.col 1 0 _) => !(collectLevel0Cols lhs).isEmpty && (collectLevel1Cols lhs).isEmpty
            | _ => false) with
          | some idx =>
            match flat[idx]? with
            | some (.cmp .eq (.col 1 0 fk) rhs) => some (fk, rhs, flat.eraseIdx idx)
            | some (.cmp .eq lhs (.col 1 0 fk)) => some (fk, lhs, flat.eraseIdx idx)
            | _ => none
          | none => none
        match corrOpt with
        | none => none
        | some (fkCol, outerExpr, restPreds) =>
          let preds0 := restPreds.map shiftSubExprTo0
          let fields0 := pairs.map fun (k, e) => (k, shiftSubExprTo0 e)
          let allSafe :=
            restPreds.all (fun e => (collectLevel0Cols e).isEmpty) &&
            preds0.all (fun e => isFlinkSafeExpr e && exprOnlyUses (· == 0) e) &&
            pairs.all (fun (_, e) => (collectLevel0Cols e).isEmpty) &&
            fields0.all (fun (_, e) => isFlinkSafeExpr e && exprOnlyUses (· == 0) e)
          if !allSafe then none else
          -- Multiplicity guard: reject JSONB rollup when peak fan-out exceeds `maxJsonbFanout`.
          let fanoutOk : Bool :=
            if cfg.maxJsonbFanout == 0 then true
            else
              match stats.colMultiplicity? m childTbl fkCol with
              | some (_, peak) => peak <= cfg.maxJsonbFanout.toFloat
              | none => true
          if !fanoutOk then none else
          let baseScan : FlinkPlan := .scan childTbl
          let filteredScan : FlinkPlan := preds0.foldl (fun acc p => .filter p acc) baseScan
          let guardedScan : FlinkPlan := .filter (.isNotNull (.col 0 0 fkCol)) filteredScan
          let aggPlan : FlinkPlan := .upsertAgg guardedScan [(.col 0 0 fkCol, fkCol)] [(.jsonbObjAgg fields0, "__json_items")]
          let (fkTy, _) := lookupColSchema m childTbl fkCol
          let fkSqlTy := lookupColSqlType m childTbl fkCol
          let existingIdx? := sinks.findIdx? fun cs =>
            let (d1, n1) := (FlinkDag.insertPlan {} cs.plan)
            let (_, n2) := (FlinkDag.insertPlan d1 aggPlan)
            n1 == n2
          let (sinks', sinkName) :=
            match existingIdx?.bind (fun idx => sinks[idx]?) with
            | some cs => (sinks, cs.sink.tableName)
            | none =>
              let newIdx := sinks.size
              let name := s!"{cfg.sinkPrefix}{newIdx}"
              let sinkCols : List Column := [
                { name := fkCol, type := fkTy, nullable := false, sqlType := fkSqlTy },
                { name := "__json_items", type := .jsonb, nullable := true, sqlType := some "jsonb" }
              ]
              let sink : SinkSpec := {
                tableName := name
                columns := sinkCols
                primaryKey := [fkCol]
                eventTimeCol := none
                changelog := .upsert [fkCol]
              }
              (sinks.push { plan := aggPlan, sink := sink }, name)
          let newSub : Sql.Select :=
            .mk false
              [(.fn "__pg_cast" [.col 1 0 "__json_items", .lit (.string "jsonb")], outName)]
              [.item (.table sinkName)]
              [.cmp .eq (.col 1 0 fkCol) outerExpr]
              none [] 0 none
          some (sinks', newSub)
      | none => none
    | _ => none
  | _ => none

/-- Roll up a bounded-fanout 1:N dependent entity `parent LEFT JOIN child ON child.fk = parent.pk`
into a single-table Flink `upsertAgg` JSONB array sink `(fk PK, __json_items TEXT)` (eliminating
multi-table join state in Flink!), and unroll in PostgreSQL via
`LEFT JOIN LATERAL jsonb_array_elements(CAST(mat.__json_items AS jsonb)) AS t0_2(val) ON TRUE`.
Triggers when `cfg.rollupDependentEntities` is set OR when `Statistics` proves bounded 1:N
multiplicity (`avg <= 20`, `peak <= maxJsonbFanout`) on a mutable parent table. -/
private def tryRollupDependentEntity (cfg : MultiSplitConfig) (m : Mapping)
    (stats : Statistics) (sinks : Array CoalescedSink) (q : Sql.Select) : Option (Array CoalescedSink × Sql.Select) :=
  match q with
  | .mk distinct items [.item (.table parentTbl), .leftJoin [.table childTbl] onExpr] filters none orderBy offset limit =>
    let parentSm := tableStreamMeta m parentTbl
    let childSm := tableStreamMeta m childTbl
    if parentSm.kind == .static || childSm.kind != .versionedTable || childSm.primaryKey.isEmpty then none else
    if !filters.all (exprOnlyUses (· == 0)) then none else
    if items.any (fun (e, _) => exprHasAgg e) then none else
    let onConjs := splitConjuncts onExpr
    let fkOpt : Option (String × String × List Sql.Expr) :=
      match onConjs.findIdx? (fun e => match e with
        | .cmp .eq (.col 0 1 _) (.col 0 0 _) | .cmp .eq (.col 0 0 _) (.col 0 1 _) => true
        | _ => false) with
      | some idx =>
        match onConjs[idx]? with
        | some (.cmp .eq (.col 0 1 fk) (.col 0 0 pk)) | some (.cmp .eq (.col 0 0 pk) (.col 0 1 fk)) =>
          let rest := onConjs.eraseIdx idx
          if rest.all (fun e => isFlinkSafeExpr e && exprOnlyUses (· == 1) e) then some (fk, pk, rest) else none
        | _ => none
      | none => none
    match fkOpt with
    | none => none
    | some (fkCol, pkCol, childOnPreds) =>
      let usedChildCols : List String := ((items.flatMap fun (e, _) => collectLevel0Cols e).filterMap fun (p, c) =>
        if p == 1 then some c else none).eraseDups
      if usedChildCols.isEmpty then none else
      -- Auto-select when stats prove bounded 1:N multiplicity on a mutable parent,
      -- or when a `BatchAccessStats` hint explicitly requests `"rollup"`, or when `cfg.rollupDependentEntities` is set.
      let batchHintRollup : Bool :=
        match stats.batchHint? childTbl fkCol with
        | some bh => bh.rollupMode == "rollup"
        | none => false
      let autoEligible : Bool :=
        parentSm.kind == .versionedTable &&
        match stats.colMultiplicity? m childTbl fkCol with
        | some (avg, peak) =>
          avg > 0.0 && avg <= 20.0 &&
          (cfg.maxJsonbFanout == 0 || peak <= cfg.maxJsonbFanout.toFloat)
        | none => false
      if !cfg.rollupDependentEntities && !autoEligible && !batchHintRollup then none else
      -- Multiplicity guard: reject JSONB rollup when peak fan-out exceeds `maxJsonbFanout`.
      let fanoutOk : Bool :=
        if cfg.maxJsonbFanout == 0 then true
        else
          match stats.colMultiplicity? m childTbl fkCol with
          | some (_, peak) => peak <= cfg.maxJsonbFanout.toFloat
          | none => true
      if !fanoutOk then none else
      -- Require every referenced child column to have a clean scalar type for JSONB unroll.
      let childFieldSpecs? : Option (List (String × Option String)) :=
        usedChildCols.mapM fun c =>
          let (ty, _) := lookupColSchema m childTbl c
          let sqlTy := lookupColSqlType m childTbl c
          match sqlTy with
          | some st => some (c, if st == "text" || st == "varchar" then none else some st)
          | none =>
            match ty with
            | .text => some (c, none)
            | .int64 => some (c, some "bigint")
            | .double => some (c, some "double precision")
            | .boolean => some (c, some "boolean")
            | .timestamp => some (c, some "timestamptz")
            | _ => none
      match childFieldSpecs? with
      | none => none
      | some fieldSpecs =>
        let rewriteChildTo0 : Sql.Expr → Sql.Expr := rewriteLevel0Expr (fun _ c => .col 0 0 c)
        let preds0 := childOnPreds.map rewriteChildTo0
        let baseScan : FlinkPlan := .scan childTbl
        let filteredScan : FlinkPlan := preds0.foldl (fun acc p => .filter p acc) baseScan
        let guardedScan : FlinkPlan := .filter (.isNotNull (.col 0 0 fkCol)) filteredScan
        let fields0 := usedChildCols.map fun c => (c, .col 0 0 c)
        let aggPlan : FlinkPlan := .upsertAgg guardedScan [(.col 0 0 fkCol, fkCol)] [(.jsonbObjAgg fields0, "__json_items")]
        let (fkTy, _) := lookupColSchema m childTbl fkCol
        let fkSqlTy := lookupColSqlType m childTbl fkCol
        let existingIdx? := sinks.findIdx? fun cs =>
          let (d1, n1) := (FlinkDag.insertPlan {} cs.plan)
          let (_, n2) := (FlinkDag.insertPlan d1 aggPlan)
          n1 == n2
        let (sinks', sinkName) :=
          match existingIdx?.bind (fun idx => sinks[idx]?) with
          | some cs => (sinks, cs.sink.tableName)
          | none =>
            let newIdx := sinks.size
            let name := s!"{cfg.sinkPrefix}{newIdx}"
            let sinkCols : List Column := [
              { name := fkCol, type := fkTy, nullable := false, sqlType := fkSqlTy },
              { name := "__json_items", type := .jsonb, nullable := true, sqlType := some "jsonb" }
            ]
            let sink : SinkSpec := {
              tableName := name
              columns := sinkCols
              primaryKey := [fkCol]
              eventTimeCol := none
              changelog := .upsert [fkCol]
            }
            (sinks.push { plan := aggPlan, sink := sink }, name)
        -- Unroll in Postgres:
        --   pos 0: parentTbl
        --   pos 1: LEFT JOIN sinkName ON sinkName.fkCol = parentTbl.pkCol
        --   pos 2: LEFT JOIN LATERAL jsonb_array_elements(CAST(sinkName.__json_items AS jsonb)) AS t0_2(val) ON TRUE
        let rewriteItem := rewriteLevel0Expr fun p c =>
          if p == 1 then
            let rawText : Sql.Expr := .fn "__pg_jsonb_text" [.col 0 2 "val", .lit (.string c)]
            match fieldSpecs.find? (·.1 == c) with
            | some (_, some pgTy) => .fn "__pg_cast" [rawText, .lit (.string pgTy)]
            | _ => rawText
          else .col 0 p c
        let newItems := items.map fun (e, n) => (rewriteItem e, n)
        let newFroms : List Sql.From := [
          .item (.table parentTbl),
          .leftJoin [.table sinkName] (.cmp .eq (.col 0 1 fkCol) (.col 0 0 pkCol)),
          .leftJoin [.unnest (.fn "__pg_jsonb_elements" [.col 0 1 "__json_items"])] (.lit (.bool true))
        ]
        some (sinks', .mk distinct newItems newFroms filters none orderBy offset limit)
  | _ => none

/-- Recursively materialize uncorrelated scalar aggregate subqueries `(SELECT agg... FROM ...)`
and correlated single-table `jsonb_agg(jsonb_build_object(...))` child rollups embedded in expressions. -/
private partial def materializeScalarSubqueriesExpr (cfg : MultiSplitConfig) (m : Mapping)
    (stats : Statistics) (sinks : Array CoalescedSink) (e : Sql.Expr) : Array CoalescedSink × Sql.Expr :=
  match e with
  | .sub innerQ =>
    match tryMaterializeJsonbAggSubquery cfg m stats sinks innerQ with
    | some (sinks', newSub) => (sinks', .sub newSub)
    | none =>
    match innerQ with
    | .mk _ _ _ _ (some _) _ _ _ =>
      if (collectLevel0Select innerQ).isEmpty then
        let subCfg := { cfg with mergeDisjunctiveFilters := false }
        let shifted0 := shiftExprLvl.shiftSelectLvl (-1) innerQ
        let (sinks', _, res0) := registerQuery subCfg m sinks #[] shifted0 stats
        (sinks', .sub (shiftExprLvl.shiftSelectLvl 1 res0))
      else (sinks, e)
    | _ => (sinks, e)
  | .fn name args =>
    let (sinks', argsRev) := args.foldl (fun (ss, acc) a =>
      let (ss', a') := materializeScalarSubqueriesExpr cfg m stats ss a
      (ss', a' :: acc)) (sinks, [])
    (sinks', .fn name argsRev.reverse)
  | .arith op a b =>
    let (s1, a') := materializeScalarSubqueriesExpr cfg m stats sinks a
    let (s2, b') := materializeScalarSubqueriesExpr cfg m stats s1 b
    (s2, .arith op a' b')
  | .cmp op a b =>
    let (s1, a') := materializeScalarSubqueriesExpr cfg m stats sinks a
    let (s2, b') := materializeScalarSubqueriesExpr cfg m stats s1 b
    (s2, .cmp op a' b')
  | .and a b =>
    let (s1, a') := materializeScalarSubqueriesExpr cfg m stats sinks a
    let (s2, b') := materializeScalarSubqueriesExpr cfg m stats s1 b
    (s2, .and a' b')
  | .or a b =>
    let (s1, a') := materializeScalarSubqueriesExpr cfg m stats sinks a
    let (s2, b') := materializeScalarSubqueriesExpr cfg m stats s1 b
    (s2, .or a' b')
  | .not a =>
    let (s1, a') := materializeScalarSubqueriesExpr cfg m stats sinks a
    (s1, .not a')
  | .isNull a =>
    let (s1, a') := materializeScalarSubqueriesExpr cfg m stats sinks a
    (s1, .isNull a')
  | .isNotNull a =>
    let (s1, a') := materializeScalarSubqueriesExpr cfg m stats sinks a
    (s1, .isNotNull a')
  | .caseWhen arms els =>
    let (s1, armsRev) := arms.foldl (fun (ss, acc) (c, v) =>
      let (ss1, c') := materializeScalarSubqueriesExpr cfg m stats ss c
      let (ss2, v') := materializeScalarSubqueriesExpr cfg m stats ss1 v
      (ss2, (c', v') :: acc)) (sinks, [])
    let (s2, els') := materializeScalarSubqueriesExpr cfg m stats s1 els
    (s2, .caseWhen armsRev.reverse els')
  | .array xs =>
    let (s1, xsRev) := xs.foldl (fun (ss, acc) x =>
      let (ss', x') := materializeScalarSubqueriesExpr cfg m stats ss x
      (ss', x' :: acc)) (sinks, [])
    (s1, .array xsRev.reverse)
  | _ => (sinks, e)

/-- Check whether an expression inside a level-1 LATERAL subquery only references `(lvl=1, pos=0)`
and is Flink-safe. -/
private partial def isPureSubFlinkSafe : Sql.Expr → Bool
  | .col l p _ => l == 1 && p == 0
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    isPureSubFlinkSafe a && isPureSubFlinkSafe b
  | .not a | .isNull a | .isNotNull a | .abs a => isPureSubFlinkSafe a
  | .caseWhen arms d =>
    arms.all (fun (c, v) => isPureSubFlinkSafe c && isPureSubFlinkSafe v) && isPureSubFlinkSafe d
  | .fn n args =>
    !n.startsWith "__pg_" && n != "now" && n != "current_timestamp" && n != "current_date" &&
    args.all isPureSubFlinkSafe
  | _ => false

/-- Try to materialize a correlated Top-1 `LEFT JOIN LATERAL` over a single table:
`LEFT JOIN LATERAL (SELECT ... FROM child WHERE child.fk = outer.col [AND purePreds] ORDER BY ... LIMIT 1) ON TRUE`
into a bounded Flink `topN(partitionBy = [fk], limit = 1)` sink when `child` is append-only
(or has no hard deletes and immutable order-by columns, so Flink state is O(1) per key). -/
private def tryMaterializeLateralTop1 (cfg : MultiSplitConfig) (m : Mapping)
    (sinks : Array CoalescedSink) (pos : Nat) (latQ : Sql.Select) (onExpr : Sql.Expr) :
    Option (Array CoalescedSink × Sql.From) :=
  -- Require `ON TRUE` (or trivial constant true) so replacing LATERAL with LEFT JOIN ON fk = outer.col is exact.
  let onIsTrue := match onExpr with | .lit (.bool true) => true | _ => false
  if !onIsTrue then none else
  match latQ with
  | .mk false items [.item (.table cTable)] filters none orderBy 0 (some 1) =>
    if orderBy.isEmpty then none else
    let cSm := tableStreamMeta m cTable
    if cSm.kind == .static || cSm.primaryKey.isEmpty then none else
    let flat := filters.flatMap splitConjuncts
    let rec splitPreds (xs : List Sql.Expr) (corr : List (Nat × String × String)) (pureC : List Sql.Expr) :
        Option (List (Nat × String × String) × List Sql.Expr) :=
      match xs with
      | [] => some (corr.reverse, pureC.reverse)
      | x :: rest =>
        match x with
        | .cmp .eq (.col 0 p pc) (.col 1 0 cc) =>
          if p < pos then splitPreds rest ((p, pc, cc) :: corr) pureC else none
        | .cmp .eq (.col 1 0 cc) (.col 0 p pc) =>
          if p < pos then splitPreds rest ((p, pc, cc) :: corr) pureC else none
        | _ =>
          if isPureSubFlinkSafe x then splitPreds rest corr (shiftSubExprTo0 x :: pureC) else none
    match splitPreds flat [] [] with
    | none => none
    | some (corr, pureC) =>
      if corr.isEmpty then none else
      -- Order-by items must be simple child columns.
      let ordCols? : Option (List (String × GraphIR.SortDir)) :=
        orderBy.mapM fun (ord, dir, _) =>
          match items[ord]? with
          | some (.col 1 0 c, _) => some (c, dir)
          | _ => none
      -- Output items must be simple Flink-safe child expressions.
      let allItemsSafe := items.all fun (e, _) => isPureSubFlinkSafe e
      match ordCols? with
      | none => none
      | some ordCols =>
        if !allItemsSafe then none else
        -- Sound Flink semantics: only materialize Top-1 when O(1) state per partition key
        -- (append-only stream, or no hard deletes + immutable sort columns).
        let stateSafe :=
          cSm.kind == .appendStream ||
          (!cSm.hardDeletes && ordCols.all (fun (oc, _) => cSm.isImmutableCol oc))
        if cfg.requireBenefit && !stateSafe then none else
        let partCols := corr.foldl (fun acc (_, _, cc) => if acc.contains cc then acc else acc ++ [cc]) []
        let shiftedItems : List (Sql.Expr × String) := items.map fun (e, n) => (shiftSubExprTo0 e, n)
        -- Ensure partition keys and order-by columns are present in the projected schema.
        let existingNames := shiftedItems.map (·.2)
        let extraCols := (partCols ++ ordCols.map (·.1)).foldl
          (fun acc c => if existingNames.contains c || acc.contains c then acc else acc ++ [c]) []
        let projItems := shiftedItems ++ extraCols.map fun c => (.col 0 0 c, c)
        let filteredScan := pureC.foldl (fun acc p => .filter p acc) (.scan cTable)
        let nonNullPart := partCols.foldl (fun acc pc => .filter (.isNotNull (.col 0 0 pc)) acc) filteredScan
        let projPlan := FlinkPlan.project projItems nonNullPart
        -- Map order-by columns to their projected output names.
        let findOutName (srcCol : String) : String :=
          match shiftedItems.find? (fun (e, _) => match e with | .col 0 0 c => c == srcCol | _ => false) with
          | some (_, n) => n
          | none => srcCol
        let partOutCols := partCols.map findOutName
        let ordOutCols := ordCols.map fun (c, d) => (findOutName c, d)
        let topNPlan := FlinkPlan.topN projPlan partOutCols ordOutCols 1
        let sinkName := s!"{cfg.sinkPrefix}{sinks.size}"
        let sinkCols : List Column :=
          (projItems.map fun (e, n) =>
            let (ty, nul, sqlTy) :=
              match e with
              | .col 0 0 c =>
                let (t, nl) := lookupColSchema m cTable c
                (t, nl, lookupColSqlType m cTable c)
              | _ => (.text, true, none)
            { name := n, type := ty, nullable := if partOutCols.contains n then false else nul, sqlType := sqlTy }) ++
          [{ name := "__rn", type := .int64, nullable := false }]
        let pkCols := partOutCols ++ ["__rn"]
        let sink : SinkSpec := {
          tableName := sinkName
          columns := sinkCols
          primaryKey := pkCols
          eventTimeCol := none
          changelog := .upsert pkCols
        }
        if !sink.isValid then none else
        let newOn := corr.foldl (fun acc (p, pc, cc) =>
          let eq := Sql.Expr.cmp .eq (.col 0 p pc) (.col 0 pos (findOutName cc))
          match acc with | none => some eq | some prev => some (.and prev eq)) none
        match newOn with
        | none => none
        | some on' =>
          -- Reuse an identical existing sink if one already exists (via FlinkDag CSE)!
          let existing? := sinks.toList.find? fun cs =>
            let (d1, id1) := FlinkDag.insertPlan {} cs.plan
            let (_, id2) := d1.insertPlan topNPlan
            id1 == id2
          match existing? with
          | some cs =>
            some (sinks, .leftJoin [.table cs.sink.tableName] on')
          | none =>
            some (sinks.push { plan := topNPlan, sink := sink }, .leftJoin [.table sinkName] on')
  | _ => none

/-- Factor `SELECT <base cols>, <child aggs> FROM base LEFT JOIN child ON child.fk = base.pk GROUP BY base.pk`
into a reusable Flink `upsertAgg` on `child` + PG `LEFT JOIN mat ON mat.fk = base.pk` (zero Flink join state!). -/
private def tryFactorLeftJoinAgg (cfg : MultiSplitConfig) (m : Mapping) (stats : Statistics)
    (sinks : Array CoalescedSink) (q : Sql.Select) : Option (Array CoalescedSink × Sql.Select) :=
  match q with
  | .mk false items [.item (.table baseTbl), .leftJoin [.table childTbl] onExpr] filters (some [.col 0 0 pkCol]) orderBy offset limit =>
    let baseSm := tableStreamMeta m baseTbl
    let childSm := tableStreamMeta m childTbl
    if baseSm.primaryKey != [pkCol] || childSm.kind == .static || childSm.primaryKey.isEmpty then none else
    -- Require `onExpr` to contain `child.fk = base.pk` and only child/base equality.
    let onConjs := splitConjuncts onExpr
    let fkOpt : Option (String × List Sql.Expr) :=
      match onConjs.findIdx? (fun e => match e with
        | .cmp .eq (.col 0 1 _) (.col 0 0 p) => p == pkCol
        | .cmp .eq (.col 0 0 p) (.col 0 1 _) => p == pkCol
        | _ => false) with
      | some idx =>
        match onConjs[idx]? with
        | some (.cmp .eq (.col 0 1 fk) (.col 0 0 _)) | some (.cmp .eq (.col 0 0 _) (.col 0 1 fk)) =>
          let rest := onConjs.eraseIdx idx
          if rest.all (fun e => isFlinkSafeExpr e && exprOnlyUses (· == 1) e) then some (fk, rest) else none
        | _ => none
      | none => none
    -- Outer WHERE must only reference base table (pos 0).
    if !filters.all (exprOnlyUses (· == 0)) then none else
    match fkOpt with
    | none => none
    | some (fkCol, childOnPreds) =>
      -- Multiplicity gate: when stats show child.fk is ~1:1 (avg < 1.5, peak <= 2),
      -- an extra `upsertAgg` adds stateful overhead with negligible compression.
      let trivialOneToOne : Bool :=
        match stats.colMultiplicity? m childTbl fkCol with
        | some (avg, peak) => avg < 1.5 && peak <= 2.0
        | none => false
      if trivialOneToOne then none else
      -- Partition `items` into base-only expressions and child-only aggregates (`COUNT`/`SUM`).
      let rewriteChildTo0 : Sql.Expr → Sql.Expr := rewriteLevel0Expr (fun _ c => .col 0 0 c)
      let childPreds0 := childOnPreds.map rewriteChildTo0
      let (childAggItems, newOuterItems, ok, aggIdx) :=
        items.foldl (fun (cAggs, oItems, okAcc, idx) (e0, outName) =>
          if !okAcc then (cAggs, oItems, false, idx)
          else if !exprHasAgg e0 then
            if exprOnlyUses (· == 0) e0 then
              (cAggs, oItems ++ [(e0, outName)], true, idx)
            else
              (cAggs, oItems, false, idx)
          else
            let (e, castTy) :=
              match e0 with
              | .fn "__pg_cast" [inner, .lit (.string ty)] => (inner, some ty)
              | _ => (e0, none)
            match e with
            | .agg .count arg =>
              if isFlinkSafeExpr arg && exprOnlyUses (· == 1) arg then
                let aCol := s!"__a_{idx}"
                let ref : Sql.Expr := .col 0 1 aCol
                let coal : Sql.Expr := .caseWhen [(.isNotNull ref, ref)] (.lit (.int 0))
                let finalE := match castTy with | some ty => pgCast coal ty | none => coal
                (cAggs ++ [(.agg .count (rewriteChildTo0 arg), aCol)], oItems ++ [(finalE, outName)], true, idx + 1)
              else (cAggs, oItems, false, idx)
            | .agg .sum arg =>
              if isFlinkSafeExpr arg && exprOnlyUses (· == 1) arg then
                let aCol := s!"__a_{idx}"
                let ref : Sql.Expr := .col 0 1 aCol
                let finalE := match castTy with | some ty => pgCast ref ty | none => ref
                (cAggs ++ [(.agg .sum (rewriteChildTo0 arg), aCol)], oItems ++ [(finalE, outName)], true, idx + 1)
              else (cAggs, oItems, false, idx)
            | _ => (cAggs, oItems, false, idx))
          ([(.col 0 0 fkCol, "__fk")], [], true, 0)
      if !ok || aggIdx == 0 then none else
      let childAggQ : Sql.Select :=
        .mk false childAggItems [.item (.table childTbl)] childPreds0 (some [.col 0 0 fkCol]) [] 0 none
      let countCfg := { cfg with mergeDisjunctiveFilters := false }
      let (sinks', _, childAggQ') := registerQuery countCfg m sinks #[] childAggQ
      -- Only apply the rewrite if Flink actually materialized `childAggQ` (new or coalesced sink).
      let materialized :=
        match childAggQ' with
        | .mk _ _ [.item (.table t)] _ _ _ _ _ => t != childTbl
        | _ => false
      if !materialized then none else
      let newOn := Sql.Expr.cmp .eq (.col 0 1 "__fk") (.col 0 0 pkCol)
      let newQ : Sql.Select :=
        .mk false newOuterItems [.item (.table baseTbl), .leftJoin [.derived childAggQ'] newOn]
          filters none orderBy offset limit
      some (sinks', newQ)
  | _ => none

/-- Maintain reusable per-key counts/aggregates, scalar subqueries, PK-grouped LEFT JOIN aggregates,
and bounded Top-1 LATERAL subqueries in Flink while PostgreSQL serves the outer query. -/
private def materializeResidualCounts (cfg : MultiSplitConfig) (m : Mapping)
    (stats : Statistics) (sinks : Array CoalescedSink) (q : Sql.Select) : Array CoalescedSink × Sql.Select :=
  -- First try factoring `SELECT base.*, agg(child) FROM base LEFT JOIN child ... GROUP BY base.pk`,
  -- or rolling up a bounded-fanout dependent entity into JSONB + Postgres `jsonb_array_elements` unroll.
  match tryFactorLeftJoinAgg cfg m stats sinks q with
  | some res => res
  | none =>
  match tryRollupDependentEntity cfg m stats sinks q with
  | some res => res
  | none =>
  match q with
  | .mk distinct items froms filter group order offset limit =>
    -- 1. Materialize uncorrelated scalar aggregate subqueries inside `SELECT` items (e.g. `jsonb_build_object`).
    let (sinks1, itemsRev) := items.foldl (fun (ss, acc) (e, n) =>
      let (ss', e') := materializeScalarSubqueriesExpr cfg m stats ss e
      (ss', (e', n) :: acc)) (sinks, [])
    -- 2. Materialize independent grouped `LEFT JOIN (SELECT fk, agg... GROUP BY fk)` and Top-1 `LATERAL`.
    let (sinks2, froms', _) := froms.foldl (fun (acc, built, pos) fr =>
      let next := pos + fr.width
      match fr with
      | .item (.derived child) =>
        match child with
        | .mk false _ _ _ (some _) _ _ _ =>
          let innerCfg := { cfg with mergeDisjunctiveFilters := false }
          let (acc', pgs', child') := registerQuery innerCfg m acc #[] child stats
          if pgs'.any (fun (s, _) => s.isSome) then (acc', (.item (.derived child')) :: built, next)
          else (acc, fr :: built, next)
        | _ => (acc, fr :: built, next)
      | .leftJoin [.derived child] on =>
        match matchGroupedChild child with
        | some (_, keyName) =>
          -- The Flink sink key drops the NULL group. Equality guarantees it cannot match.
          let keyEq := (splitConjuncts on).any fun e => match e with
            | .cmp .eq (.col 0 a x) (.col 0 b y) =>
              (a == pos && x == keyName && b < pos) || (b == pos && y == keyName && a < pos)
            | _ => false
          if keyEq then
            let countCfg := { cfg with mergeDisjunctiveFilters := false }
            let (acc', _, child') := registerQuery countCfg m acc #[] child stats
            (acc', (.leftJoin [.derived child'] on) :: built, next)
          else (acc, fr :: built, next)
        | none => (acc, fr :: built, next)
      | .leftJoin [.lateral latQ] on =>
        match tryMaterializeLateralTop1 cfg m acc pos latQ on with
        | some (acc', newFr) => (acc', newFr :: built, next)
        | none => (acc, fr :: built, next)
      | _ => (acc, fr :: built, next)) (sinks1, [], 0)
    (sinks2, .mk distinct itemsRev.reverse froms'.reverse filter group order offset limit)
  | _ => (sinks, q)

/-- Coalesce sibling batch-rollup sinks that share a `BatchAccessStats.group` and `parentTable`
into one parent-anchored `LEFT JOIN` sink `(parentKey PK, field_1 TEXT, field_2 TEXT, ...)`.
Each sibling's residual PostgreSQL query is rewritten to read its JSONB field column from the
shared sink, keeping 1 row per parent with bounded 1:1 join state in Flink. -/
private def coalesceBatchGroupSinks (m : Mapping) (stats : Statistics)
    (sinks : Array CoalescedSink) (pgs : Array (Option Nat × Sql.Select))
    (queryNames : List String) : Array CoalescedSink × Array (Option Nat × Sql.Select) :=
  -- Find groups that have a parentTable declared in `stats.batches`.
  let groupMeta : List (String × String × String) :=
    (stats.batches.filterMap fun b =>
      match b.group, b.parentTable with
      | some g, some pt => some (g, pt, b.parentKey.getD "id")
      | _, _ => none).eraseDups
  if groupMeta.isEmpty then (sinks, pgs)
  else
    -- Map each sink index to the first matching `(groupName, keyCol, jsonCol)` if it is a
    -- 2-column `(keyCol PK, jsonCol TEXT)` `upsertAgg` rollup whose owning query matches a group hint.
    let sinkGroupTag (idx : Nat) (cs : CoalescedSink) : Option (String × String × String) :=
      match cs.plan, cs.sink.columns with
      | .upsertAgg _ [(_, keyCol)] [(.jsonbObjAgg _ _, jsonCol)], [_, _] =>
        -- Check whether any query owned by `idx` matches a `BatchAccessStats` with `group` & `parentTable`.
        let matchingHint? := (List.range pgs.size).findSome? fun qIdx =>
          match pgs[qIdx]? with
          | some (some ownerIdx, _) =>
            if ownerIdx != idx then none
            else
              let qName? := queryNames[qIdx]?
              stats.batches.find? fun b =>
                b.group.isSome && b.parentTable.isSome &&
                (b.field.getD "__json_items") == jsonCol &&
                (b.query.isNone || b.query == qName?)
          | _ => none
        matchingHint?.bind fun bh => bh.group.map fun g => (g, keyCol, jsonCol)
      | _, _ => none
    groupMeta.foldl (fun (curSinks, curPgs) (gName, pTbl, pKey) =>
      let members : List (Nat × CoalescedSink × String × String) :=
        (List.range curSinks.size).filterMap fun idx =>
          curSinks[idx]?.bind fun cs =>
            match sinkGroupTag idx cs with
            | some (g, kCol, jCol) => if g == gName then some (idx, cs, kCol, jCol) else none
            | none => none
      let distinctFields := (members.map (·.2.2.2)).eraseDups
      if members.length < 2 || distinctFields.length != members.length then
        (curSinks, curPgs)
      else
        match members with
        | [] => (curSinks, curPgs)
        | (anchorIdx, anchorCs, _, _) :: _ =>
        -- Anchor on `parentTable` (1 row per parentKey) and LEFT JOIN each sibling rollup (1:1 on key).
        let (pKeyTy, _) := lookupColSchema m pTbl pKey
        let pKeySqlTy := lookupColSqlType m pTbl pKey
        let basePlan : FlinkPlan := .project [(.col 0 0 pKey, pKey)] (.scan pTbl)
        let (mergedPlan, mergedCols) := members.foldl (fun (accPlan, accCols) (_, cs, kCol, jCol) =>
          let leftOut := accCols.map fun (c : Column) => (c.name, c.name)
          let rightOut := [(jCol, jCol)]
          let joined : FlinkPlan := .streamJoin true accPlan cs.plan
            [.cmp .eq (.col 0 0 pKey) (.col 0 1 kCol)] leftOut rightOut
          let newCol : Column := { name := jCol, type := .jsonb, nullable := true, sqlType := some "jsonb" }
          (joined, accCols ++ [newCol]))
          (basePlan, [{ name := pKey, type := pKeyTy, nullable := false, sqlType := pKeySqlTy }])
        let anchorName := anchorCs.sink.tableName
        let mergedSink : SinkSpec := {
          tableName := anchorName
          columns := mergedCols
          primaryKey := [pKey]
          eventTimeCol := none
          changelog := .upsert [pKey]
        }
        let memberIndices := members.map (·.1)
        let memberKeyMap : List (Nat × String) := members.map fun (i, _, kCol, _) => (i, kCol)
        -- Rewrite residual PG queries of all member sinks to point at `anchorName` (renaming `kCol -> pKey`).
        let updatedPgs := curPgs.map fun (owner?, pq) =>
          match owner? with
          | some oi =>
            if memberIndices.contains oi then
              let oldTbl := (curSinks[oi]?.map (fun (cs : CoalescedSink) => cs.sink.tableName)).getD anchorName
              let oldKey := ((memberKeyMap.find? (fun (p : Nat × String) => p.1 == oi)).map Prod.snd).getD pKey
              let renames := if oldKey == pKey then [] else [(oldKey, pKey)]
              (some anchorIdx, rewriteResidualSelect oldTbl anchorName renames [] pq)
            else (owner?, pq)
          | none => (none, pq)
        -- Replace anchor sink with mergedSink and drop absorbed sibling sinks (compact indices).
        let droppedIndices := memberIndices.filter (· != anchorIdx)
        let keptPairs : Array (Nat × CoalescedSink) :=
          (List.range curSinks.size).foldl (fun acc idx =>
            if droppedIndices.contains idx then acc
            else if idx == anchorIdx then acc.push (idx, { plan := mergedPlan, sink := mergedSink })
            else match curSinks[idx]? with
              | some cs => acc.push (idx, cs)
              | none => acc) #[]
        let oldToNew : List (Nat × Nat) :=
          (List.range keptPairs.size).filterMap fun newI =>
            keptPairs[newI]?.map fun (oldI, _) => (oldI, newI)
        let remappedPgs := updatedPgs.map fun (owner?, pq) =>
          (owner?.bind fun oi => (oldToNew.find? (fun (p : Nat × Nat) => p.1 == oi)).map Prod.snd, pq)
        (keptPairs.map (·.2), remappedPgs)
    ) (sinks, pgs)

/-- Compile multiple `Sql.Select` queries into **one unified, optimized `FlinkDag`**
plus their corresponding residual PostgreSQL queries (`MultiSplitPlan`). -/
def compileMultiQuery (cfg : MultiSplitConfig) (m : Mapping) (queries : List Sql.Select)
    (stats : Statistics := {}) (queryNames : List String := []) : MultiSplitPlan :=
  let initSinks : Array CoalescedSink := #[]
  let initPgs : Array (Option Nat × Sql.Select) := #[]
  let (finalSinks, finalPgs) :=
    (queries.zip (List.range queries.length)).foldl (fun (sinks, pgs) (q, qIdx) =>
      let qName? := queryNames[qIdx]?
      match q with
      | .unionAll ns a b =>
        let (s1, p1, a') := registerQuery cfg m sinks pgs a stats
        let (s2, p2, b') := registerQuery cfg m s1 p1 b stats
        (s2, p2.push (none, .unionAll ns a' b'))
      | _ =>
        let qCfg : SplitConfig := cfg.toSplit s!"{cfg.sinkPrefix}{sinks.size}" qName?
        let sp := splitSelect qCfg m q stats
        match sp.flink with
        | none =>
          -- Recurse into uncorrelated derived FROM / LEFT JOIN subqueries (e.g. BSBM Q7)
          -- and `SELECT k, COUNT(*) FROM (A UNION ALL B) GROUP BY k` pre-aggregation!
          match sp.postgres with
          | .mk false [(.col 0 0 kCol, kAlias), (.countStar, cntAlias)]
                [.item (.derived (.unionAll uNames brA brB))] [] (some [.col 0 0 gkCol]) ord off lim =>
            if kCol == gkCol && uNames.contains kCol then
              let keyIdx := uNames.findIdx (· == kCol)
              let mkBranchAgg (br : Sql.Select) : Option Sql.Select :=
                match br with
                | .mk false bItems bFroms bFilter none [] 0 none =>
                  match bItems[keyIdx]? with
                  | some (kExpr, _) =>
                    some (.mk false [(kExpr, kCol), (.countStar, "__b_cnt")] bFroms bFilter (some [kExpr]) [] 0 none)
                  | none => none
                | _ => none
              match mkBranchAgg brA, mkBranchAgg brB with
              | some aggA, some aggB =>
                let (s1, p1, aggA') := registerQuery cfg m sinks pgs aggA stats
                let (s2, p2, aggB') := registerQuery cfg m s1 p1 aggB stats
                let u' := Sql.Select.unionAll [kCol, "__b_cnt"] aggA' aggB'
                let outerQ : Sql.Select :=
                  .mk false [(.col 0 0 kCol, kAlias), (.agg .sum (.col 0 0 "__b_cnt"), cntAlias)]
                    [.item (.derived u')] [] (some [.col 0 0 kCol]) ord off lim
                (s2, p2.push (none, outerQ))
              | _, _ => (sinks, pgs.push (none, sp.postgres))
            else (sinks, pgs.push (none, sp.postgres))
          | .mk d items froms filter grp ord off lim =>
            let (s', p', revFroms) := froms.foldl (fun (ss, pp, acc) fr =>
              match fr with
              | .item (.derived sub) =>
                let (ss', pp', sub') := registerQuery cfg m ss pp sub stats
                (ss', pp', .item (.derived sub') :: acc)
              | .leftJoin [.derived sub] onExpr =>
                let (ss', pp', sub') := registerQuery cfg m ss pp sub stats
                (ss', pp', .leftJoin [.derived sub'] onExpr :: acc)
              | other => (ss, pp, other :: acc)) (sinks, pgs, [])
            let baseQ := Sql.Select.mk d items revFroms.reverse filter grp ord off lim
            match tryWireRollupMultiLeftJoin cfg m s' baseQ with
            | some (s'', q'') => (s'', p'.push (none, q''))
            | none => (s', p'.push (none, baseQ))
          | other => (sinks, pgs.push (none, other))
        | some (fp, sink) =>
          let rec tryAll (idx : Nat) : Option (Nat × CoalescedSink × Sql.Select × List Sql.Expr) :=
            if h : idx < sinks.size then
              match (tryCoalesceSink cfg m stats sinks[idx] fp sink sp.postgres).filter
                  (fun (updated, _, _) => updated.plan.withinRegularJoinBudget m cfg.maxRegularJoinStateRows) with
              | some (updated, pg', extraForExisting) => some (idx, updated, pg', extraForExisting)
              | none => tryAll (idx + 1)
            else none
          match tryAll 0 with
          | some (idx, updated, pg', extraForExisting) =>
            let sinks' := if h : idx < sinks.size then sinks.set idx updated else sinks
            let pgs' :=
              if extraForExisting.isEmpty then pgs
              else
                pgs.map fun (owner?, pq) =>
                  if owner? == some idx || (owner?.isNone && selectReferencesTable updated.sink.tableName pq) then
                    (owner?, rewriteResidualSelect updated.sink.tableName updated.sink.tableName [] extraForExisting pq)
                  else (owner?, pq)
            match tryWireRollupCrossJoinChild cfg m sinks' pg' with
            | some (sinks'', pg'') => (sinks'', pgs'.push (some idx, pg''))
            | none => (sinks', pgs'.push (some idx, pg'))
          | none =>
            let newIdx := sinks.size
            let newSinkName := s!"{cfg.sinkPrefix}{newIdx}"
            let renameStr (s : String) : String :=
              if s.startsWith sink.tableName then newSinkName ++ s.drop sink.tableName.length else s
            let renamedAgg : PartialAgg → PartialAgg
              | .rowArrayAgg tn fs ob => .rowArrayAgg (renameStr tn) fs ob
              | a => a
            let renamedFp : FlinkPlan := match fp with
              | .upsertAgg inp gks aggs => .upsertAgg inp gks (aggs.map fun (a, n) => (renamedAgg a, n))
              | other => other
            let renamedSink : SinkSpec := {
              sink with
              tableName := newSinkName
              columns := sink.columns.map fun c => { c with sqlType := c.sqlType.map renameStr }
              udtTypes := sink.udtTypes.map fun (uName, fs) => (renameStr uName, fs)
            }
            let pg' := rewriteResidualSelect sink.tableName newSinkName [] [] sp.postgres
            let sinks1 := sinks.push { plan := renamedFp, sink := renamedSink }
            match tryWireRollupCrossJoinChild cfg m sinks1 pg' with
            | some (sinks2, pg2) => (sinks2, pgs.push (some newIdx, pg2))
            | none => (sinks1, pgs.push (some newIdx, pg')))
      (initSinks, initPgs)
  let (finalSinks, finalPgs) :=
    if cfg.materializeResidualCounts then
      let (ss, qs) := finalPgs.foldl (fun (ss, qs) (owner?, q) =>
        let (ss', q') := materializeResidualCounts cfg m stats ss q
        (ss', (owner?, q') :: qs)) (finalSinks, [])
      (ss, qs.reverse.toArray)
    else (finalSinks, finalPgs)
  let (finalSinks, finalPgs) := coalesceBatchGroupSinks m stats finalSinks finalPgs queryNames
  let (finalSinks, finalPgs) :=
    if !cfg.compressBlobs then (finalSinks, finalPgs)
    else
      -- Opt-in pre-compressed `BYTEA` (`STORAGE EXTERNAL`) for read-only wide PK / Top-N / UDT sinks:
      let refCount (tbl : String) : Nat :=
        finalPgs.foldl (fun acc (_, pq) => if selectReferencesTable tbl pq then acc + 1 else acc) 0
      (List.range finalPgs.size).foldl (fun (ss, qs) qi =>
        match qs[qi]? with
        | none => (ss, qs)
        | some (owner?, pq) =>
          match pq with
          | .mk false items [.item (.table sTbl)] [filt] none ord 0 none =>
            if refCount sTbl != 1 then (ss, qs)
            else match ss.findIdx? (·.sink.tableName == sTbl) with
            | none => (ss, qs)
            | some sIdx =>
              match ss[sIdx]? with
              | none => (ss, qs)
              | some cs =>
              let textCnt := (cs.sink.columns.filter fun c => c.type == .text).length
              let isSimpleEq : Option String := match filt with
                | .cmp .eq (.col 0 0 c) _ | .cmp .eq _ (.col 0 0 c) => some c
                | _ => none
              match isSimpleEq with
              | none => (ss, qs)
              | some keyCol =>
                let isWidePk := cs.sink.primaryKey == [keyCol] && ord.isEmpty && textCnt >= 4
                let isWideTopN := cs.sink.primaryKey == [keyCol, "__rn"] && textCnt >= 2
                if isWidePk || isWideTopN then
                  let keySpec := (cs.sink.columns.find? (·.name == keyCol)).getD
                    { name := keyCol, type := .int64, nullable := false }
                  let packedFields : List (String × Ty) :=
                    items.filterMap fun (e, n) =>
                      if n == "__ord_rn" then none
                      else match e with
                        | .col 0 0 c =>
                          let ty := (cs.sink.columns.find? (·.name == c)).map (·.type) |>.getD .text
                          some (n, ty)
                        | _ => some (n, .text)
                  let newSink : SinkSpec := {
                    tableName := sTbl
                    columns := [
                      { keySpec with nullable := false },
                      { name := "__blob", type := .text, nullable := true, sqlType := some "bytea" }
                    ]
                    primaryKey := [keyCol]
                    eventTimeCol := none
                    changelog := .upsert [keyCol]
                    blobFields := packedFields
                  }
                  let newPg : Sql.Select :=
                    .mk false [(.col 0 0 "__blob", "__blob")] [.item (.table sTbl)] [filt] none [] 0 none
                  let ss' := if h : sIdx < ss.size then ss.set sIdx { cs with sink := newSink } else ss
                  let qs' := if h : qi < qs.size then qs.set qi (owner?, newPg) else qs
                  (ss', qs')
                else (ss, qs)
          | .mk false items [.item (.table matTbl), .item (.table sTbl)] filters none [] 0 none =>
            if refCount sTbl != 1 then (ss, qs)
            else match ss.findIdx? (·.sink.tableName == sTbl) with
            | none => (ss, qs)
            | some sIdx =>
              match ss[sIdx]? with
              | none => (ss, qs)
              | some cs =>
              if cs.sink.columns.any (·.name == "__udt_items") && items.any (·.2 == "__udt_items") then
                let fkCol := cs.sink.primaryKey.headD "id"
                let fkSpec := (cs.sink.columns.find? (·.name == fkCol)).getD
                  { name := fkCol, type := .int64, nullable := false }
                let packedFields : List (String × Ty) :=
                  match cs.sink.udtTypes.head? with
                  | some (_, fs) => fs
                  | none => []
                let newSink : SinkSpec := {
                  tableName := sTbl
                  columns := [
                    { fkSpec with nullable := false },
                    { name := "__blob", type := .text, nullable := true, sqlType := some "bytea" }
                  ]
                  primaryKey := [fkCol]
                  eventTimeCol := none
                  changelog := .upsert [fkCol]
                  blobFields := packedFields
                }
                let newItems := items.map fun (e, n) =>
                  if n == "__udt_items" then (.col 0 1 "__blob", "__blob") else (e, n)
                let newPg : Sql.Select :=
                  .mk false newItems [.item (.table matTbl), .item (.table sTbl)] filters none [] 0 none
                let ss' := if h : sIdx < ss.size then ss.set sIdx { cs with sink := newSink } else ss
                let qs' := if h : qi < qs.size then qs.set qi (owner?, newPg) else qs
                (ss', qs')
              else (ss, qs)
          | _ => (ss, qs)) (finalSinks, finalPgs)
  let (finalSinks, finalPgs) :=
    if !cfg.invertOrderIndex then (finalSinks, finalPgs)
    else
      -- Opt-in inverted order-preserving covering index + integer[] narrowing + wide-column split:
      let rec findArrayAggSource (arrCol : String) : FlinkPlan → Option (String × String × String)
        | .upsertAgg (.scan tbl) [(.col 0 0 fk, _)] [(.arrayAgg (.col 0 0 val), outC)] =>
          if outC == arrCol then some (tbl, fk, val) else none
        | .upsertAgg (.filter _ (.scan tbl)) [(.col 0 0 fk, _)] [(.arrayAgg (.col 0 0 val), outC)] =>
          if outC == arrCol then some (tbl, fk, val) else none
        | .streamJoin _ l r _ _ _ => findArrayAggSource arrCol l <|> findArrayAggSource arrCol r
        | .project _ inp | .filter _ inp => findArrayAggSource arrCol inp
        | _ => none
      let extractArrOverlap (e : Sql.Expr) : Option (String × Sql.Expr) :=
        match e with
        | .fn "__pg_arr_contains" [.col 0 0 c, arg, _] => some (c, arg)
        | _ => none
      let rec rewriteInt4Arr (int4Cols : List String) : Sql.Expr → Sql.Expr
        | .fn "__pg_arr_contains" [.col 0 0 c, arg, .lit (.string "bigint")] =>
          if int4Cols.contains c then
            .fn "__pg_arr_contains" [.col 0 0 c, arg, .lit (.string "integer")]
          else .fn "__pg_arr_contains" [.col 0 0 c, arg, .lit (.string "bigint")]
        | .cmp op a b => .cmp op (rewriteInt4Arr int4Cols a) (rewriteInt4Arr int4Cols b)
        | .and a b => .and (rewriteInt4Arr int4Cols a) (rewriteInt4Arr int4Cols b)
        | .or a b => .or (rewriteInt4Arr int4Cols a) (rewriteInt4Arr int4Cols b)
        | .not a => .not (rewriteInt4Arr int4Cols a)
        | .fn n args => .fn n (args.map (rewriteInt4Arr int4Cols))
        | other => other
      -- Group candidate `ORDER BY ordCol ASC LIMIT k` queries by `(sinkTable, arrKeyCol, ordCol)`
      let candidates : List (Nat × String × String × String) :=
        (List.range finalPgs.size).filterMap fun qi =>
          match finalPgs[qi]? with
          | some (_, Sql.Select.mk false items [.item (.table sTbl)] filters none [(ordIdx, .asc, _)] _ (some _)) =>
            let ordCol? := match items[ordIdx]? with
              | some (.col 0 0 c, _) => some c
              | _ => none
            let flatF := filters.flatMap splitConjuncts
            let allFilterCols := filters.flatMap collectLevel0Cols
            let overlaps := flatF.filterMap extractArrOverlap
            -- Pick the array-overlap column referenced EXACTLY ONCE across the entire WHERE clause
            -- (so Q1, Q3, and Q4 all unify onto the same `(producttype, label, nr)` covering index!).
            let uniqueKeyCol? := overlaps.findSome? fun (c, _) =>
              if (allFilterCols.filter (·.2 == c)).length == 1 && overlaps.length >= 2 then some c else none
            match ordCol?, uniqueKeyCol? with
            | some oc, some ak => some (qi, sTbl, ak, oc)
            | _, _ => none
          | _ => none
      let groups : List (String × String × String) :=
        candidates.foldl (fun acc (_, st, ak, oc) =>
          if acc.contains (st, ak, oc) then acc else acc ++ [(st, ak, oc)]) []
      groups.foldl (fun (ss, qs) (sTbl, arrKeyCol, ordCol) =>
        match ss.findIdx? (·.sink.tableName == sTbl) with
        | none => (ss, qs)
        | some sIdx =>
          match ss[sIdx]? with
          | none => (ss, qs)
          | some cs =>
            if cs.sink.primaryKey.length != 1 then (ss, qs)
            else
              let pkCol := cs.sink.primaryKey.head!
              match findArrayAggSource arrKeyCol cs.plan with
              | none => (ss, qs)
              | some (bridgeTbl, fkCol, valCol) =>
                let qIdxs := candidates.filterMap fun (qi, st, ak, oc) =>
                  if st == sTbl && ak == arrKeyCol && oc == ordCol then some qi else none
                -- Collect columns used in WHERE or ORDER BY across all queries in the group
                let filterCols : List String :=
                  (qIdxs.flatMap fun qi =>
                    match qs[qi]? with
                    | some (_, Sql.Select.mk _ _ _ fs _ _ _ _) =>
                      (fs.flatMap collectLevel0Cols).map (·.2)
                    | _ => []).eraseDups.filter (· != arrKeyCol)
                let coreColNames : List String := ([pkCol, ordCol] ++ filterCols).eraseDups
                let int4ArrCols : List String :=
                  coreColNames.filter fun c =>
                    (cs.sink.columns.find? (·.name == c)).any fun col => col.type == .list .int64
                -- Check whether a second top-level array-overlap column qualifies for a 2-key composite
                -- covering Index-Only table `(valCol, valCol2, ordCol, pkCol)` within `maxCompositeInvertFanout`.
                let secondKey? : Option (String × String × String × String) :=
                  if cfg.maxCompositeInvertFanout == 0 then none
                  else
                    int4ArrCols.findSome? fun c2 =>
                      let allHaveTopOverlap := qIdxs.all fun qi =>
                        match qs[qi]? with
                        | some (_, Sql.Select.mk _ _ _ fs _ _ _ _) =>
                          (fs.flatMap splitConjuncts).any fun f =>
                            match extractArrOverlap f with
                            | some (c, _) => c == c2
                            | none => false
                        | _ => false
                      if !allHaveTopOverlap then none
                      else match findArrayAggSource c2 cs.plan with
                      | none => none
                      | some (bt2, fk2, v2) =>
                        let f1 : Float := match stats.colMultiplicity? m bridgeTbl fkCol with
                          | some (avgM, _) => avgM
                          | none => 1.0
                        let f2 : Float := match stats.colMultiplicity? m bt2 fk2 with
                          | some (avgM, _) => avgM
                          | none => 1.0
                        if f1 * f2 <= cfg.maxCompositeInvertFanout.toFloat then
                          some (c2, bt2, fk2, v2)
                        else none
                let invIdx := ss.size
                let invTbl := s!"{cfg.sinkPrefix}{invIdx}"
                let (valTy, _) := lookupColSchema m bridgeTbl valCol
                let coreSpecs : List Column := coreColNames.filterMap fun c =>
                  (cs.sink.columns.find? (·.name == c)).map fun col =>
                    if int4ArrCols.contains c then { col with sqlType := some "integer[]" }
                    else if c == ordCol then { col with nullable := false }
                    else col
                let (invCols, invPk, invPlan) : List Column × List String × FlinkPlan :=
                  match secondKey? with
                  | some (_, bt2, fk2, v2) =>
                    let (v2Ty, _) := lookupColSchema m bt2 v2
                    let cols :=
                      { name := valCol, type := valTy, nullable := false, sqlType := some "integer" } ::
                      { name := v2, type := v2Ty, nullable := false, sqlType := some "integer" } :: coreSpecs
                    let j1 : FlinkPlan :=
                      .streamJoin false (.scan bridgeTbl) (.scan bt2)
                        [.cmp .eq (.col 0 0 fkCol) (.col 0 1 fk2)]
                        [(fkCol, fkCol), (valCol, valCol)]
                        [(v2, v2)]
                    let j2 : FlinkPlan :=
                      .streamJoin false j1 cs.plan
                        [.cmp .eq (.col 0 0 fkCol) (.col 0 1 pkCol)]
                        [(valCol, valCol), (v2, v2)]
                        (coreColNames.map fun c => (c, c))
                    (cols, [valCol, v2, ordCol, pkCol], j2)
                  | none =>
                    let cols :=
                      { name := valCol, type := valTy, nullable := false, sqlType := some "integer" } :: coreSpecs
                    let j : FlinkPlan :=
                      .streamJoin false (.scan bridgeTbl) cs.plan
                        [.cmp .eq (.col 0 0 fkCol) (.col 0 1 pkCol)]
                        [(valCol, valCol)]
                        (coreColNames.map fun c => (c, c))
                    (cols, [valCol, ordCol, pkCol], j)
                let incCols : List String := coreColNames.filter fun c => c != ordCol && c != pkCol
                let invSink : SinkSpec := {
                  tableName := invTbl
                  columns := invCols
                  primaryKey := invPk
                  eventTimeCol := none
                  changelog := .upsert invPk
                  coveringIndexes := [(s!"idx_{invTbl}_cover", invPk, incCols)]
                }
                let ss' := ss.push { plan := invPlan, sink := invSink }
                let qs' := qIdxs.foldl (fun qsAcc qi =>
                  match qsAcc[qi]? with
                  | some (owner?, Sql.Select.mk false items [.item (.table _)] filters none ord off lim) =>
                    let flatF := filters.flatMap splitConjuncts
                    let (newFiltersRev, _) := flatF.foldl (fun (acc, usedSecond) f =>
                      match extractArrOverlap f with
                      | some (c, arg) =>
                        if c == arrKeyCol then (Sql.Expr.cmp .eq (.col 0 0 valCol) arg :: acc, usedSecond)
                        else match secondKey?, usedSecond with
                        | some (c2, _, _, v2), false =>
                          if c == c2 then (Sql.Expr.cmp .eq (.col 0 0 v2) arg :: acc, true)
                          else (rewriteInt4Arr int4ArrCols f :: acc, usedSecond)
                        | _, _ => (rewriteInt4Arr int4ArrCols f :: acc, usedSecond)
                      | none => (rewriteInt4Arr int4ArrCols f :: acc, usedSecond)) ([], false)
                    let newFilters := newFiltersRev.reverse
                    let extraItems := items.filter fun (e, _) =>
                      match e with
                      | .col 0 0 c => !coreColNames.contains c
                      | _ => false
                    let newPg : Sql.Select :=
                      if extraItems.isEmpty then
                        .mk false items [.item (.table invTbl)] newFilters none ord off lim
                      else
                        -- Wide non-filter text column split: run narrow Index-Only Scan + LIMIT first,
                        -- then PK-join the 10 winning rows back to `sTbl`!
                        let innerItems : List (Sql.Expr × String) :=
                          items.filter fun (e, _) => match e with | .col 0 0 c => coreColNames.contains c | _ => true
                        let innerOrdIdx := (innerItems.findIdx? fun (e, _) => match e with | .col 0 0 c => c == ordCol | _ => false).getD 1
                        let innerQ : Sql.Select :=
                          .mk false innerItems [.item (.table invTbl)] newFilters none [(innerOrdIdx, .asc, .last)] off lim
                        let outerItems : List (Sql.Expr × String) :=
                          items.map fun (e, n) =>
                            match e with
                            | .col 0 0 c =>
                              if coreColNames.contains c then (.col 0 0 n, n) else (.col 0 1 c, n)
                            | _ => (e, n)
                        let pkOutName := (innerItems.find? fun (e, _) => match e with | .col 0 0 c => c == pkCol | _ => false).map (·.2) |>.getD pkCol
                        let ordOutName := (innerItems.find? fun (e, _) => match e with | .col 0 0 c => c == ordCol | _ => false).map (·.2) |>.getD ordCol
                        let outerOrdIdx := (outerItems.findIdx? fun (_, n) => n == ordOutName).getD 1
                        .mk false outerItems
                          [.item (.derived innerQ), .item (.table sTbl)]
                          [.cmp .eq (.col 0 1 pkCol) (.col 0 0 pkOutName)]
                          none [(outerOrdIdx, .asc, .last)] 0 none
                    if h : qi < qsAcc.size then qsAcc.set qi (owner?, newPg) else qsAcc
                  | _ => qsAcc) qs
                (ss', qs')) (finalSinks, finalPgs)
  let postgresQueries := finalPgs.toList.map (·.2)
  -- Step 3: Run projection pushdown (`pruneFlinkPlan`) + verified `FlinkPlanOpt` passes
  -- (ON-predicate pushdown, filter fusion, self-join edge-pred simplification, join input
  -- width pruning), then intern into `FlinkDag` with cross-sink `streamJoin` unification!
  let dag := finalSinks.foldl (fun (d : FlinkDag) (cs : CoalescedSink) =>
    let prunedPlan := pruneFlinkPlan m (cs.sink.columns.map (·.name)) cs.plan
    let optPlan := optimizeFlinkPlan m prunedPlan
    let (d1, nodeId) := d.insertPlan optPlan
    { d1 with sinks := d1.sinks ++ [{ nodeId, spec := cs.sink }] }) {}
  { dag, postgresQueries }

end CypherLean.Materialize
