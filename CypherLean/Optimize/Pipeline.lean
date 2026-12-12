import CypherLean.Optimize.Passes
import CypherLean.Optimize.Rewrite
import CypherLean.Optimize.ConstProp
import CypherLean.Optimize.Decorrelate
import CypherLean.Optimize.CountDecorrelate
import CypherLean.Optimize.ExistsLateralRewrite
import CypherLean.Optimize.LateralAggDecorrelate
import CypherLean.Optimize.SubqueryDecorrelate
import CypherLean.Optimize.PullupDecorrelate
import CypherLean.Optimize.UnionPullup
import CypherLean.Optimize.MagicSets
import CypherLean.Optimize.JoinElim
import CypherLean.Optimize.LeftJoinElim
import CypherLean.Optimize.OuterToInner
import CypherLean.Optimize.ExistsSemijoin
import CypherLean.Optimize.ReachExists
import CypherLean.Optimize.ReachDistinct
import CypherLean.Optimize.ReverseMagic
import CypherLean.Optimize.DerivedFlatten
import CypherLean.Optimize.CasePredicateInvert
import CypherLean.Optimize.ColumnPrune
import CypherLean.Optimize.SchemaShapes
import CypherLean.Optimize.ReachDirection
import CypherLean.Optimize.JoinOrder
import CypherLean.Optimize.OrderContract
import CypherLean.Optimize.DistinctTopK
import CypherLean.Optimize.GroupByElim
import CypherLean.Optimize.EmptyUnionElim
import CypherLean.Optimize.SemiJoinReduce
import CypherLean.Optimize.ExprSimplify
import CypherLean.Optimize.NotNullFold
import CypherLean.Optimize.LeftJoinPushdown
import CypherLean.Optimize.ShortestPath
import CypherLean.Optimize.CaseSimplify
import CypherLean.Optimize.SortElim
import CypherLean.Optimize.SetOpFlatten
import CypherLean.Optimize.WindowRewrite
import CypherLean.Optimize.ArithCastCse
import CypherLean.Optimize.AggPullupOrExpand
import CypherLean.Optimize.OuterReorder
import CypherLean.Optimize.GraphOpt
import CypherLean.Optimize.SubqPullout
import CypherLean.Optimize.JoinDerive
import CypherLean.Optimize.SetOpDistribute
import CypherLean.Optimize.AggSimplify
import CypherLean.Optimize.JoinSimplify
import CypherLean.Optimize.WinSubqGraph
import CypherLean.Optimize.BoolNullSimplify
import CypherLean.Optimize.DateAndGcRewrite
import CypherLean.Optimize.ProjPushPrune
import CypherLean.Optimize.AggRewrite
import CypherLean.Optimize.AggTwoPhase
import CypherLean.Optimize.AggDomainTopK
import CypherLean.Optimize.SubqSemiAntiMark
import CypherLean.Optimize.CteOpt
import CypherLean.Optimize.WinFrameTopN
import CypherLean.Optimize.InterestingOrders
import CypherLean.Optimize.PlanProperties
import CypherLean.Optimize.GraphSimplifyCost
import CypherLean.Optimize.GraphLabelOpt
import CypherLean.Optimize.GraphExpandOpt
import CypherLean.Optimize.GraphPathOpt
import CypherLean.Optimize.RangeTransitiveOuter
import CypherLean.Optimize.EagerGroupingWinSetOp
import CypherLean.Optimize.ExprPg19Rules
import CypherLean.Optimize.AggAdvancedRules
import CypherLean.Optimize.JoinStarAndDupInsensitive
import CypherLean.Optimize.EagerWinSetOpRules
import CypherLean.Optimize.SubqCteProjRules
import CypherLean.Optimize.ColumnarPrewhereRules
import CypherLean.Optimize.ColumnarAggTopKRules
import CypherLean.Optimize.ColumnarPlannerRules

/-!
# The certified SQL optimization pipeline

`optimizeFor m q` is what the compiler emits after lowering:

0. `recTrailReduceChecked m (unchainedTrails m)` replaces trails over relationship
   tables declared `unchained` with a one-hop join or an empty table, and
   `reachExistsChecked m`: an `EXISTS` subquery that only asks whether a node key
   is reachable by an unbounded trail becomes deduplicated reachability
   (`reachExists`, proved exact on valid databases by `reachExists_sound`), and
   `reachDirectionChecked m choice.reach` asks such a reachability backwards from the
   bound target when the choice prefers it (`reachDirection_sound`, for every choice);
1. `decorrelateChecked m`:
   - correlated `COUNT` subqueries become grouped `LEFT JOIN`s (`countDecorrelate`,
     proved exact by `countDecorrelate_sound`),
   - correlated plain `LATERAL` subqueries (such as bounded variable-length hops `walkQ`)
     pull correlated filters up to the enclosing `WHERE` over an uncorrelated derived table
     (`pullupDecorrelate`, proved exact by `pullupDecorrelate_sound`),
   - eligible recursive trails use distinct origin keys in one set-at-a-time CTE
     (`magicSets`, proved exact by `magicSets_sound`),
   - remaining uncorrelated `LATERAL` joins become plain derived tables (`decorrelateSql`,
     proved exact by `decorrelateSql_sound`).
   The result is kept only when it passes the proved output checker `checkOutput m`, so
   the static `ResultContract` is re-established by `checkOutput_sound` rather than assumed;
2. `joinElimChecked` and `optionalElimChecked` remove redundant joins using mapping keys;
4. `optimizeSql`: the derivation-emitting filter simplifier (`optimization_correct`);
5. `joinOrderExists`: base tables inside `EXISTS` subqueries join in the order
   `choice.join` asks for (`joinOrderExists_sound`). The outermost `SELECT` is
   reordered separately (`joinOrderTop`), because there only the multiset of
   rows before sorting is preserved (`joinOrderTop_answers`).

All steps preserve rows, multiplicities and order on valid databases satisfying referential integrity, the declared
output column names, and `ResultContract m`.
-/

namespace CypherLean.Sql

set_option maxRecDepth 2000

open CypherLean

/-! ## Decorrelation with a re-checked output contract -/

/-- Every plan choice the optimizer leaves open. Each field picks among plans
already proved to return the same rows, so the theorems below hold for every
`PlanChoice`; statistics (`Optimize/Cost.lean`) only fill it in. -/
structure PlanChoice where
  /-- Run a reachability `EXISTS` backward from its bound target. -/
  reach : ReachChooser := fun _ => false
  /-- Seed a recursive trail set-at-a-time instead of once per outer row. -/
  magic : MagicChooser := alwaysMagic
  /-- The order to join the base tables of a `SELECT`. -/
  join : JoinChooser := fun site => List.range site.tables.length
  /-- Selectivity score for `WHERE` conjunct reordering (lower runs first). -/
  predScore : Nat → List From → Expr → Nat := defaultPredScore

/-- Combined unconditional Batch 6–7 SQL optimization passes. -/
def batch67Passes (q : Query) : Query :=
  limitedDistinct (aggDomainRestrict (aggDistinctSplit (aggReuseWithinSelect (aggFilterToCase (pruneUnionAndJoinCols (pushFilterIntoDerived (boolAlgebraSimplify q)))))))

theorem batch67Passes_sound {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) (q : Query) :
    evalQuery db (batch67Passes q) = evalQuery db q := by
  rw [batch67Passes, limitedDistinct_sound, aggDomainRestrict_sound, aggDistinctSplit_sound,
    aggReuseWithinSelect_sound, aggFilterToCase_sound, pruneUnionAndJoinCols_sound,
    pushFilterIntoDerived_sound, boolAlgebraSimplify_sound]

theorem batch67Passes_outputNames (q : Query) :
    (batch67Passes q).outputNames = q.outputNames := by
  rw [batch67Passes, limitedDistinct_outputNames, aggDomainRestrict_outputNames,
    aggDistinctSplit_outputNames, aggReuseWithinSelect_outputNames, aggFilterToCase_outputNames,
    pruneUnionAndJoinCols_outputNames, pushFilterIntoDerived_outputNames,
    boolAlgebraSimplify_outputNames]

/-- Combined unconditional & schema-sound Batch 8–10 SQL optimization passes. -/
def batch810Passes (m : Mapping) (q : Query) : Query :=
  groupByReorder
    (dupInsensitiveJoinToSemi
      (qppBoundaryPredCopy
        (shortestFixedLengthToJoin
          (pathMatElide
            (varlenAnchorPromoteExists
              (optionalTraverseFuse
                (varLenExpandInto
                  (collectDistinctSimplify m
                    (propsSimplify m
                      (dropSubqueryOrderBy
                        (winTopNOptimize
                          (unnestCorrelateDecorrelate
                            (markJoinDecorrelate q)))))))))))))

theorem batch810Passes_sound {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (hnn : NotNullDb m db) (q : Query) :
    evalQuery db (batch810Passes m q) = evalQuery db q := by
  rw [batch810Passes,
    groupByReorder_sound, dupInsensitiveJoinToSemi_sound,
    qppBoundaryPredCopy_sound, shortestFixedLengthToJoin_sound, pathMatElide_sound,
    varlenAnchorPromoteExists_sound, optionalTraverseFuse_sound,
    varLenExpandInto_sound, collectDistinctSimplify_sound hv,
    propsSimplify_sound hv hnn, dropSubqueryOrderBy_sound, winTopNOptimize_sound,
    unnestCorrelateDecorrelate_sound, markJoinDecorrelate_sound]

theorem batch810Passes_outputNames (m : Mapping) (q : Query) :
    (batch810Passes m q).outputNames = q.outputNames := by
  rw [batch810Passes,
    groupByReorder_outputNames, dupInsensitiveJoinToSemi_outputNames,
    qppBoundaryPredCopy_outputNames, shortestFixedLengthToJoin_outputNames,
    pathMatElide_outputNames, varlenAnchorPromoteExists_outputNames,
    optionalTraverseFuse_outputNames,
    varLenExpandInto_outputNames, collectDistinctSimplify_outputNames,
    propsSimplify_outputNames, dropSubqueryOrderBy_outputNames, winTopNOptimize_outputNames,
    unnestCorrelateDecorrelate_outputNames, markJoinDecorrelate_outputNames]

/-- All verified LATERAL decorrelation, pattern comprehension / scalar aggregate
decorrelation, filtered outer-to-inner join conversion, constant propagation,
and recursive predicate pushdown passes. -/
def decorrelateAll (magic : MagicChooser) (q : Query) : Query :=
  existsSemijoin (outerToInner (magicSets magic (decorrelateSql (recPushdown (constProp (unionPullup (pullupDecorrelate (subqueryDecorrelate (lateralAggDecorrelate (countDecorrelate q))))))))))

theorem decorrelateAll_sound {α : Type} [Scalar α] [DecidableEq α] (db : Tables α)
    (magic : MagicChooser) (q : Query) :
    evalQuery db (decorrelateAll magic q) = evalQuery db q := by
  rw [decorrelateAll, existsSemijoin_sound, outerToInner_sound, magicSets_sound, decorrelateSql_sound, recPushdown_sound, constProp_sound, unionPullup_sound,
    pullupDecorrelate_sound, subqueryDecorrelate_sound, lateralAggDecorrelate_sound, countDecorrelate_sound]

theorem decorrelateAll_outputNames (magic : MagicChooser) (q : Query) :
    (decorrelateAll magic q).outputNames = q.outputNames := by
  rw [decorrelateAll, existsSemijoin_outputNames, outerToInner_outputNames, magicSets_outputNames, decorrelateSql_outputNames, recPushdown_outputNames, constProp_outputNames, unionPullup_outputNames,
    pullupDecorrelate_outputNames, subqueryDecorrelate_outputNames, lateralAggDecorrelate_outputNames, countDecorrelate_outputNames]

/-- Decorrelate, keeping the result only when it passes the output checker. -/
def decorrelateChecked (m : Mapping) (magic : MagicChooser) (q : Query) : Query :=
  checkedQuery m q (decorrelateAll magic q)

theorem decorrelateChecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (magic : MagicChooser) (q : Query) :
    evalQuery db (decorrelateChecked m magic q) = evalQuery db q :=
  checkedQuery_preserves (evalQuery db) (decorrelateAll_sound db magic q)

theorem decorrelateChecked_outputNames (m : Mapping) (magic : MagicChooser) (q : Query) :
    (decorrelateChecked m magic q).outputNames = q.outputNames :=
  checkedQuery_preserves Select.outputNames (decorrelateAll_outputNames magic q)

theorem ResultContract_decorrelateChecked {m : Mapping} {magic : MagicChooser} {q : Query}
    (h : ResultContract m q) : ResultContract m (decorrelateChecked m magic q) :=
  ResultContract_checkedQuery h

/-- Eliminate redundant PK-FK node joins, keeping the result only when it passes `checkOutput m`. -/
def joinElimChecked (m : Mapping) (q : Query) : Query :=
  checkedQuery m q (joinElim m q)

theorem joinElimChecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    evalQuery db (joinElimChecked m q) = evalQuery db q :=
  checkedQuery_preserves (evalQuery db) (joinElim_sound hv href q)

theorem joinElimChecked_outputNames (m : Mapping) (q : Query) :
    (joinElimChecked m q).outputNames = q.outputNames :=
  checkedQuery_preserves Select.outputNames (joinElim_outputNames m q)

theorem ResultContract_joinElimChecked {m : Mapping} {q : Query} (h : ResultContract m q) :
    ResultContract m (joinElimChecked m q) :=
  ResultContract_checkedQuery h

def checkedQueryCtx (ctx : OutputContext) (original candidate : Query) : Query :=
  match checkOutput ctx candidate with
  | .ok () => candidate
  | .error _ => original

theorem checkedQueryCtx_preserves {ctx : OutputContext} {q candidate : Query} (f : Query → β)
    (h : f candidate = f q) : f (checkedQueryCtx ctx q candidate) = f q := by
  unfold checkedQueryCtx
  split
  · exact h
  · rfl

theorem checkOutput_checkedQueryCtx {ctx : OutputContext} {q candidate : Query}
    (h : checkOutput ctx q = .ok ()) : checkOutput ctx (checkedQueryCtx ctx q candidate) = .ok () := by
  unfold checkedQueryCtx
  split
  · assumption
  · exact h

/-! ## Leading-node PK-FK join elimination (`j < i`) under permutation semantics -/

/-- Find a base-table node at position `j` that can be eliminated using a later
FK edge table at position `i > j`. -/
def findLeadingElim (m : Mapping) (lvl : Nat) (items : List (Expr × String))
    (ts : List String) (filter : List Expr) (gb : Option (List Expr)) : Option (Nat × Nat) :=
  (ts.zipIdx).findSome? fun (nodeTbl, j) =>
    (ts.zipIdx).findSome? fun (edgeTbl, i) =>
      if j < i &&
         (findFkEdges m edgeTbl nodeTbl).any fun pairs =>
           let pks := pairs.map Prod.fst
           hasAllKeyEqs lvl i j filter pairs &&
           onlyKeyOutItems lvl j (lvl + 1) pks items &&
           onlyKeyExprs lvl j (lvl + 1) pks filter &&
           onlyKeyOptExprs lvl j (lvl + 1) pks gb then
        some (j, i)
      else none

/-- Adjacent swaps that move position `j` immediately past position `i` (`j < i`). -/
def moveAfterSwaps (j i : Nat) : List Nat :=
  (List.range (i - j)).map (j + ·)

/-- Eliminate one leading unused node table in a global `COUNT` `SELECT` by moving
it after its FK edge and running `elimSelectLoop`. -/
def joinElimCountStep (m : Mapping) (lvl : Nat) : Select → Option Select
  | q@(.mk _ items froms filter (some []) _ _ _) =>
    if itemsPermSafeAgg items then
      match baseTables froms with
      | some ts =>
        match findLeadingElim m lvl items ts filter (some []) with
        | some (j, i) =>
          let moved := swapsCountSelect lvl (moveAfterSwaps j i) q
          some (elimSelectLoop m lvl ts.length moved)
        | none => none
      | none => none
    else none
  | _ => none

def joinElimCountLoop (m : Mapping) (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match joinElimCountStep m lvl q with
    | some q' => joinElimCountLoop m lvl n q'
    | none => q

def joinElimCountOnSelect (m : Mapping) (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => joinElimCountLoop m lvl froms.length q
  | q => q

/-- Bottom-up leading-node PK-FK join elimination under global `COUNT` aggregates. -/
def joinElimCount (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (joinElimCountOnSelect m) 0

private theorem joinElimCountStep_outputNames (m : Mapping) (lvl : Nat) {q q' : Select}
    (h : joinElimCountStep m lvl q = some q') : q'.outputNames = q.outputNames := by
  unfold joinElimCountStep at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
          rw [elimSelectLoop_outputNames, swapsCountSelect_outputNames]
        · cases h
      · cases h
    · cases h
  · cases h

private theorem joinElimCountLoop_outputNames (m : Mapping) (lvl : Nat) :
    ∀ (n : Nat) (q : Select), (joinElimCountLoop m lvl n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold joinElimCountLoop
    cases h : joinElimCountStep m lvl q with
    | none => rfl
    | some q' => rw [joinElimCountLoop_outputNames m lvl n q', joinElimCountStep_outputNames m lvl h]

theorem joinElimCount_outputNames (m : Mapping) (q : Query) :
    (joinElimCount m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact joinElimCountLoop_outputNames m lvl froms.length _
    | unionAll _ _ _ => rfl) 0 q

private theorem joinElimCountStep_sound {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db)
    {S : Stack α} {q q' : Select} (h : joinElimCountStep m S.length q = some q') :
    evalSelect db S q' = evalSelect db S q := by
  unfold joinElimCountStep at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
          rw [elimSelectLoop_sound hv href, evalSelect_swapsCountSelect]
        · cases h
      · cases h
    · cases h
  · cases h

private theorem joinElimCountLoop_sound {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (n : Nat) (S : Stack α) (q : Select),
      evalSelect db S (joinElimCountLoop m S.length n q) = evalSelect db S q
  | 0, _, _ => rfl
  | n + 1, S, q => by
    unfold joinElimCountLoop
    cases h : joinElimCountStep m S.length q with
    | none => rfl
    | some q' =>
      rw [joinElimCountLoop_sound hv href n S q', joinElimCountStep_sound hv href h]

theorem joinElimCount_sound {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    evalQuery db (joinElimCount m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact joinElimCountLoop_sound hv href froms.length S _
    | unionAll _ _ _ => rfl) [] q

/-- Eliminate one leading unused node table in a top-level `SELECT` (ungrouped or
`GROUP BY ks` with count-only aggregates). -/
def joinElimTopStep (m : Mapping) : Select → Option Select
  | q@(.mk _ items froms filter none _ _ _) =>
    match baseTables froms with
    | some ts =>
      match findLeadingElim m 0 items ts filter none with
      | some (j, i) =>
        let moved := swapsSelect 0 (moveAfterSwaps j i) q
        some (elimSelectLoop m 0 ts.length moved)
      | none => none
    | none => none
  | q@(.mk _ items froms filter (some (k :: ks)) _ _ _) =>
    if itemsPermSafeGrouped (k :: ks) items then
      match baseTables froms with
      | some ts =>
        match findLeadingElim m 0 items ts filter (some (k :: ks)) with
        | some (j, i) =>
          let moved := swapsSelect 0 (moveAfterSwaps j i) q
          some (elimSelectLoop m 0 ts.length moved)
        | none => none
      | none => none
    else none
  | _ => none

def joinElimTopLoop (m : Mapping) : Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match joinElimTopStep m q with
    | some q' => joinElimTopLoop m n q'
    | none => q

def joinElimTopSelect (m : Mapping) : Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => joinElimTopLoop m froms.length q
  | q => q

/-- Top-level leading-node PK-FK join elimination, directly or inside an outer
derived-table projection wrapper (matching `joinOrderTop`). -/
def joinElimTop (m : Mapping) : Query → Query
  | q@(.mk d items [.item (.derived inner)] filter none ord off lim) =>
    match inner with
    | .mk _ _ _ _ _ [] 0 none =>
      .mk d items [.item (.derived (joinElimTopSelect m inner))] filter none ord off lim
    | _ => q
  | q => joinElimTopSelect m q

private theorem joinElimTopStep_outputNames (m : Mapping) {q q' : Select}
    (h : joinElimTopStep m q = some q') : q'.outputNames = q.outputNames := by
  unfold joinElimTopStep at h
  split at h
  · split at h
    · split at h
      · cases h
        rw [elimSelectLoop_outputNames, swapsSelect_outputNames]
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · cases h
          rw [elimSelectLoop_outputNames, swapsSelect_outputNames]
        · cases h
      · cases h
    · cases h
  · cases h

private theorem joinElimTopLoop_outputNames (m : Mapping) :
    ∀ (n : Nat) (q : Select), (joinElimTopLoop m n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold joinElimTopLoop
    cases h : joinElimTopStep m q with
    | none => rfl
    | some q' => rw [joinElimTopLoop_outputNames m n q', joinElimTopStep_outputNames m h]

theorem joinElimTop_outputNames (m : Mapping) (q : Query) :
    (joinElimTop m q).outputNames = q.outputNames := by
  unfold joinElimTop
  split
  · split <;> rfl
  · cases q with
    | unionAll _ _ _ => rfl
    | mk _ _ froms _ _ _ _ _ => exact joinElimTopLoop_outputNames m froms.length _

private theorem swapsSelect_mk (lvl : Nat) :
    ∀ (is : List Nat) (d : Bool) (items : List (Expr × String)) (froms : List From)
      (filter : List Expr) (grp : Option (List Expr))
      (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
      (off : Nat) (lim : Option Nat),
      ∃ items' froms' filter' grp',
        swapsSelect lvl is (.mk d items froms filter grp ord off lim) =
          .mk d items' froms' filter' grp' ord off lim
  | [], _, items, froms, filter, grp, _, _, _ => ⟨items, froms, filter, grp, rfl⟩
  | i :: is, d, items, froms, filter, grp, ord, off, lim => by
    have h1 : ∃ items₁ froms₁ filter₁ grp₁,
        swapSelect lvl i (.mk d items froms filter grp ord off lim) =
          .mk d items₁ froms₁ filter₁ grp₁ ord off lim := by
      cases grp with
      | none =>
        simp only [swapSelect]
        split
        · split
          · exact ⟨_, _, _, _, rfl⟩
          · exact ⟨_, _, _, _, rfl⟩
        · exact ⟨_, _, _, _, rfl⟩
      | some ks =>
        cases ks with
        | nil => exact ⟨_, _, _, _, rfl⟩
        | cons k rest =>
          simp only [swapSelect]
          split
          · split
            · exact ⟨_, _, _, _, rfl⟩
            · exact ⟨_, _, _, _, rfl⟩
          · exact ⟨_, _, _, _, rfl⟩
    obtain ⟨items₁, froms₁, filter₁, grp₁, hstep⟩ := h1
    rw [swapsSelect, hstep]
    exact swapsSelect_mk lvl is d items₁ froms₁ filter₁ grp₁ ord off lim

private theorem elimSelectLoop_preRows {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db)
    (n : Nat) (d : Bool) (items : List (Expr × String)) (froms : List From)
    (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat) :
    preRows db [] (elimSelectLoop m 0 n (.mk d items froms filter grp ord off lim)) =
      preRows db [] (.mk d items froms filter grp ord off lim) ∧
    ∀ rows : List (OutRow α),
      finishRows (elimSelectLoop m 0 n (.mk d items froms filter grp ord off lim)) rows =
      finishRows (.mk d items froms filter grp ord off lim) rows := by
  obtain ⟨items', froms', filter', grp', hloop, heq⟩ :=
    elimSelectLoop_mk hv href n [] d items froms filter grp ord off lim
  simp only [List.length_nil] at hloop
  rw [hloop]
  refine ⟨?_, fun _ => rfl⟩
  dsimp only at heq
  simp only [preRows]
  cases grp' with
  | none =>
    cases grp with
    | none => simp only [heq]
    | some ks => cases ks <;> simp only [heq]
  | some ks' =>
    cases ks' with
    | nil =>
      cases grp with
      | none => simp only [heq]
      | some ks => cases ks <;> simp only [heq]
    | cons _ _ =>
      cases grp with
      | none => simp only [heq]
      | some ks => cases ks <;> simp only [heq]

private theorem joinElimTopStep_preRows {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db)
    {q q' : Select} (h : joinElimTopStep m q = some q') :
    (preRows db [] q').Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows q' rows = finishRows q rows := by
  unfold joinElimTopStep at h
  split at h
  · rename_i d items froms filter ord off lim
    split at h
    · rename_i ts _
      split at h
      · rename_i j i _
        cases h
        obtain ⟨items₁, froms₁, filter₁, grp₁, hmoved⟩ :=
          swapsSelect_mk 0 (moveAfterSwaps j i) d items froms filter none ord off lim
        have hpre_moved := preRows_swapsSelect db [] (moveAfterSwaps j i)
          (.mk d items froms filter none ord off lim)
        simp only [List.length_nil] at hpre_moved
        rw [hmoved] at hpre_moved ⊢
        obtain ⟨hpre_elim, hfin_elim⟩ :=
          elimSelectLoop_preRows hv href ts.length d items₁ froms₁ filter₁ grp₁ ord off lim
        exact ⟨hpre_elim ▸ hpre_moved, hfin_elim⟩
      · cases h
    · cases h
  · rename_i d items froms filter k ks ord off lim
    split at h
    · split at h
      · rename_i ts _
        split at h
        · rename_i j i _
          cases h
          obtain ⟨items₁, froms₁, filter₁, grp₁, hmoved⟩ :=
            swapsSelect_mk 0 (moveAfterSwaps j i) d items froms filter (some (k :: ks)) ord off lim
          have hpre_moved := preRows_swapsSelect db [] (moveAfterSwaps j i)
            (.mk d items froms filter (some (k :: ks)) ord off lim)
          simp only [List.length_nil] at hpre_moved
          rw [hmoved] at hpre_moved ⊢
          obtain ⟨hpre_elim, hfin_elim⟩ :=
            elimSelectLoop_preRows hv href ts.length d items₁ froms₁ filter₁ grp₁ ord off lim
          exact ⟨hpre_elim ▸ hpre_moved, hfin_elim⟩
        · cases h
      · cases h
    · cases h
  · cases h

private theorem joinElimTopLoop_preRows {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db) :
    ∀ (n : Nat) (q : Select),
      (preRows db [] (joinElimTopLoop m n q)).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (joinElimTopLoop m n q) rows = finishRows q rows
  | 0, _ => ⟨.refl _, fun _ => rfl⟩
  | n + 1, q => by
    unfold joinElimTopLoop
    cases h : joinElimTopStep m q with
    | none => exact ⟨.refl _, fun _ => rfl⟩
    | some q' =>
      obtain ⟨hp1, hf1⟩ := joinElimTopStep_preRows hv href h
      obtain ⟨hp2, hf2⟩ := joinElimTopLoop_preRows hv href n q'
      exact ⟨hp2.trans hp1, fun rows => (hf2 rows).trans (hf1 rows)⟩

private theorem joinElimTopSelect_preRows {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db) (q : Select) :
    (preRows db [] (joinElimTopSelect m q)).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (joinElimTopSelect m q) rows = finishRows q rows := by
  cases q with
  | unionAll _ _ _ => exact ⟨.refl _, fun _ => rfl⟩
  | mk _ _ froms _ _ _ _ _ => exact joinElimTopLoop_preRows hv href froms.length _

private theorem preRows_derived_perm_top {α : Type} [Scalar α] [DecidableEq α] (db : Tables α)
    (d : Bool) (items : List (Expr × String)) (filter : List Expr)
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    {inner₁ inner₂ : Select}
    (hp : (evalSelect db [] inner₁).Perm (evalSelect db [] inner₂)) :
    (preRows db [] (.mk d items [.item (.derived inner₁)] filter none ord off lim)).Perm
      (preRows db [] (.mk d items [.item (.derived inner₂)] filter none ord off lim)) := by
  simp only [preRows, evalFroms, evalItem, List.flatMap_singleton, List.nil_append, List.map_map]
  have hf : ((evalSelect db [] inner₁).map fun r => [lookupCell r]).Perm
      ((evalSelect db [] inner₂).map fun r => [lookupCell r]) := hp.map _
  have hkept := hf.filter (fun lv => holdsAll db [lv] filter)
  have hout := hkept.map (fun lv => evalItems db [lv] [lv] items)
  cases d
  · exact hout
  · exact uniqueBy_id_perm hout

/-- **`joinElimTop_preRows`**: leading-node PK-FK join elimination at the top level
preserves `preRows` up to permutation and keeps `finishRows` unchanged. -/
theorem joinElimTop_preRows {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α} (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    (preRows db [] (joinElimTop m q)).Perm (preRows db [] q) ∧
      ∀ rows : List (OutRow α), finishRows (joinElimTop m q) rows = finishRows q rows := by
  unfold joinElimTop
  split
  · rename_i d items inner filter ord off lim
    split
    · rename_i id iitems ifroms ifilter igrp _
      let inner0 : Select := .mk id iitems ifroms ifilter igrp [] 0 none
      let inner1 : Select := joinElimTopSelect m inner0
      obtain ⟨hpi, hfi⟩ := joinElimTopSelect_preRows hv href inner0
      have hinner : (evalSelect db [] inner1).Perm (evalSelect db [] inner0) := by
        rw [← finishRows_preRows db [] inner1, ← finishRows_preRows db [] inner0, hfi]
        simp only [inner0, finishRows, window, List.drop_zero, orderRows_nil]
        exact hpi
      exact ⟨preRows_derived_perm_top db d items filter ord off lim hinner, fun _ => rfl⟩
    · exact ⟨.refl _, fun _ => rfl⟩
  · exact joinElimTopSelect_preRows hv href q

/-- Combined top-level pass: push Top-K (`ORDER BY ... LIMIT`) into `UNION ALL`
derived tables, replace `SELECT DISTINCT` `*1..` trails with deduplicated
reachability (`reachDistinctTop`), or eliminate leading unused vertices (`j < i`)
and reorder the remaining base tables according to `choose`. -/
def chooseTopPlan (m : Mapping) (choose : JoinChooser) (q : Query) : Query :=
  match q with
  | .mk false _ [.item (.derived (.unionAll _ _ _))] [] none (_ :: _) _ (some _) =>
    unionTopK q
  | _ => joinOrderTop choose (eagerAggTop m (joinElimTop m (reverseMagicTop m (reachDistinctTop m q))))

theorem chooseTopPlan_outputNames (m : Mapping) (choose : JoinChooser) (q : Query) :
    (chooseTopPlan m choose q).outputNames = q.outputNames := by
  unfold chooseTopPlan
  split
  · exact unionTopK_outputNames _
  · rw [joinOrderTop_outputNames, eagerAggTop_outputNames, joinElimTop_outputNames,
      reverseMagicTop_outputNames, reachDistinctTop_outputNames]

theorem chooseTopPlan_answers {α : Type} [Scalar α] [DecidableEq α]
    (hl : Scalar.OrderLaws α) {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db)
    (choose : JoinChooser) (q : Query) :
    ∃ rows, rows.Perm (preRows db [] q) ∧ evalQuery db (chooseTopPlan m choose q) = finishRows q rows := by
  unfold chooseTopPlan
  split
  · exact unionTopK_answers hl db _
  · obtain ⟨hp0, hf0⟩ := reachDistinctTop_preRows hv q
    obtain ⟨hp0r, hf0r⟩ := reverseMagicTop_preRows hv href (reachDistinctTop m q)
    obtain ⟨hp1, hf1⟩ := joinElimTop_preRows hv href (reverseMagicTop m (reachDistinctTop m q))
    obtain ⟨hpea, hfea⟩ := eagerAggTop_preRows hv href (joinElimTop m (reverseMagicTop m (reachDistinctTop m q)))
    obtain ⟨rows, hp2, heq⟩ := joinOrderTop_answers db choose
      (eagerAggTop m (joinElimTop m (reverseMagicTop m (reachDistinctTop m q))))
    exact ⟨rows, (((hp2.trans hpea).trans hp1).trans hp0r).trans hp0, by rw [heq, hfea, hf1, hf0r, hf0]⟩

theorem chooseTopPlan_observes {α : Type} [Scalar α] [DecidableEq α]
    (hl : Scalar.OrderLaws α) {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (href : RefIntegrity m db)
    (choose : JoinChooser) (q : Query) :
    Observes q (evalQuery db (chooseTopPlan m choose q)) (evalQuery db q) := by
  obtain ⟨rows, hp, heq⟩ := chooseTopPlan_answers hl hv href choose q
  have horig : evalQuery db q = finishRows q (preRows db [] q) := (finishRows_preRows db [] q).symm
  cases q with
  | unionAll _ _ _ =>
    simp only [Observes, chooseTopPlan, reachDistinctTop, reachDistinctSelect,
      reverseMagicTop, reverseMagicSelect,
      joinElimTop, joinElimTopSelect, eagerAggTop, eagerAggSelect,
      joinOrderTop, joinOrderSelect, swapsSelect_unionAll]
  | mk d items froms filter grp ord off lim =>
    simp only [Observes]
    rw [heq, horig]
    exact window_orderRows_observable hl ord off lim hp

/-! ## The pipeline -/

/-- Check if `e` is already guaranteed true by `seen` (either exact duplicate or a disjunction
whose branch is already guaranteed true in 3-valued Kleene logic). -/
private def impliedBySeen (seen : List Expr) : Expr → Bool
  | .or a b => seen.any (exprEq (.or a b)) || impliedBySeen seen a || impliedBySeen seen b
  | e => seen.any (exprEq e)

private theorem isTrue_of_impliedBySeen {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (seen : List Expr)
    (hseen : ∀ x ∈ seen, isTrue (evalExpr db S [] x) = true) :
    ∀ e, impliedBySeen seen e = true → isTrue (evalExpr db S [] e) = true := by
  intro e h
  cases e with
  | or a b =>
    simp only [impliedBySeen, Bool.or_eq_true] at h
    rcases h with (hmem | ha) | hb
    · obtain ⟨e', he'_mem, heq⟩ := List.any_eq_true.mp hmem
      exact (exprEq_eq (.or a b) e' heq) ▸ hseen e' he'_mem
    · have hta := isTrue_of_impliedBySeen db S seen hseen a ha
      simp only [isTrue, beq_iff_eq] at hta ⊢
      simp only [evalExpr, orCell, truthOf_boolCell, or3, hta]
    · have htb := isTrue_of_impliedBySeen db S seen hseen b hb
      simp only [isTrue, beq_iff_eq] at htb ⊢
      simp only [evalExpr, orCell, truthOf_boolCell, or3, htb]
      cases hta : truthOf (evalExpr db S [] a) with
      | none => rfl
      | some v => cases v <;> rfl
  | _ =>
    simp only [impliedBySeen] at h
    obtain ⟨e', he'_mem, heq⟩ := List.any_eq_true.mp h
    exact (exprEq_eq _ e' heq) ▸ hseen e' he'_mem

/-- Deduplicate identical `WHERE` conjuncts and absorb disjunctions implied by earlier conjuncts. -/
private def dedupExprList : List Expr → List Expr → List Expr
  | _, [] => []
  | seen, e :: rest =>
    if impliedBySeen seen e then dedupExprList seen rest
    else e :: dedupExprList (e :: seen) rest

private def dedupFilterSelect (_lvl : Nat) : Select → Select
  | .mk dis items froms filter gb ob off lim =>
    .mk dis items froms (dedupExprList [] filter) gb ob off lim
  | q => q

/-- Certified `WHERE` conjunct deduplication + 3VL disjunction absorption across a full SQL query. -/
def dedupFilter (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) dedupFilterSelect 0

theorem dedupFilter_outputNames (q : Query) : (dedupFilter q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => by cases s <;> rfl) 0 q

private theorem holdsAll_dedupExprList {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ (seen fs : List Expr),
      (∀ e ∈ seen, isTrue (evalExpr db S [] e) = true) →
      holdsAll db S (dedupExprList seen fs) = holdsAll db S fs
  | _, [], _ => rfl
  | seen, e :: rest, hseen => by
    simp only [dedupExprList, holdsAll]
    split
    · rename_i himp
      have he : isTrue (evalExpr db S [] e) = true := isTrue_of_impliedBySeen db S seen hseen e himp
      rw [he, Bool.true_and]
      exact holdsAll_dedupExprList db S seen rest hseen
    · simp only [holdsAll]
      cases he : isTrue (evalExpr db S [] e) with
      | false => simp
      | true =>
        simp only [Bool.true_and]
        exact holdsAll_dedupExprList db S (e :: seen) rest (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact he
          · exact hseen x hx')

theorem dedupFilter_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (q : Query) :
    evalQuery db (dedupFilter q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S s => by
    cases s with
    | unionAll _ _ _ => rfl
    | mk dis items froms filter gb ob off lim =>
      unfold dedupFilterSelect evalSelect
      have hfilt : (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (dedupExprList [] filter)) =
          (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
        apply List.filter_congr
        intro lv _
        exact holdsAll_dedupExprList db (S ++ [lv]) [] filter (fun _ h => by cases h)
      rw [hfilt]) [] q

/-- Context-parameterized optimizer: runs the full certified SQL optimizer while
checking candidates against `ctx` (using `OutputContext.forPostgres m` for mapped
PostgreSQL queries, or `m` for the portable scalar fragment). -/
def optimizeWithContext (ctx : OutputContext) (m : Mapping) (choice : PlanChoice) (q : Query) : Query :=
  let r1 := checkedQueryCtx ctx q (recTrailReduceSql (unchainedTrails m) q)
  let r2 := checkedQueryCtx ctx r1 (reachExists m r1)
  let r2e := checkedQueryCtx ctx r2 (reachExistsExt m r2)
  let shaped := checkedQueryCtx ctx r2e (reachDirection m choice.reach r2e)
  let sp := checkedQueryCtx ctx shaped (minDepthToReach shaped)
  let exl := checkedQueryCtx ctx sp (existsLateralRewrite sp)
  let dec := checkedQueryCtx ctx exl (decorrelateAll choice.magic exl)
  let dle := checkedQueryCtx ctx dec (delimElim m dec)
  let wr := checkedQueryCtx ctx dle (windowRewrite dle)
  let wcn := checkedQueryCtx ctx wr (winCountNonNull m wr)
  let rcd := checkedQueryCtx ctx wcn (reachCountDistinct m wcn)
  let df := checkedQueryCtx ctx rcd (derivedFlatten rcd)
  let srv := checkedQueryCtx ctx df (singleRowValuesInline df)
  let pep := checkedQueryCtx ctx srv (projExprPushdown srv)
  let ci := checkedQueryCtx ctx pep (casePredicateInvert pep)
  let o2i := checkedQueryCtx ctx ci (outerToInner ci)
  let ljp := checkedQueryCtx ctx o2i (leftJoinPushdown o2i)
  let cp1 := checkedQueryCtx ctx ljp (pruneDerivedCols ljp)
  let ebe := checkedQueryCtx ctx cp1 (edgeBindElide cp1)
  let arf := checkedQueryCtx ctx ebe (aggReduceFunctions m ebe)
  let asm := checkedQueryCtx ctx arf (aggScalarMerge arf)
  let gb0 := checkedQueryCtx ctx asm (dropConstGroupByKeys asm)
  let gb0b := checkedQueryCtx ctx gb0 (groupByElim m gb0)
  let gb1 := checkedQueryCtx ctx gb0b (minimizePkGroupBy m gb0b)
  let sjp := checkedQueryCtx ctx gb1 (sjTablePullout m gb1)
  let je1 := checkedQueryCtx ctx sjp (joinElim m sjp)
  let je1a := checkedQueryCtx ctx je1 (leftJoinElim m je1)
  let je1b := checkedQueryCtx ctx je1a (selfJoinElim m je1a)
  let je1c := checkedQueryCtx ctx je1b (leftJoinSelfJoinElim m je1b)
  let je2 := checkedQueryCtx ctx je1c (joinElimCount m je1c)
  let oe := checkedQueryCtx ctx je2 (optionalElimForMapping m je2)
  let de := checkedQueryCtx ctx oe (distinctElim m oe)
  let ctd := checkedQueryCtx ctx de (constTableDistinctElim m de)
  let ude := checkedQueryCtx ctx ctd (unionDistinctElim m ctd)
  let sjr := checkedQueryCtx ctx ude (semiJoinReduce ude)
  let tp := checkedQueryCtx ctx sjr (triadicProbe sjr)
  let ap := checkedQueryCtx ctx tp (aggPullup m tp)
  let jd := checkedQueryCtx ctx ap (joinPredDerive ap)
  let cp := checkedQueryCtx ctx jd (constProp jd)
  let cf1 := checkedQueryCtx ctx cp (constFold cp)
  let nn := checkedQueryCtx ctx cf1 (notNullFold m cf1)
  let cf := checkedQueryCtx ctx nn (constFold nn)
  let cs := checkedQueryCtx ctx cf (caseSimplify cf)
  let b67 := checkedQueryCtx ctx cs (batch67Passes cs)
  let b810 := checkedQueryCtx ctx b67 (batch810Passes m b67)
  let rm := checkedQueryCtx ctx b810 (rangeMerge b810)
  let ep := checkedQueryCtx ctx rm (emptyPrune rm)
  let sf := checkedQueryCtx ctx ep (setOpFlatten ep)
  let sfp := checkedQueryCtx ctx sf (setOpFilterPush sf)
  let sjd := checkedQueryCtx ctx sfp (setOpJoinDistribute sfp)
  let se := checkedQueryCtx ctx sjd (sortElim sjd)
  let lbc := checkedQueryCtx ctx se (limitBeforeCount se)
  let ore := checkedQueryCtx ctx lbc (outerReorderExists lbc)
  let rp := checkedQueryCtx ctx ore (reorderPredicatesWith choice.predScore ore)
  let simplified := checkedQueryCtx ctx rp (optimizeSql rp)
  let deduped := checkedQueryCtx ctx simplified (dedupFilter simplified)
  let cnt := checkedQueryCtx ctx deduped (joinOrderCount choice.join deduped)
  checkedQueryCtx ctx cnt (joinOrderExists choice.join cnt)

theorem optimizeWithContext_correct {α : Type} [Scalar α] [DecidableEq α]
    (ctx : OutputContext) (m : Mapping) (db : Tables α) (hv : ValidDb m db)
    (href : RefIntegrity m db) (hnn : NotNullDb m db)
    (choice : PlanChoice) (q : Query) :
    evalQuery db (optimizeWithContext ctx m choice q) = evalQuery db q := by
  simp only [optimizeWithContext]
  rw [checkedQueryCtx_preserves (evalQuery db) (joinOrderExists_sound db _ _),
    checkedQueryCtx_preserves (evalQuery db) (joinOrderCount_sound db _ _),
    checkedQueryCtx_preserves (evalQuery db) (dedupFilter_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (optimization_correct db _),
    checkedQueryCtx_preserves (evalQuery db) (reorderPredicatesWith_sound _ db _),
    checkedQueryCtx_preserves (evalQuery db) (outerReorderExists_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (limitBeforeCount_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (sortElim_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (setOpJoinDistribute_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (setOpFilterPush_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (setOpFlatten_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (emptyPrune_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (rangeMerge_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (batch810Passes_sound m db hv hnn _),
    checkedQueryCtx_preserves (evalQuery db) (batch67Passes_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (caseSimplify_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (constFold_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (notNullFold_sound m db hnn _),
    checkedQueryCtx_preserves (evalQuery db) (constFold_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (constProp_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (joinPredDerive_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (aggPullup_sound m db hv _),
    checkedQueryCtx_preserves (evalQuery db) (triadicProbe_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (semiJoinReduce_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (unionDistinctElim_sound hv _),
    checkedQueryCtx_preserves (evalQuery db) (constTableDistinctElim_sound m db hv _),
    checkedQueryCtx_preserves (evalQuery db) (distinctElim_sound hv _),
    checkedQueryCtx_preserves (evalQuery db) (optionalElimForMapping_sound hv _),
    checkedQueryCtx_preserves (evalQuery db) (joinElimCount_sound hv href _),
    checkedQueryCtx_preserves (evalQuery db) (leftJoinSelfJoinElim_sound hv _),
    checkedQueryCtx_preserves (evalQuery db) (selfJoinElim_sound hv _),
    checkedQueryCtx_preserves (evalQuery db) (leftJoinElim_sound hv href _),
    checkedQueryCtx_preserves (evalQuery db) (joinElim_sound hv href _),
    checkedQueryCtx_preserves (evalQuery db) (sjTablePullout_sound m db hv _),
    checkedQueryCtx_preserves (evalQuery db) (minimizePkGroupBy_sound hv _),
    checkedQueryCtx_preserves (evalQuery db) (groupByElim_sound hv _),
    checkedQueryCtx_preserves (evalQuery db) (dropConstGroupByKeys_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (aggScalarMerge_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (aggReduceFunctions_sound m db hv hnn _),
    checkedQueryCtx_preserves (evalQuery db) (edgeBindElide_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (pruneDerivedCols_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (leftJoinPushdown_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (outerToInner_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (casePredicateInvert_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (projExprPushdown_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (singleRowValuesInline_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (derivedFlatten_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (reachCountDistinct_sound hv _),
    checkedQueryCtx_preserves (evalQuery db) (winCountNonNull_sound m db hnn _),
    checkedQueryCtx_preserves (evalQuery db) (windowRewrite_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (delimElim_sound m db hv _),
    checkedQueryCtx_preserves (evalQuery db) (decorrelateAll_sound db _ _),
    checkedQueryCtx_preserves (evalQuery db) (existsLateralRewrite_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (minDepthToReach_sound db _),
    checkedQueryCtx_preserves (evalQuery db) (reachDirection_sound hv href _ _),
    checkedQueryCtx_preserves (evalQuery db) (reachExistsExt_sound hv _),
    checkedQueryCtx_preserves (evalQuery db) (reachExists_sound hv _),
    checkedQueryCtx_preserves (evalQuery db)
      (recTrailReduceSql_sound (hasNonChainable_of_validDb hv) _)]

theorem optimizeWithContext_outputNames (ctx : OutputContext) (m : Mapping) (choice : PlanChoice)
    (q : Query) : (optimizeWithContext ctx m choice q).outputNames = q.outputNames := by
  simp only [optimizeWithContext]
  rw [checkedQueryCtx_preserves Select.outputNames (joinOrderExists_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (joinOrderCount_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (dedupFilter_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (optimizeSql_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (reorderPredicatesWith_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (outerReorderExists_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (limitBeforeCount_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (sortElim_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (setOpJoinDistribute_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (setOpFilterPush_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (setOpFlatten_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (emptyPrune_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (rangeMerge_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (batch810Passes_outputNames m _),
    checkedQueryCtx_preserves Select.outputNames (batch67Passes_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (caseSimplify_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (constFold_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (notNullFold_outputNames m _),
    checkedQueryCtx_preserves Select.outputNames (constFold_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (constProp_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (joinPredDerive_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (aggPullup_outputNames m _),
    checkedQueryCtx_preserves Select.outputNames (triadicProbe_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (semiJoinReduce_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (unionDistinctElim_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (constTableDistinctElim_outputNames m _),
    checkedQueryCtx_preserves Select.outputNames (distinctElim_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (optionalElimForMapping_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (joinElimCount_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (leftJoinSelfJoinElim_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (selfJoinElim_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (leftJoinElim_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (joinElim_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (sjTablePullout_outputNames m _),
    checkedQueryCtx_preserves Select.outputNames (minimizePkGroupBy_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (groupByElim_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (dropConstGroupByKeys_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (aggScalarMerge_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (aggReduceFunctions_outputNames m _),
    checkedQueryCtx_preserves Select.outputNames (edgeBindElide_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (pruneDerivedCols_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (leftJoinPushdown_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (outerToInner_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (casePredicateInvert_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (projExprPushdown_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (singleRowValuesInline_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (derivedFlatten_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (reachCountDistinct_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (winCountNonNull_outputNames m _),
    checkedQueryCtx_preserves Select.outputNames (windowRewrite_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (delimElim_outputNames m _),
    checkedQueryCtx_preserves Select.outputNames (decorrelateAll_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (existsLateralRewrite_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (minDepthToReach_outputNames _),
    checkedQueryCtx_preserves Select.outputNames (reachDirection_outputNames _ _ _),
    checkedQueryCtx_preserves Select.outputNames (reachExistsExt_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (reachExists_outputNames _ _),
    checkedQueryCtx_preserves Select.outputNames (recTrailReduceSql_outputNames _ _)]

theorem checkOutput_optimizeWithContext {ctx : OutputContext} {m : Mapping} {choice : PlanChoice}
    {q : Query} (h : checkOutput ctx q = .ok ()) :
    checkOutput ctx (optimizeWithContext ctx m choice q) = .ok () := by
  simp only [optimizeWithContext]
  repeat apply checkOutput_checkedQueryCtx
  exact h

/-- Decorrelate joins, eliminate redundant joins, reduce degenerate trails, and
simplify filters. `choice` picks among plans already proved equivalent, so it
affects only cost: every theorem below holds for every `choice`. -/
def optimizeWith (m : Mapping) (choice : PlanChoice) (q : Query) : Query :=
  let r2 := reachExistsChecked m (recTrailReduceChecked m (unchainedTrails m) q)
  let r2e := checkedQuery m r2 (reachExistsExt m r2)
  let shaped := reachDirectionChecked m choice.reach r2e
  let sp := checkedQuery m shaped (minDepthToReach shaped)
  let exl := checkedQuery m sp (existsLateralRewrite sp)
  let dec := decorrelateChecked m choice.magic exl
  let dle := checkedQuery m dec (delimElim m dec)
  let wr := checkedQuery m dle (windowRewrite dle)
  let wcn := checkedQuery m wr (winCountNonNull m wr)
  let rcd := checkedQuery m wcn (reachCountDistinct m wcn)
  let df := checkedQuery m rcd (derivedFlatten rcd)
  let srv := checkedQuery m df (singleRowValuesInline df)
  let pep := checkedQuery m srv (projExprPushdown srv)
  let ci := checkedQuery m pep (casePredicateInvert pep)
  let o2i := checkedQuery m ci (outerToInner ci)
  let ljp := checkedQuery m o2i (leftJoinPushdown o2i)
  let cp1 := checkedQuery m ljp (pruneDerivedCols ljp)
  let ebe := checkedQuery m cp1 (edgeBindElide cp1)
  let arf := checkedQuery m ebe (aggReduceFunctions m ebe)
  let asm := checkedQuery m arf (aggScalarMerge arf)
  let gb0 := checkedQuery m asm (dropConstGroupByKeys asm)
  let gb0b := checkedQuery m gb0 (groupByElim m gb0)
  let gb1 := checkedQuery m gb0b (minimizePkGroupBy m gb0b)
  let sjp := checkedQuery m gb1 (sjTablePullout m gb1)
  let joins := joinElimChecked m sjp
  let joins := checkedQuery m joins (leftJoinElim m joins)
  let joins := checkedQuery m joins (selfJoinElim m joins)
  let joins := checkedQuery m joins (leftJoinSelfJoinElim m joins)
  let joins := checkedQuery m joins (joinElimCount m joins)
  let oe := optionalElimChecked m joins
  let de := checkedQuery m oe (distinctElim m oe)
  let ctd := checkedQuery m de (constTableDistinctElim m de)
  let ude := checkedQuery m ctd (unionDistinctElim m ctd)
  let sjr := checkedQuery m ude (semiJoinReduce ude)
  let tp := checkedQuery m sjr (triadicProbe sjr)
  let ap := checkedQuery m tp (aggPullup m tp)
  let jd := checkedQuery m ap (joinPredDerive ap)
  let cp := checkedQuery m jd (constProp jd)
  let cf1 := checkedQuery m cp (constFold cp)
  let nn := checkedQuery m cf1 (notNullFold m cf1)
  let cf := checkedQuery m nn (constFold nn)
  let cs := checkedQuery m cf (caseSimplify cf)
  let b67 := checkedQuery m cs (batch67Passes cs)
  let b810 := checkedQuery m b67 (batch810Passes m b67)
  let rm := checkedQuery m b810 (rangeMerge b810)
  let ep := checkedQuery m rm (emptyPrune rm)
  let sf := checkedQuery m ep (setOpFlatten ep)
  let sfp := checkedQuery m sf (setOpFilterPush sf)
  let sjd := checkedQuery m sfp (setOpJoinDistribute sfp)
  let se := checkedQuery m sjd (sortElim sjd)
  let lbc := checkedQuery m se (limitBeforeCount se)
  let ore := checkedQuery m lbc (outerReorderExists lbc)
  let rp := checkedQuery m ore (reorderPredicatesWith choice.predScore ore)
  let simplified := optimizeSql rp
  let deduped := checkedQuery m simplified (dedupFilter simplified)
  let ordered := checkedQuery m deduped (joinOrderCount choice.join deduped)
  checkedQuery m ordered (joinOrderExists choice.join ordered)

set_option maxRecDepth 2000 in
/-- **`optimizeWith_correct`**: the full SQL optimizer preserves rows, multiplicities
and order on every valid database satisfying referential integrity, whatever
`choice` decides. -/
theorem optimizeWith_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (choice : PlanChoice) (q : Query) :
    evalQuery db (optimizeWith m choice q) = evalQuery db q := by
  rw [optimizeWith,
    checkedQuery_preserves (evalQuery db) (joinOrderExists_sound db _ _),
    checkedQuery_preserves (evalQuery db) (joinOrderCount_sound db _ _),
    checkedQuery_preserves (evalQuery db) (dedupFilter_sound db _),
    optimization_correct,
    checkedQuery_preserves (evalQuery db) (reorderPredicatesWith_sound _ db _),
    checkedQuery_preserves (evalQuery db) (outerReorderExists_sound db _),
    checkedQuery_preserves (evalQuery db) (limitBeforeCount_sound db _),
    checkedQuery_preserves (evalQuery db) (sortElim_sound db _),
    checkedQuery_preserves (evalQuery db) (setOpJoinDistribute_sound db _),
    checkedQuery_preserves (evalQuery db) (setOpFilterPush_sound db _),
    checkedQuery_preserves (evalQuery db) (setOpFlatten_sound db _),
    checkedQuery_preserves (evalQuery db) (emptyPrune_sound db _),
    checkedQuery_preserves (evalQuery db) (rangeMerge_sound db _),
    checkedQuery_preserves (evalQuery db) (batch810Passes_sound m db hv hnn _),
    checkedQuery_preserves (evalQuery db) (batch67Passes_sound db _),
    checkedQuery_preserves (evalQuery db) (caseSimplify_sound db _),
    checkedQuery_preserves (evalQuery db) (constFold_sound db _),
    checkedQuery_preserves (evalQuery db) (notNullFold_sound m db hnn _),
    checkedQuery_preserves (evalQuery db) (constFold_sound db _),
    checkedQuery_preserves (evalQuery db) (constProp_sound db _),
    checkedQuery_preserves (evalQuery db) (joinPredDerive_sound db _),
    checkedQuery_preserves (evalQuery db) (aggPullup_sound m db hv _),
    checkedQuery_preserves (evalQuery db) (triadicProbe_sound db _),
    checkedQuery_preserves (evalQuery db) (semiJoinReduce_sound db _),
    checkedQuery_preserves (evalQuery db) (unionDistinctElim_sound hv _),
    checkedQuery_preserves (evalQuery db) (constTableDistinctElim_sound m db hv _),
    checkedQuery_preserves (evalQuery db) (distinctElim_sound hv _),
    optionalElimChecked_correct m db hv,
    checkedQuery_preserves (evalQuery db) (joinElimCount_sound hv href _),
    checkedQuery_preserves (evalQuery db) (leftJoinSelfJoinElim_sound hv _),
    checkedQuery_preserves (evalQuery db) (selfJoinElim_sound hv _),
    checkedQuery_preserves (evalQuery db) (leftJoinElim_sound hv href _),
    joinElimChecked_correct m db hv href,
    checkedQuery_preserves (evalQuery db) (sjTablePullout_sound m db hv _),
    checkedQuery_preserves (evalQuery db) (minimizePkGroupBy_sound hv _),
    checkedQuery_preserves (evalQuery db) (groupByElim_sound hv _),
    checkedQuery_preserves (evalQuery db) (dropConstGroupByKeys_sound db _),
    checkedQuery_preserves (evalQuery db) (aggScalarMerge_sound db _),
    checkedQuery_preserves (evalQuery db) (aggReduceFunctions_sound m db hv hnn _),
    checkedQuery_preserves (evalQuery db) (edgeBindElide_sound db _),
    checkedQuery_preserves (evalQuery db) (pruneDerivedCols_sound db _),
    checkedQuery_preserves (evalQuery db) (leftJoinPushdown_sound db _),
    checkedQuery_preserves (evalQuery db) (outerToInner_sound db _),
    checkedQuery_preserves (evalQuery db) (casePredicateInvert_sound db _),
    checkedQuery_preserves (evalQuery db) (projExprPushdown_sound db _),
    checkedQuery_preserves (evalQuery db) (singleRowValuesInline_sound db _),
    checkedQuery_preserves (evalQuery db) (derivedFlatten_sound db _),
    checkedQuery_preserves (evalQuery db) (reachCountDistinct_sound hv _),
    checkedQuery_preserves (evalQuery db) (winCountNonNull_sound m db hnn _),
    checkedQuery_preserves (evalQuery db) (windowRewrite_sound db _),
    checkedQuery_preserves (evalQuery db) (delimElim_sound m db hv _),
    decorrelateChecked_correct,
    checkedQuery_preserves (evalQuery db) (existsLateralRewrite_sound db _),
    checkedQuery_preserves (evalQuery db) (minDepthToReach_sound db _),
    reachDirectionChecked_correct m db hv href,
    checkedQuery_preserves (evalQuery db) (reachExistsExt_sound hv _),
    reachExistsChecked_correct m db hv,
    recTrailReduceChecked_correct m db _ (hasNonChainable_of_validDb hv)]

theorem optimizeWith_outputNames (m : Mapping) (choice : PlanChoice) (q : Query) :
    (optimizeWith m choice q).outputNames = q.outputNames := by
  rw [optimizeWith,
    checkedQuery_preserves Select.outputNames (joinOrderExists_outputNames _ _),
    checkedQuery_preserves Select.outputNames (joinOrderCount_outputNames _ _),
    checkedQuery_preserves Select.outputNames (dedupFilter_outputNames _),
    optimizeSql_outputNames,
    checkedQuery_preserves Select.outputNames (reorderPredicatesWith_outputNames _ _),
    checkedQuery_preserves Select.outputNames (outerReorderExists_outputNames _),
    checkedQuery_preserves Select.outputNames (limitBeforeCount_outputNames _),
    checkedQuery_preserves Select.outputNames (sortElim_outputNames _),
    checkedQuery_preserves Select.outputNames (setOpJoinDistribute_outputNames _),
    checkedQuery_preserves Select.outputNames (setOpFilterPush_outputNames _),
    checkedQuery_preserves Select.outputNames (setOpFlatten_outputNames _),
    checkedQuery_preserves Select.outputNames (emptyPrune_outputNames _),
    checkedQuery_preserves Select.outputNames (rangeMerge_outputNames _),
    checkedQuery_preserves Select.outputNames (batch810Passes_outputNames m _),
    checkedQuery_preserves Select.outputNames (batch67Passes_outputNames _),
    checkedQuery_preserves Select.outputNames (caseSimplify_outputNames _),
    checkedQuery_preserves Select.outputNames (constFold_outputNames _),
    checkedQuery_preserves Select.outputNames (notNullFold_outputNames m _),
    checkedQuery_preserves Select.outputNames (constFold_outputNames _),
    checkedQuery_preserves Select.outputNames (constProp_outputNames _),
    checkedQuery_preserves Select.outputNames (joinPredDerive_outputNames _),
    checkedQuery_preserves Select.outputNames (aggPullup_outputNames m _),
    checkedQuery_preserves Select.outputNames (triadicProbe_outputNames _),
    checkedQuery_preserves Select.outputNames (semiJoinReduce_outputNames _),
    checkedQuery_preserves Select.outputNames (unionDistinctElim_outputNames _ _),
    checkedQuery_preserves Select.outputNames (constTableDistinctElim_outputNames m _),
    checkedQuery_preserves Select.outputNames (distinctElim_outputNames _ _),
    optionalElimChecked_outputNames,
    checkedQuery_preserves Select.outputNames (joinElimCount_outputNames _ _),
    checkedQuery_preserves Select.outputNames (leftJoinSelfJoinElim_outputNames _ _),
    checkedQuery_preserves Select.outputNames (selfJoinElim_outputNames _ _),
    checkedQuery_preserves Select.outputNames (leftJoinElim_outputNames _ _),
    joinElimChecked_outputNames,
    checkedQuery_preserves Select.outputNames (sjTablePullout_outputNames m _),
    checkedQuery_preserves Select.outputNames (minimizePkGroupBy_outputNames _ _),
    checkedQuery_preserves Select.outputNames (groupByElim_outputNames _ _),
    checkedQuery_preserves Select.outputNames (dropConstGroupByKeys_outputNames _),
    checkedQuery_preserves Select.outputNames (aggScalarMerge_outputNames _),
    checkedQuery_preserves Select.outputNames (aggReduceFunctions_outputNames m _),
    checkedQuery_preserves Select.outputNames (edgeBindElide_outputNames _),
    checkedQuery_preserves Select.outputNames (pruneDerivedCols_outputNames _),
    checkedQuery_preserves Select.outputNames (leftJoinPushdown_outputNames _),
    checkedQuery_preserves Select.outputNames (outerToInner_outputNames _),
    checkedQuery_preserves Select.outputNames (casePredicateInvert_outputNames _),
    checkedQuery_preserves Select.outputNames (projExprPushdown_outputNames _),
    checkedQuery_preserves Select.outputNames (singleRowValuesInline_outputNames _),
    checkedQuery_preserves Select.outputNames (derivedFlatten_outputNames _),
    checkedQuery_preserves Select.outputNames (reachCountDistinct_outputNames _ _),
    checkedQuery_preserves Select.outputNames (winCountNonNull_outputNames m _),
    checkedQuery_preserves Select.outputNames (windowRewrite_outputNames _),
    checkedQuery_preserves Select.outputNames (delimElim_outputNames m _),
    decorrelateChecked_outputNames,
    checkedQuery_preserves Select.outputNames (existsLateralRewrite_outputNames _),
    checkedQuery_preserves Select.outputNames (minDepthToReach_outputNames _),
    reachDirectionChecked_outputNames,
    checkedQuery_preserves Select.outputNames (reachExistsExt_outputNames _ _),
    reachExistsChecked_outputNames,
    recTrailReduceChecked_outputNames]

theorem ResultContract_optimizeWith {m : Mapping} {choice : PlanChoice} {q : Query}
    (h : ResultContract m q) : ResultContract m (optimizeWith m choice q) := by
  unfold optimizeWith
  apply ResultContract_checkedQuery
  apply ResultContract_checkedQuery
  apply ResultContract_checkedQuery
  apply ResultContract_optimize
  repeat apply ResultContract_checkedQuery
  exact h

/-- The optimizer without statistics: reachability runs forward and every
eligible trail is seeded set-at-a-time. -/
def optimizeFor (m : Mapping) (q : Query) : Query :=
  optimizeWith m {} q

/-- Certified SQL-to-SQL optimizer without the Cypher-only `checkOutput` gate,
for plain PostgreSQL SQL workloads rendered by `PlainPg.render` (which support
PostgreSQL-native functions, `$N` parameters, and `CAST`). -/
def optimizeUnchecked (m : Mapping) (choice : PlanChoice := {}) (q : Query) : Query :=
  let r1 := recTrailReduceSql (unchainedTrails m) q
  let r2 := reachExists m r1
  let r2e := reachExistsExt m r2
  let shaped := reachDirection m choice.reach r2e
  let sp := minDepthToReach shaped
  let dec := decorrelateAll choice.magic sp
  let wr := windowRewrite dec
  let rcd := reachCountDistinct m wr
  let df := derivedFlatten rcd
  let ci := casePredicateInvert df
  let o2i := outerToInner ci
  let ljp := leftJoinPushdown o2i
  let cp1 := pruneDerivedCols ljp
  let gb0 := dropConstGroupByKeys cp1
  let gb0b := groupByElim m gb0
  let gb1 := minimizePkGroupBy m gb0b
  let je1 := joinElim m gb1
  let je1a := leftJoinElim m je1
  let je1b := selfJoinElim m je1a
  let je2 := joinElimCount m je1b
  let oe := optionalElimForMapping m je2
  let de := distinctElim m oe
  let ude := unionDistinctElim m de
  let sjr := semiJoinReduce ude
  let cp := constProp sjr
  let cf1 := constFold cp
  let nn := notNullFold m cf1
  let cf := constFold nn
  let cs := caseSimplify cf
  let rm := rangeMerge cs
  let ep := emptyPrune rm
  let sf := setOpFlatten ep
  let se := sortElim sf
  let rp := reorderPredicatesWith choice.predScore se
  let simplified := optimizeSql rp
  let cnt := joinOrderCount choice.join simplified
  joinOrderExists choice.join cnt

theorem optimizeUnchecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db) (choice : PlanChoice) (q : Query) :
    evalQuery db (optimizeUnchecked m choice q) = evalQuery db q := by
  simp only [optimizeUnchecked]
  rw [joinOrderExists_sound db _ _,
    joinOrderCount_sound db _ _,
    optimization_correct db _,
    reorderPredicatesWith_sound _ db _,
    sortElim_sound db _,
    setOpFlatten_sound db _,
    emptyPrune_sound db _,
    rangeMerge_sound db _,
    caseSimplify_sound db _,
    constFold_sound db _,
    notNullFold_sound m db hnn _,
    constFold_sound db _,
    constProp_sound db _,
    semiJoinReduce_sound db _,
    unionDistinctElim_sound hv _,
    distinctElim_sound hv _,
    optionalElimForMapping_sound hv _,
    joinElimCount_sound hv href _,
    selfJoinElim_sound hv _,
    leftJoinElim_sound hv href _,
    joinElim_sound hv href _,
    minimizePkGroupBy_sound hv _,
    groupByElim_sound hv _,
    dropConstGroupByKeys_sound db _,
    pruneDerivedCols_sound db _,
    leftJoinPushdown_sound db _,
    outerToInner_sound db _,
    casePredicateInvert_sound db _,
    derivedFlatten_sound db _,
    reachCountDistinct_sound hv _,
    windowRewrite_sound db _,
    decorrelateAll_sound db _ _,
    minDepthToReach_sound db _,
    reachDirection_sound hv href _ _,
    reachExistsExt_sound hv _,
    reachExists_sound hv _,
    recTrailReduceSql_sound (hasNonChainable_of_validDb hv) _]

theorem optimizeUnchecked_outputNames (m : Mapping) (choice : PlanChoice) (q : Query) :
    (optimizeUnchecked m choice q).outputNames = q.outputNames := by
  simp only [optimizeUnchecked]
  rw [joinOrderExists_outputNames, joinOrderCount_outputNames, optimizeSql_outputNames,
    reorderPredicatesWith_outputNames, sortElim_outputNames, setOpFlatten_outputNames,
    emptyPrune_outputNames, rangeMerge_outputNames, caseSimplify_outputNames,
    constFold_outputNames, notNullFold_outputNames, constFold_outputNames,
    constProp_outputNames, semiJoinReduce_outputNames, unionDistinctElim_outputNames,
    distinctElim_outputNames, optionalElimForMapping_outputNames, joinElimCount_outputNames,
    selfJoinElim_outputNames, leftJoinElim_outputNames, joinElim_outputNames,
    minimizePkGroupBy_outputNames, groupByElim_outputNames, dropConstGroupByKeys_outputNames,
    pruneDerivedCols_outputNames, leftJoinPushdown_outputNames, outerToInner_outputNames,
    casePredicateInvert_outputNames, derivedFlatten_outputNames, reachCountDistinct_outputNames,
    windowRewrite_outputNames, decorrelateAll_outputNames, minDepthToReach_outputNames,
    reachDirection_outputNames, reachExistsExt_outputNames, reachExists_outputNames,
    recTrailReduceSql_outputNames]

theorem optimizeFor_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db) (q : Query) :
    evalQuery db (optimizeFor m q) = evalQuery db q :=
  optimizeWith_correct m db hv href hnn _ q

theorem optimizeFor_outputNames (m : Mapping) (q : Query) :
    (optimizeFor m q).outputNames = q.outputNames :=
  optimizeWith_outputNames m _ q

theorem ResultContract_optimizeFor {m : Mapping} {q : Query} (h : ResultContract m q) :
    ResultContract m (optimizeFor m q) :=
  ResultContract_optimizeWith h

end CypherLean.Sql
