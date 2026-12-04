import CypherLean.Optimize.Passes
import CypherLean.Optimize.Rewrite
import CypherLean.Optimize.Decorrelate
import CypherLean.Optimize.CountDecorrelate
import CypherLean.Optimize.PullupDecorrelate
import CypherLean.Optimize.UnionPullup
import CypherLean.Optimize.MagicSets
import CypherLean.Optimize.JoinElim
import CypherLean.Optimize.OuterToInner
import CypherLean.Optimize.ExistsSemijoin
import CypherLean.Optimize.ReachExists
import CypherLean.Optimize.SchemaShapes
import CypherLean.Optimize.ReachDirection

/-!
# The certified SQL optimization pipeline

`optimizeFor m q` is what the compiler emits after lowering:

0. `recTrailReduceChecked m (unchainedTrails m)` replaces trails over relationship
   tables declared `unchained` with a one-hop join or an empty table, and
   `reachExistsChecked m`: an `EXISTS` subquery that only asks whether a node key
   is reachable by an unbounded trail becomes deduplicated reachability
   (`reachExists`, proved exact on valid databases by `reachExists_sound`), and
   `reachDirectionChecked m choose` asks such a reachability backwards from the
   bound target when `choose` prefers it (`reachDirection_sound`, for every `choose`);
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
4. `optimizeSql`: the derivation-emitting filter simplifier (`optimization_correct`).

All steps preserve rows, multiplicities and order on valid databases satisfying referential integrity, the declared
output column names, and `ResultContract m`.
-/

namespace CypherLean.Sql

open CypherLean

/-! ## Decorrelation with a re-checked output contract -/

/-- All verified LATERAL decorrelation, filtered outer-to-inner join conversion,
and recursive predicate pushdown passes. -/
def decorrelateAll (q : Query) : Query :=
  existsSemijoin (outerToInner (magicSets (decorrelateSql (recPushdown (unionPullup (pullupDecorrelate (countDecorrelate q)))))))

theorem decorrelateAll_sound {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) (q : Query) :
    evalQuery db (decorrelateAll q) = evalQuery db q := by
  rw [decorrelateAll, existsSemijoin_sound, outerToInner_sound, magicSets_sound, decorrelateSql_sound, recPushdown_sound, unionPullup_sound,
    pullupDecorrelate_sound, countDecorrelate_sound]

theorem decorrelateAll_outputNames (q : Query) : (decorrelateAll q).outputNames = q.outputNames := by
  rw [decorrelateAll, existsSemijoin_outputNames, outerToInner_outputNames, magicSets_outputNames, decorrelateSql_outputNames, recPushdown_outputNames, unionPullup_outputNames,
    pullupDecorrelate_outputNames, countDecorrelate_outputNames]

/-- Decorrelate, keeping the result only when it passes the output checker. -/
def decorrelateChecked (m : Mapping) (q : Query) : Query :=
  checkedQuery m q (decorrelateAll q)

theorem decorrelateChecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (q : Query) :
    evalQuery db (decorrelateChecked m q) = evalQuery db q :=
  checkedQuery_preserves (evalQuery db) (decorrelateAll_sound db q)

theorem decorrelateChecked_outputNames (m : Mapping) (q : Query) :
    (decorrelateChecked m q).outputNames = q.outputNames :=
  checkedQuery_preserves Select.outputNames (decorrelateAll_outputNames q)

theorem ResultContract_decorrelateChecked {m : Mapping} {q : Query} (h : ResultContract m q) :
    ResultContract m (decorrelateChecked m q) :=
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

/-! ## The pipeline -/

/-- Decorrelate joins, eliminate redundant joins, reduce degenerate trails, and
simplify filters. `choose` picks among plans already proved equivalent, so it
affects only cost: every theorem below holds for every `choose`. -/
def optimizeWith (m : Mapping) (choose : ReachChooser) (q : Query) : Query :=
  let shaped := reachDirectionChecked m choose
    (reachExistsChecked m (recTrailReduceChecked m (unchainedTrails m) q))
  let joins := joinElimChecked m (decorrelateChecked m shaped)
  optimizeSql (optionalElimChecked m joins)

/-- **`optimizeWith_correct`**: the full SQL optimizer preserves rows, multiplicities
and order on every valid database satisfying referential integrity, whatever
`choose` decides. -/
theorem optimizeWith_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db)
    (choose : ReachChooser) (q : Query) :
    evalQuery db (optimizeWith m choose q) = evalQuery db q := by
  rw [optimizeWith, optimization_correct,
    optionalElimChecked_correct m db hv, joinElimChecked_correct m db hv href,
    decorrelateChecked_correct, reachDirectionChecked_correct m db hv href,
    reachExistsChecked_correct m db hv,
    recTrailReduceChecked_correct m db _ (hasNonChainable_of_validDb hv)]

theorem optimizeWith_outputNames (m : Mapping) (choose : ReachChooser) (q : Query) :
    (optimizeWith m choose q).outputNames = q.outputNames := by
  rw [optimizeWith, optimizeSql_outputNames,
    optionalElimChecked_outputNames, joinElimChecked_outputNames, decorrelateChecked_outputNames,
    reachDirectionChecked_outputNames, reachExistsChecked_outputNames,
    recTrailReduceChecked_outputNames]

theorem ResultContract_optimizeWith {m : Mapping} {choose : ReachChooser} {q : Query}
    (h : ResultContract m q) : ResultContract m (optimizeWith m choose q) :=
  ResultContract_optimize (ResultContract_optionalElimChecked (ResultContract_joinElimChecked
    (ResultContract_decorrelateChecked (ResultContract_reachDirectionChecked
      (ResultContract_reachExistsChecked (ResultContract_recTrailReduceChecked h))))))

/-- The default plan choice: every reachability runs forward. -/
def forwardReach : ReachChooser := fun _ _ _ _ _ => false

/-- The optimizer without statistics. -/
def optimizeFor (m : Mapping) (q : Query) : Query :=
  optimizeWith m forwardReach q

theorem optimizeFor_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    evalQuery db (optimizeFor m q) = evalQuery db q :=
  optimizeWith_correct m db hv href _ q

theorem optimizeFor_outputNames (m : Mapping) (q : Query) :
    (optimizeFor m q).outputNames = q.outputNames :=
  optimizeWith_outputNames m _ q

theorem ResultContract_optimizeFor {m : Mapping} {q : Query} (h : ResultContract m q) :
    ResultContract m (optimizeFor m q) :=
  ResultContract_optimizeWith h

end CypherLean.Sql
