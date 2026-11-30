import CypherLean.Optimize.Rewrite
import CypherLean.Optimize.Decorrelate
import CypherLean.Optimize.CountDecorrelate
import CypherLean.Optimize.PullupDecorrelate
import CypherLean.Optimize.UnionPullup
import CypherLean.Optimize.MagicSets
import CypherLean.Optimize.JoinElim
import CypherLean.Optimize.OuterToInner
import CypherLean.Optimize.ExistsSemijoin

/-!
# The certified SQL optimization pipeline

`optimizeFor m q` is what the compiler emits after lowering:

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
2. `optimizeSql`: the derivation-emitting filter simplifier (`optimization_correct`).

All steps preserve rows, multiplicities and order on every database, the declared
output column names, and `ResultContract m`.
-/

namespace CypherLean.Sql

open CypherLean

/-! ## Output names are untouched by decorrelation -/

private theorem itemsDecorrelate_names (lvl : Nat) :
    ∀ its : List (Expr × String), (itemsDecorrelate lvl its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [itemsDecorrelate, itemsDecorrelate_names lvl rest]

theorem Select.decorrelate_outputNames (lvl : Nat) :
    ∀ q : Select, (q.decorrelate lvl).outputNames = q.outputNames
  | .mk .. => by simp [Select.decorrelate, Select.outputNames, itemsDecorrelate_names]
  | .unionAll .. => by simp [Select.decorrelate, Select.outputNames]

theorem decorrelateSql_outputNames (q : Query) : (decorrelateSql q).outputNames = q.outputNames :=
  Select.decorrelate_outputNames 0 q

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

private def checkedQuery (m : Mapping) (original candidate : Query) : Query :=
  match checkOutput m candidate with
  | .ok () => candidate
  | .error _ => original

private theorem checkedQuery_preserves {m : Mapping} {q candidate : Query} (f : Query → β)
    (h : f candidate = f q) : f (checkedQuery m q candidate) = f q := by
  unfold checkedQuery
  split
  · exact h
  · rfl

private theorem ResultContract_checkedQuery {m : Mapping} {q candidate : Query}
    (h : ResultContract m q) : ResultContract m (checkedQuery m q candidate) := by
  unfold checkedQuery
  split
  · exact checkOutput_sound _ (by assumption)
  · exact h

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

/-- Decorrelate `LATERAL` joins, eliminate redundant PK-FK joins, then simplify filters. -/
def optimizeFor (m : Mapping) (q : Query) : Query :=
  optimizeSql (joinElimChecked m (decorrelateChecked m q))

/-- **`optimizeFor_correct`**: the full SQL optimizer preserves rows, multiplicities
and order on every valid database satisfying referential integrity. -/
theorem optimizeFor_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    evalQuery db (optimizeFor m q) = evalQuery db q := by
  rw [optimizeFor, optimization_correct, joinElimChecked_correct m db hv href, decorrelateChecked_correct]

theorem optimizeFor_outputNames (m : Mapping) (q : Query) :
    (optimizeFor m q).outputNames = q.outputNames := by
  rw [optimizeFor, optimizeSql_outputNames, joinElimChecked_outputNames, decorrelateChecked_outputNames]

theorem ResultContract_optimizeFor {m : Mapping} {q : Query} (h : ResultContract m q) :
    ResultContract m (optimizeFor m q) :=
  ResultContract_optimize (ResultContract_joinElimChecked (ResultContract_decorrelateChecked h))

end CypherLean.Sql
