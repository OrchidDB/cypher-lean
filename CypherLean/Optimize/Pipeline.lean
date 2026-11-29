import CypherLean.Optimize.Rewrite
import CypherLean.Optimize.Decorrelate
import CypherLean.Optimize.CountDecorrelate
import CypherLean.Optimize.PullupDecorrelate
import CypherLean.Optimize.UnionPullup
import CypherLean.Optimize.MagicSets
import CypherLean.Optimize.JoinElim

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

/-- All verified LATERAL decorrelation and recursive predicate pushdown passes. -/
def decorrelateAll (q : Query) : Query :=
  magicSets (decorrelateSql (recPushdown (unionPullup (pullupDecorrelate (countDecorrelate q)))))

theorem decorrelateAll_sound {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) (q : Query) :
    evalQuery db (decorrelateAll q) = evalQuery db q := by
  rw [decorrelateAll, magicSets_sound, decorrelateSql_sound, recPushdown_sound, unionPullup_sound,
    pullupDecorrelate_sound, countDecorrelate_sound]

theorem decorrelateAll_outputNames (q : Query) : (decorrelateAll q).outputNames = q.outputNames := by
  rw [decorrelateAll, magicSets_outputNames, decorrelateSql_outputNames, recPushdown_outputNames, unionPullup_outputNames,
    pullupDecorrelate_outputNames, countDecorrelate_outputNames]

/-- Decorrelate, keeping the result only when it passes the output checker. -/
def decorrelateChecked (m : Mapping) (q : Query) : Query :=
  match checkOutput m (decorrelateAll q) with
  | .ok () => decorrelateAll q
  | .error _ => q

theorem decorrelateChecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (q : Query) :
    evalQuery db (decorrelateChecked m q) = evalQuery db q := by
  unfold decorrelateChecked
  split
  · exact decorrelateAll_sound db q
  · rfl

theorem decorrelateChecked_outputNames (m : Mapping) (q : Query) :
    (decorrelateChecked m q).outputNames = q.outputNames := by
  unfold decorrelateChecked
  split
  · exact decorrelateAll_outputNames q
  · rfl

theorem ResultContract_decorrelateChecked {m : Mapping} {q : Query} (h : ResultContract m q) :
    ResultContract m (decorrelateChecked m q) := by
  unfold decorrelateChecked
  split
  · rename_i hc; exact checkOutput_sound _ hc
  · exact h

/-- Eliminate redundant PK-FK node joins, keeping the result only when it passes `checkOutput m`. -/
def joinElimChecked (m : Mapping) (q : Query) : Query :=
  match checkOutput m (joinElim m q) with
  | .ok () => joinElim m q
  | .error _ => q

theorem joinElimChecked_correct {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (hv : ValidDb m db) (href : RefIntegrity m db) (q : Query) :
    evalQuery db (joinElimChecked m q) = evalQuery db q := by
  unfold joinElimChecked
  split
  · exact joinElim_sound hv href q
  · rfl

theorem joinElimChecked_outputNames (m : Mapping) (q : Query) :
    (joinElimChecked m q).outputNames = q.outputNames := by
  unfold joinElimChecked
  split
  · exact joinElim_outputNames m q
  · rfl

theorem ResultContract_joinElimChecked {m : Mapping} {q : Query} (h : ResultContract m q) :
    ResultContract m (joinElimChecked m q) := by
  unfold joinElimChecked
  split
  · rename_i hc; exact checkOutput_sound _ hc
  · exact h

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
