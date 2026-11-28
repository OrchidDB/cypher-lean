import CypherLean.Postgres
import CypherLean.Simplify

/-!
# Why validity is not enough

A hop condition of an optional match belongs in the LEFT JOIN's `ON`
clause. Moving it to `WHERE` gives SQL that the PostgreSQL model accepts with
the same output schema, yet on a one-row database it drops the unmatched seed
that the `ON` placement keeps. A validity check accepts both; only the
preservation theorem (`lowerPlan_correct`) tells them apart.
-/

namespace CypherLean.Placement

open Sql GraphIR

instance : Scalar Int where
  ofLit
    | .int i => some i
    | _ => none

def catalog : List Table :=
  [⟨"s", [⟨"k", .int64, false⟩]⟩, ⟨"t", [⟨"k", .int64, false⟩, ⟨"v", .int64, true⟩]⟩]

/-- One seed row `k = 1`; no target rows. -/
def db : Tables Int := fun name => if name = "s" then [fun c => if c = "k" then some 1 else none] else []

def keys : Sql.Expr := .eq (.col "seed" "k") (.col "target" "k")
def cond : Sql.Expr := .eq (.col "target" "v") (.lit (.int 5))
def out : List Item := [⟨.col "seed" "k", "k"⟩, ⟨.col "target" "v", "v"⟩]

def inOn : Query := ⟨false, out, .join .left (.table "s" "seed") (.table "t" "target") (.and keys cond), none⟩
def inWhere : Query := ⟨false, out, .join .left (.table "s" "seed") (.table "t" "target") keys, some cond⟩

theorem both_valid :
    Pg.checkQuery catalog inOn = .ok [("k", .int64), ("v", .int64)] ∧
    Pg.checkQuery catalog inWhere = .ok [("k", .int64), ("v", .int64)] := by
  constructor <;> rfl

theorem on_keeps_unmatched_seed : results db inOn = [[("k", some 1), ("v", none)]] := by
  rfl

theorem where_drops_unmatched_seed : results db inWhere = [] := by
  rfl

theorem placement_matters : results db inOn ≠ results db inWhere := by
  rw [on_keeps_unmatched_seed, where_drops_unmatched_seed]; simp

end CypherLean.Placement
