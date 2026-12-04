import CypherLean.Proof.FilterSwap
import CypherLean.Proof.HopExample

/-!
# Swapping filters (a concrete check)

Persons 1 (name 10), 2 (name 20), 3 (name NULL). `KNOWS`: two parallel rows 1 → 2,
plus 1 → 3 and 2 → 1. The query is

    MATCH (a:Person)-[:KNOWS]->(b:Person) WHERE <c₁> WHERE <c₂> RETURN b.name

with `c₁ = b.name > 5` and `c₂ = a.name < 15`. Both filter orders give person 2's
name twice. The relationship to person 3 is dropped because `b.name > 5` is NULL
there, not FALSE.
-/

namespace CypherLean.FilterSwapExample

open GraphIR HopExample

def personRowN (id : Int) (name : Option Int) : Row Val := fun c =>
  if c = "id" then some (.i id) else if c = "name" then name.map .i else none

def db : Tables Val := fun t =>
  if t = "person" then [personRowN 1 (some 10), personRowN 2 (some 20), personRowN 3 none]
  else if t = "knows" then [knowsRow 100 1 2, knowsRow 101 1 2, knowsRow 102 1 3, knowsRow 103 2 1]
  else []

def hop : Node :=
  .graphExpand (hopSpec "g" "a" "b" .out (.allOf ["KNOWS"]) (.allOf ["Person"])) (.graphNodeScan "g" "a" (.allOf ["Person"]))

def c₁ : Expr := .call "cypher_gt" [.property "b" "name" .nullOnMissing, .lit (.int 5)]
def c₂ : Expr := .call "cypher_lt" [.property "a" "name" .nullOnMissing, .lit (.int 15)]

def C : NCtx := .project .replaceScope [⟨"name", .property "b" "name" .nullOnMissing⟩] .propagateError .hole

def before : Plan := ctxPlan policy ["name"] C (.graphFilter c₁ (.graphFilter c₂ hop))
def after : Plan := ctxPlan policy ["name"] C (.graphFilter c₂ (.graphFilter c₁ hop))

/-- The Graph IR result, duplicates included. -/
theorem before_rows : run (graphOf mapping db) before = some [[("name", .scalar (.i 20))], [("name", .scalar (.i 20))]] := by
  rfl

theorem valid : ValidDb mapping db := by
  simp only [ValidDb, EdgeShape, mapping, person, knows, db, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
    forall_eq, List.not_mem_nil, List.pairwise_cons, List.Pairwise.nil, List.map_cons, List.map_nil,
    if_true, if_false]
  simp (config := {decide := true}) [personRowN, knowsRow]

/-- Any SQL the lowerer emits for the two orders returns identical rows on this database. -/
theorem sql_same {q q' : Sql.Query} (hq : lowerPlan mapping before = .ok q) (hq' : lowerPlan mapping after = .ok q') :
    Sql.evalQuery db q = Sql.evalQuery db q' :=
  filter_swap_sql hq hq' valid

-- The lowerer accepts both orders, and their SQL returns the same two rows
-- (evaluated at build time; the kernel does not unfold `lowerExpr`).
#eval show IO Unit from do
  match lowerPlan mapping before, lowerPlan mapping after with
  | .ok q, .ok q' =>
    unless Sql.evalQuery db q == Sql.evalQuery db q' &&
        Sql.evalQuery db q == [[("name", some (.i 20))], [("name", some (.i 20))]] do
      throw (IO.userError "filter orders disagree")
  | _, _ => throw (IO.userError "the lowerer rejected a filter order")

end CypherLean.FilterSwapExample
