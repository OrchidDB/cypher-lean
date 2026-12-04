import CypherLean.Proof.OptionalWitness
import CypherLean.Proof.HopExample

/-!
# Where the OPTIONAL MATCH predicate goes (a concrete check)

Persons 1 (name 10), 2 (name 20), 3 (name 30). `KNOWS`: two parallel rows
1 → 2, and 3 → 1.

    MATCH (a:Person) OPTIONAL MATCH (a)-[:KNOWS]->(b:Person) WHERE b.name = 20 RETURN b.name

keeps every person: 1 twice (one row per parallel relationship), and 2 and 3
once each with NULL. Moving `WHERE b.name = 20` after the OPTIONAL MATCH keeps
only person 1's two rows. `unmatched` is 2 (persons 2 and 3), which accounts
for the difference, as `filter_moved_sql` predicts.
-/

namespace CypherLean.OptionalExample

open GraphIR HopExample

def db : Tables Val := fun t =>
  if t = "person" then [personRow 1 10, personRow 2 20, personRow 3 30]
  else if t = "knows" then [knowsRow 100 1 2, knowsRow 101 1 2, knowsRow 102 3 1]
  else []

def left : Node := .graphNodeScan "g" "a" (.allOf ["Person"])
def cond : Expr := propCmpLit "cypher_eq" "b" "name" (.int 20)

def inner : Plan := optPlan policy left "g" "a" "b" .out (.allOf ["KNOWS"]) (.allOf ["Person"]) (some cond) "name" "name"
def outer : Plan := optAfterPlan policy left "g" "a" "b" .out (.allOf ["KNOWS"]) (.allOf ["Person"]) cond "name" "name"

def G : PGraph Val := graphOf mapping db

/-- Inside: one row per parallel relationship for person 1, one NULL row each for 2 and 3. -/
theorem inner_rows :
    run G inner = some [[("name", .scalar (.i 20))], [("name", .scalar (.i 20))], [("name", .null)], [("name", .null)]] := by
  rfl

/-- After: the NULL rows are filtered away. -/
theorem outer_rows : run G outer = some [[("name", .scalar (.i 20))], [("name", .scalar (.i 20))]] := by
  rfl

def f : Den Val := fun r => cmpG .eq (readProp (r "b") "name") (ofCell (Scalar.ofLit (.int 20)))

theorem two_unmatched :
    unmatched G .out (.allOf ["KNOWS"]) (.allOf ["Person"]) f "a" "b"
      ((G.nodes.filter fun n => labelMatch (.allOf ["Person"]) n.label).map fun n => setB emptyRow "a" (.node n)) = 2 := by
  decide +kernel

theorem valid : ValidDb mapping db := by
  simp only [ValidDb, EdgeShape, mapping, person, knows, db, List.mem_cons, List.mem_singleton, forall_eq_or_imp,
    forall_eq, List.not_mem_nil, List.pairwise_cons, List.Pairwise.nil, List.map_cons, List.map_nil,
    if_true, if_false]
  simp (config := {decide := true}) [personRow, knowsRow]

/-- Any SQL the lowerer emits for the two placements differs by exactly two rows on this database. -/
theorem sql_differs_by_two {qi qo : Sql.Query} (hqi : lowerPlan mapping inner = .ok qi)
    (hqo : lowerPlan mapping outer = .ok qo) :
    (Sql.evalQuery db qi).length = (Sql.evalQuery db qo).length + 2 := by
  obtain ⟨ls, hl, hlen⟩ := filter_moved_sql valid left (.inl rfl) (denote_propCmpLit (op := .eq) rfl "b" "name" (.int 20))
    (propCmpLit_readsOnly .eq "a" "b" "name" (.int 20)) (propCmpLit_nullRejecting .eq "b" "name" (.int 20)) hqi hqo
  have : ls = (G.nodes.filter fun n => labelMatch (.allOf ["Person"]) n.label).map fun n => setB emptyRow "a" (.node n) := by
    simp only [eval, left] at hl
    exact (Option.some.inj hl).symm
  rw [hlen, this]
  exact congrArg ((Sql.evalQuery db qo).length + ·) two_unmatched

-- Both placements are accepted by the lowerer (evaluated at build time; `lowerExpr`
-- is well-founded, so the kernel does not unfold it) and give 4 and 2 SQL rows.
#eval show IO Unit from do
  match lowerPlan mapping inner, lowerPlan mapping outer with
  | .ok qi, .ok qo =>
    unless (Sql.evalQuery db qi).length == 4 && (Sql.evalQuery db qo).length == 2 do
      throw (IO.userError "unexpected SQL row counts")
  | _, _ => throw (IO.userError "the lowerer rejected a placement")

end CypherLean.OptionalExample
