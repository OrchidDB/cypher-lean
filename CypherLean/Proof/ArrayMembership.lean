import CypherLean.Cypher.Value

/-! Native PostgreSQL array membership for scalar domains with matching equality. -/

namespace CypherLean.Cypher

open Value

/-- SQL ANY reduces the comparisons with three-valued OR. An empty array
starts with FALSE, even when the searched value is NULL. -/
def anyTruth : List Truth → Truth
  | [] => some false
  | t :: ts => or3 t (anyTruth ts)

theorem anyTruth_eq_membership (ts : List Truth) :
    anyTruth ts =
      if ts.contains (some true) then some true
      else if ts.contains none then none else some false := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [anyTruth, ih, List.contains_cons]
    cases hhit : ts.contains (some true) <;> cases hnull : ts.contains none <;>
      rcases t with _ | (_ | _) <;> simp [hhit, hnull, or3]

/-- For an element type whose SQL comparisons implement Cypher equality, native
array ANY has exactly the Cypher result, including a NULL array. -/
theorem nativeArrayMembership_sound {β : Type} (ofCell : β → Value) (sqlEq : β → β → Truth)
    (heq : ∀ a b, sqlEq a b = eq3 (ofCell a) (ofCell b)) (x : β) (xs : Option (List β)) :
    (xs.map fun es => anyTruth (es.map (sqlEq x))).join =
      (xs.map fun es => listMembership (ofCell x) (es.map ofCell)).join := by
  cases xs with
  | none => rfl
  | some xs =>
    simp [listMembership, anyTruth_eq_membership, List.map_map, Function.comp_def, heq]

end CypherLean.Cypher
