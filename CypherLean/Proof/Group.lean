import CypherLean.Proof.Lists

/-!
# Grouping preserves a correspondence
-/

namespace CypherLean

theorem Forall2.length' {R : β → γ → Prop} {xs ys} (h : Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem groupBy_cons [DecidableEq δ] (k : β → δ) (x : β) (xs : List β) :
    groupBy k (x :: xs) = (x :: xs.filter (fun y => decide (k y = k x))) ::
      groupBy k (xs.filter fun y => !decide (k y = k x)) := by
  rw [groupBy]

theorem groupBy_nil [DecidableEq δ] (k : β → δ) : groupBy k ([] : List β) = [] := by
  rw [groupBy]

theorem Forall2.groupBy [DecidableEq δ] [DecidableEq ε] {R : β → γ → Prop} {kG : β → δ} {kS : γ → ε}
    (hk : ∀ a b c d, R a b → R c d → (kG a = kG c ↔ kS b = kS d)) (n : Nat) :
    ∀ {xs ys}, xs.length ≤ n → Forall2 R xs ys →
      Forall2 (Forall2 R) (CypherLean.groupBy kG xs) (CypherLean.groupBy kS ys) := by
  induction n with
  | zero =>
    intro xs ys hl h
    cases h with
    | nil => rw [groupBy_nil, groupBy_nil]; exact .nil
    | cons => simp at hl
  | succ n ih =>
    intro xs ys hl h
    cases h with
    | nil => rw [groupBy_nil, groupBy_nil]; exact .nil
    | @cons x y xs ys hxy hs =>
      rw [groupBy_cons, groupBy_cons]
      have heq : ∀ a b, R a b → decide (kG a = kG x) = decide (kS b = kS y) :=
        fun a b hab => decide_eq_decide.mpr (hk a b x y hab hxy)
      refine .cons (.cons hxy (hs.filter heq)) ?_
      apply ih _ (hs.filter fun a b hab => by rw [heq a b hab])
      simp at hl
      exact Nat.le_trans (List.length_filter_le _ _) (by omega)

end CypherLean
