import CypherLean.Proof.Sim

/-!
# Sorting, DISTINCT and windows preserve a correspondence
-/

namespace CypherLean

theorem Forall2.insertBy {R : β → γ → Prop} {lt : β → β → Bool} {lt' : γ → γ → Bool}
    (hlt : ∀ a b c d, R a b → R c d → lt a c = lt' b d) {x y} (hxy : R x y) :
    ∀ {xs ys}, Forall2 R xs ys → Forall2 R (insertBy lt x xs) (insertBy lt' y ys)
  | _, _, .nil => .cons hxy .nil
  | _, _, .cons h hs => by
    simp only [CypherLean.insertBy, hlt _ _ _ _ hxy h]
    split
    · exact .cons hxy (.cons h hs)
    · exact .cons h (Forall2.insertBy hlt hxy hs)

theorem Forall2.foldl_insertBy {R : β → γ → Prop} {lt : β → β → Bool} {lt' : γ → γ → Bool}
    (hlt : ∀ a b c d, R a b → R c d → lt a c = lt' b d) :
    ∀ {xs ys acc acc'}, Forall2 R xs ys → Forall2 R acc acc' →
      Forall2 R (xs.foldl (fun a x => CypherLean.insertBy lt x a) acc) (ys.foldl (fun a y => CypherLean.insertBy lt' y a) acc')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hxy hs, h => by
    simp only [List.foldl_cons]; exact Forall2.foldl_insertBy hlt hs (Forall2.insertBy hlt hxy h)

theorem Forall2.sortBy {R : β → γ → Prop} {lt : β → β → Bool} {lt' : γ → γ → Bool}
    (hlt : ∀ a b c d, R a b → R c d → lt a c = lt' b d) {xs ys} (h : Forall2 R xs ys) :
    Forall2 R (CypherLean.sortBy lt xs) (CypherLean.sortBy lt' ys) :=
  Forall2.foldl_insertBy hlt h .nil

theorem Forall2.any_eq {R : β → γ → Prop} {p : β → Bool} {q : γ → Bool} (hpq : ∀ a b, R a b → p a = q b) :
    ∀ {xs ys}, Forall2 R xs ys → xs.any p = ys.any q
  | _, _, .nil => rfl
  | _, _, .cons h hs => by simp only [List.any_cons, hpq _ _ h, Forall2.any_eq hpq hs]

theorem Forall2.uniqueBy [DecidableEq δ] [DecidableEq ε] {R : β → γ → Prop} {f : β → δ} {g : γ → ε}
    (hfg : ∀ a b c d, R a b → R c d → (f a = f c ↔ g b = g d)) :
    ∀ {xs ys}, Forall2 R xs ys → Forall2 R (CypherLean.uniqueBy f xs) (CypherLean.uniqueBy g ys)
  | _, _, .nil => .nil
  | _, _, .cons (x := x) (y := y) h hs => by
    simp only [CypherLean.uniqueBy]
    have : (_ : List β).any (fun z => decide (f z = f x)) = (_ : List γ).any (fun w => decide (g w = g y)) :=
      Forall2.any_eq (fun a b hab => decide_eq_decide.mpr (hfg a b x y hab h)) hs
    rw [this]
    split
    · exact Forall2.uniqueBy hfg hs
    · exact .cons h (Forall2.uniqueBy hfg hs)

theorem Forall2.drop {R : β → γ → Prop} : ∀ (n : Nat) {xs ys}, Forall2 R xs ys → Forall2 R (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons _ hs => Forall2.drop n hs

theorem Forall2.take {R : β → γ → Prop} : ∀ (n : Nat) {xs ys}, Forall2 R xs ys → Forall2 R (xs.take n) (ys.take n)
  | 0, _, _, _ => .nil
  | _ + 1, _, _, .nil => .nil
  | n + 1, _, _, .cons h hs => .cons h (Forall2.take n hs)

theorem Forall2.map_eq' {R : β → γ → Prop} {f : β → δ} {g : γ → δ} (hr : ∀ x y, R x y → f x = g y)
    {xs ys} (h : Forall2 R xs ys) : xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [hr _ _ hxy, ih]

end CypherLean
