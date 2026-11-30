import CypherLean.GraphSemantics

/-!
# Formally Verified Disjoint-Type Match History Elision

Proves the soundness of eliding a planner-generated `MATCH` edge history
(`__cypher_match_history_*`) when consecutive expansions traverse disjoint sets
of relationship types and no downstream expression reads the history binding.

This moves the correctness argument for `src/graphir.rs`'s
`elide_disjoint_match_histories` into Lean:
- `not_contains_of_disjoint`: if every edge in `hist` has a type not matching
  `s.relTypes`, then `hist.contains e = false` for every edge `e` matching `s.relTypes`.
- `expandRow_elideHistory`: under that disjointness invariant, removing `s.history`
  from `ExpandSpec` produces rows that agree on every binding other than `h`,
  in identical order and multiplicity.
- `expandRow_twoHop_elideHistory`: extends the result across a two-hop chain whose
  relationship types are disjoint.
-/

namespace CypherLean.Optimize

open CypherLean GraphIR

set_option linter.unusedSectionVars false

section
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Two `BRow`s agree on every variable except possibly `h`. -/
def AgreeExcept (h : String) (r₁ r₂ : BRow α) : Prop :=
  ∀ k, k ≠ h → r₁ k = r₂ k

theorem AgreeExcept.refl (h : String) (r : BRow α) : AgreeExcept h r r :=
  fun _ _ => rfl

theorem AgreeExcept.setB_ne {h b : String} {v : GVal α} {r₁ r₂ : BRow α}
    (hag : AgreeExcept h r₁ r₂) : AgreeExcept h (setB r₁ b v) (setB r₂ b v) := by
  intro k hk
  simp only [setB]
  split
  · rfl
  · exact hag k hk

theorem AgreeExcept.setB_self_left {h : String} {v : GVal α} {r₁ r₂ : BRow α}
    (hag : AgreeExcept h r₁ r₂) : AgreeExcept h (setB r₁ h v) r₂ := by
  intro k hk
  simp only [setB, beq_iff_eq, hk, ↓reduceIte]
  exact hag k hk

private theorem forall2_append {R : β → γ → Prop} :
    ∀ {xs₁ xs₂ : List β} {ys₁ ys₂ : List γ},
      Forall2 R xs₁ ys₁ → Forall2 R xs₂ ys₂ → Forall2 R (xs₁ ++ xs₂) (ys₁ ++ ys₂)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h h1, h2 => .cons h (forall2_append h1 h2)

private theorem forall2_map_same {R : β → γ → Prop} {f : δ → β} {g : δ → γ} :
    ∀ (l : List δ), (∀ x ∈ l, R (f x) (g x)) → Forall2 R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: xs, h => .cons (h x (List.mem_cons_self ..))
      (forall2_map_same xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- If every edge in `hist` fails `labelMatch relTypes`, then no edge matching
`relTypes` can appear in `hist`. -/
theorem not_contains_of_disjoint {relTypes : LabelExpr} {hist : List (GEdge α)} {e : GEdge α}
    (hdisj : ∀ e' ∈ hist, labelMatch relTypes e'.type = false)
    (he : labelMatch relTypes e.type = true) :
    hist.contains e = false := by
  cases hc : hist.contains e
  · rfl
  · exfalso
    have hmem : e ∈ hist := List.elem_iff.mp hc
    have := hdisj e hmem
    rw [he] at this
    exact Bool.noConfusion this

/-- Two `LabelExpr`s are disjoint if no relationship type matches both. -/
def DisjointRelTypes (l₁ l₂ : LabelExpr) : Prop :=
  ∀ t, labelMatch l₁ t = true → labelMatch l₂ t = false

/-- Explicit `.anyOf ts₁` and `.anyOf ts₂` are disjoint when their lists share no element. -/
theorem disjointRelTypes_anyOf {ts₁ ts₂ : List String}
    (h : ∀ t ∈ ts₁, t ∉ ts₂) : DisjointRelTypes (.anyOf ts₁) (.anyOf ts₂) := by
  intro t ht1
  simp only [labelMatch] at ht1 ⊢
  have hmem : t ∈ ts₁ := List.elem_iff.mp ht1
  cases h2 : ts₂.contains t
  · rfl
  · exfalso
    exact h t hmem (List.elem_iff.mp h2)

/-- Single-hop history elision: if `s.history = some h`, `s.source ≠ h`, `s.target ≠ h`,
and every edge already recorded in `historyOf r₁ (some h)` is disjoint from `s.relTypes`,
then running `expandRow` without `history` yields rows agreeing everywhere outside `h`. -/
theorem expandRow_elideHistory (G : PGraph α) (s : ExpandSpec) (h : String)
    (hhist : s.history = some h)
    (hsrc : s.source ≠ h) (htgt : s.target ≠ h)
    {r₁ r₂ : BRow α} (hag : AgreeExcept h r₁ r₂)
    (hdisj : ∀ e' ∈ historyOf r₁ (some h), labelMatch s.relTypes e'.type = false) :
    Forall2 (AgreeExcept h)
      (expandRow G s r₁)
      (expandRow G { s with history := none } r₂) := by
  unfold expandRow
  rw [hag s.source hsrc, hhist]
  cases hr : r₂ s.source with
  | node n =>
    simp only
    induction G.edges with
    | nil => exact .nil
    | cons e es ih =>
      simp only [List.flatMap_cons]
      apply forall2_append _ ih
      by_cases hlm : labelMatch s.relTypes e.type = true
      · have hnc : (historyOf r₁ (some h)).contains e = false :=
          not_contains_of_disjoint hdisj hlm
        have hnone : historyOf r₂ none = [] := rfl
        simp only [hlm, hnc, hnone, Bool.not_false, Bool.and_true, Bool.true_and, List.contains_nil]
        by_cases hmatch : ((ends s.dir e).1.1 == n.label && keyEq n.key (ends s.dir e).1.2) = true
        · simp only [hmatch, ↓reduceIte]
          have hag1 : AgreeExcept h
              (match s.relBinding with | some b => setB r₁ b (.edge e) | none => r₁)
              (match s.relBinding with | some b => setB r₂ b (.edge e) | none => r₂) := by
            cases s.relBinding with
            | none => exact hag
            | some b => exact hag.setB_ne
          have hag2 : AgreeExcept h
              (setB (match s.relBinding with | some b => setB r₁ b (.edge e) | none => r₁) h
                (.path (historyOf r₁ (some h) ++ [e])))
              (match s.relBinding with | some b => setB r₂ b (.edge e) | none => r₂) :=
            hag1.setB_self_left
          split
          · rw [hag s.target htgt]
            cases r₂ s.target with
            | node t =>
              dsimp only
              split
              · exact .cons hag2 .nil
              · exact .nil
            | _ => exact .nil
          · exact forall2_map_same _ (fun _ _ => hag2.setB_ne)
        · simp only [hmatch, ↓reduceIte]
          exact .nil
      · have hlmf : labelMatch s.relTypes e.type = false := Bool.eq_false_iff.mpr hlm
        simp [hlmf]
        exact .nil
  | _ => exact .nil

/-- History invariant preserved by `expandRow`: if every edge in `historyOf r (some h)`
satisfied `P`, and `s.relTypes` implies `P`, then every output row's history also
satisfies `P`. -/
theorem expandRow_history_inv (G : PGraph α) (s : ExpandSpec) (h : String)
    (hhist : s.history = some h) (htgt : s.target ≠ h)
    (P : String → Prop)
    (hP : ∀ t, labelMatch s.relTypes t = true → P t)
    {r : BRow α}
    (hr : ∀ e' ∈ historyOf r (some h), P e'.type) :
    ∀ r' ∈ expandRow G s r, ∀ e' ∈ historyOf r' (some h), P e'.type := by
  intro r' hr'
  unfold expandRow at hr'
  rw [hhist] at hr'
  cases hs : r s.source with
  | node n =>
    rw [hs] at hr'
    simp only [List.mem_flatMap] at hr'
    obtain ⟨e, _, he⟩ := hr'
    split at he
    · rename_i hcond
      have hlm : labelMatch s.relTypes e.type = true := by
        simp only [Bool.and_eq_true] at hcond
        exact hcond.1.1.1
      have hPnew : ∀ e' ∈ historyOf r (some h) ++ [e], P e'.type := by
        intro e' he'
        simp only [List.mem_append, List.mem_singleton] at he'
        rcases he' with h1 | h2
        · exact hr e' h1
        · rw [h2]; exact hP e.type hlm
      split at he
      · cases ht : r s.target with
        | node t =>
          rw [ht] at he
          dsimp only at he
          split at he
          · simp only [List.mem_singleton] at he
            subst he
            intro e' he'
            simp only [historyOf, setB, beq_self_eq_true, ↓reduceIte] at he'
            exact hPnew e' he'
          · simp at he
        | _ => rw [ht] at he; simp at he
      · simp only [List.mem_map] at he
        obtain ⟨t, _, rfl⟩ := he
        intro e' he'
        simp only [historyOf, setB, beq_iff_eq, Ne.symm htgt, ↓reduceIte] at he'
        exact hPnew e' he'
    · simp at he
  | _ => rw [hs] at hr'; simp at hr'

/-- Two-hop disjoint-type history elision: if hop 1 has `relTypes = l₁` and hop 2 has
`relTypes = l₂` with `DisjointRelTypes l₁ l₂`, starting from a fresh history `h`
(`historyOf r₁ (some h) = []`), then eliding `h` from both hops preserves every
binding outside `h` in exact order and multiplicity. -/
theorem expandRow_twoHop_elideHistory (G : PGraph α) (s₁ s₂ : ExpandSpec) (h : String)
    (hh₁ : s₁.history = some h) (hh₂ : s₂.history = some h)
    (hsrc₁ : s₁.source ≠ h) (htgt₁ : s₁.target ≠ h)
    (hsrc₂ : s₂.source ≠ h) (htgt₂ : s₂.target ≠ h)
    (hdisj : DisjointRelTypes s₁.relTypes s₂.relTypes)
    {r₁ r₂ : BRow α} (hag : AgreeExcept h r₁ r₂)
    (hempty : historyOf r₁ (some h) = []) :
    Forall2 (AgreeExcept h)
      ((expandRow G s₁ r₁).flatMap (expandRow G s₂))
      ((expandRow G { s₁ with history := none } r₂).flatMap
        (expandRow G { s₂ with history := none })) := by
  have h1 : Forall2 (AgreeExcept h)
      (expandRow G s₁ r₁) (expandRow G { s₁ with history := none } r₂) :=
    expandRow_elideHistory G s₁ h hh₁ hsrc₁ htgt₁ hag (by simp [hempty])
  have hinv : ∀ r' ∈ expandRow G s₁ r₁,
      ∀ e' ∈ historyOf r' (some h), labelMatch s₂.relTypes e'.type = false :=
    expandRow_history_inv G s₁ h hh₁ htgt₁
      (fun t => labelMatch s₂.relTypes t = false)
      (fun t ht => hdisj t ht)
      (by simp [hempty])
  have aux : ∀ (xs ys : List (BRow α)),
      Forall2 (AgreeExcept h) xs ys →
      (∀ r' ∈ xs, ∀ e' ∈ historyOf r' (some h), labelMatch s₂.relTypes e'.type = false) →
      Forall2 (AgreeExcept h)
        (xs.flatMap (expandRow G s₂))
        (ys.flatMap (expandRow G { s₂ with history := none })) := by
    intro xs ys hxy
    induction hxy with
    | nil => intro _; exact .nil
    | cons hxy0 _ ih =>
      intro hinv'
      simp only [List.flatMap_cons]
      apply forall2_append
      · exact expandRow_elideHistory G s₂ h hh₂ hsrc₂ htgt₂ hxy0
          (hinv' _ (List.mem_cons_self ..))
      · exact ih (fun r' hr' => hinv' r' (List.mem_cons_of_mem _ hr'))
  exact aux _ _ h1 hinv

end

end CypherLean.Optimize
