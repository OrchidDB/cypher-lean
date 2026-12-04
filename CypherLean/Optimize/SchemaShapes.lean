import CypherLean.Optimize.Passes

/-!
# Declared relationship shapes as optimizer evidence

An edge mapping can declare two shapes of its relationship table, and `ValidDb`
requires every declared shape to hold (`EdgeShape`):

- `unchained`: no relationship ends where another one starts. Every trail then
  has at most one relationship, so `recTrailReduceSql` may replace a recursive
  trail with a one-hop join or an empty table. `unchainedTrails m` lists the
  trails this covers, and `hasNonChainable_of_validDb` proves its hypothesis.
- `acyclic`: the table has a topological order. A trail then never revisits a
  relationship, so the visited-relationship history of `WITH RECURSIVE` is
  redundant. `recTrailStep_eq_noHist_of_acyclic` proves the history-free
  recursion computes the same rows, and `recTrailStepNoHist_long_nil` that it
  stops by itself, so the PostgreSQL renderer drops the history for these trails.
-/

namespace CypherLean.Sql

open CypherLean Optimize

set_option linter.unusedSectionVars false

/-- Trails over `unchained` edge mappings, in both directions, with each node
mapping that can be their target. -/
def unchainedTrails (m : Mapping) : List ChainSpec :=
  (m.edges.filter (·.unchained)).flatMap fun em =>
    (m.nodes.filter (·.label == em.targetLabel)).map
        (fun nm => (em.table, em.sourceKey, em.targetKey, nm.table, nm.key)) ++
      (m.nodes.filter (·.label == em.sourceLabel)).map
        (fun nm => (em.table, em.targetKey, em.sourceKey, nm.table, nm.key))

section
variable {α : Type} [DecidableEq α]

private theorem keyEq_true : ∀ {a b : List (Option α)}, keyEq a b = true → a = b ∧ ∀ x ∈ a, x.isSome
  | [], [], _ => ⟨rfl, by simp⟩
  | [], _ :: _, h => by simp [keyEq] at h
  | _ :: _, [], h => by simp [keyEq] at h
  | x :: xs, y :: ys, h => by
    have hlen : xs.length = ys.length := by simp [keyEq] at h; exact h.1
    have hrest : keyEq xs ys = true := by
      simp only [keyEq, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        beq_iff_eq] at h ⊢
      exact ⟨hlen, h.2.2⟩
    have hhead : x = y ∧ x.isSome := by
      simp only [keyEq, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      have := h.2.1
      cases x <;> cases y <;> simp_all
    obtain ⟨rfl, hall⟩ := keyEq_true hrest
    obtain ⟨rfl, hs⟩ := hhead
    exact ⟨rfl, fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hs
      · exact hall z hz⟩

/-- **Unchained shapes discharge `HasNonChainable`.** -/
theorem hasNonChainable_of_validDb {m : Mapping} {db : Tables α} (hv : ValidDb m db) :
    HasNonChainable db (unchainedTrails m) := by
  intro et near far tt tk hmem
  simp only [unchainedTrails, List.mem_flatMap, List.mem_filter, List.mem_append,
    List.mem_map] at hmem
  obtain ⟨em, ⟨hem, hun⟩, hside⟩ := hmem
  have hshape := (hv.2 em hem).2.2.1 hun
  rcases hside with ⟨nm, _, heq⟩ | ⟨nm, _, heq⟩
  · simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    intro er her tr _ hfar er' her'
    cases hnext : keyEq (nm.key.map tr) (em.sourceKey.map er') with
    | false => rfl
    | true =>
      obtain ⟨h1, hs⟩ := keyEq_true hfar
      obtain ⟨h2, _⟩ := keyEq_true hnext
      exact absurd (h1.trans h2) (hshape er her er' her' hs)
  · simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    intro er her tr _ hfar er' her'
    cases hnext : keyEq (nm.key.map tr) (em.targetKey.map er') with
    | false => rfl
    | true =>
      obtain ⟨h1, hs⟩ := keyEq_true hfar
      obtain ⟨h2, _⟩ := keyEq_true hnext
      have hs' : ∀ x ∈ em.targetKey.map er', x.isSome := by
        rw [← h2, ← h1]; exact hs
      exact absurd (h1.trans h2).symm (hshape er' her' er her hs')

section Acyclic
variable [Scalar α]

/-- **Acyclic shapes make trail history redundant.** On a valid database, a
trail over an `acyclic` relationship table, or over any subset of its rows such
as one narrowed by pushed-down key filters, enumerates the same rows with and
without the visited-relationship history. -/
theorem recTrailStep_eq_noHist_of_acyclic {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    {et : String} {near far eid : List String} (hdecl : m.acyclicTrail et near far eid = true)
    (edges targets : List (Row α)) (hsub : ∀ er ∈ edges, er ∈ db et) (tk : List String)
    (k : Nat) (src : List (Option α)) :
    recTrailStep edges targets near far eid tk k src [] =
      recTrailStepNoHist edges targets near far tk k src := by
  obtain ⟨em, hem, hd⟩ := List.any_eq_true.mp hdecl
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hd
  obtain ⟨⟨⟨hac, rfl⟩, rfl⟩, hdir⟩ := hd
  obtain ⟨rank, hrank⟩ := (hv.2 em hem).2.2.2 hac
  have hIdRow : ∀ er₁ ∈ edges, ∀ er₂ ∈ edges, em.id.map er₁ = em.id.map er₂ → er₁ = er₂ :=
    fun er₁ h₁ er₂ h₂ heq => pairwise_unique (hv.2 em hem).2.1 (hsub _ h₁) (hsub _ h₂)
      (fun h' => h' heq) (fun h' => h' heq.symm)
  have hrankEq : ∀ (f : List (Option α) → Int) a b, keyEq a b = true → f a = f b :=
    fun f a b h => by rw [(keyEq_true h).1]
  rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact recTrailStep_eq_noHist_of_dag edges targets _ _ _ tk rank (hrankEq rank)
      (fun er her => hrank er (hsub er her))
      (fun er₁ h₁ er₂ h₂ heq => by rw [hIdRow er₁ h₁ er₂ h₂ heq])
      k src [] (fun _ h => by cases h)
  · exact recTrailStep_eq_noHist_of_dag edges targets _ _ _ tk (fun key => -rank key)
      (hrankEq _) (fun er her => by have := hrank er (hsub er her); simp only; omega)
      (fun er₁ h₁ er₂ h₂ heq => by rw [hIdRow er₁ h₁ er₂ h₂ heq])
      k src [] (fun _ h => by cases h)

/-- The history-free recursion over an `acyclic` table produces nothing past
`edges.length` steps, so a `WITH RECURSIVE` without history terminates with
exactly the rows of the bounded trail expansion. -/
theorem recTrailStepNoHist_long_nil {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    {et : String} {near far eid : List String} (hdecl : m.acyclicTrail et near far eid = true)
    (edges targets : List (Row α)) (hsub : ∀ er ∈ edges, er ∈ db et) (tk : List String)
    (k : Nat) (src : List (Option α)) (hk : edges.length < k) :
    recTrailStepNoHist edges targets near far tk k src = [] := by
  rw [← recTrailStep_eq_noHist_of_acyclic hv hdecl edges targets hsub tk k src]
  apply recTrailStep_gt_avail
  have : availEdges edges eid [] = edges.length := by
    unfold availEdges
    rw [List.filter_eq_self.mpr (fun _ _ => by simp)]
  omega

end Acyclic

end

end CypherLean.Sql
