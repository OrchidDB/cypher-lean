import CypherLean.Sql

/-!
# Provable Fixed-Point Reduction (`WITH RECURSIVE` → Non-Recursive Normal SQL)

Formal proofs showing exact conditions under which an unbounded variable-length
trail (`Sql.Item.recTrail`, rendered as `WITH RECURSIVE`) reduces identically to
a non-recursive normal SQL query:

1. **Trail Finiteness / Edge-Cardinality Bound (`recTrailStep_gt_avail`, `evalRecTrail_eq_bounded`)**:
   Because trails forbid reusing any edge ID, no trail can exceed the number of
   available edges `availEdges`. For any known cardinality bound `B ≥ edges.length`,
   `evalRecTrail` is identical to the finite non-recursive union of depths `minDepth..B`.

2. **Non-Chainable / Disjoint-Endpoint Elimination (`evalRecTrail_nonchainable_one`,
   `evalRecTrail_nonchainable_ge2`)**:
   Whenever no target row reachable by an edge can match any edge's `near` key
   (e.g., bipartite or disjoint-label relationships such as `Person -[:WORKS_AT]-> Company`),
   no trail of length `≥ 2` exists. Thus `WITH RECURSIVE` reduces identically to:
   - a single plain 1-hop join (`minDepth = 1`), or
   - the empty relation (`minDepth ≥ 2`).

3. **Bounded-Depth Acyclic DAG Reduction (`recTrailStep_dag_rank_nil`)**:
   Whenever a rank function `rank : List (Option α) → Nat` strictly increases along
   every edge and is bounded above by `B`, no trail of length `> B - rank curKey` exists,
   so `WITH RECURSIVE` reduces identically to a non-recursive union up to depth `B`.
-/

namespace CypherLean.Optimize

open CypherLean Sql

set_option linter.unusedSectionVars false

section
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Number of edges in `edges` whose edge ID is not yet in `usedIds`. -/
def availEdges (edges : List (Row α)) (edgeId : List String) (usedIds : List (List (Option α))) : Nat :=
  (edges.filter fun er => !usedIds.contains (edgeId.map er)).length

private theorem filter_length_le_of_imp {β : Type} (p q : β → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ xs : List β, (xs.filter p).length ≤ (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.filter]
    cases hp : p x with
    | false =>
      cases hq : q x <;> simp [filter_length_le_of_imp p q h xs]
      exact Nat.le_succ_of_le (filter_length_le_of_imp p q h xs)
    | true =>
      rw [h x hp]
      simp [filter_length_le_of_imp p q h xs]

private theorem filter_length_lt_of_drop {β : Type} (p q : β → Bool)
    (h : ∀ x, p x = true → q x = true) :
    ∀ (xs : List β), (∃ y ∈ xs, q y = true ∧ p y = false) →
      (xs.filter p).length < (xs.filter q).length
  | [], ⟨_, hmem, _, _⟩ => by cases hmem
  | x :: xs, ⟨y, hmem, hqy, hpy⟩ => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp only [List.filter, hqy, hpy, List.length_cons]
      exact Nat.lt_succ_of_le (filter_length_le_of_imp p q h xs)
    · simp only [List.filter]
      cases hp : p x with
      | false =>
        cases hq : q x
        · exact filter_length_lt_of_drop p q h xs ⟨y, hmem', hqy, hpy⟩
        · exact Nat.lt_succ_of_lt (filter_length_lt_of_drop p q h xs ⟨y, hmem', hqy, hpy⟩)
      | true =>
        rw [h x hp]
        simp only [List.length_cons]
        exact Nat.succ_lt_succ (filter_length_lt_of_drop p q h xs ⟨y, hmem', hqy, hpy⟩)

private theorem availEdges_append_lt {edges : List (Row α)} {edgeId : List String}
    {usedIds : List (List (Option α))} {er : Row α}
    (her : er ∈ edges) (hfresh : usedIds.contains (edgeId.map er) = false) :
    availEdges edges edgeId (usedIds ++ [edgeId.map er]) < availEdges edges edgeId usedIds := by
  apply filter_length_lt_of_drop
  · intro x hx
    simp only [Bool.not_eq_true'] at hx ⊢
    cases hc : usedIds.contains (edgeId.map x) with
    | false => rfl
    | true =>
      have h1 : edgeId.map x ∈ usedIds := List.contains_iff_mem.mp hc
      have h2 : edgeId.map x ∈ usedIds ++ [edgeId.map er] := List.mem_append.mpr (Or.inl h1)
      have h3 : (usedIds ++ [edgeId.map er]).contains (edgeId.map x) = true := List.contains_iff_mem.mpr h2
      rw [hx] at h3
      cases h3
  · refine ⟨er, her, ?_, ?_⟩
    · rw [hfresh]; rfl
    · have h2 : edgeId.map er ∈ usedIds ++ [edgeId.map er] := List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
      rw [List.contains_iff_mem.mpr h2]; rfl

private theorem flatMap_eq_nil_of_all {β γ : Type} {xs : List β} {f : β → List γ}
    (h : ∀ x ∈ xs, f x = []) : xs.flatMap f = [] :=
  List.flatMap_eq_nil_iff.mpr h

/-- **Theorem 1 (Trail Finiteness):** No trail can be longer than the number of unused edges. -/
theorem recTrailStep_gt_avail (edges targets : List (Row α)) (near far edgeId targetKey : List String) :
    ∀ (k : Nat) (curKey : List (Option α)) (usedIds : List (List (Option α))),
      availEdges edges edgeId usedIds < k →
      recTrailStep edges targets near far edgeId targetKey k curKey usedIds = []
  | 0, _, _, h => by omega
  | 1, curKey, usedIds, h => by
    simp only [recTrailStep]
    apply flatMap_eq_nil_of_all
    intro er her
    have hzero : availEdges edges edgeId usedIds = 0 := by omega
    have hmem : (!usedIds.contains (edgeId.map er)) = false := by
      cases hc : (!usedIds.contains (edgeId.map er)) with
      | false => rfl
      | true =>
        have : er ∈ edges.filter (fun er => !usedIds.contains (edgeId.map er)) :=
          List.mem_filter.mpr ⟨her, hc⟩
        have hpos : 0 < availEdges edges edgeId usedIds := List.length_pos_of_mem this
        omega
    rw [hmem, Bool.and_false]
    rfl
  | k + 2, curKey, usedIds, h => by
    simp only [recTrailStep]
    apply flatMap_eq_nil_of_all
    intro er her
    by_cases hcond : (keyEq curKey (near.map er) && !usedIds.contains (edgeId.map er)) = true
    · rw [if_pos hcond]
      apply flatMap_eq_nil_of_all
      intro tr _
      have hfresh : usedIds.contains (edgeId.map er) = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        exact hcond.2
      have hlt : availEdges edges edgeId (usedIds ++ [edgeId.map er]) < k + 1 := by
        have := availEdges_append_lt her hfresh
        omega
      exact recTrailStep_gt_avail edges targets near far edgeId targetKey (k + 1) (targetKey.map tr)
        (usedIds ++ [edgeId.map er]) hlt
    · rw [if_neg hcond]

private theorem range'_flatMap_split {β : Type} (f : Nat → List β) (s a b : Nat) :
    (List.range' s (a + b)).flatMap f =
      (List.range' s a).flatMap f ++ (List.range' (s + a) b).flatMap f := by
  have h : List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b := by
    have := (List.range'_append (s := s) (m := a) (n := b) (step := 1)).symm
    rw [Nat.one_mul] at this
    exact this
  rw [h, List.flatMap_append]

private theorem range'_flatMap_nil {β : Type} {f : Nat → List β} :
    ∀ {s n : Nat}, (∀ k, s ≤ k → k < s + n → f k = []) → (List.range' s n).flatMap f = []
  | _, 0, _ => rfl
  | s, n + 1, h => by
    simp only [List.range', List.flatMap_cons, h s (Nat.le_refl _) (by omega), List.nil_append]
    exact range'_flatMap_nil (fun k hk1 hk2 => h k (by omega) (by omega))

/-- **Corollary 1 (Bounded Fixed-Point Reduction):** For any cardinality bound `B ≥ edges.length`,
the unbounded fixed point `evalRecTrail` equals the finite non-recursive union of depths `minDepth..B`. -/
theorem evalRecTrail_eq_bounded (edges targets : List (Row α)) (near far edgeId targetKey : List String)
    (minDepth B : Nat) (srcKey : List (Option α)) (srcCols : OutRow α) (priorIds : List (List (Option α)))
    (hB : edges.length ≤ B) :
    evalRecTrail edges targets near far edgeId targetKey minDepth srcKey srcCols priorIds =
      if srcKey.any Option.isNone || srcKey.isEmpty then []
      else (List.range' minDepth (B + 1 - minDepth)).flatMap fun k =>
        match k with
        | 0 => [lookupCell srcCols]
        | k' + 1 => recTrailStep edges targets near far edgeId targetKey (k' + 1) srcKey priorIds := by
  unfold evalRecTrail
  by_cases hbad : (srcKey.any Option.isNone || srcKey.isEmpty) = true
  · rw [if_pos hbad, if_pos hbad]
  · rw [if_neg hbad, if_neg hbad]
    have hsplit : B + 1 - minDepth =
        (edges.length + 1 - minDepth) + ((B + 1 - minDepth) - (edges.length + 1 - minDepth)) := by omega
    rw [hsplit, range'_flatMap_split]
    have htail :
        (List.range' (minDepth + (edges.length + 1 - minDepth))
          ((B + 1 - minDepth) - (edges.length + 1 - minDepth))).flatMap
          (fun k => match k with
            | 0 => [lookupCell srcCols]
            | k' + 1 => recTrailStep edges targets near far edgeId targetKey (k' + 1) srcKey priorIds) = [] := by
      apply range'_flatMap_nil
      intro k hk _
      cases k with
      | zero => omega
      | succ k' =>
        apply recTrailStep_gt_avail
        have hav : availEdges edges edgeId priorIds ≤ edges.length := List.length_filter_le _ _
        omega
    rw [htail, List.append_nil]
    rfl

/-- **Theorem 2 (Non-Chainable / Disjoint-Endpoint Elimination):**
If no target row's key can match any edge's `near` key (e.g., bipartite/disjoint-label schema
such as `Person -[:WORKS_AT]-> Company`), then no trail of length `k ≥ 2` can exist. -/
theorem recTrailStep_nonchainable_ge2 (edges targets : List (Row α)) (near far edgeId targetKey : List String)
    (hdisj : ∀ tr ∈ targets, ∀ er ∈ edges, keyEq (targetKey.map tr) (near.map er) = false) :
    ∀ (k : Nat) (curKey : List (Option α)) (usedIds : List (List (Option α))),
      2 ≤ k →
      recTrailStep edges targets near far edgeId targetKey k curKey usedIds = []
  | 0, _, _, hk => by omega
  | 1, _, _, hk => by omega
  | 2, curKey, usedIds, _ => by
    simp only [recTrailStep]
    apply flatMap_eq_nil_of_all
    intro e1 _
    by_cases hcond : (keyEq curKey (near.map e1) && !usedIds.contains (edgeId.map e1)) = true
    · rw [if_pos hcond]
      apply flatMap_eq_nil_of_all
      intro tr htr
      have htrm : tr ∈ targets := (List.mem_filter.mp htr).1
      apply flatMap_eq_nil_of_all
      intro e2 he2
      rw [hdisj tr htrm e2 he2, Bool.false_and]
      rfl
    · rw [if_neg hcond]
  | k + 3, curKey, usedIds, _ => by
    simp only [recTrailStep]
    apply flatMap_eq_nil_of_all
    intro e1 _
    by_cases hcond : (keyEq curKey (near.map e1) && !usedIds.contains (edgeId.map e1)) = true
    · rw [if_pos hcond]
      apply flatMap_eq_nil_of_all
      intro tr _
      exact recTrailStep_nonchainable_ge2 edges targets near far edgeId targetKey hdisj (k + 2)
        (targetKey.map tr) (usedIds ++ [edgeId.map e1]) (by omega)
    · rw [if_neg hcond]

/-- When endpoints are non-chainable and `minDepth = 1` (with valid `srcKey`),
`WITH RECURSIVE` reduces identically to a single non-recursive 1-hop join. -/
theorem evalRecTrail_nonchainable_one (edges targets : List (Row α)) (near far edgeId targetKey : List String)
    (srcKey : List (Option α)) (srcCols : OutRow α) (priorIds : List (List (Option α)))
    (hsrc : (srcKey.any Option.isNone || srcKey.isEmpty) = false)
    (hdisj : ∀ tr ∈ targets, ∀ er ∈ edges, keyEq (targetKey.map tr) (near.map er) = false) :
    evalRecTrail edges targets near far edgeId targetKey 1 srcKey srcCols priorIds =
      recTrailStep edges targets near far edgeId targetKey 1 srcKey priorIds := by
  unfold evalRecTrail
  rw [hsrc, if_neg Bool.false_ne_true]
  cases hlen : edges.length with
  | zero =>
    have hempty : edges = [] := List.eq_nil_of_length_eq_zero hlen
    subst hempty
    simp [recTrailStep]
  | succ n =>
    rw [show n + 1 + 1 - 1 = 1 + n by omega, range'_flatMap_split]
    have htail :
        (List.range' (1 + 1) n).flatMap
          (fun k => match k with
            | 0 => [lookupCell srcCols]
            | k' + 1 => recTrailStep edges targets near far edgeId targetKey (k' + 1) srcKey priorIds) = [] := by
      apply range'_flatMap_nil
      intro k hk _
      cases k with
      | zero => omega
      | succ k' =>
        exact recTrailStep_nonchainable_ge2 edges targets near far edgeId targetKey hdisj (k' + 1) srcKey priorIds (by omega)
    simp only [List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h2 := congrArg (recTrailStep edges targets near far edgeId targetKey 1 srcKey priorIds ++ ·) htail
    simpa [List.append_nil] using h2

/-- When endpoints are non-chainable and `minDepth ≥ 2`, `WITH RECURSIVE` reduces identically to `[]`. -/
theorem evalRecTrail_nonchainable_ge2 (edges targets : List (Row α)) (near far edgeId targetKey : List String)
    (minDepth : Nat) (srcKey : List (Option α)) (srcCols : OutRow α) (priorIds : List (List (Option α)))
    (hdisj : ∀ tr ∈ targets, ∀ er ∈ edges, keyEq (targetKey.map tr) (near.map er) = false)
    (hmin : 2 ≤ minDepth) :
    evalRecTrail edges targets near far edgeId targetKey minDepth srcKey srcCols priorIds = [] := by
  unfold evalRecTrail
  by_cases hbad : (srcKey.any Option.isNone || srcKey.isEmpty) = true
  · rw [if_pos hbad]
  · rw [if_neg hbad]
    apply range'_flatMap_nil
    intro k hk _
    cases k with
    | zero => omega
    | succ k' =>
      exact recTrailStep_nonchainable_ge2 edges targets near far edgeId targetKey hdisj (k' + 1) srcKey priorIds (by omega)

/-- **Theorem 3 (Acyclic DAG Rank Bound):**
If `rank : List (Option α) → Nat` strictly increases across every edge (`keyEq` preserves rank)
and every edge target has `rank ≤ B`, then no trail of length `> B - rank curKey` exists. -/
theorem recTrailStep_dag_rank_nil (edges targets : List (Row α)) (near far edgeId targetKey : List String)
    (rank : List (Option α) → Nat) (B : Nat)
    (hrankEq : ∀ a b, keyEq a b = true → rank a = rank b)
    (hinc : ∀ er ∈ edges, rank (near.map er) < rank (far.map er))
    (hbnd : ∀ er ∈ edges, rank (far.map er) ≤ B) :
    ∀ (k : Nat) (curKey : List (Option α)) (usedIds : List (List (Option α))),
      B - rank curKey < k →
      recTrailStep edges targets near far edgeId targetKey k curKey usedIds = []
  | 0, _, _, hk => by omega
  | 1, curKey, usedIds, hk => by
    simp only [recTrailStep]
    apply flatMap_eq_nil_of_all
    intro er her
    by_cases hke : keyEq curKey (near.map er) = true
    · have h1 := hrankEq _ _ hke
      have h2 := hinc er her
      have h3 := hbnd er her
      omega
    · have hf : keyEq curKey (near.map er) = false := by
        cases hc : keyEq curKey (near.map er) <;> simp_all
      rw [hf, Bool.false_and]
      rfl
  | k + 2, curKey, usedIds, hk => by
    simp only [recTrailStep]
    apply flatMap_eq_nil_of_all
    intro er her
    by_cases hcond : (keyEq curKey (near.map er) && !usedIds.contains (edgeId.map er)) = true
    · rw [if_pos hcond]
      apply flatMap_eq_nil_of_all
      intro tr htr
      have hke : keyEq curKey (near.map er) = true := (Bool.and_eq_true _ _ |>.mp hcond).1
      have htk : keyEq (far.map er) (targetKey.map tr) = true := (List.mem_filter.mp htr).2
      have h1 := hrankEq _ _ hke
      have h2 := hinc er her
      have h3 := hbnd er her
      have h4 := hrankEq _ _ htk
      exact recTrailStep_dag_rank_nil edges targets near far edgeId targetKey rank B hrankEq hinc hbnd
        (k + 1) (targetKey.map tr) (usedIds ++ [edgeId.map er]) (by omega)
    · rw [if_neg hcond]

/-! ## Theorem 4: Omit Visited-Edge History on Directed Acyclic Traversals -/

/-- History-free recursive traversal step (`UNION ALL`, no visited-edge array or
membership check). Preserves parallel edges and distinct routes. -/
def recTrailStepNoHist (edges targets : List (Row α)) (near far targetKey : List String) :
    Nat → List (Option α) → List (Row α)
  | 0, _ => []
  | 1, curKey =>
    edges.flatMap fun er =>
      if keyEq curKey (near.map er) then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).map fun tr =>
          fun c => match c.data with | 't' :: '.' :: rest => tr ⟨rest⟩ | _ => none
      else []
  | k + 2, curKey =>
    edges.flatMap fun er =>
      if keyEq curKey (near.map er) then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).flatMap fun tr =>
          recTrailStepNoHist edges targets near far targetKey (k + 1) (targetKey.map tr)
      else []

private theorem flatMap_congr_mem {β γ : Type} {xs : List β} {f g : β → List γ}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- **Theorem 4a (DAG History Elision per step):**
On a directed acyclic graph witnessed by a rank function `rank : List (Option α) → Nat`
that strictly increases across every edge (`rank (near.map er) < rank (far.map er)`),
if every edge ID in `usedIds` belongs to an edge whose target rank is `≤ rank curKey`,
then removing the visited-edge array and membership check produces the **exact same**
list of rows (preserving `UNION ALL` order and multiplicity for parallel edges and
distinct routes). -/
theorem recTrailStep_eq_noHist_of_dag (edges targets : List (Row α))
    (near far edgeId targetKey : List String)
    (rank : List (Option α) → Nat)
    (hrankEq : ∀ a b, keyEq a b = true → rank a = rank b)
    (hinc : ∀ er ∈ edges, rank (near.map er) < rank (far.map er))
    (hIdRank : ∀ er₁ ∈ edges, ∀ er₂ ∈ edges,
      edgeId.map er₁ = edgeId.map er₂ → rank (far.map er₁) = rank (far.map er₂)) :
    ∀ (k : Nat) (curKey : List (Option α)) (usedIds : List (List (Option α))),
      (∀ uid ∈ usedIds, ∃ er' ∈ edges, edgeId.map er' = uid ∧ rank (far.map er') ≤ rank curKey) →
      recTrailStep edges targets near far edgeId targetKey k curKey usedIds =
      recTrailStepNoHist edges targets near far targetKey k curKey
  | 0, _, _, _ => rfl
  | 1, curKey, usedIds, hused => by
    simp only [recTrailStep, recTrailStepNoHist]
    apply flatMap_congr_mem
    intro er her
    by_cases hke : keyEq curKey (near.map er) = true
    · have hnotmem : usedIds.contains (edgeId.map er) = false := by
        cases hc : usedIds.contains (edgeId.map er)
        · rfl
        · exfalso
          have hmem : edgeId.map er ∈ usedIds := List.elem_iff.mp hc
          obtain ⟨er', her', heid, hle⟩ := hused _ hmem
          have h1 := hrankEq _ _ hke
          have h2 := hinc er her
          have h3 := hIdRank er her er' her' heid.symm
          omega
      simp only [hke, hnotmem, Bool.not_false, Bool.and_self, ↓reduceIte]
      rfl
    · have hf : keyEq curKey (near.map er) = false := by
        cases hc : keyEq curKey (near.map er) <;> simp_all
      simp only [hf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | k + 2, curKey, usedIds, hused => by
    simp only [recTrailStep, recTrailStepNoHist]
    apply flatMap_congr_mem
    intro er her
    by_cases hke : keyEq curKey (near.map er) = true
    · have hnotmem : usedIds.contains (edgeId.map er) = false := by
        cases hc : usedIds.contains (edgeId.map er)
        · rfl
        · exfalso
          have hmem : edgeId.map er ∈ usedIds := List.elem_iff.mp hc
          obtain ⟨er', her', heid, hle⟩ := hused _ hmem
          have h1 := hrankEq _ _ hke
          have h2 := hinc er her
          have h3 := hIdRank er her er' her' heid.symm
          omega
      simp only [hke, hnotmem, Bool.not_false, Bool.and_self, ↓reduceIte]
      apply flatMap_congr_mem
      intro tr htr
      have htk : keyEq (far.map er) (targetKey.map tr) = true := (List.mem_filter.mp htr).2
      have h1 := hrankEq _ _ hke
      have h2 := hinc er her
      have h4 := hrankEq _ _ htk
      apply recTrailStep_eq_noHist_of_dag edges targets near far edgeId targetKey rank
        hrankEq hinc hIdRank (k + 1) (targetKey.map tr) (usedIds ++ [edgeId.map er])
      intro uid huid
      simp only [List.mem_append, List.mem_singleton] at huid
      rcases huid with hprev | rfl
      · obtain ⟨er', her', heid, hle⟩ := hused uid hprev
        exact ⟨er', her', heid, by omega⟩
      · exact ⟨er, her, rfl, by omega⟩
    · have hf : keyEq curKey (near.map er) = false := by
        cases hc : keyEq curKey (near.map er) <;> simp_all
      simp [hf]

/-- **Theorem 4b (Full DAG History Elision from empty prior history):**
When `priorIds = []` on a ranked DAG, `evalRecTrail` agrees identically with the
history-free `UNION ALL` traversal for every `minDepth`. -/
theorem evalRecTrail_eq_noHist_of_dag (edges targets : List (Row α))
    (near far edgeId targetKey : List String)
    (rank : List (Option α) → Nat)
    (hrankEq : ∀ a b, keyEq a b = true → rank a = rank b)
    (hinc : ∀ er ∈ edges, rank (near.map er) < rank (far.map er))
    (hIdRank : ∀ er₁ ∈ edges, ∀ er₂ ∈ edges,
      edgeId.map er₁ = edgeId.map er₂ → rank (far.map er₁) = rank (far.map er₂))
    (minDepth : Nat) (srcKey : List (Option α)) (srcCols : OutRow α) :
    evalRecTrail edges targets near far edgeId targetKey minDepth srcKey srcCols [] =
    if srcKey.any Option.isNone || srcKey.isEmpty then []
    else
      (List.range' minDepth (edges.length + 1 - minDepth)).flatMap (fun k =>
        match k with
        | 0 => [lookupCell srcCols]
        | k' + 1 => recTrailStepNoHist edges targets near far targetKey (k' + 1) srcKey) := by
  unfold evalRecTrail
  split
  · rfl
  · apply flatMap_congr_mem
    intro k _
    cases k with
    | zero => rfl
    | succ k' =>
      exact recTrailStep_eq_noHist_of_dag edges targets near far edgeId targetKey rank
        hrankEq hinc hIdRank (k' + 1) srcKey [] (fun _ h => by cases h)

/-! ## Theorem 5: Reachability for Recursive `EXISTS { MATCH (a)-[:R*1..]->(b) }` -/

/-- One step of deduplicated (`UNION`) key-only reachability: given a frontier of
reached node keys, compute all 1-hop successor target keys and deduplicate. -/
def reachStep (edges targets : List (Row α)) (near far targetKey : List String)
    (frontier : List (List (Option α))) : List (List (Option α)) :=
  uniqueBy id (frontier ++ frontier.flatMap fun curKey =>
    edges.flatMap fun er =>
      if keyEq curKey (near.map er) then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).map (targetKey.map)
      else [])

/-- Deduplicated (`UNION`) reachability seeded with the 1-hop neighbors of `srcKey`,
iterated `n` times. Starting one hop out handles `a = b` cycles faithfully. -/
def reachFromN (edges targets : List (Row α)) (near far targetKey : List String)
    (srcKey : List (Option α)) : Nat → List (List (Option α))
  | 0 =>
    uniqueBy id (edges.flatMap fun er =>
      if keyEq srcKey (near.map er) then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).map (targetKey.map)
      else [])
  | n + 1 => reachStep edges targets near far targetKey
      (reachFromN edges targets near far targetKey srcKey n)

/-- A walk of length `k ≥ 1` (without edge-distinctness) from `srcKey` to `dstKey`. -/
inductive Walk (edges targets : List (Row α)) (near far targetKey : List String) :
    Nat → List (Option α) → List (Option α) → Prop where
  | one {curKey dstKey : List (Option α)} {er tr : Row α} :
      er ∈ edges → keyEq curKey (near.map er) = true →
      tr ∈ targets → keyEq (far.map er) (targetKey.map tr) = true →
      targetKey.map tr = dstKey →
      Walk edges targets near far targetKey 1 curKey dstKey
  | step {k : Nat} {curKey midKey dstKey : List (Option α)} {er tr : Row α} :
      er ∈ edges → keyEq curKey (near.map er) = true →
      tr ∈ targets → keyEq (far.map er) (targetKey.map tr) = true →
      targetKey.map tr = midKey →
      Walk edges targets near far targetKey (k + 1) midKey dstKey →
      Walk edges targets near far targetKey (k + 2) curKey dstKey

/-- Target row tagging used by `recTrailStep` (`"t." ++ col`). -/
def tagTarget (tr : Row α) : Row α :=
  fun c => match c.data with | 't' :: '.' :: rest => tr ⟨rest⟩ | _ => none

/-- Extract the target key from a `"t."`-tagged row produced by `recTrailStep`. -/
def taggedKey (targetKey : List String) (r : Row α) : List (Option α) :=
  targetKey.map fun c => r ("t." ++ c)

private theorem taggedKey_tagTarget (targetKey : List String) (tr : Row α) :
    taggedKey targetKey (tagTarget tr) = targetKey.map tr := by
  induction targetKey with
  | nil => rfl
  | cons c rest ih =>
    simp only [taggedKey, List.map_cons, tagTarget] at ih ⊢
    congr 1

/-- Every trail produced by `recTrailStep` yields a `Walk` of the same length. -/
theorem walk_of_recTrailStep (edges targets : List (Row α))
    (near far edgeId targetKey : List String) :
    ∀ (k : Nat) (curKey : List (Option α)) (usedIds : List (List (Option α))) (r : Row α),
      r ∈ recTrailStep edges targets near far edgeId targetKey k curKey usedIds →
      Walk edges targets near far targetKey k curKey (taggedKey targetKey r)
  | 0, _, _, _, h => by simp [recTrailStep] at h
  | 1, curKey, usedIds, r, h => by
    simp only [recTrailStep, List.mem_flatMap] at h
    obtain ⟨er, her, hmem⟩ := h
    split at hmem
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [List.mem_map, List.mem_filter] at hmem
      obtain ⟨tr, ⟨htr, htk⟩, rfl⟩ := hmem
      exact .one her hcond.1 htr htk (taggedKey_tagTarget targetKey tr).symm
    · cases hmem
  | k + 2, curKey, usedIds, r, h => by
    simp only [recTrailStep, List.mem_flatMap] at h
    obtain ⟨er, her, hmem⟩ := h
    split at hmem
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [List.mem_flatMap, List.mem_filter] at hmem
      obtain ⟨tr1, ⟨htr1, htk1⟩, hrec⟩ := hmem
      exact .step her hcond.1 htr1 htk1 rfl
        (walk_of_recTrailStep edges targets near far edgeId targetKey (k + 1)
          (targetKey.map tr1) (usedIds ++ [edgeId.map er]) r hrec)
    · cases hmem

/-- Every `Walk` of length `≤ n + 1` reaches a key in `reachFromN … n`. -/
theorem mem_reachFromN_of_walk (edges targets : List (Row α))
    (near far targetKey : List String) :
    ∀ (n k : Nat) (srcKey dstKey : List (Option α)),
      k ≤ n + 1 →
      Walk edges targets near far targetKey k srcKey dstKey →
      dstKey ∈ reachFromN edges targets near far targetKey srcKey n := by
  intro n
  induction n with
  | zero =>
    intro k srcKey dstKey hk hw
    cases hw with
    | one her hke htr htk rfl =>
      simp only [reachFromN, CypherLean.mem_uniqueBy_id, List.mem_flatMap]
      refine ⟨_, her, ?_⟩
      simp only [hke, ↓reduceIte, List.mem_map, List.mem_filter]
      exact ⟨_, ⟨htr, htk⟩, rfl⟩
    | step => omega
  | succ m ih =>
    intro k srcKey dstKey hk hw
    -- Decompose: either k ≤ m + 1 (already in `reachFromN ... m`), or k = m + 2
    by_cases hle : k ≤ m + 1
    · simp only [reachFromN, reachStep, CypherLean.mem_uniqueBy_id, List.mem_append]
      exact Or.inl (ih k srcKey dstKey hle hw)
    · -- Peel off the LAST edge of a walk of length `m + 2`
      have hpeel : ∀ {len : Nat} {a c : List (Option α)},
          Walk edges targets near far targetKey (len + 2) a c →
          ∃ b er tr, Walk edges targets near far targetKey (len + 1) a b ∧
            er ∈ edges ∧ keyEq b (near.map er) = true ∧
            tr ∈ targets ∧ keyEq (far.map er) (targetKey.map tr) = true ∧
            targetKey.map tr = c := by
        intro len
        induction len with
        | zero =>
          intro a c hw2
          cases hw2 with
          | step her hke htr htk hmid hw1 =>
            cases hw1 with
            | one her2 hke2 htr2 htk2 hdst =>
              exact ⟨_, _, _, .one her hke htr htk hmid, her2, hke2, htr2, htk2, hdst⟩
        | succ l ihl =>
          intro a c hwl
          cases hwl with
          | step her hke htr htk hmid hrest =>
            obtain ⟨b, er2, tr2, hwb, her2, hke2, htr2, htk2, hdst⟩ := ihl hrest
            exact ⟨b, er2, tr2, .step her hke htr htk hmid hwb, her2, hke2, htr2, htk2, hdst⟩
      have hkeq : k = m + 2 := by omega
      subst hkeq
      obtain ⟨b, er, tr, hwb, her, hke, htr, htk, rfl⟩ := hpeel hw
      simp only [reachFromN, reachStep, CypherLean.mem_uniqueBy_id, List.mem_append, List.mem_flatMap]
      refine Or.inr ⟨b, ih (m + 1) srcKey b (Nat.le_refl _) hwb, er, her, ?_⟩
      simp only [hke, ↓reduceIte, List.mem_map, List.mem_filter]
      exact ⟨tr, ⟨htr, htk⟩, rfl⟩

/-- Conversely, every key in `reachFromN … n` is reachable by a `Walk` of length `≥ 1`. -/
theorem walk_of_mem_reachFromN (edges targets : List (Row α))
    (near far targetKey : List String) (srcKey : List (Option α)) :
    ∀ (n : Nat) (dstKey : List (Option α)),
      dstKey ∈ reachFromN edges targets near far targetKey srcKey n →
      ∃ k, 1 ≤ k ∧ Walk edges targets near far targetKey k srcKey dstKey
  | 0, dstKey, h => by
    simp only [reachFromN, CypherLean.mem_uniqueBy_id, List.mem_flatMap] at h
    obtain ⟨er, her, hmem⟩ := h
    split at hmem
    · rename_i hke
      simp only [List.mem_map, List.mem_filter] at hmem
      obtain ⟨tr, ⟨htr, htk⟩, rfl⟩ := hmem
      exact ⟨1, Nat.le_refl 1, .one her hke htr htk rfl⟩
    · simp at hmem
  | n + 1, dstKey, h => by
    simp only [reachFromN, reachStep, CypherLean.mem_uniqueBy_id, List.mem_append] at h
    rcases h with hprev | hnew
    · exact walk_of_mem_reachFromN edges targets near far targetKey srcKey n dstKey hprev
    · simp only [List.mem_flatMap] at hnew
      obtain ⟨b, hb, er, her, hmem⟩ := hnew
      split at hmem
      · rename_i hke
        simp only [List.mem_map, List.mem_filter] at hmem
        obtain ⟨tr, ⟨htr, htk⟩, rfl⟩ := hmem
        obtain ⟨k, hk1, hwb⟩ := walk_of_mem_reachFromN edges targets near far targetKey srcKey n b hb
        -- Append edge `(er, tr)` to the end of `hwb`
        have happ : ∀ {len : Nat} {a b' : List (Option α)},
            Walk edges targets near far targetKey len a b' →
            er ∈ edges → keyEq b' (near.map er) = true →
            tr ∈ targets → keyEq (far.map er) (targetKey.map tr) = true →
            Walk edges targets near far targetKey (len + 1) a (targetKey.map tr) := by
          intro len a b' hw
          induction hw with
          | one her1 hke1 htr1 htk1 hmid =>
            intro her2 hke2 htr2 htk2
            exact .step her1 hke1 htr1 htk1 hmid (.one her2 hke2 htr2 htk2 rfl)
          | step her1 hke1 htr1 htk1 hmid _ ih =>
            intro her2 hke2 htr2 htk2
            exact .step her1 hke1 htr1 htk1 hmid (ih her2 hke2 htr2 htk2)
        exact ⟨k + 1, by omega, happ hwb her hke htr htk⟩
      · simp at hmem

private theorem eq_of_keyEq : ∀ {a b : List (Option α)}, keyEq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [keyEq] at h
  | _ :: _, [], h => by simp [keyEq] at h
  | none :: _, _ :: _, h => by simp [keyEq] at h
  | some _ :: _, none :: _, h => by simp [keyEq] at h
  | some vx :: xs, some vy :: ys, h => by
    simp only [keyEq, List.length_cons, Nat.add_right_cancel_iff, beq_iff_eq,
      List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlen, hxy, hrest⟩ := h
    subst hxy
    have htail : keyEq xs ys = true := by simp [keyEq, hlen, hrest]
    rw [eq_of_keyEq htail]

/-- **Shortest walk is an edge-distinct trail:**
If `edgeId` uniquely determines the edge's `near` key (true whenever edge IDs
are primary keys on the edge table), then any `Walk` of length `k ≥ 1` implies
an edge-distinct trail in `recTrailStep` of some length `1 ≤ k' ≤ k` reaching
a tagged target row with key `dstKey`. -/
theorem recTrailStep_of_walk (edges targets : List (Row α))
    (near far edgeId targetKey : List String)
    (hIdNear : ∀ er₁ ∈ edges, ∀ er₂ ∈ edges,
      edgeId.map er₁ = edgeId.map er₂ → near.map er₁ = near.map er₂) :
    ∀ (k : Nat) (srcKey dstKey : List (Option α)),
      Walk edges targets near far targetKey k srcKey dstKey →
      ∃ k' r, 1 ≤ k' ∧ k' ≤ k ∧
        r ∈ recTrailStep edges targets near far edgeId targetKey k' srcKey [] ∧
        taggedKey targetKey r = dstKey := by
  have hgen : ∀ (n : Nat) (k : Nat) (srcKey dstKey : List (Option α))
      (usedIds : List (List (Option α))),
      k ≤ n →
      (∀ (len : Nat) (u : List (Option α)), len ≤ k →
        Walk edges targets near far targetKey len u dstKey →
        ∀ er ∈ edges, edgeId.map er ∈ usedIds → keyEq u (near.map er) = false) →
      Walk edges targets near far targetKey k srcKey dstKey →
      ∃ k' r, 1 ≤ k' ∧ k' ≤ k ∧
        r ∈ recTrailStep edges targets near far edgeId targetKey k' srcKey usedIds ∧
        taggedKey targetKey r = dstKey := by
    intro n
    induction n with
    | zero =>
      intro k _ _ _ hk _ hw
      cases hw <;> omega
    | succ m ih =>
      intro k srcKey dstKey usedIds hk hshort hw
      by_cases hsh : ∃ l, l < k ∧ Walk edges targets near far targetKey l srcKey dstKey
      · obtain ⟨l, hlk, hwl⟩ := hsh
        obtain ⟨k', r, hk1, hkl, hr, hdst⟩ := ih l srcKey dstKey usedIds (by omega)
          (fun len u hlen hwu er her huid => hshort len u (by omega) hwu er her huid) hwl
        exact ⟨k', r, hk1, by omega, hr, hdst⟩
      · cases hw with
        | @one _ _ er tr her hke htr htk hdst =>
          have hnc : usedIds.contains (edgeId.map er) = false := by
            cases hc : usedIds.contains (edgeId.map er)
            · rfl
            · exfalso
              have h1 := hshort 1 srcKey (Nat.le_refl 1) (.one her hke htr htk hdst) er her (List.elem_iff.mp hc)
              rw [hke] at h1; exact Bool.noConfusion h1
          refine ⟨1, tagTarget tr, Nat.le_refl 1, Nat.le_refl 1, ?_, (taggedKey_tagTarget targetKey tr).trans hdst⟩
          simp only [recTrailStep, List.mem_flatMap]
          refine ⟨er, her, ?_⟩
          simp only [hke, hnc, Bool.not_false, Bool.and_self, ↓reduceIte, List.mem_map, List.mem_filter]
          exact ⟨tr, ⟨htr, htk⟩, rfl⟩
        | @step k0 _ midKey _ er tr1 her hke htr1 htk1 hmid hrest =>
          have hnc : usedIds.contains (edgeId.map er) = false := by
            cases hc : usedIds.contains (edgeId.map er)
            · rfl
            · exfalso
              have h1 := hshort (k0 + 2) srcKey (Nat.le_refl _)
                (.step her hke htr1 htk1 hmid hrest) er her (List.elem_iff.mp hc)
              rw [hke] at h1; exact Bool.noConfusion h1
          have hshort' : ∀ (len : Nat) (u : List (Option α)), len ≤ k0 + 1 →
              Walk edges targets near far targetKey len u dstKey →
              ∀ er' ∈ edges, edgeId.map er' ∈ (usedIds ++ [edgeId.map er]) →
              keyEq u (near.map er') = false := by
            intro len u hlen hwu er' her' huid
            simp only [List.mem_append, List.mem_singleton] at huid
            rcases huid with hold | hnew
            · exact hshort len u (by omega) hwu er' her' hold
            · cases hc : keyEq u (near.map er')
              · rfl
              · exfalso
                have hu : u = near.map er' := eq_of_keyEq hc
                have hnear : near.map er' = near.map er := hIdNear er' her' er her hnew
                have hsrc : srcKey = near.map er := eq_of_keyEq hke
                have hsu : u = srcKey := hu.trans (hnear.trans hsrc.symm)
                subst hsu
                exact hsh ⟨len, by omega, hwu⟩
          obtain ⟨k', r, hk1, hkl, hr, hdst⟩ :=
            ih (k0 + 1) midKey dstKey (usedIds ++ [edgeId.map er]) (by omega) hshort' hrest
          cases k' with
          | zero => omega
          | succ k'' =>
            refine ⟨k'' + 2, r, by omega, by omega, ?_, hdst⟩
            simp only [recTrailStep, List.mem_flatMap]
            refine ⟨er, her, ?_⟩
            simp only [hke, hnc, Bool.not_false, Bool.and_self, ↓reduceIte, List.mem_flatMap,
              List.mem_filter]
            exact ⟨tr1, ⟨htr1, htk1⟩, hmid ▸ hr⟩
  intro k srcKey dstKey hw
  exact hgen k k srcKey dstKey [] (Nat.le_refl k) (fun _ _ _ _ _ _ h => by cases h) hw

/-- **Theorem 5 (Reachability for Recursive `EXISTS`):**
For two bound nodes `srcKey` and `dstKey` (including `srcKey = dstKey` cycles),
an edge-distinct trail of length `≥ 1` exists iff `dstKey` is in the deduplicated
(`UNION`) reachability set seeded with 1-hop neighbors of `srcKey` and iterated
at most `edges.length` times. -/
theorem exists_trail_iff_reachable (edges targets : List (Row α))
    (near far edgeId targetKey : List String)
    (hIdNear : ∀ er₁ ∈ edges, ∀ er₂ ∈ edges,
      edgeId.map er₁ = edgeId.map er₂ → near.map er₁ = near.map er₂)
    (srcKey dstKey : List (Option α)) :
    (∃ k r, 1 ≤ k ∧
      r ∈ recTrailStep edges targets near far edgeId targetKey k srcKey [] ∧
      taggedKey targetKey r = dstKey) ↔
    dstKey ∈ reachFromN edges targets near far targetKey srcKey edges.length := by
  constructor
  · intro ⟨k, r, hk1, hr, hdst⟩
    have hle : k ≤ edges.length := by
      match Nat.lt_or_ge edges.length k with
      | .inr h => exact h
      | .inl hgt =>
        have hav : availEdges edges edgeId [] = edges.length := by
          unfold availEdges
          rw [List.filter_eq_self.mpr (fun _ _ => by simp)]
        have hnil := recTrailStep_gt_avail edges targets near far edgeId targetKey k srcKey [] (by omega)
        rw [hnil] at hr; cases hr
    have hw := walk_of_recTrailStep edges targets near far edgeId targetKey k srcKey [] r hr
    rw [hdst] at hw
    exact mem_reachFromN_of_walk edges targets near far targetKey edges.length k srcKey dstKey
      (by omega) hw
  · intro hmem
    obtain ⟨k, hk1, hw⟩ := walk_of_mem_reachFromN edges targets near far targetKey srcKey
      edges.length dstKey hmem
    obtain ⟨k', r, hk1', _, hr, hdst⟩ :=
      recTrailStep_of_walk edges targets near far edgeId targetKey hIdNear k srcKey dstKey hw
    exact ⟨k', r, hk1', hr, hdst⟩

end
end CypherLean.Optimize
