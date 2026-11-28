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

end
end CypherLean.Optimize
