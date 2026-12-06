import CypherLean.Optimize.ReachExists

/-!
# Certified Shortest-Path Length (`Item.minDepthReach`) & Optimizer Pass

Proves exact shortest-path soundness for keyed minimum-depth recursion
(`Item.minDepthReach`, rendered as DuckDB `WITH RECURSIVE ... USING KEY` and
PostgreSQL `WITH RECURSIVE ... GROUP BY ... MIN("_depth")`):

- `ReachWalk`: inductive relation for valid `d`-hop walks (`d ≥ 1`) over `edges`
  and `targets`.
- `minDepthFromN_nodup_keys`: every reached target key appears at most once in
  `minDepthFromN ... n`.
- `minDepthFromN_sound`: `(k, d) ∈ minDepthFromN ... n` iff `1 ≤ d ≤ n + 1` and
  `d` is the exact minimum hop count of any `ReachWalk` from `srcKey` to `k`.
- `shortest_walk_le_edges`: any `ReachWalk` can be shortened to length
  `≤ edges.length` by shortcutting repeated edges (pigeonhole principle).
- `evalMinDepthReach_exact_shortest`: at `n = edges.length`, `minDepthFromN`
  computes the exact shortest-path length for every reachable target key.
- `minDepthFromN_keys_mem_iff_reachFromN`: `minDepthFromN` reaches the exact
  same set of keys as `reachFromN`.
- `minDepthToReach` / `minDepthToReach_sound` / `minDepthToReach_outputNames`:
  optimizer pass rewriting `Item.minDepthReach` to `Item.reach` inside `EXISTS`
  subqueries that never reference `"_depth"`.
- `shortestPathQuery`: helper constructing a `SELECT` over `Item.minDepthReach`
  returning the target key columns and `"_depth"` as `"length"`.
-/

namespace CypherLean.Sql

open CypherLean Optimize

set_option linter.unusedSectionVars false

section ShortestPathSemantics
variable {α : Type} [Scalar α] [DecidableEq α]

/-- A single hop from node key `u` to target node key `v` across `edges` and `targets`. -/
def OneHop (edges targets : List (Row α)) (near far targetKey : List String)
    (u v : List (Option α)) : Prop :=
  ∃ er ∈ edges, keyEq u (near.map er) = true ∧
    ∃ tr ∈ targets, keyEq (far.map er) (targetKey.map tr) = true ∧
      v = targetKey.map tr

/-- A valid walk of length `d` (`d ≥ 1`) from `u` to `v` over `edges` and `targets`. -/
inductive ReachWalk (edges targets : List (Row α)) (near far targetKey : List String) :
    List (Option α) → List (Option α) → Nat → Prop
  | single {u v : List (Option α)} :
      OneHop edges targets near far targetKey u v →
      ReachWalk edges targets near far targetKey u v 1
  | step {u w v : List (Option α)} {d : Nat} :
      ReachWalk edges targets near far targetKey u w d →
      OneHop edges targets near far targetKey w v →
      ReachWalk edges targets near far targetKey u v (d + 1)

theorem ReachWalk.pos {edges targets : List (Row α)} {near far targetKey : List String}
    {u v : List (Option α)} {d : Nat}
    (h : ReachWalk edges targets near far targetKey u v d) : 1 ≤ d := by
  cases h with
  | single _ => exact Nat.le_refl 1
  | step _ _ => omega

private theorem mem_oneHopList_iff (edges targets : List (Row α))
    (near far targetKey : List String) (u v : List (Option α)) :
    v ∈ (edges.flatMap fun er =>
      if keyEq u (near.map er) then
        (targets.filter fun tr => keyEq (far.map er) (targetKey.map tr)).map (targetKey.map)
      else []) ↔ OneHop edges targets near far targetKey u v := by
  simp only [List.mem_flatMap, OneHop]
  constructor
  · rintro ⟨er, her, hv⟩
    split at hv
    · rename_i hnear
      simp only [List.mem_map, List.mem_filter] at hv
      obtain ⟨tr, ⟨htr, hfar⟩, rfl⟩ := hv
      exact ⟨er, her, hnear, tr, htr, hfar, rfl⟩
    · simp at hv
  · rintro ⟨er, her, hnear, tr, htr, hfar, rfl⟩
    refine ⟨er, her, ?_⟩
    rw [if_pos hnear]
    simp only [List.mem_map, List.mem_filter]
    exact ⟨tr, ⟨htr, hfar⟩, rfl⟩

private theorem nodup_append_of_disjoint {β : Type} :
    ∀ {l₁ l₂ : List β}, l₁.Nodup → l₂.Nodup → (∀ x ∈ l₁, x ∉ l₂) → (l₁ ++ l₂).Nodup
  | [], _, _, h2, _ => h2
  | a :: as, l₂, h1, h2, hdisj => by
    have ⟨ha, has⟩ := List.nodup_cons.mp h1
    refine List.nodup_cons.mpr ⟨?_, nodup_append_of_disjoint has h2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact ha h
    · exact hdisj a (List.mem_cons_self ..) h

private theorem contains_eq_false_iff_not_mem {β : Type} [BEq β] [LawfulBEq β]
    {l : List β} {x : β} : l.contains x = false ↔ x ∉ l := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

private theorem mem_minDepthStep_iff (edges targets : List (Row α))
    (near far targetKey : List String) (depth : Nat)
    (reached : List (List (Option α) × Nat)) (k : List (Option α)) (d : Nat) :
    (k, d) ∈ minDepthStep edges targets near far targetKey depth reached ↔
      (k, d) ∈ reached ∨
      (d = depth ∧ k ∉ reached.map Prod.fst ∧
        ∃ w ∈ reached.map Prod.fst, OneHop edges targets near far targetKey w k) := by
  unfold minDepthStep
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (h | ⟨x, hx, hpair⟩)
    · exact Or.inl h
    · cases hpair
      rw [List.mem_filter, Bool.not_eq_true', contains_eq_false_iff_not_mem,
        mem_uniqueBy_id, List.mem_flatMap] at hx
      obtain ⟨⟨w, hw, hhop⟩, hnot⟩ := hx
      exact Or.inr ⟨rfl, hnot, w, hw, (mem_oneHopList_iff ..).mp hhop⟩
  · rintro (h | ⟨rfl, hnot, w, hw, hhop⟩)
    · exact Or.inl h
    · right
      refine ⟨k, ?_, rfl⟩
      rw [List.mem_filter, Bool.not_eq_true', contains_eq_false_iff_not_mem,
        mem_uniqueBy_id, List.mem_flatMap]
      exact ⟨⟨w, hw, (mem_oneHopList_iff ..).mpr hhop⟩, hnot⟩

/-- Every key in `minDepthFromN ... n` appears at most once. -/
theorem minDepthFromN_nodup_keys (edges targets : List (Row α))
    (near far targetKey : List String) (srcKey : List (Option α)) :
    ∀ n : Nat, ((minDepthFromN edges targets near far targetKey srcKey n).map Prod.fst).Nodup
  | 0 => by
    simp only [minDepthFromN, List.map_map]
    have hcomp : (Prod.fst ∘ fun (x : List (Option α)) => (x, (1 : Nat))) = id := by funext x; rfl
    rw [hcomp, List.map_id]
    exact uniqueBy_id_nodup _
  | n + 1 => by
    simp only [minDepthFromN, minDepthStep, List.map_append, List.map_map]
    have hcomp : (Prod.fst ∘ fun (x : List (Option α)) => (x, n + 2)) = id := by funext x; rfl
    rw [hcomp, List.map_id]
    refine nodup_append_of_disjoint
      (minDepthFromN_nodup_keys edges targets near far targetKey srcKey n)
      ((uniqueBy_id_nodup _).filter _) ?_
    intro a ha hb
    rw [List.mem_filter, Bool.not_eq_true', contains_eq_false_iff_not_mem] at hb
    exact hb.2 ha

/-- Existence of a minimum-length `ReachWalk` given any `ReachWalk`. -/
private theorem exists_min_reachWalk (edges targets : List (Row α))
    (near far targetKey : List String) (u v : List (Option α)) :
    ∀ d : Nat, ReachWalk edges targets near far targetKey u v d →
      ∃ d₀ ≤ d, ReachWalk edges targets near far targetKey u v d₀ ∧
        ∀ d' < d₀, ¬ ReachWalk edges targets near far targetKey u v d' := by
  intro d
  refine Nat.strongRecOn d ?_
  intro d ih hw
  by_cases hmin : ∀ d' < d, ¬ ReachWalk edges targets near far targetKey u v d'
  · exact ⟨d, Nat.le_refl d, hw, hmin⟩
  · have hex : ∃ d' < d, ReachWalk edges targets near far targetKey u v d' :=
      Classical.byContradiction fun hne =>
        hmin fun d' hd' hw' => hne ⟨d', hd', hw'⟩
    obtain ⟨d', hd', hw'⟩ := hex
    obtain ⟨d₀, hd₀_le, hw₀, hmin₀⟩ := ih d' hd' hw'
    exact ⟨d₀, Nat.le_trans hd₀_le (Nat.le_of_lt hd'), hw₀, hmin₀⟩

/-- Exact characterization of `minDepthFromN`: `(k, d)` is present iff `1 ≤ d ≤ n + 1`
and `d` is the shortest-path length from `srcKey` to `k`. -/
theorem minDepthFromN_sound (edges targets : List (Row α))
    (near far targetKey : List String) (srcKey : List (Option α)) :
    ∀ (n : Nat) (k : List (Option α)) (d : Nat),
      (k, d) ∈ minDepthFromN edges targets near far targetKey srcKey n ↔
        1 ≤ d ∧ d ≤ n + 1 ∧
        ReachWalk edges targets near far targetKey srcKey k d ∧
        ∀ d' < d, ¬ ReachWalk edges targets near far targetKey srcKey k d'
  | 0, k, d => by
    simp only [minDepthFromN, List.mem_map, Prod.mk.injEq, mem_uniqueBy_id, mem_oneHopList_iff]
    constructor
    · rintro ⟨x, hx, rfl, rfl⟩
      refine ⟨Nat.le_refl 1, Nat.le_refl 1, .single hx, ?_⟩
      intro d' hd' hw
      have := hw.pos
      omega
    · rintro ⟨hd1, hd2, hw, _⟩
      have hd : d = 1 := by omega
      subst hd
      cases hw with
      | single h => exact ⟨k, h, rfl, rfl⟩
      | step hw' _ =>
        have := hw'.pos
        omega
  | n + 1, k, d => by
    have ih := minDepthFromN_sound edges targets near far targetKey srcKey n
    have hseen_iff : ∀ x, x ∈ (minDepthFromN edges targets near far targetKey srcKey n).map Prod.fst ↔
        ∃ d' ≤ n + 1, ReachWalk edges targets near far targetKey srcKey x d' := by
      intro x
      simp only [List.mem_map, Prod.exists]
      constructor
      · rintro ⟨a, b, hmem, rfl⟩
        have ⟨_, hle, hw, _⟩ := (ih a b).mp hmem
        exact ⟨b, hle, hw⟩
      · rintro ⟨d', hle, hw⟩
        obtain ⟨d₀, hd₀_le, hw₀, hmin₀⟩ := exists_min_reachWalk edges targets near far targetKey srcKey x d' hw
        exact ⟨x, d₀, (ih x d₀).mpr ⟨hw₀.pos, Nat.le_trans hd₀_le hle, hw₀, hmin₀⟩, rfl⟩
    rw [minDepthFromN, mem_minDepthStep_iff]
    constructor
    · rintro (hprev | ⟨rfl, hx_not_seen, w, hw_seen, hhop⟩)
      · have ⟨h1, h2, hw, hmin⟩ := (ih k d).mp hprev
        exact ⟨h1, Nat.le_succ_of_le h2, hw, hmin⟩
      · obtain ⟨dw, hdw_le, hwalk_w⟩ := (hseen_iff w).mp hw_seen
        have hnot_le : ∀ d' ≤ n + 1, ¬ ReachWalk edges targets near far targetKey srcKey k d' := by
          intro d' hd' hw'
          exact hx_not_seen ((hseen_iff k).mpr ⟨d', hd', hw'⟩)
        have hdw_eq : dw = n + 1 := Classical.byContradiction fun hne =>
          hnot_le (dw + 1) (by omega) (.step hwalk_w hhop)
        subst hdw_eq
        refine ⟨by omega, Nat.le_refl _, .step hwalk_w hhop, ?_⟩
        intro d' hd'
        exact hnot_le d' (by omega)
    · rintro ⟨h1, h2, hw, hmin⟩
      by_cases hle : d ≤ n + 1
      · exact Or.inl ((ih k d).mpr ⟨h1, hle, hw, hmin⟩)
      · have hd : d = n + 2 := by omega
        subst hd
        right
        refine ⟨rfl, ?_, ?_⟩
        · intro hmem
          obtain ⟨d', hd', hw'⟩ := (hseen_iff k).mp hmem
          exact hmin d' (by omega) hw'
        · cases hw with
          | step hwalk_w hhop =>
            exact ⟨_, (hseen_iff _).mpr ⟨n + 1, Nat.le_refl _, hwalk_w⟩, hhop⟩

/-! ### Pigeonhole bound: shortest walk has length `≤ edges.length` -/

private theorem nodup_length_le_of_subset {β : Type} [DecidableEq β] :
    ∀ {l₁ l₂ : List β}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, l₂, hnd, hsub => by
    have ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h => by subst h; exact ha_not hx)).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hle := nodup_length_le_of_subset has_nd hsub'
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
    have herase : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha_mem
    simp only [List.length_cons]
    omega

private theorem exists_dup_of_not_nodup {β : Type} :
    ∀ {l : List β}, ¬ l.Nodup →
      ∃ (p m s : List β) (x : β), l = p ++ x :: m ++ x :: s
  | [], h => absurd List.nodup_nil h
  | a :: as, h => by
    by_cases ha : a ∈ as
    · obtain ⟨m, s, rfl⟩ := List.append_of_mem ha
      exact ⟨[], m, s, a, rfl⟩
    · have hnot : ¬ as.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨ha, hnd⟩)
      obtain ⟨p, m, s, x, rfl⟩ := exists_dup_of_not_nodup hnot
      exact ⟨a :: p, m, s, x, rfl⟩

/-- Explicit edge-witnessed walk as a list of `(edgeRow, nextVertex)` steps. -/
private def ValidSteps (edges targets : List (Row α)) (near far targetKey : List String)
    (u : List (Option α)) : List (Nat × List (Option α)) → List (Option α) → Prop
  | [], v => u = v
  | (idx, w) :: rest, v =>
    ∃ hidx : idx < edges.length,
      let er := edges[idx]
      keyEq u (near.map er) = true ∧
      (∃ tr ∈ targets, keyEq (far.map er) (targetKey.map tr) = true ∧ w = targetKey.map tr) ∧
      ValidSteps edges targets near far targetKey w rest v

private theorem validSteps_append {edges targets : List (Row α)} {near far targetKey : List String}
    {u v : List (Option α)} :
    ∀ {s₁ s₂ : List (Nat × List (Option α))},
      ValidSteps edges targets near far targetKey u (s₁ ++ s₂) v ↔
        ∃ w, ValidSteps edges targets near far targetKey u s₁ w ∧
          ValidSteps edges targets near far targetKey w s₂ v
  | [], s₂ => by
    simp only [List.nil_append, ValidSteps]
    constructor
    · intro h; exact ⟨u, rfl, h⟩
    · rintro ⟨w, rfl, h⟩; exact h
  | (idx, x) :: rest, s₂ => by
    simp only [List.cons_append, ValidSteps]
    constructor
    · rintro ⟨hidx, hnear, htr, hrest⟩
      obtain ⟨w, hw1, hw2⟩ := (validSteps_append (s₁ := rest) (s₂ := s₂)).mp hrest
      exact ⟨w, ⟨hidx, hnear, htr, hw1⟩, hw2⟩
    · rintro ⟨w, ⟨hidx, hnear, htr, hw1⟩, hw2⟩
      exact ⟨hidx, hnear, htr, (validSteps_append (s₁ := rest) (s₂ := s₂)).mpr ⟨w, hw1, hw2⟩⟩

private theorem validSteps_of_reachWalk {edges targets : List (Row α)}
    {near far targetKey : List String} {u v : List (Option α)} {d : Nat}
    (hw : ReachWalk edges targets near far targetKey u v d) :
    ∃ steps : List (Nat × List (Option α)),
      steps.length = d ∧ ValidSteps edges targets near far targetKey u steps v := by
  induction hw with
  | single h =>
    obtain ⟨er, her, hnear, tr, htr, hfar, rfl⟩ := h
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem her
    exact ⟨[(idx, targetKey.map tr)], rfl, hidx, hnear, ⟨tr, htr, hfar, rfl⟩, rfl⟩
  | step _ hhop ih =>
    obtain ⟨steps, hlen, hvs⟩ := ih
    obtain ⟨er, her, hnear, tr, htr, hfar, rfl⟩ := hhop
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem her
    refine ⟨steps ++ [(idx, targetKey.map tr)], by simp [hlen], ?_⟩
    rw [validSteps_append]
    exact ⟨_, hvs, hidx, hnear, ⟨tr, htr, hfar, rfl⟩, rfl⟩

private theorem reachWalk_prepend {edges targets : List (Row α)}
    {near far targetKey : List String} {u w v : List (Option α)} {d : Nat}
    (hhop : OneHop edges targets near far targetKey u w)
    (hw : ReachWalk edges targets near far targetKey w v d) :
    ReachWalk edges targets near far targetKey u v (d + 1) := by
  induction hw with
  | single h => exact .step (.single hhop) h
  | step _ h ih => exact .step ih h

private theorem reachWalk_of_validSteps {edges targets : List (Row α)}
    {near far targetKey : List String} :
    ∀ {steps : List (Nat × List (Option α))} {u v : List (Option α)},
      steps ≠ [] →
      ValidSteps edges targets near far targetKey u steps v →
      ReachWalk edges targets near far targetKey u v steps.length
  | [], _, _, h, _ => absurd rfl h
  | [(idx, w)], u, v, _, ⟨hidx, hnear, ⟨tr, htr, hfar, hw_eq⟩, hv_eq⟩ => by
    simp only [ValidSteps] at hv_eq
    subst hw_eq; subst hv_eq
    exact .single ⟨edges[idx], List.getElem_mem hidx, hnear, tr, htr, hfar, rfl⟩
  | (idx, w) :: s :: rest, u, v, _, ⟨hidx, hnear, ⟨tr, htr, hfar, hw_eq⟩, hrest⟩ => by
    subst hw_eq
    have hhop : OneHop edges targets near far targetKey u (targetKey.map tr) :=
      ⟨edges[idx], List.getElem_mem hidx, hnear, tr, htr, hfar, rfl⟩
    have hw := reachWalk_of_validSteps (List.cons_ne_nil s rest) hrest
    simpa [List.length_cons] using reachWalk_prepend hhop hw

private theorem validSteps_indices_lt {edges targets : List (Row α)}
    {near far targetKey : List String} :
    ∀ {steps : List (Nat × List (Option α))} {u v : List (Option α)},
      ValidSteps edges targets near far targetKey u steps v →
      ∀ idx ∈ steps.map Prod.fst, idx < edges.length
  | [], _, _, _, _, h => by simp at h
  | (idx, w) :: rest, u, v, ⟨hidx, _, _, hrest⟩, x, hx => by
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hidx
    · exact validSteps_indices_lt hrest x hx

private theorem list_map_eq_append_cons {β γ : Type} {f : β → γ} :
    ∀ {l : List β} {p s : List γ} {x : γ},
      l.map f = p ++ x :: s →
      ∃ (lp ls : List β) (b : β), l = lp ++ b :: ls ∧ lp.map f = p ∧ f b = x ∧ ls.map f = s
  | [], p, _, _, h => by
    cases p <;> simp at h
  | a :: as, [], s, x, h => by
    simp only [List.nil_append, List.map_cons, List.cons.injEq] at h
    exact ⟨[], as, a, rfl, rfl, h.1, h.2⟩
  | a :: as, p0 :: ps, s, x, h => by
    simp only [List.cons_append, List.map_cons, List.cons.injEq] at h
    obtain ⟨lp, ls, b, rfl, hlp, hfb, hls⟩ := list_map_eq_append_cons h.2
    exact ⟨a :: lp, ls, b, rfl, by simp [h.1, hlp], hfb, hls⟩

/-- Any `ReachWalk` can be shortened to length at most `edges.length` by shortcutting
between repeated edges. -/
theorem shortest_walk_le_edges (edges targets : List (Row α))
    (near far targetKey : List String) (srcKey k : List (Option α)) :
    ∀ d : Nat, ReachWalk edges targets near far targetKey srcKey k d →
      ∃ d' ≤ d, d' ≤ edges.length ∧ ReachWalk edges targets near far targetKey srcKey k d' := by
  intro d
  refine Nat.strongRecOn d ?_
  intro d ih hw
  by_cases hle : d ≤ edges.length
  · exact ⟨d, Nat.le_refl d, hle, hw⟩
  · obtain ⟨steps, hlen, hvs⟩ := validSteps_of_reachWalk hw
    have hnot_nd : ¬ (steps.map Prod.fst).Nodup := by
      intro hnd
      have hsub : ∀ x ∈ steps.map Prod.fst, x ∈ List.range edges.length := fun x hx =>
        List.mem_range.mpr (validSteps_indices_lt hvs x hx)
      have hcard := nodup_length_le_of_subset hnd hsub
      simp only [List.length_map, List.length_range, hlen] at hcard
      omega
    obtain ⟨p, m, s, idx, hdecomp⟩ := exists_dup_of_not_nodup hnot_nd
    rw [List.append_assoc] at hdecomp
    obtain ⟨lp, lrest, b1, rfl, _, hb1, hlrest⟩ := list_map_eq_append_cons hdecomp
    obtain ⟨lm, ls, b2, rfl, _, hb2, _⟩ := list_map_eq_append_cons hlrest
    rcases b1 with ⟨i1, w1⟩
    rcases b2 with ⟨i2, w2⟩
    simp only at hb1 hb2
    cases hb1; cases hb2
    -- Shortcutting from the start of `b1` directly to `w2` via the same edge `idx`:
    have hvs1 := (validSteps_append (s₁ := lp) (s₂ := (idx, w1) :: (lm ++ (idx, w2) :: ls))).mp hvs
    obtain ⟨u1, hlp_vs, hidx1, hnear1, _, hmid_vs⟩ := hvs1
    have hvs2 := (validSteps_append (s₁ := lm) (s₂ := (idx, w2) :: ls)).mp hmid_vs
    obtain ⟨u2, _, _, _, htr2, hls_vs⟩ := hvs2
    let steps' : List (Nat × List (Option α)) := lp ++ (idx, w2) :: ls
    have hvs' : ValidSteps edges targets near far targetKey srcKey steps' k := by
      rw [validSteps_append]
      exact ⟨u1, hlp_vs, hidx1, hnear1, htr2, hls_vs⟩
    have hne' : steps' ≠ [] := by
      simp [steps']
    have hlen_lt : steps'.length < d := by
      simp only [steps', List.length_append, List.length_cons] at hlen ⊢
      omega
    have hw' : ReachWalk edges targets near far targetKey srcKey k steps'.length :=
      reachWalk_of_validSteps hne' hvs'
    obtain ⟨d', hd'_le, hd'_edges, hw''⟩ := ih steps'.length hlen_lt hw'
    exact ⟨d', Nat.le_trans hd'_le (Nat.le_of_lt hlen_lt), hd'_edges, hw''⟩

/-- At `n = edges.length`, `minDepthFromN` computes the exact shortest-path length
for every reachable target key. -/
theorem evalMinDepthReach_exact_shortest (edges targets : List (Row α))
    (near far targetKey : List String) (srcKey : List (Option α))
    (_hsrc : !srcKey.any Option.isNone && !srcKey.isEmpty)
    (k : List (Option α)) (d : Nat) :
    (k, d) ∈ minDepthFromN edges targets near far targetKey srcKey edges.length ↔
      ReachWalk edges targets near far targetKey srcKey k d ∧
      ∀ d' < d, ¬ ReachWalk edges targets near far targetKey srcKey k d' := by
  rw [minDepthFromN_sound]
  constructor
  · rintro ⟨_, _, hw, hmin⟩
    exact ⟨hw, hmin⟩
  · rintro ⟨hw, hmin⟩
    obtain ⟨d', hd'_le, hd'_edges, hw'⟩ := shortest_walk_le_edges edges targets near far targetKey srcKey k d hw
    have hd_eq : d' = d := Classical.byContradiction fun hne =>
      hmin d' (by omega) hw'
    subst hd_eq
    exact ⟨hw.pos, Nat.le_succ_of_le hd'_edges, hw, hmin⟩

/-- `minDepthFromN` reaches the exact same set of target keys as `reachFromN`. -/
theorem minDepthFromN_keys_mem_iff_reachFromN (edges targets : List (Row α))
    (near far targetKey : List String) (srcKey : List (Option α)) :
    ∀ (n : Nat) (k : List (Option α)),
      k ∈ (minDepthFromN edges targets near far targetKey srcKey n).map Prod.fst ↔
      k ∈ reachFromN edges targets near far targetKey srcKey n
  | 0, k => by
    simp only [minDepthFromN, reachFromN, List.map_map]
    have hcomp : (Prod.fst ∘ fun (x : List (Option α)) => (x, (1 : Nat))) = id := by funext x; rfl
    rw [hcomp, List.map_id]
  | n + 1, k => by
    have ih := minDepthFromN_keys_mem_iff_reachFromN edges targets near far targetKey srcKey n
    simp only [minDepthFromN, reachFromN, reachStep, mem_uniqueBy_id, List.mem_append,
      List.mem_flatMap]
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨k', d⟩, hmem, hk_eq⟩
      simp only at hk_eq; subst hk_eq
      rcases (mem_minDepthStep_iff ..).mp hmem with hprev | ⟨_, _, w, hw, hhop⟩
      · exact Or.inl ((ih k').mp (List.mem_map.mpr ⟨(k', d), hprev, rfl⟩))
      · exact Or.inr ⟨w, (ih w).mp hw, (List.mem_flatMap.mp ((mem_oneHopList_iff ..).mpr hhop))⟩
    · rintro (hreach | ⟨w, hw, hhop⟩)
      · obtain ⟨⟨k', d⟩, hmem, hk_eq⟩ := List.mem_map.mp ((ih k).mpr hreach)
        simp only at hk_eq; subst hk_eq
        exact ⟨(k', d), (mem_minDepthStep_iff ..).mpr (Or.inl hmem), rfl⟩
      · have hhop' : OneHop edges targets near far targetKey w k :=
          (mem_oneHopList_iff ..).mp (List.mem_flatMap.mpr hhop)
        by_cases hseen : k ∈ (minDepthFromN edges targets near far targetKey srcKey n).map Prod.fst
        · obtain ⟨⟨k', d⟩, hmem, hk_eq⟩ := List.mem_map.mp hseen
          simp only at hk_eq; subst hk_eq
          exact ⟨(k', d), (mem_minDepthStep_iff ..).mpr (Or.inl hmem), rfl⟩
        · exact ⟨(k, n + 2), (mem_minDepthStep_iff ..).mpr (Or.inr ⟨rfl, hseen, w, (ih w).mpr hw, hhop'⟩), rfl⟩

end ShortestPathSemantics

/-! ## Shortest-path query constructor -/

/-- Construct a `SELECT` over `Item.minDepthReach` returning the target key columns
(named by `tk`) and `"_depth"` as `"length"`. -/
def shortestPathQuery (et : String) (near far : List String)
    (tt : String) (tk : List String) (srcKey : List Expr) : Query :=
  .mk false
    (tk.map (fun c => (.col 0 0 ("t." ++ c), c)) ++ [(.col 0 0 "_depth", "length")])
    [.item (.minDepthReach et near far tt tk srcKey)]
    [] none [] 0 none

/-! ## Optimizer pass: `minDepthToReach` -/

/-- Replace an `EXISTS` subquery over `Item.minDepthReach` whose `WHERE` clause only
reads target key columns `"t." ++ c` (never `"_depth"`) with a first-witness subquery
over `Item.reach`. -/
def minDepthToReachSub (lvl : Nat) (q : Select) : Select :=
  match q with
  | .mk _ _ [.item (.minDepthReach et near far tt tk sk)] filter none _ off lim =>
    if off == 0 && lim != some 0 &&
        exprsAllCols (some lvl) (onlyColsPred lvl 0 (tk.map ("t." ++ ·))) (lvl + 1) filter then
      .mk false [(.lit (.int 1), "one")] [.item (.reach et near far tt tk sk)] filter none [] 0 (some 1)
    else q
  | _ => q

/-- Rewrite `EXISTS` subqueries inside a predicate evaluated at stack length `lvl`. -/
def minDepthToReachExpr (lvl : Nat) : Expr → Expr
  | .exists q => .exists (minDepthToReachSub lvl q)
  | .and a b => .and (minDepthToReachExpr lvl a) (minDepthToReachExpr lvl b)
  | .or a b => .or (minDepthToReachExpr lvl a) (minDepthToReachExpr lvl b)
  | .not a => .not (minDepthToReachExpr lvl a)
  | e => e

/-- Rewrite the `WHERE` predicates of one `SELECT` at query level `lvl`. -/
def minDepthToReachSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter.map (minDepthToReachExpr (lvl + 1))) grp ord off lim
  | q => q

/-- **Keyed shortest-path to reachability**: inside `EXISTS` subqueries where `"_depth"`
is unused, replace `Item.minDepthReach` with plain `Item.reach`. -/
def minDepthToReach (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) minDepthToReachSelect 0

theorem minDepthToReach_outputNames (q : Query) :
    (minDepthToReach q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ q => by cases q <;> rfl) 0 q

section PassSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem tAppend_ne_depth (c : String) : ("t." ++ c == "_depth") = false := by
  have h : "t." ++ c ≠ "_depth" := by
    intro heq
    have hd := congrArg String.data heq
    simp [String.data_append] at hd
  exact beq_false_of_ne h

private theorem minDepthReachRow_agree_reachRow (tk : List String) (k : List (Option α)) (d : Nat) :
    ∀ c ∈ tk.map ("t." ++ ·), minDepthReachRow tk (k, d) c = reachRow tk k c := by
  intro c hc
  obtain ⟨c', _, rfl⟩ := List.mem_map.mp hc
  simp [minDepthReachRow, tAppend_ne_depth]

private theorem exists_evalMinDepthReach_iff_evalReach (edges targets : List (Row α))
    (near far tk : List String) (src : List (Option α)) (P : Row α → Bool)
    (hP : ∀ r₁ r₂ : Row α, (∀ c ∈ tk.map ("t." ++ ·), r₁ c = r₂ c) → P r₁ = P r₂) :
    (evalMinDepthReach edges targets near far tk src).any P =
    (evalReach edges targets near far tk src).any P := by
  unfold evalMinDepthReach evalReach
  split
  · rfl
  · apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_map, Prod.exists]
    constructor
    · rintro ⟨r, ⟨k, d, hmem, rfl⟩, hr⟩
      have hk_in : k ∈ (minDepthFromN edges targets near far tk src edges.length).map Prod.fst :=
        List.mem_map.mpr ⟨(k, d), hmem, rfl⟩
      have hk_reach := (minDepthFromN_keys_mem_iff_reachFromN edges targets near far tk src edges.length k).mp hk_in
      refine ⟨reachRow tk k, ⟨k, hk_reach, rfl⟩, ?_⟩
      rwa [← hP (minDepthReachRow tk (k, d)) (reachRow tk k) (minDepthReachRow_agree_reachRow tk k d)]
    · rintro ⟨r, ⟨k, hk_reach, rfl⟩, hr⟩
      have hk_in := (minDepthFromN_keys_mem_iff_reachFromN edges targets near far tk src edges.length k).mpr hk_reach
      obtain ⟨⟨k', d⟩, hmem, hk_eq⟩ := List.mem_map.mp hk_in
      simp only at hk_eq
      subst hk_eq
      refine ⟨minDepthReachRow tk (k', d), ⟨k', d, hmem, rfl⟩, ?_⟩
      rwa [hP (minDepthReachRow tk (k', d)) (reachRow tk k') (minDepthReachRow_agree_reachRow tk k' d)]

private theorem isEmpty_single_reach (db : Tables α) (S : Stack α) (items : List (Expr × String))
    (i : Item) (filter : List Expr) :
    (evalSelect db S (.mk false items [.item i] filter none [] 0 (some 1))).isEmpty =
    !(evalItem db S [] i).any (fun r => holdsAll db (S ++ [[r]]) filter) := by
  apply Bool.eq_iff_iff.mpr
  simp only [evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, Bool.false_eq_true, ↓reduceIte, orderRows_nil, window, List.drop_zero,
    List.isEmpty_iff, List.take_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', List.any_eq_false, List.mem_map]
  constructor
  · rintro (h | h)
    · exact absurd h (by decide)
    · intro r hr
      have hf := h [r] ⟨r, hr, rfl⟩
      simpa using hf
  · intro hall
    right
    intro lv hlv hf
    obtain ⟨r, hr, rfl⟩ := hlv
    exact (hall r hr) hf

private theorem holdsAll_agree_cols (db : Tables α) (S : Stack α) (allowed : List String)
    (filter : List Expr)
    (hfilter : exprsAllCols (some S.length) (onlyColsPred S.length 0 allowed) (S.length + 1) filter = true)
    (r₁ r₂ : Row α) (hr : ∀ c ∈ allowed, r₁ c = r₂ c) :
    holdsAll db (S ++ [[r₁]]) filter = holdsAll db (S ++ [[r₂]]) filter := by
  have hlv : LevelAgreeAt 0 allowed [r₁] [r₂] :=
    ⟨rfl, fun p hp => by
      cases p with
      | zero => exact absurd rfl hp
      | succ p => rfl,
     fun r h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨r₂, rfl, hr⟩⟩
  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
  have heq := evalValues_mapCols (stackAgreeAt_spec db S.length 0 allowed)
    (stackAgreeAt_snoc S hlv) .nil filter hfilter
  rw [exprsMapCols_id] at heq
  rw [heq]

theorem evalSelect_minDepthToReachSub_isEmpty (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (minDepthToReachSub S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  unfold minDepthToReachSub
  split
  · rename_i d items et near far tt tk sk filter ord off lim
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hcond
      obtain ⟨⟨rfl, hlim⟩, hfilter⟩ := hcond
      rw [← evalSelect_isEmpty_simplifyExistsSub db S
        (.mk d items [.item (.minDepthReach et near far tt tk sk)] filter none ord 0 lim)]
      have hsimp : simplifyExistsSub
          (.mk d items [.item (.minDepthReach et near far tt tk sk)] filter none ord 0 lim) =
          .mk false items [.item (.minDepthReach et near far tt tk sk)] filter none [] 0 (some 1) := by
        cases lim with
        | none => rfl
        | some n => cases n with
          | zero => exact absurd rfl hlim
          | succ _ => rfl
      rw [hsimp, isEmpty_single_reach, isEmpty_single_reach]
      congr 1
      simp only [evalItem]
      exact (exists_evalMinDepthReach_iff_evalReach (db et) (db tt) near far tk _ _
        (fun r₁ r₂ hr => holdsAll_agree_cols db S _ filter hfilter r₁ r₂ hr)).symm
    · rfl
  · rfl

theorem evalExpr_minDepthToReachExpr (db : Tables α) (S : Stack α) :
    ∀ e : Expr, evalExpr db S [] (minDepthToReachExpr S.length e) = evalExpr db S [] e
  | .exists q => by
    simp only [minDepthToReachExpr, evalExpr, evalSelect_minDepthToReachSub_isEmpty]
  | .and a b => by
    simp only [minDepthToReachExpr, evalExpr, evalExpr_minDepthToReachExpr db S a,
      evalExpr_minDepthToReachExpr db S b]
  | .or a b => by
    simp only [minDepthToReachExpr, evalExpr, evalExpr_minDepthToReachExpr db S a,
      evalExpr_minDepthToReachExpr db S b]
  | .not a => by
    simp only [minDepthToReachExpr, evalExpr, evalExpr_minDepthToReachExpr db S a]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .isNull _ | .isNotNull _
  | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _ | .fn _ _ | .countStar
  | .agg _ _ | .sub _ | .array _ => rfl

private theorem holdsAll_minDepthToReach (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (fs.map (minDepthToReachExpr S.length)) = holdsAll db S fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll, evalExpr_minDepthToReachExpr, holdsAll_minDepthToReach db S rest]

theorem evalSelect_minDepthToReachSelect (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (minDepthToReachSelect S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [minDepthToReachSelect]
    unfold evalSelect
    have hfilt : (evalFroms db S froms [[]]).filter
          (fun lv => holdsAll db (S ++ [lv]) (filter.map (minDepthToReachExpr (S.length + 1)))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      congr 1; funext lv
      have hlen : S.length + 1 = (S ++ [lv]).length := by simp
      rw [hlen, holdsAll_minDepthToReach]
    rw [hfilt]
  | .unionAll _ _ _ => rfl

/-- **Soundness of `minDepthToReach`**: rewriting unused-depth `minDepthReach` to `reach`
inside `EXISTS` subqueries preserves `evalQuery` identically on every database. -/
theorem minDepthToReach_sound (db : Tables α) (q : Query) :
    evalQuery db (minDepthToReach q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => evalSelect_minDepthToReachSelect db S q) [] q

end PassSoundness

end CypherLean.Sql
