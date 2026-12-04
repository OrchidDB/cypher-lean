import CypherLean.Elaborate.Hop
import CypherLean.Proof.Recursive

/-!
# Variable-length trails: Cypher and Graph IR agree up to order

openCypher's `trails` lists the trails from a node depth-first: a trail, then
every extension of it. Graph IR's `walksFrom k` lists the trails of exactly `k`
relationships, and `expandVar` concatenates them by increasing `k`. The two
lists hold the same trails in a different order.

- `trails_perm_trailsK`: depth-first trails are a permutation of the trails
  grouped by length (`trailsK`).
- `trailsK_walksFrom`: on the embedded graph, the trails of length `k` match
  `walksFrom k` one to one and in order, relationship by relationship.
- `trails_correspond`: so the trails `matchRel` keeps for `*lo..hi` are,
  after reordering, exactly the walks `expandVar` uses.
-/

namespace CypherLean.Elaborate

open Cypher GraphIR

set_option linter.unusedSectionVars false

/-! ## Depth-first trails, grouped by length -/

/-- Trails of exactly `k` steps from `cur`, in depth-first order. -/
def trailsK (G : Cypher.Graph) (ok : RelRec → Bool) (dir : Cypher.Direction) :
    Nat → Nat → List Nat → List (List (Nat × Nat) × Nat × List Nat)
  | 0, cur, used => [([], cur, used)]
  | k + 1, cur, used => (steps G ok dir cur used).flatMap fun (rid, nxt) =>
      (trailsK G ok dir k nxt (rid :: used)).map fun (st, e, u) => ((rid, nxt) :: st, e, u)

theorem length_of_mem_trailsK (G : Cypher.Graph) (ok : RelRec → Bool) (dir : Cypher.Direction) :
    ∀ k cur used t, t ∈ trailsK G ok dir k cur used → t.1.length = k
  | 0, _, _, t, h => by simp [trailsK] at h; subst h; rfl
  | k + 1, cur, used, t, h => by
    simp only [trailsK, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨rid, nxt⟩, _, ⟨st, e, u⟩, ht, rfl⟩ := h
    simp [length_of_mem_trailsK G ok dir k nxt _ _ ht]

private theorem perm_flatMap_append' {β γ : Type} (f g : β → List γ) :
    ∀ l : List β, (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .nil
  | x :: xs => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine ((List.Perm.append_left _ (perm_flatMap_append' f g xs)).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

private theorem perm_flatMap_swap {β γ δ : Type} (f : β → γ → List δ) :
    ∀ (xs : List β) (ys : List γ),
      (xs.flatMap fun x => ys.flatMap fun y => f x y).Perm
        (ys.flatMap fun y => xs.flatMap fun x => f x y)
  | [], ys => by simp
  | x :: xs, ys => by
    simp only [List.flatMap_cons]
    refine (List.Perm.append_left _ (perm_flatMap_swap f xs ys)).trans ?_
    exact (perm_flatMap_append' (fun y => f x y) (fun y => xs.flatMap fun x => f x y) ys).symm

private theorem perm_flatMap_congr' {β γ : Type} {f g : β → List γ} :
    ∀ (l : List β), (∀ x ∈ l, (f x).Perm (g x)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .nil
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact (h x (List.mem_cons_self ..)).append
      (perm_flatMap_congr' xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **`trails_perm_trailsK`**: depth-first trails of length at most `f` are the
trails of each length `0 … f`, reordered. -/
theorem trails_perm_trailsK (G : Cypher.Graph) (ok : RelRec → Bool) (dir : Cypher.Direction) :
    ∀ f cur used, (trails G ok dir f cur used).Perm
      ((List.range (f + 1)).flatMap fun k => trailsK G ok dir k cur used)
  | 0, cur, used => by simp [trails, trailsK, List.range_succ]
  | f + 1, cur, used => by
    rw [List.range_succ_eq_map, List.flatMap_cons]
    simp only [trails, trailsK, List.flatMap_map]
    refine List.Perm.cons _ ?_
    let pre := fun (s : Nat × Nat) (t : List (Nat × Nat) × Nat × List Nat) => (s :: t.1, t.2.1, t.2.2)
    have step : ∀ s ∈ steps G ok dir cur used,
        ((trails G ok dir f s.2 (s.1 :: used)).map fun (st, e, u) => ((s.1, s.2) :: st, e, u)).Perm
          ((List.range (f + 1)).flatMap fun k =>
            (trailsK G ok dir k s.2 (s.1 :: used)).map fun (st, e, u) => ((s.1, s.2) :: st, e, u)) := by
      intro s _
      have := (trails_perm_trailsK G ok dir f s.2 (s.1 :: used)).map
        (fun (t : List (Nat × Nat) × Nat × List Nat) => ((s.1, s.2) :: t.1, t.2.1, t.2.2))
      simpa [List.map_flatMap] using this
    refine (perm_flatMap_congr' _ step).trans ?_
    refine (perm_flatMap_swap (fun (s : Nat × Nat) k =>
      (trailsK G ok dir k s.2 (s.1 :: used)).map fun (st, e, u) => ((s.1, s.2) :: st, e, u))
      (steps G ok dir cur used) (List.range (f + 1))).trans ?_
    exact List.Perm.refl _

/-! ## Trails of one length on the embedded graph -/

/-- A Cypher trail (relationship ids, end node) and a Graph IR walk (edges, end
node) denote the same trail of `G`. -/
def TrailRel (G : PGraph CypherScalar) (t : List (Nat × Nat) × Nat × List Nat)
    (w : List (GEdge CypherScalar) × GNode CypherScalar) : Prop :=
  Forall2 (fun p e => G.edges[p.1]? = some e) t.1 w.1 ∧ G.nodes[t.2.1]? = some w.2

/-- Used relationship ids and used edges name the same relationships. -/
def UsedRel (G : PGraph CypherScalar) (ids : List Nat) (es : List (GEdge CypherScalar)) : Prop :=
  ∀ j e, G.edges[j]? = some e → (j ∈ ids ↔ e ∈ es)

private theorem filter_single {β : Type} {p : β → Bool} :
    ∀ {l : List β} {x : β}, l.Pairwise (fun a b => ¬ (p a = true ∧ p b = true)) → x ∈ l → p x = true →
      l.filter p = [x]
  | [], _, _, hx, _ => by cases hx
  | h :: t, x, hl, hx, hpx => by
    rw [List.pairwise_cons] at hl
    by_cases hph : p h = true
    · have ht : t.filter p = [] := List.filter_eq_nil_iff.mpr fun y hy hpy => hl.1 y hy ⟨hph, hpy⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [List.filter_cons, hph, ht]
      · exact absurd ⟨hph, hpx⟩ (hl.1 x hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hpx hph
      · simp only [List.filter_cons, hph, Bool.false_eq_true, if_false]
        exact filter_single hl.2 hx hpx

/-- In a well-formed graph, an edge endpoint names exactly one node. -/
theorem nodes_filter_endpoint {G : PGraph CypherScalar} (hu : G.UniqueNodeKeys)
    (L : String) (K : List (Option CypherScalar)) (hex : ∃ t ∈ G.nodes, t.label = L ∧ keyEq t.key K = true) :
    ∃ x, G.nodes[findNodeIdx G.nodes L K]? = some x ∧
      G.nodes.filter (fun x => x.label == L && keyEq K x.key) = [x] := by
  have hlt := (findNodeIdx_lt_iff G L K).mpr hex
  obtain ⟨x, hx⟩ : ∃ x, G.nodes[findNodeIdx G.nodes L K]? = some x :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  have hxp := (findNodeIdx_eq_iff hu hx L K).mp rfl
  refine ⟨x, hx, filter_single ?_ (List.mem_of_getElem? hx) (by
    simp only [hxp.1, beq_self_eq_true, Bool.true_and]; rw [keyEq_symm]; exact hxp.2)⟩
  refine hu.2.imp fun {a b} hab hboth => ?_
  simp only [Bool.and_eq_true, beq_iff_eq] at hboth
  obtain ⟨⟨hla, hka⟩, ⟨hlb, hkb⟩⟩ := hboth
  rw [keyEq_symm] at hka hkb
  exact hab (hla.trans hlb.symm) (((keyEq_eq_iff _ _).mp hka).1.trans ((keyEq_eq_iff _ _).mp hkb).1.symm)

theorem relOk_embed (G : PGraph CypherScalar) (rtypes : List String) (j : Nat)
    (e : GEdge CypherScalar) :
    relOk rtypes .null (embedEdge G.nodes j e) = labelMatch (elabRelTypes rtypes) e.type := by
  unfold relOk embedEdge propsMatch
  simp only [Bool.and_true]
  cases rtypes with
  | nil => rfl
  | cons t ts => rfl

/-- One directed step over an embedded edge from node `i`. -/
theorem stepOver_embed {G : PGraph CypherScalar} (hu : G.UniqueNodeKeys) {i : Nat}
    {n : GNode CypherScalar} (hi : G.nodes[i]? = some n) (dir : Cypher.Direction)
    (hdir : dir = .right ∨ dir = .left) (j : Nat) (e : GEdge CypherScalar) :
    stepOver dir i (embedEdge G.nodes j e) =
      if (ends (elabDir dir) e).1.1 == n.label && keyEq n.key (ends (elabDir dir) e).1.2 then
        [findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2]
      else [] := by
  have hcond : ∀ L K, (findNodeIdx G.nodes L K == i) = (L == n.label && keyEq n.key K) := by
    intro L K
    have hiff := findNodeIdx_eq_iff hu hi L K
    cases h1 : (findNodeIdx G.nodes L K == i) with
    | true =>
      obtain ⟨hl, hk⟩ := hiff.mp (beq_iff_eq.mp h1)
      simp [hl, hk]
    | false =>
      symm; apply Bool.eq_false_iff.mpr; intro h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      have := hiff.mpr ⟨h2.1.symm, h2.2⟩
      simp [this] at h1
  rcases hdir with rfl | rfl
  · simp only [stepOver, embedEdge, elabDir, ends]; rw [hcond]
  · simp only [stepOver, embedEdge, elabDir, ends]; rw [hcond]

theorem getElem?_mapIdxFrom {β γ : Type} (f : Nat → β → γ) :
    ∀ (k : Nat) (xs : List β) (j : Nat), (mapIdxFrom f k xs)[j]? = xs[j]?.map (f (k + j))
  | _, [], _ => rfl
  | k, x :: xs, 0 => by simp [mapIdxFrom]
  | k, x :: xs, j + 1 => by
    simp only [mapIdxFrom, List.getElem?_cons_succ, getElem?_mapIdxFrom f (k + 1) xs j]
    rw [show k + 1 + j = k + (j + 1) by omega]

theorem Forall2.map_rel {β γ δ ε : Type} {R : β → γ → Prop} {R' : δ → ε → Prop} {f : β → δ} {g : γ → ε}
    (h : ∀ a b, R a b → R' (f a) (g b)) : ∀ {xs ys}, Forall2 R xs ys → Forall2 R' (xs.map f) (ys.map g)
  | _, _, .nil => .nil
  | _, _, .cons hxy hr => .cons (h _ _ hxy) (Forall2.map_rel h hr)

theorem nodup_getElem?_inj {β : Type} : ∀ {l : List β} {i j : Nat} {x : β},
    l.Nodup → l[i]? = some x → l[j]? = some x → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | a :: t, 0, j + 1, x, hnd, hi, hj => by
    simp at hi hj; subst hi
    exact absurd (List.mem_of_getElem? hj) (List.nodup_cons.mp hnd).1
  | a :: t, i + 1, 0, x, hnd, hi, hj => by
    simp at hi hj; subst hj
    exact absurd (List.mem_of_getElem? hi) (List.nodup_cons.mp hnd).1
  | _ :: _, i + 1, j + 1, _, hnd, hi, hj => by
    simp only [List.getElem?_cons_succ] at hi hj
    rw [nodup_getElem?_inj (List.nodup_cons.mp hnd).2 hi hj]

/-- **`trailsK_walksFrom`**: on the embedded graph, the Cypher trails of length
`k` and Graph IR's `walksFrom k` match one to one, in order. -/
theorem trailsK_walksFrom {G : PGraph CypherScalar} (hwf : G.WellFormed) (hnd : G.edges.Nodup)
    (rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (s : ExpandSpec) (hs1 : s.relTypes = elabRelTypes rtypes) (hs2 : s.dir = elabDir dir) :
    ∀ k cur (n : GNode CypherScalar) ids es, G.nodes[cur]? = some n → UsedRel G ids es →
      Forall2 (TrailRel G) (trailsK (embedGraph G) (relOk rtypes .null) dir k cur ids)
        (walksFrom G s k n es)
  | 0, cur, n, ids, es, hn, _ => .cons ⟨.nil, hn⟩ .nil
  | k + 1, cur, n, ids, es, hn, hused => by
    simp only [trailsK, walksFrom, steps, List.flatMap_assoc]
    -- Walk the edge list with its offset in `G.edges`.
    suffices aux : ∀ (k0 : Nat) (es' : List (GEdge CypherScalar)),
        (∀ j e, es'[j]? = some e → G.edges[k0 + j]? = some e) →
        Forall2 (TrailRel G)
          ((mapIdxFrom (embedEdge G.nodes) k0 es').flatMap fun e =>
            (if relOk rtypes .null e && !ids.contains e.id then (stepOver dir cur e).map (e.id, ·) else []).flatMap
              fun (p : Nat × Nat) => (trailsK (embedGraph G) (relOk rtypes .null) dir k p.2 (p.1 :: ids)).map
                fun (st, e, u) => ((p.1, p.2) :: st, e, u))
          (es'.flatMap fun e =>
            if labelMatch s.relTypes e.type && (ends s.dir e).1.1 == n.label &&
                keyEq n.key (ends s.dir e).1.2 && !es.contains e then
              (G.nodes.filter fun x => x.label == (ends s.dir e).2.1 && keyEq (ends s.dir e).2.2 x.key).flatMap
                fun x => (walksFrom G s k x (es ++ [e])).map fun w => (e :: w.1, w.2)
            else []) by
      exact aux 0 G.edges (fun j e h => by simpa using h)
    intro k0 es'
    induction es' generalizing k0 with
    | nil => intro _; exact .nil
    | cons e rest ih =>
      intro hidx
      have he0 : G.edges[k0]? = some e := by simpa using hidx 0 e rfl
      have hrest : ∀ j e', rest[j]? = some e' → G.edges[(k0 + 1) + j]? = some e' := by
        intro j e' he'
        have h1 := hidx (j + 1) e' (by simpa using he')
        rwa [show k0 + (j + 1) = (k0 + 1) + j by omega] at h1
      simp only [mapIdxFrom, List.flatMap_cons]
      refine Forall2.append ?_ (ih (k0 + 1) hrest)
      have hrok := relOk_embed G rtypes k0 e
      have hid : (embedEdge G.nodes k0 e).id = k0 := rfl
      have hcont : ids.contains k0 = es.contains e := by
        have := hused k0 e he0
        cases h1 : ids.contains k0 <;> cases h2 : es.contains e <;> simp_all
      rw [stepOver_embed hwf.1 hn dir hdir k0 e, hrok, hid, hcont, hs1, hs2]
      by_cases hl : labelMatch (elabRelTypes rtypes) e.type = true
      · by_cases hc : es.contains e = true
        · have hm : e ∈ es := by simpa using hc
          simp [hl, hm]; exact .nil
        · by_cases hnear : ((ends (elabDir dir) e).1.1 == n.label && keyEq n.key (ends (elabDir dir) e).1.2) = true
          · have hex : ∃ t ∈ G.nodes, t.label = (ends (elabDir dir) e).2.1 ∧
                keyEq t.key (ends (elabDir dir) e).2.2 = true := by
              have hm := List.mem_of_getElem? he0
              obtain ⟨⟨sn, hsn, hsl, hsk⟩, ⟨tn, htn, htl, htk⟩⟩ := hwf.2.2 e hm
              rcases hdir with rfl | rfl
              · exact ⟨tn, htn, htl, htk⟩
              · exact ⟨sn, hsn, hsl, hsk⟩
            obtain ⟨x, hx, hfilt⟩ := nodes_filter_endpoint hwf.1 _ _ hex
            have hc' : es.contains e = false := by simpa using hc
            simp only [hl, hc', hnear, Bool.not_false, Bool.and_true, Bool.true_and, ↓reduceIte,
              List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
            simp only [Bool.and_eq_true] at hnear
            simp only [hnear.1, hnear.2, Bool.and_self, ↓reduceIte, hfilt, List.flatMap_cons,
              List.flatMap_nil, List.append_nil]
            have hused' : UsedRel G (k0 :: ids) (es ++ [e]) := by
              intro j e' hj
              rw [List.mem_cons, List.mem_append, List.mem_singleton, hused j e' hj]
              constructor
              · rintro (rfl | h)
                · rw [he0] at hj; cases hj; exact .inr rfl
                · exact .inl h
              · rintro (h | rfl)
                · exact .inr h
                · left
                  exact nodup_getElem?_inj hnd hj he0
            have hrec := trailsK_walksFrom hwf hnd rtypes dir hdir s hs1 hs2 k _ x (k0 :: ids)
              (es ++ [e]) hx hused'
            exact Forall2.map_rel (fun t w h => ⟨.cons he0 h.1, h.2⟩) hrec
          · have hnear' : ((ends (elabDir dir) e).1.1 == n.label &&
                keyEq n.key (ends (elabDir dir) e).1.2) = false := by simpa using hnear
            simp only [Bool.and_eq_false_iff] at hnear'
            rcases hnear' with h | h <;> simp [h] <;> exact .nil
      · have hl' : labelMatch (elabRelTypes rtypes) e.type = false := by simpa using hl
        simp [hl']; exact .nil

/-! ## All lengths at once -/

private theorem flatMap_range'_window {β : Type} (T : Nat → List β) (lo B : Nat) :
    ∀ (a n : Nat), (List.range' a n).flatMap (fun k => if lo ≤ k ∧ k ≤ B then T k else []) =
      (List.range' (max a lo) (min (a + n) (B + 1) - max a lo)).flatMap T
  | a, 0 => by
    rw [show min (a + 0) (B + 1) - max a lo = 0 by omega]; rfl
  | a, n + 1 => by
    rw [List.range'_succ, List.flatMap_cons, flatMap_range'_window T lo B (a + 1) n]
    by_cases h1 : lo ≤ a
    · by_cases h2 : a ≤ B
      · rw [if_pos ⟨h1, h2⟩, show max a lo = a by omega, show max (a + 1) lo = a + 1 by omega,
          show min (a + (n + 1)) (B + 1) - a = (min (a + 1 + n) (B + 1) - (a + 1)) + 1 by omega,
          List.range'_succ, List.flatMap_cons]
      · rw [if_neg (by omega), show min (a + (n + 1)) (B + 1) - max a lo = 0 by omega,
          show min (a + 1 + n) (B + 1) - max (a + 1) lo = 0 by omega]
        rfl
    · rw [if_neg (by omega), show max a lo = lo by omega, show max (a + 1) lo = lo by omega,
        show a + 1 + n = a + (n + 1) by omega]
      rfl

theorem length_mapIdxFrom {β γ : Type} (f : Nat → β → γ) :
    ∀ (k : Nat) (xs : List β), (mapIdxFrom f k xs).length = xs.length
  | _, [] => rfl
  | k, _ :: xs => by simp [mapIdxFrom, length_mapIdxFrom f (k + 1) xs]

/-- The longest trail length `*lo..hi` asks for: `hi`, or every relationship. -/
def trailBound (G : PGraph CypherScalar) (hi : Option Nat) : Nat := hi.getD G.edges.length

/-- **`trails_correspond`**: the trails `matchRel` keeps for `*lo..hi` on the
embedded graph are, after reordering, exactly the walks of lengths
`lo … trailBound G hi` that `expandVar` concatenates, relationship by
relationship and with the same end node. -/
theorem trails_correspond {G : PGraph CypherScalar} (hwf : G.WellFormed) (hnd : G.edges.Nodup)
    (rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (s : ExpandSpec) (hs1 : s.relTypes = elabRelTypes rtypes) (hs2 : s.dir = elabDir dir)
    {cur : Nat} {n : GNode CypherScalar} (hn : G.nodes[cur]? = some n) (lo : Nat) (hi : Option Nat) :
    ∃ L, L.Perm ((trails (embedGraph G) (relOk rtypes .null) dir (embedGraph G).rels.length cur []).filter
          fun t => lo ≤ t.1.length && hi.all (t.1.length ≤ ·)) ∧
      Forall2 (TrailRel G) L
        ((List.range' lo (trailBound G hi + 1 - lo)).flatMap fun k => walksFrom G s k n []) := by
  let T := fun k => trailsK (embedGraph G) (relOk rtypes .null) dir k cur []
  let f := G.edges.length
  let B := trailBound G hi
  have hf : (embedGraph G).rels.length = f := length_mapIdxFrom _ 0 _
  have hused : UsedRel G [] [] := fun _ _ _ => by simp
  have hrel : ∀ k, Forall2 (TrailRel G) (T k) (walksFrom G s k n []) := fun k =>
    trailsK_walksFrom hwf hnd rtypes dir hdir s hs1 hs2 k cur n [] [] hn hused
  have hempty : ∀ k, f < k → T k = [] := by
    intro k hk
    have := hrel k
    rw [Sql.walksFrom_nil_of_gt_edges G s k n hk] at this
    exact List.eq_nil_of_length_eq_zero (by simpa using this.length)
  refine ⟨(List.range' lo (min (f + 1) (B + 1) - lo)).flatMap T, ?_, ?_⟩
  · refine List.Perm.symm (((trails_perm_trailsK _ _ _ _ cur []).filter _).trans ?_)
    rw [hf, List.filter_flatMap, List.range_eq_range']
    have hcongr : ∀ k ∈ List.range' 0 (f + 1),
        (T k).filter (fun t => lo ≤ t.1.length && hi.all (t.1.length ≤ ·)) =
          if lo ≤ k ∧ k ≤ B then T k else [] := by
      intro k hk
      have hkf : k ≤ f := by simp [List.mem_range'] at hk; omega
      have hlen := fun t (ht : t ∈ T k) => length_of_mem_trailsK _ _ _ k cur [] t ht
      by_cases hc : lo ≤ k ∧ k ≤ B
      · rw [if_pos hc, List.filter_eq_self]
        intro t ht
        rw [hlen t ht]
        cases hi with
        | none => simp [hc.1]
        | some mx => simp [B, trailBound] at hc; simp [hc.1, hc.2]
      · rw [if_neg hc, List.filter_eq_nil_iff]
        intro t ht
        rw [hlen t ht]
        cases hi with
        | none => simp [B, trailBound] at hc; simp; omega
        | some mx => simp [B, trailBound] at hc; simp; omega
    have : (List.range' 0 (f + 1)).flatMap (fun k => (T k).filter
        (fun t => lo ≤ t.1.length && hi.all (t.1.length ≤ ·))) =
        (List.range' 0 (f + 1)).flatMap (fun k => if lo ≤ k ∧ k ≤ B then T k else []) :=
      flatMap_congr' hcongr
    rw [this, flatMap_range'_window T lo B 0 (f + 1)]
    simp only [Nat.zero_add, show max 0 lo = lo by omega]
    exact List.Perm.refl _
  · let c := min (f + 1) (B + 1) - lo
    have hsplit : List.range' lo (B + 1 - lo) = List.range' lo c ++ List.range' (lo + c) (B + 1 - lo - c) := by
      rw [List.range'_append_1]; congr 1; omega
    rw [hsplit, List.flatMap_append]
    have hnil : (List.range' (lo + c) (B + 1 - lo - c)).flatMap (fun k => walksFrom G s k n []) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro k hk
      simp [List.mem_range'] at hk
      exact Sql.walksFrom_nil_of_gt_edges G s k n (by omega)
    rw [hnil, List.append_nil]
    exact Forall2.flatMap_same fun k _ => hrel k

/-! ## One variable-length hop, row by row -/

/-- The Graph IR expansion `MATCH (a)-[:rtypes*lo..hi]->(b:ls2)` elaborates to,
with trail history in `h`. -/
def varHopSpec (a b : String) (ls2 rtypes : List String) (dir : Cypher.Direction) (lo : Nat)
    (hi : Option Nat) (h : Option String) : ExpandSpec :=
  { hopExpandSpec a b ls2 none rtypes dir with length := ⟨lo, hi⟩, history := h }

/-- The row Graph IR extends with the trail history, if it keeps one. -/
def histRow (r : BRow CypherScalar) (h : Option String) (es : List (GEdge CypherScalar)) : BRow CypherScalar :=
  match h with
  | some hv => setB r hv (.path es)
  | none => r

theorem histRow_eq (r : BRow CypherScalar) (h : Option String) (es : List (GEdge CypherScalar))
    (hh : historyOf r h = []) :
    (match h with
      | some hv => setB r hv (.path (historyOf r h ++ es))
      | none => r) = histRow r h es := by
  cases h <;> simp_all [histRow]

private theorem mapM_ok' {β γ : Type} (xs : List β) (f : β → γ) :
    xs.mapM (fun x => (.ok (f x) : Result γ)) = .ok (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.mapM_cons, ih, bind, Except.bind, pure, Except.pure]

private theorem mapM_ok_of {β γ : Type} {f : β → Result γ} {g : β → γ} :
    ∀ {xs : List β}, (∀ x ∈ xs, f x = .ok (g x)) → xs.mapM f = .ok (xs.map g)
  | [], _ => rfl
  | x :: xs, h => by
    simp [List.mapM_cons, h x (List.mem_cons_self ..), mapM_ok_of fun y hy => h y (List.mem_cons_of_mem _ hy),
      bind, Except.bind, pure, Except.pure]

theorem Forall2.flatMap_rel {β γ δ ε : Type} {R : β → γ → Prop} {S : δ → ε → Prop}
    {f : β → List δ} {g : γ → List ε} (h : ∀ a b, R a b → Forall2 S (f a) (g b)) :
    ∀ {xs ys}, Forall2 R xs ys → Forall2 S (xs.flatMap f) (ys.flatMap g)
  | _, _, .nil => .nil
  | _, _, .cons hxy hr => by
    simp only [List.flatMap_cons]
    exact Forall2.append (h _ _ hxy) (Forall2.flatMap_rel h hr)

theorem matchVarHop_row {G : PGraph CypherScalar} (hwf : G.WellFormed) (hnd : G.edges.Nodup)
    (E : Env) (hG : E.G = embedGraph G) (a b : String) (hba : b ≠ a)
    (ls2 rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (lo : Option Nat) (hi : Option Nat) (h : Option String) (hh : h ≠ some a)
    {i : Nat} {n : GNode CypherScalar} (hn : G.nodes[i]? = some n) :
    ∃ cs, matchChain E [(a, .node i)] [] i
        [(.mk none rtypes (some ⟨lo, hi⟩) dir none, .mk (some b) ls2 none)] = .ok cs ∧
      ∃ L, L.Perm cs ∧ Forall2 (fun c gr => RowRel G c.1 gr) L
        (expandVar G (varHopSpec a b ls2 rtypes dir (lo.getD 1) hi h) (setB emptyRow a (.node n))) := by
  let r0 : Cypher.Row := [(a, .node i)]
  let ts := (trails E.G (relOk rtypes .null) dir E.G.rels.length i []).filter
    fun t => lo.getD 1 ≤ t.1.length && hi.all (t.1.length ≤ ·)
  have hmr : matchRel E r0 [] i (.mk none rtypes (some ⟨lo, hi⟩) dir none) =
      .ok (ts.map fun (st, nxt, u) => (r0, u, st, nxt)) := rfl
  let gr0 : BRow CypherScalar := setB emptyRow a (.node n)
  have hrel0 : RowRel G r0 gr0 := by
    intro k w hlk
    simp only [r0, List.lookup] at hlk
    by_cases hka : k = a
    · subst hka; simp only [beq_self_eq_true] at hlk; cases hlk
      simp [gr0, setB, ValRel.node hn]
    · have hbeq : (k == a) = false := by simp [hka]
      simp [hbeq] at hlk
  have hfresh : r0.lookup b = none := by
    simp [r0, List.lookup, show (b == a) = false by simp [hba]]
  -- The history-extended row Graph IR binds the target in.
  let s := varHopSpec a b ls2 rtypes dir (lo.getD 1) hi h
  have hhist : historyOf gr0 h = [] := by
    cases h with
    | none => rfl
    | some x =>
      have hxa : x ≠ a := fun e => hh (congrArg some e)
      unfold historyOf; simp [gr0, setB, hxa, emptyRow]
  let r1 : List (GEdge CypherScalar) → BRow CypherScalar := histRow gr0 h
  have hrel1 : ∀ es, RowRel G r0 (r1 es) := by
    intro es k w hlk
    have hk : k = a := by
      simp only [r0, List.lookup] at hlk
      by_cases hka : k = a
      · exact hka
      · have : (k == a) = false := by simp [hka]
        simp [this] at hlk
    subst hk
    have := hrel0 k w hlk
    cases h with
    | none => exact this
    | some x =>
      have hxa : x ≠ k := fun e => hh (congrArg some e)
      simpa [r1, histRow, setB, Ne.symm hxa] using this
  obtain ⟨ns0, hns0, -⟩ := matchNode_target_filter G hwf.1 E hG r0 gr0 hrel0 b hfresh ls2 n.label n.key
  have hchain : matchChain E r0 [] i [(.mk none rtypes (some ⟨lo, hi⟩) dir none, .mk (some b) ls2 none)] =
      .ok (ts.flatMap fun (st, nxt, u) =>
        (ns0.filter (·.2 == nxt)).map fun (r2, _) => (r2, u, st ++ [])) := by
    simp only [matchChain, hmr, bind, Except.bind, pure, Except.pure]
    rw [mapM_ok_of (g := fun x : Cypher.Row × List Nat × List (Nat × Nat) × Nat =>
      (ns0.filter (·.2 == x.2.2.2)).map fun y => (y.1, x.2.1, x.2.2.1 ++ []))]
    · simp only [List.map_map, Function.comp_def]; rfl
    · intro x hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      simp only [hns0]
      rw [mapM_ok']
      simp [List.map_flatten, List.map_map, Function.comp_def]
      generalize List.filter _ ns0 = l
      induction l <;> simp_all
  refine ⟨_, hchain, ?_⟩
  obtain ⟨L, hLp, hLrel⟩ := trails_correspond hwf hnd rtypes dir hdir s rfl rfl hn (lo.getD 1) hi
  rw [← hG] at hLp
  let gC : List (Nat × Nat) × Nat × List Nat → List (Cypher.Row × List Nat × List (Nat × Nat)) :=
    fun (st, nxt, u) => (ns0.filter (·.2 == nxt)).map fun (r2, _) => (r2, u, st ++ [])
  refine ⟨L.flatMap gC, hLp.flatMap_right gC, ?_⟩
  let rowG : List (GEdge CypherScalar) × GNode CypherScalar → BRow CypherScalar :=
    fun w => setB (r1 w.1) b (.node w.2)
  have hexp : expandVar G s gr0 =
      ((List.range' (lo.getD 1) (trailBound G hi + 1 - lo.getD 1)).flatMap fun k => walksFrom G s k n []).flatMap
        fun w => if nodeLabelMatch (elabLabels ls2) w.2 then [rowG w] else [] := by
    have hsrc : gr0 s.source = .node n := by simp [gr0, s, varHopSpec, hopExpandSpec, setB]
    have hfm : ∀ (l : List (List (GEdge CypherScalar) × GNode CypherScalar)),
        (l.filter fun w => nodeLabelMatch (elabLabels ls2) w.2).map
          (fun w => setB (match s.history with
            | some hv => setB gr0 hv (.path (historyOf gr0 s.history ++ w.1))
            | none => gr0) s.target (.node w.2)) =
        l.flatMap fun w => if nodeLabelMatch (elabLabels ls2) w.2 then [rowG w] else [] := by
      intro l
      have hr : ∀ w : List (GEdge CypherScalar) × GNode CypherScalar,
          setB (match s.history with
            | some hv => setB gr0 hv (.path (historyOf gr0 s.history ++ w.1))
            | none => gr0) s.target (.node w.2) = rowG w := fun w => by
        simp only [rowG, r1, s, varHopSpec, hopExpandSpec]
        congr 1
        cases h <;> simp_all [histRow]
      simp only [hr]
      induction l with
      | nil => rfl
      | cons w ws ih =>
        simp only [List.filter_cons, List.flatMap_cons]
        split <;> simp_all
    have hmin : s.length.min = lo.getD 1 := rfl
    have hmax : s.length.max = hi := rfl
    have hh0 : historyOf gr0 s.history = [] := hhist
    have htl : s.targetLabels = elabLabels ls2 := rfl
    rw [List.flatMap_assoc]
    cases hi with
    | none =>
      simp only [expandVar, hsrc, hmax, expandUnbounded, hmin, hh0, trailBound, Option.getD_none]
      congr 1; funext k; rw [← hfm, htl]; simp only [hh0]; rfl
    | some mx =>
      simp only [expandVar, hsrc, hmax, hmin, hh0, trailBound, Option.getD_some]
      congr 1; funext k; rw [← hfm, htl]; simp only [hh0]; rfl
  rw [hexp]
  refine Forall2.flatMap_rel (fun t w htw => ?_) hLrel
  obtain ⟨st, nxt, u⟩ := t
  obtain ⟨hedges, hx⟩ := htw
  simp only at hx
  have hwmem : w.2 ∈ G.nodes := List.mem_of_getElem? hx
  have hkey : keyEq w.2.key w.2.key = true :=
    (keyEq_eq_iff _ _).mpr ⟨rfl, hwf.1.1 w.2 hwmem⟩
  have hidx : findNodeIdx G.nodes w.2.label w.2.key = nxt :=
    (findNodeIdx_eq_iff hwf.1 hx _ _).mpr ⟨rfl, hkey⟩
  obtain ⟨ns, hns, hrelN⟩ := matchNode_target_filter G hwf.1 E hG r0 (r1 w.1) (hrel1 w.1) b hfresh ls2
    w.2.label w.2.key
  rw [hns0] at hns
  cases hns
  rw [hidx] at hrelN
  obtain ⟨x, hxi, hfilt⟩ := nodes_filter_endpoint hwf.1 w.2.label w.2.key ⟨w.2, hwmem, rfl, hkey⟩
  rw [hidx, hx] at hxi
  cases hxi
  have hfilt3 : G.nodes.filter (fun t => t.label == w.2.label && nodeLabelMatch (elabLabels ls2) t &&
      keyEq w.2.key t.key) = if nodeLabelMatch (elabLabels ls2) w.2 then [w.2] else [] := by
    have : G.nodes.filter (fun t => t.label == w.2.label && nodeLabelMatch (elabLabels ls2) t &&
        keyEq w.2.key t.key) =
        (G.nodes.filter fun t => t.label == w.2.label && keyEq w.2.key t.key).filter
          (nodeLabelMatch (elabLabels ls2)) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro t _
      cases nodeLabelMatch (elabLabels ls2) t <;> simp
    rw [this, hfilt]
    simp only [List.filter_cons, List.filter_nil]
  rw [hfilt3] at hrelN
  have hg : gC (st, nxt, u) = (ns0.filter (·.2 == nxt)).map fun p => (p.1, u, st ++ []) := rfl
  rw [hg]
  split
  · rename_i hlab
    rw [if_pos hlab] at hrelN
    have := Forall2.map_rel (R' := fun (c : Cypher.Row × List Nat × List (Nat × Nat)) gr => RowRel G c.1 gr)
      (f := fun (p : Cypher.Row × Nat) => (p.1, u, st ++ [])) (g := fun gr => gr) (fun p gr hp => hp) hrelN
    simpa [rowG] using this
  · rename_i hlab
    rw [if_neg hlab] at hrelN
    have := Forall2.map_rel (R' := fun (c : Cypher.Row × List Nat × List (Nat × Nat)) gr => RowRel G c.1 gr)
      (f := fun (p : Cypher.Row × Nat) => (p.1, u, st ++ [])) (g := fun gr => gr) (fun p gr hp => hp) hrelN
    simpa [rowG] using this

end CypherLean.Elaborate
