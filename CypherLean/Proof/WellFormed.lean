import CypherLean.Mapping
import CypherLean.Elaborate.Embed

/-!
# Validated Mappings Produce Well-Formed Property Graphs

Defines:
1. `validateMapping : Mapping → Except String Unit` — executable static checks on a
   relational-to-graph mapping (unique node labels, non-empty node keys, declared
   endpoint labels with matching key arities for table and computed relationships).
2. `RefIntegrity m db` — foreign-key discipline for table-backed edges (computed edges
   satisfy referential integrity automatically by construction).
3. `PGraph.UniqueNodeKeys` and `PGraph.WellFormed` — uniqueness of `(label, key)` pairs,
   non-NULL keys/ids, and endpoint existence in `PGraph α`.
4. `Cypher.Graph.WellFormed` — distinct node IDs, distinct relationship IDs, and
   non-dangling `src`/`dst` endpoints in `Cypher.Graph`.

Proves:
- `graphOf_uniqueNodeKeys`: `ValidDb m db` + unique node labels ⇒ `(graphOf m db).UniqueNodeKeys`.
- `graphOf_wellFormed`: `validateMapping m = .ok ()` + `ValidDb m db` + `RefIntegrity m db` ⇒
  `(graphOf m db).WellFormed`.
- `embedGraph_wellFormed`: `G.WellFormed` ⇒ `(embedGraph G).WellFormed`.
- `validatedMapping_embedGraph_wellFormed`: end-to-end composition from a validated mapping
  and valid database to a well-formed openCypher `Graph`.
- `findNodeIdx_eq_iff`: exact characterization of `findNodeIdx` under `UniqueNodeKeys`,
  used to prove end-to-end relationship traversal correctness.
-/

namespace CypherLean

open Cypher Elaborate

/-! ## `keyEq` algebraic properties -/

theorem keyEq_eq_iff {α : Type} [DecidableEq α] :
    ∀ (a b : List (Option α)),
      keyEq a b = true ↔ a = b ∧ ∀ c ∈ a, c.isSome = true
  | [], [] => by simp [keyEq]
  | [], _ :: _ => by simp [keyEq]
  | _ :: _, [] => by simp [keyEq]
  | x :: xs, y :: ys => by
    simp only [keyEq, List.length_cons, Nat.add_right_cancel_iff, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, beq_iff_eq, List.cons.injEq, List.mem_cons, forall_eq_or_imp]
    have ih := keyEq_eq_iff xs ys
    simp only [keyEq, Bool.and_eq_true, beq_iff_eq] at ih
    cases x with
    | none =>
      cases y <;> simp
    | some vx =>
      cases y with
      | none => simp
      | some vy =>
        simp only [decide_eq_true_eq, Option.some.injEq, Option.isSome_some, true_and]
        constructor
        · rintro ⟨hlen, rfl, hall⟩
          have ⟨hxs, hsome⟩ := ih.mp ⟨hlen, hall⟩
          exact ⟨⟨rfl, hxs⟩, hsome⟩
        · rintro ⟨⟨rfl, rfl⟩, hsome⟩
          have ⟨hlen, hall⟩ := ih.mpr ⟨rfl, hsome⟩
          exact ⟨hlen, rfl, hall⟩

theorem keyEq_symm {α : Type} [DecidableEq α] (a b : List (Option α)) :
    keyEq a b = keyEq b a := by
  by_cases h : keyEq a b = true
  · have ⟨rfl, _⟩ := (keyEq_eq_iff a b).mp h
    rfl
  · have hfalse : keyEq a b = false := Bool.eq_false_iff.mpr h
    rw [hfalse]
    symm
    apply Bool.eq_false_iff.mpr
    intro hba
    have ⟨rfl, hs⟩ := (keyEq_eq_iff b a).mp hba
    exact h ((keyEq_eq_iff b b).mpr ⟨rfl, hs⟩)

/-! ## Well-formedness predicates and mapping validation -/

/-- Node primary-key uniqueness and non-nullness on a `PGraph`. -/
def PGraph.UniqueNodeKeys {α : Type} (G : PGraph α) : Prop :=
  (∀ n ∈ G.nodes, ∀ c ∈ n.key, c.isSome = true) ∧
  G.nodes.Pairwise fun n₁ n₂ => n₁.label = n₂.label → n₁.key ≠ n₂.key

/-- A `PGraph` is well-formed when node keys are non-NULL and unique per label,
edge ids are non-NULL, and every edge's source and target endpoints exist in `G.nodes`. -/
def PGraph.WellFormed {α : Type} [DecidableEq α] (G : PGraph α) : Prop :=
  G.UniqueNodeKeys ∧
  (∀ e ∈ G.edges, ∀ c ∈ e.id, c.isSome = true) ∧
  (∀ e ∈ G.edges,
    (∃ s ∈ G.nodes, s.label = e.srcLabel ∧ keyEq s.key e.src = true) ∧
    (∃ t ∈ G.nodes, t.label = e.dstLabel ∧ keyEq t.key e.dst = true))

/-- An openCypher `Graph` is well-formed when node IDs are distinct, relationship IDs
are distinct, and every relationship's `src` and `dst` resolve to existing nodes. -/
def Cypher.Graph.WellFormed (G : Cypher.Graph) : Prop :=
  (G.nodes.map (·.id)).Nodup ∧
  (G.rels.map (·.id)).Nodup ∧
  (∀ r ∈ G.rels, (G.node? r.src).isSome = true ∧ (G.node? r.dst).isSome = true)

/-- Static validator for a relational-to-graph `Mapping`. -/
def validateMapping (m : Mapping) : Except String Unit :=
  if !decide (m.nodes.map (·.label)).Nodup then
    .error "duplicate node label in mapping"
  else if !m.nodes.all (fun nm => !nm.key.isEmpty) then
    .error "node mapping must declare at least one key column"
  else if !m.edges.all (fun em =>
      (m.nodes.any fun nm => nm.label == em.sourceLabel && nm.key.length == em.sourceKey.length) &&
      (m.nodes.any fun nm => nm.label == em.targetLabel && nm.key.length == em.targetKey.length)) then
    .error "edge mapping references undeclared endpoint label or mismatched key arity"
  else if !m.computed.all (fun ce =>
      (m.nodes.any (·.label == ce.sourceLabel)) &&
      (m.nodes.any (·.label == ce.targetLabel))) then
    .error "computed edge references undeclared endpoint label"
  else .ok ()

theorem validateMapping_nodup {m : Mapping} (h : validateMapping m = .ok ()) :
    (m.nodes.map (·.label)).Nodup := by
  unfold validateMapping at h
  by_cases hnd : (m.nodes.map (·.label)).Nodup
  · exact hnd
  · simp [hnd] at h

/-- Foreign-key referential integrity for table-backed edges in `db`. -/
def RefIntegrity {α : Type} [DecidableEq α] (m : Mapping) (db : Tables α) : Prop :=
  ∀ em ∈ m.edges, ∀ row ∈ db em.table,
    (∃ ns ∈ m.nodes, ns.label = em.sourceLabel ∧
      ∃ nr ∈ db ns.table, keyEq (ns.key.map nr) (em.sourceKey.map row) = true) ∧
    (∃ nt ∈ m.nodes, nt.label = em.targetLabel ∧
      ∃ tr ∈ db nt.table, keyEq (nt.key.map tr) (em.targetKey.map row) = true)

/-! ## `ValidDb` + unique node labels ⇒ `(graphOf m db).UniqueNodeKeys` -/

private theorem pairwise_flatMap_nodes {α : Type} [Scalar α] [DecidableEq α] (db : Tables α) :
    ∀ (nms : List NodeMapping),
      (nms.map (·.label)).Nodup →
      (∀ nm ∈ nms, (db nm.table).Pairwise fun r s => nm.key.map r ≠ nm.key.map s) →
      (nms.flatMap fun nm => (db nm.table).map (nodeOf nm)).Pairwise
        fun n₁ n₂ => n₁.label = n₂.label → n₁.key ≠ n₂.key
  | [], _, _ => .nil
  | nm :: rest, hnd, hpw => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (hpw nm (List.mem_cons_self ..)).imp fun {a b} (h : nm.key.map a ≠ nm.key.map b) (_ : (nodeOf nm a).label = (nodeOf nm b).label) => h
    · exact pairwise_flatMap_nodes db rest hnd.2 (fun nm' hnm' => hpw nm' (List.mem_cons_of_mem _ hnm'))
    · intro n₁ hn₁ n₂ hn₂ hlab
      simp only [List.mem_map] at hn₁
      obtain ⟨r₁, _, rfl⟩ := hn₁
      simp only [List.mem_flatMap, List.mem_map] at hn₂
      obtain ⟨nm₂, hnm₂, r₂, _, rfl⟩ := hn₂
      simp only [nodeOf] at hlab
      exact absurd (hlab ▸ List.mem_map.mpr ⟨nm₂, hnm₂, rfl⟩) hnd.1

/-- Primary-key discipline (`ValidDb`) and unique node labels guarantee that every node
in `graphOf m db` has a non-NULL key and `(label, key)` is globally unique. -/
theorem graphOf_uniqueNodeKeys {α : Type} [Scalar α] [DecidableEq α] {m : Mapping} {db : Tables α}
    (hv : ValidDb m db) (hnd : (m.nodes.map (·.label)).Nodup) :
    (graphOf m db).UniqueNodeKeys := by
  refine ⟨?_, ?_⟩
  · intro n hn c hc
    simp only [graphOf, List.mem_flatMap, List.mem_map] at hn
    obtain ⟨nm, hnm, row, hrow, rfl⟩ := hn
    simp only [nodeOf, List.mem_map] at hc
    obtain ⟨col, hcol, rfl⟩ := hc
    exact (hv.1 nm hnm).1 row hrow col hcol
  · exact pairwise_flatMap_nodes db m.nodes hnd (fun nm hnm => (hv.1 nm hnm).2)

/-- A validated mapping paired with a valid database satisfying referential integrity
produces a well-formed `PGraph`. -/
theorem graphOf_wellFormed {α : Type} [Scalar α] [DecidableEq α]
    {m : Mapping} {db : Tables α}
    (hval : validateMapping m = .ok ()) (hv : ValidDb m db) (href : RefIntegrity m db) :
    (graphOf m db).WellFormed := by
  have huniq := graphOf_uniqueNodeKeys hv (validateMapping_nodup hval)
  refine ⟨huniq, ?_, ?_⟩
  · -- Non-NULL edge IDs for both table-backed and computed edges.
    intro e he c hc
    simp only [graphOf, List.mem_append, List.mem_flatMap, List.mem_map] at he
    rcases he with ⟨em, hem, row, hrow, rfl⟩ | ⟨ce, _, hce⟩
    · simp only [edgeOf, List.mem_map] at hc
      obtain ⟨col, hcol, rfl⟩ := hc
      exact (hv.2 em hem).1 row hrow col hcol
    · simp only [computedEdges, List.mem_flatMap, List.mem_filter, List.mem_map] at hce
      obtain ⟨ns, ⟨hns, _⟩, s, hs, nt, ⟨hnt, _⟩, t, ht, rfl⟩ := hce
      have ht_in : t ∈ db nt.table := (mem_rankTargets ht).1
      simp only [computedEdgeOf, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨col, hcol, rfl⟩ | ⟨col, hcol, rfl⟩
      · exact (hv.1 ns hns).1 s hs col hcol
      · exact (hv.1 nt hnt).1 t ht_in col hcol
  · -- Endpoint existence for both table-backed and computed edges.
    intro e he
    simp only [graphOf, List.mem_append, List.mem_flatMap, List.mem_map] at he
    rcases he with ⟨em, hem, row, hrow, rfl⟩ | ⟨ce, _, hce⟩
    · obtain ⟨⟨ns, hns, hnsl, nr, hnr, hkeqs⟩, ⟨nt, hnt, hntl, tr, htr, hkeqt⟩⟩ := href em hem row hrow
      refine ⟨⟨nodeOf ns nr, ?_, by simp [nodeOf, edgeOf, hnsl], hkeqs⟩,
              ⟨nodeOf nt tr, ?_, by simp [nodeOf, edgeOf, hntl], hkeqt⟩⟩
      · simp only [graphOf, List.mem_flatMap, List.mem_map]
        exact ⟨ns, hns, nr, hnr, rfl⟩
      · simp only [graphOf, List.mem_flatMap, List.mem_map]
        exact ⟨nt, hnt, tr, htr, rfl⟩
    · simp only [computedEdges, List.mem_flatMap, List.mem_filter, List.mem_map] at hce
      obtain ⟨ns, ⟨hns, hnsl⟩, s, hs, nt, ⟨hnt, hntl⟩, t, ht, rfl⟩ := hce
      have ht_in : t ∈ db nt.table := (mem_rankTargets ht).1
      have hnsl' : ns.label = ce.sourceLabel := by simpa using hnsl
      have hntl' : nt.label = ce.targetLabel := by simpa using hntl
      have hsome_s : ∀ c ∈ ns.key.map s, c.isSome = true := by
        intro c hc; simp only [List.mem_map] at hc
        obtain ⟨col, hcol, rfl⟩ := hc; exact (hv.1 ns hns).1 s hs col hcol
      have hsome_t : ∀ c ∈ nt.key.map t, c.isSome = true := by
        intro c hc; simp only [List.mem_map] at hc
        obtain ⟨col, hcol, rfl⟩ := hc; exact (hv.1 nt hnt).1 t ht_in col hcol
      refine ⟨⟨nodeOf ns s, ?_, by simp [nodeOf, computedEdgeOf, hnsl'], (keyEq_eq_iff _ _).mpr ⟨rfl, hsome_s⟩⟩,
              ⟨nodeOf nt t, ?_, by simp [nodeOf, computedEdgeOf, hntl'], (keyEq_eq_iff _ _).mpr ⟨rfl, hsome_t⟩⟩⟩
      · simp only [graphOf, List.mem_flatMap, List.mem_map]
        exact ⟨ns, hns, s, hs, rfl⟩
      · simp only [graphOf, List.mem_flatMap, List.mem_map]
        exact ⟨nt, hnt, t, ht_in, rfl⟩

/-! ## `findNodeIdx` characterization and `embedGraph_wellFormed` -/

private theorem mapIdxFrom_map_id {β γ : Type} (f : Nat → β → γ) (getId : γ → Nat)
    (hid : ∀ i x, getId (f i x) = i) :
    ∀ (k : Nat) (xs : List β), (mapIdxFrom f k xs).map getId = List.range' k xs.length
  | _, [] => rfl
  | k, _ :: rest => by
    simp only [mapIdxFrom, List.map_cons, hid, List.length_cons, List.range'_succ]
    congr 1
    exact mapIdxFrom_map_id f getId hid (k + 1) rest

private theorem range'_nodup : ∀ (k n : Nat), (List.range' k n).Nodup
  | _, 0 => .nil
  | k, n + 1 => by
    simp only [List.range'_succ, List.nodup_cons]
    refine ⟨?_, range'_nodup (k + 1) n⟩
    intro hm
    have := List.mem_range'.mp hm
    omega

private theorem findIdx?_some_iff_lt {β : Type} (p : β → Bool) :
    ∀ (xs : List β) (i : Nat),
      xs.findIdx? p = some i →
      ∃ x, xs[i]? = some x ∧ p x = true ∧ ∀ j < i, ∀ y, xs[j]? = some y → p y = false
  | [], _, h => by simp [List.findIdx?, List.findIdx?.go] at h
  | x :: xs, i, h => by
    have hgo : ∀ (k : Nat) (ys : List β) (idx : Nat),
        List.findIdx?.go p ys k = some idx →
        k ≤ idx ∧ ∃ y, ys[idx - k]? = some y ∧ p y = true ∧
          ∀ j < idx - k, ∀ z, ys[j]? = some z → p z = false := by
      intro k ys
      induction ys generalizing k with
      | nil => intro _ hg; simp [List.findIdx?.go] at hg
      | cons y rest ih =>
        intro idx hg
        simp only [List.findIdx?.go] at hg
        cases hp : p y with
        | true =>
          simp only [hp, ↓reduceIte, Option.some.injEq] at hg
          subst hg
          exact ⟨Nat.le_refl _, y, by simp, hp, fun j hj => by omega⟩
        | false =>
          simp only [hp, Bool.false_eq_true, ↓reduceIte] at hg
          obtain ⟨hle, z, hz, hpz, hprev⟩ := ih (k + 1) idx hg
          refine ⟨by omega, z, ?_, hpz, ?_⟩
          · have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
            simpa [hsub] using hz
          · intro j hj w hw
            cases j with
            | zero => simp at hw; subst hw; exact hp
            | succ j' => exact hprev j' (by omega) w (by simpa using hw)
    have ⟨_, y, hy, hpy, hprev⟩ := hgo 0 (x :: xs) i h
    exact ⟨y, by simpa using hy, hpy, by simpa using hprev⟩

private theorem findIdx?_none_iff {β : Type} (p : β → Bool) :
    ∀ (xs : List β), xs.findIdx? p = none ↔ ∀ x ∈ xs, p x = false := by
  intro xs
  have hgo : ∀ (k : Nat) (ys : List β),
      List.findIdx?.go p ys k = none ↔ ∀ y ∈ ys, p y = false := by
    intro k ys
    induction ys generalizing k with
    | nil => simp [List.findIdx?.go]
    | cons y rest ih =>
      simp only [List.findIdx?.go, List.mem_cons, forall_eq_or_imp]
      cases hp : p y with
      | true => simp
      | false => simp [ih (k + 1)]
  exact hgo 0 xs

private theorem pairwise_getElem?_ne {β : Type} {R : β → β → Prop} :
    ∀ {xs : List β}, xs.Pairwise R → ∀ {i j : Nat} {x y : β},
      i < j → xs[i]? = some x → xs[j]? = some y → R x y
  | [], _, _, _, _, _, _, hx, _ => by simp at hx
  | a :: rest, hpw, i, j, x, y, hlt, hx, hy => by
    rw [List.pairwise_cons] at hpw
    cases i with
    | zero =>
      simp at hx; subst hx
      cases j with
      | zero => omega
      | succ j' =>
        simp at hy
        exact hpw.1 y (List.mem_of_getElem? hy)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact pairwise_getElem?_ne hpw.2 (i := i') (j := j') (by omega) (by simpa using hx) (by simpa using hy)

/-- Under `G.UniqueNodeKeys`, `findNodeIdx G.nodes lbl k = i` holds for a node `G.nodes[i]? = some n`
if and only if `n.label = lbl ∧ keyEq n.key k = true`. -/
theorem findNodeIdx_eq_iff {G : PGraph CypherScalar} (hu : G.UniqueNodeKeys)
    {i : Nat} {n : GNode CypherScalar} (hi : G.nodes[i]? = some n)
    (lbl : String) (k : List (Option CypherScalar)) :
    findNodeIdx G.nodes lbl k = i ↔ n.label = lbl ∧ keyEq n.key k = true := by
  unfold findNodeIdx
  have hilt : i < G.nodes.length :=
    Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at hi; cases hi
  cases hfind : G.nodes.findIdx? (fun m => m.label == lbl && keyEq m.key k) with
  | none =>
    simp only [Option.getD_none]
    have hall := (findIdx?_none_iff _ G.nodes).mp hfind
    constructor
    · intro hlen; omega
    · rintro ⟨hlab, hkeq⟩
      have hmem : n ∈ G.nodes := List.mem_of_getElem? hi
      have hf := hall n hmem
      simp [hlab, hkeq] at hf
  | some j =>
    simp only [Option.getD_some]
    obtain ⟨m, hm, hpm, hprev⟩ := findIdx?_some_iff_lt _ G.nodes j hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpm
    constructor
    · rintro rfl
      rw [hi] at hm; cases hm
      exact hpm
    · rintro ⟨hlab, hkeq⟩
      by_cases hji : j = i
      · exact hji
      · exfalso
        have hkeq_m := (keyEq_eq_iff m.key k).mp hpm.2
        have hkeq_n := (keyEq_eq_iff n.key k).mp hkeq
        have hkeys : m.key = n.key := hkeq_m.1.trans hkeq_n.1.symm
        rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
        · exact pairwise_getElem?_ne hu.2 hlt hm hi (hpm.1.trans hlab.symm) hkeys
        · exact pairwise_getElem?_ne hu.2 hgt hi hm (hlab.trans hpm.1.symm) hkeys.symm

/-- `findNodeIdx G.nodes lbl k < G.nodes.length` iff some node matches `(lbl, k)`. -/
theorem findNodeIdx_lt_iff (G : PGraph CypherScalar) (lbl : String) (k : List (Option CypherScalar)) :
    findNodeIdx G.nodes lbl k < G.nodes.length ↔
      ∃ n ∈ G.nodes, n.label = lbl ∧ keyEq n.key k = true := by
  unfold findNodeIdx
  cases hfind : G.nodes.findIdx? (fun m => m.label == lbl && keyEq m.key k) with
  | none =>
    simp only [Option.getD_none, Nat.lt_irrefl, false_iff, not_exists, not_and]
    intro n hn hlab hkeq
    have hf := (findIdx?_none_iff _ G.nodes).mp hfind n hn
    simp [hlab, hkeq] at hf
  | some j =>
    simp only [Option.getD_some]
    obtain ⟨m, hm, hpm, _⟩ := findIdx?_some_iff_lt _ G.nodes j hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hpm
    have hjlt : j < G.nodes.length :=
      Nat.lt_of_not_le fun hge => by rw [List.getElem?_eq_none hge] at hm; cases hm
    exact ⟨fun _ => ⟨m, List.mem_of_getElem? hm, hpm⟩, fun _ => hjlt⟩

/-- Embedding a well-formed `PGraph` produces a well-formed openCypher `Graph`. -/
theorem embedGraph_wellFormed {G : PGraph CypherScalar} (hwf : G.WellFormed) :
    (embedGraph G).WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · unfold embedGraph
    rw [mapIdxFrom_map_id embedNode (·.id) (fun _ _ => rfl)]
    exact range'_nodup 0 G.nodes.length
  · unfold embedGraph
    rw [mapIdxFrom_map_id (embedEdge G.nodes) (·.id) (fun _ _ => rfl)]
    exact range'_nodup 0 G.edges.length
  · intro r hr
    unfold embedGraph at hr
    have hmem : ∀ (k : Nat) (es : List (GEdge CypherScalar)),
        r ∈ mapIdxFrom (embedEdge G.nodes) k es →
        ∃ j e, e ∈ es ∧ r = embedEdge G.nodes j e := by
      intro k es
      induction es generalizing k with
      | nil => intro hm; cases hm
      | cons e rest ih =>
        intro hm
        simp only [mapIdxFrom, List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact ⟨k, e, List.mem_cons_self .., rfl⟩
        · obtain ⟨j, e', he', rfl⟩ := ih (k + 1) hm
          exact ⟨j, e', List.mem_cons_of_mem _ he', rfl⟩
    obtain ⟨j, e, he, rfl⟩ := hmem 0 G.edges hr
    obtain ⟨hs, ht⟩ := hwf.2.2 e he
    have hslt : findNodeIdx G.nodes e.srcLabel e.src < G.nodes.length :=
      (findNodeIdx_lt_iff G e.srcLabel e.src).mpr hs
    have htlt : findNodeIdx G.nodes e.dstLabel e.dst < G.nodes.length :=
      (findNodeIdx_lt_iff G e.dstLabel e.dst).mpr ht
    simp only [embedEdge, embedGraph_node?]
    exact ⟨by simp [List.getElem?_eq_getElem hslt], by simp [List.getElem?_eq_getElem htlt]⟩

/-- **Main Well-Formedness Theorem:** a validated mapping and a valid database satisfying
referential integrity produce a well-formed openCypher `Graph` under `embedGraph (graphOf m db)`. -/
theorem validatedMapping_embedGraph_wellFormed {m : Mapping} {db : Tables CypherScalar}
    (hval : validateMapping m = .ok ()) (hv : ValidDb m db) (href : RefIntegrity m db) :
    (embedGraph (graphOf m db)).WellFormed :=
  embedGraph_wellFormed (graphOf_wellFormed hval hv href)

end CypherLean
