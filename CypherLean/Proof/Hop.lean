import CypherLean.Proof.Aggregate

/-!
# Hops: graph-side structure

The relationships of `graphOf m db` are grouped by the mapping that
contributes them. A hop's lowering picks the one mapping that can connect its
endpoints; every other mapping contributes no rows to the hop.
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

theorem flatMap_filter_nil {l : List β} {p : β → Bool} {f : β → List γ}
    (h : ∀ x ∈ l, p x = false → f x = []) : l.flatMap f = (l.filter p).flatMap f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih fun y hy => h y (by simp [hy])
    by_cases hp : p x
    · simp [List.filter_cons, hp, ih']
    · simp [List.filter_cons, hp, ih', h x (by simp) (by simpa using hp)]

theorem Forall2.flatMap_same {R : β → γ → Prop} {f : δ → List β} {g : δ → List γ} :
    ∀ {l : List δ}, (∀ x ∈ l, Forall2 R (f x) (g x)) → Forall2 R (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact Forall2.append (h x (by simp)) (Forall2.flatMap_same fun y hy => h y (by simp [hy]))

theorem Forall2.map_same {R : β → γ → Prop} {f : δ → β} {g : δ → γ} :
    ∀ {l : List δ}, (∀ x ∈ l, R (f x) (g x)) → Forall2 R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: xs, h => .cons (h x (by simp)) (Forall2.map_same fun y hy => h y (by simp [hy]))

theorem keyEq_nil_left (b : List (Option α)) : keyEq [] b = b.isEmpty := by
  cases b <;> simp [keyEq]

theorem keyEq_cons (x y : Option α) (xs ys : List (Option α)) :
    keyEq (x :: xs) (y :: ys) = ((match x, y with
      | some a, some b => decide (a = b)
      | _, _ => false) && keyEq xs ys) := by
  simp only [keyEq, List.length_cons, List.zip_cons_cons, List.all_cons]
  cases x <;> cases y <;> simp [Bool.and_comm, Bool.and_left_comm]

theorem keyEq_iff : ∀ (a b : List (Option α)), keyEq a b = true ↔ a = b ∧ ∀ x ∈ a, x.isSome
  | [], b => by cases b <;> simp [keyEq]
  | x :: xs, [] => by simp [keyEq]
  | x :: xs, y :: ys => by
    rw [keyEq_cons, Bool.and_eq_true, keyEq_iff xs ys]
    cases x <;> cases y <;> simp
    constructor
    · rintro ⟨rfl, rfl, h⟩; exact ⟨⟨rfl, rfl⟩, h⟩
    · rintro ⟨⟨rfl, rfl⟩, h⟩; exact ⟨rfl, rfl, h⟩

/-- With pairwise-distinct non-NULL keys, exactly one row has a given row's key. -/
theorem filter_key_unique {key : Row α → List (Option α)} :
    ∀ {l : List (Row α)} {r : Row α}, (l.Pairwise fun a b => key a ≠ key b) → r ∈ l → (∀ x ∈ key r, x.isSome) →
      l.filter (fun s => keyEq (key r) (key s)) = [r]
  | [], _, _, hr, _ => by simp at hr
  | s :: l, r, hp, hr, hnn => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hr with rfl | hr'
    · rw [List.filter_cons, if_pos ((keyEq_iff _ _).mpr ⟨rfl, hnn⟩)]
      congr 1
      apply List.filter_eq_nil_iff.mpr
      intro t ht h
      exact hp.1 t ht ((keyEq_iff _ _).mp h).1
    · have hne : keyEq (key r) (key s) = false := by
        cases h : keyEq (key r) (key s)
        · rfl
        · exact absurd ((keyEq_iff _ _).mp h).1.symm (hp.1 r hr')
      rw [List.filter_cons, hne]
      exact filter_key_unique hp.2 hr' hnn

/-! ## Relationships by mapping -/

def relEdges (m : Mapping) (db : Tables α) : RelMapping → List (GEdge α)
  | .table em => (db em.table).map (edgeOf em)
  | .computed ce => computedEdges m db ce

theorem graphOf_edges (m : Mapping) (db : Tables α) :
    (graphOf m db).edges = (relList m).flatMap (relEdges m db) := by
  simp [graphOf, relList, relEdges, List.flatMap_append, List.flatMap_map]

theorem mem_computedEdges {m : Mapping} {db : Tables α} {ce : ComputedEdge} {e : GEdge α} :
    e ∈ computedEdges m db ce ↔ ∃ ns ∈ m.nodes, ns.label = ce.sourceLabel ∧ ∃ nt ∈ m.nodes,
      nt.label = ce.targetLabel ∧ ∃ s ∈ db ns.table, ∃ t ∈ rankTargets ce s (db nt.table),
        e = computedEdgeOf ce ns nt s t := by
  simp only [computedEdges, List.mem_flatMap, List.mem_filter, List.mem_map, beq_iff_eq]
  constructor
  · rintro ⟨ns, ⟨hns, hl⟩, s, hs, nt, ⟨hnt, hl'⟩, t, ht, rfl⟩
    exact ⟨ns, hns, hl, nt, hnt, hl', s, hs, t, ht, rfl⟩
  · rintro ⟨ns, hns, hl, nt, hnt, hl', s, hs, t, ht, rfl⟩
    exact ⟨ns, ⟨hns, hl⟩, s, hs, nt, ⟨hnt, hl'⟩, t, ht, rfl⟩

theorem edgeFrom_iff {m : Mapping} {db : Tables α} {r : RelMapping} {e : GEdge α} :
    EdgeFrom m db r e ↔ r ∈ relList m ∧ e ∈ relEdges m db r := by
  cases r with
  | table em =>
    simp only [EdgeFrom, relList, relEdges, List.mem_append, List.mem_map, RelMapping.table.injEq,
      exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
    constructor
    · rintro ⟨h, row, hr, rfl⟩; exact ⟨h, row, hr, rfl⟩
    · rintro ⟨h, row, hr, rfl⟩; exact ⟨h, row, hr, rfl⟩
  | computed ce =>
    simp only [EdgeFrom, relList, relEdges, List.mem_append, List.mem_map, RelMapping.computed.injEq,
      exists_eq_right, reduceCtorEq, and_false, exists_false, false_or, mem_computedEdges]

/-- Type and endpoint labels of a relationship come from its mapping. -/
theorem relEdges_shape {m : Mapping} {db : Tables α} {r : RelMapping} {e : GEdge α} (h : e ∈ relEdges m db r) :
    e.type = r.type ∧ e.srcLabel = r.ends.1 ∧ e.dstLabel = r.ends.2 := by
  cases r with
  | table em =>
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, rfl, rfl⟩
  | computed ce =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := mem_computedEdges.mp h
    exact ⟨rfl, rfl, rfl⟩

/-- Relationship identities are non-NULL. -/
theorem edgeFrom_id_some {m : Mapping} {db : Tables α} (hv : ValidDb m db) {r : RelMapping} {e : GEdge α}
    (h : EdgeFrom m db r e) : ∀ x ∈ e.id, x.isSome := by
  cases r with
  | table em =>
    obtain ⟨hem, row, hrow, rfl⟩ := h
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (hv.2 em hem).1 row hrow c hc
  | computed ce =>
    obtain ⟨_, ns, hns, _, nt, hnt, _, s, hs, t, ht, rfl⟩ := h
    intro x hx
    simp only [computedEdgeOf, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact (hv.1 ns hns).1 s hs c hc
    · exact (hv.1 nt hnt).1 t (mem_rankTargets ht).1 c hc

/-! ## The mapping a hop traverses -/

theorem relMapping_filter {m : Mapping} {s : ExpandSpec} {nl : String} {r : RelMapping}
    (h : relMapping m s nl = .ok r) : (relList m).filter (okRel m s nl) = [r] := by
  unfold relMapping at h
  split at h
  · rename_i hf; cases h; exact hf
  · cases h
  · cases h

theorem okRel_congr (m : Mapping) (s : ExpandSpec) (nl : String) {r r' : RelMapping} (ht : r.type = r'.type) (he : r.ends = r'.ends) :
    okRel m s nl r = okRel m s nl r' := by
  simp only [okRel, nearFarLabels, ht, he]

theorem mem_of_label_nodup : ∀ {l : List NodeMapping}, (l.map (·.label)).Nodup → ∀ {a b : NodeMapping},
    a ∈ l → b ∈ l → a.label = b.label → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, h, a, b, ha, hb, hab => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd hab.symm (h.1 b hb')
    · exact absurd hab (h.1 a ha')
    · exact mem_of_label_nodup h.2 ha' hb' hab

/-- Two relationships of the graph are the same exactly when they come from the
same mapping and have the same identity. -/
theorem edge_eq_iff {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
    {s : ExpandSpec} {nl : String} {r r' : RelMapping} {e h : GEdge α}
    (hu : (relList m).filter (okRel m s nl) = [r]) (he : EdgeFrom m db r e) (hh : EdgeFrom m db r' h) :
    h = e ↔ r' = r ∧ h.id = e.id := by
  constructor
  · rintro rfl
    refine ⟨?_, rfl⟩
    have h1 := relEdges_shape (edgeFrom_iff.mp he).2
    have h2 := relEdges_shape (edgeFrom_iff.mp hh).2
    have hok : okRel m s nl r = true := by
      have : r ∈ (relList m).filter (okRel m s nl) := by rw [hu]; simp
      exact (List.mem_filter.mp this).2
    have hok' : okRel m s nl r' = true := by
      rw [okRel_congr m s nl (r' := r) (by rw [← h1.1, h2.1]) (by
        cases r <;> cases r' <;> simp only [RelMapping.ends] at h1 h2 ⊢ <;> rw [← h1.2.1, ← h1.2.2, h2.2.1, h2.2.2])]
      exact hok
    have : r' ∈ (relList m).filter (okRel m s nl) := List.mem_filter.mpr ⟨(edgeFrom_iff.mp hh).1, hok'⟩
    rw [hu] at this; simpa using this
  · rintro ⟨rfl, hid⟩
    cases r' with
    | table em =>
      obtain ⟨hem, row, hrow, rfl⟩ := he
      obtain ⟨_, row', hrow', rfl⟩ := hh
      rw [edge_id_unique hv hem hrow' hrow hid]
    | computed ce =>
      obtain ⟨_, ns, hns, hls, nt, hnt, hlt, s1, hs1, t1, ht1, rfl⟩ := he
      obtain ⟨_, ns', hns', hls', nt', hnt', hlt', s2, hs2, t2, ht2, rfl⟩ := hh
      have e1 := mem_of_label_nodup hlab hns' hns (by rw [hls, hls'])
      have e2 := mem_of_label_nodup hlab hnt' hnt (by rw [hlt, hlt'])
      subst e1; subst e2
      simp only [computedEdgeOf] at hid
      obtain ⟨k1, k2⟩ := List.append_inj hid (by simp)
      rw [node_key_unique hv hns' hs2 hs1 k1,
        node_key_unique hv hnt' (mem_rankTargets ht2).1 (mem_rankTargets ht1).1 k2]

/-! ## One hop over the graph -/

/-- The rows one relationship contributes to a hop from node `n`. -/
def hopStep (G : PGraph α) (s : ExpandSpec) (r : BRow α) (n : GNode α) (e : GEdge α) : List (BRow α) :=
  let hist := historyOf r s.history
  if labelMatch s.relTypes e.type && (ends s.dir e).1.1 == n.label &&
      keyEq n.key (ends s.dir e).1.2 && !hist.contains e then
    let r1 := match s.relBinding with
      | some b => setB r b (.edge e)
      | none => r
    let r2 := match s.history with
      | some h => setB r1 h (.path (hist ++ [e]))
      | none => r1
    let far := (ends s.dir e).2
    if s.targetMode = .existing then
      match r s.target with
      | .node t =>
        if t.label == far.1 && nodeLabelMatch s.targetLabels t && keyEq far.2 t.key then [r2] else []
      | _ => []
    else
      (G.nodes.filter fun t => t.label == far.1 && nodeLabelMatch s.targetLabels t &&
        keyEq far.2 t.key).map fun t => setB r2 s.target (.node t)
  else []

theorem expandRow_node {G : PGraph α} {s : ExpandSpec} {r : BRow α} {n : GNode α} (h : r s.source = .node n) :
    expandRow G s r = G.edges.flatMap (hopStep G s r n) := by
  simp only [expandRow, h]; rfl

theorem expandRow_null {G : PGraph α} {s : ExpandSpec} {r : BRow α} (h : r s.source = .null) :
    expandRow G s r = [] := by
  simp only [expandRow, h]

theorem ends_labels (dir : Direction) {e : GEdge α} {r : RelMapping} (h1 : e.srcLabel = r.ends.1)
    (h2 : e.dstLabel = r.ends.2) :
    (ends dir e).1.1 = (nearFarLabels dir r).1 ∧ (ends dir e).2.1 = (nearFarLabels dir r).2 := by
  cases dir <;> simp [ends, nearFarLabels, h1, h2]

theorem graphNode_canMatch {m : Mapping} {db : Tables α} {t : GNode α} {ls : LabelExpr}
    (ht : t ∈ (graphOf m db).nodes) (hls : nodeLabelMatch ls t = true) :
    m.nodes.any (fun nm => nm.label == t.label && nm.canMatch ls) = true := by
  simp only [graphOf, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨nm, hnm, row, _, rfl⟩ := ht
  apply List.any_eq_true.mpr
  refine ⟨nm, hnm, ?_⟩
  simp only [nodeOf, beq_self_eq_true, Bool.true_and]
  cases hcan : nm.canMatch ls with
  | true => rfl
  | false => simp [nodeLabelMatch_of_not_canMatch hcan row] at hls

theorem hopStep_ok {m : Mapping} {db : Tables α} {s : ExpandSpec} {g : BRow α} {n : GNode α} {r : RelMapping}
    {e : GEdge α} (he : e ∈ relEdges m db r)
    (hbound : s.targetMode = .existing → ∀ t, g s.target = .node t → t ∈ (graphOf m db).nodes)
    (hne : hopStep (graphOf m db) s g n e ≠ []) :
    okRel m s n.label r = true := by
  obtain ⟨ht, h1, h2⟩ := relEdges_shape he
  obtain ⟨l1, l2⟩ := ends_labels s.dir h1 h2
  unfold hopStep at hne
  simp only at hne
  split at hne
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have hfar : m.nodes.any (fun nm => nm.label == (ends s.dir e).2.1 &&
        nm.canMatch s.targetLabels) = true := by
      split at hne
      · rename_i hex
        split at hne
        · rename_i t hgt
          split at hne
          · rename_i hq
            simp only [Bool.and_eq_true, beq_iff_eq] at hq
            rw [← hq.1.1]; exact graphNode_canMatch (hbound hex t hgt) hq.1.2
          · exact absurd rfl hne
        · exact absurd rfl hne
      · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
        obtain ⟨t, ht', _⟩ := List.mem_map.mp hx
        simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at ht'
        rw [← ht'.2.1.1]; exact graphNode_canMatch ht'.1 ht'.2.1.2
    simp only [okRel, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨by rw [← ht]; exact hc.1.1.1, by rw [← l1]; exact hc.1.1.2⟩, by rw [← l2]; exact hfar⟩
  · exact absurd rfl hne

/-- Only the chosen mapping contributes to a hop. -/
theorem hop_reduce {m : Mapping} {db : Tables α} {s : ExpandSpec} {g : BRow α} {n : GNode α} {r : RelMapping}
    (hu : (relList m).filter (okRel m s n.label) = [r])
    (hbound : s.targetMode = .existing → ∀ t, g s.target = .node t → t ∈ (graphOf m db).nodes) :
    (graphOf m db).edges.flatMap (hopStep (graphOf m db) s g n) =
      (relEdges m db r).flatMap (hopStep (graphOf m db) s g n) := by
  rw [graphOf_edges, List.flatMap_assoc, flatMap_filter_nil (p := okRel m s n.label), hu]
  · simp
  · intro r' _ hok
    apply List.flatMap_eq_nil_iff.mpr
    intro e he
    cases hc : hopStep (graphOf m db) s g n e with
    | nil => rfl
    | cons x xs =>
      have := hopStep_ok he hbound (by rw [hc]; simp)
      rw [this] at hok; cases hok

/-! ## The SQL conditions of a hop -/

theorem isTrue_ofBool (b : Bool) : isTrue (some (Scalar.ofBool b : α)) = b := by
  cases b <;> simp [isTrue, truthOf, Scalar.truth_ofBool]

theorem isTrue_cmpEq (x y : Option α) :
    isTrue (cmpCell .eq x y) = (match x, y with
      | some a, some b => decide (a = b)
      | _, _ => false) := by
  cases x <;> cases y
  · rfl
  · rfl
  · rfl
  · simp only [cmpCell, cmpVal]; exact isTrue_ofBool _

theorem holdsAll_eqExprs (db : Tables α) (T : Stack α) :
    ∀ (as bs : List Sql.Expr), as.length = bs.length →
      holdsAll db T (eqExprs as bs) = keyEq (as.map (evalExpr db T [])) (bs.map (evalExpr db T []))
  | [], [], _ => by simp [eqExprs, holdsAll, keyEq]
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := holdsAll_eqExprs db T as bs h
    simp only [eqExprs, List.zip_cons_cons, List.map_cons, holdsAll] at ih ⊢
    rw [ih, keyEq_cons, evalExpr, isTrue_cmpEq]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- A conjunction of two-valued conditions is two-valued. -/
theorem evalExpr_conjE_bool (db : Tables α) (T : Stack α) :
    ∀ (es : List Sql.Expr), (∀ e ∈ es, ∃ b, evalExpr db T [] e = some (Scalar.ofBool b)) →
      evalExpr db T [] (conjE es) = some (Scalar.ofBool (holdsAll db T es))
  | [], _ => by simp [conjE, holdsAll, evalExpr, Scalar.ofLit_bool]
  | [e], h => by
    obtain ⟨b, hb⟩ := h e (by simp)
    simp [conjE, holdsAll, hb, isTrue_ofBool]
  | e :: e' :: es, h => by
    obtain ⟨b, hb⟩ := h e (by simp)
    have ih := evalExpr_conjE_bool db T (e' :: es) fun x hx => h x (by simp [hx])
    simp only [conjE] at ih ⊢
    rw [evalExpr, hb, ih]
    show _ = some (Scalar.ofBool (isTrue (evalExpr db T [] e) && holdsAll db T (e' :: es)))
    rw [hb, isTrue_ofBool]
    cases b <;> cases holdsAll db T (e' :: es) <;>
      simp [andCell, boolCell, truthOf, Scalar.truth_ofBool, and3]

theorem eqExprs_bool (db : Tables α) (T : Stack α) :
    ∀ (as bs : List Sql.Expr), (∀ x ∈ as, (evalExpr db T [] x).isSome) → (∀ x ∈ bs, (evalExpr db T [] x).isSome) →
      ∀ e ∈ eqExprs as bs, ∃ b, evalExpr db T [] e = some (Scalar.ofBool b)
  | a :: as, b :: bs, ha, hb, e, he => by
    simp only [eqExprs, List.zip_cons_cons, List.map_cons, List.mem_cons] at he
    rcases he with rfl | he
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ha a (by simp))
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hb b (by simp))
      exact ⟨decide (x = y), by simp [evalExpr, hx, hy, cmpCell, cmpVal]⟩
    · exact eqExprs_bool db T as bs (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) e
        (by simpa [eqExprs] using he)
  | [], _, _, _, e, he => by simp [eqExprs] at he
  | _ :: _, [], _, _, e, he => by simp [eqExprs] at he

/-- `NOT (a₁ = b₁ AND …)` over non-NULL identities: they differ. -/
theorem isTrue_notConj (db : Tables α) (T : Stack α) (as bs : List Sql.Expr) (hl : as.length = bs.length)
    (ha : ∀ x ∈ as, (evalExpr db T [] x).isSome) (hb : ∀ x ∈ bs, (evalExpr db T [] x).isSome) :
    isTrue (evalExpr db T [] (.not (conjE (eqExprs as bs)))) =
      !decide (as.map (evalExpr db T []) = bs.map (evalExpr db T [])) := by
  rw [evalExpr, evalExpr_conjE_bool db T _ (eqExprs_bool db T as bs ha hb), holdsAll_eqExprs db T as bs hl]
  have hk : keyEq (as.map (evalExpr db T [])) (bs.map (evalExpr db T [])) =
      decide (as.map (evalExpr db T []) = bs.map (evalExpr db T [])) := by
    cases h : keyEq (as.map (evalExpr db T [])) (bs.map (evalExpr db T []))
    · symm; simp only [decide_eq_false_iff_not]
      intro heq; rw [heq] at h
      have : keyEq (bs.map (evalExpr db T [])) (bs.map (evalExpr db T [])) = true :=
        (keyEq_iff _ _).mpr ⟨rfl, fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact hb y hy⟩
      rw [this] at h; cases h
    · symm; simpa using ((keyEq_iff _ _).mp h).1
  rw [hk]
  cases decide (as.map (evalExpr db T []) = bs.map (evalExpr db T [])) <;>
    simp [notCell, boolCell, not3, truthOf, Scalar.truth_ofBool, isTrue]

theorem edgeFrom_id_length {m : Mapping} {db : Tables α} (hlab : (m.nodes.map (·.label)).Nodup)
    {r : RelMapping} {e h : GEdge α} (he : EdgeFrom m db r e) (hh : EdgeFrom m db r h) :
    e.id.length = h.id.length := by
  cases r with
  | table em =>
    obtain ⟨_, _, _, rfl⟩ := he; obtain ⟨_, _, _, rfl⟩ := hh; simp [edgeOf]
  | computed ce =>
    obtain ⟨_, ns, hns, hls, nt, hnt, hlt, _, _, _, _, rfl⟩ := he
    obtain ⟨_, ns', hns', hls', nt', hnt', hlt', _, _, _, _, rfl⟩ := hh
    have e1 := mem_of_label_nodup hlab hns' hns (by rw [hls, hls'])
    have e2 := mem_of_label_nodup hlab hnt' hnt (by rw [hlt, hlt'])
    subst e1; subst e2
    simp [computedEdgeOf]

/-- Relationship uniqueness: the SQL `NOT (id = earlier id)` conditions hold
exactly when the relationship is not in the history. -/
theorem holdsAll_distinctFrom {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (hlab : (m.nodes.map (·.label)).Nodup) {s : ExpandSpec} {nl : String} {r : RelMapping}
    (hu : (relList m).filter (okRel m s nl) = [r]) {T : Stack α} {id : List Sql.Expr} {e : GEdge α}
    (he : EdgeFrom m db r e) (hid : id.map (evalExpr db T []) = e.id) :
    ∀ {hist : List (GEdge α)} {prior : List (RelMapping × List Sql.Expr)},
      Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db T []) = h.id) hist prior →
      holdsAll db T (distinctFrom r id prior) = !hist.contains e
  | [], [], .nil => by simp [distinctFrom, holdsAll]
  | h :: hist, p :: prior, .cons ⟨hh, hp⟩ hs => by
    have ih := holdsAll_distinctFrom hv hlab hu he hid hs
    simp only [distinctFrom] at ih ⊢
    rw [List.contains_cons, Bool.not_or]
    by_cases hr : p.1 = r
    · have hh' : EdgeFrom m db r h := hr ▸ hh
      have hsome : ∀ x ∈ id, (evalExpr db T [] x).isSome := fun x hx =>
        edgeFrom_id_some hv he _ (by rw [← hid]; exact List.mem_map_of_mem hx)
      have hsome' : ∀ x ∈ p.2, (evalExpr db T [] x).isSome := fun x hx =>
        edgeFrom_id_some hv hh _ (by rw [← hp]; exact List.mem_map_of_mem hx)
      have hl : id.length = p.2.length := by
        have := edgeFrom_id_length hlab he hh'
        rw [← hid, ← hp] at this; simpa using this
      rw [List.filter_cons, if_pos (by simp [hr]), List.map_cons, holdsAll, ih,
        isTrue_notConj db T id p.2 hl hsome hsome', hid, hp]
      congr 1
      have := edge_eq_iff hv hlab hu he hh'
      by_cases heq : h = e
      · subst heq; simp
      · have : ¬ e.id = h.id := fun hc => heq ((edge_eq_iff hv hlab hu he hh').mpr ⟨rfl, hc.symm⟩)
        simp [this, Ne.symm heq]
    · rw [List.filter_cons, if_neg (by simpa using hr), ih]
      have : h ≠ e := fun hc => hr ((edge_eq_iff hv hlab hu he hh).mp hc).1
      simp [Ne.symm this]

/-! ## Endpoints and bindings -/

theorem label_filter {m : Mapping} (hlab : (m.nodes.map (·.label)).Nodup) {nm : NodeMapping} (hnm : nm ∈ m.nodes) :
    m.nodes.filter (fun x => x.label == nm.label) = [nm] := by
  have : ∀ (l : List NodeMapping), (l.map (·.label)).Nodup → nm ∈ l → l.filter (fun x => x.label == nm.label) = [nm] := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro hn hm
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [List.filter_cons, if_pos (by simp)]
        congr 1
        exact List.filter_eq_nil_iff.mpr fun y hy h => hn.1 y hy (by simpa using h)
      · have : (x.label == nm.label) = false := by
          simp only [beq_eq_false_iff_ne]; intro h; exact hn.1 nm hm' h.symm
        rw [List.filter_cons, this]; exact ih hn.2 hm'
  exact this m.nodes hlab hnm

theorem nodeCanMatch_of_filter {m : Mapping} {far : String} {ls : LabelExpr} {tnm : NodeMapping}
    (hl : m.nodes.filter (fun nm => nm.label == far) = [tnm])
    (hcan : m.nodes.any (fun nm => nm.label == far && nm.canMatch ls) = true) :
    tnm.canMatch ls = true := by
  obtain ⟨nm, hmem, htest⟩ := List.any_eq_true.mp hcan
  simp only [Bool.and_eq_true] at htest
  obtain ⟨hlab, hmatch⟩ := htest
  have hf : nm ∈ m.nodes.filter (fun n => n.label == far) := List.mem_filter.mpr ⟨hmem, hlab⟩
  rw [hl] at hf
  have he := List.mem_singleton.mp hf
  simpa [he] using hmatch

theorem nodeCanMatch_of_nodup {m : Mapping} {far : String} {ls : LabelExpr} {tnm : NodeMapping}
    (hd : (m.nodes.map (·.label)).Nodup) (ht : tnm ∈ m.nodes) (hl : tnm.label = far)
    (hcan : m.nodes.any (fun nm => nm.label == far && nm.canMatch ls) = true) :
    tnm.canMatch ls = true := by
  obtain ⟨nm, hm, htest⟩ := List.any_eq_true.mp hcan
  simp only [Bool.and_eq_true] at htest
  obtain ⟨hlab, hmatch⟩ := htest
  have he := mem_of_label_nodup hd hm ht ((beq_iff_eq.mp hlab).trans hl.symm)
  simpa [he] using hmatch

/-- The fresh endpoints are the rows with the right key and subtype labels. -/
theorem hop_targets {m : Mapping} {db : Tables α} {far : String} {tl : LabelExpr} {tnm : NodeMapping}
    (hl : m.nodes.filter (fun nm => nm.label == far) = [tnm]) (fk : List (Option α)) :
    (graphOf m db).nodes.filter (fun t => t.label == far && nodeLabelMatch tl t && keyEq fk t.key) =
      ((db tnm.table).filter fun row => nodeLabelMatch tl (nodeOf tnm row) &&
        keyEq fk (tnm.key.map row)).map (nodeOf tnm) := by
  have hp := nodes_filter m db (· == far) tnm hl
  rw [show (fun t : GNode α => t.label == far && nodeLabelMatch tl t && keyEq fk t.key) =
      (fun t => (nodeLabelMatch tl t && keyEq fk t.key) && (t.label == far)) from by
      funext t; simp only [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm],
    ← List.filter_filter, hp, List.filter_map]
  rfl

theorem SlotAgrees.node_mem {m : Mapping} {db : Tables α} {T : Stack α}
    {t : GNode α} {l p : Nat} {nm : NodeMapping} {pre : String}
    (h : SlotAgrees m db T (.node t) (.node l p nm pre)) : t ∈ (graphOf m db).nodes := by
  rcases h with ⟨hnm, row, hr, he, _⟩ | ⟨he, _⟩
  · cases he
    exact List.mem_flatMap.mpr ⟨nm, hnm, List.mem_map_of_mem hr⟩
  · cases he

theorem Agrees.cons {m : Mapping} {db : Tables α} {ctx : Ctx} {g : BRow α} {T : Stack α}
    (h : Agrees m db ctx g T) (x : String) {v : GVal α} {sl : Slot} (hs : SlotAgrees m db T v sl) :
    Agrees m db ((x, sl) :: ctx) (setB g x v) T := by
  intro b s hb
  rw [ctxSlot_cons] at hb
  simp only [CypherLean.setB]
  split at hb
  · rename_i hx; cases hb; simp only [hx, if_true]; exact hs
  · rename_i hx; simp only [hx, if_false]; exact h b s hb

/-- The relationship history read from the row agrees with the one the
lowering found in its context. -/
theorem hist_agrees {m : Mapping} {db : Tables α} {ctx : Ctx} {g : BRow α} {T : Stack α}
    (h : Agrees m db ctx g T) (hc : Closed ctx g) :
    ∀ {hopt : Option String} {prior}, historyEdges ctx hopt = .ok prior →
      Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db T []) = h.id) (historyOf g hopt) prior
  | none, prior, hp => by simp [historyEdges] at hp; subst hp; exact .nil
  | some x, prior, hp => by
    simp only [historyEdges] at hp
    split at hp
    · rename_i a es hf
      cases hp
      have hs : ctxSlot ctx x = some (.path prior) := by simp [ctxSlot, hf]
      have := h x _ hs
      simp only [SlotAgrees] at this
      simpa [historyOf] using this
    · cases hp
    · rename_i hf
      cases hp
      have hs : ctxSlot ctx x = none := by simp [ctxSlot, hf]
      simp [historyOf, hc x hs]; exact .nil

end CypherLean
