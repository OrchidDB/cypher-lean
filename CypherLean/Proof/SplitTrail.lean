import CypherLean.Proof.Undirected
import CypherLean.Proof.Recursive

/-! A functional cross-label hop followed by a self-label recursive trail. -/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

private def selectedMappings (m : Mapping) (s : ExpandSpec) : List RelMapping :=
  (relList m).filter fun r => labelMatch s.relTypes r.type

private theorem splitTrailMappings_info {m : Mapping} {s : ExpandSpec} {nm : NodeMapping}
    {a b : EdgeMapping} (h : splitTrailMappings m s nm = some (a,b)) :
    splitTrailShape s nm a b = true ∧
      (selectedMappings m s = [.table a, .table b] ∨ selectedMappings m s = [.table b, .table a]) := by
  unfold splitTrailMappings at h
  split at h
  · rename_i x y he
    split at h
    · rename_i hs
      cases h
      exact ⟨hs, Or.inl he⟩
    · split at h
      · rename_i hs
        cases h
        exact ⟨hs, Or.inr he⟩
      · cases h
  · cases h

private theorem splitTrail_info {m : Mapping} {s first tail : ExpandSpec} {nm : NodeMapping}
    (h : splitTrail m s nm = some (first,tail)) :
    expandSupported s = true ∧ s.length.max = none ∧ s.length.min ≤ 1 ∧
      (∀ name, s.history = some name → name ≠ s.target) ∧
      ∃ a b mid, splitTrailShape s nm a b = true ∧
        (selectedMappings m s = [.table a, .table b] ∨ selectedMappings m s = [.table b, .table a]) ∧
        m.nodes.filter (fun n => n.label == (nearFarLabels s.dir (.table a)).2) = [mid] ∧
        nm.subtypes = none ∧ mid.subtypes = none ∧
        splitTrailSpecs s a b = (first,tail) := by
  unfold splitTrail at h
  split at h
  · simp only [Option.bind_eq_bind, Option.guard] at h
    split at h
    · rename_i hguard
      cases hm : splitTrailMappings m s nm with
      | none => simp [hm] at h
      | some pair =>
        rcases pair with ⟨a,b⟩
        simp only [hm, Option.some_bind] at h
        split at h
        · rename_i mid hmid
          split at h
          · rename_i hMid
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at hguard
            refine ⟨hguard.1.1.1.1, hguard.1.1.1.2, hguard.1.1.2, ?_, a, b, mid,
              (splitTrailMappings_info hm).1, (splitTrailMappings_info hm).2, hmid,
              hguard.2, by simpa using hMid, Option.some.inj h⟩
            intro name hn
            simpa [hn] using hguard.1.2
          · cases h
        · cases h
    · cases h
  · cases h

private def nextSteps (G : PGraph α) (s : ExpandSpec) (n : GNode α) (used : List (GEdge α)) :
    List (GEdge α × GNode α) :=
  G.edges.flatMap fun e =>
    if labelMatch s.relTypes e.type && (ends s.dir e).1.1 == n.label &&
        keyEq n.key (ends s.dir e).1.2 && !used.contains e then
      (G.nodes.filter fun x => x.label == (ends s.dir e).2.1 &&
        keyEq (ends s.dir e).2.2 x.key).map fun x => (e,x)
    else []

private theorem walksFrom_next (G : PGraph α) (s : ExpandSpec) (k : Nat) (n : GNode α)
    (used : List (GEdge α)) :
    walksFrom G s (k + 1) n used = (nextSteps G s n used).flatMap fun (e,x) =>
      (walksFrom G s k x (used ++ [e])).map fun w => (e :: w.1, w.2) := by
  rw [nextSteps, List.flatMap_assoc, walksFrom]
  apply flatMap_congr'
  intro e _
  split <;> simp [List.flatMap_map, Function.comp_def]

private theorem nextSteps_congr {G : PGraph α} {s t : ExpandSpec} {n : GNode α}
    {u v : List (GEdge α)} (hd : s.dir = t.dir)
    (ht : ∀ e ∈ G.edges, (ends s.dir e).1.1 = n.label →
      labelMatch s.relTypes e.type = labelMatch t.relTypes e.type)
    (hu : ∀ e ∈ G.edges, labelMatch s.relTypes e.type = true →
      u.contains e = v.contains e) :
    nextSteps G s n u = nextSteps G t n v := by
  unfold nextSteps
  apply flatMap_congr'
  intro e he
  by_cases h : (ends s.dir e).1.1 = n.label
  · have hr := ht e he h
    by_cases hm : labelMatch s.relTypes e.type = true
    · rw [← hd, ← hr, hm, hu e he hm]
    · have hmf : labelMatch s.relTypes e.type = false := by simpa using hm
      simp [← hd, hmf, ← hr]
  · have hn : ((ends s.dir e).1.1 == n.label) = false := beq_eq_false_iff_ne.mpr h
    simp [← hd, hn]

private theorem nextSteps_mem {G : PGraph α} {s : ExpandSpec} {n : GNode α}
    {used : List (GEdge α)} {e : GEdge α} {x : GNode α}
    (h : (e,x) ∈ nextSteps G s n used) :
    e ∈ G.edges ∧ labelMatch s.relTypes e.type = true ∧
      (ends s.dir e).1.1 = n.label ∧ used.contains e = false ∧
      x.label = (ends s.dir e).2.1 := by
  rw [nextSteps, List.mem_flatMap] at h
  obtain ⟨edge, hedge, hx⟩ := h
  split at hx
  · rename_i hcond
    obtain ⟨node, hn, heq⟩ := List.mem_map.mp hx
    cases heq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
    have hl := (List.mem_filter.mp hn).2
    exact ⟨hedge, hcond.1.1.1, hcond.1.1.2, hcond.2, beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hl).1⟩
  · cases hx

private theorem nextSteps_node_mem {G : PGraph α} {s : ExpandSpec} {n : GNode α}
    {used : List (GEdge α)} {p : GEdge α × GNode α} (h : p ∈ nextSteps G s n used) :
    p.2 ∈ G.nodes := by
  rw [nextSteps, List.mem_flatMap] at h
  obtain ⟨edge, _, h⟩ := h
  split at h
  · obtain ⟨node, hn, rfl⟩ := List.mem_map.mp h
    exact (List.mem_filter.mp hn).1
  · cases h

private theorem selectedCases {m : Mapping} {s : ExpandSpec} {a b : EdgeMapping}
    (hp : selectedMappings m s = [.table a, .table b] ∨
          selectedMappings m s = [.table b, .table a]) :
    ∀ r ∈ relList m, labelMatch s.relTypes r.type = true ↔ r = .table a ∨ r = .table b := by
  intro r hr
  have h : r ∈ selectedMappings m s ↔ labelMatch s.relTypes r.type = true := by
    simp [selectedMappings, hr]
  rw [← h]
  rcases hp with hp | hp
  · simp [hp]
  · simp [hp, or_comm]

private theorem selectedLabels {m : Mapping} {s : ExpandSpec} {a b : EdgeMapping}
    (hp : selectedMappings m s = [.table a, .table b] ∨
          selectedMappings m s = [.table b, .table a]) :
    ∀ r ∈ relList m, labelMatch s.relTypes r.type = (r.type == a.relationship || r.type == b.relationship) := by
  have ha : RelMapping.table a ∈ selectedMappings m s := by rcases hp with h|h <;> simp [h]
  have hb : RelMapping.table b ∈ selectedMappings m s := by rcases hp with h|h <;> simp [h]
  have hma := (List.mem_filter.mp ha).2
  have hmb := (List.mem_filter.mp hb).2
  intro r hr
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro ht
    rcases (selectedCases hp r hr).mp ht with rfl | rfl <;> simp [RelMapping.type]
  · rintro (ht | ht)
    · simpa [RelMapping.type, ← ht] using hma
    · simpa [RelMapping.type, ← ht] using hmb

private theorem narrowMappings {m : Mapping} {s : ExpandSpec} {a b : EdgeMapping}
    (hp : selectedMappings m s = [.table a, .table b] ∨
          selectedMappings m s = [.table b, .table a]) (ht : a.relationship ≠ b.relationship) :
    (relList m).filter (fun r => labelMatch (.anyOf [a.relationship]) r.type) = [.table a] := by
  have hf : (relList m).filter (fun r => labelMatch (.anyOf [a.relationship]) r.type) =
      (selectedMappings m s).filter (fun r => labelMatch (.anyOf [a.relationship]) r.type) := by
    unfold selectedMappings
    rw [List.filter_filter]
    apply List.filter_congr
    intro r hr
    rw [selectedLabels hp r hr]
    simp only [labelMatch, List.contains_cons, List.contains_nil, Bool.or_false]
    cases r.type == a.relationship <;> simp
  rw [hf]
  rcases hp with hp | hp <;> simp [hp, labelMatch, RelMapping.type, ht.symm]

private theorem expandRow_next {G : PGraph α} {s : ExpandSpec} {g : BRow α} {n : GNode α}
    (hs : g s.source = .node n) (hf : s.targetMode ≠ .existing) (hr : s.relBinding = none)
    (ht : ∀ p ∈ nextSteps G s n (historyOf g s.history), nodeLabelMatch s.targetLabels p.2 = true) :
    expandRow G s g = (nextSteps G s n (historyOf g s.history)).map fun (e,x) =>
      setB (match s.history with
        | some h => setB g h (.path (historyOf g s.history ++ [e]))
        | none => g) s.target (.node x) := by
  rw [expandRow, hs, nextSteps, List.map_flatMap]
  apply flatMap_congr'
  intro e he
  simp only [hr, hf, ↓reduceIte]
  split
  · rename_i h
    simp only [List.map_map, Function.comp_def]
    have hl : ∀ x ∈ G.nodes.filter (fun x => x.label == (ends s.dir e).2.1 &&
        keyEq (ends s.dir e).2.2 x.key), nodeLabelMatch s.targetLabels x = true := by
      intro x hx
      apply ht (e,x)
      apply List.mem_flatMap.mpr
      refine ⟨e, he, ?_⟩
      rw [if_pos h]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    congr 1
    apply List.filter_congr
    intro x hx
    by_cases heq : (x.label == (ends s.dir e).2.1 && keyEq (ends s.dir e).2.2 x.key) = true
    · have hm := hl x (List.mem_filter.mpr ⟨hx,heq⟩)
      simp only [Bool.and_eq_true] at heq
      simp [heq.1, heq.2, hm]
    · cases h1 : x.label == (ends s.dir e).2.1 <;> cases h2 : keyEq (ends s.dir e).2.2 x.key <;>
        simp_all
  · rfl

private theorem mappedEdge {m : Mapping} {db : Tables α} {e : GEdge α}
    (h : e ∈ (graphOf m db).edges) : ∃ r ∈ relList m, e ∈ relEdges m db r := by
  rw [graphOf_edges] at h
  exact List.mem_flatMap.mp h

private theorem mappedEnds {m : Mapping} {db : Tables α} {r : RelMapping} {e : GEdge α}
    (he : e ∈ relEdges m db r) (dir : Direction) :
    ((ends dir e).1.1, (ends dir e).2.1) = nearFarLabels dir r := by
  obtain ⟨_, hs, ht⟩ := relEdges_shape he
  cases dir <;> simp [ends, nearFarLabels, hs, ht]

private theorem nextSteps_narrow {m : Mapping} {db : Tables α} {s t : ExpandSpec}
    {a b : EdgeMapping} {n : GNode α} (used : List (GEdge α))
    (hp : selectedMappings m s = [.table a, .table b] ∨
          selectedMappings m s = [.table b, .table a])
    (hd : s.dir = t.dir) (ht : t.relTypes = .anyOf [a.relationship])
    (hfar : (nearFarLabels s.dir (.table b)).1 ≠ n.label) :
    nextSteps (graphOf m db) s n used = nextSteps (graphOf m db) t n used := by
  apply nextSteps_congr hd _ (fun _ _ _ => rfl)
  intro e he hn
  obtain ⟨r, hr, her⟩ := mappedEdge he
  rw [ht, (relEdges_shape her).1]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hm
    rcases (selectedCases hp r hr).mp hm with rfl | rfl
    · simp [labelMatch, RelMapping.type]
    · exact False.elim (hfar ((congrArg Prod.fst (mappedEnds her s.dir)).symm.trans hn))
  · intro hm
    rw [selectedLabels hp r hr]
    have heq : (r.type == a.relationship) = true := by
      simpa [labelMatch] using hm
    simp [heq]

private theorem narrow_step_ends {m : Mapping} {db : Tables α} {s : ExpandSpec}
    {em : EdgeMapping} {n : GNode α} {used : List (GEdge α)} {p : GEdge α × GNode α}
    (ht : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (h : p ∈ nextSteps (graphOf m db) s n used) :
    p.2.label = (nearFarLabels s.dir (.table em)).2 := by
  obtain ⟨he, hm, _, _, hx⟩ := nextSteps_mem h
  obtain ⟨r, hr, her⟩ := mappedEdge he
  have hmatch : r ∈ (relList m).filter (fun r => labelMatch s.relTypes r.type) := by
    exact List.mem_filter.mpr ⟨hr, (relEdges_shape her).1 ▸ hm⟩
  rw [ht] at hmatch
  obtain rfl := List.mem_singleton.mp hmatch
  exact hx.trans (congrArg Prod.snd (mappedEnds her s.dir))

private theorem nextSteps_functional {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    {s : ExpandSpec} {em : EdgeMapping} {nm mid : NodeMapping} {nr : Row α}
    (ht : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hmid : m.nodes.filter (fun n => n.label == (nearFarLabels s.dir (.table em)).2) = [mid])
    (hn : nm.label = (nearFarLabels s.dir (.table em)).1)
    (htable : em.table = nm.table) (hnear : (nearFarKeys s.dir em).1 = nm.key)
    (hm : nm ∈ m.nodes) (hr : nr ∈ db nm.table) (used : List (GEdge α)) :
    nextSteps (graphOf m db) s (nodeOf nm nr) used = [] ∨
      ∃ p, nextSteps (graphOf m db) s (nodeOf nm nr) used = [p] := by
  have he : labelMatch s.relTypes em.relationship = true := by
    have h : RelMapping.table em ∈ (relList m).filter (fun r => labelMatch s.relTypes r.type) := by simp [ht]
    exact (List.mem_filter.mp h).2
  rw [nextSteps, walk_edges ht]
  · have hfirst := filter_key_unique (hv.1 nm hm).2 hr
      (fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact (hv.1 nm hm).1 nr hr c hc)
    have hstep :
        (db em.table).flatMap (fun er =>
          if labelMatch s.relTypes (edgeOf em er).type &&
              (ends s.dir (edgeOf em er)).1.1 == (nodeOf nm nr).label &&
              keyEq (nodeOf nm nr).key (ends s.dir (edgeOf em er)).1.2 &&
              !used.contains (edgeOf em er) then
            ((graphOf m db).nodes.filter fun x => x.label == (ends s.dir (edgeOf em er)).2.1 &&
                keyEq (ends s.dir (edgeOf em er)).2.2 x.key).map fun x => (edgeOf em er, x)
          else []) =
        ((db nm.table).filter fun row => keyEq (nm.key.map nr) (nm.key.map row)).flatMap
          fun er => if !used.contains (edgeOf em er) then
            (((db mid.table).filter fun row => keyEq ((nearFarKeys s.dir em).2.map er) (mid.key.map row))).map
               (fun r => (edgeOf em er, nodeOf mid r))
          else [] := by
      rw [htable, flatMap_filter']
      apply flatMap_congr'
      intro er _
      rw [ends_edgeOf, nodes_far hmid]
      have htype : labelMatch s.relTypes (edgeOf em er).type = true := he
      simp only [nodeOf, htype, hn, hnear, beq_self_eq_true, Bool.true_and, List.map_map]
      cases hk : keyEq (nm.key.map nr) (nm.key.map er) <;>
        cases hu : used.contains (edgeOf em er) <;> simp only [hk, hu, Bool.true_and, Bool.false_and,
          Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Function.comp_def, nodeOf]
    rw [hstep, hfirst]
    by_cases hu : used.contains (edgeOf em nr) = false
    · have hu' : edgeOf em nr ∉ used := by simpa using hu
      have hm' : mid ∈ m.nodes := by
        have h : mid ∈ m.nodes.filter (fun n => n.label == (nearFarLabels s.dir (.table em)).2) := by simp [hmid]
        exact (List.mem_filter.mp h).1
      by_cases hex : ∃ tr ∈ db mid.table, keyEq ((nearFarKeys s.dir em).2.map nr) (mid.key.map tr) = true
      · obtain ⟨tr, ht, he⟩ := hex
        obtain ⟨heq, hnn⟩ := (keyEq_iff _ _).mp he
        have hlast := filter_key_unique (hv.1 mid hm').2 ht (by rwa [heq] at hnn)
        rw [← heq] at hlast
        simp [hu, hu', hlast]
      · have hlast : ((db mid.table).filter fun tr =>
            keyEq ((nearFarKeys s.dir em).2.map nr) (mid.key.map tr)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro tr ht he
          exact hex ⟨tr, ht, he⟩
        simp [hu, hu', hlast]
    · have hu' : edgeOf em nr ∈ used := by simpa using hu
      simp [hu']
  · intro e h; simp [h]

private theorem walksFrom_ignore_unmatched {G : PGraph α} (s : ExpandSpec) (e : GEdge α)
    (he : labelMatch s.relTypes e.type = false) :
    ∀ k n u v, walksFrom G s k n (u ++ e :: v) = walksFrom G s k n (u ++ v) := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro n u v
    simp only [walksFrom]
    apply flatMap_congr'
    intro edge _
    by_cases hm : labelMatch s.relTypes edge.type = true
    · have hne : edge ≠ e := fun h => by subst edge; rw [he] at hm; cases hm
      have hc : (u ++ e :: v).contains edge = (u ++ v).contains edge := by
        simp [hne]
      simp only [hm, hc]
      split
      · apply flatMap_congr'
        intro x _
        rw [show (u ++ e :: v) ++ [edge] = u ++ e :: (v ++ [edge]) by simp [List.append_assoc],
          show (u ++ v) ++ [edge] = u ++ (v ++ [edge]) by simp [List.append_assoc],
          ih]
      · rfl
    · have hm' : labelMatch s.relTypes edge.type = false := by simpa using hm
      simp [hm']

private theorem walksFrom_closed_label {G : PGraph α} {s t : ExpandSpec} {label : String}
    (hnext : ∀ n u, n.label = label → nextSteps G s n u = nextSteps G t n u)
    (hclosed : ∀ n u, n.label = label → ∀ p ∈ nextSteps G t n u, p.2.label = label) :
    ∀ k n u, n.label = label → walksFrom G s k n u = walksFrom G t k n u := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro n u hn
    rw [walksFrom_next, walksFrom_next, hnext n u hn]
    apply flatMap_congr'
    intro p hp
    rcases p with ⟨e,x⟩
    simp only
    rw [ih x (u ++ [e]) (hclosed n u hn (e,x) hp)]

private def trailBind (s : ExpandSpec) (g : BRow α) (u es : List (GEdge α)) (n : GNode α) : BRow α :=
  setB (match s.history with
    | some h => setB g h (.path (u ++ es))
    | none => g) s.target (.node n)

private def depthRows (G : PGraph α) (s : ExpandSpec) (g : BRow α) (n : GNode α) (k : Nat) :
    List (BRow α) :=
  let u := historyOf g s.history
  ((walksFrom G s k n u).filter fun w => nodeLabelMatch s.targetLabels w.2).map
    fun w => trailBind s g u w.1 w.2

private theorem expandVar_depthRows {G : PGraph α} {s : ExpandSpec} {g : BRow α} {n : GNode α}
    (h : g s.source = .node n) (hmax : s.length.max = none) :
    expandVar G s g =
      (List.range' s.length.min (G.edges.length + 1 - s.length.min)).flatMap (depthRows G s g n) := by
  rw [expandVar, h, hmax, expandUnbounded, h]
  rfl

private theorem shiftedRange (start len : Nat) :
    (List.range' start len).map Nat.succ = List.range' (start + 1) len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => simp only [List.range'_succ, List.map_cons, ih]

private theorem splitTrail_rows {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    {s first tail : ExpandSpec} {nm : NodeMapping} {g : BRow α}
    (h : splitTrail m s nm = some (first,tail))
    (hsource : (∃ nr ∈ db nm.table, nm ∈ m.nodes ∧ g s.source = .node (nodeOf nm nr)) ∨
      g s.source = .null) :
    expandVar (graphOf m db) s g =
      (expandRow (graphOf m db) first g).flatMap (expandVar (graphOf m db) tail) := by
  obtain ⟨hsupp, hmax, hmin, hname, a, b, mid, hshape, hp, hmid, hnsub, hmsub, hspec⟩ := splitTrail_info h
  cases hspec
  have hsingle : ¬ singleHop s := by
    intro h
    have hs : s.length = ⟨1, some 1⟩ := beq_iff_eq.mp h
    rw [hs] at hmax
    cases hmax
  have hbindNew : s.targetMode = .bindNew ∧ s.relBinding = none := by
    simp only [expandSupported, if_neg hsingle, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hsupp
    exact hsupp.2.1
  have hfresh : s.targetMode ≠ .existing := by simp [hbindNew.1]
  have hrel := hbindNew.2
  rcases hsource with ⟨nr, hnrow, hnm, hn⟩ | hnull
  · let G := graphOf m db
    let n := nodeOf nm nr
    let u := historyOf g s.history
    let first := (splitTrailSpecs s a b).1
    let tail := (splitTrailSpecs s a b).2
    let label := (nearFarLabels s.dir (.table a)).2
    simp only [splitTrailShape, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hshape
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnl, hcross⟩, hbnear⟩, hbfar⟩, htable⟩, hnear⟩, htype⟩, htarget⟩, hreject⟩ := hshape
    have hnear' : (nearFarKeys s.dir a).1 = nm.key := by
      cases hd : s.dir <;> simpa [hd, nearFarKeys] using hnear
    have hfirstType : (relList m).filter (fun r => labelMatch first.relTypes r.type) = [.table a] :=
      narrowMappings hp htype
    have htailType : (relList m).filter (fun r => labelMatch tail.relTypes r.type) = [.table b] :=
      narrowMappings (Or.symm hp) htype.symm
    have htypeNarrow : nextSteps G s n u = nextSteps G first n u :=
      nextSteps_narrow u hp rfl rfl (by simp [n, nodeOf, hbnear, hcross])
    have hstepsLabel (p) (hp : p ∈ nextSteps G first n u) : p.2.label = label :=
      narrow_step_ends (s := first) (m := m) (db := db) hfirstType hp
    have hFirstRows : expandRow G first g = (nextSteps G first n u).map
        (fun (e,x) => trailBind s g u [e] x) := by
      apply (expandRow_next (s := first) (G := G) (n := n) hn hfresh hrel)
      intro p hp
      change nodeLabelMatch s.targetLabels p.2 = true
      have hmem := nextSteps_node_mem hp
      have hfiltered : p.2 ∈ (graphOf m db).nodes.filter (fun x => x.label == label) :=
        List.mem_filter.mpr ⟨hmem, by simp [hstepsLabel p hp]⟩
      rw [nodes_filter m db (· == label) mid hmid] at hfiltered
      obtain ⟨row, _, hrow⟩ := List.mem_map.mp hfiltered
      rw [← hrow, nodeLabelMatch_of_subtypes_none hmsub row]
      have hm : mid ∈ m.nodes.filter (fun x => x.label == label) := by rw [hmid]; simp
      have hmidLabel : mid.label = label := beq_iff_eq.mp (List.mem_filter.mp hm).2
      simpa [hmidLabel] using htarget
    have htailEq : ∀ k x us, x.label = label →
        walksFrom G s k x us = walksFrom G tail k x us := by
      apply walksFrom_closed_label
      · intro node us hl
        apply (nextSteps_narrow (s := s) (t := tail) (a := b) (b := a) us (Or.symm hp) rfl rfl)
        rw [hl, hnl]
        exact hcross.symm
      · intro node us _ p h
        exact (narrow_step_ends (s := tail) (m := m) (db := db) htailType h).trans hbfar
    have headZero : depthRows G s g n 0 = [] := by
      simp [depthRows, walksFrom, n, nodeLabelMatch_of_subtypes_none hnsub nr, hreject]
    have headRange :
        (List.range' s.length.min (G.edges.length + 1 - s.length.min)).flatMap (depthRows G s g n) =
        (List.range' 1 G.edges.length).flatMap (depthRows G s g n) := by
      have hs : s.length.min = 0 ∨ s.length.min = 1 := by omega
      rcases hs with hs | hs
      · simp only [hs, Nat.sub_zero, List.range'_succ, List.flatMap_cons, headZero, List.nil_append,
           Nat.zero_add]
      · simp [hs]
    change expandVar G s g = (expandRow G first g).flatMap (expandVar G tail)
    rw [expandVar_depthRows hn hmax, headRange, hFirstRows]
    rcases nextSteps_functional hv hfirstType hmid hnl.symm htable hnear' hnm hnrow u with hnil | ⟨⟨e,x⟩,hOne⟩
    · change nextSteps G first n u = [] at hnil
      rw [hnil]
      apply List.flatMap_eq_nil_iff.mpr
      intro k hk
      simp only [List.mem_range', Nat.one_mul] at hk
      obtain ⟨i, _, rfl⟩ := hk
      have hnil' : walksFrom G s (i+1) n u = [] := by
        rw [walksFrom_next, htypeNarrow, hnil]
        rfl
      change (((walksFrom G s (1+i) n u).filter _).map _) = []
      rw [Nat.add_comm, hnil']
      rfl
    · change nextSteps G first n u = [(e,x)] at hOne
      have hstep : (e,x) ∈ nextSteps G first n u := by rw [hOne]; exact List.mem_cons_self ..
      have ⟨he, hem, _, heused, _⟩ := nextSteps_mem hstep
      have hx := hstepsLabel _ hstep
      have hetail : labelMatch tail.relTypes e.type = false := by
        have he' : e.type = a.relationship := by simpa [first, splitTrailSpecs, labelMatch] using hem
        simp [tail, splitTrailSpecs, labelMatch, he', htype]
      let g' := trailBind s g u [e] x
      have hg' : g' tail.source = .node x := by simp [g', tail, splitTrailSpecs, trailBind, setB]
      have hwalk (k : Nat) :
          walksFrom G s k x (u ++ [e]) = walksFrom G tail k x (historyOf g' tail.history) := by
        rw [htailEq k x (u ++ [e]) hx]
        cases hh : s.history with
        | none =>
          have hi := walksFrom_ignore_unmatched (G := G) tail e hetail k x u []
          simpa [tail, splitTrailSpecs, hh, historyOf, u] using hi
        | some name =>
          have hn := hname name hh
          simp [tail, splitTrailSpecs, hh, historyOf, g', trailBind, setB, hn]
      have hbind (es : List (GEdge α)) (target : GNode α) :
          trailBind tail g' (historyOf g' tail.history) es target =
            trailBind s g u (e :: es) target := by
        funext v
        cases hh : s.history with
        | none => by_cases ht : v = s.target <;> simp [tail, splitTrailSpecs, trailBind, g', hh, setB, ht]
        | some name =>
          have hn := hname name hh
          by_cases ht : v = s.target
          · simp [tail, splitTrailSpecs, trailBind, setB, ht]
          · by_cases hb : v = name
            · simp [tail, splitTrailSpecs, trailBind, g', hh, setB, ht, hb, hn, historyOf, List.append_assoc]
            · simp [tail, splitTrailSpecs, trailBind, g', hh, setB, ht, hb]
      have hdepth (k : Nat) : depthRows G s g n (k+1) = depthRows G tail g' x k := by
        have hw : walksFrom G s (k+1) n u =
            (walksFrom G s k x (u ++ [e])).map (fun w => (e :: w.1, w.2)) := by
          rw [walksFrom_next, htypeNarrow, hOne, List.flatMap_singleton]
        change (((walksFrom G s (k+1) n u).filter _).map _) = _
        rw [hw, List.filter_map, List.map_map, hwalk]
        apply List.map_congr_left
        intro w _
        exact (hbind w.1 w.2).symm
      have hlast : depthRows G tail g' x G.edges.length = [] := by
        have hlt := unusedEdges_lt_of_mem G.edges u he heused
        have hle := List.length_filter_le (fun edge => !u.contains edge) G.edges
        have hw := walksFrom_nil_of_gt_unused G s G.edges.length x (u ++ [e]) (by
          dsimp only [unusedEdges] at hlt hle ⊢
          omega)
        rw [hwalk] at hw
        simp [depthRows, hw]
      rw [hOne, List.map_singleton, List.flatMap_singleton]
      change _ = expandVar G tail g'
      rw [expandVar_depthRows hg' rfl]
      change _ =
        (List.range' 0 (G.edges.length + 1)).flatMap (depthRows G tail g' x)
      rw [← List.range'_append, List.flatMap_append]
      simp only [List.range'_succ, List.range'_zero, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Nat.zero_add, Nat.one_mul, hlast]
      rw [← shiftedRange 0 G.edges.length, List.flatMap_map]
      apply flatMap_congr'
      intro k _
      exact hdepth k
  · simp [expandVar, expandRow, splitTrailSpecs, hnull]

private theorem Forall2.exists_right {β γ : Type} {R : β → γ → Prop} {xs ys}
    (h : Forall2 R xs ys) : ∀ x ∈ xs, ∃ y, R x y := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨y,hxy⟩
    · exact ih z hz

theorem sim_expand {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat}
    {octx : Ctx} {input : Node} {F F' : Frag} {s : ExpandSpec}
    (ih : Sim m db lvl base octx input F) (h : lowerExpand m lvl base F s = .ok F') :
    Sim m db lvl base octx (.graphExpand s input) F' := by
  unfold lowerExpand at h
  split at h
  · exact sim_both hv ‹_› ih h
  · rename_i hnb
    split at h
    · exact sim_both_var hv ‹_› ih h
    · rename_i hnbv
      split at h
      · exact sim_expand_one hv ih h
      · split at h
        · rename_i sl sp nm spre hsrc
          split at h
          · rename_i first tail hsplit
            obtain ⟨next, hfirst, htail⟩ := bind_ok.mp h
            have hs1 := sim_expand_one hv ih hfirst
            have hs2 := sim_expand_one hv hs1 htail
            intro S lv0 r hS h0 hag hcl
            obtain ⟨rows, hr, hrel, _⟩ := ih S lv0 r hS h0 hag hcl
            obtain ⟨out, hout, hrows, hclosed⟩ := hs2 S lv0 r hS h0 hag hcl
            have hsup := (splitTrail_info hsplit).1
            have hmax := (splitTrail_info hsplit).2.1
            have hsingle : singleHop s = false := by
              apply Bool.eq_false_iff.mpr
              intro hh
              have hl : s.length = ⟨1, some 1⟩ := beq_iff_eq.mp hh
              rw [hl] at hmax
              cases hmax
            have hspecs := (splitTrail_info hsplit).2.2.2.2
            obtain ⟨a, b, mid, _, _, _, _, _, hspecs⟩ := hspecs
            have ht : (splitTrailSpecs s a b).2 = tail := congrArg Prod.snd hspecs
            have hf : (splitTrailSpecs s a b).1 = first := congrArg Prod.fst hspecs
            have hTail : singleHop tail = false := by rw [← ht]; rfl
            have hFirst : singleHop first = true := by rw [← hf]; rfl
            have hrows_eq : rows.flatMap (expandVar (graphOf m db) s) =
                (rows.flatMap (expandRow (graphOf m db) first)).flatMap (expandVar (graphOf m db) tail) := by
              rw [List.flatMap_assoc]
              apply flatMap_congr'
              intro g hg
              obtain ⟨lv, ha⟩ := hrel.exists_right g hg
              apply splitTrail_rows hv hsplit
              rcases ha s.source _ (ctxLookup_ok hsrc) with ⟨hm, nr, hnr, hgn, _⟩ | ⟨hgn, _⟩
              · exact Or.inl ⟨nr,hnr,hm,hgn⟩
              · exact Or.inr hgn
            have heval : eval (graphOf m db) (.graphExpand s input) r = some out := by
              simp only [eval, hsup, hsingle, Bool.true_eq, Bool.false_eq_true, ↓reduceIte, hr]
              change some (rows.flatMap (expandVar (graphOf m db) s)) = some out
              rw [hrows_eq]
              simpa only [eval, (lowerExpandOne_inv hfirst).1, (lowerExpandOne_inv htail).1, hr,
                hFirst, hTail, Bool.true_eq, Bool.false_eq_true, ↓reduceIte] using hout
            exact ⟨out,heval,hrows,hclosed⟩
          · exact sim_expand_one hv ih h
        · exact sim_expand_one hv ih h

end CypherLean
