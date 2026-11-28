import CypherLean.Correctness.GraphShapes
import CypherLean.Simplify

/-!
# Lowering preserves rows and multiplicities

`lowerPlan_correct`: whenever `lowerPlan` accepts a Graph IR plan and a
mapping, for every database instance, the Graph IR semantics over the property
graph denoted by the mapping is defined and equals the SQL IR result, row for
row and in the same multiplicities.

Both sides are expressed over one list of witnesses `W`: a seed table row and,
when the hop matched, its edge and target rows. `wRow` reads a witness as a
graph binding row, `wEnv` as a SQL relation environment, and `Agrees` links
the two for every binding the lowerer placed.
-/

namespace CypherLean

open GraphIR

variable {α : Type} [Scalar α] [DecidableEq α]

/-! ## Witnesses -/

abbrev W (α : Type) := Row α × Option (Row α × Row α)

def seedRow (sb : String) (snm : NodeMapping) (s : Row α) : BRow α :=
  setB emptyRow sb (.node (nodeOf snm s))

def wRow (sb tb : String) (snm tnm : NodeMapping) : W α → BRow α
  | (s, none) => seedRow sb snm s
  | (s, some et) => setB (seedRow sb snm s) tb (.node (nodeOf tnm et.2))

def wEnv : W α → Sql.Env α
  | (s, none) => Sql.qualify "seed" s
  | (s, some et) =>
      Sql.combine (Sql.qualify "seed" s) (Sql.combine (Sql.qualify "edge" et.1) (Sql.qualify "target" et.2))

def pairsFrom (db : Tables α) (snm : NodeMapping) (em : EdgeMapping) (tnm : NodeMapping) (s : Row α) :
    List (Row α × Row α) :=
  (db em.table).flatMap fun e =>
    if keyEq (snm.key.map s) (em.sourceKey.map e) then
      ((db tnm.table).filter fun t => keyEq (em.targetKey.map e) (tnm.key.map t)).map (e, ·)
    else []

def hopW (db : Tables α) (snm : NodeMapping) (em : EdgeMapping) (tnm : NodeMapping) (optional : Bool)
    (ok : W α → Bool) (s : Row α) : List (W α) :=
  let ms := (pairsFrom db snm em tnm s).filter fun et => ok (s, some et)
  if optional ∧ ms.isEmpty then [(s, none)] else ms.map fun et => (s, some et)

/-! ## Environments agree with binding rows -/

omit [Scalar α] [DecidableEq α] in
theorem wEnv_seed (w : W α) : wEnv w "seed" = w.1 := by
  rcases w with ⟨s, _ | ⟨e, t⟩⟩ <;> funext c <;> simp [wEnv, Sql.qualify, Sql.combine]

theorem ctxLookup_cons (b x a : String) (v : String × NodeMapping) (rest : Ctx) (nm : NodeMapping) :
    ctxLookup ((x, v) :: rest) b = .ok (a, nm) ↔
      (x = b ∧ v = (a, nm)) ∨ (x ≠ b ∧ ctxLookup rest b = .ok (a, nm)) := by
  unfold ctxLookup
  by_cases hx : x = b
  · subst hx; simp [List.find?_cons]
  · have : (x == b) = false := by simpa using hx
    simp [List.find?_cons, this, hx]

theorem ctxLookup_nil (b a : String) (nm : NodeMapping) : ctxLookup [] b ≠ .ok (a, nm) := by
  simp [ctxLookup]

omit [Scalar α] [DecidableEq α] in
theorem agrees_seed (sb : String) (snm : NodeMapping) (w : W α) :
    Agrees [(sb, ("seed", snm))] (seedRow sb snm w.1) (wEnv w) := by
  intro b a nm hl
  rcases (ctxLookup_cons _ _ _ _ _ _).mp hl with ⟨rfl, hv⟩ | ⟨_, hl'⟩
  · cases hv
    exact .inl ⟨w.1, by simp [seedRow, setB], wEnv_seed w⟩
  · exact absurd hl' (ctxLookup_nil _ _ _)

omit [Scalar α] [DecidableEq α] in
theorem agrees_hop (sb tb : String) (snm tnm : NodeMapping) (hst : tb ≠ sb) (w : W α) :
    Agrees [(sb, ("seed", snm)), (tb, ("target", tnm))] (wRow sb tb snm tnm w) (wEnv w) := by
  intro b a nm hl
  rcases (ctxLookup_cons _ _ _ _ _ _).mp hl with ⟨rfl, hv⟩ | ⟨hne, hl'⟩
  · cases hv
    refine .inl ⟨w.1, ?_, wEnv_seed w⟩
    rcases w with ⟨s, _ | ⟨e, t⟩⟩
    · simp [wRow, seedRow, setB]
    · simp [wRow, seedRow, setB, Ne.symm hst]
  · rcases (ctxLookup_cons _ _ _ _ _ _).mp hl' with ⟨rfl, hv⟩ | ⟨_, hl''⟩
    · cases hv
      rcases w with ⟨s, _ | ⟨e, t⟩⟩
      · refine .inr ⟨by simp [wRow, seedRow, setB, emptyRow, hst], ?_⟩
        funext c; simp [wEnv, Sql.qualify]
      · refine .inl ⟨t, by simp [wRow, setB], ?_⟩
        funext c; simp [wEnv, Sql.qualify, Sql.combine]
    · exact absurd hl'' (ctxLookup_nil _ _ _)

/-! ## The mapping's graph, read through table rows -/

omit [Scalar α] in
theorem nodes_filter (m : Mapping) (db : Tables α) (p : String → Bool) (nm : NodeMapping)
    (hu : m.nodes.filter (fun n => p n.label) = [nm]) :
    (graphOf m db).nodes.filter (fun n => p n.label) = (db nm.table).map (nodeOf nm) := by
  have hp : p nm.label = true := by
    have : nm ∈ m.nodes.filter (fun n => p n.label) := by rw [hu]; simp
    simpa using (List.mem_filter.mp this).2
  simp only [graphOf, List.filter_flatMap]
  rw [flatMap_unique hu]
  · exact List.filter_eq_self.mpr fun n hn => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; simpa [nodeOf] using hp
  · intro y _ hy
    exact List.filter_eq_nil_iff.mpr fun n hn => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hn; simp [nodeOf, hy]

omit [Scalar α] in
theorem seeds_graphOf (m : Mapping) (db : Tables α) (sb : String) (ls : LabelExpr) (snm : NodeMapping)
    (hu : m.nodes.filter (fun n => labelMatch ls n.label) = [snm]) :
    seeds (graphOf m db) sb ls = (db snm.table).map (seedRow sb snm) := by
  simp only [seeds, nodes_filter m db _ snm hu, List.map_map]; rfl

omit [Scalar α] in
theorem expandRow_graphOf (m : Mapping) (db : Tables α) (spec : ExpandSpec) (sb : String)
    (snm : NodeMapping) (em : EdgeMapping) (tnm : NodeMapping) (hsrc : spec.source = sb)
    (hE : m.edges.filter (fun em => labelMatch spec.relTypes em.relationship &&
        em.sourceLabel == snm.label && labelMatch spec.targetLabels em.targetLabel) = [em])
    (hT : m.nodes.filter (fun nm => nm.label == em.targetLabel) = [tnm]) (s : Row α) :
    expandRow (graphOf m db) spec (seedRow sb snm s) =
      (pairsFrom db snm em tnm s).map fun et => wRow sb spec.target snm tnm (s, some et) := by
  have hem : labelMatch spec.relTypes em.relationship = true ∧ em.sourceLabel = snm.label ∧
      labelMatch spec.targetLabels em.targetLabel = true := by
    have hmem : em ∈ [em] := by simp
    rw [← hE] at hmem
    have := (List.mem_filter.mp hmem).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  -- target nodes of an edge from the chosen mapping
  have targets : ∀ (e : Row α), (graphOf m db).nodes.filter (fun t => t.label == em.targetLabel &&
      labelMatch spec.targetLabels t.label && keyEq (em.targetKey.map e) t.key) =
      ((db tnm.table).filter fun t => keyEq (em.targetKey.map e) (tnm.key.map t)).map (nodeOf tnm) := by
    intro e
    have : (graphOf m db).nodes.filter (fun t => t.label == em.targetLabel &&
        labelMatch spec.targetLabels t.label && keyEq (em.targetKey.map e) t.key) =
        ((graphOf m db).nodes.filter (fun t => t.label == em.targetLabel)).filter
          (fun t => keyEq (em.targetKey.map e) t.key) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro t _
      cases hl : (t.label == em.targetLabel)
      · simp [hl]
      · have : t.label = em.targetLabel := by simpa using hl
        simp [hl, this, hem.2.2, Bool.and_comm]
    rw [this, nodes_filter m db (· == em.targetLabel) tnm hT, List.filter_map]
    rfl
  have hv : seedRow sb snm s spec.source = .node (nodeOf snm s) := by simp [seedRow, setB, hsrc]
  have hedges : (graphOf m db).edges = m.edges.flatMap fun em => (db em.table).map (edgeOf em) := rfl
  unfold expandRow
  rw [hv]
  simp only []
  rw [hedges, List.flatMap_assoc]
  simp only [List.flatMap_map]
  rw [flatMap_unique hE]
  · simp only [edgeOf, nodeOf, hem.1, hem.2.1, beq_self_eq_true, Bool.true_and]
    rw [pairsFrom, List.map_flatMap]
    apply flatMap_congr'
    intro e _
    split
    · rw [targets e, List.map_map, List.map_map]; rfl
    · rfl
  · intro em' _ hn
    apply List.flatMap_eq_nil_iff.mpr
    intro e _
    simp only [edgeOf, nodeOf]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hlab : labelMatch spec.targetLabels em'.targetLabel = false := by
        cases h : labelMatch spec.targetLabels em'.targetLabel
        · rfl
        · simp [hc.1.1, hc.1.2, h] at hn
      apply List.map_eq_nil_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro t _ h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1] at h; simp [hlab] at h
    · rfl

/-! ## The emitted join tree -/

theorem holds_keyOn (env : Sql.Env α) (la ra : String) (lk rk : List String) (hl : lk.length = rk.length) :
    Sql.holds env (keyOn la lk ra rk) = keyEq (lk.map (env la)) (rk.map (env ra)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Sql.holds, beq_iff_eq, keyOn, Sql.evalPred_conj, List.mem_map, Prod.exists,
    forall_exists_index, and_imp, keyEq, List.length_map, hl, beq_self_eq_true, Bool.true_and,
    List.all_eq_true, List.zip_map, List.mem_map]
  constructor
  · rintro h _ a b hab rfl
    simpa [Sql.evalPred, Sql.evalCell] using h _ a b hab rfl
  · rintro h _ a b hab rfl
    simpa [Sql.evalPred, Sql.evalCell] using h _ a b hab rfl

omit [Scalar α] [DecidableEq α] in
theorem combine_edge (e t : Row α) : Sql.combine (Sql.qualify "edge" e) (Sql.qualify "target" t) "edge" = e := by
  funext c; simp [Sql.combine, Sql.qualify]

omit [Scalar α] [DecidableEq α] in
theorem combine_target (e t : Row α) :
    Sql.combine (Sql.qualify "edge" e) (Sql.qualify "target" t) "target" = t := by
  funext c; simp [Sql.combine, Sql.qualify]

omit [Scalar α] [DecidableEq α] in
theorem combine_seed (s e t : Row α) :
    Sql.combine (Sql.qualify "seed" s) (Sql.combine (Sql.qualify "edge" e) (Sql.qualify "target" t)) "seed" = s := by
  funext c; simp [Sql.combine, Sql.qualify]

omit [Scalar α] [DecidableEq α] in
theorem combine_seed_edge (s e t : Row α) :
    Sql.combine (Sql.qualify "seed" s) (Sql.combine (Sql.qualify "edge" e) (Sql.qualify "target" t)) "edge" = e := by
  funext c; simp [Sql.combine, Sql.qualify]

omit [Scalar α] in
theorem filter_pairs (l : List (Row α)) (T : Row α → List (Row α)) (P : Row α → Bool)
    (Q : Row α × Row α → Bool) :
    (l.flatMap fun e => (T e).map (e, ·)).filter (fun et => P et.1 && Q et) =
      (l.flatMap fun e => if P e then (T e).map (e, ·) else []).filter Q := by
  simp only [List.filter_flatMap]
  apply flatMap_congr'
  intro e _
  split
  · rename_i hp; simp [List.filter_map, Function.comp_def, hp]
  · rename_i hp
    simp only [List.filter_nil]
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    simp [hp]

theorem isEmpty_map' (l : List β) (f : β → γ) : (l.map f).isEmpty = l.isEmpty := by
  cases l <;> rfl

theorem evalRel_inner (db : Tables α) (em : EdgeMapping) (tnm : NodeMapping)
    (ht : em.targetKey.length = tnm.key.length) :
    Sql.evalRel db (.join .inner (.table em.table "edge") (.table tnm.table "target")
      (keyOn "edge" em.targetKey "target" tnm.key)) =
      ((db em.table).flatMap fun e =>
        ((db tnm.table).filter fun t => keyEq (em.targetKey.map e) (tnm.key.map t)).map (e, ·)).map
        fun et => Sql.combine (Sql.qualify "edge" et.1) (Sql.qualify "target" et.2) := by
  simp only [Sql.evalRel, List.flatMap_map, List.map_flatMap, reduceCtorEq, false_and, if_false]
  apply flatMap_congr'
  intro e _
  have hf : (fun y => Sql.holds (Sql.combine (Sql.qualify "edge" e) y) (keyOn "edge" em.targetKey "target" tnm.key)) ∘
      Sql.qualify "target" = fun t => keyEq (em.targetKey.map e) (tnm.key.map t) := by
    funext t
    rw [Function.comp_apply, holds_keyOn _ _ _ _ _ ht, combine_edge, combine_target]
  rw [List.filter_map, hf, List.map_map, List.map_map]
  rfl

omit [Scalar α] [DecidableEq α] in
theorem attach_wEnv (k : Sql.JoinKind) (s : Row α) (M : List (Row α × Row α)) :
    (if k = .left ∧ M.isEmpty = true then [Sql.qualify "seed" s]
     else M.map (Sql.combine (Sql.qualify "seed" s) ∘ fun et =>
       Sql.combine (Sql.qualify "edge" et.1) (Sql.qualify "target" et.2))) =
    (if decide (k = .left) = true ∧ M.isEmpty = true then [(s, none)] else M.map fun et => (s, some et)).map wEnv := by
  by_cases h : k = .left ∧ M.isEmpty = true
  · rw [if_pos h, if_pos (by simpa using h)]; rfl
  · rw [if_neg h, if_neg (by simpa using h), List.map_map]; rfl

theorem evalRel_hop (db : Tables α) (snm : NodeMapping) (em : EdgeMapping) (tnm : NodeMapping)
    (k : Sql.JoinKind) (hops : List Sql.Expr)
    (hs : snm.key.length = em.sourceKey.length) (ht : em.targetKey.length = tnm.key.length) :
    Sql.evalRel db (.join k (.table snm.table "seed")
      (.join .inner (.table em.table "edge") (.table tnm.table "target") (keyOn "edge" em.targetKey "target" tnm.key))
      (Sql.conj (keyOn "seed" snm.key "edge" em.sourceKey :: hops))) =
    (db snm.table).flatMap fun s =>
      (hopW db snm em tnm (decide (k = .left)) (fun w => hops.all (Sql.holds (wEnv w))) s).map wEnv := by
  rw [Sql.evalRel, evalRel_inner db em tnm ht]
  simp only [Sql.evalRel, List.flatMap_map]
  apply flatMap_congr'
  intro s _
  have hon : ∀ et : Row α × Row α, Sql.holds (Sql.combine (Sql.qualify "seed" s)
      (Sql.combine (Sql.qualify "edge" et.1) (Sql.qualify "target" et.2)))
      (Sql.conj (keyOn "seed" snm.key "edge" em.sourceKey :: hops)) =
      (keyEq (snm.key.map s) (em.sourceKey.map et.1) && hops.all (Sql.holds (wEnv (s, some et)))) := by
    intro et
    change Sql.holds (wEnv (s, some et)) _ = _
    have hk : Sql.holds (wEnv (s, some et)) (keyOn "seed" snm.key "edge" em.sourceKey) =
        keyEq (snm.key.map s) (em.sourceKey.map et.1) := by
      rw [holds_keyOn _ _ _ _ _ hs]
      simp only [wEnv, combine_seed, combine_seed_edge]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, ← hk]
    simp only [Sql.holds, beq_iff_eq, Sql.evalPred_conj, List.forall_mem_cons, List.all_eq_true]
  rw [List.filter_map]
  simp only [Function.comp_def, hon]
  rw [filter_pairs (db em.table) _ (fun e => keyEq (snm.key.map s) (em.sourceKey.map e))
    (fun et => hops.all (Sql.holds (wEnv (s, some et))))]
  simp only [hopW, pairsFrom, isEmpty_map', List.map_map]
  exact attach_wEnv k s _

/-! ## Graph rows as witnesses -/

omit [Scalar α] [DecidableEq α] in
theorem filter_flatMap_fst {l : List (Row α)} {F : Row α → List (W α)} {p : Row α → Bool}
    (hF : ∀ s, ∀ w ∈ F s, w.1 = s) : (l.filter p).flatMap F = (l.flatMap F).filter (fun w => p w.1) := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    rw [List.flatMap_cons, List.filter_append, ← ih]
    by_cases hp : p s = true
    · rw [List.filter_cons_of_pos hp, List.flatMap_cons]
      congr 1
      exact (List.filter_eq_self.mpr fun w hw => by rw [hF s w hw]; exact hp).symm
    · rw [List.filter_cons_of_neg hp]
      have : (F s).filter (fun w => p w.1) = [] :=
        List.filter_eq_nil_iff.mpr fun w hw => by rw [hF s w hw]; exact hp
      rw [this, List.nil_append]

omit [Scalar α] in
theorem hopW_fst (db : Tables α) (snm : NodeMapping) (em : EdgeMapping) (tnm : NodeMapping) (o : Bool)
    (ok : W α → Bool) (s : Row α) : ∀ w ∈ hopW db snm em tnm o ok s, w.1 = s := by
  intro w hw
  simp only [hopW] at hw
  split at hw
  · simp at hw; rw [hw]
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; rfl

omit [Scalar α] in
theorem bodyRows_hop (m : Mapping) (db : Tables α) (b : Body) (h : Hop)
    (fsSeed fsHop : List (BRow α → Option Bool)) (snm : NodeMapping) (em : EdgeMapping) (tnm : NodeMapping)
    (hsu : m.nodes.filter (fun n => labelMatch b.labels n.label) = [snm])
    (hE : m.edges.filter (fun em => labelMatch h.spec.relTypes em.relationship &&
        em.sourceLabel == snm.label && labelMatch h.spec.targetLabels em.targetLabel) = [em])
    (hT : m.nodes.filter (fun nm => nm.label == em.targetLabel) = [tnm])
    (hsrc : h.spec.source = b.seed) :
    bodyRows (graphOf m db) b fsSeed (some (h, fsHop)) =
      (((db snm.table).flatMap (hopW db snm em tnm h.optional
          (fun w => allOk fsHop (wRow b.seed h.spec.target snm tnm w)))).filter
        (fun w => allOk fsSeed (seedRow b.seed snm w.1))).map (wRow b.seed h.spec.target snm tnm) := by
  simp only [bodyRows]
  rw [seeds_graphOf m db b.seed b.labels snm hsu, List.filter_map, List.flatMap_map,
    ← filter_flatMap_fst (p := fun s => allOk fsSeed (seedRow b.seed snm s)) (hopW_fst db snm em tnm _ _),
    List.map_flatMap]
  apply flatMap_congr'
  intro s _
  rw [expandRow_graphOf m db h.spec b.seed snm em tnm hsrc hE hT s, List.filter_map]
  simp only [hopW, isEmpty_map']
  split
  · rename_i hc; rw [if_pos (by simpa using hc)]; rfl
  · rename_i hc; rw [if_neg (by simpa using hc), List.map_map]; rfl

theorem checkKeys_length {l r : List String} {e : String} {u : Unit} (h : checkKeys l r e = .ok u) :
    l.length = r.length := by
  unfold checkKeys at h
  cases h1 : (!l.isEmpty && l.length == r.length)
  · simp [ensure, h1, bind, Except.bind] at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.2

/-! ## Assembly -/

theorem eval_splitDistinct (G : PGraph α) (n : Node) (r : BRow α) :
    eval G n r = if (splitDistinct n).1 then
      (eval G (splitDistinct n).2.2 r).map (uniqueBy fun x => (splitDistinct n).2.1.map x)
    else eval G (splitDistinct n).2.2 r := by
  unfold splitDistinct; split <;> simp [eval]

omit [Scalar α] [DecidableEq α] in
theorem recognize_inv {root : Node} {sh : Shape} (h : recognize root = .ok sh) :
    ∃ input n, root = .graphReturn sh.fields .rowSet input ∧
      (splitDistinct input).2.2 = .graphProject .replaceScope sh.items .propagateError n ∧
      body? (peel n).2 = some sh.body ∧ sh.distinct = (splitDistinct input).1 ∧
      sh.keys = (splitDistinct input).2.1 ∧ sh.topConds = (peel n).1 := by
  unfold recognize at h
  split at h
  · rename_i fields input
    split at h
    · rename_i items n hp
      split at h
      · rename_i b hb
        cases h
        exact ⟨input, n, rfl, hp, hb, rfl, rfl, rfl⟩
      · cases h
    · cases h
  · cases h

omit [Scalar α] [DecidableEq α] in
theorem project_fields (fs : List (String × (BRow α → GVal α))) (nd : (fs.map (·.1)).Nodup) (r : BRow α) :
    (fs.map (·.1)).map (fun f => (f, projectRow fs r f)) = fs.map (fun p => (p.1, p.2 r)) := by
  induction fs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at nd ⊢
    congr 1
    · simp [projectRow]
    rw [← ih nd.2]
    apply List.map_congr_left
    intro f hf
    have hne : (p.1 == f) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; exact nd.1 (h ▸ hf)
    simp [projectRow, List.find?_cons, hne]

theorem mapCells_inj : ∀ a b : List (String × Option α),
    a.map (fun c => (c.1, ofCell c.2)) = b.map (fun c => (c.1, ofCell c.2)) → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [Prod.ext h1 (ofCell_inj _ _ h2), mapCells_inj xs ys h3]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **Stage 1.** For every database and mapping, a plan accepted by the
lowerer means the same rows, with the same multiplicities, in SQL as in the
Graph IR semantics over the mapped property graph. -/
theorem lowerPlan_correct (db : Tables α) (m : Mapping) (p : Plan) (q : Sql.Query)
    (h : lowerPlan m p = .ok q) :
    run (graphOf m db) p = some ((Sql.results db q).map (·.map fun c => (c.1, ofCell c.2))) := by
  simp only [lowerPlan, bind_ok, ensure_ok, pure_ok] at h
  obtain ⟨_, hpol, sh, hrec, core, hcore, rfl⟩ := h
  obtain ⟨input, n, hroot, hproj, hbody, hdist, hkeys, htop⟩ := recognize_inv hrec
  -- facts established by lowerCore
  simp only [lowerCore, bind_ok, ensure_ok, beq_iff_eq, decide_eq_true_eq] at hcore
  obtain ⟨_, hfields, _, hnd, _, hkd, snm, hsnm, seedConds', hseedc, hcore⟩ := hcore
  have hsu := findUnique_filter hsnm
  obtain ⟨fsSeed, hfsSeed, eSeed⟩ := lowerPreds_correct (α := α) hseedc
  have hb := eval_body (graphOf m db) hbody hfsSeed
  -- the GraphReturn/GraphDistinct/GraphProject spine
  have spine : ∀ (rowsG : List (BRow α)) (ws : List (W α)) (rowOf : W α → BRow α)
      (ctx : Ctx) (items' : List Sql.Item) (top' : List Sql.Expr) (src : Sql.Rel)
      (fsTop : List (BRow α → Option Bool)),
      sh.items.mapM (lowerItem ctx) = .ok items' →
      (∀ w, Agrees ctx (rowOf w) (wEnv w)) →
      (∀ r env, Agrees ctx r env → (top'.all fun c => Sql.holds env c) = allOk fsTop r) →
      sh.topConds.mapM denotePred = some fsTop →
      eval (graphOf m db) (peel n).2 emptyRow = some ((ws.filter fun w => allOk fsSeed (seedRow sh.body.seed snm w.1)).map rowOf) →
      Sql.evalRel db src = ws.map wEnv →
      (∀ w, (seedConds'.all fun c => Sql.holds (wEnv w) c) = allOk fsSeed (seedRow sh.body.seed snm w.1)) →
      run (graphOf m db) p = some ((Sql.results db (wrapReturn ⟨sh.distinct, items', src, whereOf (seedConds' ++ top')⟩)).map
        (·.map fun c => (c.1, ofCell c.2))) := by
    intro rowsG ws rowOf ctx items' top' src fsTop hitems hag etop hfsTop hcoreEval hsrc eseedw
    obtain ⟨fs, hfs, hfsn, hn', eproj⟩ := lowerItems_correct (α := α) hitems
    have ndi : (items'.map (·.name)).Nodup := by rw [hn', ← hfields]; exact hnd
    -- the SQL side: drop the redundant projection, then read the core select
    have hdrop : dropProjection (wrapReturn ⟨sh.distinct, items', src, whereOf (seedConds' ++ top')⟩) =
        ⟨sh.distinct, items', src, whereOf (seedConds' ++ top')⟩ := by
      simp [dropProjection, wrapReturn, identityOver, ndi]
    rw [← dropProjection_results, hdrop]
    -- the graph side
    have hn := eval_peel (graphOf m db) n emptyRow fsTop (htop ▸ hfsTop)
    rw [hcoreEval] at hn
    simp only [run, hpol, if_true, hroot]
    rw [eval_splitDistinct, hproj]
    have hp : eval (graphOf m db) (.graphProject .replaceScope sh.items .propagateError n) emptyRow =
        some ((((ws.filter fun w => allOk fsSeed (seedRow sh.body.seed snm w.1)).map rowOf).filter
          (allOk fsTop)).map (projectRow fs)) := by
      simp [eval, hfs, hn]
    have common : ((ws.filter fun w => allOk fsSeed (seedRow sh.body.seed snm w.1)).map rowOf).filter (allOk fsTop) =
        (ws.filter fun w => (whereOf (seedConds' ++ top')).all (Sql.holds (wEnv w))).map rowOf := by
      rw [List.filter_map, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro w _
      rw [whereOf_all, List.all_append, eseedw w, etop _ _ (hag w)]
      simp [Function.comp_def, Bool.and_comm]
    have row : ∀ w, (sh.fields.map fun f => (f, projectRow fs (rowOf w) f)) =
        (Sql.project items' (wEnv w)).map (fun c => (c.1, ofCell c.2)) := by
      intro w
      rw [hfields, ← hfsn, project_fields fs (hfsn ▸ hfields ▸ hnd), eproj _ _ (hag w)]
    rw [hp, common]
    simp only [Sql.results, Sql.finish, hsrc, List.filter_map, List.map_map]
    cases hd : sh.distinct
    · simp only [← hdist, hd, Bool.false_eq_true, if_false, Option.map_some', Option.some.injEq,
        List.map_map]
      apply List.map_congr_left
      intro w _
      exact row w
    · simp only [← hdist, hd, if_true, Option.map_some', Option.some.injEq]
      have hk : (splitDistinct input).2.1 = sh.fields := by
        rw [← hkeys]; simpa [hd] using hkd
      rw [hk]
      have tuples : ∀ a b : BRow α, (sh.fields.map fun f => (f, a f)).map (·.2) =
          (sh.fields.map fun f => (f, b f)).map (·.2) →
          (sh.fields.map fun f => (f, a f)) = (sh.fields.map fun f => (f, b f)) := by
        intro a b hab
        simp only [List.map_map, Function.comp_def] at hab
        apply List.map_congr_left
        intro f hf
        rw [List.map_inj_left.mp hab f hf]
      rw [uniqueBy_map (fun x => sh.fields.map x) (fun x => sh.fields.map fun f => (f, x f))
        (fun l => l.map (·.2)) (fun x => by simp [Function.comp_def]) tuples]
      rw [uniqueBy_id_map (fun (l : List (String × Option α)) => l.map fun c => (c.1, ofCell c.2))
        mapCells_inj]
      congr 1
      simp only [List.map_map]
      apply List.map_congr_left
      intro w _
      exact row w
  cases hh : sh.body.hop with
  | none =>
    rw [hh] at hcore
    simp only [bind_ok, pure_ok] at hcore
    obtain ⟨items', hitems, top', htop', rfl⟩ := hcore
    have hbn := hb; rw [hh] at hbn
    obtain ⟨fsTop, hfsTop, etop⟩ := lowerPreds_correct (α := α) htop'
    refine spine [] ((db snm.table).map fun s => (s, none)) (fun w => seedRow sh.body.seed snm w.1)
      [(sh.body.seed, ("seed", snm))] items' top' (.table snm.table "seed") fsTop hitems
      (fun w => agrees_seed _ _ w) etop hfsTop ?_ ?_ (fun w => eSeed _ _ (agrees_seed _ _ w))
    · rw [hbn]
      simp only [bodyRows, seeds_graphOf m db _ _ snm hsu, List.filter_map, List.map_map]
      rfl
    · simp only [Sql.evalRel, List.map_map]; rfl
  | some h =>
    rw [hh] at hcore
    simp only [bind_ok, pure_ok, ensure_ok] at hcore
    obtain ⟨_, hsup, em, hem, tnm, htnm, _, hck1, _, hck2, hopConds', hhopc, items', hitems, top', htop',
      rfl⟩ := hcore
    have hbh := hb; rw [hh] at hbh
    obtain ⟨fsHop, hfsHop, eHop⟩ := lowerPreds_correct (α := α) hhopc
    obtain ⟨hts, hsrc, hev⟩ := hbh fsHop hfsHop hsup
    obtain ⟨fsTop, hfsTop, etop⟩ := lowerPreds_correct (α := α) htop'
    have hagree := agrees_hop (α := α) sh.body.seed h.spec.target snm tnm hts
    have okEq : (fun w : W α => hopConds'.all (Sql.holds (wEnv w))) =
        (fun w => allOk fsHop (wRow sh.body.seed h.spec.target snm tnm w)) :=
      funext fun w => eHop _ _ (hagree w)
    refine spine [] ((db snm.table).flatMap (hopW db snm em tnm h.optional
        (fun w => allOk fsHop (wRow sh.body.seed h.spec.target snm tnm w))))
      (wRow sh.body.seed h.spec.target snm tnm)
      [(sh.body.seed, ("seed", snm)), (h.spec.target, ("target", tnm))] items' top' _ fsTop hitems
      hagree etop hfsTop ?_ ?_ (fun w => eSeed _ _ (agrees_seed _ _ w))
    · rw [hev, bodyRows_hop m db sh.body h fsSeed fsHop snm em tnm hsu (findUnique_filter hem)
        (findUnique_filter htnm) hsrc]
    · rw [evalRel_hop db snm em tnm _ hopConds' (checkKeys_length hck1) (checkKeys_length hck2), okEq]
      rw [List.map_flatMap]
      cases h.optional <;> rfl

end CypherLean
