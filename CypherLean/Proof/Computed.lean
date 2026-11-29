import CypherLean.Proof.Expand

/-!
# Hops over computed relationships
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

mutual
/-- A computed-relationship expression read from SQL columns means the same
as over the endpoint rows, when the columns it reads agree. -/
theorem lowerP_eval (db : Tables α) (T : Stack α) (src tgt : String → Sql.Expr) (srow trow : Row α) :
    ∀ (p : PExpr), (∀ c ∈ p.reads .source, evalExpr db T [] (src c) = srow c) →
      (∀ c ∈ p.reads .target, evalExpr db T [] (tgt c) = trow c) →
      evalExpr db T [] (lowerP src tgt p) = evalP srow trow p
  | .col .source c, hs, _ => by simpa [lowerP, evalP] using hs c (by simp [PExpr.reads])
  | .col .target c, _, ht => by simpa [lowerP, evalP] using ht c (by simp [PExpr.reads])
  | .lit l, _, _ => by simp [lowerP, evalP, evalExpr]
  | .cmp op a b, hs, ht => by
    simp only [PExpr.reads, List.mem_append] at hs ht
    simp only [lowerP, evalP, evalExpr]
    rw [lowerP_eval db T src tgt srow trow a (fun c h => hs c (.inl h)) (fun c h => ht c (.inl h)),
      lowerP_eval db T src tgt srow trow b (fun c h => hs c (.inr h)) (fun c h => ht c (.inr h))]
  | .arith op a b, hs, ht => by
    simp only [PExpr.reads, List.mem_append] at hs ht
    simp only [lowerP, evalP, evalExpr]
    rw [lowerP_eval db T src tgt srow trow a (fun c h => hs c (.inl h)) (fun c h => ht c (.inl h)),
      lowerP_eval db T src tgt srow trow b (fun c h => hs c (.inr h)) (fun c h => ht c (.inr h))]
  | .and a b, hs, ht => by
    simp only [PExpr.reads, List.mem_append] at hs ht
    simp only [lowerP, evalP, evalExpr]
    rw [lowerP_eval db T src tgt srow trow a (fun c h => hs c (.inl h)) (fun c h => ht c (.inl h)),
      lowerP_eval db T src tgt srow trow b (fun c h => hs c (.inr h)) (fun c h => ht c (.inr h))]
  | .or a b, hs, ht => by
    simp only [PExpr.reads, List.mem_append] at hs ht
    simp only [lowerP, evalP, evalExpr]
    rw [lowerP_eval db T src tgt srow trow a (fun c h => hs c (.inl h)) (fun c h => ht c (.inl h)),
      lowerP_eval db T src tgt srow trow b (fun c h => hs c (.inr h)) (fun c h => ht c (.inr h))]
  | .abs a, hs, ht => by
    simp only [PExpr.reads] at hs ht
    simp only [lowerP, evalP, evalExpr]
    rw [lowerP_eval db T src tgt srow trow a hs ht]
  | .not a, hs, ht => by
    simp only [PExpr.reads] at hs ht
    simp only [lowerP, evalP, evalExpr]
    rw [lowerP_eval db T src tgt srow trow a hs ht]
  | .fn name args, hs, ht => by
    simp only [PExpr.reads] at hs ht
    simp only [lowerP, evalP, evalExpr]
    rw [lowerPList_eval db T src tgt srow trow args hs ht]

theorem lowerPList_eval (db : Tables α) (T : Stack α) (src tgt : String → Sql.Expr) (srow trow : Row α) :
    ∀ args : List PExpr,
      (∀ c ∈ PExpr.readsList .source args, evalExpr db T [] (src c) = srow c) →
      (∀ c ∈ PExpr.readsList .target args, evalExpr db T [] (tgt c) = trow c) →
      evalValues db T [] (lowerPList src tgt args) = evalPList srow trow args
  | [], _, _ => rfl
  | a :: rest, hs, ht => by
    simp only [PExpr.readsList, List.mem_append] at hs ht
    simp only [lowerPList, evalPList, evalValues]
    rw [lowerP_eval db T src tgt srow trow a (fun c h => hs c (.inl h)) (fun c h => ht c (.inl h)),
      lowerPList_eval db T src tgt srow trow rest (fun c h => hs c (.inr h)) (fun c h => ht c (.inr h))]
end

theorem rankTargets_unranked {ce : ComputedEdge} (h1 : ce.orderBy = []) (h2 : ce.limit = none) (s : Row α)
    (ts : List (Row α)) : rankTargets ce s ts = ts.filter fun t => isTrue (evalP s t ce.predicate) := by
  simp [rankTargets, h1, h2]

theorem computedEdges_eq {m : Mapping} {db : Tables α} (hlab : (m.nodes.map (·.label)).Nodup) {ce : ComputedEdge}
    {ns nt : NodeMapping} (hns : ns ∈ m.nodes) (hls : ns.label = ce.sourceLabel) (hnt : nt ∈ m.nodes)
    (hlt : nt.label = ce.targetLabel) :
    computedEdges m db ce = (db ns.table).flatMap fun s =>
      (rankTargets ce s (db nt.table)).map (computedEdgeOf ce ns nt s) := by
  have f1 := label_filter hlab hns
  have f2 := label_filter hlab hnt
  rw [hls] at f1; rw [hlt] at f2
  simp only [computedEdges, f1, f2, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The relationship a computed hop takes to far row `fr` from near row `nr`. -/
def cEdge (inb : Bool) (ce : ComputedEdge) (snm tnm : NodeMapping) (nr fr : Row α) : GEdge α :=
  if inb then computedEdgeOf ce tnm snm fr nr else computedEdgeOf ce snm tnm nr fr

def cSrc (inb : Bool) (nr fr : Row α) : Row α := if inb then fr else nr
def cTgt (inb : Bool) (nr fr : Row α) : Row α := if inb then nr else fr

theorem ends_cEdge {dir : Direction} (hd : dir = .out ∨ dir = .inbound) (ce : ComputedEdge) (snm tnm : NodeMapping)
    (nr fr : Row α) (hsl : snm.label = (nearFarLabels dir (.computed ce)).1)
    (htl : tnm.label = (nearFarLabels dir (.computed ce)).2) :
    ends dir (cEdge (decide (dir = .inbound)) ce snm tnm nr fr) =
      ((snm.label, snm.key.map nr), (tnm.label, tnm.key.map fr)) := by
  rcases hd with rfl | rfl <;> simp_all [cEdge, ends, computedEdgeOf, nearFarLabels, RelMapping.ends]

theorem flatMap_ite_filter' (l : List β) (p : β → Bool) (f : β → List γ) :
    (l.flatMap fun x => if p x then f x else []) = (l.filter p).flatMap f := (flatMap_filter' l p f).symm

/-- A computed hop from the node of row `nr` traverses one relationship per
far row satisfying the predicate, in table order. -/
theorem computed_near {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
    {s : ExpandSpec} {g : BRow α} {ce : ComputedEdge} {snm tnm : NodeMapping} {nr : Row α}
    (hd : s.dir = .out ∨ s.dir = .inbound) (h1 : ce.orderBy = []) (h2 : ce.limit = none)
    (hok : okRel m s snm.label (.computed ce) = true)
    (hsnm : snm ∈ m.nodes) (hnr : nr ∈ db snm.table) (htnm : tnm ∈ m.nodes)
    (htl : tnm.label = (nearFarLabels s.dir (.computed ce)).2) :
    (relEdges m db (.computed ce)).flatMap (hopStep (graphOf m db) s g (nodeOf snm nr)) =
      ((db tnm.table).filter fun fr =>
          isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr) (cTgt (decide (s.dir = .inbound)) nr fr) ce.predicate)).flatMap
        fun fr => hopStep (graphOf m db) s g (nodeOf snm nr) (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) := by
  obtain ⟨hk1, hk2, _⟩ := okRel_parts hok
  have hnn : ∀ x ∈ snm.key.map nr, x.isSome := by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hv.1 snm hsnm).1 nr hnr c hc
  have huniq : (db snm.table).filter (fun t => keyEq (snm.key.map nr) (snm.key.map t)) = [nr] :=
    filter_key_unique (key := fun r => snm.key.map r) (hv.1 snm hsnm).2 hnr hnn
  -- a relationship whose near end is another row contributes nothing
  have hother : ∀ (e : GEdge α), (ends s.dir e).1.2 = snm.key.map nr → False → True := fun _ _ _ => trivial
  clear hother
  have hstep_nil : ∀ e : GEdge α, e.type = ce.relationship → (ends s.dir e).1.1 = snm.label →
      keyEq (snm.key.map nr) (ends s.dir e).1.2 = false → hopStep (graphOf m db) s g (nodeOf snm nr) e = [] := by
    intro e ht hl hk
    rw [hopStep_eq (by rw [ht]; exact hk1) hl]
    simp [nodeOf, hk]
  rcases hd with hd | hd
  · -- outgoing: the near end is the source
    have hsl : snm.label = ce.sourceLabel := by simpa [nearFarLabels, RelMapping.ends, hd] using hk2.symm
    have htl' : tnm.label = ce.targetLabel := by simpa [nearFarLabels, RelMapping.ends, hd] using htl
    simp only [relEdges, computedEdges_eq hlab hsnm hsl htnm htl', rankTargets_unranked h1 h2, List.flatMap_assoc,
      List.flatMap_map]
    rw [flatMap_filter_nil (p := fun r => keyEq (snm.key.map nr) (snm.key.map r)), huniq]
    · simp [cSrc, cTgt, cEdge, hd]
    · intro r _ hr
      apply List.flatMap_eq_nil_iff.mpr
      intro t _
      exact hstep_nil _ rfl (by simp [ends, hd, computedEdgeOf, hsl]) (by simpa [ends, hd, computedEdgeOf] using hr)
  · -- incoming: the near end is the target
    have hsl : snm.label = ce.targetLabel := by simpa [nearFarLabels, RelMapping.ends, hd] using hk2.symm
    have htl' : tnm.label = ce.sourceLabel := by simpa [nearFarLabels, RelMapping.ends, hd] using htl
    simp only [relEdges, computedEdges_eq hlab htnm htl' hsnm hsl, rankTargets_unranked h1 h2, List.flatMap_assoc,
      List.flatMap_map]
    simp only [cSrc, cTgt, cEdge, hd, decide_true, if_true]
    rw [← flatMap_ite_filter']
    apply flatMap_congr'
    intro fr _
    rw [flatMap_filter_nil (p := fun r => keyEq (snm.key.map nr) (snm.key.map r))]
    · rw [List.filter_filter]
      have : ((db snm.table).filter fun t => keyEq (snm.key.map nr) (snm.key.map t) &&
          isTrue (evalP fr t ce.predicate)) = if isTrue (evalP fr nr ce.predicate) then [nr] else [] := by
        rw [show (fun t => keyEq (snm.key.map nr) (snm.key.map t) && isTrue (evalP fr t ce.predicate)) =
            fun t => isTrue (evalP fr t ce.predicate) && keyEq (snm.key.map nr) (snm.key.map t) from
            funext fun t => Bool.and_comm _ _, ← List.filter_filter, huniq]
        by_cases hp : isTrue (evalP fr nr ce.predicate) <;> simp [List.filter_cons, hp]
      rw [this]
      split <;> simp
    · intro t _ hr
      exact hstep_nil _ rfl (by simp [ends, hd, computedEdgeOf, hsl]) (by simpa [ends, hd, computedEdgeOf] using hr)

/-! ## SQL values of a computed hop -/

section CompEval
variable {m : Mapping} {db : Tables α} {T : Stack α} {ce : ComputedEdge} {snm tnm : NodeMapping} {nr fr : Row α}
  (P : Prop) [Decidable P]

theorem cId_eval (sk tk : List Sql.Expr) (hs : sk.map (evalExpr db T []) = snm.key.map nr)
    (ht : tk.map (evalExpr db T []) = tnm.key.map fr) :
    (if P then tk ++ sk else sk ++ tk).map (evalExpr db T []) = (cEdge (decide P) ce snm tnm nr fr).id := by
  by_cases hp : P <;> simp [hp, cEdge, computedEdgeOf, hs, ht]

theorem holdsAll_isNotNull (es : List Sql.Expr) :
    holdsAll db T (es.map Sql.Expr.isNotNull) = es.all fun e => (evalExpr db T [] e).isSome := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [holdsAll, ih, evalExpr, isTrue_ofBool]

theorem holdsAll_isNotNull_of (es : List Sql.Expr) (vs : List (Option α)) (h : es.map (evalExpr db T []) = vs) :
    holdsAll db T (es.map Sql.Expr.isNotNull) = vs.all Option.isSome := by
  rw [holdsAll_isNotNull, ← h, List.all_map]; rfl

/-- The sides a computed relationship's expressions read, as the lowering arranges them. -/
theorem lowerP_sides (sc tc : String → Sql.Expr) (hn : ∀ c ∈ nodeCols snm, evalExpr db T [] (sc c) = nr c)
    (hf : ∀ c ∈ nodeCols tnm, evalExpr db T [] (tc c) = fr c)
    (hr : readsWithin ce .source (if P then tnm else snm) && readsWithin ce .target (if P then snm else tnm) = true)
    (p : PExpr) (hp : p ∈ ce.exprs) :
    evalExpr db T [] (lowerP (if P then (tc, sc) else (sc, tc)).1 (if P then (tc, sc) else (sc, tc)).2 p) =
      evalP (cSrc (decide P) nr fr) (cTgt (decide P) nr fr) p := by
  simp only [readsWithin, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hr
  apply lowerP_eval
  · intro c hc
    have := hr.1 p hp c hc
    by_cases hP : P <;> simp only [hP, if_true, if_false, cSrc, decide_true, decide_false] at this ⊢
    · exact hf c this
    · exact hn c this
  · intro c hc
    have := hr.2 p hp c hc
    by_cases hP : P <;> simp only [hP, if_true, if_false, cTgt, decide_true, decide_false] at this ⊢
    · exact hn c this
    · exact hf c this

end CompEval

theorem mem_exprs_pred (ce : ComputedEdge) : ce.predicate ∈ ce.exprs := by simp [ComputedEdge.exprs]

theorem mem_exprs_prop {ce : ComputedEdge} {p : String × PExpr} (h : p ∈ ce.properties) : p.2 ∈ ce.exprs := by
  simp only [ComputedEdge.exprs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
  exact .inr (.inl ⟨p, h, rfl⟩)

theorem lookupProp_nodup' {β : Type} {props : List (String × β)} (h : (props.map (·.1)).Nodup) (f : β → Option α)
    {q : String × β} (hq : q ∈ props) : lookupProp (props.map fun p => (p.1, f p.2)) q.1 = f q.2 := by
  induction props with
  | nil => simp at hq
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp [lookupProp]
    · have hne : p.1 ≠ q.1 := fun he => h.1 ⟨q, hq', he.symm⟩
      have := ih h.2 hq'
      simp only [lookupProp, List.map_cons, List.find?_cons] at this ⊢
      rw [show (p.1 == q.1) = false by simpa using hne]
      exact this

theorem flatMap_single_filter (l : List β) (c : β → Bool) (f : β → γ) :
    (l.flatMap fun x => if c x then [f x] else []) = (l.filter c).map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : c x <;> simp [List.filter_cons, h, ih]

theorem cEdge_from {m : Mapping} {db : Tables α} {s : ExpandSpec} {ce : ComputedEdge} {snm tnm : NodeMapping}
    {nr fr : Row α} (hd : s.dir = .out ∨ s.dir = .inbound) (h1 : ce.orderBy = []) (h2 : ce.limit = none)
    (hce : ce ∈ m.computed) (hsnm : snm ∈ m.nodes) (htnm : tnm ∈ m.nodes)
    (hsl : snm.label = (nearFarLabels s.dir (.computed ce)).1) (htl : tnm.label = (nearFarLabels s.dir (.computed ce)).2)
    (hnr : nr ∈ db snm.table) (hfr : fr ∈ db tnm.table)
    (hp : isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr) (cTgt (decide (s.dir = .inbound)) nr fr) ce.predicate) = true) :
    EdgeFrom m db (.computed ce) (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) := by
  rcases hd with hd | hd
  · simp only [hd, nearFarLabels, RelMapping.ends] at hsl htl
    simp only [cEdge, cSrc, cTgt, hd, reduceCtorEq, decide_false, Bool.false_eq_true, if_false] at hp ⊢
    exact ⟨hce, snm, hsnm, hsl, tnm, htnm, htl, nr, hnr, fr,
      by rw [rankTargets_unranked h1 h2]; exact List.mem_filter.mpr ⟨hfr, hp⟩, rfl⟩
  · simp only [hd, nearFarLabels, RelMapping.ends] at hsl htl
    simp only [cEdge, cSrc, cTgt, hd, decide_true, if_true] at hp ⊢
    exact ⟨hce, tnm, htnm, htl, snm, hsnm, hsl, fr, hfr, nr,
      by rw [rankTargets_unranked h1 h2]; exact List.mem_filter.mpr ⟨hnr, hp⟩, rfl⟩

theorem cEdge_type (inb : Bool) (ce : ComputedEdge) (snm tnm : NodeMapping) (nr fr : Row α) :
    (cEdge inb ce snm tnm nr fr).type = ce.relationship := by
  cases inb <;> rfl

theorem cEdge_props (inb : Bool) (ce : ComputedEdge) (snm tnm : NodeMapping) (nr fr : Row α) :
    (cEdge inb ce snm tnm nr fr).props = ce.properties.map fun p => (p.1, evalP (cSrc inb nr fr) (cTgt inb nr fr) p.2) := by
  cases inb <;> rfl

theorem holdsAll_single (db : Tables α) (T : Stack α) (e : Sql.Expr) :
    holdsAll db T [e] = isTrue (evalExpr db T [] e) := by simp [holdsAll]

section CompRow
variable {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
  {s : ExpandSpec} {ce : ComputedEdge} {snm tnm : NodeMapping} {prior : List (RelMapping × List Sql.Expr)}
  {T : Stack α} {g : BRow α} {nr fr : Row α} {sc tc : String → Sql.Expr} {a b : String → Sql.Expr}
  {sk tk id : List Sql.Expr}

include hv hlab in
/-- The conditions of a computed hop for one far row. -/
theorem computed_cond (hd : s.dir = .out ∨ s.dir = .inbound) (h1 : ce.orderBy = []) (h2 : ce.limit = none)
    (hu : (relList m).filter (okRel m s snm.label) = [.computed ce])
    (hsnm : snm ∈ m.nodes) (htnm : tnm ∈ m.nodes) (htl : tnm.label = (nearFarLabels s.dir (.computed ce)).2)
    (hnr : nr ∈ db snm.table) (hfr : fr ∈ db tnm.table)
    (hn : ∀ c ∈ nodeCols snm, evalExpr db T [] (sc c) = nr c) (hf : ∀ c ∈ nodeCols tnm, evalExpr db T [] (tc c) = fr c)
    (hab : (a, b) = if s.dir = .inbound then (tc, sc) else (sc, tc))
    (hr : readsWithin ce .source (if s.dir = .inbound then tnm else snm) &&
      readsWithin ce .target (if s.dir = .inbound then snm else tnm) = true)
    (hsk : sk.map (evalExpr db T []) = snm.key.map nr) (htk : tk.map (evalExpr db T []) = tnm.key.map fr)
    (hid : id = if s.dir = .inbound then tk ++ sk else sk ++ tk)
    (hhist : Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db T []) = h.id) (historyOf g s.history) prior) :
    holdsAll db T ((id.map Sql.Expr.isNotNull ++ [lowerP a b ce.predicate]) ++ distinctFrom (.computed ce) id prior) =
      (isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr) (cTgt (decide (s.dir = .inbound)) nr fr) ce.predicate) &&
        !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr)) := by
  have hce : ce ∈ m.computed := by
    have := (okRel_of_filter hu).1
    simpa [relList] using this
  have hsl : snm.label = (nearFarLabels s.dir (.computed ce)).1 := (okRel_parts (okRel_of_filter hu).2).2.1.symm
  have hidv : id.map (evalExpr db T []) = (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr).id := by
    rw [hid]; exact cId_eval _ sk tk hsk htk
  have hidnn : (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr).id.all Option.isSome = true := by
    rw [List.all_eq_true]; intro x hx
    rcases hd with hd | hd <;> simp only [cEdge, hd, computedEdgeOf, reduceCtorEq, decide_false, decide_true,
      Bool.false_eq_true, if_false, if_true, List.mem_append, List.mem_map] at hx <;>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    all_goals first
      | exact (hv.1 snm hsnm).1 nr hnr c hc
      | exact (hv.1 tnm htnm).1 fr hfr c hc
  have hpred : evalExpr db T [] (lowerP a b ce.predicate) =
      evalP (cSrc (decide (s.dir = .inbound)) nr fr) (cTgt (decide (s.dir = .inbound)) nr fr) ce.predicate := by
    have := lowerP_sides (s.dir = .inbound) sc tc hn hf hr ce.predicate (mem_exprs_pred ce)
    rw [← hab] at this; exact this
  rw [holdsAll_append, holdsAll_append, holdsAll_isNotNull_of id _ hidv, hidnn, holdsAll_single, hpred, Bool.true_and]
  by_cases hp : isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr) (cTgt (decide (s.dir = .inbound)) nr fr)
      ce.predicate) = true
  · rw [hp, Bool.true_and, Bool.true_and,
      holdsAll_distinctFrom hv hlab hu (cEdge_from hd h1 h2 hce hsnm htnm hsl htl hnr hfr hp) hidv hhist]
  · simp only [Bool.not_eq_true] at hp; simp [hp]

/-- The relationship variable's properties, read under the CASE guard. -/
theorem computed_props (hprops : (ce.properties.map (·.1)).Nodup)
    (hn : ∀ c ∈ nodeCols snm, evalExpr db T [] (sc c) = nr c) (hf : ∀ c ∈ nodeCols tnm, evalExpr db T [] (tc c) = fr c)
    (hab : (a, b) = if s.dir = .inbound then (tc, sc) else (sc, tc))
    (hr : readsWithin ce .source (if s.dir = .inbound then tnm else snm) &&
      readsWithin ce .target (if s.dir = .inbound then snm else tnm) = true)
    (hidnn : ∀ x ∈ id, (evalExpr db T [] x).isSome) :
    ∀ q ∈ ce.properties.map (fun p => (p.1, Sql.Expr.caseWhen [(conjE (id.map Sql.Expr.isNotNull), lowerP a b p.2)]
        (.lit .null))),
      evalExpr db T [] q.2 = lookupProp (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr).props q.1 := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  have hguard : isTrue (evalExpr db T [] (conjE (id.map Sql.Expr.isNotNull))) = true := by
    rw [← holdsAll_conjE, holdsAll_isNotNull]
    exact List.all_eq_true.mpr fun x hx => hidnn x hx
  have hval := lowerP_sides (s.dir = .inbound) sc tc hn hf hr p.2 (mem_exprs_prop hp)
  rw [← hab] at hval
  simp only [evalExpr, evalArms, caseCell, hguard, if_true]
  rw [hval, cEdge_props]
  exact (lookupProp_nodup' hprops (fun x => evalP _ _ x) hp).symm

end CompRow

theorem holdsAll_notNull_false {db : Tables α} {T : Stack α} {sk tk id : List Sql.Expr} (P : Prop) [Decidable P]
    (hid : id = if P then tk ++ sk else sk ++ tk) (hs : ∃ x ∈ sk, evalExpr db T [] x = none) (rest : List Sql.Expr) :
    holdsAll db T (id.map Sql.Expr.isNotNull ++ rest) = false := by
  rw [holdsAll_append, holdsAll_isNotNull]
  obtain ⟨x, hx, hn⟩ := hs
  have : x ∈ id := by rw [hid]; split <;> simp [hx]
  have : (id.all fun e => (evalExpr db T [] e).isSome) = false := by
    rw [List.all_eq_false]; exact ⟨x, this, by simp [hn]⟩
  rw [this]; rfl

theorem holdsAll_notNull_false' {db : Tables α} {T : Stack α} {id : List Sql.Expr}
    (hs : ∃ x ∈ id, evalExpr db T [] x = none) (rest : List Sql.Expr) :
    holdsAll db T (id.map Sql.Expr.isNotNull ++ rest) = false := by
  rw [holdsAll_append, holdsAll_isNotNull]
  obtain ⟨x, hx, hn⟩ := hs
  have : (id.all fun e => (evalExpr db T [] e).isSome) = false := by
    rw [List.all_eq_false]; exact ⟨x, hx, by simp [hn]⟩
  rw [this]; rfl

theorem nodeKey_none {db : Tables α} {S : Stack α} {lv : Level α} {sl sp : Nat} {nm : NodeMapping} {pre : String}
    (hsc : (sl != S.length || decide (sp < lv.length)) = true) (ext : Level α)
    (hc : ∀ c ∈ nodeCols nm, lookupCol (S ++ [lv]) sl sp (pre ++ c) = none) (hk : nm.key ≠ []) :
    ∃ x ∈ nodeKey sl sp nm pre, evalExpr db (S ++ [lv ++ ext]) [] x = none := by
  obtain ⟨c, hcm⟩ := List.exists_mem_of_ne_nil _ hk
  refine ⟨.col sl sp (pre ++ c), List.mem_map.mpr ⟨c, hcm, rfl⟩, ?_⟩
  simp only [evalExpr]
  rw [lookupCol_grow S lv ext lv.length (Nat.le_refl _) sl sp _ hsc]
  exact hc c (mem_nodeCols_key hcm)

section CompFresh
variable {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
  {s : ExpandSpec} {ce : ComputedEdge} {snm tnm : NodeMapping} {sl sp : Nat} {spre : String} {F : Frag}
  {prior : List (RelMapping × List Sql.Expr)} {S : Stack α} {lv : Level α} {g : BRow α}
  {a b : String → Sql.Expr} {id : List Sql.Expr}

include hv hlab in
theorem row_computed_fresh (hd : s.dir = .out ∨ s.dir = .inbound) (h1 : ce.orderBy = []) (h2 : ce.limit = none)
    (hu : (relList m).filter (okRel m s snm.label) = [.computed ce])
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre))
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hkey : snm.key ≠ []) (hprops : (ce.properties.map (·.1)).Nodup) (hfresh : s.targetMode ≠ .existing)
    (htnm : m.nodes.filter (fun nm => nm.label == (nearFarLabels s.dir (.computed ce)).2) = [tnm])
    (hr : readsWithin ce .source (if s.dir = .inbound then tnm else snm) &&
      readsWithin ce .target (if s.dir = .inbound then snm else tnm) = true)
    (hab : (a, b) = if s.dir = .inbound then
      ((fun c => Sql.Expr.col S.length lv.length ("" ++ c)), (fun c => Sql.Expr.col sl sp (spre ++ c)))
      else ((fun c => Sql.Expr.col sl sp (spre ++ c)), (fun c => Sql.Expr.col S.length lv.length ("" ++ c))))
    (hid : id = if s.dir = .inbound then nodeKey S.length lv.length tnm "" ++ nodeKey sl sp snm spre
      else nodeKey sl sp snm spre ++ nodeKey S.length lv.length tnm "")
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db ((s.target, .node S.length lv.length tnm "") :: bindHop s F.ctx prior (.computed ce)
          (ce.properties.map fun p => (p.1, Sql.Expr.caseWhen [(conjE (id.map Sql.Expr.isNotNull), lowerP a b p.2)]
            (.lit .null))) id) g' (S ++ [lv']) ∧
        Closed ((s.target, .node S.length lv.length tnm "") :: bindHop s F.ctx prior (.computed ce)
          (ce.properties.map fun p => (p.1, Sql.Expr.caseWhen [(conjE (id.map Sql.Expr.isNotNull), lowerP a b p.2)]
            (.lit .null))) id) g')
      (expandRow (graphOf m db) s g)
      ((evalFroms db S [.item (.table tnm.table)] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) ((id.map Sql.Expr.isNotNull ++ [lowerP a b ce.predicate]) ++
          distinctFrom (.computed ce) id prior ++ labelConds tnm S.length lv.length "" s.targetLabels)) := by
  have hevF : evalFroms db S [.item (.table tnm.table)] [lv] = (db tnm.table).map fun fr => lv ++ [fr] := by
    simp [evalFroms, evalItem]
  have htm : tnm ∈ m.nodes := by
    have : tnm ∈ m.nodes.filter (fun nm => nm.label == (nearFarLabels s.dir (.computed ce)).2) := by rw [htnm]; simp
    exact (List.mem_filter.mp this).1
  have htl : tnm.label = (nearFarLabels s.dir (.computed ce)).2 := by
    have : tnm ∈ m.nodes.filter (fun nm => nm.label == (nearFarLabels s.dir (.computed ce)).2) := by rw [htnm]; simp
    simpa using (List.mem_filter.mp this).2
  have hok := okRel_of_filter hu
  obtain ⟨hk1, hk2, hk3⟩ := okRel_parts hok.2
  rw [hevF, List.filter_map]
  rcases hag s.source _ hsrc with ⟨hsnm, nr, hnr, hgs, hcols⟩ | ⟨hnull, hcols⟩
  rotate_left
  · rw [expandRow_null hnull]
    have : (db tnm.table).filter ((fun lv' => holdsAll db (S ++ [lv']) ((id.map Sql.Expr.isNotNull ++
        [lowerP a b ce.predicate]) ++ distinctFrom (.computed ce) id prior ++ labelConds tnm S.length lv.length "" s.targetLabels)) ∘ fun fr => lv ++ [fr]) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro fr _
      simp only [Function.comp, List.append_assoc]
      rw [holdsAll_notNull_false (s.dir = .inbound) hid (nodeKey_none hsc [fr] hcols hkey)]
      simp
    rw [this]; exact .nil
  -- per far row
  have hsk : ∀ fr : Row α, (nodeKey sl sp snm spre).map (evalExpr db (S ++ [lv ++ [fr]]) []) = snm.key.map nr :=
    fun fr => nodeKey_eval hsc [fr] nr hcols
  have htk : ∀ fr : Row α, (nodeKey S.length lv.length tnm "").map (evalExpr db (S ++ [lv ++ [fr]]) []) =
      tnm.key.map fr := fun fr => by simpa using nodeKey_at db S lv [fr] 0 fr rfl tnm
  have hn : ∀ fr : Row α, ∀ c ∈ nodeCols snm,
      evalExpr db (S ++ [lv ++ [fr]]) [] ((fun c => Sql.Expr.col sl sp (spre ++ c)) c) = nr c := by
    intro fr c hc
    simp only [evalExpr]
    rw [lookupCol_grow S lv [fr] lv.length (Nat.le_refl _) sl sp _ hsc]
    exact hcols c hc
  have hf : ∀ fr : Row α, ∀ c ∈ nodeCols tnm,
      evalExpr db (S ++ [lv ++ [fr]]) [] ((fun c => Sql.Expr.col S.length lv.length ("" ++ c)) c) = fr c := by
    intro fr c _
    simpa using lookupCol_at S lv [fr] 0 fr rfl c
  have hagT : ∀ fr, Agrees m db F.ctx g (S ++ [lv ++ [fr]]) := fun fr =>
    Agrees.grow S lv [fr] lv.length (Nat.le_refl _) hFsc hag
  have hab' : ∀ fr : Row α, (a, b) = if s.dir = .inbound then
      ((fun c => Sql.Expr.col S.length lv.length ("" ++ c)), (fun c => Sql.Expr.col sl sp (spre ++ c)))
      else ((fun c => Sql.Expr.col sl sp (spre ++ c)), (fun c => Sql.Expr.col S.length lv.length ("" ++ c))) :=
    fun _ => hab
  have hidsplit : id = if s.dir = .inbound then nodeKey S.length lv.length tnm "" ++ nodeKey sl sp snm spre
      else nodeKey sl sp snm spre ++ nodeKey S.length lv.length tnm "" := hid
  have hcond : ∀ fr ∈ db tnm.table, holdsAll db (S ++ [lv ++ [fr]])
      ((id.map Sql.Expr.isNotNull ++ [lowerP a b ce.predicate]) ++ distinctFrom (.computed ce) id prior ++ labelConds tnm S.length lv.length "" s.targetLabels) =
      ((isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr) (cTgt (decide (s.dir = .inbound)) nr fr) ce.predicate) &&
        !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr)) &&
        nodeLabelMatch s.targetLabels (nodeOf tnm fr)) := by
    intro fr hfr
    rw [holdsAll_append db _ _ (labelConds tnm S.length lv.length "" s.targetLabels), computed_cond hv hlab hd h1 h2 hu hsnm htm htl hnr hfr (hn fr) (hf fr) hab hr (hsk fr) (htk fr) hidsplit
      (hist_agrees (hagT fr) hcl hprior)]
    rw [holdsAll_labelConds (row := fr) (ls := s.targetLabels) (fun c hc => hf fr c hc)
      (nodeCanMatch_of_filter htnm hk3)]
  -- the graph side
  rw [expandRow_node hgs, hop_reduce (n := nodeOf snm nr) hu (by intro h; exact absurd h hfresh),
    computed_near hv hlab hd h1 h2 hok.2 hsnm hnr htm htl]
  have hnn : ∀ x ∈ snm.key.map nr, x.isSome := by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hv.1 snm hsnm).1 nr hnr c hc
  have hstep : ∀ fr ∈ (db tnm.table).filter (fun fr => isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr)
      (cTgt (decide (s.dir = .inbound)) nr fr) ce.predicate)),
      hopStep (graphOf m db) s g (nodeOf snm nr) (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) =
        if !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) &&
          nodeLabelMatch s.targetLabels (nodeOf tnm fr) then
          [setB (hopRow s g (historyOf g s.history) (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr)) s.target
            (.node (nodeOf tnm fr))] else [] := by
    intro fr hfr
    have hfr' := (List.mem_filter.mp hfr).1
    have hends := ends_cEdge hd ce snm tnm nr fr hk2.symm htl
    rw [hopStep_eq (by rw [cEdge_type]; exact hk1) (by rw [hends]; rfl), hends]
    simp only [nodeOf, (keyEq_iff _ _).mpr ⟨rfl, hnn⟩, Bool.true_and, if_neg hfresh]
    rw [← htl] at htnm
    rw [hop_targets htnm (tnm.key.map fr)]
    have hnnf : ∀ x ∈ tnm.key.map fr, x.isSome := by
      intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hv.1 tnm htm).1 fr hfr' c hc
    rw [← List.filter_filter, filter_key_unique (key := fun r => tnm.key.map r) (hv.1 tnm htm).2 hfr' hnnf]
    by_cases ha : nodeLabelMatch s.targetLabels (nodeOf tnm fr) <;>
      by_cases hb : (historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) <;>
      (simp only [nodeOf] at ha; simp [nodeOf, ha, hb])
  rw [flatMap_congr' hstep, flatMap_single_filter, List.filter_filter]
  have hfil : ((db tnm.table).filter ((fun lv' => holdsAll db (S ++ [lv']) ((id.map Sql.Expr.isNotNull ++
      [lowerP a b ce.predicate]) ++ distinctFrom (.computed ce) id prior ++ labelConds tnm S.length lv.length "" s.targetLabels)) ∘ fun fr => lv ++ [fr])) =
      (db tnm.table).filter (fun fr => !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr)
        && nodeLabelMatch s.targetLabels (nodeOf tnm fr) && isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr) (cTgt (decide (s.dir = .inbound)) nr fr)
          ce.predicate)) := by
    apply List.filter_congr
    intro fr hfr
    simp only [Function.comp]
    rw [hcond fr hfr]
    simp only [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  rw [hfil]
  apply Forall2.map_same
  intro fr hfr
  obtain ⟨hfr', hq⟩ := List.mem_filter.mp hfr
  simp only [Bool.and_eq_true] at hq
  have hidv : id.map (evalExpr db (S ++ [lv ++ [fr]]) []) = (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr).id := by
    rw [hidsplit]; exact cId_eval _ _ _ (hsk fr) (htk fr)
  have hfrom := cEdge_from hd h1 h2 (by simpa [relList] using hok.1) hsnm htm hk2.symm htl hnr hfr' hq.2
  obtain ⟨hA, hCl⟩ := bindHop_agrees (hagT fr) hcl hprior hfrom
    (computed_props hprops (hn fr) (hf fr) hab hr (fun x hx => by
      have := edgeFrom_id_some hv hfrom
      rw [← hidv] at this
      exact this _ (List.mem_map_of_mem hx)))
    hidv
  refine ⟨hA.cons s.target (.inl ⟨htm, fr, hfr', rfl, fun c _ => ?_⟩), hCl.setB _ _ _⟩
  simpa using lookupCol_at S lv [fr] 0 fr rfl c

end CompFresh

theorem keyEq_comm (a b : List (Option α)) : keyEq a b = keyEq b a := by
  cases h1 : keyEq a b <;> cases h2 : keyEq b a
  · rfl
  · obtain ⟨rfl, hs⟩ := (keyEq_iff _ _).mp h2
    rw [(keyEq_iff _ _).mpr ⟨rfl, hs⟩] at h1; cases h1
  · obtain ⟨rfl, hs⟩ := (keyEq_iff _ _).mp h1
    rw [(keyEq_iff _ _).mpr ⟨rfl, hs⟩] at h2; cases h2
  · rfl

theorem hopStep_existing_null {G : PGraph α} {s : ExpandSpec} {g : BRow α} {n : GNode α} (e : GEdge α)
    (hex : s.targetMode = .existing) (hnull : g s.target = .null) : hopStep G s g n e = [] := by
  unfold hopStep
  simp only [hex, if_true, hnull]
  split <;> rfl

section CompExisting
variable {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
  {s : ExpandSpec} {ce : ComputedEdge} {snm tnm : NodeMapping} {sl sp tl tp : Nat} {spre tpre : String} {F : Frag}
  {prior : List (RelMapping × List Sql.Expr)} {S : Stack α} {lv : Level α} {g : BRow α}
  {a b : String → Sql.Expr} {id : List Sql.Expr}

include hv hlab in
theorem row_computed_existing (hd : s.dir = .out ∨ s.dir = .inbound) (h1 : ce.orderBy = []) (h2 : ce.limit = none)
    (hu : (relList m).filter (okRel m s snm.label) = [.computed ce])
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre))
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (htgt : ctxSlot F.ctx s.target = some (.node tl tp tnm tpre))
    (hkey : snm.key ≠ []) (htk0 : tnm.key ≠ []) (hprops : (ce.properties.map (·.1)).Nodup)
    (hex : s.targetMode = .existing) (htl : tnm.label = (nearFarLabels s.dir (.computed ce)).2)
    (hr : readsWithin ce .source (if s.dir = .inbound then tnm else snm) &&
      readsWithin ce .target (if s.dir = .inbound then snm else tnm) = true)
    (hab : (a, b) = if s.dir = .inbound then
      ((fun c => Sql.Expr.col tl tp (tpre ++ c)), (fun c => Sql.Expr.col sl sp (spre ++ c)))
      else ((fun c => Sql.Expr.col sl sp (spre ++ c)), (fun c => Sql.Expr.col tl tp (tpre ++ c))))
    (hid : id = if s.dir = .inbound then nodeKey tl tp tnm tpre ++ nodeKey sl sp snm spre
      else nodeKey sl sp snm spre ++ nodeKey tl tp tnm tpre)
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db (bindHop s F.ctx prior (.computed ce)
          (ce.properties.map fun p => (p.1, Sql.Expr.caseWhen [(conjE (id.map Sql.Expr.isNotNull), lowerP a b p.2)]
            (.lit .null))) id) g' (S ++ [lv']) ∧
        Closed (bindHop s F.ctx prior (.computed ce)
          (ce.properties.map fun p => (p.1, Sql.Expr.caseWhen [(conjE (id.map Sql.Expr.isNotNull), lowerP a b p.2)]
            (.lit .null))) id) g')
      (expandRow (graphOf m db) s g)
      ((evalFroms db S [] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) ((id.map Sql.Expr.isNotNull ++ [lowerP a b ce.predicate]) ++
          distinctFrom (.computed ce) id prior ++ labelConds tnm tl tp tpre s.targetLabels)) := by
  simp only [evalFroms, List.filter_cons, List.filter_nil]
  have hok := okRel_of_filter hu
  obtain ⟨hk1, hk2, hk3⟩ := okRel_parts hok.2
  -- the source
  rcases hag s.source _ hsrc with ⟨hsnm, nr, hnr, hgs, hcols⟩ | ⟨hnull, hcols⟩
  rotate_left
  · rw [expandRow_null hnull]
    have := holdsAll_notNull_false (db := db) (T := S ++ [lv ++ []]) (s.dir = .inbound) hid
      (nodeKey_none hsc [] hcols hkey) ([lowerP a b ce.predicate] ++ distinctFrom (.computed ce) id prior ++ labelConds tnm tl tp tpre s.targetLabels)
    simp only [List.append_nil, List.append_assoc] at this
    simp only [List.append_assoc, this, Bool.false_eq_true, if_false]; exact .nil
  -- the target
  rcases hag s.target _ htgt with ⟨htm, trow, htrow, hgt, htcols⟩ | ⟨hgt, htcols⟩
  rotate_left
  · rw [expandRow_node hgs, List.flatMap_eq_nil_iff.mpr fun e _ => hopStep_existing_null e hex hgt]
    have := holdsAll_notNull_false' (db := db) (T := S ++ [lv ++ []]) (id := id)
      (by
        obtain ⟨c, hcm⟩ := List.exists_mem_of_ne_nil _ htk0
        refine ⟨.col tl tp (tpre ++ c), ?_, ?_⟩
        · have hm : Sql.Expr.col tl tp (tpre ++ c) ∈ nodeKey tl tp tnm tpre := List.mem_map.mpr ⟨c, hcm, rfl⟩
          rw [hid]; split
          · exact List.mem_append_left _ hm
          · exact List.mem_append_right _ hm
        · simpa [evalExpr] using htcols c (mem_nodeCols_key hcm))
      ([lowerP a b ce.predicate] ++ distinctFrom (.computed ce) id prior ++ labelConds tnm tl tp tpre s.targetLabels)
    simp only [List.append_nil, List.append_assoc] at this
    simp only [List.append_assoc, this, Bool.false_eq_true, if_false]; exact .nil
  -- both ends bound
  have hn : ∀ c ∈ nodeCols snm, evalExpr db (S ++ [lv]) [] ((fun c => Sql.Expr.col sl sp (spre ++ c)) c) = nr c :=
    fun c hc => hcols c hc
  have hf : ∀ c ∈ nodeCols tnm, evalExpr db (S ++ [lv]) [] ((fun c => Sql.Expr.col tl tp (tpre ++ c)) c) = trow c :=
    fun c hc => htcols c hc
  have hsk : (nodeKey sl sp snm spre).map (evalExpr db (S ++ [lv]) []) = snm.key.map nr := by
    simp only [nodeKey, List.map_map, Function.comp_def]
    exact List.map_congr_left fun c hc => hcols c (mem_nodeCols_key hc)
  have htk : (nodeKey tl tp tnm tpre).map (evalExpr db (S ++ [lv]) []) = tnm.key.map trow := by
    simp only [nodeKey, List.map_map, Function.comp_def]
    exact List.map_congr_left fun c hc => htcols c (mem_nodeCols_key hc)
  have hLabel := holdsAll_labelConds (db := db) (T := S ++ [lv]) (l := tl) (p := tp)
    (pre := tpre) (row := trow) (ls := s.targetLabels) htcols
    (nodeCanMatch_of_nodup hlab htm htl hk3)
  rw [holdsAll_append, hLabel, computed_cond hv hlab hd h1 h2 hu hsnm htm htl hnr htrow hn hf hab hr hsk htk hid (hist_agrees hag hcl hprior)]
  rw [expandRow_node hgs, hop_reduce (n := nodeOf snm nr) hu (by
    intro _ t ht
    exact SlotAgrees.node_mem (ht ▸ hag s.target _ htgt)), computed_near hv hlab hd h1 h2 hok.2 hsnm hnr htm htl]
  have hnn : ∀ x ∈ snm.key.map nr, x.isSome := by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hv.1 snm hsnm).1 nr hnr c hc
  have hnnt : ∀ x ∈ tnm.key.map trow, x.isSome := by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hv.1 tnm htm).1 trow htrow c hc
  have hstep : ∀ fr ∈ (db tnm.table).filter (fun fr => isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr)
      (cTgt (decide (s.dir = .inbound)) nr fr) ce.predicate)),
      hopStep (graphOf m db) s g (nodeOf snm nr) (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) =
        if (keyEq (tnm.key.map trow) (tnm.key.map fr) && nodeLabelMatch s.targetLabels (nodeOf tnm trow)) &&
            !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) then
          [hopRow s g (historyOf g s.history) (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr)] else [] := by
    intro fr _
    have hends := ends_cEdge hd ce snm tnm nr fr hk2.symm htl
    rw [hopStep_eq (by rw [cEdge_type]; exact hk1) (by rw [hends]; rfl), hends]
    simp only [nodeOf, (keyEq_iff _ _).mpr ⟨rfl, hnn⟩, Bool.true_and, if_pos hex, hgt]
    simp only [beq_self_eq_true, Bool.true_and]
    rw [keyEq_comm (tnm.key.map fr)]
    by_cases hk : keyEq (tnm.key.map trow) (tnm.key.map fr) <;>
      by_cases hc : (historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) <;>
      by_cases hm : nodeLabelMatch s.targetLabels (nodeOf tnm trow) = true <;>
      (simp only [nodeOf] at hm; simp [hk, hc, hm])
  rw [flatMap_congr' hstep, flatMap_single_filter, List.filter_filter]
  -- only the bound target row passes
  have hsel : (db tnm.table).filter (fun fr => ((keyEq (tnm.key.map trow) (tnm.key.map fr) && nodeLabelMatch s.targetLabels (nodeOf tnm trow)) &&
      !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr)) &&
      isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr) (cTgt (decide (s.dir = .inbound)) nr fr) ce.predicate)) =
      if (isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr trow) (cTgt (decide (s.dir = .inbound)) nr trow)
          ce.predicate) && !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr trow)) &&
          nodeLabelMatch s.targetLabels (nodeOf tnm trow)
      then [trow] else [] := by
    have huniq : (db tnm.table).filter (fun t => keyEq (tnm.key.map trow) (tnm.key.map t)) = [trow] :=
      filter_key_unique (key := fun r => tnm.key.map r) (hv.1 tnm htm).2 htrow hnnt
    rw [show (fun fr => ((keyEq (tnm.key.map trow) (tnm.key.map fr) && nodeLabelMatch s.targetLabels (nodeOf tnm trow)) &&
        !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr)) &&
        isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr) (cTgt (decide (s.dir = .inbound)) nr fr) ce.predicate)) =
      fun fr => (isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr fr) (cTgt (decide (s.dir = .inbound)) nr fr)
          ce.predicate) && !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) &&
          nodeLabelMatch s.targetLabels (nodeOf tnm trow)) &&
        keyEq (tnm.key.map trow) (tnm.key.map fr) from by
          funext fr; cases keyEq (tnm.key.map trow) (tnm.key.map fr) <;> simp [Bool.and_comm, Bool.and_left_comm, Bool.and_assoc],
      ← List.filter_filter, huniq]
    split <;> simp_all [List.filter_cons]
  rw [hsel]
  split
  · rename_i hq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    simp only [List.map_cons, List.map_nil]
    have hidv : id.map (evalExpr db (S ++ [lv]) []) = (cEdge (decide (s.dir = .inbound)) ce snm tnm nr trow).id := by
      rw [hid]; exact cId_eval _ _ _ hsk htk
    have hfrom := cEdge_from hd h1 h2 (by simpa [relList] using hok.1) hsnm htm hk2.symm htl hnr htrow hq.1.1
    obtain ⟨hA, hCl⟩ := bindHop_agrees hag hcl hprior hfrom
      (computed_props hprops hn hf hab hr (fun x hx => by
        have := edgeFrom_id_some hv hfrom
        rw [← hidv] at this
        exact this _ (List.mem_map_of_mem hx)))
      hidv
    have : (isTrue (evalP (cSrc (decide (s.dir = .inbound)) nr trow) (cTgt (decide (s.dir = .inbound)) nr trow)
        ce.predicate) && !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr trow)) =
        true := by simp only [hq.1.1, hq.1.2, Bool.not_false, Bool.and_self]
    exact .cons ⟨hA, hCl⟩ .nil
  · exact .nil

end CompExisting

end CypherLean
