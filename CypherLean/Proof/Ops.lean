import CypherLean.Proof.Sim

/-!
# Simulation for the row operators
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

theorem ctxSlot_mem {ctx : Ctx} {b : String} {s : Slot} (h : ctxSlot ctx b = some s) : (b, s) ∈ ctx := by
  unfold ctxSlot at h
  cases hf : ctx.find? (·.1 == b) with
  | none => simp [hf] at h
  | some q =>
    simp [hf] at h
    have hq := List.mem_of_find?_eq_some hf
    have hb : q.1 = b := by simpa using List.find?_some hf
    obtain ⟨q1, q2⟩ := q
    simp at hb h; subst hb h; exact hq

theorem Agrees.grow {m : Mapping} {db : Tables α} {ctx : Ctx} {g : BRow α} (S : Stack α) (lv ext : Level α)
    (w : Nat) (hw : w ≤ lv.length) (hs : ctx.all (fun p => p.2.scoped S.length w) = true)
    (h : Agrees m db ctx g (S ++ [lv])) : Agrees m db ctx g (S ++ [lv ++ ext]) := by
  intro b s hb
  have hm := ctxSlot_mem hb
  have := List.all_eq_true.mp hs _ hm
  exact SlotAgrees.grow S lv ext w hw _ s this (h b s hb)

theorem Agrees.sub {m : Mapping} {db : Tables α} {ctx : Ctx} {g : BRow α} {T : Stack α}
    (h : Agrees m db ctx g T) (bs : List String) : Agrees m db (corrCtx ctx bs) g T := by
  intro b s hs
  simp only [corrCtx] at hs
  rw [ctxSlot_filter ctx (fun x => decide (x ∈ bs))] at hs
  split at hs
  · exact h b s hs
  · cases hs

theorem fragRows_empty (db : Tables α) (S : Stack α) (lv0 : Level α) (ctx : Ctx) :
    fragRows db S lv0 ⟨[], [], ctx⟩ = [lv0] := by
  simp [fragRows, evalFroms, holdsAll]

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

theorem Forall2.of_map {R : β → γ → Prop} {f : δ → β} {g : δ → γ} :
    ∀ {l : List δ}, (∀ x ∈ l, R (f x) (g x)) → Forall2 R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: xs, h => .cons (h x (by simp)) (Forall2.of_map fun y hy => h y (by simp [hy]))

theorem lookupCol_last (S : Stack α) (lv : Level α) (row : Row α) (c : String) :
    lookupCol (S ++ [lv ++ [row]]) S.length lv.length c = row c := by
  simp [lookupCol]

theorem sim_oneRow (m : Mapping) (db : Tables α) (lvl base : Nat) (octx : Ctx) :
    Sim m db lvl base octx .graphOneRow ⟨[], [], []⟩ := by
  intro S lv0 r _ _ _ _
  refine ⟨[emptyRow], rfl, ?_, by simp [closed_empty]⟩
  rw [fragRows_empty]
  exact .cons (fun b s h => by simp [ctxSlot] at h) .nil

theorem sim_correlate (m : Mapping) (db : Tables α) (lvl base : Nat) (octx : Ctx) (bs : List String) :
    Sim m db lvl base octx (.graphCorrelate bs) ⟨[], [], octx⟩ := by
  intro S lv0 r _ _ hag hcl
  refine ⟨[r], rfl, ?_, by simpa using hcl⟩
  rw [fragRows_empty]
  exact .cons hag .nil

theorem sim_nodeScan (m : Mapping) (db : Tables α) (lvl base : Nat) (octx : Ctx) (g b : String) (ls : LabelExpr)
    (nm : NodeMapping) (hnm : findUnique m.nodes (fun nm => nm.canMatch ls) s!"node mapping for {b}" = .ok nm) :
    Sim m db lvl base octx (.graphNodeScan g b ls)
      ⟨[.item (.table nm.table)], labelConds nm lvl base "" ls, [(b, .node lvl base nm "")]⟩ := by
  intro S lv0 r hS h0 _ _
  have hu := findUnique_filter hnm
  have hm : nm ∈ m.nodes.filter (fun nm => nm.canMatch ls) := by rw [hu]; simp
  have ⟨hmem, hcan⟩ := List.mem_filter.mp hm
  refine ⟨_, rfl, ?_, ?_⟩
  rotate_left
  · intro g hg
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hg
    exact (closed_empty []).setB b _ _
  have hnodes : (graphOf m db).nodes.filter (nodeLabelMatch ls) =
      ((db nm.table).filter (fun row => nodeLabelMatch ls (nodeOf nm row))).map (nodeOf nm) := by
    simp only [graphOf, List.filter_flatMap]
    rw [flatMap_unique hu]
    · rw [List.filter_map]; rfl
    · intro other _ hother
      rw [List.filter_map]
      have hf : (db other.table).filter (fun row => nodeLabelMatch ls (nodeOf other row)) = [] :=
        List.filter_eq_nil_iff.mpr fun row _ => by
          simp [nodeLabelMatch_of_not_canMatch hother row]
      change List.map (nodeOf other) ((db other.table).filter
        (fun row => nodeLabelMatch ls (nodeOf other row))) = []
      rw [hf]; rfl
  rw [hnodes]
  have hf : fragRows db S lv0
      ⟨[.item (.table nm.table)], labelConds nm lvl base "" ls, [(b, .node lvl base nm "")]⟩ =
      ((db nm.table).filter (fun row => nodeLabelMatch ls (nodeOf nm row))).map (fun row => lv0 ++ [row]) := by
    simp only [fragRows, evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_map]
    congr 2
    funext row
    apply holdsAll_labelConds (row := row) _ hcan
    intro c _
    rw [← hS, ← h0]
    exact lookupCol_last S lv0 row c
  rw [hf, List.map_map]
  apply Forall2.of_map
  intro row hrow x s hs
  rw [ctxSlot_cons] at hs
  split at hs
  · rename_i hx; subst hx; cases hs
    refine .inl ⟨hmem, row, (List.mem_filter.mp hrow).1, by simp [Function.comp, setB], fun c _ => ?_⟩
    rw [← hS, ← h0]; exact lookupCol_last S lv0 row c
  · simp [ctxSlot] at hs

theorem fragRows_addConds (db : Tables α) (S : Stack α) (lv0 : Level α) (F : Frag) (cs : List Sql.Expr) (ctx : Ctx) :
    fragRows db S lv0 ⟨F.froms, F.conds ++ cs, ctx⟩ =
      (fragRows db S lv0 F).filter fun lv => holdsAll db (S ++ [lv]) cs := by
  simp only [fragRows, List.filter_filter, holdsAll_append]
  congr 1; funext lv; rw [Bool.and_comm]

theorem truthG_ofCell (c : Option α) : truthG (ofCell c) = truthOf c := by
  cases c <;> rfl

theorem sim_filter {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat} {octx : Ctx} {input : Node}
    {F : Frag} {c : GraphIR.Expr} {x : Sql.Expr} (ih : Sim m db lvl base octx input F) (hx : lowerExpr F.ctx c = .ok x) :
    Sim m db lvl base octx (.graphFilter c input) ⟨F.froms, F.conds ++ [x], F.ctx⟩ := by
  intro S lv0 r hS h0 hag hcl
  obtain ⟨rs, he, hrel, hcl'⟩ := ih S lv0 r hS h0 hag hcl
  obtain ⟨f, hf, ef⟩ := lowerExpr_ok m db hv F.ctx c x hx
  refine ⟨_, by simp [eval, hf, he]; rfl, ?_, fun g hg => hcl' g (List.mem_filter.mp hg).1⟩
  rw [fragRows_addConds]
  exact hrel.filter fun g lv hgl => by
    simp [ef g _ hgl, truthG_ofCell, holdsAll, isTrue]

theorem projectRow_cons (a : String) (f : Den α) (fs : List (String × Den α)) (g : BRow α) (x : String) :
    projectRow ((a, f) :: fs) g x = if x = a then f g else projectRow fs g x := by
  by_cases h : x = a
  · subst h; simp [projectRow]
  · have : (a == x) = false := by simp; exact Ne.symm h
    simp [projectRow, List.find?_cons, this, h]

theorem projSlots_ok {m : Mapping} {db : Tables α} (hv : ValidDb m db) (ctx : Ctx) :
    ∀ (items : List ProjectionItem) (slots : Ctx), items.mapM (projSlot ctx) = .ok slots →
      ∃ fs, items.mapM (fun it => (denote it.expr).map (it.alias, ·)) = some fs ∧
        ∀ g T, Agrees m db ctx g T → Agrees m db slots (projectRow fs g) T
  | [], slots, h => by
    simp only [List.mapM_nil, pure_ok] at h; subst h
    exact ⟨[], rfl, fun g T _ b s hs => by simp [ctxSlot] at hs⟩
  | it :: rest, slots, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨⟨a, sl⟩, h1, slots', h2, rfl⟩ := h
    obtain ⟨fs, hfs, hrest⟩ := projSlots_ok hv ctx rest slots' h2
    have hhead : ∃ f, denote it.expr = some f ∧ a = it.alias ∧
        ∀ g T, Agrees m db ctx g T → SlotAgrees m db T (f g) sl := by
      unfold projSlot at h1
      split at h1
      · rename_i b hb
        simp only [bind_ok, pure_ok, Prod.mk.injEq] at h1
        obtain ⟨s', hs', rfl, rfl⟩ := h1
        exact ⟨_, by rw [hb]; rfl, rfl, fun g T hag => hag b _ (ctxLookup_ok hs')⟩
      · rename_i e hnb
        simp only [bind_ok, pure_ok, Prod.mk.injEq] at h1
        obtain ⟨x, hx, rfl, rfl⟩ := h1
        obtain ⟨f, hf, ef⟩ := lowerExpr_ok m db hv ctx _ x hx
        exact ⟨f, hf, rfl, fun g T hag => ef g T hag⟩
    obtain ⟨f, hf, rfl, ef⟩ := hhead
    refine ⟨(it.alias, f) :: fs, by simp [List.mapM_cons, hf, hfs], fun g T hag x s hs => ?_⟩
    rw [ctxSlot_cons] at hs
    rw [projectRow_cons]
    split at hs
    · rename_i hx; cases hs; simp only [hx, if_true]; exact ef g T hag
    · rename_i hx; simp only [hx, if_false]; exact hrest g T hag x s hs

theorem projSlots_closed {ctx : Ctx} {items : List ProjectionItem} {slots : Ctx}
    (hs : items.mapM (projSlot ctx) = .ok slots) (fs : List (String × Den α))
    (hfs : items.mapM (fun it => (denote it.expr).map (it.alias, ·)) = some fs) (g : BRow α) :
    Closed slots (projectRow fs g) := by
  have hn1 : slots.map (·.1) = items.map (·.alias) := by
    clear hfs
    induction items generalizing slots with
    | nil => simp [pure_ok] at hs; subst hs; rfl
    | cons it rest ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hs
      obtain ⟨p, hp, ps, hps, rfl⟩ := hs
      have : p.1 = it.alias := by
        unfold projSlot at hp
        split at hp
        · simp only [bind_ok, pure_ok] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl
        · simp only [bind_ok, pure_ok] at hp; obtain ⟨_, _, rfl⟩ := hp; rfl
      simp [this, ih hps]
  have hn2 : fs.map (·.1) = items.map (·.alias) := by
    clear hs hn1
    induction items generalizing fs with
    | nil => simp at hfs; subst hfs; rfl
    | cons it rest ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hfs
      cases hd : denote (α := α) it.expr <;> simp [hd] at hfs
      cases hr : rest.mapM (fun it => (denote (α := α) it.expr).map (it.alias, ·)) <;> simp [hr] at hfs
      subst hfs; simp [ih _ hr]
  intro b hb
  simp only [projectRow]
  have : fs.find? (·.1 == b) = none := by
    rw [List.find?_eq_none]
    intro p hp hpb
    simp only [beq_iff_eq] at hpb
    have : b ∈ slots.map (·.1) := by rw [hn1, ← hn2]; exact List.mem_map.mpr ⟨p, hp, hpb⟩
    obtain ⟨q, hq, hqb⟩ := List.mem_map.mp this
    have hb' : slots.find? (·.1 == b) = none := by
      simpa [ctxSlot] using hb
    have := List.find?_eq_none.mp hb' q hq
    simp [hqb] at this
  rw [this]

theorem sim_project {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat} {octx : Ctx} {input : Node}
    {F : Frag} {items : List ProjectionItem} {slots : Ctx} (ih : Sim m db lvl base octx input F)
    (hs : items.mapM (projSlot F.ctx) = .ok slots) :
    Sim m db lvl base octx (.graphProject .replaceScope items .propagateError input) ⟨F.froms, F.conds, slots⟩ := by
  intro S lv0 r hS h0 hag hcl
  obtain ⟨rs, he, hrel, _⟩ := ih S lv0 r hS h0 hag hcl
  obtain ⟨fs, hfs, ef⟩ := projSlots_ok hv F.ctx items slots hs
  refine ⟨_, by simp [eval, hfs, he]; rfl, ?_, ?_⟩
  rotate_left
  · intro g hg
    obtain ⟨g0, _, rfl⟩ := List.mem_map.mp hg
    exact projSlots_closed hs fs hfs g0
  have := hrel.map (f := projectRow fs) (g := id) (R' := fun g lv => Agrees m db slots g (S ++ [lv]))
    (fun g lv hgl => ef g _ hgl)
  simpa [fragRows] using this

theorem fragRows_prefix {db : Tables α} {S : Stack α} {lv0 lv : Level α} {F : Frag} (h : lv ∈ fragRows db S lv0 F) :
    ∃ e, lv = lv0 ++ e ∧ e.length = width F.froms :=
  evalFroms_prefix db S F.froms lv0 lv (List.mem_filter.mp h).1

theorem Agrees.merge {m : Mapping} {db : Tables α} {l r : Ctx} {g g' : BRow α} {T : Stack α}
    (hl : Agrees m db l g T) (hr : Agrees m db r g' T) (outs : List String) :
    Agrees m db (mergeCtx l r outs) (merge g g' outs) T := by
  intro x s hs
  simp only [mergeCtx] at hs
  rw [ctxSlot_append, ctxSlot_filter r (fun x => decide (x ∈ outs)),
    ctxSlot_filter l (fun x => decide (x ∉ outs))] at hs
  by_cases hx : x ∈ outs
  · simp only [hx, decide_true, if_true, not_true_eq_false, decide_false, Bool.false_eq_true, if_false,
      Option.or_none] at hs
    simp only [CypherLean.merge, hx, if_true]
    exact hr x s hs
  · simp only [hx, decide_false, Bool.false_eq_true, if_false, not_false_eq_true, decide_true, if_true,
      Option.none_or] at hs
    simp only [CypherLean.merge, hx, if_false]
    exact hl x s hs

theorem Frag.scoped_parts {k w : Nat} {F : Frag} (h : F.scoped k w = true) :
    exprsScoped k w k F.conds = true ∧ F.ctx.all (fun p => p.2.scoped k w) = true := by
  simpa [Frag.scoped] using h

theorem fragRows_seq (db : Tables α) (S : Stack α) (lv0 : Level α) (L R : Frag) (ctx : Ctx)
    (hs : exprsScoped S.length (lv0.length + width L.froms) S.length L.conds = true) :
    fragRows db S lv0 ⟨L.froms ++ R.froms, L.conds ++ R.conds, ctx⟩ =
      (fragRows db S lv0 L).flatMap fun lv => fragRows db S lv R := by
  have := fragRows_append db S lv0 L R.froms R.conds hs
  simpa [fragRows] using this

theorem sim_applyInner {m : Mapping} {db : Tables α} {lvl base : Nat} {octx : Ctx} {left right : Node}
    {L R : Frag} {corr outs : List String} (hL : Sim m db lvl base octx left L)
    (hsc : L.scoped lvl (base + width L.froms) = true)
    (hR : Sim m db lvl (base + width L.froms) (corrCtx L.ctx corr) right R) :
    Sim m db lvl base octx (.graphApply .inner corr outs .null left right)
      ⟨L.froms ++ R.froms, L.conds ++ R.conds, mergeCtx L.ctx R.ctx outs⟩ := by
  intro S lv0 r hS h0 hag hcl
  obtain ⟨ls, hls, hrelL, hclL⟩ := hL S lv0 r hS h0 hag hcl
  obtain ⟨hsc1, hsc2⟩ := Frag.scoped_parts hsc
  rw [fragRows_seq db S lv0 L R _ (by rw [hS, h0]; exact hsc1)]
  have step : ∀ g lv, ((Agrees m db L.ctx g (S ++ [lv]) ∧ Closed L.ctx g) ∧ lv ∈ fragRows db S lv0 L) →
      ∃ zs, ((eval (graphOf m db) right (restrict g corr)).bind fun rs => applyRows .inner g outs rs) = some zs ∧
        Forall2 (fun g lv => Agrees m db (mergeCtx L.ctx R.ctx outs) g (S ++ [lv]) ∧
          Closed (mergeCtx L.ctx R.ctx outs) g) zs (fragRows db S lv R) := by
    rintro g lv ⟨⟨hg, hgc⟩, hlv⟩
    obtain ⟨e, rfl, he⟩ := fragRows_prefix hlv
    obtain ⟨rs, hrs, hrelR, hclR⟩ := hR S (lv0 ++ e) (restrict g corr) hS (by simp [h0, he]) (hg.corr corr)
      (hgc.corr corr)
    refine ⟨_, by simp [hrs, applyRows]; rfl, ?_⟩
    have hrelR' := (Forall2.join hrelR hclR).imp_mem fun x y hy hxy => (⟨hxy, hy⟩ : _ ∧ _)
    have := hrelR'.map (f := fun x => CypherLean.merge g x outs) (g := id)
      (R' := fun g lv => Agrees m db (mergeCtx L.ctx R.ctx outs) g (S ++ [lv]) ∧
        Closed (mergeCtx L.ctx R.ctx outs) g) (fun g' lv' ⟨⟨hg', hgc'⟩, hlv'⟩ => by
        obtain ⟨e', rfl, _⟩ := fragRows_prefix hlv'
        exact ⟨Agrees.merge (Agrees.grow S (lv0 ++ e) e' (base + width L.froms) (by simp [h0, he])
          (by rw [hS]; exact hsc2) hg) hg' outs, Closed.merge hgc hgc'⟩)
    simpa using this
  have hrel' := (Forall2.join hrelL hclL).imp_mem fun x y hy hxy => (⟨hxy, hy⟩ : _ ∧ _)
  obtain ⟨parts, hparts, hrel⟩ := Forall2.mapM_flatten step hrel'
  obtain ⟨hrel, hcl⟩ := Forall2.split hrel
  refine ⟨_, ?_, hrel, hcl⟩
  simp only [eval, if_true, hls, Option.bind_eq_bind, Option.some_bind]
  rw [hparts]; rfl

end CypherLean
