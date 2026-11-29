import CypherLean.Proof.Hop

/-!
# Hops: simulation
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

/-- An operator that extends each input row independently: it suffices to
match the graph rows of one input row with the SQL extensions of its level. -/
theorem sim_of_rows {m : Mapping} {db : Tables α} {lvl base : Nat} {octx : Ctx} {input n : Node} {F : Frag}
    {new : List Sql.From} {cs : List Sql.Expr} {ctx' : Ctx} (f : BRow α → List (BRow α))
    (ih : Sim m db lvl base octx input F)
    (hsc : F.scoped lvl (base + width F.froms) = true)
    (heval : ∀ r, eval (graphOf m db) n r = (eval (graphOf m db) input r).map (·.flatMap f))
    (hrow : ∀ (S : Stack α) (lv : Level α) (g : BRow α), S.length = lvl → lv.length = base + width F.froms →
      Agrees m db F.ctx g (S ++ [lv]) → Closed F.ctx g →
      Forall2 (fun g' lv' => Agrees m db ctx' g' (S ++ [lv']) ∧ Closed ctx' g') (f g)
        ((evalFroms db S new [lv]).filter fun lv' => holdsAll db (S ++ [lv']) cs)) :
    Sim m db lvl base octx n ⟨F.froms ++ new, F.conds ++ cs, ctx'⟩ := by
  intro S lv0 r hS h0 hag hcl
  obtain ⟨rows, hrows, hrel, hclr⟩ := ih S lv0 r hS h0 hag hcl
  obtain ⟨hsc1, _⟩ := Frag.scoped_parts hsc
  have hfr : fragRows db S lv0 ⟨F.froms ++ new, F.conds ++ cs, ctx'⟩ =
      (fragRows db S lv0 F).flatMap fun lv => (evalFroms db S new [lv]).filter fun lv' => holdsAll db (S ++ [lv']) cs :=
    fragRows_append db S lv0 F new cs (by rw [hS, h0]; exact hsc1)
  have hall := (Forall2.join hrel hclr).imp_mem fun x y hy hxy => (⟨hxy, hy⟩ : _ ∧ _)
  have := Forall2.flatMap (f := f) (g := fun lv => (evalFroms db S new [lv]).filter fun lv' => holdsAll db (S ++ [lv']) cs)
    (R' := fun g' lv' => Agrees m db ctx' g' (S ++ [lv']) ∧ Closed ctx' g') (fun g lv ⟨⟨hg, hgc⟩, hlv⟩ => by
      obtain ⟨e, rfl, he⟩ := fragRows_prefix hlv
      exact hrow S (lv0 ++ e) g hS (by simp [h0, he]) hg hgc) hall
  obtain ⟨h1, h2⟩ := Forall2.split this
  exact ⟨_, by rw [heval, hrows]; rfl, by rw [hfr]; exact h1, h2⟩

theorem lowerExpandOne_inv {m : Mapping} {lvl base : Nat} {F F' : Frag} {s : ExpandSpec}
    (h : lowerExpandOne m lvl base F s = .ok F') :
    expandSupported s = true ∧ F.scoped lvl (base + width F.froms) = true ∧ (m.nodes.map (·.label)).Nodup ∧
      ∃ sl sp snm spre, ctxLookup F.ctx s.source = .ok (.node sl sp snm spre) ∧
        (if singleHop s then lowerSingleHop m lvl base F s sl sp snm spre
         else lowerVarHop m lvl base F s sl sp snm spre) = .ok F' := by
  simp only [lowerExpandOne, bind_ok, ensure_ok] at h
  obtain ⟨_, h1, _, h2, _, h3, a, hsl, h⟩ := h
  refine ⟨h1, h2, by simpa using h3, ?_⟩
  split at h
  · rename_i sl sp snm spre
    exact ⟨sl, sp, snm, spre, hsl, h⟩
  · cases h

/-- The row a hop binds before its target: relationship variable, then history. -/
def hopRow (s : ExpandSpec) (g : BRow α) (hist : List (GEdge α)) (e : GEdge α) : BRow α :=
  let r1 := match s.relBinding with
    | some b => setB g b (.edge e)
    | none => g
  match s.history with
  | some h => setB r1 h (.path (hist ++ [e]))
  | none => r1

theorem bindHop_agrees {m : Mapping} {db : Tables α} {s : ExpandSpec} {ctx : Ctx} {g : BRow α} {T : Stack α}
    {prior : List (RelMapping × List Sql.Expr)} {r : RelMapping} {props : List (String × Sql.Expr)}
    {id : List Sql.Expr} {e : GEdge α}
    (hag : Agrees m db ctx g T) (hcl : Closed ctx g) (hprior : historyEdges ctx s.history = .ok prior)
    (he : EdgeFrom m db r e) (hprops : ∀ q ∈ props, evalExpr db T [] q.2 = lookupProp e.props q.1)
    (hid : id.map (evalExpr db T []) = e.id) :
    Agrees m db (bindHop s ctx prior r props id) (hopRow s g (historyOf g s.history) e) T ∧
      Closed (bindHop s ctx prior r props id) (hopRow s g (historyOf g s.history) e) := by
  have hrel : SlotAgrees m db T (.edge e) (.rel r props id) := .inl ⟨e, rfl, he, hprops, hid⟩
  have hhist := hist_agrees hag hcl hprior
  have h1 : Agrees m db (match s.relBinding with
      | some b => (b, Slot.rel r props id) :: ctx
      | none => ctx) (match s.relBinding with
      | some b => setB g b (.edge e)
      | none => g) T ∧ Closed (match s.relBinding with
      | some b => (b, Slot.rel r props id) :: ctx
      | none => ctx) (match s.relBinding with
      | some b => setB g b (.edge e)
      | none => g) := by
    cases s.relBinding with
    | none => exact ⟨hag, hcl⟩
    | some b => exact ⟨hag.cons b hrel, hcl.setB b _ _⟩
  unfold bindHop hopRow
  simp only
  revert hhist hprior
  cases hh : s.history with
  | none => intro _ _; exact h1
  | some x =>
    intro hprior hhist
    refine ⟨h1.1.cons x ?_, h1.2.setB x _ _⟩
    show Forall2 _ (historyOf g (some x) ++ [e]) (prior ++ [(r, id)])
    exact Forall2.append hhist (.cons ⟨he, hid⟩ .nil)

/-! ## Common facts about one hop -/

def nearFarKeys (dir : Direction) (em : EdgeMapping) : List String × List String :=
  match dir with
  | .inbound => (em.targetKey, em.sourceKey)
  | _ => (em.sourceKey, em.targetKey)

theorem ends_edgeOf (dir : Direction) (em : EdgeMapping) (row : Row α) :
    ends dir (edgeOf em row) = (((nearFarLabels dir (.table em)).1, (nearFarKeys dir em).1.map row),
      ((nearFarLabels dir (.table em)).2, (nearFarKeys dir em).2.map row)) := by
  cases dir <;> rfl

theorem lookupProp_nodup {props : List (String × String)} (h : (props.map (·.1)).Nodup) (row : Row α)
    {q : String × String} (hq : q ∈ props) : lookupProp (props.map fun p => (p.1, row p.2)) q.1 = row q.2 := by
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

theorem lookupCol_at (S : Stack α) (lv ext : Level α) (i : Nat) (row : Row α) (h : ext[i]? = some row) (c : String) :
    lookupCol (S ++ [lv ++ ext]) S.length (lv.length + i) c = row c := by
  simp [lookupCol, List.getElem?_append_right, Nat.add_sub_cancel_left, h]

/-- The hop condition on the relationship, once its type and near label are known to fit. -/
theorem hopStep_eq {G : PGraph α} {s : ExpandSpec} {g : BRow α} {n : GNode α} {e : GEdge α}
    (h1 : labelMatch s.relTypes e.type = true) (h2 : (ends s.dir e).1.1 = n.label) :
    hopStep G s g n e = if keyEq n.key (ends s.dir e).1.2 && !(historyOf g s.history).contains e then
      (if s.targetMode = .existing then
        match g s.target with
        | .node t =>
          if t.label == (ends s.dir e).2.1 && nodeLabelMatch s.targetLabels t && keyEq (ends s.dir e).2.2 t.key
          then [hopRow s g (historyOf g s.history) e] else []
        | _ => []
      else
        (G.nodes.filter fun t => t.label == (ends s.dir e).2.1 && nodeLabelMatch s.targetLabels t &&
          keyEq (ends s.dir e).2.2 t.key).map fun t => setB (hopRow s g (historyOf g s.history) e) s.target (.node t))
    else [] := by
  simp only [hopStep, h1, h2, beq_self_eq_true, Bool.true_and]
  rfl

theorem okRel_parts {m : Mapping} {s : ExpandSpec} {nl : String} {r : RelMapping} (h : okRel m s nl r = true) :
    labelMatch s.relTypes r.type = true ∧ (nearFarLabels s.dir r).1 = nl ∧
      m.nodes.any (fun nm => nm.label == (nearFarLabels s.dir r).2 && nm.canMatch s.targetLabels) = true := by
  simp only [okRel, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem okRel_of_filter {m : Mapping} {s : ExpandSpec} {nl : String} {r : RelMapping}
    (hu : (relList m).filter (okRel m s nl) = [r]) : r ∈ relList m ∧ okRel m s nl r = true := by
  have : r ∈ (relList m).filter (okRel m s nl) := by rw [hu]; simp
  exact List.mem_filter.mp this

theorem keyEq_none_right {a b : List (Option α)} (h : ∃ x ∈ b, x = none) : keyEq a b = false := by
  cases hk : keyEq a b
  · rfl
  · obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨rfl, hs⟩ := (keyEq_iff a b).mp hk
    have := hs none hx
    simp at this

theorem keyEq_none_left {a b : List (Option α)} (h : ∃ x ∈ a, x = none) : keyEq a b = false := by
  cases hk : keyEq a b
  · rfl
  · obtain ⟨x, hx, rfl⟩ := h
    have := ((keyEq_iff a b).mp hk).2 none hx
    simp at this

/-- Reading a node slot's key columns from a grown level. -/
theorem nodeKey_eval {db : Tables α} {S : Stack α} {lv : Level α} {sl sp : Nat} {nm : NodeMapping} {pre : String}
    (hsc : (sl != S.length || decide (sp < lv.length)) = true) (ext : Level α) (row : Row α)
    (hc : ∀ c ∈ nodeCols nm, lookupCol (S ++ [lv]) sl sp (pre ++ c) = row c) :
    (nodeKey sl sp nm pre).map (evalExpr db (S ++ [lv ++ ext]) []) = nm.key.map row := by
  simp only [nodeKey, List.map_map, Function.comp_def, evalExpr]
  apply List.map_congr_left
  intro c hcm
  rw [lookupCol_grow S lv ext lv.length (Nat.le_refl _) sl sp _ hsc]
  exact hc c (mem_nodeCols_key hcm)

theorem nodeKey_eval_null {db : Tables α} {S : Stack α} {lv : Level α} {sl sp : Nat} {nm : NodeMapping} {pre : String}
    (hsc : (sl != S.length || decide (sp < lv.length)) = true) (ext : Level α)
    (hc : ∀ c ∈ nodeCols nm, lookupCol (S ++ [lv]) sl sp (pre ++ c) = none) :
    (nodeKey sl sp nm pre).map (evalExpr db (S ++ [lv ++ ext]) []) = nm.key.map fun _ => none := by
  simp only [nodeKey, List.map_map, Function.comp_def, evalExpr]
  apply List.map_congr_left
  intro c hcm
  rw [lookupCol_grow S lv ext lv.length (Nat.le_refl _) sl sp _ hsc]
  exact hc c (mem_nodeCols_key hcm)

theorem cols_eval (db : Tables α) (S : Stack α) (lv ext : Level α) (i : Nat) (row : Row α) (h : ext[i]? = some row)
    (cs : List String) : (cols S.length (lv.length + i) "" cs).map (evalExpr db (S ++ [lv ++ ext]) []) = cs.map row := by
  simp only [cols, List.map_map, Function.comp_def, evalExpr, String.empty_append]
  apply List.map_congr_left
  intro c _
  exact lookupCol_at S lv ext i row h c

theorem nodeKey_at (db : Tables α) (S : Stack α) (lv ext : Level α) (i : Nat) (row : Row α) (h : ext[i]? = some row)
    (nm : NodeMapping) : (nodeKey S.length (lv.length + i) nm "").map (evalExpr db (S ++ [lv ++ ext]) []) =
      nm.key.map row := by
  simp only [nodeKey, List.map_map, Function.comp_def, evalExpr, String.empty_append]
  apply List.map_congr_left
  intro c _
  exact lookupCol_at S lv ext i row h c

/-- A hop from a NULL node (an unmatched OPTIONAL binding) matches nothing in SQL. -/
theorem holdsAll_srcNull {db : Tables α} {S : Stack α} {lv : Level α} {sl sp : Nat} {nm : NodeMapping}
    {pre : String} (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (hc : ∀ c ∈ nodeCols nm, lookupCol (S ++ [lv]) sl sp (pre ++ c) = none) (hk : nm.key ≠ [])
    (near : List Sql.Expr) (hl : nm.key.length = near.length) (rest : List Sql.Expr) (ext : Level α) :
    holdsAll db (S ++ [lv ++ ext]) (eqExprs (nodeKey sl sp nm pre) near ++ rest) = false := by
  rw [holdsAll_append, holdsAll_eqExprs _ _ _ _ (by simp [nodeKey, hl]), nodeKey_eval_null hsc ext hc,
    keyEq_none_left]
  · rfl
  · obtain ⟨c, hc'⟩ := List.exists_mem_of_ne_nil _ hk
    exact ⟨none, List.mem_map.mpr ⟨c, hc', rfl⟩, rfl⟩

/-! ## Table-backed hops -/

section TableHop
variable {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
  {s : ExpandSpec} {em : EdgeMapping} {snm : NodeMapping} {sl sp : Nat} {spre : String} {F : Frag}
  {prior : List (RelMapping × List Sql.Expr)} {S : Stack α} {lv : Level α} {g : BRow α}

include hv hlab in
/-- Source and relationship conditions of a table hop, for one relationship row. -/
theorem table_cond (hu : (relList m).filter (okRel m s snm.label) = [.table em])
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (hkey : snm.key.length = (nearFarKeys s.dir em).1.length)
    (srow : Row α) (hcols : ∀ c ∈ nodeCols snm, lookupCol (S ++ [lv]) sl sp (spre ++ c) = srow c)
    {er : Row α} (her : er ∈ db em.table) (ext : Level α)
    (hhist : Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db (S ++ [lv ++ er :: ext]) []) = h.id)
      (historyOf g s.history) prior) :
    holdsAll db (S ++ [lv ++ er :: ext]) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" (nearFarKeys s.dir em).1) ++
        distinctFrom (.table em) (cols S.length lv.length "" em.id) prior) =
      (keyEq (snm.key.map srow) ((nearFarKeys s.dir em).1.map er) && !(historyOf g s.history).contains (edgeOf em er)) := by
  have hem : em ∈ m.edges := by
    have := (okRel_of_filter hu).1
    simpa [relList] using this
  have hc0 : (er :: ext)[0]? = some er := rfl
  have hcols0 := cols_eval db S lv (er :: ext) 0 er hc0
  simp only [Nat.add_zero] at hcols0
  rw [holdsAll_append, holdsAll_eqExprs _ _ _ _ (by simp [nodeKey, cols, hkey]), nodeKey_eval hsc (er :: ext) srow hcols,
    hcols0, holdsAll_distinctFrom hv hlab hu ⟨hem, er, her, rfl⟩ (by rw [hcols0]; rfl) hhist]

include hv hlab in
theorem row_table_fresh {tnm : NodeMapping}
    (hu : (relList m).filter (okRel m s snm.label) = [.table em])
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre))
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hkey : snm.key ≠ [] ∧ snm.key.length = (nearFarKeys s.dir em).1.length)
    (hfar : (nearFarKeys s.dir em).2.length = tnm.key.length)
    (hprops : (em.properties.map (·.1)).Nodup) (hfresh : s.targetMode ≠ .existing)
    (htnm : m.nodes.filter (fun nm => nm.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db ((s.target, .node S.length (lv.length + 1) tnm "") :: bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length p.2)) (cols S.length lv.length "" em.id)) g' (S ++ [lv']) ∧
        Closed ((s.target, .node S.length (lv.length + 1) tnm "") :: bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length p.2)) (cols S.length lv.length "" em.id)) g')
      (expandRow (graphOf m db) s g)
      ((evalFroms db S [.item (.table em.table), .item (.table tnm.table)] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" (nearFarKeys s.dir em).1) ++
          distinctFrom (.table em) (cols S.length lv.length "" em.id) prior ++
          eqExprs (cols S.length lv.length "" (nearFarKeys s.dir em).2) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels)) := by
  have hevF : evalFroms db S [.item (.table em.table), .item (.table tnm.table)] [lv] =
      (db em.table).flatMap fun er => (db tnm.table).map fun tr => lv ++ [er, tr] := by
    simp [evalFroms, evalItem, List.flatMap_map]
  have hem : em ∈ m.edges := by
    have := (okRel_of_filter hu).1
    simpa [relList] using this
  have htm : tnm ∈ m.nodes := by
    have : tnm ∈ m.nodes.filter (fun nm => nm.label == (nearFarLabels s.dir (.table em)).2) := by rw [htnm]; simp
    exact (List.mem_filter.mp this).1
  rw [hevF, List.filter_flatMap]
  rcases hag s.source _ hsrc with ⟨_, srow, _, hgs, hcols⟩ | ⟨hnull, hcols⟩
  rotate_left
  · rw [expandRow_null hnull]
    have : ((db em.table).flatMap fun er => ((db tnm.table).map fun tr => lv ++ [er, tr]).filter fun lv' =>
        holdsAll db (S ++ [lv']) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" (nearFarKeys s.dir em).1) ++
          distinctFrom (.table em) (cols S.length lv.length "" em.id) prior ++
          eqExprs (cols S.length lv.length "" (nearFarKeys s.dir em).2) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels)) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro er _
      apply List.filter_eq_nil_iff.mpr
      intro lv' hlv'
      obtain ⟨tr, _, rfl⟩ := List.mem_map.mp hlv'
      simp only [List.append_assoc]
      rw [holdsAll_srcNull hsc hcols hkey.1 _ (by simp [cols, hkey.2]) _ [er, tr]]
      simp
    rw [this]; exact .nil
  rw [expandRow_node hgs, hop_reduce (n := nodeOf snm srow) hu (by intro h; exact absurd h hfresh)]
  simp only [relEdges, List.flatMap_map]
  apply Forall2.flatMap_same
  intro er her
  have hok := okRel_parts (okRel_of_filter hu).2
  have hends := ends_edgeOf s.dir em er
  rw [hopStep_eq (by exact hok.1) (by rw [hends]; exact hok.2.1), if_neg hfresh, hends]
  dsimp only
  rw [hop_targets htnm ((nearFarKeys s.dir em).2.map er)]
  have hagT : ∀ tr, Agrees m db F.ctx g (S ++ [lv ++ [er, tr]]) := fun tr =>
    Agrees.grow S lv [er, tr] lv.length (Nat.le_refl _) hFsc hag
  have hcond : ∀ tr, holdsAll db (S ++ [lv ++ [er, tr]])
      (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" (nearFarKeys s.dir em).1) ++
        distinctFrom (.table em) (cols S.length lv.length "" em.id) prior ++
        eqExprs (cols S.length lv.length "" (nearFarKeys s.dir em).2) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels) =
      ((keyEq (snm.key.map srow) ((nearFarKeys s.dir em).1.map er) &&
          !(historyOf g s.history).contains (edgeOf em er)) &&
        (nodeLabelMatch s.targetLabels (nodeOf tnm tr) && keyEq ((nearFarKeys s.dir em).2.map er) (tnm.key.map tr))) := by
    intro tr
    have h0 := cols_eval db S lv [er, tr] 0 er rfl
    simp only [Nat.add_zero] at h0
    have hLabel := holdsAll_labelConds (db := db) (nm := tnm) (ls := s.targetLabels)
      (T := S ++ [lv ++ [er, tr]]) (l := S.length) (p := lv.length + 1) (pre := "") (row := tr)
      (fun c _ => by simpa using lookupCol_at S lv [er, tr] 1 tr rfl c)
      (nodeCanMatch_of_filter htnm hok.2.2)
    rw [holdsAll_append, holdsAll_append, table_cond hv hlab hu hsc hkey.2 srow hcols her [tr] (hist_agrees (hagT tr) hcl hprior),
      holdsAll_eqExprs _ _ _ _ (by simp [cols, nodeKey, hfar]), h0, nodeKey_at db S lv [er, tr] 1 tr rfl, hLabel]
    simp only [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  by_cases hC : (keyEq (snm.key.map srow) ((nearFarKeys s.dir em).1.map er) &&
      !(historyOf g s.history).contains (edgeOf em er)) = true
  · have hk : (nodeOf snm srow).key = snm.key.map srow := rfl
    rw [hk, if_pos hC, List.filter_map, List.map_map]
    have hpred : ((fun lv' => holdsAll db (S ++ [lv'])
        (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" (nearFarKeys s.dir em).1) ++
          distinctFrom (.table em) (cols S.length lv.length "" em.id) prior ++
          eqExprs (cols S.length lv.length "" (nearFarKeys s.dir em).2) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels)) ∘
        fun tr => lv ++ [er, tr]) = fun tr => nodeLabelMatch s.targetLabels (nodeOf tnm tr) && keyEq ((nearFarKeys s.dir em).2.map er) (tnm.key.map tr) := by
      funext tr; simp only [Function.comp, hcond, hC, Bool.true_and]
    rw [hpred]
    apply Forall2.map_same
    intro tr htr
    have htr' := (List.mem_filter.mp htr).1
    have h0 := cols_eval db S lv [er, tr] 0 er rfl
    simp only [Nat.add_zero] at h0
    obtain ⟨hA, hCl⟩ := bindHop_agrees (hagT tr) hcl hprior (r := .table em) (e := edgeOf em er)
      (props := em.properties.map fun p => (p.1, .col S.length lv.length p.2)) (id := cols S.length lv.length "" em.id)
      ⟨hem, er, her, rfl⟩
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := lookupCol_at S lv [er, tr] 0 er rfl p.2
        simp only [Nat.add_zero] at this
        simp only [evalExpr, this, edgeOf]
        exact (lookupProp_nodup hprops er hp).symm)
      (by rw [h0]; rfl)
    refine ⟨hA.cons s.target (.inl ⟨htm, tr, htr', rfl, fun c _ => ?_⟩), hCl.setB _ _ _⟩
    simpa using lookupCol_at S lv [er, tr] 1 tr rfl c
  · rw [if_neg (by simpa using hC)]
    have : (((db tnm.table).map fun tr => lv ++ [er, tr]).filter fun lv' => holdsAll db (S ++ [lv'])
        (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" (nearFarKeys s.dir em).1) ++
          distinctFrom (.table em) (cols S.length lv.length "" em.id) prior ++
          eqExprs (cols S.length lv.length "" (nearFarKeys s.dir em).2) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro lv' hlv'
      obtain ⟨tr, _, rfl⟩ := List.mem_map.mp hlv'
      rw [hcond]; simp at hC ⊢; intro h1 h2; exact absurd (hC h1) (by simp [h2])
    rw [this]; exact .nil

include hv hlab in
theorem row_table_existing {tl tp : Nat} {tnm : NodeMapping} {tpre : String}
    (hu : (relList m).filter (okRel m s snm.label) = [.table em])
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre))
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (htgt : ctxSlot F.ctx s.target = some (.node tl tp tnm tpre))
    (htsc : (tl != S.length || decide (tp < lv.length)) = true)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hkey : snm.key ≠ [] ∧ snm.key.length = (nearFarKeys s.dir em).1.length)
    (hfar : (nearFarKeys s.dir em).2 ≠ [] ∧ (nearFarKeys s.dir em).2.length = tnm.key.length)
    (hprops : (em.properties.map (·.1)).Nodup) (hex : s.targetMode = .existing)
    (htl : tnm.label = (nearFarLabels s.dir (.table em)).2)
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db (bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length p.2)) (cols S.length lv.length "" em.id)) g' (S ++ [lv']) ∧
        Closed (bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length p.2)) (cols S.length lv.length "" em.id)) g')
      (expandRow (graphOf m db) s g)
      ((evalFroms db S [.item (.table em.table)] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" (nearFarKeys s.dir em).1) ++
          distinctFrom (.table em) (cols S.length lv.length "" em.id) prior ++
          eqExprs (cols S.length lv.length "" (nearFarKeys s.dir em).2) (nodeKey tl tp tnm tpre) ++ labelConds tnm tl tp tpre s.targetLabels)) := by
  have hevF : evalFroms db S [.item (.table em.table)] [lv] = (db em.table).flatMap fun er => [lv ++ [er]] := by
    simp [evalFroms, evalItem, List.flatMap_singleton', List.map_eq_flatMap]
  have hem : em ∈ m.edges := by
    have := (okRel_of_filter hu).1
    simpa [relList] using this
  rw [hevF, List.filter_flatMap]
  rcases hag s.source _ hsrc with ⟨_, srow, _, hgs, hcols⟩ | ⟨hnull, hcols⟩
  rotate_left
  · rw [expandRow_null hnull]
    have : ((db em.table).flatMap fun er => [lv ++ [er]].filter fun lv' =>
        holdsAll db (S ++ [lv']) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" (nearFarKeys s.dir em).1) ++
          distinctFrom (.table em) (cols S.length lv.length "" em.id) prior ++
          eqExprs (cols S.length lv.length "" (nearFarKeys s.dir em).2) (nodeKey tl tp tnm tpre) ++ labelConds tnm tl tp tpre s.targetLabels)) = [] := by
      apply List.flatMap_eq_nil_iff.mpr
      intro er _
      apply List.filter_eq_nil_iff.mpr
      intro lv' hlv'
      simp only [List.mem_singleton] at hlv'; subst hlv'
      simp only [List.append_assoc]
      rw [holdsAll_srcNull hsc hcols hkey.1 _ (by simp [cols, hkey.2]) _ [er]]
      simp
    rw [this]; exact .nil
  rw [expandRow_node hgs, hop_reduce (n := nodeOf snm srow) hu (by
    intro _ t ht
    exact SlotAgrees.node_mem (ht ▸ hag s.target _ htgt))]
  simp only [relEdges, List.flatMap_map]
  apply Forall2.flatMap_same
  intro er her
  have hok := okRel_parts (okRel_of_filter hu).2
  have hends := ends_edgeOf s.dir em er
  rw [hopStep_eq (by exact hok.1) (by rw [hends]; exact hok.2.1), if_pos hex, hends]
  dsimp only
  have hagT : Agrees m db F.ctx g (S ++ [lv ++ [er]]) := Agrees.grow S lv [er] lv.length (Nat.le_refl _) hFsc hag
  have h0 := cols_eval db S lv [er] 0 er rfl
  simp only [Nat.add_zero] at h0
  -- the target's key as SQL reads it
  have htk : ∃ (tk : List (Option α)) (labelOK : Bool),
      holdsAll db (S ++ [lv ++ [er]]) (labelConds tnm tl tp tpre s.targetLabels) = labelOK ∧ (nodeKey tl tp tnm tpre).map (evalExpr db (S ++ [lv ++ [er]]) []) = tk ∧
      (match g s.target with
        | .node t => if t.label == (nearFarLabels s.dir (.table em)).2 && nodeLabelMatch s.targetLabels t &&
            keyEq ((nearFarKeys s.dir em).2.map er) t.key then [hopRow s g (historyOf g s.history) (edgeOf em er)] else []
        | _ => []) = if keyEq ((nearFarKeys s.dir em).2.map er) tk && labelOK then [hopRow s g (historyOf g s.history) (edgeOf em er)]
          else [] := by
    rcases hag s.target _ htgt with ⟨htmem, trow, _, hgt, htc⟩ | ⟨hgt, htc⟩
    · refine ⟨tnm.key.map trow, nodeLabelMatch s.targetLabels (nodeOf tnm trow), ?_,
        nodeKey_eval htsc [er] trow htc, ?_⟩
      · have ht := nodeCanMatch_of_nodup hlab htmem htl hok.2.2
        apply holdsAll_labelConds _ ht
        intro c hc
        rw [lookupCol_grow S lv [er] lv.length (Nat.le_refl _) tl tp _ htsc]
        simpa using htc c hc
      · rw [hgt]
        simp only [nodeOf, htl, beq_self_eq_true, Bool.true_and, Bool.and_comm]
    · refine ⟨tnm.key.map fun _ => none, _, rfl, nodeKey_eval_null htsc [er] htc, ?_⟩
      rw [hgt]
      have hn : tnm.key ≠ [] := by
        intro h; rw [h] at hfar; exact hfar.1 (List.eq_nil_of_length_eq_zero hfar.2)
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hn
      rw [keyEq_none_right ⟨none, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩]
      rfl
  obtain ⟨tk, labelOK, hmatches, htk1, htk2⟩ := htk
  rw [htk2]
  have hcond : holdsAll db (S ++ [lv ++ [er]])
      (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" (nearFarKeys s.dir em).1) ++
        distinctFrom (.table em) (cols S.length lv.length "" em.id) prior ++
        eqExprs (cols S.length lv.length "" (nearFarKeys s.dir em).2) (nodeKey tl tp tnm tpre) ++ labelConds tnm tl tp tpre s.targetLabels) =
      ((keyEq (snm.key.map srow) ((nearFarKeys s.dir em).1.map er) &&
          !(historyOf g s.history).contains (edgeOf em er)) &&
        (keyEq ((nearFarKeys s.dir em).2.map er) tk && labelOK)) := by
    rw [holdsAll_append, holdsAll_append, table_cond hv hlab hu hsc hkey.2 srow hcols her [] (hist_agrees hagT hcl hprior),
      holdsAll_eqExprs _ _ _ _ (by simp [cols, nodeKey, hfar.2]), h0, htk1, hmatches]
    simp only [Bool.and_assoc]
  have hk : (nodeOf snm srow).key = snm.key.map srow := rfl
  simp only [hk, List.filter_cons, List.filter_nil, hcond]
  by_cases hC : (keyEq (snm.key.map srow) ((nearFarKeys s.dir em).1.map er) &&
      !(historyOf g s.history).contains (edgeOf em er)) = true
  · rw [if_pos hC]
    by_cases hK : (keyEq ((nearFarKeys s.dir em).2.map er) tk && labelOK) = true
    · simp only [hC, hK, Bool.and_self, if_true]
      obtain ⟨hA, hCl⟩ := bindHop_agrees hagT hcl hprior (r := .table em) (e := edgeOf em er)
        (props := em.properties.map fun p => (p.1, .col S.length lv.length p.2)) (id := cols S.length lv.length "" em.id)
        ⟨hem, er, her, rfl⟩
        (by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
          have := lookupCol_at S lv [er] 0 er rfl p.2
          simp only [Nat.add_zero] at this
          simp only [evalExpr, this, edgeOf]
          exact (lookupProp_nodup hprops er hp).symm)
        (by rw [h0]; rfl)
      exact .cons ⟨hA, hCl⟩ .nil
    · simp only [hC, Bool.true_and, Bool.not_eq_true] at hK ⊢
      simp only [hK, Bool.false_eq_true, if_false]; exact .nil
  · rw [if_neg (by simpa using hC)]
    simp only [Bool.not_eq_true] at hC
    simp only [hC, Bool.false_and, Bool.false_eq_true, if_false]; exact .nil

end TableHop

theorem farNode_inv {m : Mapping} {F : Frag} {s : ExpandSpec} {far : String} {lvl pos : Nat} {a}
    (h : farNode m F s far lvl pos = .ok a) :
    (s.targetMode = .existing ∧ ∃ tl tp tnm tpre, a = some (tl, tp, tnm, tpre) ∧
      ctxLookup F.ctx s.target = .ok (.node tl tp tnm tpre) ∧ tnm.label = far) ∨
    (s.targetMode ≠ .existing ∧ ∃ tnm, a = some (lvl, pos, tnm, "") ∧
      findUnique m.nodes (fun nm => nm.label == far) s!"node mapping for {far}" = .ok tnm) := by
  unfold farNode at h
  split at h
  · rename_i hex
    simp only [bind_ok] at h
    obtain ⟨sl, hsl, h⟩ := h
    split at h
    · rename_i l p nm pre
      simp only [bind_ok, ensure_ok, pure_ok, beq_iff_eq] at h
      obtain ⟨_, hl, rfl⟩ := h
      exact .inl ⟨hex, l, p, nm, pre, rfl, hsl, hl⟩
    · cases h
  · rename_i hex
    simp only [bind_ok, pure_ok] at h
    obtain ⟨nm, hnm, rfl⟩ := h
    exact .inr ⟨hex, nm, rfl, hnm⟩

theorem slot_scoped {ctx : Ctx} {b : String} {sl : Slot} {k w : Nat} (h : ctxSlot ctx b = some sl)
    (hs : ctx.all (fun p => p.2.scoped k w) = true) : sl.scoped k w = true :=
  List.all_eq_true.mp hs _ (ctxSlot_mem h)

theorem checkKeys_ok {l r : List String} {w : String} {u : Unit} (h : checkKeys l r w = .ok u) :
    l ≠ [] ∧ l.length = r.length := by
  simp only [checkKeys, ensure_ok, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, beq_iff_eq] at h
  exact h

theorem nearFarKeys_eq (dir : Direction) (em : EdgeMapping) :
    (match dir with
      | .inbound => (em.targetKey, em.sourceKey)
      | _ => (em.sourceKey, em.targetKey)) = nearFarKeys dir em := by
  cases dir <;> rfl


end CypherLean
