import CypherLean.Proof.ExpandMain

/-!
# Undirected hops

`(a)-[r:R]-(b)` over a table relationship between nodes of one label lowers to
an outgoing hop over `bothEdges`: the relationship table in its outgoing
orientation, then in its incoming orientation without self-loops. Each row
carries the relationship's own identity and properties (`i.<c>`), so the bound
relationship and relationship uniqueness are those of the relationship itself.
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

/-! ## The derived relation of both orientations -/

/-- The row `bothEdges` exposes for relationship row `er` in one orientation. -/
def bothRow (em : EdgeMapping) (near far : List String) (er : Row α) : Row α :=
  lookupCell ((bothNames em).zip (near.map er ++ far.map er ++ (bothCarried em).map er))

theorem lookupCell_zip_map : ∀ (names : List String) (vals : List (Option α)), names.Nodup →
    names.length = vals.length → names.map (lookupCell (names.zip vals)) = vals
  | [], [], _, _ => rfl
  | n :: ns, v :: vs, hnd, hl => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
    refine ⟨by simp [lookupCell], ?_⟩
    have : ns.map (lookupCell ((n, v) :: ns.zip vs)) = ns.map (lookupCell (ns.zip vs)) := by
      apply List.map_congr_left
      intro c hc
      have hne : (n == c) = false := by
        apply beq_false_of_ne; intro h; exact hnd.1 (h ▸ hc)
      simp [lookupCell, List.find?_cons, hne]
    rw [this]; exact lookupCell_zip_map ns vs hnd.2 (by simpa using hl)
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

theorem bothRow_cols {em : EdgeMapping} {near far : List String} (er : Row α) (hnd : (bothNames em).Nodup)
    (hn : near.length = em.sourceKey.length) (hf : far.length = em.targetKey.length) :
    em.sourceKey.map (bothRow em near far er) = near.map er ∧
      em.targetKey.map (bothRow em near far er) = far.map er ∧
      ∀ c ∈ bothCarried em, bothRow em near far er ("i." ++ c) = er c := by
  have h := lookupCell_zip_map (bothNames em) (near.map er ++ far.map er ++ (bothCarried em).map er) hnd
    (by simp [bothNames, hn, hf])
  simp only [bothNames, List.map_append, List.map_map] at h
  obtain ⟨h12, h3⟩ := List.append_inj h (by simp [hn, hf])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [hn])
  refine ⟨h1, h2, fun c hc => ?_⟩
  exact List.map_inj_left.mp h3 c hc

theorem lookupCol_one (S : Stack α) (row : Row α) (c : String) :
    lookupCol (S ++ [[row]]) S.length 0 c = row c := by
  simp [lookupCol]

theorem holdsAll_notLoop (db : Tables α) (S : Stack α) (em : EdgeMapping) (er : Row α)
    (hl : em.sourceKey.length = em.targetKey.length) :
    holdsAll db (S ++ [[er]]) [notLoop em S.length] = !keyEq (em.sourceKey.map er) (em.targetKey.map er) := by
  have hcols : ∀ cs : List String, (cols S.length 0 "" cs).map (evalExpr db (S ++ [[er]]) []) = cs.map er := by
    intro cs
    simp only [cols, List.map_map, Function.comp_def, evalExpr, String.empty_append, lookupCol_one]
  have hk : isTrue (evalExpr db (S ++ [[er]]) []
      (conjE (eqExprs (cols S.length 0 "" em.sourceKey) (cols S.length 0 "" em.targetKey)))) =
      keyEq (em.sourceKey.map er) (em.targetKey.map er) := by
    have holdsAll_eq_all (es : List Sql.Expr) :
        holdsAll db (S ++ [[er]]) es = es.all (fun e => isTrue (evalExpr db (S ++ [[er]]) [] e)) := by
      induction es with
      | nil => rfl
      | cons e es ih => simp [holdsAll, ih]
    rw [isTrue_conjE, ← holdsAll_eq_all, holdsAll_eqExprs _ _ _ _ (by simp [cols, hl]), hcols, hcols]
  simp only [holdsAll, notLoop, evalExpr, evalArms, caseCell, Bool.and_true]
  cases hc : isTrue (evalExpr db (S ++ [[er]]) []
      (conjE (eqExprs (cols S.length 0 "" em.sourceKey) (cols S.length 0 "" em.targetKey)))) <;>
    rw [hc] at hk <;> simp [← hk, Scalar.ofLit_bool, isTrue_ofBool]

theorem evalItems_snd (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ items : List (Sql.Expr × String), (evalItems db T grp items).map (·.2) = items.map fun it => evalExpr db T grp it.1
  | [] => rfl
  | _ :: rest => by simp [evalItems, evalItems_snd db T grp rest]

theorem List.map_fst_zip' {xs : List β} {ys : List γ} {f : β → δ} (h : xs.length = ys.length) :
    (xs.zip ys).map (fun p => f p.1) = xs.map f := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys => simp [ih (by simpa using h)]

theorem evalSelect_branch (db : Tables α) (S : Stack α) (em : EdgeMapping) (near far : List String)
    (filt : List Sql.Expr) (hn : near.length = em.sourceKey.length) (hf : far.length = em.targetKey.length) :
    (evalSelect db S (bothBranch em S.length near far filt)).map (fun row => (bothNames em).zip (row.map (·.2))) =
      ((db em.table).filter fun er => holdsAll db (S ++ [[er]]) filt).map fun er =>
        (bothNames em).zip (near.map er ++ far.map er ++ (bothCarried em).map er) := by
  simp only [bothBranch, evalSelect, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, evalItem, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, if_false,
    List.map_map, List.filter_map]
  apply List.map_congr_left
  intro er _
  simp only [Function.comp, evalItems_snd, List.map_append, List.map_map, evalExpr, lookupCol_one]
  congr 1
  have e1 : ((fun it : Sql.Expr × String => evalExpr db (S ++ [[er]]) [[er]] it.1) ∘
      fun p : String × String => (Sql.Expr.col S.length 0 p.1, p.2)) = fun p => er p.1 := by
    funext p; simp [evalExpr, lookupCol_one]
  have e2 : ((fun it : Sql.Expr × String => evalExpr db (S ++ [[er]]) [[er]] it.1) ∘
      fun c : String => (Sql.Expr.col S.length 0 c, "i." ++ c)) = er := by
    funext c; simp [evalExpr, lookupCol_one]
  rw [e1, e2, List.map_fst_zip' hn, List.map_fst_zip' hf]

theorem evalItem_bothEdges (db : Tables α) (S : Stack α) (lv : Level α) (em : EdgeMapping)
    (hl : em.sourceKey.length = em.targetKey.length) :
    evalItem db S lv (.derived (bothEdges em S.length)) =
      (db em.table).map (bothRow em em.sourceKey em.targetKey) ++
        ((db em.table).filter fun er => !keyEq (em.sourceKey.map er) (em.targetKey.map er)).map
          (bothRow em em.targetKey em.sourceKey) := by
  have hA := evalSelect_branch db S em em.sourceKey em.targetKey [] rfl rfl
  have hB := evalSelect_branch db S em em.targetKey em.sourceKey [notLoop em S.length] hl.symm hl
  simp only [evalItem, bothEdges, evalSelect, List.map_append] at hA hB ⊢
  rw [hA, hB]
  have f1 : (db em.table).filter (fun er => holdsAll db (S ++ [[er]]) []) = db em.table :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  have f2 : (db em.table).filter (fun er => holdsAll db (S ++ [[er]]) [notLoop em S.length]) =
      (db em.table).filter fun er => !keyEq (em.sourceKey.map er) (em.targetKey.map er) :=
    List.filter_congr (fun er _ => holdsAll_notLoop db S em er hl)
  rw [f1, f2]
  simp only [List.map_map]
  rfl

/-! ## Graph side -/

theorem flatMap_filter_ite (p : β → Bool) (f : β → List γ) :
    ∀ l : List β, (l.filter p).flatMap f = l.flatMap fun x => if p x then f x else []
  | [] => rfl
  | x :: xs => by
    by_cases hx : p x <;> simp [List.filter_cons, hx, flatMap_filter_ite p f xs]

theorem expandBoth_node {G : PGraph α} {s : ExpandSpec} {g : BRow α} {n : GNode α} (h : g s.source = .node n) :
    expandBoth G s g = G.edges.flatMap (hopStep G { s with dir := .out } g n) ++
      (G.edges.filter fun e => !(e.srcLabel == e.dstLabel && keyEq e.src e.dst)).flatMap
        (hopStep G { s with dir := .inbound } g n) := by
  unfold expandBoth
  rw [expandRow_node (s := { s with dir := .out }) h, expandRow_node (s := { s with dir := .inbound }) h]
  rfl

theorem expandBoth_null {G : PGraph α} {s : ExpandSpec} {g : BRow α} (h : g s.source = .null) :
    expandBoth G s g = [] := by
  unfold expandBoth
  rw [expandRow_null (s := { s with dir := .out }) h, expandRow_null (s := { s with dir := .inbound }) h]
  rfl

/-- Only the chosen mapping contributes, also among the non-loop relationships. -/
theorem hop_reduce_filter {m : Mapping} {db : Tables α} {s : ExpandSpec} {g : BRow α} {n : GNode α}
    {r : RelMapping} (hu : (relList m).filter (okRel m s n.label) = [r]) (hbound : s.targetMode = .existing → ∀ t, g s.target = .node t → t ∈ (graphOf m db).nodes)
    (p : GEdge α → Bool) :
    ((graphOf m db).edges.filter p).flatMap (hopStep (graphOf m db) s g n) =
      ((relEdges m db r).filter p).flatMap (hopStep (graphOf m db) s g n) := by
  rw [flatMap_filter_ite, flatMap_filter_ite, graphOf_edges, List.flatMap_assoc,
    flatMap_filter_nil (p := okRel m s n.label), hu]
  · simp
  · intro r' _ hok
    apply List.flatMap_eq_nil_iff.mpr
    intro e he
    by_cases hp : p e
    · simp only [hp, if_true]
      cases hc : hopStep (graphOf m db) s g n e with
      | nil => rfl
      | cons x xs =>
        have := hopStep_ok he hbound (by rw [hc]; simp)
        rw [this] at hok; cases hok
    · simp [hp]

/-! ## One orientation -/

theorem cols_eval_pre (db : Tables α) (S : Stack α) (lv ext : Level α) (i : Nat) (row : Row α)
    (h : ext[i]? = some row) (pre : String) (cs : List String) :
    (cols S.length (lv.length + i) pre cs).map (evalExpr db (S ++ [lv ++ ext]) []) = cs.map fun c => row (pre ++ c) := by
  simp only [cols, List.map_map, Function.comp_def, evalExpr]
  apply List.map_congr_left
  intro c _
  exact lookupCol_at S lv ext i row h _

theorem mem_bothCarried_id {em : EdgeMapping} {c : String} (h : c ∈ em.id) : c ∈ bothCarried em := by
  rw [bothCarried, mem_uniqueBy_id]; exact List.mem_append_left _ h

theorem mem_bothCarried_prop {em : EdgeMapping} {p : String × String} (h : p ∈ em.properties) :
    p.2 ∈ bothCarried em := by
  rw [bothCarried, mem_uniqueBy_id]; exact List.mem_append_right _ (List.mem_map.mpr ⟨p, h, rfl⟩)

/-- What an oriented edge row exposes: the endpoint keys in orientation `dir`, and
the relationship's own identity and property columns. -/
def Oriented (em : EdgeMapping) (dir : Direction) (er d : Row α) : Prop :=
  em.sourceKey.map d = (nearFarKeys dir em).1.map er ∧ em.targetKey.map d = (nearFarKeys dir em).2.map er ∧
    ∀ c ∈ bothCarried em, d ("i." ++ c) = er c

section BothHop
variable {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
  {s : ExpandSpec} {dir : Direction} {em : EdgeMapping} {snm : NodeMapping} {sl sp : Nat} {spre : String}
  {F : Frag} {prior : List (RelMapping × List Sql.Expr)} {S : Stack α} {lv : Level α} {g : BRow α}

include hv hlab in
theorem both_cond (hu : (relList m).filter (okRel m { s with dir := dir } snm.label) = [.table em])
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (hkey : snm.key.length = em.sourceKey.length)
    (srow : Row α) (hcols : ∀ c ∈ nodeCols snm, lookupCol (S ++ [lv]) sl sp (spre ++ c) = srow c)
    {er d : Row α} (her : er ∈ db em.table) (hd : Oriented em dir er d) (ext : Level α)
    (hhist : Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db (S ++ [lv ++ d :: ext]) []) = h.id)
      (historyOf g s.history) prior) :
    holdsAll db (S ++ [lv ++ d :: ext]) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
        distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior) =
      (keyEq (snm.key.map srow) ((nearFarKeys dir em).1.map er) && !(historyOf g s.history).contains (edgeOf em er)) := by
  have hem : em ∈ m.edges := by
    have := (okRel_of_filter hu).1
    simpa [relList] using this
  have hc0 : (d :: ext)[0]? = some d := rfl
  have hn := cols_eval_pre db S lv (d :: ext) 0 d hc0 "" em.sourceKey
  have hi := cols_eval_pre db S lv (d :: ext) 0 d hc0 "i." em.id
  simp only [Nat.add_zero, String.empty_append] at hn hi
  have hid : (cols S.length lv.length "i." em.id).map (evalExpr db (S ++ [lv ++ d :: ext]) []) = (edgeOf em er).id := by
    rw [hi]; simp only [edgeOf]
    apply List.map_congr_left; intro c hc; exact hd.2.2 c (mem_bothCarried_id hc)
  have hnear : (em.sourceKey.map fun c => d c) = (nearFarKeys dir em).1.map er := hd.1
  rw [holdsAll_append, holdsAll_eqExprs _ _ _ _ (by simp [nodeKey, cols, hkey]), nodeKey_eval hsc (d :: ext) srow hcols,
    hn, hnear, holdsAll_distinctFrom hv hlab hu ⟨hem, er, her, rfl⟩ hid hhist]

include hv hlab in
theorem both_step_fresh {tnm : NodeMapping}
    (hu : (relList m).filter (okRel m { s with dir := dir } snm.label) = [.table em])
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hkey : snm.key.length = em.sourceKey.length)
    (hfar : em.targetKey.length = tnm.key.length)
    (hprops : (em.properties.map (·.1)).Nodup) (hfresh : s.targetMode ≠ .existing)
    (htnm : m.nodes.filter (fun nm => nm.label == (nearFarLabels dir (.table em)).2) = [tnm])
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g)
    (srow : Row α) (hcols : ∀ c ∈ nodeCols snm, lookupCol (S ++ [lv]) sl sp (spre ++ c) = srow c)
    {er d : Row α} (her : er ∈ db em.table) (hd : Oriented em dir er d) :
    Forall2 (fun g' lv' =>
        Agrees m db ((s.target, .node S.length (lv.length + 1) tnm "") :: bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length ("i." ++ p.2))) (cols S.length lv.length "i." em.id)) g' (S ++ [lv']) ∧
        Closed ((s.target, .node S.length (lv.length + 1) tnm "") :: bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length ("i." ++ p.2))) (cols S.length lv.length "i." em.id)) g')
      (hopStep (graphOf m db) { s with dir := dir } g (nodeOf snm srow) (edgeOf em er))
      (((db tnm.table).map fun tr => lv ++ [d, tr]).filter fun lv' =>
        holdsAll db (S ++ [lv']) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
          distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior ++
          eqExprs (cols S.length lv.length "" em.targetKey) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels)) := by
  have hem : em ∈ m.edges := by
    have := (okRel_of_filter hu).1
    simpa [relList] using this
  have htm : tnm ∈ m.nodes := by
    have : tnm ∈ m.nodes.filter (fun nm => nm.label == (nearFarLabels dir (.table em)).2) := by rw [htnm]; simp
    exact (List.mem_filter.mp this).1
  have hok := okRel_parts (okRel_of_filter hu).2
  have hends := ends_edgeOf dir em er
  rw [hopStep_eq (by exact hok.1) (by rw [hends]; exact hok.2.1), if_neg hfresh, hends]
  dsimp only
  rw [hop_targets htnm ((nearFarKeys dir em).2.map er)]
  have hagT : ∀ tr, Agrees m db F.ctx g (S ++ [lv ++ [d, tr]]) := fun tr =>
    Agrees.grow S lv [d, tr] lv.length (Nat.le_refl _) hFsc hag
  have hcond : ∀ tr, holdsAll db (S ++ [lv ++ [d, tr]])
      (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
        distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior ++
        eqExprs (cols S.length lv.length "" em.targetKey) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels) =
      ((keyEq (snm.key.map srow) ((nearFarKeys dir em).1.map er) &&
          !(historyOf g s.history).contains (edgeOf em er)) &&
        (nodeLabelMatch s.targetLabels (nodeOf tnm tr) && keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr))) := by
    intro tr
    have h0 := cols_eval_pre db S lv [d, tr] 0 d rfl "" em.targetKey
    simp only [Nat.add_zero, String.empty_append] at h0
    have hLabel := holdsAll_labelConds (db := db) (nm := tnm) (ls := s.targetLabels)
      (T := S ++ [lv ++ [d, tr]]) (l := S.length) (p := lv.length + 1) (pre := "") (row := tr)
      (fun c _ => by simpa using lookupCol_at S lv [d, tr] 1 tr rfl c)
      (nodeCanMatch_of_filter htnm hok.2.2)
    rw [holdsAll_append, holdsAll_append, both_cond hv hlab hu hsc hkey srow hcols her hd [tr] (hist_agrees (hagT tr) hcl hprior),
      holdsAll_eqExprs _ _ _ _ (by simp [cols, nodeKey, hfar]), h0, hd.2.1, nodeKey_at db S lv [d, tr] 1 tr rfl, hLabel]
    simp only [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  by_cases hC : (keyEq (snm.key.map srow) ((nearFarKeys dir em).1.map er) &&
      !(historyOf g s.history).contains (edgeOf em er)) = true
  · have hk : (nodeOf snm srow).key = snm.key.map srow := rfl
    rw [hk, if_pos hC, List.filter_map, List.map_map]
    have hpred : ((fun lv' => holdsAll db (S ++ [lv'])
        (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
          distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior ++
          eqExprs (cols S.length lv.length "" em.targetKey) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels)) ∘
        fun tr => lv ++ [d, tr]) = fun tr => nodeLabelMatch s.targetLabels (nodeOf tnm tr) && keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr) := by
      funext tr; simp only [Function.comp, hcond, hC, Bool.true_and]
    rw [hpred]
    apply Forall2.map_same
    intro tr htr
    have htr' := (List.mem_filter.mp htr).1
    have hi := cols_eval_pre db S lv [d, tr] 0 d rfl "i." em.id
    simp only [Nat.add_zero] at hi
    obtain ⟨hA, hCl⟩ := bindHop_agrees (hagT tr) hcl hprior (r := .table em) (e := edgeOf em er)
      (props := em.properties.map fun p => (p.1, .col S.length lv.length ("i." ++ p.2)))
      (id := cols S.length lv.length "i." em.id)
      ⟨hem, er, her, rfl⟩
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := lookupCol_at S lv [d, tr] 0 d rfl ("i." ++ p.2)
        simp only [Nat.add_zero] at this
        simp only [evalExpr, this, hd.2.2 p.2 (mem_bothCarried_prop hp), edgeOf]
        exact (lookupProp_nodup hprops er hp).symm)
      (by
        rw [hi]; simp only [edgeOf]
        apply List.map_congr_left; intro c hc; exact hd.2.2 c (mem_bothCarried_id hc))
    refine ⟨hA.cons s.target (.inl ⟨htm, tr, htr', rfl, fun c _ => ?_⟩), hCl.setB _ _ _⟩
    simpa using lookupCol_at S lv [d, tr] 1 tr rfl c
  · rw [if_neg (by simpa using hC)]
    have : (((db tnm.table).map fun tr => lv ++ [d, tr]).filter fun lv' => holdsAll db (S ++ [lv'])
        (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
          distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior ++
          eqExprs (cols S.length lv.length "" em.targetKey) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro lv' hlv'
      obtain ⟨tr, _, rfl⟩ := List.mem_map.mp hlv'
      rw [hcond]; simp at hC ⊢; intro h1 h2; exact absurd (hC h1) (by simp [h2])
    rw [this]; exact .nil

include hv hlab in
theorem both_step_existing {tl tp : Nat} {tnm : NodeMapping} {tpre : String}
    (hu : (relList m).filter (okRel m { s with dir := dir } snm.label) = [.table em])
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (htgt : ctxSlot F.ctx s.target = some (.node tl tp tnm tpre))
    (htsc : (tl != S.length || decide (tp < lv.length)) = true)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hkey : snm.key.length = em.sourceKey.length)
    (hfar : em.targetKey ≠ [] ∧ em.targetKey.length = tnm.key.length)
    (hprops : (em.properties.map (·.1)).Nodup) (hex : s.targetMode = .existing)
    (htl : tnm.label = (nearFarLabels dir (.table em)).2)
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g)
    (srow : Row α) (hcols : ∀ c ∈ nodeCols snm, lookupCol (S ++ [lv]) sl sp (spre ++ c) = srow c)
    {er d : Row α} (her : er ∈ db em.table) (hd : Oriented em dir er d) :
    Forall2 (fun g' lv' =>
        Agrees m db (bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length ("i." ++ p.2))) (cols S.length lv.length "i." em.id)) g' (S ++ [lv']) ∧
        Closed (bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length ("i." ++ p.2))) (cols S.length lv.length "i." em.id)) g')
      (hopStep (graphOf m db) { s with dir := dir } g (nodeOf snm srow) (edgeOf em er))
      ([lv ++ [d]].filter fun lv' =>
        holdsAll db (S ++ [lv']) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
          distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior ++
          eqExprs (cols S.length lv.length "" em.targetKey) (nodeKey tl tp tnm tpre) ++ labelConds tnm tl tp tpre s.targetLabels)) := by
  have hem : em ∈ m.edges := by
    have := (okRel_of_filter hu).1
    simpa [relList] using this
  have hok := okRel_parts (okRel_of_filter hu).2
  have hends := ends_edgeOf dir em er
  rw [hopStep_eq (by exact hok.1) (by rw [hends]; exact hok.2.1), if_pos hex, hends]
  dsimp only
  have hagT : Agrees m db F.ctx g (S ++ [lv ++ [d]]) := Agrees.grow S lv [d] lv.length (Nat.le_refl _) hFsc hag
  have h0 := cols_eval_pre db S lv [d] 0 d rfl "" em.targetKey
  have hi := cols_eval_pre db S lv [d] 0 d rfl "i." em.id
  simp only [Nat.add_zero, String.empty_append] at h0 hi
  have htk : ∃ (tk : List (Option α)) (labelOK : Bool),
      holdsAll db (S ++ [lv ++ [d]]) (labelConds tnm tl tp tpre s.targetLabels) = labelOK ∧
      (nodeKey tl tp tnm tpre).map (evalExpr db (S ++ [lv ++ [d]]) []) = tk ∧
      (g s.target = .null → keyEq ((nearFarKeys dir em).2.map er) tk = false) ∧
      (∀ t, g s.target = .node t →
        (t.label == (nearFarLabels dir (.table em)).2 && nodeLabelMatch s.targetLabels t &&
          keyEq ((nearFarKeys dir em).2.map er) t.key) = (keyEq ((nearFarKeys dir em).2.map er) tk && labelOK)) := by
    rcases hag s.target _ htgt with ⟨htmem, trow, _, hgt, htc⟩ | ⟨hgt, htc⟩
    · refine ⟨tnm.key.map trow, nodeLabelMatch s.targetLabels (nodeOf tnm trow), ?_, nodeKey_eval htsc [d] trow htc,
        (fun hn => by rw [hgt] at hn; cases hn), fun t ht => ?_⟩
      · apply holdsAll_labelConds _ (nodeCanMatch_of_nodup hlab htmem htl hok.2.2)
        intro c hc
        rw [lookupCol_grow S lv [d] lv.length (Nat.le_refl _) tl tp _ htsc]
        exact htc c hc
      · rw [hgt] at ht; cases ht
        simp only [nodeOf, htl, beq_self_eq_true, Bool.true_and, Bool.and_comm]
    · refine ⟨tnm.key.map fun _ => none, _, rfl, nodeKey_eval_null htsc [d] htc,
        (fun _ => ?_), (fun t ht => by rw [hgt] at ht; cases ht)⟩
      have hn : tnm.key ≠ [] := by
        intro h; rw [h] at hfar; exact hfar.1 (List.eq_nil_of_length_eq_zero hfar.2)
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hn
      exact keyEq_none_right ⟨none, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩
  obtain ⟨tk, labelOK, hLabel, htk1, htkNull, htkNode⟩ := htk
  have hcond : holdsAll db (S ++ [lv ++ [d]])
      (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
        distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior ++
        eqExprs (cols S.length lv.length "" em.targetKey) (nodeKey tl tp tnm tpre) ++ labelConds tnm tl tp tpre s.targetLabels) =
      ((keyEq (snm.key.map srow) ((nearFarKeys dir em).1.map er) &&
          !(historyOf g s.history).contains (edgeOf em er)) &&
        (keyEq ((nearFarKeys dir em).2.map er) tk && labelOK)) := by
    rw [holdsAll_append, holdsAll_append, both_cond hv hlab hu hsc hkey srow hcols her hd [] (hist_agrees hagT hcl hprior),
      holdsAll_eqExprs _ _ _ _ (by simp [cols, nodeKey, hfar.2]), h0, hd.2.1, htk1, hLabel]
    simp only [Bool.and_assoc]
  have hk : (nodeOf snm srow).key = snm.key.map srow := rfl
  rw [hk, List.filter_cons, hcond, List.filter_nil]
  by_cases hC : (keyEq (snm.key.map srow) ((nearFarKeys dir em).1.map er) &&
      !(historyOf g s.history).contains (edgeOf em er)) = true
  · rw [if_pos hC]
    cases hgt : g s.target with
    | null =>
      simp only [hC, htkNull hgt, Bool.false_and, Bool.and_false, Bool.false_eq_true, if_false]
      exact .nil
    | node t =>
      simp only [htkNode t hgt]
      by_cases hK : (keyEq ((nearFarKeys dir em).2.map er) tk && labelOK) = true
      · simp only [hC, hK, Bool.and_self, if_true]
        obtain ⟨hA, hCl⟩ := bindHop_agrees hagT hcl hprior (r := .table em) (e := edgeOf em er)
          (props := em.properties.map fun p => (p.1, .col S.length lv.length ("i." ++ p.2)))
          (id := cols S.length lv.length "i." em.id)
          ⟨hem, er, her, rfl⟩
          (by
            intro q hq
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
            have := lookupCol_at S lv [d] 0 d rfl ("i." ++ p.2)
            simp only [Nat.add_zero] at this
            simp only [evalExpr, this, hd.2.2 p.2 (mem_bothCarried_prop hp), edgeOf]
            exact (lookupProp_nodup hprops er hp).symm)
          (by
            rw [hi]; simp only [edgeOf]
            apply List.map_congr_left; intro c hc; exact hd.2.2 c (mem_bothCarried_id hc))
        exact .cons ⟨hA, hCl⟩ .nil
      · simp only [hC, Bool.true_and, Bool.not_eq_true] at hK ⊢
        simp only [hK, Bool.false_eq_true, if_false]; exact .nil
    | _ =>
      rcases hag s.target _ htgt with ⟨_, _, _, h, _⟩ | ⟨h, _⟩ <;> rw [hgt] at h <;> cases h
  · rw [if_neg (by simpa using hC)]
    simp only [Bool.not_eq_true] at hC
    simp only [hC, Bool.false_and, Bool.false_eq_true, if_false]; exact .nil

theorem oriented_out {em : EdgeMapping} (hnd : (bothNames em).Nodup) (er : Row α) :
    Oriented em .out er (bothRow em em.sourceKey em.targetKey er) :=
  bothRow_cols er hnd rfl rfl

theorem oriented_in {em : EdgeMapping} (hnd : (bothNames em).Nodup)
    (hl : em.sourceKey.length = em.targetKey.length) (er : Row α) :
    Oriented em .inbound er (bothRow em em.targetKey em.sourceKey er) :=
  bothRow_cols er hnd hl.symm hl

theorem relEdges_filter_notLoop {m : Mapping} {db : Tables α} {em : EdgeMapping}
    (hsame : em.sourceLabel = em.targetLabel) :
    (relEdges m db (.table em)).filter (fun e => !(e.srcLabel == e.dstLabel && keyEq e.src e.dst)) =
      ((db em.table).filter fun er => !keyEq (em.sourceKey.map er) (em.targetKey.map er)).map (edgeOf em) := by
  simp only [relEdges, List.filter_map]
  congr 1
  apply List.filter_congr
  intro er _
  simp [edgeOf, hsame]

include hv hlab in
theorem row_both_fresh {tnm : NodeMapping}
    (huOut : (relList m).filter (okRel m { s with dir := .out } snm.label) = [.table em])
    (huIn : (relList m).filter (okRel m { s with dir := .inbound } snm.label) = [.table em])
    (hsame : em.sourceLabel = em.targetLabel)
    (hnd : (bothNames em).Nodup)
    (hl : em.sourceKey.length = em.targetKey.length)
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre))
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hkey : snm.key ≠ [] ∧ snm.key.length = em.sourceKey.length)
    (hfar : em.targetKey.length = tnm.key.length)
    (hprops : (em.properties.map (·.1)).Nodup) (hfresh : s.targetMode ≠ .existing)
    (htnm : m.nodes.filter (fun nm => nm.label == em.targetLabel) = [tnm])
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db ((s.target, .node S.length (lv.length + 1) tnm "") :: bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length ("i." ++ p.2))) (cols S.length lv.length "i." em.id)) g' (S ++ [lv']) ∧
        Closed ((s.target, .node S.length (lv.length + 1) tnm "") :: bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length ("i." ++ p.2))) (cols S.length lv.length "i." em.id)) g')
      (expandBoth (graphOf m db) s g)
      ((evalFroms db S [.item (.derived (bothEdges em S.length)), .item (.table tnm.table)] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
          distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior ++
          eqExprs (cols S.length lv.length "" em.targetKey) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels)) := by
  have hevF : evalFroms db S [.item (.derived (bothEdges em S.length)), .item (.table tnm.table)] [lv] =
      ((db em.table).flatMap fun er => (db tnm.table).map fun tr => lv ++ [bothRow em em.sourceKey em.targetKey er, tr]) ++
      (((db em.table).filter fun er => !keyEq (em.sourceKey.map er) (em.targetKey.map er)).flatMap fun er =>
        (db tnm.table).map fun tr => lv ++ [bothRow em em.targetKey em.sourceKey er, tr]) := by
    simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [evalItem_bothEdges db S lv em hl]
    simp [evalItem, List.flatMap_append, List.flatMap_map, List.map_map, List.append_assoc]
  rw [hevF, List.filter_append, List.filter_flatMap, List.filter_flatMap]
  rcases hag s.source _ hsrc with ⟨_, srow, _, hgs, hcols⟩ | ⟨hnull, hcols⟩
  rotate_left
  · rw [expandBoth_null hnull]
    have hnil : ∀ (l : List (Row α)) (f : Row α → Row α),
        (l.flatMap fun er => ((db tnm.table).map fun tr => lv ++ [f er, tr]).filter fun lv' =>
          holdsAll db (S ++ [lv']) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
            distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior ++
            eqExprs (cols S.length lv.length "" em.targetKey) (nodeKey S.length (lv.length + 1) tnm "") ++ labelConds tnm S.length (lv.length + 1) "" s.targetLabels)) = [] := by
      intro l f
      apply List.flatMap_eq_nil_iff.mpr
      intro er _
      apply List.filter_eq_nil_iff.mpr
      intro lv' hlv'
      obtain ⟨tr, _, rfl⟩ := List.mem_map.mp hlv'
      simp only [List.append_assoc]
      rw [holdsAll_srcNull hsc hcols hkey.1 _ (by simp [cols, hkey.2]) _ [f er, tr]]
      simp
    rw [hnil, hnil]; exact .nil
  rw [expandBoth_node hgs, hop_reduce (n := nodeOf snm srow) huOut (by intro h; exact absurd h hfresh),
    hop_reduce_filter (n := nodeOf snm srow) huIn (by intro h; exact absurd h hfresh),
    relEdges_filter_notLoop hsame]
  simp only [relEdges, List.flatMap_map]
  apply Forall2.append
  · apply Forall2.flatMap_same
    intro er her
    exact both_step_fresh hv hlab huOut hsc hFsc hkey.2 hfar hprops hfresh htnm hprior hag hcl srow hcols her
      (oriented_out hnd er)
  · apply Forall2.flatMap_same
    intro er her
    have htnm' : m.nodes.filter (fun nm => nm.label == (nearFarLabels .inbound (.table em)).2) = [tnm] := by
      simpa [nearFarLabels, RelMapping.ends, hsame] using htnm
    exact both_step_fresh hv hlab huIn hsc hFsc hkey.2 hfar hprops hfresh htnm' hprior hag hcl srow hcols
      (List.mem_filter.mp her).1 (oriented_in hnd hl er)

include hv hlab in
theorem row_both_existing {tl tp : Nat} {tnm : NodeMapping} {tpre : String}
    (huOut : (relList m).filter (okRel m { s with dir := .out } snm.label) = [.table em])
    (huIn : (relList m).filter (okRel m { s with dir := .inbound } snm.label) = [.table em])
    (hsame : em.sourceLabel = em.targetLabel)
    (hnd : (bothNames em).Nodup)
    (hl : em.sourceKey.length = em.targetKey.length)
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre))
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (htgt : ctxSlot F.ctx s.target = some (.node tl tp tnm tpre))
    (htsc : (tl != S.length || decide (tp < lv.length)) = true)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hkey : snm.key ≠ [] ∧ snm.key.length = em.sourceKey.length)
    (hfar : em.targetKey ≠ [] ∧ em.targetKey.length = tnm.key.length)
    (hprops : (em.properties.map (·.1)).Nodup) (hex : s.targetMode = .existing)
    (htl : tnm.label = em.targetLabel)
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db (bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length ("i." ++ p.2))) (cols S.length lv.length "i." em.id)) g' (S ++ [lv']) ∧
        Closed (bindHop s F.ctx prior (.table em)
          (em.properties.map fun p => (p.1, .col S.length lv.length ("i." ++ p.2))) (cols S.length lv.length "i." em.id)) g')
      (expandBoth (graphOf m db) s g)
      ((evalFroms db S [.item (.derived (bothEdges em S.length))] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
          distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior ++
          eqExprs (cols S.length lv.length "" em.targetKey) (nodeKey tl tp tnm tpre) ++ labelConds tnm tl tp tpre s.targetLabels)) := by
  have hevF : evalFroms db S [.item (.derived (bothEdges em S.length))] [lv] =
      ((db em.table).flatMap fun er => [lv ++ [bothRow em em.sourceKey em.targetKey er]]) ++
      (((db em.table).filter fun er => !keyEq (em.sourceKey.map er) (em.targetKey.map er)).flatMap fun er =>
        [lv ++ [bothRow em em.targetKey em.sourceKey er]]) := by
    simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [evalItem_bothEdges db S lv em hl]
    simp [List.map_append, List.map_map, List.map_eq_flatMap, List.flatMap_append, List.flatMap_assoc]
  rw [hevF, List.filter_append, List.filter_flatMap, List.filter_flatMap]
  rcases hag s.source _ hsrc with ⟨_, srow, _, hgs, hcols⟩ | ⟨hnull, hcols⟩
  rotate_left
  · rw [expandBoth_null hnull]
    have hnil : ∀ (l : List (Row α)) (f : Row α → Row α),
        (l.flatMap fun er => [lv ++ [f er]].filter fun lv' =>
          holdsAll db (S ++ [lv']) (eqExprs (nodeKey sl sp snm spre) (cols S.length lv.length "" em.sourceKey) ++
            distinctFrom (.table em) (cols S.length lv.length "i." em.id) prior ++
            eqExprs (cols S.length lv.length "" em.targetKey) (nodeKey tl tp tnm tpre) ++ labelConds tnm tl tp tpre s.targetLabels)) = [] := by
      intro l f
      apply List.flatMap_eq_nil_iff.mpr
      intro er _
      apply List.filter_eq_nil_iff.mpr
      intro lv' hlv'
      simp only [List.mem_singleton] at hlv'; subst hlv'
      simp only [List.append_assoc]
      rw [holdsAll_srcNull hsc hcols hkey.1 _ (by simp [cols, hkey.2]) _ [f er]]
      simp
    rw [hnil, hnil]; exact .nil
  have hbound : ∀ t, g s.target = .node t → t ∈ (graphOf m db).nodes := by
    intro t ht
    exact SlotAgrees.node_mem (ht ▸ hag s.target _ htgt)
  rw [expandBoth_node hgs, hop_reduce (n := nodeOf snm srow) huOut (fun _ => hbound),
    hop_reduce_filter (n := nodeOf snm srow) huIn (fun _ => hbound), relEdges_filter_notLoop hsame]
  simp only [relEdges, List.flatMap_map]
  apply Forall2.append
  · apply Forall2.flatMap_same
    intro er her
    exact both_step_existing hv hlab huOut hsc htgt htsc hFsc hkey.2 hfar hprops hex htl hprior hag hcl srow hcols her
      (oriented_out hnd er)
  · apply Forall2.flatMap_same
    intro er her
    have htl' : tnm.label = (nearFarLabels .inbound (.table em)).2 := by
      simpa [nearFarLabels, RelMapping.ends, hsame] using htl
    exact both_step_existing hv hlab huIn hsc htgt htsc hFsc hkey.2 hfar hprops hex htl' hprior hag hcl srow hcols
      (List.mem_filter.mp her).1 (oriented_in hnd hl er)

end BothHop

theorem expandSupported_false_of_both {s : ExpandSpec} (h : expandBothSupported s = true) :
    expandSupported s = false := by
  simp only [expandBothSupported, Bool.and_eq_true, beq_iff_eq] at h
  simp [expandSupported, h.1.1.1.1.1]

theorem sim_both {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat} {octx : Ctx} {input : Node}
    {F F' : Frag} {s : ExpandSpec} (hboth : expandBothSupported s = true)
    (ih : Sim m db lvl base octx input F) (h : lowerBothHop m lvl base F s = .ok F') :
    Sim m db lvl base octx (.graphExpand s input) F' := by
  unfold lowerBothHop at h
  simp only [bind_ok, ensure_ok] at h
  obtain ⟨_, hsc, _, hlab, sl, hsrc, h⟩ := h
  cases sl with
  | node sl sp snm spre =>
    simp only [bind_ok] at h
    obtain ⟨r₁, hr₁, h⟩ := h
    cases r₁ with
    | computed => cases h
    | table em =>
      simp only [bind_ok, ensure_ok] at h
      obtain ⟨r₂, hr₂, _, hr2eq, _, hsame, _, hnd, _, hl, prior, hprior, a, hfar, h⟩ := h
      have hr2eq' : r₂ = .table em := of_decide_eq_true hr2eq
      subst hr2eq'
      have huOut := relMapping_filter hr₁
      have huIn := relMapping_filter hr₂
      have hsame' : em.sourceLabel = em.targetLabel := beq_iff_eq.mp hsame
      have hnd' : (bothNames em).Nodup := of_decide_eq_true hnd
      have hl' : em.sourceKey.length = em.targetKey.length := beq_iff_eq.mp hl
      have hlab' : (m.nodes.map (·.label)).Nodup := of_decide_eq_true hlab
      have heval : ∀ r, eval (graphOf m db) (.graphExpand s input) r =
          (eval (graphOf m db) input r).map (·.flatMap (expandBoth (graphOf m db) s)) := by
        intro r; simp [eval, expandSupported_false_of_both hboth, hboth]
      obtain ⟨hsc1, hsc2⟩ := Frag.scoped_parts hsc
      have hsrc' := ctxLookup_ok hsrc
      rcases farNode_inv hfar with ⟨hex, tl, tp, tnm, tpre, rfl, htgt, htl⟩ | ⟨hfresh, tnm, rfl, htnm⟩
      · simp only [bind_ok, ensure_ok, pure_ok] at h
        obtain ⟨_, hk1, _, hk2, _, hpr, rfl⟩ := h
        have hfr : (s.targetMode != .existing) = false := by simp [hex]
        simp only [hfr, Bool.false_eq_true, if_false, List.append_nil]
        apply sim_of_rows _ ih hsc heval
        intro S lv g hS hlv hg hgc
        subst hS
        rw [← hlv]
        exact row_both_existing hv hlab' huOut huIn hsame' hnd' hl' hsrc'
          (by have := slot_scoped hsrc' hsc2; rwa [hlv]) (ctxLookup_ok htgt)
          (by have := slot_scoped (ctxLookup_ok htgt) hsc2; rwa [hlv]) (by rwa [hlv])
          (checkKeys_ok hk1) ⟨(checkKeys_ok hk2).1, (checkKeys_ok hk2).2⟩ (by simpa using hpr) hex htl hprior hg hgc
      · simp only [bind_ok, ensure_ok, pure_ok] at h
        obtain ⟨_, hk1, _, hk2, _, hpr, rfl⟩ := h
        have hfr : (s.targetMode != .existing) = true := by simpa using hfresh
        simp only [hfr, if_true]
        rw [List.append_assoc F.froms, List.singleton_append]
        apply sim_of_rows _ ih hsc heval
        intro S lv g hS hlv hg hgc
        subst hS
        rw [← hlv]
        exact row_both_fresh hv hlab' huOut huIn hsame' hnd' hl' hsrc'
          (by have := slot_scoped hsrc' hsc2; rwa [hlv]) (by rwa [hlv])
          (checkKeys_ok hk1) (checkKeys_ok hk2).2 (by simpa using hpr) hfresh (findUnique_filter htnm) hprior hg hgc
  | _ => cases h

/-! ## Bounded undirected variable-length hops -/

section BothVarHop
variable {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
  {s : ExpandSpec} {em : EdgeMapping} {tnm : NodeMapping}

include hv hlab in
theorem bothWalkConds_eval {dir : Direction}
    (hu : (relList m).filter (okRel m { s with dir := dir } nl) = [.table em])
    {T : Stack α} {sl sp : Nat} {nm : NodeMapping} {pre : String} {nr er d tr : Row α}
    {used : List (GEdge α)} {prior : List (RelMapping × List Sql.Expr)}
    (hsl : sl < T.length) (hnk : nm.key.length = em.sourceKey.length) (hfk : em.targetKey.length = tnm.key.length)
    (hcols : ∀ c ∈ nodeCols nm, lookupCol T sl sp (pre ++ c) = nr c)
    (hprior : Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db T []) = h.id) used prior)
    (hpb : (prior.all fun p => p.2.all (·.levelsBelow T.length)) = true)
    (her : er ∈ db em.table) (hd : Oriented em dir er d) (ext : Level α) :
    holdsAll db (T ++ [d :: tr :: ext]) (bothWalkConds em tnm T.length sl sp nm pre prior) =
      ((keyEq (nm.key.map nr) ((nearFarKeys dir em).1.map er) &&
        keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr)) && !used.contains (edgeOf em er)) := by
  have hem : em ∈ m.edges := by
    have := (okRel_of_filter hu).1
    simpa [relList] using this
  have h1 : (nodeKey sl sp nm pre).map (evalExpr db (T ++ [d :: tr :: ext]) []) = nm.key.map nr := by
    simp only [nodeKey, List.map_map, Function.comp_def, evalExpr]
    apply List.map_congr_left
    intro c hc
    rw [lookupCol_push' _ _ hsl, hcols c (mem_nodeCols_key hc)]
  have h2 := cols_eval_pre db T [] (d :: tr :: ext) 0 d rfl "" em.sourceKey
  have h3 := cols_eval_pre db T [] (d :: tr :: ext) 0 d rfl "" em.targetKey
  have hi := cols_eval_pre db T [] (d :: tr :: ext) 0 d rfl "i." em.id
  simp only [List.length_nil, Nat.zero_add, List.nil_append, String.empty_append] at h2 h3 hi
  have h4 : (nodeKey T.length 1 tnm "").map (evalExpr db (T ++ [d :: tr :: ext]) []) = tnm.key.map tr := by
    simpa [List.nil_append] using nodeKey_at db T [] (d :: tr :: ext) 1 tr rfl tnm
  have hid : (cols T.length 0 "i." em.id).map (evalExpr db (T ++ [d :: tr :: ext]) []) = (edgeOf em er).id := by
    rw [hi]; simp only [edgeOf]
    apply List.map_congr_left; intro c hc; exact hd.2.2 c (mem_bothCarried_id hc)
  have hp' : Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db (T ++ [d :: tr :: ext]) []) = h.id)
      used prior := by
    have hpAll := List.all_eq_true.mp hpb
    refine hprior.imp_mem fun h p hm ⟨hf, he⟩ => ⟨hf, ?_⟩
    rw [← he]
    apply List.map_congr_left
    intro e he'
    exact levelsBelow_push db T _ e (List.all_eq_true.mp (hpAll p hm) e he')
  simp only [bothWalkConds]
  rw [holdsAll_append, holdsAll_append, holdsAll_eqExprs _ _ _ _ (by simp [nodeKey, cols, hnk]), h1, h2, hd.1,
    holdsAll_eqExprs _ _ _ _ (by simp [cols, nodeKey, hfk]), h3, hd.2.1, h4,
    holdsAll_distinctFrom hv hlab hu ⟨hem, er, her, rfl⟩ hid hp']

include hv hlab in
theorem both_walk_step (huOut : (relList m).filter (okRel m { s with dir := .out } nl) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hsame : em.sourceLabel = em.targetLabel)
    (htnm : m.nodes.filter (fun x => x.label == em.targetLabel) = [tnm])
    (k : Nat) (nm : NodeMapping) (nr : Row α) (used : List (GEdge α)) (hnl : nm.label = em.sourceLabel) :
    walksFromBoth (graphOf m db) s (k + 1) (nodeOf nm nr) used =
      ((db em.table).flatMap fun er =>
        if keyEq (nm.key.map nr) (em.sourceKey.map er) && !used.contains (edgeOf em er) then
          ((db tnm.table).filter fun tr => keyEq (em.targetKey.map er) (tnm.key.map tr)).flatMap fun tr =>
            (walksFromBoth (graphOf m db) s k (nodeOf tnm tr) (used ++ [edgeOf em er])).map
              fun w => (edgeOf em er :: w.1, w.2)
        else []) ++
      (((db em.table).filter fun er => !keyEq (em.sourceKey.map er) (em.targetKey.map er)).flatMap fun er =>
        if keyEq (nm.key.map nr) (em.targetKey.map er) && !used.contains (edgeOf em er) then
          ((db tnm.table).filter fun tr => keyEq (em.sourceKey.map er) (tnm.key.map tr)).flatMap fun tr =>
            (walksFromBoth (graphOf m db) s k (nodeOf tnm tr) (used ++ [edgeOf em er])).map
              fun w => (edgeOf em er :: w.1, w.2)
        else []) := by
  have hk1 : labelMatch s.relTypes em.relationship = true := by
    have := (okRel_parts (okRel_of_filter huOut).2).1
    simpa [RelMapping.type] using this
  have htl : tnm.label = em.targetLabel := by
    have : tnm ∈ m.nodes.filter (fun x => x.label == em.targetLabel) := by rw [htnm]; simp
    simpa using (List.mem_filter.mp this).2
  have h1 : (graphOf m db).edges.flatMap (fun e =>
      if labelMatch s.relTypes e.type && e.srcLabel == (nodeOf nm nr).label &&
          keyEq (nodeOf nm nr).key e.src && !used.contains e then
        ((graphOf m db).nodes.filter fun x => x.label == e.dstLabel && keyEq e.dst x.key).flatMap
          fun x => (walksFromBoth (graphOf m db) s k x (used ++ [e])).map fun w => (e :: w.1, w.2)
      else []) =
      (db em.table).flatMap fun er =>
        if keyEq (nm.key.map nr) (em.sourceKey.map er) && !used.contains (edgeOf em er) then
          ((db tnm.table).filter fun tr => keyEq (em.targetKey.map er) (tnm.key.map tr)).flatMap fun tr =>
            (walksFromBoth (graphOf m db) s k (nodeOf tnm tr) (used ++ [edgeOf em er])).map
              fun w => (edgeOf em er :: w.1, w.2)
        else [] := by
    rw [walk_edges hT (fun e he => by simp [he])]
    apply flatMap_congr'
    intro er _
    simp only [edgeOf, nodeOf, hk1, hnl, beq_self_eq_true, Bool.true_and]
    split
    · rw [nodes_far htnm, List.flatMap_map]; rfl
    · rfl
  have h2 : (dropLoops (graphOf m db)).edges.flatMap (fun e =>
      if labelMatch s.relTypes e.type && e.dstLabel == (nodeOf nm nr).label &&
          keyEq (nodeOf nm nr).key e.dst && !used.contains e then
        ((graphOf m db).nodes.filter fun x => x.label == e.srcLabel && keyEq e.src x.key).flatMap
          fun x => (walksFromBoth (graphOf m db) s k x (used ++ [e])).map fun w => (e :: w.1, w.2)
      else []) =
      ((db em.table).filter fun er => !keyEq (em.sourceKey.map er) (em.targetKey.map er)).flatMap fun er =>
        if keyEq (nm.key.map nr) (em.targetKey.map er) && !used.contains (edgeOf em er) then
          ((db tnm.table).filter fun tr => keyEq (em.sourceKey.map er) (tnm.key.map tr)).flatMap fun tr =>
            (walksFromBoth (graphOf m db) s k (nodeOf tnm tr) (used ++ [edgeOf em er])).map
              fun w => (edgeOf em er :: w.1, w.2)
        else [] := by
    simp only [dropLoops]
    rw [flatMap_filter_ite, walk_edges hT (fun e he => by by_cases hp : !(e.srcLabel == e.dstLabel && keyEq e.src e.dst) <;> simp [hp, he]),
      ← flatMap_filter_ite]
    have hfilt' : (db em.table).filter (fun er => !((edgeOf em er).srcLabel == (edgeOf em er).dstLabel &&
        keyEq (edgeOf em er).src (edgeOf em er).dst)) =
        (db em.table).filter fun er => !keyEq (em.sourceKey.map er) (em.targetKey.map er) := by
      apply List.filter_congr; intro er _; simp [edgeOf, hsame]
    rw [hfilt']
    apply flatMap_congr'
    intro er _
    simp only [edgeOf, nodeOf, hk1, hnl, hsame, beq_self_eq_true, Bool.true_and]
    split
    · rw [nodes_far htnm, List.flatMap_map]; rfl
    · rfl
  simp only [walksFromBoth]
  rw [h1, h2]

include hv hlab in
theorem both_walk_sim (huOut : (relList m).filter (okRel m { s with dir := .out } nl) = [.table em])
    (huIn : (relList m).filter (okRel m { s with dir := .inbound } nl) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hsame : em.sourceLabel = em.targetLabel)
    (hnd : (bothNames em).Nodup)
    (hl : em.sourceKey.length = em.targetKey.length)
    (htnm : m.nodes.filter (fun x => x.label == em.targetLabel) = [tnm])
    (hfk : em.targetKey.length = tnm.key.length)
    (hsk_t : tnm.key.length = em.sourceKey.length) :
    ∀ (k : Nat) (T : Stack α) (sl sp : Nat) (nm : NodeMapping) (pre : String) (nr : Row α)
      (used : List (GEdge α)) (prior : List (RelMapping × List Sql.Expr)),
      sl < T.length → nm.key.length = em.sourceKey.length → nm.label = em.sourceLabel →
      (∀ c ∈ nodeCols nm, lookupCol T sl sp (pre ++ c) = nr c) →
      Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db T []) = h.id) used prior →
      (prior.all fun p => p.2.all (·.levelsBelow T.length)) = true →
      Forall2 (WalkRow db tnm) (walksFromBoth (graphOf m db) s (k + 1) (nodeOf nm nr) used)
        (evalSelect db T (bothWalkQ em tnm k T.length sl sp nm pre prior)) := by
  have hem : em ∈ m.edges := by
    have := (okRel_of_filter huOut).1
    simpa [relList] using this
  have htl : tnm.label = em.sourceLabel := by
    have : tnm ∈ m.nodes.filter (fun x => x.label == em.targetLabel) := by rw [htnm]; simp
    have h' : tnm.label = em.targetLabel := by simpa using (List.mem_filter.mp this).2
    rw [h', hsame]
  intro k
  induction k with
  | zero =>
    intro T sl sp nm pre nr used prior hsl hnk hnl hcols hprior hpb
    rw [both_walk_step hv hlab huOut hT hsame htnm 0 nm nr used hnl]
    simp only [bothWalkQ]
    rw [walk_rows_eq]
    have hev : evalFroms db T [.item (.derived (bothEdges em T.length)), .item (.table tnm.table)] [[]] =
        ((db em.table).flatMap fun er => (db tnm.table).map fun tr => [bothRow em em.sourceKey em.targetKey er, tr]) ++
        (((db em.table).filter fun er => !keyEq (em.sourceKey.map er) (em.targetKey.map er)).flatMap fun er =>
          (db tnm.table).map fun tr => [bothRow em em.targetKey em.sourceKey er, tr]) := by
      simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [evalItem_bothEdges db T [] em hl]
      simp [evalItem, List.flatMap_append, List.flatMap_map, List.map_map]
    rw [hev, List.filter_append, List.map_append, List.filter_flatMap, List.map_flatMap,
      List.filter_flatMap, List.map_flatMap]
    have hdir_step : ∀ (dir : Direction) (hu : (relList m).filter (okRel m { s with dir := dir } nl) = [.table em])
        (er d : Row α), er ∈ db em.table → Oriented em dir er d →
        Forall2 (WalkRow db tnm)
          (if keyEq (nm.key.map nr) ((nearFarKeys dir em).1.map er) && !used.contains (edgeOf em er) then
            ((db tnm.table).filter fun tr => keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr)).flatMap fun tr =>
              (walksFromBoth (graphOf m db) s 0 (nodeOf tnm tr) (used ++ [edgeOf em er])).map
                fun w => (edgeOf em er :: w.1, w.2)
          else [])
          ((((db tnm.table).map fun tr => [d, tr]).filter fun lv =>
              holdsAll db (T ++ [lv]) (bothWalkConds em tnm T.length sl sp nm pre prior)).map fun lv =>
            evalItems db (T ++ [lv]) [lv] ((nodeCols tnm).map fun c => (.col T.length 1 c, "t." ++ c))) := by
      intro dir hu er d her hd
      rw [List.filter_map, List.map_map]
      have hc : ∀ tr, ((fun lv => holdsAll db (T ++ [lv]) (bothWalkConds em tnm T.length sl sp nm pre prior)) ∘
          fun tr => [d, tr]) tr = ((keyEq (nm.key.map nr) ((nearFarKeys dir em).1.map er) &&
            keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr)) && !used.contains (edgeOf em er)) := fun tr =>
        bothWalkConds_eval hv hlab hu hsl hnk hfk hcols hprior hpb her hd []
      rw [List.filter_congr (fun tr _ => hc tr)]
      by_cases hC : (keyEq (nm.key.map nr) ((nearFarKeys dir em).1.map er) && !used.contains (edgeOf em er)) = true
      · rw [if_pos hC]
        simp only [walksFromBoth, List.map_cons, List.map_nil]
        rw [flatMap_single_eq_map]
        have : ((db tnm.table).filter fun tr => (keyEq (nm.key.map nr) ((nearFarKeys dir em).1.map er) &&
            keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr)) && !used.contains (edgeOf em er)) =
            (db tnm.table).filter fun tr => keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr) := by
          apply List.filter_congr; intro tr _
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
          rw [hC.1, hC.2]; simp
        rw [this]
        apply Forall2.map_same
        intro tr htr
        refine ⟨tr, (List.mem_filter.mp htr).1, rfl, fun c hc => ?_⟩
        simp only [Function.comp]
        rw [walk_out db _ _ tnm _ (fun _ => rfl) c hc]
        simp [evalExpr, lookupCol]
      · rw [if_neg hC]
        have : ((db tnm.table).filter fun tr => (keyEq (nm.key.map nr) ((nearFarKeys dir em).1.map er) &&
            keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr)) && !used.contains (edgeOf em er)) = [] := by
          apply List.filter_eq_nil_iff.mpr; intro tr _ h
          apply hC
          simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.2⟩
        rw [this]; exact .nil
    apply Forall2.append
    · apply Forall2.flatMap_same; intro er her
      exact hdir_step .out huOut er _ her (oriented_out hnd er)
    · apply Forall2.flatMap_same; intro er her
      exact hdir_step .inbound huIn er _ (List.mem_filter.mp her).1 (oriented_in hnd hl er)
  | succ k ih =>
    intro T sl sp nm pre nr used prior hsl hnk hnl hcols hprior hpb
    rw [both_walk_step hv hlab huOut hT hsame htnm (k + 1) nm nr used hnl]
    simp only [bothWalkQ]
    rw [walk_rows_eq]
    have hev : evalFroms db T [.item (.derived (bothEdges em T.length)), .item (.table tnm.table),
        .item (.lateral (bothWalkQ em tnm k (T.length + 1) T.length 1 tnm ""
          (prior ++ [(.table em, cols T.length 0 "i." em.id)])))] [[]] =
        ((db em.table).flatMap fun er => (db tnm.table).flatMap fun tr =>
          (evalSelect db (T ++ [[bothRow em em.sourceKey em.targetKey er, tr]])
            (bothWalkQ em tnm k (T.length + 1) T.length 1 tnm "" (prior ++ [(.table em, cols T.length 0 "i." em.id)]))).map
            fun row => [bothRow em em.sourceKey em.targetKey er, tr, lookupCell row]) ++
        (((db em.table).filter fun er => !keyEq (em.sourceKey.map er) (em.targetKey.map er)).flatMap fun er =>
          (db tnm.table).flatMap fun tr =>
          (evalSelect db (T ++ [[bothRow em em.targetKey em.sourceKey er, tr]])
            (bothWalkQ em tnm k (T.length + 1) T.length 1 tnm "" (prior ++ [(.table em, cols T.length 0 "i." em.id)]))).map
            fun row => [bothRow em em.targetKey em.sourceKey er, tr, lookupCell row]) := by
      simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [evalItem_bothEdges db T [] em hl]
      simp [evalItem, List.flatMap_append, List.flatMap_map, List.map_map, List.flatMap_assoc, List.map_flatMap]
      rfl
    rw [hev, List.filter_append, List.map_append, List.filter_flatMap, List.map_flatMap,
      List.filter_flatMap, List.map_flatMap]
    have hdir_step : ∀ (dir : Direction) (hu : (relList m).filter (okRel m { s with dir := dir } nl) = [.table em])
        (er d : Row α), er ∈ db em.table → Oriented em dir er d →
        Forall2 (WalkRow db tnm)
          (if keyEq (nm.key.map nr) ((nearFarKeys dir em).1.map er) && !used.contains (edgeOf em er) then
            ((db tnm.table).filter fun tr => keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr)).flatMap fun tr =>
              (walksFromBoth (graphOf m db) s (k + 1) (nodeOf tnm tr) (used ++ [edgeOf em er])).map
                fun w => (edgeOf em er :: w.1, w.2)
          else [])
          ((((db tnm.table).flatMap fun tr =>
              (evalSelect db (T ++ [[d, tr]]) (bothWalkQ em tnm k (T.length + 1) T.length 1 tnm ""
                (prior ++ [(.table em, cols T.length 0 "i." em.id)]))).map fun row => [d, tr, lookupCell row]).filter
              fun lv => holdsAll db (T ++ [lv]) (bothWalkConds em tnm T.length sl sp nm pre prior)).map fun lv =>
            evalItems db (T ++ [lv]) [lv] ((nodeCols tnm).map fun c => (.col T.length 2 ("t." ++ c), "t." ++ c))) := by
      intro dir hu er d her hd
      rw [List.filter_flatMap, List.map_flatMap]
      have hc : ∀ tr row, holdsAll db (T ++ [[d, tr, lookupCell row]])
          (bothWalkConds em tnm T.length sl sp nm pre prior) =
          ((keyEq (nm.key.map nr) ((nearFarKeys dir em).1.map er) &&
            keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr)) && !used.contains (edgeOf em er)) := fun tr row =>
        bothWalkConds_eval hv hlab hu hsl hnk hfk hcols hprior hpb her hd [lookupCell row]
      split
      · rename_i hC
        rw [flatMap_filter']
        apply Forall2.flatMap_same
        intro tr htr
        rw [List.filter_map, List.map_map]
        have hf : ((fun lv => holdsAll db (T ++ [lv]) (bothWalkConds em tnm T.length sl sp nm pre prior)) ∘
            fun row => [d, tr, lookupCell row]) = fun _ => keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr) := by
          funext row
          simp only [Function.comp, hc]
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
          rw [hC.1, hC.2]; simp
        rw [hf]
        by_cases hK : keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr) = true
        · rw [if_pos hK, List.filter_eq_self.mpr (fun _ _ => hK)]
          have hp_next : Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db (T ++ [[d, tr]]) []) = h.id)
              (used ++ [edgeOf em er]) (prior ++ [(.table em, cols T.length 0 "i." em.id)]) := by
            have hpAll := List.all_eq_true.mp hpb
            apply Forall2.append
            · refine hprior.imp_mem fun h p hm ⟨hf, he⟩ => ⟨hf, ?_⟩
              rw [← he]
              apply List.map_congr_left
              intro e he'
              exact levelsBelow_push db T _ e (List.all_eq_true.mp (hpAll p hm) e he')
            · refine Forall2.cons ⟨⟨hem, er, her, rfl⟩, ?_⟩ Forall2.nil
              have hi := cols_eval_pre db T [] [d, tr] 0 d rfl "i." em.id
              simp only [List.length_nil, Nat.zero_add, List.nil_append] at hi
              rw [hi]; simp only [edgeOf]
              apply List.map_congr_left; intro c hc; exact hd.2.2 c (mem_bothCarried_id hc)
          have hpb_next : ((prior ++ [(RelMapping.table em, cols T.length 0 "i." em.id)]).all fun p =>
              p.2.all (·.levelsBelow (T ++ [[d, tr]]).length)) = true := by
            simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, List.length_append,
              List.length_singleton, Bool.and_eq_true]
            refine ⟨?_, ?_⟩
            · rw [List.all_eq_true]; intro p hp; rw [List.all_eq_true]; intro e he
              exact levelsBelow_mono e (Nat.le_succ _) (List.all_eq_true.mp (List.all_eq_true.mp hpb p hp) e he)
            · rw [List.all_eq_true]; intro e he
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp he
              simp [Sql.Expr.levelsBelow]
          have hrec := ih (T ++ [[d, tr]]) T.length 1 tnm "" tr (used ++ [edgeOf em er])
            (prior ++ [(.table em, cols T.length 0 "i." em.id)])
            (by simp) hsk_t htl (fun c _ => by simp [lookupCol]) hp_next hpb_next
          simp only [List.length_append, List.length_singleton] at hrec
          exact hrec.map (f := fun w => (edgeOf em er :: w.1, w.2))
            (g := (fun lv => evalItems db (T ++ [lv]) [lv] ((nodeCols tnm).map fun c => (.col T.length 2 ("t." ++ c), "t." ++ c))) ∘
              fun row => [d, tr, lookupCell row])
            (R' := WalkRow db tnm) (fun w row ⟨r', hr', hwn, hrc⟩ => by
              refine ⟨r', hr', hwn, fun c hc => ?_⟩
              simp only [Function.comp]
              rw [walk_out db _ _ tnm _ (fun _ => rfl) c hc]
              simpa [evalExpr, lookupCol] using hrc c hc)
        · rw [if_neg hK]
          have : (evalSelect db (T ++ [[d, tr]]) (bothWalkQ em tnm k (T.length + 1) T.length 1 tnm ""
              (prior ++ [(.table em, cols T.length 0 "i." em.id)]))).filter
              (fun _ => keyEq ((nearFarKeys dir em).2.map er) (tnm.key.map tr)) = [] :=
            List.filter_eq_nil_iff.mpr fun _ _ => hK
          rw [this]; exact .nil
      · rename_i hC
        have : ((db tnm.table).flatMap fun tr =>
            (((evalSelect db (T ++ [[d, tr]]) (bothWalkQ em tnm k (T.length + 1) T.length 1 tnm ""
              (prior ++ [(.table em, cols T.length 0 "i." em.id)]))).map fun row => [d, tr, lookupCell row]).filter
            fun lv => holdsAll db (T ++ [lv]) (bothWalkConds em tnm T.length sl sp nm pre prior)).map fun lv =>
              evalItems db (T ++ [lv]) [lv] ((nodeCols tnm).map fun c => (.col T.length 2 ("t." ++ c), "t." ++ c))) = [] := by
          apply List.flatMap_eq_nil_iff.mpr; intro tr _
          rw [List.map_eq_nil_iff]
          apply List.filter_eq_nil_iff.mpr; intro lv hlv
          obtain ⟨row, _, rfl⟩ := List.mem_map.mp hlv
          rw [hc]; intro h; apply hC
          simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.2⟩
        rw [this]; exact .nil
    apply Forall2.append
    · apply Forall2.flatMap_same; intro er her
      exact hdir_step .out huOut er _ her (oriented_out hnd er)
    · apply Forall2.flatMap_same; intro er her
      exact hdir_step .inbound huIn er _ (List.mem_filter.mp her).1 (oriented_in hnd hl er)

theorem bothWalkQ_names (db : Tables α) (T : Stack α) (em : EdgeMapping) (tnm : NodeMapping)
    (k sl sp : Nat) (nm : NodeMapping) (pre : String) (prior : List (RelMapping × List Sql.Expr))
    (row : OutRow α) (hr : row ∈ evalSelect db T (bothWalkQ em tnm k T.length sl sp nm pre prior)) :
    ((nodeCols tnm).map ("t." ++ ·)).zip (row.map (·.2)) = row := by
  cases k with
  | zero =>
    simp only [bothWalkQ] at hr
    rw [walk_rows_eq] at hr
    obtain ⟨lv, _, rfl⟩ := List.mem_map.mp hr
    rw [evalItems_eq, List.map_map, List.map_map, zip_map_self, List.map_map]; rfl
  | succ k =>
    simp only [bothWalkQ] at hr
    rw [walk_rows_eq] at hr
    obtain ⟨lv, _, rfl⟩ := List.mem_map.mp hr
    rw [evalItems_eq, List.map_map, List.map_map, zip_map_self, List.map_map]; rfl

theorem both_walk_null (db : Tables α) (T : Stack α) (em : EdgeMapping) (tnm : NodeMapping)
    (k sl sp : Nat) (nm : NodeMapping) (pre : String) (prior : List (RelMapping × List Sql.Expr))
    (hsl : sl < T.length) (hc : ∀ c ∈ nodeCols nm, lookupCol T sl sp (pre ++ c) = none) (hk : nm.key ≠ [])
    (hnk : nm.key.length = em.sourceKey.length) :
    evalSelect db T (bothWalkQ em tnm k T.length sl sp nm pre prior) = [] := by
  have hcond : ∀ lv : Level α, holdsAll db (T ++ [lv]) (bothWalkConds em tnm T.length sl sp nm pre prior) = false := by
    intro lv
    simp only [bothWalkConds]
    rw [List.append_assoc, holdsAll_append, holdsAll_eqExprs _ _ _ _ (by simp [nodeKey, cols, hnk]), keyEq_none_left]
    · rfl
    · obtain ⟨c, hcm⟩ := List.exists_mem_of_ne_nil _ hk
      refine ⟨none, List.mem_map.mpr ⟨.col sl sp (pre ++ c), List.mem_map.mpr ⟨c, hcm, rfl⟩, ?_⟩, rfl⟩
      simp only [evalExpr]
      rw [lookupCol_push' _ _ hsl]; exact hc c (mem_nodeCols_key hcm)
  have hnil : ∀ froms : List Sql.From, ((evalFroms db T froms [[]]).filter fun lv =>
      holdsAll db (T ++ [lv]) (bothWalkConds em tnm T.length sl sp nm pre prior)) = [] := fun froms =>
    List.filter_eq_nil_iff.mpr fun lv _ => by rw [hcond lv]; simp
  cases k <;> simp only [bothWalkQ] <;> rw [walk_rows_eq, hnil, List.map_nil]

include hv hlab in
theorem row_both_var {snm : NodeMapping} {sl sp mx : Nat} {spre : String} {F : Frag}
    {prior : List (RelMapping × List Sql.Expr)} {S : Stack α} {lv : Level α} {g : BRow α}
    {c : Sql.Select} {cs : List Sql.Select}
    (huOut : (relList m).filter (okRel m { s with dir := .out } snm.label) = [.table em])
    (huIn : (relList m).filter (okRel m { s with dir := .inbound } snm.label) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hsame : em.sourceLabel = em.targetLabel)
    (hnd : (bothNames em).Nodup)
    (hl : em.sourceKey.length = em.targetKey.length)
    (htnm : m.nodes.filter (fun x => x.label == em.targetLabel) = [tnm])
    (hfk : em.targetKey.length = tnm.key.length)
    (hsk : snm.key ≠ [] ∧ snm.key.length = em.sourceKey.length)
    (hsk_t : em.sourceKey.length = tnm.key.length)
    (hmx : s.length.max = some mx) (hzero : s.length.min = 0 → snm = tnm)
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre)) (hsl : sl ≤ S.length)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hpb : (prior.all fun p => p.2.all (·.levelsBelow (S.length + 1))) = true)
    (hq : (List.range' s.length.min (mx + 1 - s.length.min)).map
      (fun k => bothWalkLength em tnm k (S.length + 1) sl sp snm spre prior) = c :: cs)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
          | some h => (h, Slot.untracked) :: F.ctx
          | none => F.ctx) g' (S ++ [lv']) ∧
        Closed ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
          | some h => (h, Slot.untracked) :: F.ctx
          | none => F.ctx) g')
      (expandBothVar (graphOf m db) s g)
      ((evalFroms db S [.item (.lateral (cs.foldl (fun acc x =>
          Sql.Select.unionAll ((nodeCols tnm).map ("t." ++ ·)) acc x) c))] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) (labelConds tnm S.length lv.length "t." s.targetLabels)) := by
  have hT0 : (S ++ [lv]).length = S.length + 1 := by simp
  have hsl' : sl < (S ++ [lv]).length := by rw [hT0]; omega
  simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
  rw [union_eval db (S ++ [lv]) _ cs c (fun q hq' row hr => by
    rw [← hq] at hq'
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq'
    cases k with
    | succ =>
      rw [bothWalkLength, ← hT0] at hr
      exact bothWalkQ_names db _ em tnm _ _ _ _ _ _ row hr
    | zero =>
      rw [bothWalkLength, walk_rows_eq] at hr
      obtain ⟨lv, _, rfl⟩ := List.mem_map.mp hr
      rw [evalItems_eq, List.map_map, List.map_map, zip_map_self, List.map_map]
      rfl), ← hq, List.flatMap_map, List.map_flatMap, List.filter_flatMap]
  simp only [List.filter_map, Function.comp_def]
  have hok := okRel_of_filter huOut
  obtain ⟨_, hk2, hk3⟩ := okRel_parts hok.2
  have htm : tnm ∈ m.nodes := by
    have : tnm ∈ m.nodes.filter (fun x => x.label == em.targetLabel) := by rw [htnm]; simp
    exact (List.mem_filter.mp this).1
  have htl : tnm.label = em.targetLabel := by
    have : tnm ∈ m.nodes.filter (fun x => x.label == em.targetLabel) := by rw [htnm]; simp
    simpa using (List.mem_filter.mp this).2
  rcases hag s.source _ hsrc with ⟨hsnm, nr, hnr, hgs, hcols⟩ | ⟨hnull, hcols⟩
  rotate_left
  · simp only [expandBothVar, hnull]
    rw [List.flatMap_eq_nil_iff.mpr]
    · exact .nil
    · intro k _
      have hnil : evalSelect db (S ++ [lv])
          (bothWalkLength em tnm k (S.length + 1) sl sp snm spre prior) = [] := by
        cases k with
        | zero =>
          simp only [bothWalkLength, walk_rows_eq, evalFroms, List.map_eq_nil_iff, List.filter_eq_nil_iff]
          intro lv' hlv'
          simp only [List.mem_singleton] at hlv'; subst hlv'
          obtain ⟨c0, cs0, hck⟩ := List.exists_cons_of_ne_nil hsk.1
          have hz : lookupCol (S ++ [lv] ++ [[]]) sl sp (spre ++ c0) = none := by
            rw [lookupCol_push' _ _ hsl']; exact hcols c0 (mem_nodeCols_key (by rw [hck]; simp))
          simp only [List.append_assoc, List.singleton_append] at hz
          simp [holdsAll, evalExpr, hck, hz, isTrue, truthOf, Scalar.truth_ofBool]
        | succ k =>
          rw [bothWalkLength, ← hT0, both_walk_null db (S ++ [lv]) em tnm k sl sp snm spre prior hsl' hcols hsk.1 hsk.2]
      simp [hnil]
  simp only [expandBothVar, hgs, hmx]
  apply Forall2.flatMap_same
  intro k hk
  have hk_min : s.length.min ≤ k := by
    obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hk
    exact Nat.le_add_right _ _
  have hwalk : Forall2 (WalkRow db tnm) (walksFromBoth (graphOf m db) s k (nodeOf snm nr) (historyOf g s.history))
      (evalSelect db (S ++ [lv]) (bothWalkLength em tnm k (S.length + 1) sl sp snm spre prior)) := by
    cases k with
    | zero =>
      have hst : snm = tnm := hzero (Nat.eq_zero_of_le_zero hk_min)
      subst hst
      simp only [walksFromBoth, bothWalkLength, walk_rows_eq, evalFroms]
      obtain ⟨c0, cs0, hck⟩ := List.exists_cons_of_ne_nil hsk.1
      have hne : (nr c0).isSome = true := (hv.1 snm hsnm).1 nr hnr c0 (by rw [hck]; simp)
      have hcol : lookupCol (S ++ [lv, []]) sl sp (spre ++ c0) = nr c0 := by
        have : S ++ [lv, []] = S ++ [lv] ++ [[]] := by simp
        rw [this, lookupCol_push' _ _ hsl']; exact hcols c0 (mem_nodeCols_key (by rw [hck]; simp))
      simp [holdsAll, evalExpr, hck, hcol, hne, isTrue, truthOf, Scalar.truth_ofBool]
      refine Forall2.cons ?_ Forall2.nil
      refine ⟨nr, hnr, rfl, fun col hc => ?_⟩
      rw [walk_out db _ _ snm _ (fun _ => rfl) col hc]
      simp only [evalExpr]
      have : S ++ [lv, []] = S ++ [lv] ++ [[]] := by simp
      rw [this, lookupCol_push' _ _ hsl']; exact hcols col hc
    | succ k =>
      have hnl : snm.label = em.sourceLabel := by simpa [nearFarLabels, RelMapping.ends] using hk2.symm
      rw [bothWalkLength, ← hT0]
      exact both_walk_sim hv hlab huOut huIn hT hsame hnd hl htnm hfk hsk_t.symm k (S ++ [lv]) sl sp snm spre nr
        (historyOf g s.history) prior hsl' hsk.2 hnl hcols (hist_agrees hag hcl hprior) (by rwa [hT0])
  let keep := fun row : OutRow α => holdsAll db (S ++ [lv ++ [lookupCell row]])
    (labelConds tnm S.length lv.length "t." s.targetLabels)
  have hfiltered := hwalk.filter (p := fun w => nodeLabelMatch s.targetLabels w.2) (q := keep)
    (fun w row ⟨tr, _, hw2, hcols⟩ => by
      dsimp only
      rw [hw2]
      exact (walk_labelConds db S lv tnm s.targetLabels (lookupCell row) tr hcols
        (nodeCanMatch_of_filter htnm (by simpa [nearFarLabels, RelMapping.ends] using hk3))).symm)
  exact hfiltered.map
    (f := fun w => setB (match s.history with | some h => setB g h (.path (historyOf g s.history ++ w.1)) | none => g) s.target (.node w.2))
    (g := (fun row => lv ++ [row]) ∘ lookupCell)
    (R' := fun g' lv' =>
      Agrees m db ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
        | some h => (h, Slot.untracked) :: F.ctx
        | none => F.ctx) g' (S ++ [lv']) ∧
      Closed ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
        | some h => (h, Slot.untracked) :: F.ctx
        | none => F.ctx) g')
    (fun w row ⟨tr, htr, hwn, hrc⟩ => by
      have hagG := Agrees.grow S lv [lookupCell row] lv.length (Nat.le_refl _) hFsc hag
      have hagH : Agrees m db (match s.history with | some h => (h, Slot.untracked) :: F.ctx | none => F.ctx)
          (match s.history with | some h => setB g h (.path (historyOf g s.history ++ w.1)) | none => g)
          (S ++ [lv ++ [lookupCell row]]) := by
        cases s.history with
        | none => exact hagG
        | some h => exact hagG.cons h trivial
      have hclH : Closed (match s.history with | some h => (h, Slot.untracked) :: F.ctx | none => F.ctx)
          (match s.history with | some h => setB g h (.path (historyOf g s.history ++ w.1)) | none => g) := by
        cases s.history with
        | none => exact hcl
        | some h => exact hcl.setB _ _ _
      refine ⟨hagH.cons s.target (.inl ⟨htm, tr, htr, congrArg GVal.node hwn, fun col hc => ?_⟩), hclH.setB _ _ _⟩
      simpa [lookupCol_last] using hrc col hc)

end BothVarHop

theorem expandSupported_false_of_bothVar {s : ExpandSpec} (h : expandBothVarSupported s = true) :
    expandSupported s = false := by
  simp only [expandBothVarSupported, Bool.and_eq_true, beq_iff_eq] at h
  simp [expandSupported, h.1.1.1.1.1.1.1]

theorem expandBothSupported_false_of_bothVar {s : ExpandSpec} (h : expandBothVarSupported s = true) :
    expandBothSupported s = false := by
  simp only [expandBothVarSupported, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [expandBothSupported, h.1.1.1.1.1.1.2]

theorem sim_both_var {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat} {octx : Ctx} {input : Node}
    {F F' : Frag} {s : ExpandSpec} (hboth : expandBothVarSupported s = true)
    (ih : Sim m db lvl base octx input F) (h : lowerBothVarHop m lvl base F s = .ok F') :
    Sim m db lvl base octx (.graphExpand s input) F' := by
  unfold lowerBothVarHop at h
  simp only [bind_ok, ensure_ok] at h
  obtain ⟨_, hsc, _, hlab, sl, hsrc, h⟩ := h
  cases sl with
  | node sl sp snm spre =>
    simp only [bind_ok] at h
    obtain ⟨r₁, hr₁, h⟩ := h
    cases r₁ with
    | computed => cases h
    | table em =>
      simp only [bind_ok, ensure_ok] at h
      obtain ⟨r₂, hr₂, _, hr2eq, _, hT, _, hsame, _, hnd, _, hl, tnm, htnm, _, hk1, _, hk2, _, hk3,
        _, hzero, prior, hprior, _, hpb, _, hsl, h⟩ := h
      have hr2eq' : r₂ = .table em := of_decide_eq_true hr2eq
      subst hr2eq'
      have huOut := relMapping_filter hr₁
      have huIn := relMapping_filter hr₂
      have hT' : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em] := of_decide_eq_true hT
      have hsame' : em.sourceLabel = em.targetLabel := beq_iff_eq.mp hsame
      have hnd' : (bothNames em).Nodup := of_decide_eq_true hnd
      have hl' : em.sourceKey.length = em.targetKey.length := beq_iff_eq.mp hl
      have hlab' : (m.nodes.map (·.label)).Nodup := of_decide_eq_true hlab
      have heval : ∀ r, eval (graphOf m db) (.graphExpand s input) r =
          (eval (graphOf m db) input r).map (·.flatMap (expandBothVar (graphOf m db) s)) := by
        intro r; simp [eval, expandSupported_false_of_bothVar hboth, expandBothSupported_false_of_bothVar hboth, hboth]
      obtain ⟨hsc1, hsc2⟩ := Frag.scoped_parts hsc
      have hsrc' := ctxLookup_ok hsrc
      cases hmx : s.length.max with
      | none => rw [hmx] at h; cases h
      | some mx =>
        rw [hmx] at h
        simp only [bind_ok, pure_ok] at h
        split at h
        · cases h
        · rename_i c cs hq
          simp only [bind_ok, pure_ok] at h
          obtain ⟨_, rfl, rfl⟩ := h
          apply sim_of_rows _ ih hsc heval
          intro S lv g hS hlv hg hgc
          subst hS
          rw [← hlv]
          exact row_both_var hv hlab' huOut huIn hT' hsame' hnd' hl' (findUnique_filter htnm)
            (checkKeys_ok hk1).2 (checkKeys_ok hk2) (checkKeys_ok hk3).2 hmx
            (fun hz => by simpa [hz] using hzero) hsrc' (by simpa using hsl) (by rwa [hlv])
            hprior (by simpa using hpb) hq hg hgc
  | _ => cases h

end CypherLean
