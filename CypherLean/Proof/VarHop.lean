import CypherLean.Proof.Ranked

/-!
# Variable-length hops: walks as nested LATERAL subqueries
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

/-- When one mapping has the hop's relationship type, a walk step only sees its rows. -/
theorem walk_edges {m : Mapping} {db : Tables α} {s : ExpandSpec} {em : EdgeMapping}
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em]) {f : GEdge α → List β}
    (hf : ∀ e, labelMatch s.relTypes e.type = false → f e = []) :
    (graphOf m db).edges.flatMap f = (db em.table).flatMap fun er => f (edgeOf em er) := by
  rw [graphOf_edges, List.flatMap_assoc, flatMap_filter_nil (p := fun r => labelMatch s.relTypes r.type), hT]
  · simp [relEdges, List.flatMap_map]
  · intro r _ hr
    apply List.flatMap_eq_nil_iff.mpr
    intro e he
    apply hf
    rw [(relEdges_shape he).1]; exact hr

theorem nodes_far {m : Mapping} {db : Tables α} {far : String} {tnm : NodeMapping}
    (hl : m.nodes.filter (fun nm => nm.label == far) = [tnm]) (fk : List (Option α)) :
    (graphOf m db).nodes.filter (fun x => x.label == far && keyEq fk x.key) =
      ((db tnm.table).filter fun row => keyEq fk (tnm.key.map row)).map (nodeOf tnm) := by
  have hp : (graphOf m db).nodes.filter (fun t => (fun l => l == far) t.label) = (db tnm.table).map (nodeOf tnm) :=
    nodes_filter m db (fun l => l == far) tnm hl
  rw [show (fun x : GNode α => x.label == far && keyEq fk x.key) =
      fun x => keyEq fk x.key && (fun l => l == far) x.label from by funext x; rw [Bool.and_comm],
    ← List.filter_filter, hp, List.filter_map]
  rfl

theorem levelsBelow_mono : ∀ (e : Sql.Expr) {n n' : Nat}, n ≤ n' → e.levelsBelow n = true → e.levelsBelow n' = true
  | .col l _ _, n, n', h, he => by simp only [Sql.Expr.levelsBelow, decide_eq_true_eq] at he ⊢; omega
  | .lit _, _, _, _, _ => rfl
  | .cmp _ a b, _, _, h, he | .arith _ a b, _, _, h, he | .and a b, _, _, h, he | .or a b, _, _, h, he
  | .strPred _ a b, _, _, h, he => by
    simp only [Sql.Expr.levelsBelow, Bool.and_eq_true] at he ⊢
    exact ⟨levelsBelow_mono a h he.1, levelsBelow_mono b h he.2⟩
  | .not a, _, _, h, he | .isNull a, _, _, h, he | .isNotNull a, _, _, h, he | .size a, _, _, h, he
  | .abs a, _, _, h, he => by
    simp only [Sql.Expr.levelsBelow] at he ⊢; exact levelsBelow_mono a h he
  | .caseWhen arms d, _, _, h, he => by
    simp only [Sql.Expr.levelsBelow, Bool.and_eq_true] at he ⊢
    exact ⟨armsMono arms h he.1, levelsBelow_mono d h he.2⟩
  | .array xs, _, _, h, he | .fn _ xs, _, _, h, he => valuesMono xs h he
  | .countStar, _, _, _, he | .agg .., _, _, _, he | .exists _, _, _, _, he | .sub _, _, _, _, he => by
    simp [Sql.Expr.levelsBelow] at he
where
  valuesMono : ∀ (xs : List Sql.Expr) {n n' : Nat}, n ≤ n' → belowValues n xs = true → belowValues n' xs = true
    | [], _, _, _, _ => rfl
    | x :: xs, _, _, h, he => by
      simp only [belowValues, Bool.and_eq_true] at he ⊢
      exact ⟨levelsBelow_mono x h he.1, valuesMono xs h he.2⟩
  armsMono : ∀ (arms : List (Sql.Expr × Sql.Expr)) {n n' : Nat}, n ≤ n' → levelsBelowArms n arms = true →
      levelsBelowArms n' arms = true
    | [], _, _, _, _ => rfl
    | (c, v) :: rest, _, _, h, he => by
      simp only [levelsBelowArms, Bool.and_eq_true] at he ⊢
      exact ⟨⟨levelsBelow_mono c h he.1.1, levelsBelow_mono v h he.1.2⟩, armsMono rest h he.2⟩

theorem uniqueBy_id_nodup [DecidableEq β] : ∀ l : List β, (uniqueBy id l).Nodup
  | [] => .nil
  | x :: xs => by
    simp only [uniqueBy]
    split
    · exact uniqueBy_id_nodup xs
    · rename_i h
      refine List.nodup_cons.mpr ⟨fun hx => h ?_, uniqueBy_id_nodup xs⟩
      simp only [List.any_eq_true, id, decide_eq_true_eq]
      exact ⟨x, mem_uniqueBy_id.mp hx, rfl⟩

theorem string_append_left_cancel (p a b : String) (h : p ++ a = p ++ b) : a = b := by
  have := congrArg String.data h
  simp only [String.data_append] at this
  exact String.ext (List.append_cancel_left this)

theorem nodup_map_inj {f : β → γ} (hf : ∀ a b, f a = f b → a = b) : ∀ {l : List β}, l.Nodup → (l.map f).Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    refine List.nodup_cons.mpr ⟨fun hx => ?_, nodup_map_inj hf h.2⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hx
    exact h.1 (hf _ _ he ▸ hy)

/-- The output columns `t.<column>` of a walk. -/
theorem walk_out (db : Tables α) (T : Stack α) (grp : List (Level α)) (tnm : NodeMapping) (e : String → Sql.Expr)
    (he : ∀ c, (e c).noAgg = true) (c : String) (hc : c ∈ nodeCols tnm) :
    lookupCell (evalItems db T grp ((nodeCols tnm).map fun c => (e c, "t." ++ c))) ("t." ++ c) =
      evalExpr db T [] (e c) := by
  have hnd : (((nodeCols tnm).map fun c => (e c, "t." ++ c)).map (·.2)).Nodup := by
    rw [List.map_map]
    exact nodup_map_inj (fun a b h => string_append_left_cancel "t." a b h) (uniqueBy_id_nodup _)
  rw [lookupCell_evalItems db T grp _ hnd (e c, "t." ++ c) (List.mem_map.mpr ⟨c, hc, rfl⟩), noAgg_grp _ _ _ _ (he c)]

theorem flatMap_single_eq_map (f : β → γ) : ∀ l : List β, (l.flatMap fun x => [f x]) = l.map f
  | [] => rfl
  | x :: xs => by simp [flatMap_single_eq_map f xs]

def WalkRow (db : Tables α) (tnm : NodeMapping) (w : List (GEdge α) × GNode α) (row : OutRow α) : Prop :=
  ∃ tr ∈ db tnm.table, w.2 = nodeOf tnm tr ∧ ∀ c ∈ nodeCols tnm, lookupCell row ("t." ++ c) = tr c

section Walk
variable {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
  {s : ExpandSpec} {em : EdgeMapping} {near far : List String} {tnm : NodeMapping} {nl : String}

include hv hlab in
/-- The conditions of one walk step. -/
theorem walkConds_eval (hu : (relList m).filter (okRel s nl) = [.table em])
    {T : Stack α} {sl sp : Nat} {nm : NodeMapping} {pre : String} {nr : Row α}
    {used : List (GEdge α)} {prior : List (RelMapping × List Sql.Expr)}
    (hsl : sl < T.length) (hnk : nm.key.length = near.length) (hfk : far.length = tnm.key.length)
    (hcols : ∀ c ∈ nodeCols nm, lookupCol T sl sp (pre ++ c) = nr c)
    (hprior : Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db T []) = h.id) used prior)
    (hpb : (prior.all fun p => p.2.all (·.levelsBelow T.length)) = true)
    {er tr : Row α} (her : er ∈ db em.table) (ext : Level α) :
    holdsAll db (T ++ [er :: tr :: ext]) (walkConds em near far tnm T.length sl sp nm pre prior) =
      ((keyEq (nm.key.map nr) (near.map er) && keyEq (far.map er) (tnm.key.map tr)) &&
        !used.contains (edgeOf em er)) := by
  have hem : em ∈ m.edges := by
    have := (okRel_of_filter hu).1
    simpa [relList] using this
  have hcol : ∀ (i : Nat) (row : Row α), (er :: tr :: ext)[i]? = some row → ∀ c,
      evalExpr db (T ++ [er :: tr :: ext]) [] (.col T.length i c) = row c := by
    intro i row hi c
    simp [evalExpr, lookupCol, hi]
  have h0 : ∀ cs : List String, (cols T.length 0 "" cs).map (evalExpr db (T ++ [er :: tr :: ext]) []) = cs.map er := by
    intro cs; simp only [cols, List.map_map, Function.comp_def, String.empty_append]
    exact List.map_congr_left fun c _ => hcol 0 er rfl c
  have h1 : (nodeKey T.length 1 tnm "").map (evalExpr db (T ++ [er :: tr :: ext]) []) = tnm.key.map tr := by
    simp only [nodeKey, List.map_map, Function.comp_def, String.empty_append]
    exact List.map_congr_left fun c _ => hcol 1 tr rfl c
  have hs : (nodeKey sl sp nm pre).map (evalExpr db (T ++ [er :: tr :: ext]) []) = nm.key.map nr := by
    simp only [nodeKey, List.map_map, Function.comp_def, evalExpr]
    exact List.map_congr_left fun c hc => by
      rw [lookupCol_push' _ _ hsl]; exact hcols c (mem_nodeCols_key hc)
  have hprior' : Forall2 (fun h p => EdgeFrom m db p.1 h ∧
      p.2.map (evalExpr db (T ++ [er :: tr :: ext]) []) = h.id) used prior := by
    refine hprior.imp_mem fun h p hp ⟨hf, hid⟩ => ⟨hf, ?_⟩
    rw [← hid]
    apply List.map_congr_left
    intro x hx
    have := List.all_eq_true.mp (List.all_eq_true.mp hpb p hp) x hx
    exact levelsBelow_push db T _ x this
  simp only [walkConds]
  rw [holdsAll_append, holdsAll_append, holdsAll_eqExprs _ _ _ _ (by simp [nodeKey, cols, hnk]), hs, h0,
    holdsAll_eqExprs _ _ _ _ (by simp [nodeKey, cols, hfk]), h0, h1,
    holdsAll_distinctFrom hv hlab hu ⟨hem, er, her, rfl⟩ (by rw [h0]; rfl) hprior']

include hv hlab in
/-- A walk step's graph side: relationships of the one mapping, then far nodes by key. -/
theorem walk_step (hu : (relList m).filter (okRel s nl) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (k : Nat) (nm : NodeMapping) (nr : Row α) (used : List (GEdge α))
    (hnl : nm.label = (nearFarLabels s.dir (.table em)).1) :
    walksFrom (graphOf m db) s (k + 1) (nodeOf nm nr) used = (db em.table).flatMap fun er =>
      if (keyEq (nm.key.map nr) (near.map er) && !used.contains (edgeOf em er)) then
        ((db tnm.table).filter fun tr => keyEq (far.map er) (tnm.key.map tr)).flatMap fun tr =>
          (walksFrom (graphOf m db) s k (nodeOf tnm tr) (used ++ [edgeOf em er])).map fun w => (edgeOf em er :: w.1, w.2)
      else [] := by
  have hk1 := (okRel_parts (okRel_of_filter hu).2).1
  rw [walksFrom, walk_edges hT]
  · apply flatMap_congr'
    intro er _
    rw [ends_edgeOf, hnf]
    simp only
    have ht : labelMatch s.relTypes (edgeOf em er).type = true := hk1
    have hl : ((nearFarLabels s.dir (.table em)).1 == (nodeOf nm nr).label) = true := by simp [nodeOf, hnl]
    rw [ht, hl, Bool.true_and, Bool.true_and]
    simp only [nodeOf]
    split
    · rw [nodes_far htnm, List.flatMap_map]; rfl
    · rfl
  · intro e he
    simp [he]

theorem walk_rows_eq (db : Tables α) (T : Stack α) (items : List (Sql.Expr × String)) (froms : List Sql.From)
    (conds : List Sql.Expr) :
    evalSelect db T (.mk false items froms conds none [] 0 none) =
      ((evalFroms db T froms [[]]).filter fun lv => holdsAll db (T ++ [lv]) conds).map fun lv =>
        evalItems db (T ++ [lv]) [lv] items :=
  evalSelect_plain db T items ⟨froms, conds, []⟩

include hv hlab in
theorem walk_sim (hu : (relList m).filter (okRel s nl) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hnk' : tnm.key.length = near.length) (hfk : far.length = tnm.key.length) :
    ∀ (k : Nat) (T : Stack α) (sl sp : Nat) (nm : NodeMapping) (pre : String) (nr : Row α)
      (used : List (GEdge α)) (prior : List (RelMapping × List Sql.Expr)),
      sl < T.length → nm.key.length = near.length → nm.label = (nearFarLabels s.dir (.table em)).1 →
      (0 < k → tnm.label = (nearFarLabels s.dir (.table em)).1) →
      (∀ c ∈ nodeCols nm, lookupCol T sl sp (pre ++ c) = nr c) →
      Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db T []) = h.id) used prior →
      (prior.all fun p => p.2.all (·.levelsBelow T.length)) = true →
      Forall2 (WalkRow db tnm) (walksFrom (graphOf m db) s (k + 1) (nodeOf nm nr) used)
        (evalSelect db T (walkQ em near far tnm k T.length sl sp nm pre prior)) := by
  have hem : em ∈ m.edges := by
    have := (okRel_of_filter hu).1
    simpa [relList] using this
  have htm : tnm ∈ m.nodes := by
    have : tnm ∈ m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) := by rw [htnm]; simp
    exact (List.mem_filter.mp this).1
  intro k
  induction k with
  | zero =>
    intro T sl sp nm pre nr used prior hsl hnk hnl _ hcols hprior hpb
    rw [walk_step hv hlab hu hT hnf htnm 0 nm nr used hnl]
    simp only [walkQ]
    rw [walk_rows_eq]
    have hev : evalFroms db T [.item (.table em.table), .item (.table tnm.table)] [[]] =
        (db em.table).flatMap fun er => (db tnm.table).map fun tr => [er, tr] := by
      simp [evalFroms, evalItem, List.flatMap_map]
    rw [hev, List.filter_flatMap, List.map_flatMap]
    apply Forall2.flatMap_same
    intro er her
    rw [List.filter_map, List.map_map]
    have hc : ∀ tr, ((fun lv => holdsAll db (T ++ [lv]) (walkConds em near far tnm T.length sl sp nm pre prior)) ∘
        fun tr => [er, tr]) tr = ((keyEq (nm.key.map nr) (near.map er) && keyEq (far.map er) (tnm.key.map tr)) &&
          !used.contains (edgeOf em er)) := fun tr =>
      walkConds_eval hv hlab hu hsl hnk hfk hcols hprior hpb her []
    rw [List.filter_congr (fun tr _ => hc tr)]
    by_cases hC : (keyEq (nm.key.map nr) (near.map er) && !used.contains (edgeOf em er)) = true
    · rw [if_pos hC]
      simp only [walksFrom, List.map_cons, List.map_nil]
      rw [flatMap_single_eq_map]
      have : ((db tnm.table).filter fun tr => (keyEq (nm.key.map nr) (near.map er) &&
          keyEq (far.map er) (tnm.key.map tr)) && !used.contains (edgeOf em er)) =
          (db tnm.table).filter fun tr => keyEq (far.map er) (tnm.key.map tr) := by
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
      have : ((db tnm.table).filter fun tr => (keyEq (nm.key.map nr) (near.map er) &&
          keyEq (far.map er) (tnm.key.map tr)) && !used.contains (edgeOf em er)) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro tr _ h
        apply hC
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.2⟩
      rw [this]; exact .nil
  | succ k ih =>
    intro T sl sp nm pre nr used prior hsl hnk hnl hrep hcols hprior hpb
    rw [walk_step hv hlab hu hT hnf htnm (k + 1) nm nr used hnl]
    simp only [walkQ]
    rw [walk_rows_eq]
    have hev : evalFroms db T [.item (.table em.table), .item (.table tnm.table),
        .item (.lateral (walkQ em near far tnm k (T.length + 1) T.length 1 tnm ""
          (prior ++ [(.table em, cols T.length 0 "" em.id)])))] [[]] =
        (db em.table).flatMap fun er => (db tnm.table).flatMap fun tr =>
          (evalSelect db (T ++ [[er, tr]]) (walkQ em near far tnm k (T.length + 1) T.length 1 tnm ""
            (prior ++ [(.table em, cols T.length 0 "" em.id)]))).map fun row => [er, tr, lookupCell row] := by
      simp [evalFroms, evalItem, List.flatMap_map, List.map_flatMap, List.flatMap_assoc]
      rfl
    rw [hev, List.filter_flatMap, List.map_flatMap]
    apply Forall2.flatMap_same
    intro er her
    rw [List.filter_flatMap, List.map_flatMap]
    have hc : ∀ tr row, holdsAll db (T ++ [[er, tr, lookupCell row]])
        (walkConds em near far tnm T.length sl sp nm pre prior) =
        ((keyEq (nm.key.map nr) (near.map er) && keyEq (far.map er) (tnm.key.map tr)) &&
          !used.contains (edgeOf em er)) := fun tr row =>
      walkConds_eval hv hlab hu hsl hnk hfk hcols hprior hpb her [lookupCell row]
    have hrepl : tnm.label = (nearFarLabels s.dir (.table em)).1 := hrep (Nat.succ_pos _)
    -- the graph side, one far row at a time
    split
    · rename_i hC
      rw [flatMap_filter']
      apply Forall2.flatMap_same
      intro tr htr
      rw [List.filter_map, List.map_map]
      have hf : ((fun lv => holdsAll db (T ++ [lv]) (walkConds em near far tnm T.length sl sp nm pre prior)) ∘
          fun row => [er, tr, lookupCell row]) = fun _ => keyEq (far.map er) (tnm.key.map tr) := by
        funext row
        simp only [Function.comp, hc]
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hC
        rw [hC.1, hC.2]; simp
      rw [hf]
      split
      · rename_i hK
        rw [List.filter_eq_self.mpr (fun _ _ => hK)]
        -- the rest of the walk
        have hT' : (T ++ [[er, tr]]).length = T.length + 1 := by simp
        have hrest := ih (T ++ [[er, tr]]) T.length 1 tnm "" tr (used ++ [edgeOf em er])
          (prior ++ [(.table em, cols T.length 0 "" em.id)]) (by simp) hnk' hrepl (fun _ => hrepl)
          (fun c _ => by simp [lookupCol])
          (by
            refine Forall2.append (hprior.imp_mem fun h p hp ⟨hf, hid⟩ => ⟨hf, ?_⟩) (.cons ⟨⟨hem, er, her, rfl⟩, ?_⟩ .nil)
            · rw [← hid]
              apply List.map_congr_left
              intro x hx
              exact levelsBelow_push db T _ x (List.all_eq_true.mp (List.all_eq_true.mp hpb p hp) x hx)
            · simp only [cols, List.map_map, Function.comp_def, String.empty_append, evalExpr, edgeOf]
              apply List.map_congr_left; intro c _; simp [lookupCol])
          (by
            rw [hT']
            simp only [List.all_append, Bool.and_eq_true, List.all_eq_true]
            refine ⟨fun p hp x hx => levelsBelow_mono x (Nat.le_succ _)
              (List.all_eq_true.mp (List.all_eq_true.mp hpb p hp) x hx), ?_⟩
            intro p hp x hx
            simp only [List.mem_singleton] at hp; subst hp
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
            simp [Sql.Expr.levelsBelow])
        rw [hT'] at hrest
        refine hrest.map (fun w row ⟨tr', htr', hw, hcl⟩ => ⟨tr', htr', hw, fun c hc => ?_⟩)
        simp only [Function.comp]
        rw [walk_out db _ _ tnm _ (fun _ => rfl) c hc]
        simp [evalExpr, lookupCol, hcl c hc]
      · rename_i hK
        rw [List.filter_eq_nil_iff.mpr (fun _ _ h => hK h)]
        exact .nil
    · rename_i hC
      have : ∀ tr, (((evalSelect db (T ++ [[er, tr]]) (walkQ em near far tnm k (T.length + 1) T.length 1 tnm ""
          (prior ++ [(.table em, cols T.length 0 "" em.id)]))).map fun row => [er, tr, lookupCell row]).filter
          fun lv => holdsAll db (T ++ [lv]) (walkConds em near far tnm T.length sl sp nm pre prior)) = [] := by
        intro tr
        apply List.filter_eq_nil_iff.mpr
        intro lv hlv
        obtain ⟨row, _, rfl⟩ := List.mem_map.mp hlv
        rw [hc]
        intro h; apply hC
        simp only [Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.2⟩
      simp only [this, List.map_nil]
      rw [List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)]
      exact .nil

end Walk

theorem zip_map_self (f : β → γ) (g : β → δ) : ∀ l : List β, (l.map f).zip (l.map g) = l.map fun x => (f x, g x)
  | [] => rfl
  | x :: xs => by simp [zip_map_self f g xs]

theorem union_eval (db : Tables α) (T : Stack α) (names : List String) :
    ∀ (cs : List Sql.Select) (c : Sql.Select),
      (∀ q ∈ c :: cs, ∀ row ∈ evalSelect db T q, names.zip (row.map (·.2)) = row) →
      evalSelect db T (cs.foldl (fun acc x => Sql.Select.unionAll names acc x) c) = (c :: cs).flatMap (evalSelect db T)
  | [], c, _ => by simp
  | x :: xs, c, h => by
    simp only [List.foldl_cons]
    have hu : evalSelect db T (.unionAll names c x) = evalSelect db T c ++ evalSelect db T x := by
      simp only [evalSelect]
      rw [List.map_congr_left (fun row hr => h c (by simp) row hr),
        List.map_congr_left (fun row hr => h x (by simp) row hr)]
      simp
    rw [union_eval db T names xs (.unionAll names c x)]
    · simp [hu]
    · intro q hq row hr
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hu] at hr
        rcases List.mem_append.mp hr with hr | hr
        · exact h c (by simp) row hr
        · exact h x (by simp) row hr
      · exact h q (by simp [hq]) row hr

/-- Walk rows are already named `t.<column>`. -/
theorem walkQ_names (db : Tables α) (T : Stack α) (em : EdgeMapping) (near far : List String) (tnm : NodeMapping)
    (k l sl sp : Nat) (nm : NodeMapping) (pre : String) (prior : List (RelMapping × List Sql.Expr)) :
    ∀ row ∈ evalSelect db T (walkQ em near far tnm k l sl sp nm pre prior),
      ((nodeCols tnm).map ("t." ++ ·)).zip (row.map (·.2)) = row := by
  intro row hr
  cases k with
  | zero =>
    simp only [walkQ] at hr
    rw [walk_rows_eq] at hr
    obtain ⟨lv, _, rfl⟩ := List.mem_map.mp hr
    rw [evalItems_eq, List.map_map, List.map_map, zip_map_self, List.map_map]
    rfl
  | succ k =>
    simp only [walkQ] at hr
    rw [walk_rows_eq] at hr
    obtain ⟨lv, _, rfl⟩ := List.mem_map.mp hr
    rw [evalItems_eq, List.map_map, List.map_map, zip_map_self, List.map_map]
    rfl

/-- Walks from a NULL node (unmatched OPTIONAL binding) are empty in SQL. -/
theorem walk_null (db : Tables α) (T : Stack α) (em : EdgeMapping) (near far : List String) (tnm : NodeMapping)
    (k sl sp : Nat) (nm : NodeMapping) (pre : String) (prior : List (RelMapping × List Sql.Expr))
    (hsl : sl < T.length) (hc : ∀ c ∈ nodeCols nm, lookupCol T sl sp (pre ++ c) = none) (hk : nm.key ≠ [])
    (hnk : nm.key.length = near.length) :
    evalSelect db T (walkQ em near far tnm k T.length sl sp nm pre prior) = [] := by
  have hcond : ∀ lv : Level α, holdsAll db (T ++ [lv]) (walkConds em near far tnm T.length sl sp nm pre prior) = false := by
    intro lv
    simp only [walkConds]
    rw [List.append_assoc, holdsAll_append, holdsAll_eqExprs _ _ _ _ (by simp [nodeKey, cols, hnk]), keyEq_none_left]
    · rfl
    · obtain ⟨c, hcm⟩ := List.exists_mem_of_ne_nil _ hk
      refine ⟨none, List.mem_map.mpr ⟨.col sl sp (pre ++ c), List.mem_map.mpr ⟨c, hcm, rfl⟩, ?_⟩, rfl⟩
      simp only [evalExpr]
      rw [lookupCol_push' _ _ hsl]; exact hc c (mem_nodeCols_key hcm)
  have hnil : ∀ froms : List Sql.From, ((evalFroms db T froms [[]]).filter fun lv =>
      holdsAll db (T ++ [lv]) (walkConds em near far tnm T.length sl sp nm pre prior)) = [] := fun froms =>
    List.filter_eq_nil_iff.mpr fun lv _ => by rw [hcond lv]; simp
  cases k <;> simp only [walkQ] <;> rw [walk_rows_eq, hnil, List.map_nil]

section VarRow
variable {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
  {s : ExpandSpec} {em : EdgeMapping} {near far : List String} {tnm snm : NodeMapping} {sl sp mx : Nat}
  {spre : String} {F : Frag} {prior : List (RelMapping × List Sql.Expr)} {S : Stack α} {lv : Level α} {g : BRow α}
  {c : Sql.Select} {cs : List Sql.Select}

include hv hlab in
theorem row_var (hu : (relList m).filter (okRel s snm.label) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hnk' : near.length = tnm.key.length) (hfk : far.length = tnm.key.length)
    (hsk : snm.key ≠ [] ∧ snm.key.length = near.length)
    (hmx : s.length.max = some mx) (hzero : s.length.min = 0 → snm = tnm)
    (hrep : (nearFarLabels s.dir (.table em)).1 = (nearFarLabels s.dir (.table em)).2 ∨ mx ≤ 1)
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre)) (hsl : sl ≤ S.length)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hpb : (prior.all fun p => p.2.all (·.levelsBelow (S.length + 1))) = true)
    (hq : (List.range' s.length.min (mx + 1 - s.length.min)).map
      (fun k => walkLength em near far tnm k (S.length + 1) sl sp snm spre prior) = c :: cs)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
          | some h => (h, Slot.untracked) :: F.ctx
          | none => F.ctx) g' (S ++ [lv']) ∧
        Closed ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
          | some h => (h, Slot.untracked) :: F.ctx
          | none => F.ctx) g')
      (expandVar (graphOf m db) s g)
      ((evalFroms db S [.item (.lateral (cs.foldl (fun acc x =>
          Sql.Select.unionAll ((nodeCols tnm).map ("t." ++ ·)) acc x) c))] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) []) := by
  have hT0 : (S ++ [lv]).length = S.length + 1 := by simp
  have hsl' : sl < (S ++ [lv]).length := by rw [hT0]; omega
  have hh : ∀ lv' : Level α, holdsAll db (S ++ [lv']) [] = true := fun _ => rfl
  rw [List.filter_eq_self.mpr (fun x _ => hh x)]
  simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
  rw [union_eval db (S ++ [lv]) _ cs c (fun q hq' row hr => by
    rw [← hq] at hq'
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq'
    cases k with
    | succ => exact walkQ_names db _ em near far tnm _ _ _ _ _ _ _ row hr
    | zero =>
      rw [walkLength, walk_rows_eq] at hr
      obtain ⟨lv, _, rfl⟩ := List.mem_map.mp hr
      rw [evalItems_eq, List.map_map, List.map_map, zip_map_self, List.map_map]
      rfl), ← hq, List.flatMap_map, List.map_flatMap]
  have hok := okRel_of_filter hu
  obtain ⟨_, hk2, hk3⟩ := okRel_parts hok.2
  have htm : tnm ∈ m.nodes := by
    have : tnm ∈ m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) := by rw [htnm]; simp
    exact (List.mem_filter.mp this).1
  have htl : tnm.label = (nearFarLabels s.dir (.table em)).2 := by
    have : tnm ∈ m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) := by rw [htnm]; simp
    simpa using (List.mem_filter.mp this).2
  rcases hag s.source _ hsrc with ⟨hsnm, nr, hnr, hgs, hcols⟩ | ⟨hnull, hcols⟩
  rotate_left
  · simp only [expandVar, hnull]
    rw [List.flatMap_eq_nil_iff.mpr]
    · exact .nil
    · intro k _
      cases k with
      | zero =>
        have mem : snm.key.headD "" ∈ snm.key := by
          cases hk : snm.key <;> simp_all [List.headD]
        have hc := hcols _ (mem_nodeCols_key mem)
        have hz (c : String) : lookupCol (S ++ [lv, []]) sl sp c = lookupCol (S ++ [lv]) sl sp c :=
          by simpa [List.append_assoc] using lookupCol_push' _ [] hsl' sp c
        simp only [List.headD] at hc
        simp [walkLength, evalSelect, evalFroms, List.filter_cons, holdsAll, evalExpr,
          hz, List.headD, hc, isTrue, truthOf, Scalar.truth_ofBool, orderRows_nil, window]
      | succ k =>
        simp only [walkLength]
        rw [← hT0, walk_null db _ em near far tnm _ sl sp snm spre prior hsl' hcols hsk.1 hsk.2]
        rfl
  simp only [expandVar, hgs, hmx]
  refine Forall2.flatMap_same (fun k hk => ?_)
  have hw : Forall2 (WalkRow db tnm) (walksFrom (graphOf m db) s k (nodeOf snm nr) (historyOf g s.history))
      (evalSelect db (S ++ [lv]) (walkLength em near far tnm k (S.length+1) sl sp snm spre prior)) := by
    cases k with
    | zero =>
      obtain rfl := hzero (by simp [List.mem_range'] at hk; omega)
      have mem : snm.key.headD "" ∈ snm.key := by cases h : snm.key <;> simp_all [List.headD]
      have hc := hcols _ (mem_nodeCols_key mem)
      have present := (hv.1 _ hsnm).1 nr hnr _ mem
      rw [walkLength, walk_rows_eq]
      simp at hc present
      have hz (c : String) : lookupCol (S ++ [lv, []]) sl sp c = lookupCol (S ++ [lv]) sl sp c :=
        by simpa [List.append_assoc] using lookupCol_push' _ [] hsl' sp c
      simp [walksFrom, evalFroms, List.filter_cons, holdsAll, evalExpr, hz, hc,
        present, isTrue, truthOf, Scalar.truth_ofBool]
      apply Forall2.cons _ Forall2.nil
      refine ⟨nr, hnr, rfl, fun c hm => ?_⟩
      rw [walk_out db _ _ snm _ (fun _ => rfl) c hm]
      simp [evalExpr, hz, hcols c hm]
    | succ k =>
      simp only [walkLength, ← hT0]
      have hkmx : k+1 ≤ mx := by simp [List.mem_range'] at hk; omega
      apply walk_sim hv hlab hu hT hnf htnm hnk'.symm hfk k (S ++ [lv]) sl sp snm spre nr
        (historyOf g s.history) prior hsl' hsk.2 hk2.symm
        (fun hpos => by
          rcases hrep with h | h
          · rw [htl, ← h]
          · omega)
        hcols (hist_agrees hag hcl hprior) (by rw [hT0]; exact hpb)
  have hf := hw.filter (p := fun w => labelMatch s.targetLabels w.2.label) (q := fun _ => true)
    (fun w row ⟨tr, _, hw2, _⟩ => by show labelMatch s.targetLabels w.2.label = true; rw [hw2]; simp [nodeOf, htl, hk3])
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at hf
  refine hf.map (fun w row ⟨tr, htr, hw2, hcl'⟩ => ?_)
  have hA0 : Agrees m db F.ctx g (S ++ [lv ++ [lookupCell row]]) :=
    Agrees.grow S lv _ lv.length (Nat.le_refl _) hFsc hag
  have hbase : Agrees m db (match s.history with
      | some h => (h, Slot.untracked) :: F.ctx
      | none => F.ctx) (match s.history with
      | some h => setB g h (.path (historyOf g s.history ++ w.1))
      | none => g) (S ++ [lv ++ [lookupCell row]]) ∧
      Closed (match s.history with
      | some h => (h, Slot.untracked) :: F.ctx
      | none => F.ctx) (match s.history with
      | some h => setB g h (.path (historyOf g s.history ++ w.1))
      | none => g) := by
    cases s.history with
    | none => exact ⟨hA0, hcl⟩
    | some h => exact ⟨hA0.cons h trivial, hcl.setB h _ _⟩
  refine ⟨hbase.1.cons s.target (Or.inl ⟨htm, tr, htr, by rw [hw2], fun col hc => ?_⟩), hbase.2.setB _ _ _⟩
  have := lookupCol_at S lv [lookupCell row] 0 _ rfl ("t." ++ col)
  simp only [Nat.add_zero] at this
  rw [this]; exact hcl' col hc

end VarRow

end CypherLean
