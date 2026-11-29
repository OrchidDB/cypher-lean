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
theorem walkConds_eval (hu : (relList m).filter (okRel m s nl) = [.table em])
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
theorem walk_step (hu : (relList m).filter (okRel m s nl) = [.table em])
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
theorem walk_sim (hu : (relList m).filter (okRel m s nl) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hfk : far.length = tnm.key.length) :
    ∀ (k : Nat) (T : Stack α) (sl sp : Nat) (nm : NodeMapping) (pre : String) (nr : Row α)
      (used : List (GEdge α)) (prior : List (RelMapping × List Sql.Expr)),
      sl < T.length → nm.key.length = near.length → nm.label = (nearFarLabels s.dir (.table em)).1 →
      (0 < k → tnm.label = (nearFarLabels s.dir (.table em)).1 ∧ tnm.key.length = near.length) →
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
    obtain ⟨hrepl, hnk'⟩ := hrep (Nat.succ_pos _)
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
          (prior ++ [(.table em, cols T.length 0 "" em.id)]) (by simp) hnk' hrepl (fun _ => ⟨hrepl, hnk'⟩)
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

theorem walk_labelConds (db : Tables α) (S : Stack α) (lv : Level α)
    (tnm : NodeMapping) (ls : LabelExpr) (r tr : Row α)
    (hcols : ∀ c ∈ nodeCols tnm, r ("t." ++ c) = tr c)
    (hcan : tnm.canMatch ls = true) :
    holdsAll db (S ++ [lv ++ [r]]) (labelConds tnm S.length lv.length "t." ls) =
      nodeLabelMatch ls (nodeOf tnm tr) := by
  apply holdsAll_labelConds _ hcan
  intro c hc
  simpa only [Nat.add_zero, hcols c hc] using lookupCol_at S lv [r] 0 r rfl ("t." ++ c)

include hv hlab in
theorem row_var (hu : (relList m).filter (okRel m s snm.label) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hfk : far.length = tnm.key.length)
    (hsk : snm.key ≠ [] ∧ snm.key.length = near.length)
    (hmx : s.length.max = some mx) (hzero : s.length.min = 0 → snm = tnm)
    (hrep : ((nearFarLabels s.dir (.table em)).1 = (nearFarLabels s.dir (.table em)).2 ∧
      near.length = tnm.key.length) ∨ mx ≤ 1)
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
        holdsAll db (S ++ [lv']) (labelConds tnm S.length lv.length "t." s.targetLabels)) := by
  have hT0 : (S ++ [lv]).length = S.length + 1 := by simp
  have hsl' : sl < (S ++ [lv]).length := by rw [hT0]; omega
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
      rfl), ← hq, List.flatMap_map, List.map_flatMap, List.filter_flatMap]
  simp only [List.filter_map, Function.comp_def]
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
      have hnil : evalSelect db (S ++ [lv])
          (walkLength em near far tnm k (S.length + 1) sl sp snm spre prior) = [] := by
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
      simp [hnil]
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
      apply walk_sim hv hlab hu hT hnf htnm hfk k (S ++ [lv]) sl sp snm spre nr
        (historyOf g s.history) prior hsl' hsk.2 hk2.symm
        (fun hpos => by
          rcases hrep with h | h
          · exact ⟨htl.trans h.1.symm, h.2.symm⟩
          · omega)
        hcols (hist_agrees hag hcl hprior) (by rw [hT0]; exact hpb)
  let keep := fun row : OutRow α => holdsAll db (S ++ [lv ++ [lookupCell row]])
    (labelConds tnm S.length lv.length "t." s.targetLabels)
  have hf := hw.filter (p := fun w => nodeLabelMatch s.targetLabels w.2) (q := keep)
    (fun w row ⟨tr, _, hw2, hcols⟩ => by
      dsimp only
      rw [hw2]
      exact (walk_labelConds db S lv tnm s.targetLabels (lookupCell row) tr hcols
        (nodeCanMatch_of_filter htnm hk3)).symm)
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

section VarUnbounded
variable {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)

private theorem evalValues_eq_map (db : Tables α) (T : Stack α) :
    ∀ xs : List Sql.Expr, evalValues db T [] xs = xs.map (evalExpr db T [])
  | [] => rfl
  | _ :: xs => by simp [evalValues, evalValues_eq_map db T xs]

private theorem evalValueLists_eq_map (db : Tables α) (T : Stack α) :
    ∀ xss : List (List Sql.Expr), evalValueLists db T [] xss = xss.map (fun xs => xs.map (evalExpr db T []))
  | [] => rfl
  | xs :: rest => by simp [evalValueLists, evalValues_eq_map, evalValueLists_eq_map db T rest]

private theorem evalNamedExprs_eq_map (db : Tables α) (T : Stack α) :
    ∀ xs : List (String × Sql.Expr), evalNamedExprs db T [] xs = xs.map (fun p => (p.1, evalExpr db T [] p.2))
  | [] => rfl
  | (_, _) :: rest => by simp [evalNamedExprs, evalNamedExprs_eq_map db T rest]

include hv hlab in
private theorem usedIds_contains_eq {s : ExpandSpec} {nl : String} {em : EdgeMapping}
    (hu : (relList m).filter (okRel m s nl) = [.table em])
    {er : Row α} (hem : em ∈ m.edges) (her : er ∈ db em.table)
    {used : List (GEdge α)} {usedIds : List (List (Option α))}
    (hrel : ∀ e ∈ used, ∃ r, EdgeFrom m db r e)
    (hids : ∀ id, id ∈ usedIds ↔ ∃ e ∈ used, EdgeFrom m db (.table em) e ∧ e.id = id) :
    usedIds.contains (em.id.map er) = used.contains (edgeOf em er) := by
  have he : EdgeFrom m db (.table em) (edgeOf em er) := ⟨hem, er, her, rfl⟩
  cases hc : used.contains (edgeOf em er) with
  | true =>
    have hmem : edgeOf em er ∈ used := List.contains_iff_mem.mp hc
    exact List.contains_iff_mem.mpr ((hids _).mpr ⟨edgeOf em er, hmem, he, rfl⟩)
  | false =>
    rw [Bool.eq_false_iff]; intro hct
    obtain ⟨e, heu, heem, heid⟩ := (hids _).mp (List.contains_iff_mem.mp hct)
    have heq : e = edgeOf em er := (edge_eq_iff hv hlab hu he heem).mpr ⟨rfl, heid⟩
    have : edgeOf em er ∈ used := heq ▸ heu
    rw [List.contains_iff_mem.mpr this] at hc; cases hc

private theorem unusedTable_le_append (xs used : List (GEdge α)) (e : GEdge α) :
    (xs.filter fun y => !(used ++ [e]).contains y).length ≤
    (xs.filter fun y => !used.contains y).length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.filter_cons]
    cases hzu : used.contains z with
    | true =>
      have hz2 : (used ++ [e]).contains z = true := by
        simp [List.contains_iff_mem] at hzu ⊢; exact Or.inl hzu
      simp only [hz2, Bool.not_true, Bool.false_eq_true, if_false]; exact ih
    | false =>
      cases hzu2 : (used ++ [e]).contains z with
      | true => simp only [Bool.not_true, Bool.false_eq_true, if_false, Bool.not_false, if_true, List.length_cons]; omega
      | false => simp only [Bool.not_false, if_true, List.length_cons]; omega

private theorem unusedTable_lt_of_mem (xs used : List (GEdge α)) {e : GEdge α}
    (he : e ∈ xs) (hnu : used.contains e = false) :
    (xs.filter fun y => !(used ++ [e]).contains y).length <
    (xs.filter fun y => !used.contains y).length := by
  induction xs with
  | nil => simp at he
  | cons z zs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp he with rfl | hzs
    · have hz2 : (used ++ [e]).contains e = true := List.contains_iff_mem.mpr (by simp)
      simp only [hnu, hz2, Bool.not_true, Bool.false_eq_true, Bool.not_false, if_true, if_false, List.length_cons]
      have := unusedTable_le_append zs used e; omega
    · cases hzu : used.contains z with
      | true =>
        have hz2 : (used ++ [e]).contains z = true := by
          simp [List.contains_iff_mem] at hzu ⊢; exact Or.inl hzu
        simp only [hz2, Bool.not_true, Bool.false_eq_true, if_false]; exact ih hzs
      | false =>
        cases hzu2 : (used ++ [e]).contains z with
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, if_false, Bool.not_false, if_true, List.length_cons]
          have := ih hzs; omega
        | false =>
          simp only [Bool.not_false, if_true, List.length_cons]
          have := ih hzs; omega

include hv hlab in
private theorem walksFrom_nil_of_gt_table {s : ExpandSpec} {nl : String} {em : EdgeMapping}
    {near far : List String} {tnm : NodeMapping}
    (hu : (relList m).filter (okRel m s nl) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hrep : (nearFarLabels s.dir (.table em)).1 = (nearFarLabels s.dir (.table em)).2) :
    ∀ (k : Nat) (nm : NodeMapping) (nr : Row α) (used : List (GEdge α)),
      nm.label = (nearFarLabels s.dir (.table em)).1 →
      ((db em.table).map (edgeOf em) |>.filter fun e => !used.contains e).length < k →
      walksFrom (graphOf m db) s k (nodeOf nm nr) used = []
  | 0, _, _, _, _, hlt => by omega
  | k + 1, nm, nr, used, hnl, hlt => by
    rw [walk_step hv hlab hu hT hnf htnm k nm nr used hnl]
    rw [List.flatMap_eq_nil_iff]
    intro er her
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      rw [List.flatMap_eq_nil_iff]
      intro tr _
      have htl : tnm.label = (nearFarLabels s.dir (.table em)).1 := by
        have hmem : tnm ∈ m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) := by
          rw [htnm]; simp
        have h2 : tnm.label = (nearFarLabels s.dir (.table em)).2 := by simpa using (List.mem_filter.mp hmem).2
        rw [h2, hrep]
      have hlt' : (((db em.table).map (edgeOf em)).filter fun e => !(used ++ [edgeOf em er]).contains e).length < k := by
        have := unusedTable_lt_of_mem ((db em.table).map (edgeOf em)) used (List.mem_map_of_mem her) hcond.2
        omega
      rw [walksFrom_nil_of_gt_table hu hT hnf htnm hrep k tnm tr (used ++ [edgeOf em er]) htl hlt']
      rfl
    · rfl

private theorem forall2_map_left_snd {R : (List (GEdge α) × GNode α) → Row α → Prop}
    (hR : ∀ e w r, R w r → R (e :: w.1, w.2) r) (e : GEdge α) :
    ∀ {ws : List (List (GEdge α) × GNode α)} {rs : List (Row α)},
      Forall2 R ws rs → Forall2 R (ws.map fun w => (e :: w.1, w.2)) rs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (hR e _ _ h) (forall2_map_left_snd hR e hs)

include hv hlab in
private theorem recTrailStep_sim {s : ExpandSpec} {nl : String} {em : EdgeMapping}
    {near far : List String} {tnm : NodeMapping}
    (hu : (relList m).filter (okRel m s nl) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hrep : (nearFarLabels s.dir (.table em)).1 = (nearFarLabels s.dir (.table em)).2) :
    ∀ (k : Nat) (nm : NodeMapping) (nr : Row α) (used : List (GEdge α)) (usedIds : List (List (Option α))),
      nm.label = (nearFarLabels s.dir (.table em)).1 →
      (∀ e ∈ used, ∃ r, EdgeFrom m db r e) →
      (∀ id, id ∈ usedIds ↔ ∃ e ∈ used, EdgeFrom m db (.table em) e ∧ e.id = id) →
      Forall2 (fun w (r : Row α) => ∃ tr ∈ db tnm.table, w.2 = nodeOf tnm tr ∧ ∀ c ∈ nodeCols tnm, r ("t." ++ c) = tr c)
        (walksFrom (graphOf m db) s (k + 1) (nodeOf nm nr) used)
        (recTrailStep (db em.table) (db tnm.table) near far em.id tnm.key (k + 1) (nm.key.map nr) usedIds)
  | 0, nm, nr, used, usedIds, hnl, hrel, hids => by
    have hem : em ∈ m.edges := by have := (okRel_of_filter hu).1; simpa [relList] using this
    rw [walk_step hv hlab hu hT hnf htnm 0 nm nr used hnl, recTrailStep]
    refine Forall2.flatMap_same fun er her => ?_
    dsimp only
    rw [usedIds_contains_eq hv hlab hu hem her hrel hids]
    split
    · simp only [walksFrom, List.flatMap_map, List.map_cons, List.map_nil, flatMap_single_eq_map]
      refine Forall2.map_same fun tr htr => ⟨tr, (List.mem_filter.mp htr).1, rfl, fun c _ => ?_⟩
      cases c; rfl
    · exact .nil
  | k + 1, nm, nr, used, usedIds, hnl, hrel, hids => by
    have hem : em ∈ m.edges := by have := (okRel_of_filter hu).1; simpa [relList] using this
    have htl : tnm.label = (nearFarLabels s.dir (.table em)).1 := by
      have hmem : tnm ∈ m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) := by
        rw [htnm]; simp
      have h2 : tnm.label = (nearFarLabels s.dir (.table em)).2 := by simpa using (List.mem_filter.mp hmem).2
      rw [h2, hrep]
    rw [walk_step hv hlab hu hT hnf htnm (k + 1) nm nr used hnl, recTrailStep]
    refine Forall2.flatMap_same fun er her => ?_
    dsimp only
    rw [usedIds_contains_eq hv hlab hu hem her hrel hids]
    split
    · refine Forall2.flatMap_same fun tr _ => ?_
      have hrel' : ∀ e ∈ used ++ [edgeOf em er], ∃ r, EdgeFrom m db r e := by
        intro e he; rcases List.mem_append.mp he with h1 | h2
        · exact hrel e h1
        · simp at h2; subst h2; exact ⟨.table em, hem, er, her, rfl⟩
      have hids' : ∀ id, id ∈ usedIds ++ [em.id.map er] ↔ ∃ e ∈ used ++ [edgeOf em er], EdgeFrom m db (.table em) e ∧ e.id = id := by
        intro id; simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro (h1 | rfl)
          · obtain ⟨e, heu, heem, rfl⟩ := (hids id).mp h1; exact ⟨e, Or.inl heu, heem, rfl⟩
          · exact ⟨edgeOf em er, Or.inr rfl, ⟨hem, er, her, rfl⟩, rfl⟩
        · rintro ⟨e, heu | rfl, heem, rfl⟩
          · exact Or.inl ((hids _).mpr ⟨e, heu, heem, rfl⟩)
          · exact Or.inr rfl
      have ih := recTrailStep_sim hu hT hnf htnm hrep k tnm tr (used ++ [edgeOf em er]) (usedIds ++ [em.id.map er]) htl hrel' hids'
      exact forall2_map_left_snd (fun _ _ _ h => h) (edgeOf em er) ih
    · exact .nil

include hv hlab in
theorem row_var_unbounded {s : ExpandSpec} {em : EdgeMapping} {near far : List String}
    {tnm snm : NodeMapping} {sl sp : Nat} {spre : String} {F : Frag}
    {prior : List (RelMapping × List Sql.Expr)} {S : Stack α} {lv : Level α} {g : BRow α}
    (hu : (relList m).filter (okRel m s snm.label) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hsk : snm.key ≠ [] ∧ snm.key.length = near.length)
    (hmx : s.length.max = none) (hzero : s.length.min = 0 → snm = tnm)
    (hrep : (nearFarLabels s.dir (.table em)).1 = (nearFarLabels s.dir (.table em)).2)
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre)) (hsl : sl ≤ S.length)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
          | some h => (h, Slot.untracked) :: F.ctx
          | none => F.ctx) g' (S ++ [lv']) ∧
        Closed ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
          | some h => (h, Slot.untracked) :: F.ctx
          | none => F.ctx) g')
      (expandVar (graphOf m db) s g)
      ((evalFroms db S [.item (.recTrail em.table near far em.id tnm.table tnm.key (nodeCols tnm)
          s.length.min (nodeKey sl sp snm spre)
          ((nodeCols tnm).map fun c => ("t." ++ c, Sql.Expr.col sl sp (spre ++ c)))
          ((prior.filter fun p => p.1 == .table em).map (·.2)) [])] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) (labelConds tnm S.length lv.length "t." s.targetLabels)) := by
  simp only [evalFroms, evalItem, evalKeyFilters, evalRecTrailKeyFiltered, List.isEmpty_nil, ↓reduceIte,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hok := okRel_of_filter hu
  obtain ⟨_, hk2, hk3⟩ := okRel_parts hok.2
  have htm : tnm ∈ m.nodes := by
    have : tnm ∈ m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) := by rw [htnm]; simp
    exact (List.mem_filter.mp this).1
  have htl : tnm.label = (nearFarLabels s.dir (.table em)).2 := by
    have : tnm ∈ m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) := by rw [htnm]; simp
    simpa using (List.mem_filter.mp this).2
  have hem : em ∈ m.edges := by have := hok.1; simpa [relList] using this
  rcases hag s.source _ hsrc with ⟨hsnm, nr, hnr, hgs, hcols⟩ | ⟨hnull, hcols⟩
  rotate_left
  · simp only [expandVar, hnull]
    have hsk_eval : evalValues db (S ++ [lv]) [] (nodeKey sl sp snm spre) = snm.key.map (fun _ => (none : Option α)) := by
      rw [evalValues_eq_map]; simp only [nodeKey, List.map_map, Function.comp_def, evalExpr]
      exact List.map_congr_left fun c hc => hcols c (mem_nodeCols_key hc)
    have hany : (evalValues db (S ++ [lv]) [] (nodeKey sl sp snm spre)).any Option.isNone = true := by
      rw [hsk_eval]
      obtain ⟨c, hcm⟩ := List.exists_mem_of_ne_nil _ hsk.1
      exact List.any_eq_true.mpr ⟨none, List.mem_map.mpr ⟨c, hcm, rfl⟩, rfl⟩
    simp [evalRecTrail, hany]; exact .nil
  · simp only [expandVar, hgs, hmx, expandUnbounded]
    have hsk_eval : evalValues db (S ++ [lv]) [] (nodeKey sl sp snm spre) = snm.key.map nr := by
      rw [evalValues_eq_map]; simp only [nodeKey, List.map_map, Function.comp_def, evalExpr]
      exact List.map_congr_left fun c hc => hcols c (mem_nodeCols_key hc)
    have hnone_false : ((snm.key.map nr).any Option.isNone || (snm.key.map nr).isEmpty) = false := by
      have hne : (snm.key.map nr).isEmpty = false := by
        cases h : snm.key with | nil => exact absurd h hsk.1 | cons _ _ => rfl
      have hna : (snm.key.map nr).any Option.isNone = false := by
        rw [Bool.eq_false_iff]; intro ha
        obtain ⟨x, hx, hxn⟩ := List.any_eq_true.mp ha
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        have := (hv.1 snm hsnm).1 nr hnr c hc
        cases hrc : nr c <;> simp_all
      simp [hne, hna]
    simp only [evalRecTrail, hsk_eval, hnone_false, Bool.false_eq_true, if_false, List.map_flatMap, List.filter_flatMap]
    simp only [List.filter_map, Function.comp_def]
    -- Show G.edges.length ≥ (db em.table).length and tail range maps to []
    have hle : (db em.table).length ≤ (graphOf m db).edges.length := by
      have hfm : ∀ {β γ : Type} (f : β → List γ) (l : List β) (x : β), x ∈ l → (f x).length ≤ (l.flatMap f).length := by
        intro β γ f l x hx
        induction l with
        | nil => simp at hx
        | cons y ys ih =>
          simp only [List.flatMap_cons, List.length_append]
          rcases List.mem_cons.mp hx with rfl | hys
          · omega
          · have := ih hys; omega
      have h1 := hfm (fun e => (db e.table).map (edgeOf e)) m.edges em hem
      simp only [List.length_map] at h1
      simp only [graphOf, List.length_append]
      omega
    have hrange_eq :
        ((List.range' s.length.min ((graphOf m db).edges.length + 1 - s.length.min)).flatMap fun k =>
          ((walksFrom (graphOf m db) s k (nodeOf snm nr) (historyOf g s.history)).filter
            fun w => nodeLabelMatch s.targetLabels w.2).map fun w =>
            setB (match s.history with | some h => setB g h (.path (historyOf g s.history ++ w.1)) | none => g)
              s.target (.node w.2)) =
        ((List.range' s.length.min ((db em.table).length + 1 - s.length.min)).flatMap fun k =>
          ((walksFrom (graphOf m db) s k (nodeOf snm nr) (historyOf g s.history)).filter
            fun w => nodeLabelMatch s.targetLabels w.2).map fun w =>
            setB (match s.history with | some h => setB g h (.path (historyOf g s.history ++ w.1)) | none => g)
              s.target (.node w.2)) := by
      have hsplit : (graphOf m db).edges.length + 1 - s.length.min =
          ((db em.table).length + 1 - s.length.min) +
            ((graphOf m db).edges.length + 1 - max s.length.min ((db em.table).length + 1)) := by omega
      rw [hsplit, ← List.range'_append, List.flatMap_append]
      have htail : (List.range' (s.length.min + ((db em.table).length + 1 - s.length.min))
          ((graphOf m db).edges.length + 1 - max s.length.min ((db em.table).length + 1))).flatMap (fun k =>
          ((walksFrom (graphOf m db) s k (nodeOf snm nr) (historyOf g s.history)).filter
            fun w => nodeLabelMatch s.targetLabels w.2).map fun w =>
            setB (match s.history with | some h => setB g h (.path (historyOf g s.history ++ w.1)) | none => g)
              s.target (.node w.2)) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro k hk
        simp only [List.mem_range'] at hk
        have hkgt : (db em.table).length < k := by omega
        have hlt : (((db em.table).map (edgeOf em)).filter fun e => !(historyOf g s.history).contains e).length < k := by
          have := List.length_filter_le (fun e => !(historyOf g s.history).contains e) ((db em.table).map (edgeOf em))
          rw [List.length_map] at this; omega
        rw [walksFrom_nil_of_gt_table hv hlab hu hT hnf htnm hrep k snm nr (historyOf g s.history) hk2.symm hlt]
        rfl
      rw [Nat.one_mul, htail, List.append_nil]
    refine hrange_eq ▸ ?_
    have hha := hist_agrees hag hcl hprior
    have hrel_used : ∀ e ∈ historyOf g s.history, ∃ r, EdgeFrom m db r e := by
      have aux : ∀ {hs : List (GEdge α)} {ps : List (RelMapping × List Sql.Expr)},
          Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db (S ++ [lv]) []) = h.id) hs ps →
          ∀ e ∈ hs, ∃ r, EdgeFrom m db r e := by
        intro hs ps hfa
        induction hfa with
        | nil => intro _ he; simp at he
        | cons hp _ ih =>
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨_, hp.1⟩
          · exact ih e he'
      exact aux hha
    have hids_used : ∀ id, id ∈ evalValueLists db (S ++ [lv]) [] ((prior.filter fun p => p.1 == .table em).map (·.2)) ↔
        ∃ e ∈ historyOf g s.history, EdgeFrom m db (.table em) e ∧ e.id = id := by
      rw [evalValueLists_eq_map, List.map_map]
      have aux : ∀ {hs : List (GEdge α)} {ps : List (RelMapping × List Sql.Expr)},
          Forall2 (fun h p => EdgeFrom m db p.1 h ∧ p.2.map (evalExpr db (S ++ [lv]) []) = h.id) hs ps →
          ∀ id, id ∈ (ps.filter fun p => p.1 == .table em).map (fun x => x.2.map (evalExpr db (S ++ [lv]) [])) ↔
            ∃ e ∈ hs, EdgeFrom m db (.table em) e ∧ e.id = id := by
        intro hs ps hfa
        induction hfa with
        | nil => intro _; simp
        | @cons e p _ _ hp _ ih =>
          intro id
          simp only [List.filter_cons, List.mem_cons]
          by_cases hpe : p.1 = .table em
          · simp only [hpe, beq_self_eq_true, if_true, List.map_cons, List.mem_cons]
            rw [ih id]
            constructor
            · rintro (rfl | ⟨e', he', heem, rfl⟩)
              · exact ⟨e, Or.inl rfl, hpe ▸ hp.1, hp.2.symm⟩
              · exact ⟨e', Or.inr he', heem, rfl⟩
            · rintro ⟨e', rfl | he', heem, rfl⟩
              · exact Or.inl hp.2.symm
              · exact Or.inr ⟨e', he', heem, rfl⟩
          · simp only [show (p.1 == .table em) = false from by simpa using hpe, Bool.false_eq_true, if_false]
            rw [ih id]
            constructor
            · rintro ⟨e', he', heem, rfl⟩; exact ⟨e', Or.inr he', heem, rfl⟩
            · rintro ⟨e', rfl | he', heem, rfl⟩
              · exact absurd ((edge_eq_iff hv hlab hu heem hp.1).mp rfl).1 hpe
              · exact ⟨e', he', heem, rfl⟩
      exact aux hha
    refine Forall2.flatMap_same (fun k hk => ?_)
    have hw : Forall2 (fun w (r : Row α) => ∃ tr ∈ db tnm.table, w.2 = nodeOf tnm tr ∧ ∀ c ∈ nodeCols tnm, r ("t." ++ c) = tr c)
        (walksFrom (graphOf m db) s k (nodeOf snm nr) (historyOf g s.history))
        (Nat.rec
          [lookupCell (evalNamedExprs db (S ++ [lv]) [] ((nodeCols tnm).map fun c => ("t." ++ c, Sql.Expr.col sl sp (spre ++ c))))]
          (fun k' _ => recTrailStep (db em.table) (db tnm.table) near far em.id tnm.key (k' + 1) (snm.key.map nr)
              (evalValueLists db (S ++ [lv]) [] ((prior.filter fun p => p.1 == .table em).map (·.2))))
          k) := by
      cases k with
      | zero =>
        have hz : s.length.min = 0 := by simp [List.mem_range'] at hk; omega
        obtain rfl := hzero hz
        simp only [walksFrom]
        apply Forall2.cons _ Forall2.nil
        refine ⟨nr, hnr, rfl, fun c hm => ?_⟩
        rw [evalNamedExprs_eq_map, List.map_map]
        have hnd : ((((nodeCols snm).map fun c => ("t." ++ c, Sql.Expr.col sl sp (spre ++ c))).map
            fun p => (p.1, evalExpr db (S ++ [lv]) [] p.2)).map (·.1)).Nodup := by
          rw [List.map_map, List.map_map]
          exact nodup_map_inj (fun a b h => string_append_left_cancel "t." a b h) (uniqueBy_id_nodup _)
        have hmem_pair : ("t." ++ c, evalExpr db (S ++ [lv]) [] (Sql.Expr.col sl sp (spre ++ c))) ∈
            ((nodeCols snm).map fun x => ("t." ++ x, evalExpr db (S ++ [lv]) [] (Sql.Expr.col sl sp (spre ++ x)))) :=
          List.mem_map.mpr ⟨c, hm, rfl⟩
        have hlk : lookupCell ((nodeCols snm).map fun x => ("t." ++ x, evalExpr db (S ++ [lv]) [] (Sql.Expr.col sl sp (spre ++ x)))) ("t." ++ c) =
            evalExpr db (S ++ [lv]) [] (Sql.Expr.col sl sp (spre ++ c)) := by
          have hnd' : (((nodeCols snm).map fun x => ("t." ++ x, evalExpr db (S ++ [lv]) [] (Sql.Expr.col sl sp (spre ++ x)))).map (·.1)).Nodup := by
            simpa [List.map_map] using hnd
          have aux : ∀ (rows : List (String × Option α)) (k : String) (v : Option α),
              (rows.map (·.1)).Nodup → (k, v) ∈ rows → lookupCell rows k = v := by
            intro rows k v hnd_r hmem_r
            induction rows with
            | nil => simp at hmem_r
            | cons p ps ih =>
              simp only [List.map_cons, List.nodup_cons] at hnd_r
              simp only [lookupCell, List.find?_cons]
              rcases List.mem_cons.mp hmem_r with rfl | hps
              · simp
              · have hne : (p.1 == k) = false := by
                  rw [beq_eq_false_iff_ne]; intro heq; rw [heq] at hnd_r
                  exact hnd_r.1 (List.mem_map.mpr ⟨_, hps, rfl⟩)
                rw [hne]; exact ih hnd_r.2 hps
          exact aux _ _ _ hnd' hmem_pair
        simpa [evalExpr, hcols c hm] using hlk
      | succ k' =>
        exact recTrailStep_sim hv hlab hu hT hnf htnm hrep k' snm nr (historyOf g s.history)
          (evalValueLists db (S ++ [lv]) [] ((prior.filter fun p => p.1 == .table em).map (·.2)))
          hk2.symm hrel_used hids_used
    have hw' : Forall2 (fun w (r : Row α) => ∃ tr ∈ db tnm.table, w.2 = nodeOf tnm tr ∧ ∀ c ∈ nodeCols tnm, r ("t." ++ c) = tr c)
        (walksFrom (graphOf m db) s k (nodeOf snm nr) (historyOf g s.history))
        (match k with
          | 0 => [lookupCell (evalNamedExprs db (S ++ [lv]) [] ((nodeCols tnm).map fun c => ("t." ++ c, Sql.Expr.col sl sp (spre ++ c))))]
          | k' + 1 => recTrailStep (db em.table) (db tnm.table) near far em.id tnm.key (k' + 1) (snm.key.map nr)
              (evalValueLists db (S ++ [lv]) [] ((prior.filter fun p => p.1 == .table em).map (·.2)))) := by
      cases k <;> exact hw
    let keep := fun row : Row α => holdsAll db (S ++ [lv ++ [row]])
      (labelConds tnm S.length lv.length "t." s.targetLabels)
    have hf := hw'.filter (p := fun w => nodeLabelMatch s.targetLabels w.2) (q := keep)
      (fun w row ⟨tr, _, hw2, hcols⟩ => by
        dsimp only
        rw [hw2]
        exact (walk_labelConds db S lv tnm s.targetLabels row tr hcols
          (nodeCanMatch_of_filter htnm hk3)).symm)
    refine hf.map (fun w row ⟨tr, htr, hw2, hcl'⟩ => ?_)
    have hA0 : Agrees m db F.ctx g (S ++ [lv ++ [row]]) :=
      Agrees.grow S lv _ lv.length (Nat.le_refl _) hFsc hag
    have hbase : Agrees m db (match s.history with
        | some h => (h, Slot.untracked) :: F.ctx
        | none => F.ctx) (match s.history with
        | some h => setB g h (.path (historyOf g s.history ++ w.1))
        | none => g) (S ++ [lv ++ [row]]) ∧
        Closed (match s.history with
        | some h => (h, Slot.untracked) :: F.ctx
        | none => F.ctx) (match s.history with
        | some h => setB g h (.path (historyOf g s.history ++ w.1))
        | none => g) := by
      cases s.history with
      | none => exact ⟨hA0, hcl⟩
      | some h => exact ⟨hA0.cons h trivial, hcl.setB h _ _⟩
    refine ⟨hbase.1.cons s.target (Or.inl ⟨htm, tr, htr, by rw [hw2], fun col hc => ?_⟩), hbase.2.setB _ _ _⟩
    have := lookupCol_at S lv [row] 0 _ rfl ("t." ++ col)
    simp only [Nat.add_zero] at this
    rw [this]; exact hcl' col hc

include hv hlab in
/-- When `nearL ≠ farL`, no walk of length `k ≥ 2` exists on `graphOf m db`. -/
theorem walksFrom_disjoint_ge2 {s : ExpandSpec} {nl : String} {em : EdgeMapping} {near far : List String} {tnm : NodeMapping}
    (hu : (relList m).filter (okRel m s nl) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hdisj : (nearFarLabels s.dir (.table em)).1 ≠ (nearFarLabels s.dir (.table em)).2)
    (snm : NodeMapping) (nr : Row α) (used : List (GEdge α))
    (hnl : snm.label = (nearFarLabels s.dir (.table em)).1) :
    ∀ k, 2 ≤ k → walksFrom (graphOf m db) s k (nodeOf snm nr) used = [] := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [walk_step hv hlab hu hT hnf htnm (k' + 1) snm nr used hnl]
  apply List.flatMap_eq_nil_iff.mpr; intro er _
  split
  · apply List.flatMap_eq_nil_iff.mpr; intro tr _
    have htl : tnm.label = (nearFarLabels s.dir (.table em)).2 := by
      have : tnm ∈ m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) := by rw [htnm]; simp
      simpa using (List.mem_filter.mp this).2
    have hstep2 : walksFrom (graphOf m db) s (k' + 1) (nodeOf tnm tr) (used ++ [edgeOf em er]) = [] := by
      unfold walksFrom
      rw [walk_edges hT (fun e hf => by simp [hf])]
      apply List.flatMap_eq_nil_iff.mpr; intro er2 _
      have hne : ((ends s.dir (edgeOf em er2)).1.1 == (nodeOf tnm tr).label) = false := by
        rw [beq_eq_false_iff_ne]
        have h1 : (ends s.dir (edgeOf em er2)).1.1 = (nearFarLabels s.dir (.table em)).1 := by
          cases s.dir <;> rfl
        rw [h1, nodeOf, htl]; exact hdisj
      simp [hne]
    simp [hstep2]
  · rfl

include hv hlab in
private theorem disjointWalks {s : ExpandSpec} {em : EdgeMapping}
    {near far : List String} {tnm snm : NodeMapping}
    (hu : (relList m).filter (okRel m s snm.label) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hdisj : (nearFarLabels s.dir (.table em)).1 ≠ (nearFarLabels s.dir (.table em)).2)
    (nr : Row α) (g : BRow α) (k : Nat) (hk : k ≠ 1)
    (hzero : s.length.min = 0 → snm.canMatch s.targetLabels = false)
    (hmin : s.length.min ≤ k) :
    (walksFrom (graphOf m db) s k (nodeOf snm nr) (historyOf g s.history)).filter
      (fun w => nodeLabelMatch s.targetLabels w.2) = [] := by
  obtain ⟨_, hnl, _⟩ := okRel_parts (okRel_of_filter hu).2
  cases k with
  | zero =>
    have hz := hzero (by omega)
    simp [walksFrom, nodeLabelMatch_of_not_canMatch hz nr]
  | succ k =>
    rw [walksFrom_disjoint_ge2 hv hlab hu hT hnf htnm hdisj snm nr _ hnl.symm _ (by omega)]
    rfl

include hv hlab in
/-- A disjoint-label range containing depth one reduces to a single hop. -/
theorem row_var_disjoint_one {F : Frag} (hu : (relList m).filter (okRel m s snm.label) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hfk : far.length = tnm.key.length)
    (hsk : snm.key ≠ [] ∧ snm.key.length = near.length)
    (hmin : s.length.min ≤ 1) (hmax : s.length.max.all (1 ≤ ·) = true)
    (hzero : s.length.min = 0 → snm.canMatch s.targetLabels = false)
    (hdisj : (nearFarLabels s.dir (.table em)).1 ≠ (nearFarLabels s.dir (.table em)).2)
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre)) (hsl : sl ≤ S.length)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hpb : (prior.all fun p => p.2.all (·.levelsBelow (S.length + 1))) = true)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
          | some h => (h, Slot.untracked) :: F.ctx
          | none => F.ctx) g' (S ++ [lv']) ∧
        Closed ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
          | some h => (h, Slot.untracked) :: F.ctx
          | none => F.ctx) g')
      (expandVar (graphOf m db) s g)
      ((evalFroms db S [.item (.lateral (walkLength em near far tnm 1 (S.length + 1) sl sp snm spre prior))] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) (labelConds tnm S.length lv.length "t." s.targetLabels)) := by
  let s1 : ExpandSpec := { s with length := ⟨1, some 1⟩ }
  have hexp_eq : expandVar (graphOf m db) s g = expandVar (graphOf m db) s1 g := by
    rcases hag s.source _ hsrc with ⟨_, nr, _, hgs, _⟩ | ⟨hnull, _⟩
    · let G := graphOf m db
      let rows (k : Nat) := ((walksFrom G s k (nodeOf snm nr) (historyOf g s.history)).filter
        fun w => nodeLabelMatch s.targetLabels w.2).map fun w =>
          setB (match s.history with
            | some h => setB g h (.path (historyOf g s.history ++ w.1))
            | none => g) s.target (.node w.2)
      have hrows (k : Nat) (hk : k ≠ 1) (hlo : s.length.min ≤ k) : rows k = [] := by
        simp only [rows, G, disjointWalks hv hlab hu hT hnf htnm hdisj nr g k hk hzero hlo, List.map_nil]
      have htail (n : Nat) : (List.range' 2 n).flatMap rows = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro k hk
        simp only [List.mem_range', Nat.one_mul] at hk
        obtain ⟨i, _, rfl⟩ := hk
        exact hrows _ (by omega) (by omega)
      have hbound (mx : Nat) (hm : 1 ≤ mx) :
          (List.range' s.length.min (mx + 1 - s.length.min)).flatMap rows = rows 1 := by
        have hsplit : mx + 1 - s.length.min = (1 - s.length.min) + (1 + (mx - 1)) := by omega
        rw [hsplit, ← List.range'_append, List.flatMap_append,
          show s.length.min + 1 * (1 - s.length.min) = 1 by omega]
        have hhead : (List.range' s.length.min (1 - s.length.min)).flatMap rows = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro k hk
          simp only [List.mem_range', Nat.one_mul] at hk
          obtain ⟨i, hi, rfl⟩ := hk
          exact hrows _ (by omega) (by omega)
        rw [show 1 + (mx - 1) = (mx - 1) + 1 by omega]
        simp [hhead, List.range'_succ, htail]
      have hone : expandVar G s1 g = rows 1 := by
        simp only [expandVar, s1, hgs, Nat.reduceAdd, Nat.reduceSub, List.range'_succ,
          List.range'_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, rows]
        rfl
      rw [hone]
      cases hmx : s.length.max with
      | some mx =>
        simpa only [expandVar, hgs, hmx, rows, G] using hbound mx (by simpa [hmx] using hmax)
      | none =>
        simp only [expandVar, hgs, hmx, expandUnbounded]
        change (List.range' s.length.min (G.edges.length + 1 - s.length.min)).flatMap rows = rows 1
        by_cases hlen : 1 ≤ G.edges.length
        · exact hbound _ hlen
        · have hlen0 : G.edges.length = 0 := by omega
          have hnil : G.edges = [] := List.eq_nil_of_length_eq_zero hlen0
          have hrows1 : rows 1 = [] := by simp [rows, walksFrom, hnil]
          rw [hrows1, hlen0]
          apply List.flatMap_eq_nil_iff.mpr; intro k hk
          simp only [List.mem_range', Nat.one_mul] at hk
          obtain ⟨i, hi, rfl⟩ := hk
          exact hrows _ (by omega) (by omega)
    · simp [expandVar, hnull, s1]
  rw [hexp_eq]
  have hrv := row_var (s := s1) (mx := 1) (c := walkLength em near far tnm 1 (S.length + 1) sl sp snm spre prior) (cs := [])
    hv hlab hu hT hnf htnm hfk hsk rfl (fun h => by simp [s1] at h) (Or.inr (Nat.le_refl 1))
    hsrc hsl hFsc hprior hpb (by simp [s1]) hag hcl
  simpa [s1] using hrv

include hv hlab in
/-- A disjoint-label range without depth one produces a typed empty relation. -/
theorem row_var_disjoint_empty {F : Frag} (hu : (relList m).filter (okRel m s snm.label) = [.table em])
    (hT : (relList m).filter (fun r => labelMatch s.relTypes r.type) = [.table em])
    (hnf : nearFarKeys s.dir em = (near, far))
    (htnm : m.nodes.filter (fun x => x.label == (nearFarLabels s.dir (.table em)).2) = [tnm])
    (hminmax : ¬ (s.length.min ≤ 1 ∧ s.length.max.all (1 ≤ ·) = true))
    (hzero : s.length.min = 0 → snm.canMatch s.targetLabels = false)
    (hdisj : (nearFarLabels s.dir (.table em)).1 ≠ (nearFarLabels s.dir (.table em)).2)
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre))
    (hag : Agrees m db F.ctx g (S ++ [lv])) :
    Forall2 (fun g' lv' =>
        Agrees m db ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
          | some h => (h, Slot.untracked) :: F.ctx
          | none => F.ctx) g' (S ++ [lv']) ∧
        Closed ((s.target, .node S.length lv.length tnm "t.") :: match s.history with
          | some h => (h, Slot.untracked) :: F.ctx
          | none => F.ctx) g')
      (expandVar (graphOf m db) s g)
      ((evalFroms db S [.item (.derived (emptyWalk tnm S.length))] [lv]).filter fun lv' =>
        holdsAll db (S ++ [lv']) (labelConds tnm S.length lv.length "t." s.targetLabels)) := by
  have hrhs : (evalFroms db S [.item (.derived (emptyWalk tnm S.length))] [lv]).filter
      (fun lv' => holdsAll db (S ++ [lv']) (labelConds tnm S.length lv.length "t." s.targetLabels)) = [] := by
    have hfalse : ((db tnm.table).map (fun row => [row])).filter (fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr (by simp)
    simp [emptyWalk, evalFroms, evalItem, evalSelect, holdsAll, evalExpr, isTrue, truthOf, Scalar.ofLit_bool,
      Scalar.truth_ofBool, orderRows_nil, window, hfalse]
  rw [hrhs]
  have hlhs : expandVar (graphOf m db) s g = [] := by
    rcases hag s.source _ hsrc with ⟨_, nr, _, hgs, _⟩ | ⟨hnull, _⟩
    · have hempty (mx : Nat) (hm : 1 ≤ mx → s.length.max.all (1 ≤ ·) = true) :
          (List.range' s.length.min (mx + 1 - s.length.min)).flatMap (fun k =>
            ((walksFrom (graphOf m db) s k (nodeOf snm nr) (historyOf g s.history)).filter
              fun w => nodeLabelMatch s.targetLabels w.2).map fun w =>
                setB (match s.history with
                  | some h => setB g h (.path (historyOf g s.history ++ w.1))
                  | none => g) s.target (.node w.2)) = [] := by
        apply List.flatMap_eq_nil_iff.mpr; intro k hk
        simp only [List.mem_range', Nat.one_mul] at hk
        obtain ⟨i, hi, rfl⟩ := hk
        have hk : s.length.min + i ≠ 1 := fun h => hminmax ⟨by omega, hm (by omega)⟩
        rw [disjointWalks hv hlab hu hT hnf htnm hdisj nr g _ hk hzero (by omega)]
        rfl
      cases hmx : s.length.max with
      | none =>
        simpa only [expandVar, hgs, hmx, expandUnbounded] using
          hempty (graphOf m db).edges.length (fun _ => by simp [hmx])
      | some mx =>
        simpa only [expandVar, hgs, hmx] using hempty mx (fun hm => by simpa [hmx] using hm)
    · simp [expandVar, hnull]
  rw [hlhs]; exact .nil

end VarUnbounded

end CypherLean
