import CypherLean.Proof.Computed

/-!
# Hops over ranked computed relationships (LATERAL … ORDER BY … LIMIT)
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

theorem insertBy_map {lt : β → β → Bool} {lt' : γ → γ → Bool} {f : β → γ}
    (h : ∀ x y, lt' (f x) (f y) = lt x y) (x : β) :
    ∀ l : List β, insertBy lt' (f x) (l.map f) = (insertBy lt x l).map f
  | [] => rfl
  | y :: ys => by
    simp only [List.map_cons, insertBy, h]
    split <;> simp [insertBy_map h x ys]

theorem sortBy_map {lt : β → β → Bool} {lt' : γ → γ → Bool} {f : β → γ}
    (h : ∀ x y, lt' (f x) (f y) = lt x y) (l : List β) : sortBy lt' (l.map f) = (sortBy lt l).map f := by
  unfold sortBy
  suffices ∀ acc : List β, (l.map f).foldl (fun acc x => insertBy lt' x acc) (acc.map f) =
      (l.foldl (fun acc x => insertBy lt x acc) acc).map f by simpa using this []
  induction l with
  | nil => intro acc; rfl
  | cons x xs ih => intro acc; simp only [List.map_cons, List.foldl_cons, insertBy_map h]; exact ih _

theorem window_zero (lim : Option Nat) (rows : List β) :
    window 0 lim rows = match lim with
      | some n => rows.take n
      | none => rows := by
  cases lim <;> rfl

theorem evalItems_eq (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ items : List (Sql.Expr × String), evalItems db T grp items = items.map fun q => (q.2, evalExpr db T grp q.1)
  | [] => rfl
  | (e, n) :: rest => by simp [evalItems, evalItems_eq db T grp rest]

theorem cmpKeys_nil (x y : List (Option α)) : cmpKeys [] x y = .eq := by cases x <;> cases y <;> rfl

/-- The ORDER BY cells of a ranked relationship's subquery are its ranking keys. -/
theorem rank_keys (ob : List (PExpr × SortDir)) (A : Nat) (pre : List (Sql.Expr × String))
    (hA : pre.length = A) (key : PExpr → Sql.Expr) (val : Sql.Expr → Option α) (kv : PExpr → Option α)
    (hk : ∀ k ∈ ob, val (key k.1) = kv k.1) :
    let x := (pre ++ (ob.zip (List.range ob.length)).map fun p => (key p.1.1, s!"k{p.2}")).map fun q => (q.2, val q.1)
    (((List.range ob.length).zip ob).map fun p => (A + p.1, p.2.2, NullsOrder.last)).map
        (fun k => x[k.1]?.bind (·.2)) = ob.map fun k => kv k.1 := by
  intro x
  rw [List.map_map]
  have hlen : (List.range ob.length).length = ob.length := by simp
  have hz : ob = ((List.range ob.length).zip ob).map Prod.snd := (List.map_snd_zip (by simp)).symm
  conv => rhs; rw [hz, List.map_map]
  apply List.map_congr_left
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  have hj' : j < ob.length := by simp at hj; omega
  simp only [Function.comp, List.getElem_zip, List.getElem_range]
  simp only [x, List.map_append, List.getElem?_append_right (by simp [hA] : (pre.map _).length ≤ A + j),
    List.length_map, hA, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_zip_eq_some]
  have hzj : (ob.zip (List.range ob.length))[j]? = some (ob[j], j) := by
    rw [List.getElem?_eq_getElem (by simp; exact hj')]
    simp
  rw [hzj]
  simp [hk _ (List.getElem_mem hj')]

theorem rank_dirs (ob : List (PExpr × SortDir)) (A : Nat) :
    (((List.range ob.length).zip ob).map fun p => (A + p.1, p.2.2, NullsOrder.last)).map (fun k => (k.2.1, k.2.2)) =
      ob.map fun k => (k.2, NullsOrder.last) := by
  rw [List.map_map]
  have hz : ob = ((List.range ob.length).zip ob).map Prod.snd := (List.map_snd_zip (by simp)).symm
  conv => rhs; rw [hz, List.map_map]
  rfl

mutual
theorem lowerP_noAgg (src tgt : String → Sql.Expr) (hs : ∀ c, (src c).noAgg = true) (ht : ∀ c, (tgt c).noAgg = true) :
    ∀ p : PExpr, (lowerP src tgt p).noAgg = true
  | .col .source c => hs c
  | .col .target c => ht c
  | .lit _ => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b => by
    simp [lowerP, Sql.Expr.noAgg, lowerP_noAgg src tgt hs ht a, lowerP_noAgg src tgt hs ht b]
  | .abs a | .not a => by simp [lowerP, Sql.Expr.noAgg, lowerP_noAgg src tgt hs ht a]
  | .fn _ args => by simp [lowerP, Sql.Expr.noAgg, lowerPList_noAgg src tgt hs ht args]

theorem lowerPList_noAgg (src tgt : String → Sql.Expr) (hs : ∀ c, (src c).noAgg = true) (ht : ∀ c, (tgt c).noAgg = true) :
    ∀ args : List PExpr, noAggValues (lowerPList src tgt args) = true
  | [] => rfl
  | a :: rest => by simp [lowerPList, noAggValues, lowerP_noAgg src tgt hs ht a, lowerPList_noAgg src tgt hs ht rest]
end

/-- The ranked relationship's subquery returns one row per ranked target. -/
theorem lateral_eval (db : Tables α) (T0 : Stack α) (ce : ComputedEdge) (tnm : NodeMapping) (nr : Row α)
    (scol : String → Sql.Expr) (hsn : ∀ c, (scol c).noAgg = true)
    (hP : ∀ (tr : Row α), ∀ p ∈ ce.exprs, evalExpr db (T0 ++ [[tr]]) []
      (lowerP scol (fun c => Sql.Expr.col T0.length 0 c) p) = evalP nr tr p) :
    evalSelect db T0 (.mk false
      ((nodeCols tnm).map (fun c => (Sql.Expr.col T0.length 0 c, "t." ++ c)) ++
        ce.properties.map (fun p => (lowerP scol (fun c => Sql.Expr.col T0.length 0 c) p.2, "e." ++ p.1)) ++
        (ce.orderBy.zip (List.range ce.orderBy.length)).map fun p =>
          (lowerP scol (fun c => Sql.Expr.col T0.length 0 c) p.1.1, s!"k{p.2}"))
      [.item (.table tnm.table)] [lowerP scol (fun c => Sql.Expr.col T0.length 0 c) ce.predicate] none
      ((List.range ce.orderBy.length).zip ce.orderBy |>.map fun p =>
        ((nodeCols tnm).length + ce.properties.length + p.1, p.2.2, NullsOrder.last)) 0 ce.limit) =
    (rankTargets ce nr (db tnm.table)).map fun tr => evalItems db (T0 ++ [[tr]]) [[tr]]
      ((nodeCols tnm).map (fun c => (Sql.Expr.col T0.length 0 c, "t." ++ c)) ++
        ce.properties.map (fun p => (lowerP scol (fun c => Sql.Expr.col T0.length 0 c) p.2, "e." ++ p.1)) ++
        (ce.orderBy.zip (List.range ce.orderBy.length)).map fun p =>
          (lowerP scol (fun c => Sql.Expr.col T0.length 0 c) p.1.1, s!"k{p.2}")) := by
  generalize hitems : ((nodeCols tnm).map (fun c => (Sql.Expr.col T0.length 0 c, "t." ++ c)) ++
      ce.properties.map (fun p => (lowerP scol (fun c => Sql.Expr.col T0.length 0 c) p.2, "e." ++ p.1)) ++
      (ce.orderBy.zip (List.range ce.orderBy.length)).map fun p =>
        (lowerP scol (fun c => Sql.Expr.col T0.length 0 c) p.1.1, s!"k{p.2}")) = items
  have hna : ∀ p, (lowerP scol (fun c => Sql.Expr.col T0.length 0 c) p).noAgg = true :=
    lowerP_noAgg _ _ hsn (fun _ => rfl)
  let O : Row α → OutRow α := fun tr => evalItems db (T0 ++ [[tr]]) [[tr]] items
  -- rows passing the predicate
  have hkept : ((evalFroms db T0 [.item (.table tnm.table)] [[]]).filter fun lv => holdsAll db (T0 ++ [lv])
      [lowerP scol (fun c => Sql.Expr.col T0.length 0 c) ce.predicate]) =
      ((db tnm.table).filter fun tr => isTrue (evalP nr tr ce.predicate)).map fun tr => [tr] := by
    simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro tr _
    simp only [Function.comp, holdsAll_single, hP tr _ (mem_exprs_pred ce)]
  -- the ORDER BY comparison of two output rows is the ranking comparison of their targets
  have hlt : ∀ x y : Row α,
      (cmpKeys ((((List.range ce.orderBy.length).zip ce.orderBy).map fun p =>
          ((nodeCols tnm).length + ce.properties.length + p.1, p.2.2, NullsOrder.last)).map fun k => (k.2.1, k.2.2))
        ((((List.range ce.orderBy.length).zip ce.orderBy).map fun p =>
          ((nodeCols tnm).length + ce.properties.length + p.1, p.2.2, NullsOrder.last)).map fun k => (O x)[k.1]?.bind (·.2))
        ((((List.range ce.orderBy.length).zip ce.orderBy).map fun p =>
          ((nodeCols tnm).length + ce.properties.length + p.1, p.2.2, NullsOrder.last)).map fun k => (O y)[k.1]?.bind (·.2))
        == .lt) =
      (cmpKeys (ce.orderBy.map fun k => (k.2, .last)) (ce.orderBy.map fun k => evalP nr x k.1)
        (ce.orderBy.map fun k => evalP nr y k.1) == .lt) := by
    intro x y
    have hk : ∀ tr : Row α, ((((List.range ce.orderBy.length).zip ce.orderBy).map fun p =>
        ((nodeCols tnm).length + ce.properties.length + p.1, p.2.2, NullsOrder.last)).map
          fun k => (O tr)[k.1]?.bind (·.2)) = ce.orderBy.map fun k => evalP nr tr k.1 := by
      intro tr
      simp only [O, evalItems_eq]
      rw [← hitems, List.append_assoc]
      rw [← List.append_assoc]
      exact rank_keys ce.orderBy _ _ (by simp) _ (fun e => evalExpr db (T0 ++ [[tr]]) [[tr]] e) (fun p => evalP nr tr p)
        (fun k hkm => by
          have hmem : k.1 ∈ ce.exprs := by
            simp only [ComputedEdge.exprs, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
            exact .inr (.inr ⟨k, hkm, rfl⟩)
          show evalExpr db (T0 ++ [[tr]]) [[tr]] (lowerP scol (fun c => Sql.Expr.col T0.length 0 c) k.1) = _
          rw [noAgg_grp _ _ _ _ (hna _)]
          exact hP tr _ hmem)
    rw [rank_dirs, hk x, hk y]
  have hsort : ∀ l : List (Row α), orderRows (((List.range ce.orderBy.length).zip ce.orderBy).map fun p =>
      ((nodeCols tnm).length + ce.properties.length + p.1, p.2.2, NullsOrder.last)) (l.map O) =
      (sortBy (fun x y => cmpKeys (ce.orderBy.map fun k => (k.2, .last)) (ce.orderBy.map fun k => evalP nr x k.1)
        (ce.orderBy.map fun k => evalP nr y k.1) == .lt) l).map O := fun l => sortBy_map hlt l
  have hrank : rankTargets ce nr (db tnm.table) = (match ce.limit with
      | some n => List.take n
      | none => id) (sortBy (fun (x y : Row α) => cmpKeys (ce.orderBy.map fun (k : PExpr × SortDir) => (k.2, NullsOrder.last))
        (ce.orderBy.map fun (k : PExpr × SortDir) => evalP nr x k.1)
        (ce.orderBy.map fun (k : PExpr × SortDir) => evalP nr y k.1) == Ordering.lt)
        ((db tnm.table).filter fun tr => isTrue (evalP nr tr ce.predicate))) := by
    unfold rankTargets
    by_cases he : ce.orderBy.isEmpty
    · have h0 : ce.orderBy = [] := List.isEmpty_iff.mp he
      simp only [he, if_true, h0, List.map_nil, cmpKeys_nil]
      rw [show (fun (_ _ : Row α) => (Ordering.eq == Ordering.lt)) = fun _ _ => false from rfl, sortBy_never]
      cases ce.limit <;> rfl
    · simp only [he, Bool.false_eq_true, if_false]
      cases ce.limit <;> rfl
  simp only [evalSelect]
  rw [hkept, List.map_map, List.map_map]
  simp only [Bool.false_eq_true, if_false, Function.comp_def]
  have hO : (((db tnm.table).filter fun tr => isTrue (evalP nr tr ce.predicate)).map fun x =>
      evalItems db (T0 ++ [[x]]) [[x]] items) =
      ((db tnm.table).filter fun tr => isTrue (evalP nr tr ce.predicate)).map O := rfl
  rw [hO, hsort, window_zero, hrank]
  cases ce.limit <;> simp [List.map_take] <;> intros <;> rfl

/-- An outgoing ranked hop from row `nr` traverses its ranked targets in rank order. -/
theorem ranked_near {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
    {s : ExpandSpec} {g : BRow α} {ce : ComputedEdge} {snm tnm : NodeMapping} {nr : Row α}
    (hd : s.dir = .out) (hok : okRel m s snm.label (.computed ce) = true)
    (hsnm : snm ∈ m.nodes) (hnr : nr ∈ db snm.table) (htnm : tnm ∈ m.nodes)
    (htl : tnm.label = (nearFarLabels s.dir (.computed ce)).2) :
    (relEdges m db (.computed ce)).flatMap (hopStep (graphOf m db) s g (nodeOf snm nr)) =
      (rankTargets ce nr (db tnm.table)).flatMap fun fr => hopStep (graphOf m db) s g (nodeOf snm nr)
        (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) := by
  obtain ⟨hk1, hk2, _⟩ := okRel_parts hok
  have hnn : ∀ x ∈ snm.key.map nr, x.isSome := by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hv.1 snm hsnm).1 nr hnr c hc
  have huniq : (db snm.table).filter (fun t => keyEq (snm.key.map nr) (snm.key.map t)) = [nr] :=
    filter_key_unique (key := fun r => snm.key.map r) (hv.1 snm hsnm).2 hnr hnn
  have hsl : snm.label = ce.sourceLabel := by simpa [nearFarLabels, RelMapping.ends, hd] using hk2.symm
  have htl' : tnm.label = ce.targetLabel := by simpa [nearFarLabels, RelMapping.ends, hd] using htl
  simp only [relEdges, computedEdges_eq hlab hsnm hsl htnm htl', List.flatMap_assoc, List.flatMap_map]
  rw [flatMap_filter_nil (p := fun r => keyEq (snm.key.map nr) (snm.key.map r)), huniq]
  · simp [cEdge, hd]
  · intro r _ hr
    apply List.flatMap_eq_nil_iff.mpr
    intro t _
    rw [hopStep_eq (by exact hk1) (by simp [ends, hd, computedEdgeOf, hsl, nodeOf])]
    simp [ends, hd, computedEdgeOf, nodeOf, hr]

/-- A node slot that reads a row's (non-NULL) key sits at an existing level. -/
theorem slot_level_lt {T : Stack α} {sl sp : Nat} {nm : NodeMapping} {pre : String} {row : Row α}
    (hk : nm.key ≠ []) (hs : ∀ c ∈ nm.key, (row c).isSome)
    (hc : ∀ c ∈ nodeCols nm, lookupCol T sl sp (pre ++ c) = row c) : sl < T.length := by
  obtain ⟨c, hcm⟩ := List.exists_mem_of_ne_nil _ hk
  have h1 := hc c (mem_nodeCols_key hcm)
  have h2 := hs c hcm
  rcases Nat.lt_or_ge sl T.length with h | h
  · exact h
  · exfalso
    simp only [lookupCol, List.getElem?_eq_none h] at h1
    rw [← h1] at h2; simp at h2

theorem lookupCol_push' (T : Stack α) (lv : Level α) {l : Nat} (hl : l < T.length) (p : Nat) (c : String) :
    lookupCol (T ++ [lv]) l p c = lookupCol T l p c := by
  simp [lookupCol, List.getElem?_append_left hl]

section RankRow
variable {m : Mapping} {db : Tables α} (hv : ValidDb m db) (hlab : (m.nodes.map (·.label)).Nodup)
  {s : ExpandSpec} {ce : ComputedEdge} {snm tnm : NodeMapping} {sl sp : Nat} {spre : String} {F : Frag}
  {prior : List (RelMapping × List Sql.Expr)} {S : Stack α} {lv : Level α} {g : BRow α}

include hv hlab in
theorem row_ranked (hd : s.dir = .out)
    (hu : (relList m).filter (okRel m s snm.label) = [.computed ce])
    (hsrc : ctxSlot F.ctx s.source = some (.node sl sp snm spre))
    (hsc : (sl != S.length || decide (sp < lv.length)) = true)
    (hFsc : F.ctx.all (fun p => p.2.scoped S.length lv.length) = true)
    (hkey : snm.key ≠ []) (hprops : (ce.properties.map (·.1)).Nodup) (hfresh : s.targetMode ≠ .existing)
    (htnm : m.nodes.filter (fun nm => nm.label == (nearFarLabels s.dir (.computed ce)).2) = [tnm])
    (hsub : tnm.subtypes = none)
    (hr : readsWithin ce .source snm = true)
    (hnd : (((nodeCols tnm).map (fun c => (Sql.Expr.col (S.length + 1) 0 c, "t." ++ c)) ++
        ce.properties.map (fun p => (lowerP (fun c => Sql.Expr.col sl sp (spre ++ c))
          (fun c => Sql.Expr.col (S.length + 1) 0 c) p.2, "e." ++ p.1)) ++
        (ce.orderBy.zip (List.range ce.orderBy.length)).map fun p =>
          (lowerP (fun c => Sql.Expr.col sl sp (spre ++ c)) (fun c => Sql.Expr.col (S.length + 1) 0 c) p.1.1,
            s!"k{p.2}")).map (·.2)).Nodup)
    (hprior : historyEdges F.ctx s.history = .ok prior)
    (hag : Agrees m db F.ctx g (S ++ [lv])) (hcl : Closed F.ctx g) :
    Forall2 (fun g' lv' =>
        Agrees m db ((s.target, .node S.length lv.length tnm "t.") :: bindHop s F.ctx prior (.computed ce)
          (ce.properties.map fun p => (p.1, Sql.Expr.col S.length lv.length ("e." ++ p.1)))
          (nodeKey sl sp snm spre ++ nodeKey S.length lv.length tnm "t.")) g' (S ++ [lv']) ∧
        Closed ((s.target, .node S.length lv.length tnm "t.") :: bindHop s F.ctx prior (.computed ce)
          (ce.properties.map fun p => (p.1, Sql.Expr.col S.length lv.length ("e." ++ p.1)))
          (nodeKey sl sp snm spre ++ nodeKey S.length lv.length tnm "t.")) g')
      (expandRow (graphOf m db) s g)
      ((evalFroms db S [.item (.lateral (.mk false
          ((nodeCols tnm).map (fun c => (Sql.Expr.col (S.length + 1) 0 c, "t." ++ c)) ++
            ce.properties.map (fun p => (lowerP (fun c => Sql.Expr.col sl sp (spre ++ c))
              (fun c => Sql.Expr.col (S.length + 1) 0 c) p.2, "e." ++ p.1)) ++
            (ce.orderBy.zip (List.range ce.orderBy.length)).map fun p =>
              (lowerP (fun c => Sql.Expr.col sl sp (spre ++ c)) (fun c => Sql.Expr.col (S.length + 1) 0 c) p.1.1,
                s!"k{p.2}"))
          [.item (.table tnm.table)]
          [lowerP (fun c => Sql.Expr.col sl sp (spre ++ c)) (fun c => Sql.Expr.col (S.length + 1) 0 c) ce.predicate]
          none ((List.range ce.orderBy.length).zip ce.orderBy |>.map fun p =>
            ((nodeCols tnm).length + ce.properties.length + p.1, p.2.2, NullsOrder.last)) 0 ce.limit))] [lv]).filter
        fun lv' => holdsAll db (S ++ [lv']) ((nodeKey sl sp snm spre).map Sql.Expr.isNotNull ++
          distinctFrom (.computed ce) (nodeKey sl sp snm spre ++ nodeKey S.length lv.length tnm "t.") prior)) := by
  generalize hitems : ((nodeCols tnm).map (fun c => (Sql.Expr.col (S.length + 1) 0 c, "t." ++ c)) ++
      ce.properties.map (fun p => (lowerP (fun c => Sql.Expr.col sl sp (spre ++ c))
        (fun c => Sql.Expr.col (S.length + 1) 0 c) p.2, "e." ++ p.1)) ++
      (ce.orderBy.zip (List.range ce.orderBy.length)).map fun p =>
        (lowerP (fun c => Sql.Expr.col sl sp (spre ++ c)) (fun c => Sql.Expr.col (S.length + 1) 0 c) p.1.1,
          s!"k{p.2}")) = items at hnd
  have htm : tnm ∈ m.nodes := by
    have : tnm ∈ m.nodes.filter (fun nm => nm.label == (nearFarLabels s.dir (.computed ce)).2) := by rw [htnm]; simp
    exact (List.mem_filter.mp this).1
  have htl : tnm.label = (nearFarLabels s.dir (.computed ce)).2 := by
    have : tnm ∈ m.nodes.filter (fun nm => nm.label == (nearFarLabels s.dir (.computed ce)).2) := by rw [htnm]; simp
    simpa using (List.mem_filter.mp this).2
  have hok := okRel_of_filter hu
  obtain ⟨hk1, hk2, hk3⟩ := okRel_parts hok.2
  have hevF : ∀ q, evalFroms db S [.item (.lateral q)] [lv] =
      (evalSelect db (S ++ [lv]) q).map fun row => lv ++ [lookupCell row] := by
    intro q; simp [evalFroms, evalItem]
  rw [hevF, List.filter_map]
  rcases hag s.source _ hsrc with ⟨hsnm, nr, hnr, hgs, hcols⟩ | ⟨hnull, hcols⟩
  rotate_left
  · rw [expandRow_null hnull]
    have : ∀ (l : List (OutRow α)), l.filter ((fun lv' => holdsAll db (S ++ [lv']) ((nodeKey sl sp snm spre).map
        Sql.Expr.isNotNull ++ distinctFrom (.computed ce) (nodeKey sl sp snm spre ++ nodeKey S.length lv.length tnm "t.")
          prior)) ∘ fun row => lv ++ [lookupCell row]) = [] := by
      intro l
      apply List.filter_eq_nil_iff.mpr
      intro row _
      simp only [Function.comp]
      rw [holdsAll_notNull_false' (nodeKey_none hsc [lookupCell row] hcols hkey)]
      simp
    rw [this]; exact .nil
  -- reading the source inside the subquery
  have hlt : sl < (S ++ [lv]).length :=
    slot_level_lt hkey (fun c hc => (hv.1 snm hsnm).1 nr hnr c hc) hcols
  have hP : ∀ (tr : Row α), ∀ p ∈ ce.exprs, evalExpr db ((S ++ [lv]) ++ [[tr]]) []
      (lowerP (fun c => Sql.Expr.col sl sp (spre ++ c)) (fun c => Sql.Expr.col (S ++ [lv]).length 0 c) p) =
      evalP nr tr p := by
    intro tr p hp
    simp only [readsWithin, List.all_eq_true, decide_eq_true_eq] at hr
    apply lowerP_eval
    · intro c hc
      simp only [evalExpr]
      rw [lookupCol_push' _ _ hlt]
      exact hcols c (hr p hp c hc)
    · intro c _
      simp [evalExpr, lookupCol, Nat.add_sub_cancel_left]
  have hlat := lateral_eval db (S ++ [lv]) ce tnm nr (fun c => Sql.Expr.col sl sp (spre ++ c)) (fun _ => rfl) hP
  simp only [List.length_append, List.length_singleton] at hlat
  rw [hitems] at hlat
  rw [hlat]
  -- the graph side
  rw [expandRow_node hgs, hop_reduce (n := nodeOf snm nr) hu (by intro h; exact absurd h hfresh), ranked_near hv hlab hd hok.2 hsnm hnr htm htl]
  have hnn : ∀ x ∈ snm.key.map nr, x.isSome := by
    intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hv.1 snm hsnm).1 nr hnr c hc
  have hstep : ∀ fr ∈ rankTargets ce nr (db tnm.table),
      hopStep (graphOf m db) s g (nodeOf snm nr) (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) =
        if !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr) then
          [setB (hopRow s g (historyOf g s.history) (cEdge (decide (s.dir = .inbound)) ce snm tnm nr fr)) s.target
            (.node (nodeOf tnm fr))] else [] := by
    intro fr hfr
    have hfr' := (mem_rankTargets hfr).1
    have hends := ends_cEdge (.inl hd) ce snm tnm nr fr hk2.symm htl
    rw [hopStep_eq (by rw [cEdge_type]; exact hk1) (by rw [hends]; rfl), hends]
    simp only [nodeOf, (keyEq_iff _ _).mpr ⟨rfl, hnn⟩, Bool.true_and, if_neg hfresh]
    rw [← htl] at htnm
    rw [hop_targets htnm (tnm.key.map fr)]
    have hlabel : ∀ row, nodeLabelMatch s.targetLabels (nodeOf tnm row : GNode α) = true := by
      intro row
      rw [nodeLabelMatch_of_subtypes_none hsub row, ← canMatch_of_subtypes_none hsub]
      apply nodeCanMatch_of_filter htnm
      simpa [htl] using hk3
    simp only [hlabel, Bool.true_and]
    have hnnf : ∀ x ∈ tnm.key.map fr, x.isSome := by
      intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact (hv.1 tnm htm).1 fr hfr' c hc
    rw [filter_key_unique (key := fun r => tnm.key.map r) (hv.1 tnm htm).2 hfr' hnnf]
    rfl
  rw [flatMap_congr' hstep, flatMap_single_filter]
  -- reading the lateral row
  let O : Row α → OutRow α := fun tr => evalItems db ((S ++ [lv]) ++ [[tr]]) [[tr]] items
  have hO : ∀ tr, ∀ q ∈ items, lookupCell (O tr) q.2 = evalExpr db ((S ++ [lv]) ++ [[tr]]) [] q.1 := by
    intro tr q hq
    rw [lookupCell_evalItems db _ _ items hnd q hq]
    apply noAgg_grp
    rw [← hitems] at hq
    simp only [List.mem_append, List.mem_map] at hq
    rcases hq with (⟨c, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩
    · rfl
    · exact lowerP_noAgg _ _ (fun _ => rfl) (fun _ => rfl) _
    · exact lowerP_noAgg _ _ (fun _ => rfl) (fun _ => rfl) _
  have hT : ∀ tr, ∀ c ∈ nodeCols tnm, lookupCell (O tr) ("t." ++ c) = tr c := by
    intro tr c hc
    have hm : (Sql.Expr.col (S.length + 1) 0 c, "t." ++ c) ∈ items := by
      rw [← hitems]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
    have := hO tr (Sql.Expr.col (S.length + 1) 0 c, "t." ++ c) hm
    rw [this]; simp [evalExpr, lookupCol, Nat.add_sub_cancel_left]
  have hE : ∀ tr, ∀ p ∈ ce.properties, lookupCell (O tr) ("e." ++ p.1) = evalP nr tr p.2 := by
    intro tr p hp
    have := hO tr (lowerP (fun c => Sql.Expr.col sl sp (spre ++ c)) (fun c => Sql.Expr.col (S.length + 1) 0 c) p.2,
      "e." ++ p.1) (by rw [← hitems]; simp only [List.mem_append, List.mem_map]; exact .inl (.inr ⟨p, hp, rfl⟩))
    rw [this]
    have := hP tr p.2 (mem_exprs_prop hp)
    simpa using this
  have hrow : ∀ tr : Row α, ∀ c ∈ nodeCols tnm,
      lookupCol (S ++ [lv ++ [lookupCell (O tr)]]) S.length lv.length ("t." ++ c) = tr c := by
    intro tr c hc
    have := lookupCol_at S lv [lookupCell (O tr)] 0 _ rfl ("t." ++ c)
    simp only [Nat.add_zero] at this
    rw [this]; exact hT tr c hc
  have hsk : ∀ tr : Row α, (nodeKey sl sp snm spre).map (evalExpr db (S ++ [lv ++ [lookupCell (O tr)]]) []) =
      snm.key.map nr := fun tr => nodeKey_eval hsc _ nr hcols
  have htk : ∀ tr : Row α, (nodeKey S.length lv.length tnm "t.").map
      (evalExpr db (S ++ [lv ++ [lookupCell (O tr)]]) []) = tnm.key.map tr := by
    intro tr
    simp only [nodeKey, List.map_map, Function.comp_def, evalExpr]
    exact List.map_congr_left fun c hc => hrow tr c (mem_nodeCols_key hc)
  have hidv : ∀ tr : Row α, (nodeKey sl sp snm spre ++ nodeKey S.length lv.length tnm "t.").map
      (evalExpr db (S ++ [lv ++ [lookupCell (O tr)]]) []) = (cEdge (decide (s.dir = .inbound)) ce snm tnm nr tr).id := by
    intro tr; rw [List.map_append, hsk, htk]; simp [cEdge, hd, computedEdgeOf]
  have hagT : ∀ tr : Row α, Agrees m db F.ctx g (S ++ [lv ++ [lookupCell (O tr)]]) := fun tr =>
    Agrees.grow S lv _ lv.length (Nat.le_refl _) hFsc hag
  have hce : ce ∈ m.computed := by simpa [relList] using hok.1
  have hfrom : ∀ tr ∈ rankTargets ce nr (db tnm.table),
      EdgeFrom m db (.computed ce) (cEdge (decide (s.dir = .inbound)) ce snm tnm nr tr) := by
    intro tr htr
    have hsl : snm.label = ce.sourceLabel := by simpa [nearFarLabels, RelMapping.ends, hd] using hk2.symm
    have htl' : tnm.label = ce.targetLabel := by simpa [nearFarLabels, RelMapping.ends, hd] using htl
    simp only [cEdge, hd, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
    exact ⟨hce, snm, hsnm, hsl, tnm, htm, htl', nr, hnr, tr, htr, rfl⟩
  have hfil : ((rankTargets ce nr (db tnm.table)).map O).filter ((fun lv' => holdsAll db (S ++ [lv'])
      ((nodeKey sl sp snm spre).map Sql.Expr.isNotNull ++ distinctFrom (.computed ce)
        (nodeKey sl sp snm spre ++ nodeKey S.length lv.length tnm "t.") prior)) ∘ fun row => lv ++ [lookupCell row]) =
      ((rankTargets ce nr (db tnm.table)).filter fun tr =>
        !(historyOf g s.history).contains (cEdge (decide (s.dir = .inbound)) ce snm tnm nr tr)).map O := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro tr htr
    simp only [Function.comp]
    rw [holdsAll_append, holdsAll_isNotNull_of _ _ (hsk tr),
      holdsAll_distinctFrom hv hlab hu (hfrom tr htr) (hidv tr) (hist_agrees (hagT tr) hcl hprior)]
    simp [List.all_eq_true.mpr hnn]
  rw [show ((rankTargets ce nr (db tnm.table)).map fun x => evalItems db (S ++ [lv] ++ [[x]]) [[x]] items) =
    (rankTargets ce nr (db tnm.table)).map O from rfl, hfil, List.map_map]
  apply Forall2.map_same
  intro tr htr
  obtain ⟨htr', _⟩ := List.mem_filter.mp htr
  have htrt := (mem_rankTargets htr').1
  obtain ⟨hA, hCl⟩ := bindHop_agrees (hagT tr) hcl hprior (hfrom tr htr')
    (props := ce.properties.map fun p => (p.1, Sql.Expr.col S.length lv.length ("e." ++ p.1)))
    (id := nodeKey sl sp snm spre ++ nodeKey S.length lv.length tnm "t.")
    (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      show evalExpr db _ [] (Sql.Expr.col S.length lv.length ("e." ++ p.1)) = _
      have := lookupCol_at S lv [lookupCell (O tr)] 0 _ rfl ("e." ++ p.1)
      simp only [Nat.add_zero] at this
      simp only [evalExpr, this, hE tr p hp, cEdge_props]
      simp only [cSrc, cTgt, hd, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
      exact (lookupProp_nodup' hprops (fun x => evalP nr tr x) hp).symm)
    (hidv tr)
  refine ⟨hA.cons s.target ?_, hCl.setB _ _ _⟩
  exact Or.inl ⟨htm, tr, htrt, rfl, fun c hc => hrow tr c hc⟩

end RankRow

end CypherLean
