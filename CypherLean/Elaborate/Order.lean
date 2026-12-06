import CypherLean.Elaborate.MoreClauses

/-! Stable ordering for a projected nullable integer key, from Cypher to SQL IR. -/

namespace CypherLean.Elaborate
open Cypher GraphIR

private theorem except_pure_bind (a : α) (f : α → Except ε β) :
    ((pure a : Except ε α) >>= f) = f a := rfl

def nullableIntValue : Option Int → Value
  | none => .null
  | some i => .int i

private def nullableIntAscLE : Option Int → Option Int → Bool
  | _, none => true
  | none, some _ => false
  | some i, some j => decide (i ≤ j)

private theorem nullableIntAscLE_trans (a b c : Option Int) :
    nullableIntAscLE a b = true → nullableIntAscLE b c = true → nullableIntAscLE a c = true := by
  cases a <;> cases b <;> cases c <;> simp [nullableIntAscLE] <;> omega

private theorem nullableIntAscLE_total (a b : Option Int) :
    (nullableIntAscLE a b || nullableIntAscLE b a) = true := by
  cases a <;> cases b <;> simp [nullableIntAscLE] <;> omega

private def nullableIntLE (dir : Cypher.SortDir) (a b : Option Int) : Bool :=
  match dir with
  | .asc => nullableIntAscLE a b
  | .desc => nullableIntAscLE b a

private theorem nullableIntLE_trans (dir : Cypher.SortDir) (a b c : Option Int) :
    nullableIntLE dir a b = true → nullableIntLE dir b c = true → nullableIntLE dir a c = true := by
  cases dir with
  | asc => exact nullableIntAscLE_trans a b c
  | desc => exact fun hab hbc => nullableIntAscLE_trans c b a hbc hab

private theorem nullableIntLE_total (dir : Cypher.SortDir) (a b : Option Int) :
    (nullableIntLE dir a b || nullableIntLE dir b a) = true := by
  cases dir with
  | asc => exact nullableIntAscLE_total a b
  | desc => exact nullableIntAscLE_total b a

private theorem compareKeys_nullableInt (dir : Cypher.SortDir) (a b : Option Int) :
    (compareKeys [(nullableIntValue a, dir)] [(nullableIntValue b, dir)] != .gt) =
      nullableIntLE dir a b := by
  cases dir <;> cases a <;> cases b <;>
    simp [compareKeys, sortDirOrder, nullableIntValue, nullableIntLE, nullableIntAscLE,
      Value.order, Value.rank, Value.isNumber, Value.orderNum, Value.cmpNum, compare,
      compareOfLessAndEq, Ordering.then, Ordering.swap]
  all_goals
    rename_i i j
    by_cases hlt : i < j
    · simp [hlt, Int.le_of_lt hlt, show ¬ j ≤ i by omega]
    · by_cases heq : i = j
      · subst j
        simp
      · simp [hlt, heq, show ¬ i ≤ j by omega, show j ≤ i by omega]

private theorem cmpKeys_nullableInt (dir : Cypher.SortDir) (a b : Option Int) :
    (cmpKeys [(elabSortDir dir, elabNullsOrder dir)]
      [a.map CypherScalar.int] [b.map CypherScalar.int] == .lt) =
      !nullableIntLE dir b a := by
  cases dir <;> cases a <;> cases b <;>
    simp [cmpKeys, cmpKey, nullableIntLE, nullableIntAscLE, elabSortDir, elabNullsOrder]
  all_goals
    change ((match Value.order (.int _) (.int _) with
      | .eq => Ordering.eq | o => o) == .lt) = _
    simp [Value.order, Value.rank, Value.isNumber, Value.orderNum, Value.cmpNum,
      compare, compareOfLessAndEq]
  · rename_i i j
    by_cases hlt : i < j
    · simp [hlt, show ¬ j ≤ i by omega]
    · by_cases heq : i = j
      · subst j; simp
      · simp [hlt, heq, show j ≤ i by omega]
  · rename_i i j
    by_cases hlt : j < i
    · simp [hlt, show ¬ i ≤ j by omega]
    · by_cases heq : j = i
      · subst j; simp
      · simp [hlt, heq, show i ≤ j by omega]

/-- Cypher sorts decorated rows with a stable merge sort. Graph IR sorts their
corresponding rows with stable insertion sort. For one nullable
integer key, the two preserve the same row relation, including the order of ties. -/
theorem sort_nullableInt_correct {α : Type} {R : α → BRow CypherScalar → Prop}
    (dir : Cypher.SortDir) (key : α → Option Int) (den : Den CypherScalar)
    {xs : List α} {ys : List (BRow CypherScalar)} (hrows : Forall2 R xs ys)
    (hkey : ∀ x y, R x y → cellOf (den y) = (key x).map CypherScalar.int) :
    Forall2 R
      (xs.mergeSort (fun a b =>
        compareKeys [(nullableIntValue (key a), dir)] [(nullableIntValue (key b), dir)] != .gt))
      (CypherLean.sortKeys [(den, elabSortDir dir, elabNullsOrder dir)] ys) := by
  simp only [compareKeys_nullableInt]
  rw [mergeSort_eq_sortBy (fun a b => nullableIntLE dir (key a) (key b))
    (fun a b c => nullableIntLE_trans dir (key a) (key b) (key c))
    (fun a b => nullableIntLE_total dir (key a) (key b))]
  apply Forall2.sortBy_eq _ hrows
  intro a x b y ha hb
  simp only [CypherLean.sortKeys, List.map_cons, List.map_nil, hkey _ _ ha, hkey _ _ hb, cmpKeys_nullableInt]

private def rowIntKey (name : String) (r : Cypher.Row) : Option Int :=
  match r.lookup name with
  | some (.int n) => some n
  | _ => none

private theorem rowIntKey_spec {name : String} {r : Cypher.Row}
    (h : ∃ k, r.lookup name = some (nullableIntValue k)) :
    r.lookup name = some (nullableIntValue (rowIntKey name r)) := by
  obtain ⟨k, hk⟩ := h
  cases k <;> simp [rowIntKey, hk, nullableIntValue]

private theorem cellOf_nullableInt {G : PGraph CypherScalar} {v : GVal CypherScalar}
    {value : Value} (h : ValRel G value v) (k : Option Int) (hk : value = nullableIntValue k) :
    cellOf v = k.map CypherScalar.int := by
  cases h <;> cases k <;> simp only [nullableIntValue] at hk <;> try contradiction
  · rfl
  · rename_i s
    cases s <;> contradiction
  · rename_i s i
    cases s <;> simp_all [ofCypherScalar, cellOf]

private theorem evalProjection_ordered (E : Env) (rs : List Cypher.Row) (items : List Item)
    (alias : String) (dir : Cypher.SortDir) (hnoAgg : itemsAgg items = false) :
    evalProjection E rs (.mk false false items [(.var alias, dir)] none none) =
      (do
        let ps ← rs.mapM fun r => do
          let out ← evalItems E none r items
          pure (out, r, (none : Option (List Cypher.Row)))
        let keyed ← ps.mapM fun p => do
          let ks ← Cypher.sortKeys E p.2.2 (p.1 ++ p.2.1) [(.var alias, dir)]
          pure (ks, p)
        pure ((keyed.mergeSort fun a b => compareKeys a.1 b.1 != .gt).map
          fun p => (p.2.1, p.2.2.1))) := by
  rw [evalProjection, hnoAgg]
  simp only [Bool.false_eq_true, if_false, List.nil_append, applyDistinct,
    evalSkip, evalLimit, applyWindow, except_pure_bind, List.drop_zero, List.map_map, Function.comp_def]

/-- An ORDER BY on a projected nullable integer alias is preserved
for any already-verified prefix, with exact row correspondence. -/
theorem orderedReturn_nullableInt_correct
    (G : PGraph CypherScalar) (params : List (String × Value)) (procs : Procs)
    {baseNode : GraphIR.Node} {t : List Cypher.Row} {grs : List (BRow CypherScalar)}
    (hbaseEval : eval G baseNode emptyRow = some grs)
    (hbaseRel : Forall2 (RowRel G) t grs)
    (items : List Cypher.Item) (alias : String) (dir : Cypher.SortDir)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcore : ∀ it ∈ items, ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr)
    (hkey : ∀ r ∈ t, ∀ out,
      evalItems ⟨embedGraph G, params, procs⟩ none r items = .ok out →
      ∃ k : Option Int, out.lookup alias = some (nullableIntValue k))
    {gitems : List ProjectionItem}
    (hgitems : items.mapM (fun | .mk e name _ => do
      pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems)
    {rows : List Cypher.Row}
    (hret : evalClause ⟨embedGraph G, params, procs⟩ t
      (.return (.mk false false items [(.var alias, dir)] none none)) = .ok rows) :
    ∃ grows,
      CypherLean.run G ⟨cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (.graphSort [⟨.binding alias, elabSortDir dir, elabNullsOrder dir⟩]
          (.graphProject .replaceScope gitems .propagateError baseNode))⟩ = some grows ∧
      Forall2 (OutRowRel G) rows grows := by
  let E : Env := ⟨embedGraph G, params, procs⟩
  obtain ⟨fs, hfs⟩ := projItems_denote items hgitems
  have hgnd : (gitems.map ProjectionItem.alias).Nodup := projItems_aliases items hgitems ▸ hnd
  change (evalProjection E t (.mk false false items [(.var alias, dir)] none none) >>=
    fun ps => pure (ps.map Prod.fst)) = .ok rows at hret
  rw [evalProjection_ordered E t items alias dir hnoAgg] at hret
  simp only [bind_ok, pure_ok, List.map_map, Function.comp_def] at hret
  obtain ⟨_, ⟨ps, hps, keyed, hkeyed, rfl⟩, rfl⟩ := hret
  let P := Cypher.Row × Cypher.Row × Option (List Cypher.Row)
  let rel : P → BRow CypherScalar → Prop := fun p gr =>
    OutRowRel G p.1 (gitems.map fun it => (it.alias, gr it.alias)) ∧
      p.1.lookup alias = some (nullableIntValue (rowIntKey alias p.1))
  have hpairs : Forall2 rel ps (grs.map (projectRow fs)) := by
    clear hbaseEval hkeyed
    induction hbaseRel generalizing ps with
    | nil =>
      simp only [List.mapM_nil, pure_ok] at hps
      subst ps
      exact .nil
    | @cons r gr rs gs hr htail ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hps
      obtain ⟨p, ⟨out, hout, rfl⟩, rest, hrest, rfl⟩ := hps
      exact .cons
        ⟨evalItems_rowRel hr items gitems fs out hgitems hfs
          (fun it hit => hcore it hit r gr hr) hout hgnd,
          rowIntKey_spec (hkey r (List.mem_cons_self ..) out hout)⟩
        (ih (fun x hx => hkey x (List.mem_cons_of_mem _ hx)) rest hrest)
  let decorate : P → List (Value × Cypher.SortDir) × P :=
    fun p => ([(nullableIntValue (rowIntKey alias p.1), dir)], p)
  have hdecorated : keyed = ps.map decorate := by
    have aux : ∀ {ps : List P} {gs : List (BRow CypherScalar)}, Forall2 rel ps gs →
        (ps.mapM fun p => do
          let ks ← Cypher.sortKeys E p.2.2 (p.1 ++ p.2.1) [(.var alias, dir)]
          pure (ks, p)) = .ok (ps.map decorate) := by
      intro ps gs hrs
      induction hrs with
      | nil => rfl
      | @cons p gr rest gs hp hrs ih =>
        have hvar : evalE E p.2.2 (p.1 ++ p.2.1) (.var alias) =
            .ok (nullableIntValue (rowIntKey alias p.1)) := by
          change (match (p.1 ++ p.2.1).lookup alias with
            | some v => Except.ok v
            | none => Except.error s!"variable {alias} not defined") = _
          simp [List.lookup_append, hp.2]
        have hs : Cypher.sortKeys E p.2.2 (p.1 ++ p.2.1) [(.var alias, dir)] =
            .ok (decorate p).1 := by
          simp [Cypher.sortKeys, decorate, hvar, bind, Except.bind, pure, Except.pure]
        rw [List.mapM_cons, ih]
        simp only [hs, bind, Except.bind, pure, Except.pure]
        rfl
    exact Except.ok.inj (hkeyed.symm.trans (aux hpairs))
  subst keyed
  have hs := sort_nullableInt_correct dir (fun p => rowIntKey alias p.1) (fun gr => gr alias) hpairs
    (fun p gr hp => by
      have hor : OutRowRel G p.1 ((gitems.map ProjectionItem.alias).map fun f => (f, gr f)) := by
        simpa [List.map_map, Function.comp_def] using hp.1
      exact cellOf_nullableInt (rowRel_of_outRowRel_fields hor alias _ hp.2) _ rfl)
  have hmap : ((ps.map decorate).mergeSort fun a b => compareKeys a.1 b.1 != .gt).map Prod.snd =
      ps.mergeSort (fun a b =>
        compareKeys [(nullableIntValue (rowIntKey alias a.1), dir)]
          [(nullableIntValue (rowIntKey alias b.1), dir)] != .gt) := by
    rw [List.map_mergeSort (s := fun a b =>
      compareKeys [(nullableIntValue (rowIntKey alias a.1), dir)]
        [(nullableIntValue (rowIntKey alias b.1), dir)] != .gt)]
    · simp only [List.map_map, decorate, Function.comp_def, List.map_id'] <;> rfl
    · intro a ha b hb
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
      rfl
  let sorted := (ps.map decorate).mergeSort fun a b => compareKeys a.1 b.1 != .gt
  have hrows : (sorted.map fun p => (p.2.1, p.2.2.1)).map Prod.fst =
      (sorted.map Prod.snd).map (fun p : P => p.1) := by simp [List.map_map, Function.comp_def]
  change ∃ grows, _ = some grows ∧
    Forall2 (OutRowRel G) ((sorted.map fun p => (p.2.1, p.2.2.1)).map Prod.fst) grows
  rw [hrows, show sorted.map Prod.snd = _ from hmap]
  let output : BRow CypherScalar → List (String × GVal CypherScalar) :=
    fun gr => gitems.map fun it => (it.alias, gr it.alias)
  refine ⟨_, ?_, hs.map (f := fun p => p.1) (g := output)
    (R' := OutRowRel G) (fun _ _ hp => hp.1)⟩
  simp [run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs, hbaseEval,
    denoteSortKeys, denote, output, List.map_map, Function.comp_def]

private def nodeMatch (v : String) (labels : List String) : Cypher.Clause :=
  .match false [.mk none (.mk (.mk (some v) labels none) [])] none

private def orderedReturn (items : List Cypher.Item) (alias : String) (dir : Cypher.SortDir) : Cypher.Clause :=
  .return (.mk false false items [(.var alias, dir)] none none)

/-- Multirow `MATCH (v:Labels) RETURN items ORDER BY alias`, with one nullable
integer sort key and stable ordering of ties in the formal SQL evaluator. -/
theorem end_to_end_match_order_nullableInt
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Value)) (procs : Procs)
    (v : String) (labels : List String) (items : List Cypher.Item) (alias : String) (dir : Cypher.SortDir)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcore : ∀ it ∈ items, ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr)
    (hkey : ∀ i out, evalItems ⟨embedGraph (graphOf m db), params, procs⟩ none
        [(v, .node i)] items = .ok out →
      ∃ k : Option Int, out.lookup alias = some (nullableIntValue k))
    {sql : Sql.Query} {rows : List Cypher.Row}
    (hcomp : compileCypher m (.mk [nodeMatch v labels, orderedReturn items alias dir] []) = .ok sql)
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (.mk [nodeMatch v labels, orderedReturn items alias dir] []) = .ok rows) :
    Sql.ResultContract m sql ∧
      Forall2 (OutRowRel (graphOf m db)) rows ((Sql.evalQuery db sql).map outS) := by
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  refine end_to_end m db hv href hnn params procs _ helab hcomp (fun hr => ?_) hrun
  let scan := Node.graphNodeScan "default" v (elabLabels labels)
  let project : Cypher.Item → Except String ProjectionItem :=
    fun | .mk e name _ => do pure ⟨name, ← elabExpr e⟩
  have hscan : elabClause [] .graphOneRow (nodeMatch v labels) = .ok (scan, [v], false) := by
    simp [nodeMatch, scan, elabClause, elabMatchParts, elabPatternPart, elabChain, elabPropMapFilters,
      bind, Except.bind, pure, Except.pure]
  have hproject : elabClause [v] scan (orderedReturn items alias dir) =
      (items.mapM project >>= fun gs =>
        .ok (.graphReturn (gs.map ProjectionItem.alias) .rowSet
          (.graphSort [⟨.binding alias, elabSortDir dir, elabNullsOrder dir⟩]
            (.graphProject .replaceScope gs .propagateError scan)), gs.map ProjectionItem.alias, true)) := by
    have hp : elabProjection [v] scan (.mk false false items [(.var alias, dir)] none none) =
        (items.mapM project >>= fun gs =>
          .ok (.graphSort [⟨.binding alias, elabSortDir dir, elabNullsOrder dir⟩]
            (.graphProject .replaceScope gs .propagateError scan), gs.map ProjectionItem.alias)) := by
      simp only [elabProjection, hnoAgg, Bool.false_eq_true, if_false, List.nil_append,
        List.isEmpty_cons, List.mapM_cons, List.mapM_nil, elabExpr, elabConstNat,
        bind, Except.bind, pure, Except.pure, project]
      rfl
    simp only [orderedReturn, elabClause, hp]
    cases he : items.mapM project <;> rfl
  simp only [elaborate, elabClauses, elabUnions, hscan, bind, Except.bind] at helab
  rw [hproject] at helab
  cases hgs : items.mapM project with
  | error e => simp [hgs, bind, Except.bind] at helab
  | ok gs =>
    simp [hgs, bind, Except.bind, pure, Except.pure] at helab
    subst plan
    let G := graphOf m db
    let E : Env := ⟨embedGraph G, params, procs⟩
    change ((evalClause E [[]] (nodeMatch v labels) >>= fun t =>
      evalClause E t (orderedReturn items alias dir) >>= fun rs => Except.ok rs) >>=
      fun rs => Except.ok rs) = .ok rows at hr
    simp only [bind_ok, Except.ok.injEq] at hr
    obtain ⟨_, ⟨t, ht, _, hret, rfl⟩, rfl⟩ := hr
    obtain ⟨grs, hgrs, hshape⟩ := evalClause_match_node_shape G params procs v labels none
      (by intro q h; contradiction) (n1 := scan) rfl ht
    have hrel : Forall2 (RowRel G) t grs :=
      hshape.imp fun r gr ⟨i, n, hn, hr, hg⟩ => by
        subst r
        subst gr
        exact rowRel_bindV_mc (r := []) (gr := emptyRow)
          (fun _ _ h => by cases h) v (ValRel.node hn)
    have hkeys : ∀ r ∈ t, ∀ out, evalItems E none r items = .ok out →
        ∃ k : Option Int, out.lookup alias = some (nullableIntValue k) := by
      intro r hmem out hout
      have aux : ∀ {rs : List Cypher.Row} {gs : List (BRow CypherScalar)}, Forall2 (fun r gr =>
          ∃ i n, G.nodes[i]? = some n ∧ r = [(v, .node i)] ∧ gr = setB emptyRow v (.node n)) rs gs →
          ∀ r ∈ rs, ∃ i, r = [(v, .node i)] := by
        intro rs gs h
        induction h with
        | nil => simp
        | cons h _ ih =>
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · obtain ⟨i, _, _, hi, _⟩ := h
            exact ⟨i, hi⟩
          · exact ih r hr
      obtain ⟨i, rfl⟩ := aux hshape r hmem
      exact hkey i out hout
    exact orderedReturn_nullableInt_correct G params procs hgrs hrel items alias dir hnoAgg
      hnd hcore hkeys hgs hret

end CypherLean.Elaborate
