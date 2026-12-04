import CypherLean.Elaborate.Query
namespace CypherLean.Elaborate
open CypherLean Cypher GraphIR

private theorem mapM_ok (xs : List α) (f : α → β) :
    xs.mapM (fun x => (.ok (f x) : Result β)) = .ok (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.mapM_cons, ih, bind, Except.bind, pure, Except.pure]

private theorem filterM_ok (xs : List α) (f : α → Bool) :
    xs.filterM (fun x => (.ok (f x) : Result Bool)) = .ok (xs.filter f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [filterM_cons]
    cases ha : f a <;> simp [ha, ih, bind, Except.bind, pure, Except.pure]

private theorem flatten_map_singleton (xs : List α) (f : α → β) :
    (xs.map fun a => [f a]).flatten = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatten_cons, ih]

theorem matchNode_anonymous (E : Env) (r : Cypher.Row) (labels : List String) :
    matchNode E r (.mk none labels none) =
      .ok ((E.G.nodes.filter fun n => labelsMatch labels n.labels).map fun n => (r, n.id)) := by
  have htest (n : NodeRec) :
      (if !labelsMatch labels n.labels then (Except.ok false : Result Bool)
        else propsMatch n.props .null) = .ok (labelsMatch labels n.labels) := by
    cases hl : labelsMatch labels n.labels <;> rfl
  rw [matchNode]
  simp only [evalOpt, Option.getD_none, Option.bind, bind, Except.bind, pure, Except.pure,
    EvalEffects.ofResult]
  have hf : (fun (n : NodeRec) =>
      if !labelsMatch labels n.labels then (.ok false : Result Bool)
      else propsMatch n.props .null) = fun n => .ok (labelsMatch labels n.labels) := funext htest
  erw [hf, filterM_ok]

/-- An uncorrelated anonymous node pattern witnesses existence exactly when the
label scan has a match. -/
theorem evalExists_anonymousNode (E : Env) (r : Cypher.Row) (labels : List String) :
    evalExists E r (.pattern [.mk none (.mk (.mk none labels none) [])] none) =
      .ok (!(E.G.nodes.filter fun n => labelsMatch labels n.labels).isEmpty) := by
  let ns := E.G.nodes.filter fun n => labelsMatch labels n.labels
  let p := PatternPart.mk none (.mk (.mk none labels none) [])
  have hElem : matchElem E r [] (.mk (.mk none labels none) []) =
      .ok (ns.map fun n => (r, [], n.id, [])) := by
    change (matchNode E r (.mk none labels none) >>= fun ss =>
      (ss.mapM fun (r1, i) =>
        matchChain E r1 [] i [] >>= fun cs =>
        pure (cs.map fun (r2, u, st) => (r2, u, i, st))) >>= fun out => pure out.flatten) = _
    rw [matchNode_anonymous]
    simp only [bind, Except.bind, pure, Except.pure, matchChain, List.map_cons, List.map_nil]
    have hm := mapM_ok (ns.map fun n => (r, n.id))
      (fun x => [(x.1, ([] : List Nat), x.2, ([] : List (Nat × Nat)))])
    erw [hm]
    simp only [List.map_map, Function.comp_def, flatten_map_singleton]
  have hParts : matchParts E r [] [p] = .ok (ns.map fun _ => (r, [])) := by
    change (matchElem E r [] (.mk (.mk none labels none) []) >>= fun ms =>
      (ms.mapM fun (r1, u, _, _) => matchParts E r1 u []) >>= fun out => pure out.flatten) = _
    rw [hElem]
    simp only [bind, Except.bind, pure, Except.pure, matchParts]
    have hm := mapM_ok (ns.map fun n => (r, ([] : List Nat), n.id, ([] : List (Nat × Nat))))
      (fun x => [(x.1, x.2.1)])
    erw [hm]
    simp only [List.map_map, Function.comp_def, flatten_map_singleton]
  change (matchParts E r [] [p] >>= fun ms =>
    (ms.filterM fun _ => Except.ok true) >>= fun kept => .ok (!kept.isEmpty)) = _
  rw [hParts]
  simp only [bind, Except.bind, filterM_ok]
  change Except.ok (!(List.filter (fun _ => true) (ns.map fun _ => (r, ([] : List Nat)))).isEmpty) =
    Except.ok (!ns.isEmpty)
  cases ns <;> rfl
/-- Inside EXISTS, a single mandatory MATCH without a predicate has the
same result as the pattern shorthand. -/
theorem evalExists_match_query (E : Env) (r : Cypher.Row) (parts : List PatternPart) :
    evalExists (m := Result) E r (.query (.mk [.match false parts none] [])) =
      evalExists (m := Result) E r (.pattern parts none) := by
  have hclause : evalClause (m := Result) E [r] (.match false parts none) =
      (do let ms ← matchParts E r [] parts
          let kept ← ms.filterM fun _ => Except.ok true
          pure (kept.map Prod.fst)) := by
    change (([r].mapM fun row => do
      let ms ← matchParts E row [] parts
      let kept ← ms.filterM fun _ => Except.ok true
      if false && kept.isEmpty then
        let fresh := (parts.flatMap PatternPart.vars).filter (!row.has ·)
        pure [fresh.foldl (fun (rr : Cypher.Row) x => rr.bindV x .null) row]
      else pure (kept.map Prod.fst)) >>= fun out => pure out.flatten) = _
    simp only [Bool.false_and, Bool.false_eq_true, if_false, List.mapM_cons, List.mapM_nil]
    cases hm : matchParts (m := Result) E r [] parts with
    | error err => rfl
    | ok ms =>
      cases hf : ms.filterM (fun _ => (Except.ok true : Result Bool)) <;>
        simp [hm, hf, bind, Except.bind, pure, Except.pure]
  have hquery : evalQuery (m := Result) E [r] (.mk [.match false parts none] []) =
      evalClause E [r] (.match false parts none) := by
    change ((evalClause E [r] (.match false parts none) >>= fun rs => Except.ok rs) >>=
      fun rs => Except.ok rs) = _
    cases evalClause (m := Result) E [r] (.match false parts none) <;> rfl
  change (do
    let rs ← evalQuery (m := Result) E [r] (.mk [.match false parts none] [])
    pure (!rs.isEmpty)) = (do
    let ms ← matchParts E r [] parts
    let kept ← ms.filterM fun _ => Except.ok true
    pure (!kept.isEmpty))
  rw [hquery, hclause]
  cases hm : matchParts (m := Result) E r [] parts with
  | error err => rfl
  | ok ms =>
    cases hf : ms.filterM (fun _ => (Except.ok true : Result Bool)) with
    | error e => simp [hm, hf, bind, Except.bind, pure, Except.pure]
    | ok kept =>
      simp [hm, hf, bind, Except.bind, pure, Except.pure]
      cases kept <;> rfl

/-- A Graph IR scan with a fresh local binding preserves the existence test
of an anonymous Cypher node pattern. -/
theorem anonymousNodeScan_exists (G : PGraph CypherScalar) (params : List (String × Cypher.Value))
    (procs : Procs) (r : Cypher.Row) (labels : List String) (localName : String) (gr : BRow CypherScalar) :
    ((eval G (anonymousNodeScan localName labels) gr).map (!·.isEmpty)).getD false =
      ((evalExists (m := Result) ⟨embedGraph G, params, procs⟩ r
        (.pattern [.mk none (.mk (.mk none labels none) [])] none)).toOption.getD false) := by
  rw [evalExists_anonymousNode]
  have hscan : ∀ k (nodes : List (GNode CypherScalar)),
      ((mapIdxFrom embedNode k nodes).filter fun n => labelsMatch labels n.labels).isEmpty =
        (nodes.filter fun n => nodeLabelMatch (elabLabels labels) n).isEmpty := by
    intro k nodes
    induction nodes generalizing k with
    | nil => rfl
    | cons n ns ih =>
      simp only [mapIdxFrom, List.filter_cons, embedNode, labelsMatch_node]
      cases nodeLabelMatch (elabLabels labels) n <;> simp [ih]
  rw [anonymousNodeScan, eval]
  simp only [Option.map_some, Option.getD_some, Except.toOption, embedGraph]
  have he : ∀ (xs : List (GNode CypherScalar)),
      (xs.map fun n => setB emptyRow localName (.node n)).isEmpty = xs.isEmpty := by
    intro xs
    cases xs <;> rfl
  change (!(List.map (fun n => setB emptyRow localName (.node n))
    (G.nodes.filter fun n => nodeLabelMatch (elabLabels labels) n)).isEmpty) =
      (!(List.filter (fun n => labelsMatch labels n.labels) (mapIdxFrom embedNode 0 G.nodes)).isEmpty)
  rw [he, hscan]

/-- Giving an anonymous node scan a fresh local name preserves its matched
node IDs and row order. The named scan adds the matched ID to each row. -/
theorem matchNode_introduceLocal (E : Env) (r : Cypher.Row) (labels : List String)
    (localName : String) (hfresh : r.lookup localName = none) :
    matchNode (m := Result) E r (.mk (some localName) labels none) =
      (matchNode (m := Result) E r (.mk none labels none)).map
        (List.map fun (row, id) => (row.bindV localName (.node id), id)) := by
  rw [matchNode_anonymous, matchNode]
  simp only [evalOpt, bind, Except.bind, pure, Except.pure, Option.bind, hfresh,
    Option.getD_none, Except.map, List.map_map, Function.comp_def]
  have htest (n : NodeRec) :
      (if !labelsMatch labels n.labels then (.ok false : Result Bool)
        else propsMatch n.props .null) = .ok (labelsMatch labels n.labels) := by
    cases labelsMatch labels n.labels <;> rfl
  have hf : (fun (n : NodeRec) =>
      if !labelsMatch labels n.labels then (.ok false : Result Bool)
      else propsMatch n.props .null) = fun n => .ok (labelsMatch labels n.labels) := funext htest
  erw [hf, filterM_ok]

/-- Correspondence for a frontend EXISTS filter over an anonymous node scan. -/
theorem anonymousExists_semi_correct
    (G : PGraph CypherScalar) (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (labels : List String) (localName : String)
    {left : Node} {seed : BRow CypherScalar} {rows : List Cypher.Row} {grows : List (BRow CypherScalar)}
    (hleft : eval G left seed = some grows) (hrows : Forall2 (RowRel G) rows grows)
    {kept : List Cypher.Row}
    (hcypher : rows.filterM (fun r : Cypher.Row => evalExists (m := Result)
      ⟨embedGraph G, params, procs⟩ r (.pattern [.mk none (.mk (.mk none labels none) [])] none)) = .ok kept) :
    ∃ gkept, eval G (.graphApply .semi [] [] .null left (anonymousNodeScan localName labels)) seed =
      some gkept ∧ Forall2 (RowRel G) kept gkept := by
  let matchedNodes := G.nodes.filter (nodeLabelMatch (elabLabels labels))
  let hasMatch := !matchedNodes.isEmpty
  have hgraph (r : BRow CypherScalar) : eval G (anonymousNodeScan localName labels) r =
      some (matchedNodes.map fun n => setB emptyRow localName (.node n)) := rfl
  have he (r : Cypher.Row) : evalExists (m := Result) ⟨embedGraph G, params, procs⟩ r
      (.pattern [.mk none (.mk (.mk none labels none) [])] none) = .ok hasMatch := by
    rw [evalExists_anonymousNode]
    have hh := anonymousNodeScan_exists G params procs r labels localName emptyRow
    rw [evalExists_anonymousNode, hgraph] at hh
    simp only [Except.toOption, Option.map_some, Option.getD_some] at hh
    have hm : (matchedNodes.map fun n => setB emptyRow localName (.node n)).isEmpty =
        matchedNodes.isEmpty := by cases matchedNodes <;> rfl
    change (!(matchedNodes.map fun n => setB emptyRow localName (.node n)).isEmpty) =
      (!(List.filter (fun n => labelsMatch labels n.labels) (embedGraph G).nodes).isEmpty) at hh
    rw [hm] at hh
    exact congrArg Except.ok hh.symm
  have hf : ∀ xs : List Cypher.Row, xs.filterM (fun _ => (Except.ok hasMatch : Result Bool)) =
      .ok (if hasMatch then xs else []) := by
    intro xs
    induction xs with
    | nil => cases hasMatch <;> rfl
    | cons x xs ih =>
      rw [filterM_cons, ih]
      cases hasMatch <;> rfl
  rw [show (fun r : Cypher.Row => evalExists (m := Result) ⟨embedGraph G, params, procs⟩ r
      (.pattern [.mk none (.mk (.mk none labels none) [])] none)) =
      (fun _ => Except.ok hasMatch) from funext he, hf] at hcypher
  cases hcypher
  refine ⟨if hasMatch then grows else [], ?_, ?_⟩
  · rw [eval]
    simp only [hleft, hgraph, Bool.and_self, ↓reduceIte, bind, Option.bind, pure, Option.pure_def]
    have hm : (matchedNodes.map fun n => setB emptyRow localName (.node n)).isEmpty =
        matchedNodes.isEmpty := by cases matchedNodes <;> rfl
    simp only [applyRows, hm]
    let pick := fun l : BRow CypherScalar => if matchedNodes.isEmpty then [] else [l]
    change ((grows.mapM fun l => some (pick l)).bind fun parts => some parts.flatten) = _
    have hmapped (xs : List (BRow CypherScalar)) :
        (xs.mapM fun x => some (pick x)) = some (xs.map pick) := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [List.mapM_cons, ih, bind, pure, Option.bind, Option.pure_def]
    rw [hmapped]
    have flatten (xs : List (BRow CypherScalar)) :
        (xs.map pick).flatten = if hasMatch then xs else [] := by
      unfold hasMatch pick
      cases he : matchedNodes.isEmpty
      · simp only [he, Bool.not_false, if_true, Bool.false_eq_true, if_false]
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [List.flatten_cons, ih]
      · simp only [he, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [List.flatten_cons, ih]
    exact congrArg some (flatten grows)
  · cases hasMatch
    · exact .nil
    · exact hrows

/-- The same semi-join implements a query-bodied EXISTS containing one
anonymous node MATCH. -/
theorem anonymousMatchExists_semi_correct
    (G : PGraph CypherScalar) (params : List (String × Cypher.Value)) (procs : Procs)
    (labels : List String) (localName : String)
    {left : Node} {seed : BRow CypherScalar} {rows : List Cypher.Row} {grows : List (BRow CypherScalar)}
    (hleft : eval G left seed = some grows) (hrows : Forall2 (RowRel G) rows grows)
    {kept : List Cypher.Row}
    (hcypher : rows.filterM (fun r : Cypher.Row => evalExists (m := Result)
      ⟨embedGraph G, params, procs⟩ r
        (.query (.mk [.match false [.mk none (.mk (.mk none labels none) [])] none] []))) = .ok kept) :
    ∃ gkept, eval G (.graphApply .semi [] [] .null left (anonymousNodeScan localName labels)) seed =
      some gkept ∧ Forall2 (RowRel G) kept gkept := by
  simp only [evalExists_match_query] at hcypher
  exact anonymousExists_semi_correct G params procs labels localName hleft hrows hcypher

end CypherLean.Elaborate
