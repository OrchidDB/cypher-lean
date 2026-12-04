import CypherLean.Proof.EndToEnd

/-!
# Compilation Completeness for the Single-Hop Mapped Fragment

Characterizes a concrete openCypher fragment — a labeled node scan, one directed
table-backed edge, and a projection of mapped scalar properties — and proves
that **every** query satisfying the stated schema, typing, and alias conditions
compiles end-to-end via `compileCypher`:

```cypher
MATCH (a:L1)-[:R]->(b:L2) RETURN item₁ AS alias₁, …
```

Paired with `end_to_end_match_hop_where_return`, this gives callers both:
1. **Guaranteed compilation** (`compileCypher_complete_hop`), and
2. **End-to-end semantic correctness** (`end_to_end_match_hop_where_return`).
-/

namespace CypherLean

open Sql GraphIR Elaborate

/-- Extract the output alias from a `Cypher.Item`. -/
def itemAlias : Cypher.Item → String
  | .mk _ n _ => n

/-- A Cypher projection expression in the guaranteed-to-compile fragment:
either a mapped property of the source node `a` or of the target node `b`. -/
inductive HopProjExpr (a b : String) (snm tnm : NodeMapping) : Cypher.Expr → Prop where
  | srcProp (prop col : String) :
      snm.properties.filter (·.1 == prop) = [(prop, col)] →
      HopProjExpr a b snm tnm (.prop (.var a) prop)
  | tgtProp (prop col : String) :
      tnm.properties.filter (·.1 == prop) = [(prop, col)] →
      HopProjExpr a b snm tnm (.prop (.var b) prop)

/-- Sufficient schema, typing, and alias conditions for
`MATCH (a:L1)-[:R]->(b:L2) RETURN items` to compile through `compileCypher`. -/
structure HopFragmentOk (m : Mapping) (a b L1 L2 R : String)
    (snm tnm : NodeMapping) (em : EdgeMapping)
    (items : List Cypher.Item) : Prop where
  b_ne_a : b ≠ a
  nodup_nodes : (m.nodes.map (·.label)).Nodup
  src_node : m.nodes.filter (fun nm => nm.canMatch (.allOf [L1])) = [snm]
  src_no_subtypes : snm.subtypes = none
  rel_map : relMapping m (hopExpandSpec a b [L2] none [R] .right) snm.label = .ok (.table em)
  tgt_node : m.nodes.filter (fun nm => nm.label == em.targetLabel) = [tnm]
  tgt_no_subtypes : tnm.subtypes = none
  src_keys : checkKeys snm.key em.sourceKey "relationship source" = .ok ()
  tgt_keys : checkKeys em.targetKey tnm.key "relationship target" = .ok ()
  em_props_nodup : (em.properties.map (·.1)).Nodup
  no_table_fns : m.tableFunctions = []
  items_ok : ∀ it ∈ items, HopProjExpr a b snm tnm it.expr
  aliases_nodup : (items.map itemAlias).Nodup
  aliases_ok : ∀ it ∈ items, Sql.validOutputName (itemAlias it) = true
  froms_typed : ∃ sLevel,
    Sql.fromColumns m [] [] [.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)] =
      some sLevel ∧
    Sql.checkExprs m [sLevel] true
      (eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
        eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm "")) = some () ∧
    (∀ prop col, snm.properties.filter (·.1 == prop) = [(prop, col)] →
      ((Sql.Expr.col 0 0 col).outputType m [sLevel]).isSome = true) ∧
    (∀ prop col, tnm.properties.filter (·.1 == prop) = [(prop, col)] →
      ((Sql.Expr.col 0 2 col).outputType m [sLevel]).isSome = true)

private theorem items_noAgg {a b : String} {snm tnm : NodeMapping} {items : List Cypher.Item}
    (h : ∀ it ∈ items, HopProjExpr a b snm tnm it.expr) :
    Cypher.itemsAgg items = false := by
  induction items with
  | nil => rfl
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      have h1 : e.hasAgg = false := by
        cases h _ (List.mem_cons_self ..) <;> rfl
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simpa [Cypher.itemsAgg, Cypher.Item.expr, h1] using h2

private theorem mapM_except_cons {f : β → Except String γ} {x : β} {xs : List β} {y : γ} {ys : List γ}
    (hx : f x = .ok y) (hxs : xs.mapM f = .ok ys) :
    (x :: xs).mapM f = .ok (y :: ys) := by
  rw [List.mapM_cons, hx]
  change (xs.mapM f >>= fun r => Except.ok (y :: r)) = .ok (y :: ys)
  rw [hxs]; rfl

private theorem elab_items_complete {a b : String} {snm tnm : NodeMapping}
    {items : List Cypher.Item}
    (h : ∀ it ∈ items, HopProjExpr a b snm tnm it.expr) :
    ∃ gitems,
      items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems ∧
      gitems.map ProjectionItem.alias = items.map itemAlias ∧
      ∀ git ∈ gitems,
        (∃ prop col, git.expr = .property a prop .nullOnMissing ∧
          snm.properties.filter (·.1 == prop) = [(prop, col)]) ∨
        (∃ prop col, git.expr = .property b prop .nullOnMissing ∧
          tnm.properties.filter (·.1 == prop) = [(prop, col)]) := by
  induction items with
  | nil =>
    exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      have hit := h _ (List.mem_cons_self ..)
      obtain ⟨grest, hgrest, haliases, hprops⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      cases hit with
      | srcProp prop col hcol =>
        refine ⟨⟨name, .property a prop .nullOnMissing⟩ :: grest,
          mapM_except_cons rfl hgrest, by simp [itemAlias, haliases], ?_⟩
        intro git hgit
        simp only [List.mem_cons] at hgit
        rcases hgit with rfl | hmem
        · exact Or.inl ⟨prop, col, rfl, hcol⟩
        · exact hprops git hmem
      | tgtProp prop col hcol =>
        refine ⟨⟨name, .property b prop .nullOnMissing⟩ :: grest,
          mapM_except_cons rfl hgrest, by simp [itemAlias, haliases], ?_⟩
        intro git hgit
        simp only [List.mem_cons] at hgit
        rcases hgit with rfl | hmem
        · exact Or.inr ⟨prop, col, rfl, hcol⟩
        · exact hprops git hmem

private theorem projTypes_complete (m : Mapping) (s : Sql.TypeStack)
    (ois : List (Sql.Expr × String))
    (h : ∀ oi ∈ ois, (oi.1.outputType m s).isSome = true) :
    (Sql.projectionTypes m s ois).isSome = true := by
  induction ois with
  | nil => rfl
  | cons oi rest ih =>
    have h1 := h oi (List.mem_cons_self ..)
    obtain ⟨t1, ht1⟩ := Option.isSome_iff_exists.mp h1
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp h2
    simp [Sql.projectionTypes, ht1, hts]

private theorem outputSchema_mk_complete (m : Mapping) (items : List (Sql.Expr × String))
    (froms : List Sql.From) (cond : List Sql.Expr) (sLevel : Sql.TypeLevel) (ts : Sql.OutputSchema)
    (hvalid : (items.map Prod.snd).all Sql.validOutputName = true)
    (hnd : (items.map Prod.snd).Nodup)
    (hfroms : Sql.fromColumns m [] [] froms = some sLevel)
    (hconds : Sql.checkExprs m [sLevel] true cond = some ())
    (hproj : Sql.projectionTypes m [sLevel] items = some ts) :
    (Sql.Select.mk false items froms cond none [] 0 none).outputSchema m [] = some ts := by
  change (do
    let names := items.map Prod.snd
    guard (names.all Sql.validOutputName && decide names.Nodup)
    guard (([] : List (Nat × SortDir × NullsOrder)).all fun k => k.1 < names.length && k.2.2 != .providerDefined)
    let level ← Sql.fromColumns m [] [] froms
    let s := [] ++ [level]
    Sql.checkExprs m s true cond
    pure ()
    Sql.projectionTypes m s items) = some ts
  simp only [hvalid, decide_eq_true hnd, Bool.and_self, List.all_nil, guard, pure,
    Option.pure_def, bind, Option.bind, ↓reduceIte, hfroms, List.nil_append, hconds, hproj]

/-- **End-to-end compilation completeness for the single-hop mapped fragment:**
every query `MATCH (a:L1)-[:R]->(b:L2) RETURN items` satisfying `HopFragmentOk`
elaborates, lowers, passes `checkOutput`, and optimizes via `compileCypher`. -/
theorem compileCypher_complete_hop
    (m : Mapping) (a b L1 L2 R : String)
    (snm tnm : NodeMapping) (em : EdgeMapping)
    (items : List Cypher.Item)
    (hok : HopFragmentOk m a b L1 L2 R snm tnm em items) :
    ∃ sql', compileCypher m
      (hopQuery a b [L1] [L2] none [R] .right none items none none) = .ok sql' := by
  have hnoAgg := items_noAgg hok.items_ok
  obtain ⟨gitems, hgitems, haliases, hgprops⟩ := elab_items_complete hok.items_ok
  have helab : Elaborate.elaborate
      (hopQuery a b [L1] [L2] none [R] .right none items none none) =
      .ok ⟨Elaborate.cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (.graphProject .replaceScope gitems .propagateError
          (.graphExpand (hopExpandSpec a b [L2] none [R] .right)
            (.graphNodeScan "default" a (.allOf [L1]))))⟩ := by
    have hba : ([a].contains b) = false := by simp [hok.b_ne_a]
    have hproj : Elaborate.elabProjection
        [a, b]
        (.graphExpand (hopExpandSpec a b [L2] none [R] .right)
          (.graphNodeScan "default" a (.allOf [L1])))
        (.mk false false items [] none none) =
        .ok (.graphProject .replaceScope gitems .propagateError
          (.graphExpand (hopExpandSpec a b [L2] none [R] .right)
            (.graphNodeScan "default" a (.allOf [L1]))), gitems.map ProjectionItem.alias) := by
      simp only [Elaborate.elabProjection, hnoAgg, Bool.false_eq_true, ↓reduceIte,
        Elaborate.elabConstNat]
      erw [hgitems]
      rfl
    simp only [Elaborate.elaborate, hopQuery, Elaborate.elabClauses, Elaborate.elabUnions,
      Elaborate.elabClause, matchHistoryName_node,
        matchHistoryName_hop, Option.isSome_none, Elaborate.elabMatchParts, Elaborate.elabPatternPart,
      Elaborate.elabChain, Elaborate.elabPropMapFilters, Elaborate.elabLabels,
      Elaborate.elabRelTypes, Elaborate.elabDir, Elaborate.elabLength,
      List.length_cons, List.length_nil, Nat.lt_irrefl,
      List.contains_nil, Bool.false_eq_true, if_false, List.nil_append, List.cons_append,
      List.foldl_nil, hba, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    erw [hproj]
    rfl
  have hscan : lower m 0 0 [] (.graphNodeScan "default" a (.allOf [L1])) =
      .ok ⟨[.item (.table snm.table)], [], [(a, .node 0 0 snm "")]⟩ := by
    simp [lower, findUnique, hok.src_node, labelConds, hok.src_no_subtypes,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hscoped : (Frag.mk [.item (.table snm.table)] []
      [(a, .node 0 0 snm "")]).scoped 0 1 = true := by
    simp [Frag.scoped, Sql.exprsScoped, Slot.scoped]
  have hhop : lower m 0 0 []
      (.graphExpand (hopExpandSpec a b [L2] none [R] .right)
        (.graphNodeScan "default" a (.allOf [L1]))) =
      .ok ⟨[.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)],
        eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
          eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm ""),
        [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")]⟩ := by
    have hexp_sup : expandSupported (hopExpandSpec a b [L2] none [R] .right) = true := rfl
    have hsingle : singleHop (hopExpandSpec a b [L2] none [R] .right) = true := rfl
    have hboth1 : expandBothSupported (hopExpandSpec a b [L2] none [R] .right) = false := rfl
    have hboth2 : expandBothVarSupported (hopExpandSpec a b [L2] none [R] .right) = false := rfl
    have hfar : farNode m ⟨[.item (.table snm.table)], [],
        [(a, .node 0 0 snm "")]⟩ (hopExpandSpec a b [L2] none [R] .right) em.targetLabel 0 2 =
        .ok (some (0, 2, tnm, "")) := by
      simp [farNode, hopExpandSpec, findUnique, hok.tgt_node,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    have hle : lowerExpand m 0 0 ⟨[.item (.table snm.table)], [], [(a, .node 0 0 snm "")]⟩
        (hopExpandSpec a b [L2] none [R] .right) =
        lowerExpandOne m 0 0 ⟨[.item (.table snm.table)], [], [(a, .node 0 0 snm "")]⟩
        (hopExpandSpec a b [L2] none [R] .right) := by
      simp [lowerExpand, hboth1, hboth2, hsingle]
    have hsrc : (hopExpandSpec a b [L2] none [R] .right).source = a := rfl
    have hdir : (hopExpandSpec a b [L2] none [R] .right).dir = .out := rfl
    have hhist : (hopExpandSpec a b [L2] none [R] .right).history = none := rfl
    simp only [lower, hscan, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [hle]
    simp only [lowerExpandOne, ensure, hexp_sup, if_true, width, Nat.zero_add,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, From.width, Nat.add_zero,
      hscoped, decide_eq_true hok.nodup_nodes, hsrc, ctxLookup, List.find?, beq_self_eq_true,
      hsingle, lowerSingleHop, hok.rel_map, hdir, nearFarLabels, RelMapping.ends, hhist, historyEdges,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    rw [hfar]
    simp only [hopExpandSpec, hok.src_keys, hok.tgt_keys,
      decide_eq_true hok.em_props_nodup, ensure, if_true, distinctFrom, bindHop,
      labelConds, hok.tgt_no_subtypes, bne_self_eq_false, bne_iff_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, List.filter_nil, List.map_nil, Option.isNone_none,
      List.append_nil, List.cons_append, List.nil_append,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  obtain ⟨sLevel, hsFroms, hsConds, hsSrcTy, hsTgtTy⟩ := hok.froms_typed
  let ctxHop : Ctx := [(b, .node 0 2 tnm ""), (a, .node 0 0 snm "")]
  have hproj_each : ∀ git ∈ gitems, ∃ se,
      projSlot ctxHop git = .ok (git.alias, .val se) ∧
      (se.outputType m [sLevel]).isSome = true ∧ se.noAgg = true := by
    intro git hgit
    rcases hgprops git hgit with ⟨prop, col, hge, hcol⟩ | ⟨prop, col, hge, hcol⟩
    · refine ⟨.col 0 0 col, ?_, hsSrcTy prop col hcol, rfl⟩
      have hba_eq : (b == a) = false := beq_false_of_ne hok.b_ne_a
      simp [projSlot, hge, lowerExpr, propCol, ctxLookup, ctxHop, hba_eq, findUnique, hcol,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map, String.empty_append]
    · refine ⟨.col 0 2 col, ?_, hsTgtTy prop col hcol, rfl⟩
      simp [projSlot, hge, lowerExpr, propCol, ctxLookup, ctxHop, findUnique, hcol,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map, String.empty_append]
  have hmapM : ∀ (gs : List ProjectionItem),
      (∀ git ∈ gs, ∃ se, projSlot ctxHop git = .ok (git.alias, .val se) ∧
        (se.outputType m [sLevel]).isSome = true ∧ se.noAgg = true) →
      ∃ pairs : List (String × Sql.Expr),
        gs.mapM (projSlot ctxHop) = .ok (pairs.map fun p => (p.1, .val p.2)) ∧
        pairs.map Prod.fst = gs.map ProjectionItem.alias ∧
        (∀ p ∈ pairs, (p.2.outputType m [sLevel]).isSome = true ∧ p.2.noAgg = true) := by
    intro gs
    induction gs with
    | nil => intro _; exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
    | cons g rest ih =>
      intro hgs
      obtain ⟨se, hse, hty, hna⟩ := hgs g (List.mem_cons_self ..)
      obtain ⟨prest, hprest, hnames, htyr⟩ := ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
      refine ⟨(g.alias, se) :: prest, mapM_except_cons hse hprest, by simp [hnames], ?_⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact ⟨hty, hna⟩
      · exact htyr p hmem
  obtain ⟨pairs, hpairs, hpair_names, hpair_tys⟩ := hmapM gitems hproj_each
  let pctx : Ctx := pairs.map fun p => (p.1, .val p.2)
  have hfind_pair : ∀ (ps : List (String × Sql.Expr)) (p : String × Sql.Expr),
      (ps.map Prod.fst).Nodup → p ∈ ps →
      (ps.map fun q => (q.1, Slot.val q.2)).find? (fun e => e.1 == p.1) = some (p.1, .val p.2) := by
    intro ps p hnd hp_in
    induction ps with
    | nil => cases hp_in
    | cons q qs ihq =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.mem_cons] at hp_in
      simp only [List.map_cons, List.find?_cons]
      rcases hp_in with rfl | hmem
      · simp
      · have hne : (q.1 == p.1) = false := by
          apply beq_false_of_ne
          intro heq
          exact hnd.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
        simp [hne, ihq hnd.2 hmem]
  have hretItems : ∀ (ps : List (String × Sql.Expr)),
      (ps.map Prod.fst).Nodup →
      (∀ p ∈ ps, (p.2.outputType m [sLevel]).isSome = true ∧ p.2.noAgg = true) →
      ∀ (sub : List (String × Sql.Expr)),
        (∀ p ∈ sub, p ∈ ps) →
        ∃ outItems : List (Sql.Expr × String),
          (sub.map Prod.fst).mapM (returnItem (ps.map fun p => (p.1, .val p.2))) = .ok outItems ∧
          outItems.map Prod.snd = sub.map Prod.fst ∧
          (∀ oi ∈ outItems, (oi.1.outputType m [sLevel]).isSome = true) := by
    intro ps hnd hps sub hsub
    induction sub with
    | nil => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
    | cons p rest ih =>
      obtain ⟨orest, horest, hnames, htyr⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      have hp_in : p ∈ ps := hsub p (List.mem_cons_self ..)
      have hna : p.2.noAgg = true := (hps p hp_in).2
      have hret1 : returnItem (ps.map fun q => (q.1, .val q.2)) p.1 = .ok (p.2, p.1) := by
        simp [returnItem, ctxLookup, hfind_pair ps p hnd hp_in, ensure, hna,
          bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      refine ⟨(p.2, p.1) :: orest, mapM_except_cons hret1 horest, by simp [hnames], ?_⟩
      intro oi hoi
      simp only [List.mem_cons] at hoi
      rcases hoi with rfl | hmem
      · exact (hps p hp_in).1
      · exact htyr oi hmem
  have hpairs_nodup : (pairs.map Prod.fst).Nodup := by
    rw [hpair_names, haliases]; exact hok.aliases_nodup
  obtain ⟨outItems, houtItems, houtNames, houtTys⟩ :=
    hretItems pairs hpairs_nodup hpair_tys pairs (fun _ h => h)
  let q : Sql.Select := .mk false outItems
    [.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)]
    (eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
      eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm ""))
    none [] 0 none
  have hcheckOut : Sql.checkOutput m q = .ok () := by
    have hvalid_names : (outItems.map Prod.snd).all Sql.validOutputName = true := by
      rw [List.all_eq_true]
      intro nm hnm
      rw [houtNames, hpair_names, haliases] at hnm
      simp only [List.mem_map] at hnm
      obtain ⟨it, hit, rfl⟩ := hnm
      exact hok.aliases_ok it hit
    have hnodup_out : (outItems.map Prod.snd).Nodup := by
      rw [houtNames]; exact hpairs_nodup
    have htf : Sql.checkTableFnFroms m 0
        (eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
          eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm ""))
        0 [.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)] = .ok () := by
      simp [Sql.checkTableFnFroms, Sql.checkTableFnItem, hok.no_table_fns,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
    have hschema : (q.outputSchema m []).isSome = true := by
      have hpt := projTypes_complete m [sLevel] outItems houtTys
      obtain ⟨ts, hts⟩ := Option.isSome_iff_exists.mp hpt
      have hqs := outputSchema_mk_complete m outItems
        [.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)]
        (eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
          eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm ""))
        sLevel ts hvalid_names hnodup_out hsFroms hsConds hts
      simp [q, hqs]
    simp [q, Sql.checkOutput, hvalid_names, hnodup_out, htf, hschema, ensure,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hlower : lowerPlan m ⟨Elaborate.cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
      (.graphProject .replaceScope gitems .propagateError
        (.graphExpand (hopExpandSpec a b [L2] none [R] .right)
          (.graphNodeScan "default" a (.allOf [L1]))))⟩ = .ok q := by
    have hpol : policySupported Elaborate.cypherPolicy = true := rfl
    have hret_nodup : (gitems.map ProjectionItem.alias).Nodup := by
      rw [haliases]; exact hok.aliases_nodup
    have hproj_lower : lower m 0 0 []
        (.graphProject .replaceScope gitems .propagateError
          (.graphExpand (hopExpandSpec a b [L2] none [R] .right)
            (.graphNodeScan "default" a (.allOf [L1])))) =
        .ok ⟨[.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)],
          eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" em.sourceKey) ++
            eqExprs (cols 0 1 "" em.targetKey) (nodeKey 0 2 tnm ""),
          pctx⟩ := by
      simp only [lower, hhop, ensure, beq_self_eq_true, Bool.and_self, if_true,
        bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      have hpairs' : List.mapM (projSlot [(b, Slot.node 0 2 tnm ""), (a, Slot.node 0 0 snm "")]) gitems =
          Except.ok pctx := hpairs
      rw [hpairs']
    have hret_lower : lowerReturn m (.graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (.graphProject .replaceScope gitems .propagateError
          (.graphExpand (hopExpandSpec a b [L2] none [R] .right)
            (.graphNodeScan "default" a (.allOf [L1]))))) = .ok q := by
      simp only [lowerReturn, peelSlice, peelSort, peelDistinct, Option.all_none, ensure, if_true,
        hproj_lower, ← hpair_names, decide_eq_true hpairs_nodup, pctx, houtItems, List.mapM_nil,
        Option.isSome_none, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
      rfl
    simp [lowerPlan, hpol, ensure, lowerQuery, hret_lower, hcheckOut,
      bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  exact ⟨Sql.optimizeFor m q, by
    simp [compileCypher, helab, hlower, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]⟩

end CypherLean
