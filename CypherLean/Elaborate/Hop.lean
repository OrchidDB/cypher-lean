import CypherLean.Elaborate.Clauses
import CypherLean.Proof.WellFormed

/-!
# Elaboration Correctness for Single-Hop Relationship Traversals

Proves `elaboration_correct_match_hop_where_return`: for any directed single-hop query

```cypher
MATCH (a:L1)-[r:R]->(b:L2) [WHERE p] RETURN items [SKIP s] [LIMIT l]
```

(with `->` or `<-`, named `[r:R]` or anonymous `[:R]`), on any `PGraph CypherScalar`
satisfying `G.UniqueNodeKeys`, openCypher evaluation on `embedGraph G` matches
`GraphSemantics.run G plan` row-for-row under `OutRowRel G`.
-/

namespace CypherLean.Elaborate

open CypherLean Cypher GraphIR

set_option maxHeartbeats 400000

/-- The `ExpandSpec` produced by `elaborate` for a single hop `(a)-[rv:rtypes dir]->(b:ls2)`. -/
def hopExpandSpec (a b : String) (ls2 : List String) (rv : Option String)
    (rtypes : List String) (dir : Cypher.Direction) : ExpandSpec := {
  graph := "default"
  source := a
  target := b
  targetMode := .bindNew
  targetLabels := elabLabels ls2
  relBinding := rv
  relTypes := elabRelTypes rtypes
  dir := elabDir dir
  length := ⟨1, some 1⟩
  history := none
  path := none
  pathMode := .trail
  matchMode := .differentRelationships
  pathMaterialization := .none
  pathUpdate := .none
}

/-- AST of `MATCH (a:ls1)-[rv:rtypes dir]->(b:ls2) [WHERE pred] RETURN items [SKIP skip] [LIMIT limit]`. -/
def hopQuery (a b : String) (ls1 ls2 : List String) (rv : Option String)
    (rtypes : List String) (dir : Cypher.Direction) (pred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr) : Cypher.Query :=
  .mk [
    .match false [.mk none (.mk (.mk (some a) ls1 none) [(.mk rv rtypes none dir none, .mk (some b) ls2 none)])] pred,
    .return (.mk false false items [] skip limit)
  ] []

/-! ## Structural unpacking of `elaborate (hopQuery ...)` -/

theorem elaborate_hop_eq (a b : String) (ls1 ls2 : List String) (rv : Option String)
    (rtypes : List String) (dir : Cypher.Direction) (pred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hba : b ≠ a) (hnoAgg : itemsAgg items = false)
    {plan : GraphIR.Plan}
    (helab : elaborate (hopQuery a b ls1 ls2 rv rtypes dir pred items skip limit) = .ok plan) :
    ∃ n2 gitems sk lim,
      (match pred with
        | none => Except.ok (GraphIR.Node.graphExpand (hopExpandSpec a b ls2 rv rtypes dir)
            (.graphNodeScan "default" a (elabLabels ls1)))
        | some p => do
          let gp ← elabExpr p
          Except.ok (GraphIR.Node.graphFilter gp (.graphExpand (hopExpandSpec a b ls2 rv rtypes dir)
            (.graphNodeScan "default" a (elabLabels ls1))))) = .ok n2 ∧
      items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems ∧
      elabConstNat "SKIP" skip = .ok sk ∧
      elabConstNat "LIMIT" limit = .ok lim ∧
      plan = ⟨cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (match sk, lim with
          | none, none => .graphProject .replaceScope gitems .propagateError n2
          | s, l => .graphSlice (s.getD 0) l none (.graphProject .replaceScope gitems .propagateError n2))⟩ := by
  have hnotc : ([a].contains b) = false := by simp [hba]
  have hchain_eq : elabChain none a [a] (.graphNodeScan "default" a (elabLabels ls1))
      [(.mk rv rtypes none dir none, .mk (some b) ls2 none)] =
      .ok (.graphExpand (hopExpandSpec a b ls2 rv rtypes dir) (.graphNodeScan "default" a (elabLabels ls1)),
        ([a] ++ [b]) ++ match rv with | some r => if [a].contains r then [] else [r] | none => []) := by
    cases rv <;> simp [elabChain, elabPropMapFilters, elabLength, hnotc, hba, hopExpandSpec,
      bind, Except.bind, pure, Except.pure]
  simp only [hopQuery, elaborate, elabClauses, elabUnions, elabClause, matchHistoryName_node, matchHistoryName_hop, Option.isSome_none, elabMatchParts,
    elabPatternPart, elabPropMapFilters, elabProjection, hnoAgg,
    Bool.false_eq_true, if_false, List.nil_append, List.append_nil, List.isEmpty_nil, if_true,
    bind_ok, pure_ok, List.contains_nil, List.foldl_nil, Except.ok.injEq] at helab
  obtain ⟨root0, ⟨⟨n2, sc2, f2⟩, ⟨⟨n1, sc1⟩, ⟨⟨n0, sc0⟩, ⟨v', hv', fs', hfs', hch⟩, h1⟩, hm⟩, hrest⟩, root1, hr1, rfl⟩ := helab
  cases hv'; cases hfs'; cases hr1
  simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_nil, hchain_eq, Except.ok.injEq, Prod.mk.injEq] at hch
  obtain ⟨rfl, rfl⟩ := hch
  cases h1
  have hf2 : f2 = false ∧ (match pred with
      | none => Except.ok (GraphIR.Node.graphExpand (hopExpandSpec a b ls2 rv rtypes dir)
          (.graphNodeScan "default" a (elabLabels ls1)))
      | some p => elabExpr p >>= fun gp => Except.ok (GraphIR.Node.graphFilter gp
          (.graphExpand (hopExpandSpec a b ls2 rv rtypes dir)
            (.graphNodeScan "default" a (elabLabels ls1))))) = .ok n2 := by
    cases pred with
    | none =>
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨y, rfl, rfl, _, rfl⟩ := hm
      exact ⟨rfl, rfl⟩
    | some p =>
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨gp, hgp, y, rfl, rfl, _, rfl⟩ := hm
      exact ⟨rfl, by simp [hgp, bind, Except.bind, hopExpandSpec]⟩
  obtain ⟨rfl, hn2⟩ := hf2
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest
  obtain ⟨⟨retNode, retFields, retIsRet⟩, ⟨⟨sliceNode, sliceFields⟩, ⟨gitems, hgitems, ⟨pNode, pFields⟩, hpNode, y1, hy1, sk, hsk, lim, hlim, hslice⟩, hretNode⟩, hfinal⟩ := hrest
  cases hpNode; cases hy1; cases hslice; cases hretNode
  simp only [if_true, Except.ok.injEq] at hfinal
  subst hfinal
  exact ⟨n2, gitems, sk, lim, hn2, hgitems, hsk, hlim, rfl⟩

/-! ## Helper lemmas for hop matching -/

private theorem rowRel_bindV {G : PGraph CypherScalar} {r : Cypher.Row} {gr : BRow CypherScalar}
    (hrel : RowRel G r gr) (x : String) {v : Value} {gv : GVal CypherScalar}
    (hv : ValRel G v gv) :
    RowRel G (r.bindV x v) (setB gr x gv) := by
  intro k w hlk
  unfold Row.bindV at hlk
  by_cases hkx : k = x
  · subst hkx
    have : ((r.filter fun p => p.1 != k) ++ [(k, v)]).lookup k = some v := by
      clear hrel hlk
      induction r with
      | nil => simp [List.lookup]
      | cons p rest ih =>
        simp only [List.filter_cons]
        by_cases hp : p.1 = k
        · simp [hp, ih]
        · have hne : (p.1 != k) = true := by simp [hp]
          have hbeq : (k == p.1) = false := by simp [Ne.symm hp]
          simp [hne, List.lookup, hbeq, ih]
    rw [this] at hlk; cases hlk
    simp [setB, hv]
  · have hne : ((r.filter fun p => p.1 != x) ++ [(x, v)]).lookup k = r.lookup k := by
      clear hrel hlk
      induction r with
      | nil =>
        have hbeq : (k == x) = false := by simp [hkx]
        simp [List.lookup, hbeq]
      | cons p rest ih =>
        simp only [List.filter_cons]
        by_cases hpx : p.1 = x
        · have hbeq : (k == x) = false := by simp [hkx]
          simp [hpx, List.lookup, hbeq, ih]
        · have hne' : (p.1 != x) = true := by simp [hpx]
          simp only [hne', ↓reduceIte, List.cons_append, List.lookup]
          cases k == p.1 <;> simp [ih]
    rw [hne] at hlk
    simp only [setB, hkx, ↓reduceIte]
    exact hrel k w hlk

private theorem lookup_bindV_ne (r : Cypher.Row) (x k : String) (v : Value) (hne : k ≠ x) :
    (r.bindV x v).lookup k = r.lookup k := by
  unfold Row.bindV
  induction r with
  | nil =>
    have hbeq : (k == x) = false := by simp [hne]
    simp [List.lookup, hbeq]
  | cons p rest ih =>
    simp only [List.filter_cons]
    by_cases hpx : p.1 = x
    · have hbeq : (k == x) = false := by simp [hne]
      simp [hpx, List.lookup, hbeq, ih]
    · have hne' : (p.1 != x) = true := by simp [hpx]
      simp only [hne', ↓reduceIte, List.cons_append, List.lookup]
      cases k == p.1 <;> simp [ih]

private theorem relOk_embedEdge (G : PGraph CypherScalar) (rtypes : List String) (j : Nat)
    (e : GEdge CypherScalar) :
    relOk rtypes .null (embedEdge G.nodes j e) = labelMatch (elabRelTypes rtypes) e.type := by
  unfold relOk embedEdge propsMatch
  simp only [Bool.and_true]
  cases rtypes with
  | nil => rfl
  | cons t ts =>
    simp only [List.isEmpty_cons, Bool.false_or, elabRelTypes, labelMatch]

private theorem matchNode_target_filter (G : PGraph CypherScalar) (hu : G.UniqueNodeKeys)
    (E : Env) (hG : E.G = embedGraph G) (r1 : Cypher.Row) (gr1 : BRow CypherScalar)
    (hrel1 : RowRel G r1 gr1) (b : String) (hfresh : r1.lookup b = none)
    (ls2 : List String) (farLbl : String) (farKey : List (Option CypherScalar)) :
    ∃ ns, matchNode E r1 (.mk (some b) ls2 none) = .ok ns ∧
      Forall2 (fun p gr => RowRel G p.1 gr)
        (ns.filter (·.2 == findNodeIdx G.nodes farLbl farKey))
        ((G.nodes.filter fun t => t.label == farLbl && nodeLabelMatch (elabLabels ls2) t && keyEq farKey t.key).map
          fun t => setB gr1 b (.node t)) := by
  have haux : ∀ (k : Nat) (ts : List (GNode CypherScalar)),
      (∀ j t, ts[j]? = some t → G.nodes[k + j]? = some t) →
      ∃ ns, (mapIdxFrom embedNode k ts).filterM
        (fun n => if !labelsMatch ls2 n.labels then pure false else propsMatch n.props .null) = .ok ns ∧
      Forall2 (fun nr gt => RowRel G (r1.bindV b (.node nr.id)) (setB gr1 b (.node gt)))
        (ns.filter (·.id == findNodeIdx G.nodes farLbl farKey))
        (ts.filter fun t => t.label == farLbl && nodeLabelMatch (elabLabels ls2) t && keyEq farKey t.key) := by
    intro k ts
    induction ts generalizing k with
    | nil => intro _; exact ⟨[], rfl, .nil⟩
    | cons t rest ih =>
      intro hidx
      have ht0 : G.nodes[k]? = some t := by simpa using hidx 0 t rfl
      have hrest : ∀ j m, rest[j]? = some m → G.nodes[(k + 1) + j]? = some m := by
        intro j m hm
        have h1 := hidx (j + 1) m (by simpa using hm)
        have hadd : k + (j + 1) = (k + 1) + j := by omega
        rwa [hadd] at h1
      obtain ⟨nsRest, hnsRest, hrelRest⟩ := ih (k + 1) hrest
      have hlab : labelsMatch ls2 (t.label :: t.extraLabels) = nodeLabelMatch (elabLabels ls2) t :=
        labelsMatch_node ls2 t
      have hfind_iff := findNodeIdx_eq_iff hu ht0 farLbl farKey
      have hkey_comm := keyEq_symm t.key farKey
      have heq_cond : (k == findNodeIdx G.nodes farLbl farKey) = (t.label == farLbl && keyEq farKey t.key) := by
        cases h1 : (k == findNodeIdx G.nodes farLbl farKey) with
        | true =>
          have hk : findNodeIdx G.nodes farLbl farKey = k := (beq_iff_eq.mp h1).symm
          obtain ⟨hl, hk'⟩ := hfind_iff.mp hk
          rw [hkey_comm] at hk'
          simp [hl, hk']
        | false =>
          symm
          apply Bool.eq_false_iff.mpr
          intro h2
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          rw [← hkey_comm] at h2
          have hk := hfind_iff.mpr h2
          simp [hk] at h1
      rw [mapIdxFrom, filterM_cons]
      cases hlm : nodeLabelMatch (elabLabels ls2) t with
      | false =>
        refine ⟨nsRest, ?_, ?_⟩
        · simp only [embedNode, hlab, hlm, Bool.not_false, ↓reduceIte, bind, Except.bind, pure, Except.pure]
          simp only [pure, Except.pure] at hnsRest
          rw [hnsRest]; rfl
        · simp [hlm, hrelRest]
      | true =>
        refine ⟨embedNode k t :: nsRest, ?_, ?_⟩
        · simp only [embedNode, hlab, hlm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (propsMatch (embedProps t.props) .null >>= fun b =>
            List.filterM (fun n => if (!labelsMatch ls2 n.labels) = true then pure false else propsMatch n.props .null)
              (mapIdxFrom embedNode (k + 1) rest) >>= fun ys =>
            Except.ok (if b = true then embedNode k t :: ys else ys)) = Except.ok (embedNode k t :: nsRest)
          rw [hnsRest]; rfl
        · simp only [List.filter_cons, embedNode, heq_cond, hlm, Bool.and_true]
          cases (t.label == farLbl && keyEq farKey t.key) with
          | false => exact hrelRest
          | true => exact .cons (rowRel_bindV hrel1 b (.node ht0)) hrelRest
  obtain ⟨ns0, hns0, hrel0⟩ := haux 0 G.nodes (fun j t h => by simpa using h)
  refine ⟨ns0.map fun n => (r1.bindV b (.node n.id), n.id), ?_, ?_⟩
  · unfold matchNode
    simp only [evalOpt, Option.getD_none, Option.bind, hfresh, hG, embedGraph, bind, Except.bind, pure, Except.pure]
    simp only [pure, Except.pure] at hns0
    erw [hns0]
  · rw [List.filter_map]
    simp only [Function.comp_def]
    exact hrel0.map (f := fun (n : NodeRec) => (r1.bindV b (.node n.id), n.id))
      (g := fun (t : GNode CypherScalar) => setB gr1 b (.node t)) (fun _ _ h => h)

private theorem Forall2_flatten_mapM {α β γ : Type} {R : β → γ → Prop}
    {f : α → Result (List β)} {g : α → List γ} :
    ∀ {xs : List α},
      (∀ x ∈ xs, ∃ ys, f x = .ok ys ∧ Forall2 R ys (g x)) →
      ∃ out, xs.mapM f = .ok out ∧ Forall2 R out.flatten (xs.flatMap g)
  | [], _ => ⟨[], rfl, .nil⟩
  | x :: rest, h => by
    obtain ⟨y, hy, hrel⟩ := h x (List.mem_cons_self ..)
    obtain ⟨ys, hys, hrelRest⟩ := Forall2_flatten_mapM (fun z hz => h z (List.mem_cons_of_mem _ hz))
    refine ⟨y :: ys, ?_, ?_⟩
    · simp [List.mapM_cons, hy, hys, bind, Except.bind, pure, Except.pure]
    · simp only [List.flatten_cons, List.flatMap_cons]
      exact Forall2.append hrel hrelRest

/-- Helper to bind an optional relationship variable without creating a dependent match. -/
private def bindRv (rv : Option String) (r0 : Cypher.Row) (rid : Nat) : Cypher.Row :=
  match rv with | some x => r0.bindV x (.rel rid) | none => r0

/-- Exact correspondence between openCypher's `matchChain` on one directed hop and
Graph IR's `expandRow` on `G`, given `G.UniqueNodeKeys`. -/
theorem matchHop_row (G : PGraph CypherScalar) (hu : G.UniqueNodeKeys)
    (E : Env) (hG : E.G = embedGraph G)
    (a b : String) (hba : b ≠ a) (rv : Option String) (hrv : rv ≠ some a ∧ rv ≠ some b)
    (ls2 rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    {i : Nat} {n : GNode CypherScalar} (hi : G.nodes[i]? = some n) :
    ∃ cs, matchChain E [(a, .node i)] [] i [(.mk rv rtypes none dir none, .mk (some b) ls2 none)] = .ok cs ∧
      Forall2 (fun c gr => RowRel G c.1 gr) cs
        (expandRow G (hopExpandSpec a b ls2 rv rtypes dir) (setB emptyRow a (.node n))) := by
  let r0 : Cypher.Row := [(a, .node i)]
  let gr0 : BRow CypherScalar := setB emptyRow a (.node n)
  have hrel0 : RowRel G r0 gr0 := by
    intro k w hlk
    simp only [r0, List.lookup] at hlk
    by_cases hka : k = a
    · subst hka; simp only [beq_self_eq_true] at hlk; cases hlk
      simp [gr0, setB, ValRel.node hi]
    · have hbeq : (k == a) = false := by simp [hka]
      simp [hbeq] at hlk
  have hrv_lookup : rv.bind (r0.lookup ·) = none := by
    cases rv with
    | none => rfl
    | some x =>
      have hxa : x ≠ a := fun heq => hrv.1 (congrArg some heq)
      have hbeq : (x == a) = false := by simp [hxa]
      simp [r0, List.lookup, hbeq]
  -- Relate `steps` over `mapIdxFrom (embedEdge G.nodes) k es` to `expandRow` over `es`.
  let stepFn : GEdge CypherScalar → List (BRow CypherScalar) := fun e =>
    let s := hopExpandSpec a b ls2 rv rtypes dir
    if labelMatch s.relTypes e.type && (ends s.dir e).1.1 == n.label &&
        keyEq n.key (ends s.dir e).1.2 && !([] : List (GEdge CypherScalar)).contains e then
      let r1 := match s.relBinding with | some x => setB gr0 x (.edge e) | none => gr0
      let far := (ends s.dir e).2
      (G.nodes.filter fun t => t.label == far.1 && nodeLabelMatch s.targetLabels t &&
        keyEq far.2 t.key).map fun t => setB r1 s.target (.node t)
    else []
  have hexp_eq : expandRow G (hopExpandSpec a b ls2 rv rtypes dir) gr0 = G.edges.flatMap stepFn := by
    unfold expandRow
    simp only [hopExpandSpec, gr0, setB, ↓reduceIte, historyOf, stepFn, reduceCtorEq]
    rfl
  rw [hexp_eq]
  let chainBody : Cypher.Row × List Nat × List (Nat × Nat) × Nat →
      Result (List (Cypher.Row × List Nat × List (Nat × Nat))) :=
    fun (r', seen', pe', nxt) => do
      let ns ← matchNode E r' (.mk (some b) ls2 none)
      let ns := ns.filter (·.2 == nxt)
      let more ← ns.mapM fun (r2, _) => matchChain E r2 seen' nxt []
      return more.flatten.map fun (r3, u3, pe3) => (r3, u3, pe' ++ pe3)
  have hstep_aux : ∀ (k : Nat) (es : List (GEdge CypherScalar)),
      (∀ j e, es[j]? = some e → G.edges[k + j]? = some e) →
      let ss : List (Nat × Nat) := (mapIdxFrom (embedEdge G.nodes) k es).flatMap fun e =>
        if relOk rtypes .null e && !([] : List Nat).contains e.id then (stepOver dir i e).map (e.id, ·) else []
      ∃ out : List (List (Cypher.Row × List Nat × List (Nat × Nat))),
        (ss.map fun (rid, nxt) =>
          (bindRv rv r0 rid, rid :: [], [(rid, nxt)], nxt)).mapM chainBody = .ok out ∧
        Forall2 (fun c gr => RowRel G c.1 gr) out.flatten (es.flatMap stepFn) := by
    intro k es
    induction es generalizing k with
    | nil => intro _; exact ⟨[], rfl, .nil⟩
    | cons e rest ih =>
      intro hidx
      have he0 : G.edges[k]? = some e := by simpa using hidx 0 e rfl
      have hrest : ∀ j e', rest[j]? = some e' → G.edges[(k + 1) + j]? = some e' := by
        intro j e' he'
        have h1 := hidx (j + 1) e' (by simpa using he')
        have hadd : k + (j + 1) = (k + 1) + j := by omega
        rwa [hadd] at h1
      obtain ⟨outRest, houtRest, hrelRest⟩ := ih (k + 1) hrest
      have hrok : relOk rtypes .null (embedEdge G.nodes k e) = labelMatch (elabRelTypes rtypes) e.type :=
        relOk_embedEdge G rtypes k e
      -- Compute the head step for both `dir = .right` and `dir = .left`.
      have hnear_far :
          (stepOver dir i (embedEdge G.nodes k e) =
            if (ends (elabDir dir) e).1.1 == n.label && keyEq n.key (ends (elabDir dir) e).1.2 then
              [findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2]
            else []) := by
        rcases hdir with rfl | rfl
        · simp only [stepOver, embedEdge, elabDir, ends]
          have hiff := findNodeIdx_eq_iff hu hi e.srcLabel e.src
          have hcond : (findNodeIdx G.nodes e.srcLabel e.src == i) = (e.srcLabel == n.label && keyEq n.key e.src) := by
            cases h1 : (findNodeIdx G.nodes e.srcLabel e.src == i) with
            | true =>
              obtain ⟨hl, hk⟩ := hiff.mp (beq_iff_eq.mp h1)
              simp [hl, hk]
            | false =>
              symm; apply Bool.eq_false_iff.mpr; intro h2
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              have := hiff.mpr ⟨h2.1.symm, h2.2⟩
              simp [this] at h1
          rw [hcond]
        · simp only [stepOver, embedEdge, elabDir, ends]
          have hiff := findNodeIdx_eq_iff hu hi e.dstLabel e.dst
          have hcond : (findNodeIdx G.nodes e.dstLabel e.dst == i) = (e.dstLabel == n.label && keyEq n.key e.dst) := by
            cases h1 : (findNodeIdx G.nodes e.dstLabel e.dst == i) with
            | true =>
              obtain ⟨hl, hk⟩ := hiff.mp (beq_iff_eq.mp h1)
              simp [hl, hk]
            | false =>
              symm; apply Bool.eq_false_iff.mpr; intro h2
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              have := hiff.mpr ⟨h2.1.symm, h2.2⟩
              simp [this] at h1
          rw [hcond]
      simp only [mapIdxFrom, List.flatMap_cons, hrok, List.contains_nil, Bool.not_false, Bool.and_true,
        hnear_far, List.map_append, stepFn, hopExpandSpec]
      by_cases hmatch : (labelMatch (elabRelTypes rtypes) e.type &&
          ((ends (elabDir dir) e).1.1 == n.label && keyEq n.key (ends (elabDir dir) e).1.2)) = true
      · simp only [Bool.and_eq_true] at hmatch
        obtain ⟨hrt, hnf⟩ := hmatch
        simp only [hrt, hnf, ↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.mapM_cons, Bool.and_true]
        let r1 := match rv with | some x => r0.bindV x (.rel k) | none => r0
        let gr1 := match rv with | some x => setB gr0 x (.edge e) | none => gr0
        have hrel1 : RowRel G r1 gr1 := by
          cases rv with
          | none => exact hrel0
          | some x => exact rowRel_bindV hrel0 x (.rel he0)
        have hfresh_b : r1.lookup b = none := by
          have hb0 : r0.lookup b = none := by
            have hbeq : (b == a) = false := by simp [hba]
            simp [r0, List.lookup, hbeq]
          cases rv with
          | none => exact hb0
          | some x =>
            have hbx : b ≠ x := fun heq => hrv.2 (congrArg some heq.symm)
            rw [lookup_bindV_ne r0 x b (.rel k) hbx]
            exact hb0
        obtain ⟨ns, hns, hnsRel⟩ := matchNode_target_filter G hu E hG r1 gr1 hrel1 b hfresh_b ls2
          (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2
        have hmore_eq : ∀ (xs : List (Cypher.Row × Nat)),
            xs.mapM (fun (r2, _) => matchChain E r2 [k] (findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2) []) =
            .ok (xs.map fun p => [(p.1, [k], [])]) := by
          intro xs; induction xs with
          | nil => rfl
          | cons p rest' ih' =>
            rw [List.mapM_cons, ih']
            rfl
        have hflat_map : ∀ (xs : List (Cypher.Row × Nat)),
            (xs.map fun p => [(p.1, [k], [])]).flatten.map (fun (r3, u3, pe3) => (r3, u3, [(k, findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)] ++ pe3)) =
            xs.map fun p => (p.1, [k], [(k, findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)]) := by
          intro xs; induction xs with
          | nil => rfl
          | cons p rest' ih' =>
            rw [List.map_cons, List.flatten_cons, List.map_append, List.map_cons, List.map_nil,
              List.cons_append, List.nil_append, ih']
            rfl
        have hhead_ok : chainBody (bindRv rv r0 k, [k], [(k, findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)],
            findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2) =
            .ok ((ns.filter (·.2 == findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)).map
              fun p => (p.1, [k], [(k, findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)])) := by
          dsimp only [chainBody]
          change (matchNode E r1 (.mk (some b) ls2 none) >>= fun ns =>
            let ns := ns.filter (·.2 == findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)
            (ns.mapM fun (r2, _) => matchChain E r2 [k] (findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2) []) >>= fun more =>
            pure (more.flatten.map fun (r3, u3, pe3) => (r3, u3, [(k, findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)] ++ pe3))) = _
          rw [hns]
          dsimp only [bind, Except.bind]
          rw [hmore_eq]
          dsimp only [bind, Except.bind, pure, Except.pure]
          rw [hflat_map]
        refine ⟨((ns.filter (·.2 == findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)).map
            fun p => (p.1, [k], [(k, findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)])) :: outRest, ?_, ?_⟩
        · simp only [embedEdge, bind, Except.bind, pure, Except.pure]
          have htail : (List.map (fun (rid, nxt) =>
              (bindRv rv r0 rid, [rid], [(rid, nxt)], nxt))
              (List.flatMap (fun e => if relOk rtypes .null e = true then List.map (fun x => (e.id, x)) (stepOver dir i e) else [])
                (mapIdxFrom (embedEdge G.nodes) (k + 1) rest))).mapM chainBody = .ok outRest := by
            simpa [List.contains_nil] using houtRest
          rw [hhead_ok, htail]
        · simp only [List.flatten_cons, List.flatMap_cons]
          have h1 : Forall2 (fun (c : Cypher.Row × List Nat × List (Nat × Nat)) gr => RowRel G c.1 gr)
              ((ns.filter (·.2 == findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)).map
                fun p => (p.1, [k], [(k, findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)]))
              ((G.nodes.filter fun t => t.label == (ends (elabDir dir) e).2.1 &&
                  nodeLabelMatch (elabLabels ls2) t && keyEq (ends (elabDir dir) e).2.2 t.key).map
                fun t => setB gr1 b (.node t)) := by
            simpa using hnsRel.map (f := fun (p : Cypher.Row × Nat) => (p.1, [k], [(k, findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2)]))
              (g := id) (R' := fun c gr => RowRel G c.1 gr) (fun _ _ h => h)
          exact Forall2.append h1 (by simpa [stepFn, hopExpandSpec] using hrelRest)
      · have hcond_false : (labelMatch (elabRelTypes rtypes) e.type &&
            ((ends (elabDir dir) e).1.1 == n.label && keyEq n.key (ends (elabDir dir) e).1.2)) = false :=
          Bool.eq_false_iff.mpr hmatch
        have hcond_false' : ((labelMatch (elabRelTypes rtypes) e.type &&
            (ends (elabDir dir) e).1.1 == n.label) && keyEq n.key (ends (elabDir dir) e).1.2) = false := by
          rw [Bool.and_assoc]; exact hcond_false
        have hif_nil : (if labelMatch (elabRelTypes rtypes) e.type = true then
            List.map (fun x => ((embedEdge G.nodes k e).id, x))
              (if ((ends (elabDir dir) e).1.1 == n.label && keyEq n.key (ends (elabDir dir) e).1.2) = true then
                [findNodeIdx G.nodes (ends (elabDir dir) e).2.1 (ends (elabDir dir) e).2.2]
              else [])
            else []) = [] := by
          cases hrt : labelMatch (elabRelTypes rtypes) e.type with
          | false => rfl
          | true =>
            rw [hrt, Bool.true_and] at hcond_false
            simp [hcond_false]
        rw [hif_nil, hcond_false']
        simp only [List.map_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
        exact ⟨outRest, by simpa [List.contains_nil] using houtRest, by simpa [stepFn, hopExpandSpec] using hrelRest⟩
  obtain ⟨out, hout, hrelOut⟩ := hstep_aux 0 G.edges (fun j e h => by simpa using h)
  refine ⟨out.flatten, ?_, hrelOut⟩
  unfold matchChain matchRel
  simp only [evalOpt, Option.getD_none, hG, embedGraph, steps, bind, Except.bind, pure, Except.pure]
  have hrv_l : (rv.bind fun x => List.lookup x [(a, Value.node i)]) = none := hrv_lookup
  rw [hrv_l]
  dsimp only
  simp only [chainBody, bindRv, r0, bind, Except.bind, pure, Except.pure] at hout
  have hgoal_eq : ∀ (x : Result (List (List (Cypher.Row × List Nat × List (Nat × Nat))))),
      x = Except.ok out →
      Except.bind x (fun v => Except.ok v.flatten) = Except.ok out.flatten := by
    intro x hx; rw [hx]; rfl
  exact hgoal_eq _ hout

private theorem evalClause_match_one (E : Env) (part : PatternPart) (pred : Option Cypher.Expr)
    {ms : List (Cypher.Row × List Nat)} {t1 : List Cypher.Row}
    (hms : matchParts E [] [] [part] = .ok ms)
    (ht1 : evalClause E [[]] (.match false [part] pred) = .ok t1) :
    ∃ kept,
      ms.filterM (fun (row, _) => match pred with
        | none => (pure true : Result Bool)
        | some p => do pure ((← Value.truth (← evalE E none row p)) == some true)) = .ok kept ∧
      kept.map Prod.fst = t1 := by
  cases pred with
  | none =>
    change (([[]] : List Cypher.Row).mapM fun (r : Cypher.Row) => do
      let ms ← matchParts E r [] [part]
      let kept ← ms.filterM fun (_ : Cypher.Row × List Nat) => pure true
      if false && kept.isEmpty then
        let fresh := ([part].flatMap PatternPart.vars).filter (!r.has ·)
        return [fresh.foldl (fun (row : Cypher.Row) x => row.bindV x .null) r]
      else return kept.map Prod.fst) >>= (fun out => pure out.flatten) = .ok t1 at ht1
    simp only [Bool.false_and, Bool.false_eq_true, if_false, List.mapM_cons, List.mapM_nil,
      hms, bind_ok, pure_ok, Except.ok.injEq] at ht1
    obtain ⟨w, ⟨kept, ⟨ms', rfl, a1, ha1, rfl⟩, _, rfl, rfl⟩, rfl⟩ := ht1
    exact ⟨a1, ha1, by simp⟩
  | some p =>
    change (([[]] : List Cypher.Row).mapM fun (r : Cypher.Row) => do
      let ms ← matchParts E r [] [part]
      let kept ← ms.filterM fun ((row, _) : Cypher.Row × List Nat) => do
        pure ((← Value.truth (← evalE E none row p)) == some true)
      if false && kept.isEmpty then
        let fresh := ([part].flatMap PatternPart.vars).filter (!r.has ·)
        return [fresh.foldl (fun (row : Cypher.Row) x => row.bindV x .null) r]
      else return kept.map Prod.fst) >>= (fun out => pure out.flatten) = .ok t1 at ht1
    simp only [Bool.false_and, Bool.false_eq_true, if_false, List.mapM_cons, List.mapM_nil,
      hms, bind_ok, pure_ok, Except.ok.injEq] at ht1
    obtain ⟨w, ⟨kept, ⟨ms', rfl, a1, ha1, rfl⟩, _, rfl, rfl⟩, rfl⟩ := ht1
    exact ⟨a1, ha1, by simp⟩

/-- Exact correspondence for `MATCH (a:ls1)-[rv:rtypes dir]->(b:ls2) [WHERE pred]`. -/
theorem evalClause_match_hop (G : PGraph CypherScalar) (hu : G.UniqueNodeKeys)
    (E : Env) (hG : E.G = embedGraph G)
    (a b : String) (hba : b ≠ a) (rv : Option String) (hrv : rv ≠ some a ∧ rv ≠ some b)
    (ls1 ls2 rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (pred : Option Cypher.Expr) {t1 : List Cypher.Row}
    (ht1 : evalClause E [[]] (.match false
      [.mk none (.mk (.mk (some a) ls1 none) [(.mk rv rtypes none dir none, .mk (some b) ls2 none)])] pred) = .ok t1) :
    ∃ hopRows,
      Forall2 (RowRel G) hopRows
        ((G.nodes.filter fun n => nodeLabelMatch (elabLabels ls1) n).flatMap
          fun n => expandRow G (hopExpandSpec a b ls2 rv rtypes dir) (setB emptyRow a (.node n))) ∧
      hopRows.filterM (fun row => match pred with
        | none => pure true
        | some p => do pure ((← Value.truth (← evalE E none row p)) == some true)) = .ok t1 := by
  -- Unpack `matchNode` scan of `a` with index tracking.
  have hscan_aux : ∀ (k : Nat) (ns : List (GNode CypherScalar)),
      (∀ j n, ns[j]? = some n → G.nodes[k + j]? = some n) →
      ∃ rs, (mapIdxFrom embedNode k ns).filterM
        (fun n => if !labelsMatch ls1 n.labels then pure false else propsMatch n.props .null) = .ok rs ∧
      Forall2 (fun nr gn => G.nodes[nr.id]? = some gn) rs
        (ns.filter fun n => nodeLabelMatch (elabLabels ls1) n) := by
    intro k ns
    induction ns generalizing k with
    | nil => intro _; exact ⟨[], rfl, .nil⟩
    | cons n rest ih =>
      intro hidx
      have hn0 : G.nodes[k]? = some n := by simpa using hidx 0 n rfl
      have hrest : ∀ j m, rest[j]? = some m → G.nodes[(k + 1) + j]? = some m := by
        intro j m hm
        have h1 := hidx (j + 1) m (by simpa using hm)
        have hadd : k + (j + 1) = (k + 1) + j := by omega
        rwa [hadd] at h1
      obtain ⟨rsRest, hrsRest, hrelRest⟩ := ih (k + 1) hrest
      have hlab : labelsMatch ls1 (n.label :: n.extraLabels) = nodeLabelMatch (elabLabels ls1) n :=
        labelsMatch_node ls1 n
      rw [mapIdxFrom, filterM_cons]
      cases hlm : nodeLabelMatch (elabLabels ls1) n with
      | false =>
        refine ⟨rsRest, ?_, ?_⟩
        · simp only [embedNode, hlab, hlm, Bool.not_false, ↓reduceIte, bind, Except.bind, pure, Except.pure]
          simp only [pure, Except.pure] at hrsRest
          rw [hrsRest]; rfl
        · simp [hlm, hrelRest]
      | true =>
        refine ⟨embedNode k n :: rsRest, ?_, ?_⟩
        · simp only [embedNode, hlab, hlm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (propsMatch (embedProps n.props) .null >>= fun b =>
            List.filterM (fun n => if (!labelsMatch ls1 n.labels) = true then pure false else propsMatch n.props .null)
              (mapIdxFrom embedNode (k + 1) rest) >>= fun ys =>
            Except.ok (if b = true then embedNode k n :: ys else ys)) = Except.ok (embedNode k n :: rsRest)
          rw [hrsRest]; rfl
        · simp only [List.filter_cons, hlm, ↓reduceIte]
          exact .cons hn0 hrelRest
  obtain ⟨scanNodes, hscanNodes, hscanIdx⟩ := hscan_aux 0 G.nodes (fun j n h => by simpa using h)
  have hmatchA : matchNode E [] (.mk (some a) ls1 none) =
      .ok (scanNodes.map fun nr => ([(a, .node nr.id)], nr.id)) := by
    unfold matchNode
    simp only [evalOpt, Option.getD_none, Option.bind, List.lookup_nil, hG, embedGraph, Row.bindV,
      List.filter_nil, List.nil_append, bind, Except.bind, pure, Except.pure]
    simp only [pure, Except.pure] at hscanNodes
    erw [hscanNodes]
  -- Now run `matchHop_row` on each matched `a` node.
  have hflat : ∀ {xs : List NodeRec} {ys : List (GNode CypherScalar)},
      Forall2 (fun nr gn => G.nodes[nr.id]? = some gn) xs ys →
      ∃ out : List (List (Cypher.Row × List Nat × Nat × List (Nat × Nat))),
        (xs.map fun nr => ([(a, Value.node nr.id)], nr.id)).mapM
          (fun (p : Cypher.Row × Nat) => do
            let cs ← matchChain E p.1 [] p.2 [(.mk rv rtypes none dir none, .mk (some b) ls2 none)]
            return cs.map fun (c : Cypher.Row × List Nat × List (Nat × Nat)) => (c.1, c.2.1, p.2, c.2.2)) = .ok out ∧
        Forall2 (RowRel G) (out.flatten.map (·.1))
          (ys.flatMap fun n => expandRow G (hopExpandSpec a b ls2 rv rtypes dir) (setB emptyRow a (.node n))) := by
    intro xs ys hrel
    induction hrel with
    | nil => exact ⟨[], rfl, .nil⟩
    | @cons nr gn xs' ys' hni hrest ih =>
      obtain ⟨cs, hcs, hcsRel⟩ := matchHop_row G hu E hG a b hba rv hrv ls2 rtypes dir hdir hni
      obtain ⟨outRest, houtRest, hrelRest⟩ := ih
      refine ⟨(cs.map fun c => (c.1, c.2.1, nr.id, c.2.2)) :: outRest, ?_, ?_⟩
      · rw [List.map_cons, List.mapM_cons]
        simp only [bind, Except.bind, pure, Except.pure] at houtRest ⊢
        rw [hcs, houtRest]
      · simp only [List.flatten_cons, List.map_append, List.flatMap_cons]
        apply Forall2.append _ hrelRest
        have hm := hcsRel.map (f := fun (x : Cypher.Row × List Nat × List (Nat × Nat)) => x.1)
          (g := id) (R' := RowRel G) (fun _ _ h => h)
        simpa [List.map_map, Function.comp_def] using hm
  obtain ⟨out, hout, hrelOut⟩ := hflat hscanIdx
  -- First compute `matchParts E [] [] [part]` directly.
  have hmp_eq : ∀ (zs : List (Cypher.Row × List Nat × Nat × List (Nat × Nat))),
      zs.mapM (fun z => matchParts E z.1 z.2.1 []) = .ok (zs.map fun z => [(z.1, z.2.1)]) := by
    intro zs; induction zs with
    | nil => rfl
    | cons z rest ih =>
      rw [List.mapM_cons, ih]
      rfl
  have hmatchParts : matchParts E [] []
      [.mk none (.mk (.mk (some a) ls1 none) [(.mk rv rtypes none dir none, .mk (some b) ls2 none)])] =
      .ok (out.flatten.map fun z => [(z.1, z.2.1)]).flatten := by
    unfold matchParts matchElem
    simp only [bind, Except.bind, pure, Except.pure]
    rw [hmatchA]
    dsimp only
    simp only [bind, Except.bind, pure, Except.pure] at hout
    rw [hout]
    dsimp only
    rw [hmp_eq]
  -- Unpack `evalClause` on the single-element pattern.
  obtain ⟨kept, hkept, rfl⟩ := evalClause_match_one E _ pred hmatchParts ht1
  -- Relate `filterM` over `ms` (followed by `.map Prod.fst`) to `filterM` over `ms.map Prod.fst`.
  have hfilt_fst : ∀ {α β : Type} (p : α → Result Bool) (xs : List (α × β)) {ys : List (α × β)},
      xs.filterM (fun (row, _) => p row) = .ok ys →
      (xs.map Prod.fst).filterM p = .ok (ys.map Prod.fst) := by
    intro α β p xs
    induction xs with
    | nil => intro ys h; cases h; rfl
    | cons x rest ih =>
      intro ys h
      rw [filterM_cons] at h
      simp only [bind_ok, pure_ok] at h
      obtain ⟨b, hb, ys', hys', hEq⟩ := h
      cases hEq
      rw [List.map_cons, filterM_cons]
      simp only [hb, ih hys', bind, Except.bind, pure, Except.pure]
      cases b <;> rfl
  have hkept' := hfilt_fst (fun row => match pred with
      | none => pure true
      | some p => do pure ((← Value.truth (← evalE E none row p)) == some true))
    (out.flatten.map fun z => [(z.1, z.2.1)]).flatten hkept
  have hflat_fst : ∀ (zs : List (Cypher.Row × List Nat × Nat × List (Nat × Nat))),
      ((zs.map fun z => [(z.1, z.2.1)]).flatten.map Prod.fst) = zs.map (·.1) := by
    intro zs; induction zs with
    | nil => rfl
    | cons z rest ih => simp [ih]
  rw [hflat_fst] at hkept'
  exact ⟨out.flatten.map (·.1), hrelOut, hkept'⟩

/-- **Elaboration correctness for `MATCH (a:L1)-[r:R]->(b:L2) [WHERE p] RETURN items [SKIP s] [LIMIT l]`:**
Exact row-for-row `OutRowRel G` correspondence between `Cypher.run` on `embedGraph G` and
`CypherLean.run G plan` for any `PGraph` with unique node keys (`G.UniqueNodeKeys`). -/
theorem elaboration_correct_match_hop_where_return
    (G : PGraph CypherScalar) (hu : G.UniqueNodeKeys)
    (params : List (String × Value)) (procs : Procs)
    (a b : String) (hba : b ≠ a) (rv : Option String) (hrv : rv ≠ some a ∧ rv ≠ some b)
    (ls1 ls2 rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (pred : Option Cypher.Expr) (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred : ∀ p, pred = some p → ∀ r gr, RowRel G r gr → CoreExpr G ⟨embedGraph G, params, procs⟩ r gr p)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel G r gr → CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr)
    {plan : GraphIR.Plan}
    (helab : elaborate (hopQuery a b ls1 ls2 rv rtypes dir pred items skip limit) = .ok plan)
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph G, params, procs⟩
      (hopQuery a b ls1 ls2 rv rtypes dir pred items skip limit) = .ok rows) :
    ∃ grows, CypherLean.run G plan = some grows ∧ Forall2 (OutRowRel G) rows grows := by
  obtain ⟨n2, gitems, sk, lim, hn2, hgitems, hsk, hlim, rfl⟩ :=
    elaborate_hop_eq a b ls1 ls2 rv rtypes dir pred items skip limit hba hnoAgg helab
  unfold Cypher.run hopQuery at hrun
  change ((evalClause ⟨embedGraph G, params, procs⟩ [[]]
      (.match false [.mk none (.mk (.mk (some a) ls1 none) [(.mk rv rtypes none dir none, .mk (some b) ls2 none)])] pred) >>=
    fun t1 => evalClause ⟨embedGraph G, params, procs⟩ t1 (.return (.mk false false items [] skip limit)) >>=
    fun t2 => Except.ok t2) >>= fun r0 => Except.ok r0) = .ok rows at hrun
  simp only [bind_ok, Except.ok.injEq] at hrun
  obtain ⟨r0, ⟨t1, ht1, t2, hret, hr0⟩, hr1⟩ := hrun
  subst hr0; subst hr1
  obtain ⟨hopRows, hhopRel, ht1_filt⟩ :=
    evalClause_match_hop G hu ⟨embedGraph G, params, procs⟩ rfl a b hba rv hrv ls1 ls2 rtypes dir hdir pred ht1
  have hsupp : expandSupported (hopExpandSpec a b ls2 rv rtypes dir) = true := by
    rcases hdir with rfl | rfl <;> rfl
  have hsingle : singleHop (hopExpandSpec a b ls2 rv rtypes dir) = true := rfl
  have hhopEval : eval G (.graphExpand (hopExpandSpec a b ls2 rv rtypes dir)
      (.graphNodeScan "default" a (elabLabels ls1))) emptyRow =
      some ((G.nodes.filter fun n => nodeLabelMatch (elabLabels ls1) n).flatMap
        fun n => expandRow G (hopExpandSpec a b ls2 rv rtypes dir) (setB emptyRow a (.node n))) := by
    simp [eval, hsupp, hsingle, List.flatMap_map]
  have hmatchEval : ∃ grs1, eval G n2 emptyRow = some grs1 ∧ Forall2 (RowRel G) t1 grs1 := by
    cases pred with
    | none =>
      simp only [Except.ok.injEq] at hn2; subst hn2
      have ht1_eq : t1 = hopRows := by
        have : ∀ l : List Cypher.Row, l.filterM (fun _ => (pure true : Result Bool)) = .ok l := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ih => rw [filterM_cons, ih]; rfl
        rw [this] at ht1_filt; cases ht1_filt; rfl
      subst ht1_eq
      exact ⟨_, hhopEval, hhopRel⟩
    | some p =>
      simp only [bind_ok, Except.ok.injEq] at hn2
      obtain ⟨gp, hgp, hn2'⟩ := hn2; subst hn2'
      obtain ⟨f, hf⟩ := elabExpr_denote_isSome hgp
      refine ⟨_, ?_, filter_rowRel hgp hhopRel (fun r gr hr _ => hcorePred p rfl r gr hr) ht1_filt hf⟩
      simp [eval, hsupp, hsingle, hf, List.flatMap_map]
  obtain ⟨grs1, hgrs1, hrel1⟩ := hmatchEval
  obtain ⟨fs, hfs⟩ := projItems_denote items hgitems
  have hnamesEq := projItems_aliases items hgitems
  have hgnd : (gitems.map (·.alias)).Nodup := hnamesEq ▸ hnd
  change (evalProjection ⟨embedGraph G, params, procs⟩ t1 (.mk false false items [] skip limit) >>=
    fun ps => pure (ps.map Prod.fst)) = .ok t2 at hret
  simp only [bind_ok, pure_ok] at hret
  obtain ⟨ps, hps, rfl⟩ := hret
  rw [evalProjection_plain _ _ _ _ _ hnoAgg] at hps
  simp only [bind_ok, pure_ok, applyWindow] at hps
  obtain ⟨projected, hproj, skv, hskv, limv, hlimv, rfl⟩ := hps
  have hsk_eq := elabConstNat_skip ⟨embedGraph G, params, procs⟩ skip sk skv hsk hskv
  have hlim_eq := elabConstNat_limit ⟨embedGraph G, params, procs⟩ limit lim limv hlim hlimv
  have hprojRel : Forall2 (fun p gr => OutRowRel G p.1 (gitems.map fun it => (it.alias, gr it.alias)))
      projected (grs1.map (projectRow fs)) := by
    clear ht1 ht1_filt hgrs1 hskv hlimv hsk_eq hlim_eq
    induction hrel1 generalizing projected with
    | nil =>
      simp only [List.mapM_nil, pure_ok] at hproj; subst hproj; exact .nil
    | @cons r gr rs' grs' hr htail ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hproj
      obtain ⟨p0, ⟨out0, hout0, rfl⟩, prest, hprest, rfl⟩ := hproj
      refine .cons ?_ (ih prest hprest)
      exact evalItems_rowRel hr items gitems fs out0 hgitems hfs
        (fun it hit => hcoreItems it hit r gr hr) hout0 hgnd
  have hwinRel : Forall2 (OutRowRel G)
      (((match limv with | some n => (projected.drop skv).take n | none => projected.drop skv).map
          fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => (p.1, p.2.1)).map Prod.fst)
      ((match lim with | some n => ((grs1.map (projectRow fs)).drop (sk.getD 0)).take n | none => (grs1.map (projectRow fs)).drop (sk.getD 0)).map
        fun (x : BRow CypherScalar) => (gitems.map ProjectionItem.alias).map fun f => (f, x f)) := by
    rw [hsk_eq, hlim_eq]
    have hdrop := Forall2.drop skv hprojRel
    have htake : Forall2 (fun p gr => OutRowRel G p.1 (gitems.map fun it => (it.alias, gr it.alias)))
        (match limv with | some n => (projected.drop skv).take n | none => projected.drop skv)
        (match limv with | some n => ((grs1.map (projectRow fs)).drop skv).take n | none => (grs1.map (projectRow fs)).drop skv) := by
      cases limv with
      | none => exact hdrop
      | some n => exact Forall2.take n hdrop
    rw [List.map_map]
    exact htake.map (f := fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => p.1)
      (g := fun (x : BRow CypherScalar) => (gitems.map ProjectionItem.alias).map fun f => (f, x f))
      (fun p gr h => by simpa [List.map_map, Function.comp_def] using h)
  cases sk with
  | none =>
    cases lim with
    | none =>
      simp only [Option.getD_none, List.drop_zero] at hwinRel
      refine ⟨_, ?_, hwinRel⟩
      simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs, hgrs1]
    | some l =>
      refine ⟨_, ?_, hwinRel⟩
      simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs, hgrs1]
  | some s =>
    refine ⟨_, ?_, hwinRel⟩
    simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs, hgrs1]; rfl

/-- A successful history-tracking hop appends a previously unused edge.
The target binding must be distinct from the hidden history binding. -/
theorem expandRow_records_fresh_edge {G : PGraph α} [DecidableEq α] {s : ExpandSpec}
    {r r' : BRow α} {history : String} (hhistory : s.history = some history)
    (htarget : s.target ≠ history) (hrow : r' ∈ expandRow G s r) :
    ∃ e ∈ G.edges, e ∉ historyOf r s.history ∧
      historyOf r' s.history = historyOf r s.history ++ [e] := by
  unfold expandRow at hrow
  split at hrow <;> try contradiction
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp hrow
  dsimp only at hm
  split at hm
  next hcond =>
    have hnew : e ∉ historyOf r s.history := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hcond
      exact hcond.2
    refine ⟨e, he, hnew, ?_⟩
    simp only [hhistory] at hm ⊢
    by_cases hmode : s.targetMode = .existing
    · rw [if_pos hmode] at hm
      split at hm <;> try contradiction
      split at hm <;> try contradiction
      simp only [List.mem_singleton] at hm
      subst r'
      simp [historyOf, setB]
    · rw [if_neg hmode] at hm
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
      have hne : history ≠ s.target := Ne.symm htarget
      simp [historyOf, setB, hne]
  · contradiction

/-- A sequence of hops sharing a hidden history binding maintains trail
uniqueness on every output row. -/
theorem expandRow_chain_history_nodup {G : PGraph α} [DecidableEq α]
    (history : String) (steps : List ExpandSpec)
    (hs : ∀ s ∈ steps, s.history = some history ∧ s.target ≠ history)
    (rows : List (BRow α)) (hrows : ∀ r ∈ rows, (historyOf r (some history)).Nodup)
    {r : BRow α}
    (hr : r ∈ steps.foldl (fun rs s => rs.flatMap (expandRow G s)) rows) :
    (historyOf r (some history)).Nodup := by
  induction steps generalizing rows with
  | nil => exact hrows r hr
  | cons s tail ih =>
    apply ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)) _ _ hr
    intro next hn
    obtain ⟨prev, hp, hstep⟩ := List.mem_flatMap.mp hn
    obtain ⟨hhistory, htarget⟩ := hs s (List.mem_cons_self ..)
    obtain ⟨e, _, hfresh, hnew⟩ := expandRow_records_fresh_edge hhistory htarget hstep
    rw [hhistory] at hfresh hnew
    rw [hnew, List.Nodup, List.pairwise_append]
    refine ⟨hrows prev hp, by simp, ?_⟩
    intro a ha b hb heq
    obtain rfl := List.mem_singleton.mp hb
    exact hfresh (heq ▸ ha)

/-- When every edge is already in the relationship history, no hop is possible. -/
theorem expandRow_no_unused_edge {G : PGraph α} [DecidableEq α] {s : ExpandSpec}
    {r : BRow α} (h : ∀ e ∈ G.edges, e ∈ historyOf r s.history) :
    expandRow G s r = [] := by
  unfold expandRow
  split
  · rw [List.flatMap_eq_nil_iff]
    intro e he
    simp [h e he]
  · rfl

/-- A pair of directed hops tracking the same history cannot use the sole
relationship of a graph twice, even when the second hop reverses direction. -/
theorem expandRow_two_hops_one_edge {G : PGraph α} [DecidableEq α] {e : GEdge α}
    (hedges : G.edges = [e]) (s t : ExpandSpec) (r : BRow α) (history : String)
    (hs : s.history = some history) (ht : t.history = some history)
    (hne : s.target ≠ history) :
    (expandRow G s r).flatMap (expandRow G t) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro next hnext
  obtain ⟨edge, he, _, hh⟩ := expandRow_records_fresh_edge hs hne hnext
  simp only [hedges, List.mem_singleton] at he
  subst edge
  apply expandRow_no_unused_edge
  intro edge he
  simp only [hedges, List.mem_singleton] at he
  subst edge
  rw [ht, ← hs, hh]
  simp

end CypherLean.Elaborate
