import CypherLean.Proof.Plan
import CypherLean.Proof.Expand

/-!
# One-hop witnesses and multiplicities

`MATCH (a:A)-[:T]->(b:B) RETURN b.p` (or its incoming form) returns one row
per *witness*: a source node, a matching relationship and a target node. Rows
are not collapsed. Two parallel relationships between the same nodes give two
witnesses, so the target's value appears twice.

`hop_run` states this for the Graph IR semantics over any property graph.
`hop_sql_count` moves the count to every SQL query the lowerer emits for the
plan, using `lowerPlan_correct`. `hop_sql_parallel` is the parallel-edge
consequence over a mapped database: two edge-table rows with different ids
between the same endpoint rows give at least two copies of the value in the
SQL result.
-/

namespace CypherLean

open GraphIR Sql

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

def hopSpec (graph a b : String) (dir : Direction) (relTypes targetLabels : LabelExpr) : ExpandSpec :=
  { graph, source := a, target := b, targetMode := .bindNew, targetLabels, relBinding := none,
    relTypes, dir, length := ⟨1, some 1⟩, history := none, path := none, pathMode := .none,
    matchMode := .none, pathMaterialization := .none, pathUpdate := .none }

/-- `MATCH (a:la)-[:rt]->(b:lb) RETURN b.property AS alias` (`<-` for `.inbound`). -/
def hopPlan (policy : Policy) (graph a b : String) (dir : Direction) (la rt lb : LabelExpr)
    (property alias : String) : Plan :=
  let scan := Node.graphNodeScan graph a la
  let hop := Node.graphExpand (hopSpec graph a b dir rt lb) scan
  let project := Node.graphProject .replaceScope [⟨alias, .property b property .nullOnMissing⟩]
    .propagateError hop
  ⟨policy, .graphReturn [alias] .rowSet project⟩

/-- The relationships leaving `n` that a hop may take. -/
def hopEdges (G : PGraph α) (dir : Direction) (rt : LabelExpr) (n : GNode α) : List (GEdge α) :=
  G.edges.filter fun e => labelMatch rt e.type && (ends dir e).1.1 == n.label && keyEq n.key (ends dir e).1.2

/-- The nodes at the far end of `e`. -/
def hopTargets (G : PGraph α) (dir : Direction) (lb : LabelExpr) (e : GEdge α) : List (GNode α) :=
  G.nodes.filter fun t => t.label == (ends dir e).2.1 && nodeLabelMatch lb t && keyEq (ends dir e).2.2 t.key

/-- Source, relationship and target, in the order the hop visits them. -/
def hopWitnesses (G : PGraph α) (dir : Direction) (la rt lb : LabelExpr) :
    List (GNode α × GEdge α × GNode α) :=
  (G.nodes.filter fun n => nodeLabelMatch la n).flatMap fun n =>
    (hopEdges G dir rt n).flatMap fun e => (hopTargets G dir lb e).map fun t => (n, e, t)

/-- The returned value of a witness. -/
def hopValue (property : String) (w : GNode α × GEdge α × GNode α) : GVal α :=
  readProp (.node w.2.2) property

theorem flatMap_congr' {l : List β} {f g : β → List γ} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem setB_same (r : BRow α) (b : String) (v : GVal α) : setB r b v b = v := by simp [setB]

/-- The hop over the rows of a scan, before projection. -/
theorem hop_rows (G : PGraph α) (graph a b : String) (dir : Direction) (la rt lb : LabelExpr) :
    ((G.nodes.filter fun n => nodeLabelMatch la n).map fun n => setB emptyRow a (.node n)).flatMap
        (expandRow G (hopSpec graph a b dir rt lb)) =
      (hopWitnesses G dir la rt lb).map fun w => setB (setB emptyRow a (.node w.1)) b (.node w.2.2) := by
  simp only [List.flatMap_map, hopWitnesses, List.map_flatMap]
  apply flatMap_congr'
  intro n _
  rw [expandRow_node (n := n) (by simp [hopSpec, setB_same])]
  rw [flatMap_filter_nil (p := fun e => labelMatch rt e.type && (ends dir e).1.1 == n.label &&
      keyEq n.key (ends dir e).1.2)]
  · simp only [hopEdges, List.map_map]
    apply flatMap_congr'
    intro e he
    have hc := (List.mem_filter.mp he).2
    simp only [Bool.and_eq_true] at hc
    simp [hopStep, hopSpec, historyOf, hc, hopTargets, Function.comp_def]
  · intro e _ hf
    simp only [hopStep, hopSpec, historyOf]
    simp_all

theorem hop_run (G : PGraph α) {policy : Policy} (hp : policySupported policy) {graph a b : String}
    {dir : Direction} (hd : dir = .out ∨ dir = .inbound) (la rt lb : LabelExpr) (property alias : String) :
    run G (hopPlan policy graph a b dir la rt lb property alias) =
      some ((hopWitnesses G dir la rt lb).map fun w => [(alias, hopValue property w)]) := by
  have hsup : expandSupported (hopSpec graph a b dir rt lb) = true := by
    rcases hd with rfl | rfl <;> rfl
  have hsingle : singleHop (hopSpec graph a b dir rt lb) = true := rfl
  simp only [run, hp, if_true, hopPlan, runQuery, runReturn, eval, hsup, hsingle, if_true,
    Option.map_some', denote, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.some_bind,
    Option.pure_def, Option.map_some']
  simp only [and_self, ↓reduceIte, Option.some_bind, Option.map_some', Option.some.injEq]
  rw [hop_rows]
  simp [List.map_map, Function.comp_def, projectRow, hopValue, setB_same]

/-! ## Multiplicity -/

theorem hop_count (G : PGraph α) {policy : Policy} (hp : policySupported policy) {graph a b : String}
    {dir : Direction} (hd : dir = .out ∨ dir = .inbound) (la rt lb : LabelExpr) (property alias : String)
    (v : GVal α) :
    ∃ rows, run G (hopPlan policy graph a b dir la rt lb property alias) = some rows ∧
      rows.count [(alias, v)] = (hopWitnesses G dir la rt lb).countP fun w => hopValue property w == v := by
  refine ⟨_, hop_run G hp hd la rt lb property alias, ?_⟩
  rw [List.count_eq_countP, List.countP_map]
  congr 1; funext w
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp_def]

/-- Every returned row comes from a source node, a relationship leaving it,
and the node at its far end. -/
theorem mem_hopWitnesses {G : PGraph α} {dir : Direction} {la rt lb : LabelExpr} {n t : GNode α}
    {e : GEdge α} :
    (n, e, t) ∈ hopWitnesses G dir la rt lb ↔
      (n ∈ G.nodes ∧ nodeLabelMatch la n) ∧
      (e ∈ G.edges ∧ labelMatch rt e.type ∧ (ends dir e).1.1 = n.label ∧ keyEq n.key (ends dir e).1.2) ∧
      (t ∈ G.nodes ∧ t.label = (ends dir e).2.1 ∧ nodeLabelMatch lb t ∧ keyEq (ends dir e).2.2 t.key) := by
  simp only [hopWitnesses, hopEdges, hopTargets, List.mem_flatMap, List.mem_map, List.mem_filter,
    Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨n', hn, e', he, t', ht, rfl, rfl, rfl⟩
    exact ⟨hn, ⟨he.1, he.2.1.1, he.2.1.2, he.2.2⟩, ⟨ht.1, ht.2.1.1, ht.2.1.2, ht.2.2⟩⟩
  · rintro ⟨hn, he, ht⟩
    exact ⟨n, hn, e, ⟨he.1, ⟨he.2.1, he.2.2.1⟩, he.2.2.2⟩, t, ⟨ht.1, ⟨ht.2.1, ht.2.2.1⟩, ht.2.2.2⟩,
      rfl, rfl, rfl⟩

theorem hop_mem (G : PGraph α) {policy : Policy} (hp : policySupported policy) {graph a b : String}
    {dir : Direction} (hd : dir = .out ∨ dir = .inbound) (la rt lb : LabelExpr) (property alias : String)
    (rows : List (List (String × GVal α)))
    (hr : run G (hopPlan policy graph a b dir la rt lb property alias) = some rows) (out : List (String × GVal α)) :
    out ∈ rows ↔ ∃ n e t, (n, e, t) ∈ hopWitnesses G dir la rt lb ∧ out = [(alias, readProp (.node t) property)] := by
  rw [hop_run G hp hd] at hr
  cases hr
  simp only [List.mem_map, Prod.exists, hopValue]
  constructor
  · rintro ⟨n, e, t, hw, rfl⟩; exact ⟨n, e, t, hw, rfl⟩
  · rintro ⟨n, e, t, hw, rfl⟩; exact ⟨n, e, t, hw, rfl⟩

/-- A list with two different members satisfying `p` has at least two. -/
theorem two_le_countP {l : List β} {p : β → Bool} {x y : β} (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y)
    (px : p x) (py : p y) : 2 ≤ l.countP p := by
  rw [List.countP_eq_length_filter]
  have hx' : x ∈ l.filter p := List.mem_filter.mpr ⟨hx, px⟩
  have hy' : y ∈ l.filter p := List.mem_filter.mpr ⟨hy, py⟩
  match h : l.filter p with
  | [] => simp [h] at hx'
  | [z] => simp [h] at hx' hy'; exact absurd (hx'.trans hy'.symm) hxy
  | _ :: _ :: _ => simp

/-- Parallel relationships: two different relationships from `n` to `t`
put `t`'s value in the result at least twice. -/
theorem hop_parallel (G : PGraph α) {policy : Policy} (hp : policySupported policy) {graph a b : String}
    {dir : Direction} (hd : dir = .out ∨ dir = .inbound) (la rt lb : LabelExpr) (property alias : String)
    {n t : GNode α} {e₁ e₂ : GEdge α} (hne : e₁ ≠ e₂)
    (h₁ : (n, e₁, t) ∈ hopWitnesses G dir la rt lb) (h₂ : (n, e₂, t) ∈ hopWitnesses G dir la rt lb) :
    ∃ rows, run G (hopPlan policy graph a b dir la rt lb property alias) = some rows ∧
      2 ≤ rows.count [(alias, readProp (.node t) property)] := by
  obtain ⟨rows, hr, hc⟩ := hop_count G hp hd la rt lb property alias (readProp (.node t) property)
  refine ⟨rows, hr, ?_⟩
  rw [hc]
  exact two_le_countP h₁ h₂ (by simp [hne]) (by simp [hopValue]) (by simp [hopValue])

/-! ## Transfer to SQL -/

theorem outS_injective : ∀ {x y : OutRow α}, outS x = outS y → x = y := by
  intro x y h
  induction x generalizing y with
  | nil => cases y <;> simp_all [outS]
  | cons c cs ih =>
    cases y with
    | nil => simp [outS] at h
    | cons d ds =>
      simp only [outS, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have h4 := ih h3
      have h5 := ofCell_inj _ _ h2
      cases c; cases d
      simp_all

/-- Every SQL query the lowerer emits for the hop returns each cell value
exactly as often as there are witnesses with that value. -/
theorem hop_sql_count {m : Mapping} {db : Tables α} (hv : ValidDb m db) {policy : Policy} {graph a b : String}
    {dir : Direction} (hd : dir = .out ∨ dir = .inbound) {la rt lb : LabelExpr} {property alias : String}
    {q : Sql.Query} (hq : lowerPlan m (hopPlan policy graph a b dir la rt lb property alias) = .ok q)
    (c : Option α) :
    (evalQuery db q).count [(alias, c)] =
      (hopWitnesses (graphOf m db) dir la rt lb).countP fun w => hopValue property w == ofCell c := by
  have hp : policySupported policy := (lowerPlan_parts hq).1
  have hc := lowerPlan_correct hv _ q hq
  rw [hop_run _ hp hd] at hc
  have hc := (Option.some.inj hc)
  have key : (evalQuery db q).count [(alias, c)] = ((evalQuery db q).map outS).count (outS [(alias, c)]) := by
    rw [List.count_eq_countP, List.count_eq_countP, List.countP_map]
    congr 1; funext o
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, beq_iff_eq]
    exact ⟨fun h => h ▸ rfl, outS_injective⟩
  rw [key, ← hc, List.count_eq_countP, List.countP_map]
  congr 1; funext w
  apply Bool.eq_iff_iff.mpr
  simp [outS, Function.comp_def]

/-- Two rows of one edge table with different ids, joining the same source
and target rows, put the target's value in the SQL result at least twice. -/
theorem hop_sql_parallel {m : Mapping} {db : Tables α} (hv : ValidDb m db) {policy : Policy}
    {graph a b : String} {dir : Direction} (hd : dir = .out ∨ dir = .inbound) {la rt lb : LabelExpr}
    {property alias : String} {q : Sql.Query}
    (hq : lowerPlan m (hopPlan policy graph a b dir la rt lb property alias) = .ok q)
    {n t : GNode α} {e₁ e₂ : GEdge α} (hne : e₁ ≠ e₂)
    (h₁ : (n, e₁, t) ∈ hopWitnesses (graphOf m db) dir la rt lb)
    (h₂ : (n, e₂, t) ∈ hopWitnesses (graphOf m db) dir la rt lb) :
    2 ≤ (evalQuery db q).count [(alias, lookupProp t.props property)] := by
  rw [hop_sql_count hv hd hq]
  exact two_le_countP h₁ h₂ (by simp [hne]) (by simp [hopValue, readProp]) (by simp [hopValue, readProp])

/-! ## The lowerer accepts the hop

Under unique mappings for the labels and the relationship type, the lowerer
emits a three-table join: source table, edge table, target table, with key
equalities in `WHERE`. Nothing deduplicates rows. -/

def hopQuery (snm tnm : NodeMapping) (em : EdgeMapping) (dir : Direction) (column alias : String) :
    Sql.Query :=
  .mk false [(.col 0 2 column, alias)]
    [.item (.table snm.table), .item (.table em.table), .item (.table tnm.table)]
    (eqExprs (nodeKey 0 0 snm "") (cols 0 1 "" (nearFarKeys dir em).1) ++
      eqExprs (cols 0 1 "" (nearFarKeys dir em).2) (nodeKey 0 2 tnm ""))
    none [] 0 none

theorem hop_lowerQuery {m : Mapping} {snm tnm : NodeMapping} {em : EdgeMapping} {graph a b : String}
    {dir : Direction} (hd : dir = .out ∨ dir = .inbound) {la rt lb : LabelExpr} {property column alias : String}
    (policy : Policy)
    (hs : m.nodes.filter (fun nm => nm.canMatch la) = [snm])
    (hsrcSubtype : snm.subtypes = none) (htgtSubtype : tnm.subtypes = none)
    (hlab : (m.nodes.map (·.label)).Nodup)
    (hr : (relList m).filter (fun r => labelMatch rt r.type && (nearFarLabels dir r).1 == snm.label &&
      m.nodes.any (fun nm => nm.label == (nearFarLabels dir r).2 && nm.canMatch lb)) = [.table em])
    (ht : m.nodes.filter (fun nm => nm.label == (nearFarLabels dir (.table em)).2) = [tnm])
    (hk₁ : snm.key ≠ [] ∧ snm.key.length = (nearFarKeys dir em).1.length)
    (hk₂ : (nearFarKeys dir em).2 ≠ [] ∧ (nearFarKeys dir em).2.length = tnm.key.length)
    (hep : (em.properties.map (·.1)).Nodup)
    (hp : tnm.properties.filter (·.1 == property) = [(property, column)]) :
    lowerQuery m (hopPlan policy graph a b dir la rt lb property alias).root =
      .ok ([alias], hopQuery snm tnm em dir column alias) := by
  have hre : (relList m).filter (okRel m (hopSpec graph a b dir rt lb) snm.label) = [.table em] := hr
  simp only [hopSpec] at hre
  rcases hd with rfl | rfl <;>
  · simp only [nearFarKeys] at hk₁ hk₂
    simp only [nearFarLabels] at hr ht
    simp [Sql.From.width, lowerQuery, lowerReturn, hopPlan, peelSlice, peelSort, peelDistinct, ensure, lower,
      findUnique, hs, labelConds, hsrcSubtype, htgtSubtype, lowerExpand, lowerExpandOne, expandSupported, expandBothSupported, expandBothVarSupported, hopSpec, singleHop, Frag.scoped, width,
      Sql.exprsScoped, Slot.scoped, hlab, ctxLookup, lowerSingleHop, relMapping, hre, historyEdges,
      farNode, ht, checkKeys, hk₁, hk₂, hep, bindHop, distinctFrom, projSlot, lowerExpr, propCol, hp,
      returnItem, Sql.Expr.noAgg, hopQuery, nearFarKeys, nearFarLabels, bind, Except.bind, pure,
      Except.pure]

/-- The hop plan compiles once its query passes the PostgreSQL output check. -/
theorem hop_lowerPlan {m : Mapping} {snm tnm : NodeMapping} {em : EdgeMapping} {graph a b : String}
    {dir : Direction} (hd : dir = .out ∨ dir = .inbound) {la rt lb : LabelExpr} {property column alias : String}
    {policy : Policy} (hpol : policySupported policy)
    (hs : m.nodes.filter (fun nm => nm.canMatch la) = [snm])
    (hsrcSubtype : snm.subtypes = none) (htgtSubtype : tnm.subtypes = none)
    (hlab : (m.nodes.map (·.label)).Nodup)
    (hr : (relList m).filter (fun r => labelMatch rt r.type && (nearFarLabels dir r).1 == snm.label &&
      m.nodes.any (fun nm => nm.label == (nearFarLabels dir r).2 && nm.canMatch lb)) = [.table em])
    (ht : m.nodes.filter (fun nm => nm.label == (nearFarLabels dir (.table em)).2) = [tnm])
    (hk₁ : snm.key ≠ [] ∧ snm.key.length = (nearFarKeys dir em).1.length)
    (hk₂ : (nearFarKeys dir em).2 ≠ [] ∧ (nearFarKeys dir em).2.length = tnm.key.length)
    (hep : (em.properties.map (·.1)).Nodup)
    (hp : tnm.properties.filter (·.1 == property) = [(property, column)])
    (hc : Sql.checkOutput m (hopQuery snm tnm em dir column alias) = .ok ()) :
    lowerPlan m (hopPlan policy graph a b dir la rt lb property alias) =
      .ok (hopQuery snm tnm em dir column alias) := by
  have hq := hop_lowerQuery (graph := graph) (a := a) (b := b) (alias := alias) hd policy hs hsrcSubtype htgtSubtype hlab hr ht hk₁ hk₂ hep hp
  have hpol' : policySupported (hopPlan policy graph a b dir la rt lb property alias).policy := hpol
  simp only [lowerPlan, ensure, hpol', if_true, hq, hc, bind, Except.bind, pure, Except.pure]

end CypherLean
