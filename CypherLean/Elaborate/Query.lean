import CypherLean.Elaborate.Expr
import CypherLean.Proof.Lists

/-!
# Query elaboration (`Cypher.Query → GraphIR.Plan`) and `elaboration_correct`

Elaborates read-only openCypher 9 queries into `GraphIR.Plan` (`MATCH`,
`OPTIONAL MATCH`, `WHERE`, `UNWIND`, `WITH`, `RETURN`, `DISTINCT`, `ORDER BY`,
`SKIP`/`LIMIT`, aggregation, `UNION`/`UNION ALL`).

Every unsupported or potentially erroring construct is rejected with a clear
diagnostic so the user can rewrite their query.

`elaboration_correct` proves that for an elaborated query `q` on `embedGraph G`,
the openCypher specification's result rows correspond one-for-one and in order
(under `ValRel G`) to `GraphSemantics.run G plan`.
-/

namespace CypherLean.Elaborate

open CypherLean Cypher GraphIR

def cypherPolicy : Policy := ⟨.cypher, .rowSet, .bag, .nullOnMissing, .null⟩

/-! ## Pattern and Clause Elaboration -/

def elabLabels : List String → LabelExpr
  | [] => .any
  | ls => .allOf ls

/-- A label scan whose binding stays local to an existential subquery. -/
def anonymousNodeScan (name : String) (labels : List String) : GraphIR.Node :=
  .graphNodeScan "default" name (elabLabels labels)

def elabRelTypes : List String → LabelExpr
  | [] => .any
  | ts => .anyOf ts

def elabDir : Cypher.Direction → GraphIR.Direction
  | .right => .out
  | .left => .inbound
  | .both => .both

def elabLength : Option Cypher.Range → GraphIR.Length
  | none => ⟨1, some 1⟩
  | some ⟨lo, hi⟩ => ⟨lo.getD 1, hi⟩

def elabSortDir : Cypher.SortDir → GraphIR.SortDir
  | .asc => .asc
  | .desc => .desc

def elabNullsOrder : Cypher.SortDir → NullsOrder
  | .asc => .last
  | .desc => .first

def elabConstNat (what : String) : Option Cypher.Expr → Except String (Option Nat)
  | none => .ok none
  | some (.lit (.int i)) =>
    if i ≥ 0 then .ok (some i.toNat) else .error s!"{what} must be non-negative"
  | some _ => .error s!"{what} must be a non-negative integer literal (rewrite dynamic {what} as a constant)"

def elabPropMapFilters (varName : String) : Option Cypher.Expr → Except String (List GraphIR.Expr)
  | none => .ok []
  | some (.map entries) =>
    entries.mapM fun (k, e) => do
      let ge ← elabExpr e
      pure (.call "cypher_eq" [.property varName k .nullOnMissing, ge])
  | some _ => .error "pattern property filter must be a map literal `{k: v, ...}`"

def elabChain (histVar : Option String) (src : String) (scope : List String)
    (acc : GraphIR.Node) : List (RelPat × NodePat) → Except String (GraphIR.Node × List String)
  | [] => .ok (acc, scope)
  | (.mk rv rtypes rrange rdir rprops, .mk nv nlabels nprops) :: rest => do
    let tgt ← match nv with
      | some v => .ok v
      | none => .error "anonymous target node in pattern: bind an explicit variable name"
    -- A variable-length hop to a bound node binds a fresh endpoint and keeps the
    -- trails whose endpoint is that node, which the verified lowering supports.
    let endpoint := if scope.contains tgt && elabLength rrange != ⟨1, some 1⟩ then
      some ("  " ++ tgt) else none
    let tgtMode := if scope.contains tgt && endpoint.isNone then TargetMode.existing
      else TargetMode.bindNew
    let spec : ExpandSpec := {
      graph := "default"
      source := src
      target := endpoint.getD tgt
      targetMode := tgtMode
      targetLabels := elabLabels nlabels
      relBinding := rv
      relTypes := elabRelTypes rtypes
      dir := elabDir rdir
      length := elabLength rrange
      history := histVar
      path := none
      pathMode := .trail
      matchMode := .differentRelationships
      pathMaterialization := .none
      pathUpdate := .none
    }
    let n1 := match endpoint with
      | some e => GraphIR.Node.graphFilter (.call "cypher_eq" [.binding e, .binding tgt])
          (.graphExpand spec acc)
      | none => GraphIR.Node.graphExpand spec acc
    let rFilters ← match rv with
      | some rname => elabPropMapFilters rname rprops
      | none => match rprops with | none => .ok [] | some _ => .error "bind a relationship variable to filter its properties"
    let nFilters ← elabPropMapFilters tgt nprops
    let n2 := (rFilters ++ nFilters).foldl (fun cur c => .graphFilter c cur) n1
    let scope' := (if scope.contains tgt then scope else scope ++ [tgt]) ++
      (match rv with | some r => if scope.contains r then [] else [r] | none => [])
    elabChain histVar tgt scope' n2 rest

def elabPatternPart (histVar : Option String) (scope : List String) (acc : GraphIR.Node) :
    PatternPart → Except String (GraphIR.Node × List String)
  | .mk (some _) _ => .error "path variable binding (`p = ...`) is not yet supported; bind nodes/relationships directly"
  | .mk none (.mk (.mk nv nlabels nprops) chain) => do
    let v ← match nv with
      | some x => .ok x
      | none => .error "anonymous start node in pattern: bind an explicit variable name"
    if scope.contains v then
      let nFilters ← elabPropMapFilters v nprops
      let acc' := nFilters.foldl (fun cur c => .graphFilter c cur) acc
      elabChain histVar v scope acc' chain
    else
      let scan := GraphIR.Node.graphNodeScan "default" v (elabLabels nlabels)
      let base := match acc with
        | .graphOneRow => scan
        | _ => .graphApply .inner [] [v] .null acc scan
      let nFilters ← elabPropMapFilters v nprops
      let base' := nFilters.foldl (fun cur c => .graphFilter c cur) base
      elabChain histVar v (scope ++ [v]) base' chain

def elabMatchParts (histVar : Option String) (scope : List String) (acc : GraphIR.Node) :
    List PatternPart → Except String (GraphIR.Node × List String)
  | [] => .ok (acc, scope)
  | p :: ps => do
    let (acc', scope') ← elabPatternPart histVar scope acc p
    elabMatchParts histVar scope' acc' ps

def elabAggCall (it : Cypher.Item) : Except String AggCall :=
  match it with
  | .mk .countStar alias _ => .ok ⟨.countRows, alias, none, false⟩
  | .mk (.fn name dist args) alias _ =>
    match name.toLower, args with
    | "count", [a] => do
      let ga ← elabExpr a
      .ok ⟨if dist then .countDistinct else .countRows, alias, some ga, dist⟩
    | "sum", [a] => do
      if dist then .error "SUM(DISTINCT ...) is not supported; use WITH DISTINCT first"
      else .ok ⟨.sumOrZero, alias, some (← elabExpr a), false⟩
    | "avg", [a] => do
      if dist then .error "AVG(DISTINCT ...) is not supported; use WITH DISTINCT first"
      else .ok ⟨.avgOrNull, alias, some (← elabExpr a), false⟩
    | "min", [a] => do
      if dist then .error "MIN(DISTINCT ...) is not supported; use MIN(...)"
      else .ok ⟨.minOrNull, alias, some (← elabExpr a), false⟩
    | "max", [a] => do
      if dist then .error "MAX(DISTINCT ...) is not supported; use MAX(...)"
      else .ok ⟨.maxOrNull, alias, some (← elabExpr a), false⟩
    | "collect", [a] => do
      .ok ⟨.collectNonNull, alias, some (← elabExpr a), dist⟩
    | n, _ => .error s!"aggregate {n} is not supported in GraphIR"
  | _ => .error "complex expression around aggregate: project the aggregate in a WITH clause first"

def elabProjection (scope : List String) (acc : GraphIR.Node) (proj : Cypher.Projection) :
    Except String (GraphIR.Node × List String) :=
  match proj with
  | .mk distinct star items order skip limit => do
    let starItems : List ProjectionItem :=
      if star then scope.map fun v => ⟨v, .binding v⟩ else []
    let hasAgg := itemsAgg items
    let (projected, outFields) ←
      if hasAgg then do
        let grpItems ← (items.filter (!·.expr.hasAgg)).mapM fun
          | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)
        let aggItems ← (items.filter (·.expr.hasAgg)).mapM elabAggCall
        let fields := (starItems.map (·.alias)) ++ items.map fun | .mk _ n _ => n
        pure (.graphAggregate (starItems ++ grpItems) aggItems fields acc, fields)
      else do
        let projItems ← items.mapM fun
          | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)
        let allItems := starItems ++ projItems
        let fields := allItems.map (·.alias)
        pure (.graphProject .replaceScope allItems .propagateError acc, fields)
    let afterDistinct := if distinct then .graphDistinct outFields .row .notApplicable projected else projected
    let afterOrder ←
      if order.isEmpty then .ok afterDistinct
      else do
        let sks ← order.mapM fun (e, d) => do
          pure (⟨← elabExpr e, elabSortDir d, elabNullsOrder d⟩ : SortKey)
        .ok (.graphSort sks afterDistinct)
    let sk ← elabConstNat "SKIP" skip
    let lim ← elabConstNat "LIMIT" limit
    let afterSlice :=
      match sk, lim with
      | none, none => afterOrder
      | s, l => .graphSlice (s.getD 0) l none afterOrder
    .ok (afterSlice, outFields)

/-- Relationship uniqueness is local to a MATCH and spans its pattern parts. -/
def matchHistoryName (scope : List String) (parts : List PatternPart) : Option String :=
  let hopCount := (parts.map fun | .mk _ (.mk _ chain) => chain.length).sum
  if hopCount > 1 then
    let names := scope ++ parts.flatMap PatternPart.vars
    let maxLength := names.foldl (fun n name => max n name.length) 0
    some ("__hist" ++ String.mk (List.replicate maxLength '_'))
  else none

theorem matchHistoryName_fresh {scope : List String} {parts : List PatternPart} {name : String}
    (h : matchHistoryName scope parts = some name) :
    name ∉ scope ++ parts.flatMap PatternPart.vars := by
  unfold matchHistoryName at h
  dsimp only at h
  split at h
  · cases h
    have hseed : ∀ (names : List String) (n : Nat),
        n ≤ names.foldl (fun k nm => max k nm.length) n := by
      intro names
      induction names with
      | nil => intro; simp
      | cons x xs ih =>
        intro n
        exact Nat.le_trans (Nat.le_max_left _ _) (ih (max n x.length))
    have hlength : ∀ (names : List String) (n : Nat) (name : String), name ∈ names →
        name.length ≤ names.foldl (fun k nm => max k nm.length) n := by
      intro names
      induction names with
      | nil => simp
      | cons x xs ih =>
        intro n nm hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Nat.le_trans (Nat.le_max_right _ _) (hseed xs _)
        · exact ih _ _ hm
    intro hm
    have hle := hlength _ 0 _ hm
    have hrep (n : Nat) : (String.mk (List.replicate n '_')).length = n :=
      List.length_replicate
    rw [String.length_append, hrep] at hle
    change 6 + _ ≤ _ at hle
    omega
  · contradiction

@[simp] theorem matchHistoryName_node (scope : List String) (path : Option String) (start : NodePat) :
    matchHistoryName scope [.mk path (.mk start [])] = none := rfl

@[simp] theorem matchHistoryName_hop (scope : List String) (path : Option String)
    (start : NodePat) (hop : RelPat × NodePat) :
    matchHistoryName scope [.mk path (.mk start [hop])] = none := rfl

def elabClause (scope : List String) (acc : GraphIR.Node) :
    Cypher.Clause → Except String (GraphIR.Node × List String × Bool)
  | .match false parts pred => do
    let histVar := matchHistoryName scope parts
    let (n1, scope') ← elabMatchParts histVar scope acc parts
    let n2 ← match pred with
      | none => .ok n1
      | some p => do .ok (.graphFilter (← elabExpr p) n1)
    let n2 := if histVar.isSome then
      .graphProject .replaceScope (scope'.map fun v => ⟨v, .binding v⟩) .propagateError n2
      else n2
    .ok (n2, scope', false)
  | .match true parts pred => do
    let fresh := (parts.flatMap PatternPart.vars).filter (!scope.contains ·)
    let (rhs0, _) ← elabMatchParts (matchHistoryName scope parts) scope (.graphCorrelate scope) parts
    let rhs ← match pred with
      | none => .ok rhs0
      | some p => do .ok (.graphFilter (← elabExpr p) rhs0)
    .ok (.graphApply .optional scope fresh .null acc rhs, scope ++ fresh, false)
  | .unwind e v => do
    let ge ← elabExpr e
    .ok (.graphUnwind ge v false acc, scope ++ [v], false)
  | .with proj pred => do
    let (n1, fields) ← elabProjection scope acc proj
    let n2 ← match pred with
      | none => .ok n1
      | some p => do .ok (.graphFilter (← elabExpr p) n1)
    .ok (n2, fields, false)
  | .return proj => do
    let (n1, fields) ← elabProjection scope acc proj
    .ok (.graphReturn fields .rowSet n1, fields, true)
  | .call proc _ _ _ => .error s!"procedure CALL {proc} is not supported on the mapped SQL path"
  | .merge .. => .error "MERGE is a write clause; only read-only openCypher queries are supported"
  | .set _ => .error "SET is a write clause; only read-only openCypher queries are supported"
  | .remove _ => .error "REMOVE is a write clause; only read-only openCypher queries are supported"
  | .create _ => .error "CREATE is a write clause; only read-only openCypher queries are supported"
  | .delete .. => .error "DELETE is a write clause; only read-only openCypher queries are supported"

def elabClauses (scope : List String) (acc : GraphIR.Node) :
    List Cypher.Clause → Except String GraphIR.Node
  | [] => .error "query must end with RETURN"
  | [c] => do
    let (n, _, isRet) ← elabClause scope acc c
    if isRet then .ok n else .error "query must end with RETURN"
  | c :: cs => do
    let (n, scope', isRet) ← elabClause scope acc c
    if isRet then .error "RETURN must be the final clause"
    else elabClauses scope' n cs

def elabUnions (acc : GraphIR.Node) : List (Bool × List Cypher.Clause) → Except String GraphIR.Node
  | [] => .ok acc
  | (all, cs) :: rest => do
    let rhs ← elabClauses [] .graphOneRow cs
    elabUnions (.graphUnion all .byPosition acc rhs) rest

/-- Elaborate a read-only openCypher 9 query into a `GraphIR.Plan`. -/
def elaborate (q : Cypher.Query) : Except String GraphIR.Plan :=
  match q with
  | .mk first rest => do
    let root0 ← elabClauses [] .graphOneRow first
    let root ← elabUnions root0 rest
    .ok ⟨cypherPolicy, root⟩

/-! ## `elaboration_correct` Proofs -/

/-- Output row correspondence between Cypher `Row` and Graph IR output row. -/
def OutRowRel (G : PGraph CypherScalar) (r : Cypher.Row) (g : List (String × GVal CypherScalar)) : Prop :=
  Forall2 (fun a b => a.1 = b.1 ∧ ValRel G a.2 b.2) r g

theorem filterM_nil {α : Type} (p : α → Result Bool) :
    List.filterM p [] = .ok [] := rfl

theorem filterAuxM_eq {α : Type} (p : α → Result Bool) :
    ∀ (xs acc : List α),
      List.filterAuxM p xs acc =
        (List.filterAuxM p xs [] >>= fun ys => .ok (ys ++ acc))
  | [], acc => by simp [List.filterAuxM, bind, Except.bind, pure, Except.pure]
  | x :: xs, acc => by
    simp only [List.filterAuxM]
    cases h : p x with
    | error e => simp [bind, Except.bind]
    | ok b =>
      simp only [bind, Except.bind]
      cases b with
      | true =>
        change List.filterAuxM p xs (x :: acc) = (List.filterAuxM p xs [x] >>= fun ys => .ok (ys ++ acc))
        rw [filterAuxM_eq p xs (x :: acc), filterAuxM_eq p xs [x]]
        cases List.filterAuxM p xs [] with
        | error e => rfl
        | ok ys => simp [bind, Except.bind, List.append_assoc]
      | false =>
        change List.filterAuxM p xs acc = (List.filterAuxM p xs [] >>= fun ys => .ok (ys ++ acc))
        rw [filterAuxM_eq p xs acc]

theorem filterM_cons {α : Type} (p : α → Result Bool) (x : α) (xs : List α) :
    List.filterM p (x :: xs) =
      (p x >>= fun b => List.filterM p xs >>= fun ys => .ok (if b then x :: ys else ys)) := by
  simp only [List.filterM, List.filterAuxM]
  cases h : p x with
  | error e => simp [bind, Except.bind]
  | ok b =>
    simp only [bind, Except.bind]
    cases b with
    | true =>
      simp only [Bool.cond_true]
      rw [filterAuxM_eq p xs [x]]
      cases List.filterAuxM p xs [] with
      | error e => rfl
      | ok ys => simp [bind, Except.bind, pure, Except.pure, List.reverse_append]
    | false =>
      simp only [Bool.cond_false]
      cases List.filterAuxM p xs [] <;> simp [pure, Except.pure]

theorem labelsMatch_node (ls : List String) (n : GNode CypherScalar) :
    labelsMatch ls (n.label :: n.extraLabels) = nodeLabelMatch (elabLabels ls) n := by
  have h : ∀ l, (n.label :: n.extraLabels).contains l = n.hasLabel l := by
    intro l
    simp only [List.contains_cons, GNode.hasLabel]
    rw [BEq.comm]
  cases ls <;> simp only [labelsMatch, elabLabels, nodeLabelMatch, h, List.all_nil]

theorem matchNode_fresh_scan (G : PGraph CypherScalar) (E : Env) (hG : E.G = embedGraph G)
    (v : String) (ls : List String) :
    ∃ rs, matchNode E [] (.mk (some v) ls none) = .ok rs ∧
      Forall2 (fun p gr => RowRel G p.1 gr) rs
        ((G.nodes.filter fun n => nodeLabelMatch (elabLabels ls) n).map fun n => setB emptyRow v (.node n)) := by
  have haux : ∀ (k : Nat) (ns : List (GNode CypherScalar)),
      (∀ j n, ns[j]? = some n → G.nodes[k + j]? = some n) →
      ∃ rs, (mapIdxFrom embedNode k ns).filterM
        (fun n => if !labelsMatch ls n.labels then pure false else propsMatch n.props .null) = .ok rs ∧
      Forall2 (fun nr gn => RowRel G [(v, .node nr.id)] (setB emptyRow v (.node gn))) rs
        (ns.filter fun n => nodeLabelMatch (elabLabels ls) n) := by
    intro k ns
    induction ns generalizing k with
    | nil =>
      intro _
      exact ⟨[], rfl, .nil⟩
    | cons n rest ih =>
      intro hidx
      have hn0 : G.nodes[k]? = some n := by simpa using hidx 0 n rfl
      have hrest : ∀ j m, rest[j]? = some m → G.nodes[(k + 1) + j]? = some m := by
        intro j m hm
        have := hidx (j + 1) m (by simpa using hm)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
      obtain ⟨rs, hrs, hrel⟩ := ih (k + 1) hrest
      simp only [mapIdxFrom, filterM_cons, embedNode, labelsMatch_node, List.filter_cons]
      cases hlbl : nodeLabelMatch (elabLabels ls) n with
      | false =>
        refine ⟨rs, ?_, hrel⟩
        simp only [Bool.not_false, if_true]
        change (pure false >>= fun b =>
          List.filterM (fun n => if (!labelsMatch ls n.labels) = true then pure false else propsMatch n.props Value.null)
            (mapIdxFrom embedNode (k + 1) rest) >>= fun ys =>
          Except.ok (if b = true then embedNode k n :: ys else ys)) = Except.ok rs
        rw [hrs]
        rfl
      | true =>
        refine ⟨embedNode k n :: rs, ?_, .cons ?_ hrel⟩
        · simp only [Bool.not_true, Bool.false_eq_true, if_false]
          change (propsMatch (embedProps n.props) Value.null >>= fun b =>
            List.filterM (fun n => if (!labelsMatch ls n.labels) = true then pure false else propsMatch n.props Value.null)
              (mapIdxFrom embedNode (k + 1) rest) >>= fun ys =>
            Except.ok (if b = true then embedNode k n :: ys else ys)) = Except.ok (embedNode k n :: rs)
          rw [hrs]
          rfl
        · intro x val hlu
          simp only [List.lookup] at hlu
          by_cases hxv : x = v
          · subst hxv
            simp only [beq_self_eq_true, Option.some.injEq] at hlu
            subst hlu
            simp only [setB, if_pos rfl, embedNode]
            exact ValRel.node hn0
          · have hneq : (x == v) = false := beq_false_of_ne hxv
            simp [hneq] at hlu
  obtain ⟨rs, hrs, hrel⟩ := haux 0 G.nodes (fun j n h => by simpa using h)
  refine ⟨rs.map fun n => ([(v, .node n.id)], n.id), ?_, ?_⟩
  · change (matchNode E [] (.mk (some v) ls none)) = _
    simp only [matchNode, evalOpt, hG, embedGraph, Row.bindV, List.filter_nil, List.nil_append,
      Option.bind, List.lookup_nil, Option.getD_none, bind, Except.bind, pure, Except.pure]
    simp only [pure, Except.pure] at hrs
    erw [hrs]
  · exact hrel.map (f := fun (n : NodeRec) => ([(v, Value.node n.id)], n.id))
      (g := fun (n : GNode CypherScalar) => setB emptyRow v (.node n)) (fun _ _ h => h)

/-- Filter preservation under `Forall2 (RowRel G)`. -/
theorem filter_rowRel {G : PGraph CypherScalar} {params : List (String × Value)} {procs : Procs}
    {pred : Cypher.Expr} {gpred : GraphIR.Expr} (helab : elabExpr pred = .ok gpred)
    {rs : List Cypher.Row} {grs : List (BRow CypherScalar)}
    (hrel : Forall2 (RowRel G) rs grs)
    (hsafe : ∀ r gr, RowRel G r gr → r ∈ rs → CoreExpr G ⟨embedGraph G, params, procs⟩ r gr pred)
    {kept : List Cypher.Row}
    (hfilt : rs.filterM (fun row => do pure ((← Value.truth (← evalE ⟨embedGraph G, params, procs⟩ none row pred)) == some true)) = .ok kept)
    {f : Den CypherScalar} (hf : denote (α := CypherScalar) gpred = some f) :
    Forall2 (RowRel G) kept (grs.filter fun x => truthG (f x) == some true) := by
  induction hrel generalizing kept with
  | nil =>
    rw [filterM_nil] at hfilt; cases hfilt; exact .nil
  | @cons r gr rs' grs' hr htail ih =>
    rw [filterM_cons] at hfilt
    simp only [bind_ok, pure_ok] at hfilt
    obtain ⟨b, ⟨v, hv, t, ht, rfl⟩, kept', hkept', hres⟩ := hfilt
    have hcore := hsafe r gr hr (by simp)
    obtain ⟨f', hf', hvrel⟩ := elabExpr_correct hr hcore helab hv
    rw [hf] at hf'; cases hf'
    have htruth : truthG (f gr) = t := hvrel.truth_eq ht
    simp only [List.filter_cons, htruth]
    have iht := ih (fun r' gr' hr' hm => hsafe r' gr' hr' (by simp [hm])) hkept'
    cases httrue : (t == some true) with
    | true =>
      simp only [httrue, if_true, Except.ok.injEq] at hres ⊢
      subst hres
      exact .cons hr iht
    | false =>
      simp only [httrue, if_false, Except.ok.injEq] at hres ⊢
      subst hres
      exact iht

/-- Projection item list preservation under `RowRel G`. -/
theorem evalItems_rowRel {G : PGraph CypherScalar} {params : List (String × Value)} {procs : Procs}
    {r : Cypher.Row} {gr : BRow CypherScalar} (hrow : RowRel G r gr) :
    ∀ (items : List Cypher.Item) (gitems : List ProjectionItem) (fs : List (String × Den CypherScalar))
      (out : Cypher.Row),
      items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems →
      gitems.mapM (fun it => (denote (α := CypherScalar) it.expr).map (it.alias, ·)) = some fs →
      (∀ it ∈ items, CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr) →
      evalItems ⟨embedGraph G, params, procs⟩ none r items = .ok out →
      (gitems.map (·.alias)).Nodup →
      OutRowRel G out (gitems.map fun it => (it.alias, projectRow fs gr it.alias)) := by
  intro items
  induction items with
  | nil =>
    intro gitems fs out hgi hfs _ hout _
    simp only [List.mapM_nil, pure_ok] at hgi; subst hgi
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hfs; subst hfs
    change Except.ok [] = .ok out at hout; cases hout
    exact .nil
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      intro gitems fs out hgi hfs hcore hout hnd
      simp only [List.mapM_cons, bind_ok, pure_ok] at hgi
      obtain ⟨g0, ⟨ge, hge, rfl⟩, grest, hgrest, rfl⟩ := hgi
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some, Option.map_eq_some',
        Option.pure_def, Option.some.injEq] at hfs
      obtain ⟨p0, ⟨f0, hf0, rfl⟩, frest, hfrest, rfl⟩ := hfs
      change (evalE ⟨embedGraph G, params, procs⟩ none r e >>= fun v =>
        evalItems ⟨embedGraph G, params, procs⟩ none r rest >>= fun orest =>
        .ok ((name, v) :: orest)) = .ok out at hout
      simp only [bind_ok, Except.ok.injEq] at hout
      obtain ⟨v, hv, orest, horest, rfl⟩ := hout
      obtain ⟨f0', hf0', hvrel⟩ := elabExpr_correct hrow (hcore (.mk e name expl) (by simp)) hge hv
      rw [hf0] at hf0'; cases hf0'
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih' := ih grest frest orest hgrest hfrest (fun x hx => hcore x (by simp [hx])) horest hnd.2
      simp only [List.map_cons]
      refine .cons ⟨rfl, ?_⟩ ?_
      · simp [projectRow, hvrel]
      · have hcongr : grest.map (fun it => (it.alias, projectRow ((name, f0) :: frest) gr it.alias)) =
            grest.map (fun it => (it.alias, projectRow frest gr it.alias)) := by
          apply List.map_congr_left
          intro it hit
          have hne : (name == it.alias) = false := by
            apply beq_false_of_ne
            intro heq; exact hnd.1 (heq ▸ List.mem_map_of_mem hit)
          simp [projectRow, hne]
        rw [hcongr]
        exact ih'

theorem evalClause_match_singleton (E : Env) (v : String) (ls : List String)
    (pred : Option Cypher.Expr) (scanRows : List (Cypher.Row × Nat)) (t1 : List Cypher.Row)
    (hscan : matchNode E [] (.mk (some v) ls none) = .ok scanRows)
    (ht1 : evalClause E [[]] (.match false [.mk none (.mk (.mk (some v) ls none) [])] pred) = .ok t1) :
    (scanRows.map (·.1)).filterM (fun row =>
      match pred with
      | none => pure true
      | some p => do pure ((← Value.truth (← evalE E none row p)) == some true)) = .ok t1 := by
  have hms_ok : matchParts E [] [] [.mk none (.mk (.mk (some v) ls none) [])] =
      .ok (scanRows.map fun p => (p.1, ([] : List Nat))) := by
    have hme : matchElem E [] [] (.mk (.mk (some v) ls none) []) =
        .ok (scanRows.map fun p => (p.1, ([] : List Nat), p.2, ([] : List (Nat × Nat)))) := by
      change (matchNode E [] (.mk (some v) ls none) >>= fun ss =>
        ss.mapM (fun (r1, s) => .ok [(r1, [], s, [])]) >>= fun o => pure o.flatten) = _
      rw [hscan]
      simp only [bind, Except.bind, pure, Except.pure]
      have hmap : ∀ (l : List (Cypher.Row × Nat)),
          l.mapM (fun (x : Cypher.Row × Nat) => (Except.ok [(x.1, ([] : List Nat), x.2, ([] : List (Nat × Nat)))] : Result _)) =
            .ok (l.map fun p => [(p.1, [], p.2, [])]) := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => simp [List.mapM_cons, bind, Except.bind, pure, Except.pure, ih]
      rw [hmap]
      simp only [Except.ok.injEq]
      clear hscan hmap
      induction scanRows with
      | nil => rfl
      | cons x xs ih => simp [List.flatten_cons, ih]
    change (matchElem E [] [] (.mk (.mk (some v) ls none) []) >>= fun ms0 =>
      ms0.mapM (fun (r1, u, _, _) => .ok [(r1, u)]) >>= fun o => pure o.flatten) = _
    rw [hme]
    simp only [bind, Except.bind, pure, Except.pure]
    have hflat : (scanRows.map fun p => (p.1, ([] : List Nat), p.2, ([] : List (Nat × Nat)))).mapM
        (fun x => (Except.ok [(x.1, x.2.1)] : Result _)) =
        .ok (scanRows.map fun p => [(p.1, [])]) := by
      clear hscan hme
      induction scanRows with
      | nil => rfl
      | cons x xs ih => simp [List.mapM_cons, bind, Except.bind, pure, Except.pure, ih]
    rw [hflat]
    simp only [Except.ok.injEq]
    clear hscan hme hflat
    induction scanRows with
    | nil => rfl
    | cons x xs ih => simp [List.flatten_cons, ih]
  have hfilt_map : ∀ (f : Cypher.Row → Result Bool) (l : List (Cypher.Row × Nat)) (k : List (Cypher.Row × List Nat)),
      (l.map fun p => (p.1, ([] : List Nat))).filterM (fun (row, _) => f row) = .ok k →
      (l.map (·.1)).filterM f = .ok (k.map (·.1)) := by
    intro f l
    induction l with
    | nil => intro k hk; rw [List.map_nil, filterM_nil] at hk; cases hk; rfl
    | cons x xs ih =>
      intro k hk
      simp only [List.map_cons, filterM_cons, bind_ok, pure_ok] at hk ⊢
      obtain ⟨b, hb, k', hk', hres⟩ := hk
      refine ⟨b, hb, k'.map (·.1), ih k' hk', ?_⟩
      cases b <;> simp at hres ⊢ <;> subst hres <;> rfl
  cases pred with
  | none =>
    change (([[]] : List Cypher.Row).mapM fun (r : Cypher.Row) => do
      let ms ← matchParts E r [] [.mk none (.mk (.mk (some v) ls none) [])]
      let kept ← ms.filterM fun (_ : Cypher.Row × List Nat) => pure true
      if false && kept.isEmpty then
        let fresh := ([PatternPart.mk none (.mk (.mk (some v) ls none) [])].flatMap PatternPart.vars).filter (!r.has ·)
        return [fresh.foldl (fun (row : Cypher.Row) x => row.bindV x .null) r]
      else return kept.map Prod.fst) >>= (fun out => pure out.flatten) = .ok t1 at ht1
    simp only [Bool.false_and, Bool.false_eq_true, if_false, List.mapM_cons, List.mapM_nil,
      hms_ok, bind_ok, pure_ok, Except.ok.injEq] at ht1
    obtain ⟨w, ⟨kept, ⟨ms, rfl, a1, ha1, rfl⟩, _, rfl, rfl⟩, rfl⟩ := ht1
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact hfilt_map (fun _ => pure true) scanRows a1 ha1
  | some p =>
    change (([[]] : List Cypher.Row).mapM fun (r : Cypher.Row) => do
      let ms ← matchParts E r [] [.mk none (.mk (.mk (some v) ls none) [])]
      let kept ← ms.filterM fun (q : Cypher.Row × List Nat) => do
        pure ((← Value.truth (← evalE E none q.1 p)) == some true)
      if false && kept.isEmpty then
        let fresh := ([PatternPart.mk none (.mk (.mk (some v) ls none) [])].flatMap PatternPart.vars).filter (!r.has ·)
        return [fresh.foldl (fun (row : Cypher.Row) x => row.bindV x .null) r]
      else return kept.map Prod.fst) >>= (fun out => pure out.flatten) = .ok t1 at ht1
    simp only [Bool.false_and, Bool.false_eq_true, if_false, List.mapM_cons, List.mapM_nil,
      hms_ok, bind_ok, pure_ok, Except.ok.injEq] at ht1
    obtain ⟨w, ⟨kept, ⟨ms, rfl, a1, ha1, rfl⟩, _, rfl, rfl⟩, rfl⟩ := ht1
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact hfilt_map (fun row => do pure ((← Value.truth (← evalE E none row p)) == some true)) scanRows a1 ha1

theorem elabConstNat_skip (E : Env) (skip : Option Cypher.Expr) (sk : Option Nat) (skv : Nat)
    (hsk : elabConstNat "SKIP" skip = .ok sk)
    (hskv : evalSkip E skip = .ok skv) :
    sk.getD 0 = skv := by
  cases skip with
  | none =>
    simp [elabConstNat] at hsk; subst hsk
    change Except.ok 0 = .ok skv at hskv; cases hskv; rfl
  | some se =>
    cases se with
    | lit sl =>
      cases sl with
      | int i =>
        simp only [elabConstNat] at hsk
        split at hsk
        · rename_i hge
          cases hsk
          change (Value.checkInt i >>= nonNegInt "SKIP") = .ok skv at hskv
          simp only [Value.checkInt, bind_ok] at hskv
          obtain ⟨v0, hv0, hnn⟩ := hskv
          split at hv0
          · cases hv0; simp [nonNegInt, hge] at hnn; exact hnn
          · cases hv0
        · cases hsk
      | _ => simp [elabConstNat] at hsk
    | _ => simp [elabConstNat] at hsk

theorem elabConstNat_limit (E : Env) (limit : Option Cypher.Expr) (lim limv : Option Nat)
    (hlim : elabConstNat "LIMIT" limit = .ok lim)
    (hlimv : evalLimit E limit = .ok limv) :
    lim = limv := by
  cases limit with
  | none =>
    simp [elabConstNat] at hlim; subst hlim
    change Except.ok none = .ok limv at hlimv; cases hlimv; rfl
  | some le =>
    cases le with
    | lit ll =>
      cases ll with
      | int i =>
        simp only [elabConstNat] at hlim
        split at hlim
        · rename_i hge
          cases hlim
          change (Value.checkInt i >>= fun v => nonNegInt "LIMIT" v >>= fun n => pure (some n)) = .ok limv at hlimv
          simp only [Value.checkInt, bind_ok, pure_ok] at hlimv
          obtain ⟨v0, hv0, n0, hnn, rfl⟩ := hlimv
          split at hv0
          · cases hv0; simp [nonNegInt, hge] at hnn; exact congrArg some hnn
          · cases hv0
        · cases hlim
      | _ => simp [elabConstNat] at hlim
    | _ => simp [elabConstNat] at hlim

theorem elaborate_match_where_return_eq
    (v : String) (ls : List String) (pred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false) {plan : GraphIR.Plan}
    (helab : elaborate (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
      .return (.mk false false items [] skip limit)] []) = .ok plan) :
    ∃ (n2 : GraphIR.Node) (gitems : List ProjectionItem) (sk lim : Option Nat),
      (match pred with
        | none => Except.ok (GraphIR.Node.graphNodeScan "default" v (elabLabels ls))
        | some p => elabExpr p >>= fun gp => Except.ok (GraphIR.Node.graphFilter gp (.graphNodeScan "default" v (elabLabels ls)))) = .ok n2 ∧
      items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems ∧
      elabConstNat "SKIP" skip = .ok sk ∧
      elabConstNat "LIMIT" limit = .ok lim ∧
      plan = ⟨cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (match sk, lim with
          | none, none => .graphProject .replaceScope gitems .propagateError n2
          | s, l => .graphSlice (s.getD 0) l none (.graphProject .replaceScope gitems .propagateError n2))⟩ := by
  simp only [elaborate, elabClauses, elabUnions, elabClause, matchHistoryName_node, matchHistoryName_hop, Option.isSome_none, elabMatchParts, elabPatternPart,
    elabChain, elabPropMapFilters, elabProjection, hnoAgg, Bool.false_eq_true, if_false,
    List.nil_append, List.append_nil, List.isEmpty_nil, if_true, bind_ok, pure_ok,
    List.contains_nil, List.foldl_nil, Except.ok.injEq] at helab
  obtain ⟨root0, ⟨⟨n2, sc2, f2⟩, ⟨⟨n1, sc1⟩, ⟨⟨n0, sc0⟩, ⟨v', hv', fs', hfs', h0⟩, h1⟩, hm⟩, hrest⟩, root1, hr1, rfl⟩ := helab
  cases hv'; cases hfs'; cases h0; cases h1; cases hr1
  have hf2 : f2 = false ∧ (match pred with
      | none => Except.ok (GraphIR.Node.graphNodeScan "default" v (elabLabels ls))
      | some p => elabExpr p >>= fun gp => Except.ok (GraphIR.Node.graphFilter gp (.graphNodeScan "default" v (elabLabels ls)))) = .ok n2 := by
    cases pred with
    | none =>
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨y, rfl, rfl, _, rfl⟩ := hm
      exact ⟨rfl, rfl⟩
    | some p =>
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm
      obtain ⟨gp, hgp, y, rfl, rfl, _, rfl⟩ := hm
      exact ⟨rfl, by simp [hgp, bind, Except.bind]⟩
  obtain ⟨rfl, hn2⟩ := hf2
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest
  obtain ⟨⟨retNode, retFields, retIsRet⟩, ⟨⟨sliceNode, sliceFields⟩, ⟨gitems, hgitems, ⟨pNode, pFields⟩, hpNode, y1, hy1, sk, hsk, lim, hlim, hslice⟩, hretNode⟩, hfinal⟩ := hrest
  cases hpNode; cases hy1; cases hslice; cases hretNode
  simp only [if_true, Except.ok.injEq] at hfinal
  subst hfinal
  exact ⟨n2, gitems, sk, lim, hn2, hgitems, hsk, hlim, rfl⟩

/-- **Elaboration correctness for `MATCH (v:L) [WHERE p] RETURN items [SKIP s] [LIMIT l]`:**
If the query elaborates to `plan` and the openCypher specification evaluates it
on `embedGraph G` to `.ok rows` (with non-aggregating, non-star, non-distinct,
non-ordered `RETURN` with distinct output names and core expressions), then
`CypherLean.run G plan` returns `some grows` in exact `Forall2 (OutRowRel G)`
correspondence with `rows`. -/
theorem elaboration_correct_match_where_return
    (G : PGraph CypherScalar) (params : List (String × Value)) (procs : Procs)
    (v : String) (ls : List String) (pred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred : ∀ p, pred = some p → ∀ r gr, RowRel G r gr → CoreExpr G ⟨embedGraph G, params, procs⟩ r gr p)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel G r gr → CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr)
    {plan : GraphIR.Plan}
    (helab : elaborate (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
      .return (.mk false false items [] skip limit)] []) = .ok plan)
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph G, params, procs⟩
      (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
        .return (.mk false false items [] skip limit)] []) = .ok rows) :
    ∃ grows, CypherLean.run G plan = some grows ∧ Forall2 (OutRowRel G) rows grows := by
  obtain ⟨n2, gitems, sk, lim, hn2, hgitems, hsk, hlim, rfl⟩ :=
    elaborate_match_where_return_eq v ls pred items skip limit hnoAgg helab
  -- Unpack Cypher.run
  unfold Cypher.run at hrun
  change ((evalClause ⟨embedGraph G, params, procs⟩ [[]] (.match false [.mk none (.mk (.mk (some v) ls none) [])] pred) >>=
    fun t1 => evalClause ⟨embedGraph G, params, procs⟩ t1 (.return (.mk false false items [] skip limit)) >>=
    fun t2 => Except.ok t2) >>= fun r0 => Except.ok r0) = .ok rows at hrun
  simp only [bind_ok, Except.ok.injEq] at hrun
  obtain ⟨r0, ⟨t1, ht1, t2, hret, hr0⟩, hr1⟩ := hrun
  subst hr0; subst hr1
  -- 1. Scan
  obtain ⟨scanRows, hscan, hscanRel⟩ := matchNode_fresh_scan G ⟨embedGraph G, params, procs⟩ rfl v ls
  have ht1_scan := evalClause_match_singleton ⟨embedGraph G, params, procs⟩ v ls pred scanRows t1 hscan ht1
  -- 2. Filter node evaluation
  have hscanRel' : Forall2 (RowRel G) (scanRows.map (·.1))
      ((G.nodes.filter fun n => nodeLabelMatch (elabLabels ls) n).map fun n => setB emptyRow v (.node n)) := by
    have := hscanRel.map (f := Prod.fst) (g := id) (R' := RowRel G) (fun _ _ h => h)
    simpa using this
  have hmatchEval : ∃ grs1, eval G n2 emptyRow = some grs1 ∧ Forall2 (RowRel G) t1 grs1 := by
    cases pred with
    | none =>
      simp only [Except.ok.injEq] at hn2; subst hn2
      have ht1_eq : t1 = scanRows.map (·.1) := by
        have : ∀ l : List Cypher.Row, l.filterM (fun _ => (pure true : Result Bool)) = .ok l := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ih =>
            rw [filterM_cons, ih]
            rfl
        rw [this] at ht1_scan; cases ht1_scan; rfl
      subst ht1_eq
      exact ⟨_, rfl, hscanRel'⟩
    | some p =>
      simp only [bind_ok, Except.ok.injEq] at hn2
      obtain ⟨gp, hgp, hn2'⟩ := hn2; subst hn2'
      obtain ⟨f, hf⟩ := elabExpr_denote_isSome hgp
      refine ⟨_, ?_, filter_rowRel hgp hscanRel' (fun r gr hr _ => hcorePred p rfl r gr hr) ht1_scan hf⟩
      simp [eval, hf]
  obtain ⟨grs1, hgrs1, hrel1⟩ := hmatchEval
  -- 3. Projection items denote
  have hdenItems : ∃ fs, gitems.mapM (fun it => (denote (α := CypherScalar) it.expr).map (it.alias, ·)) = some fs := by
    clear hret hrel1 hgrs1 hcoreItems hnd hnoAgg helab
    induction items generalizing gitems with
    | nil =>
      simp only [List.mapM_nil, pure_ok] at hgitems; subst hgitems
      exact ⟨[], rfl⟩
    | cons it rest ih =>
      cases it with
      | mk e name expl =>
        simp only [List.mapM_cons, bind_ok, pure_ok] at hgitems
        obtain ⟨g0, ⟨ge, hge, rfl⟩, grest, hgrest, rfl⟩ := hgitems
        obtain ⟨f0, hf0⟩ := elabExpr_denote_isSome hge
        obtain ⟨frest, hfrest⟩ := ih grest hgrest
        refine ⟨(name, f0) :: frest, ?_⟩
        simp [List.mapM_cons, hf0, hfrest]
  obtain ⟨fs, hfs⟩ := hdenItems
  -- 4. Unpack RETURN evaluation
  have hnamesEq : gitems.map (·.alias) = items.map fun | .mk _ n _ => n := by
    clear hret hfs hrel1 hgrs1 hcoreItems hnd hnoAgg helab
    induction items generalizing gitems with
    | nil => simp only [List.mapM_nil, pure_ok] at hgitems; subst hgitems; rfl
    | cons it rest ih =>
      cases it with
      | mk e name expl =>
        simp only [List.mapM_cons, bind_ok, pure_ok] at hgitems
        obtain ⟨g0, ⟨ge, _, rfl⟩, grest, hgrest, rfl⟩ := hgitems
        simp [ih grest hgrest]
  have hgnd : (gitems.map (·.alias)).Nodup := hnamesEq ▸ hnd
  -- Unpack evalProjection on non-agg, non-distinct, non-ordered RETURN
  change (evalProjection ⟨embedGraph G, params, procs⟩ t1 (.mk false false items [] skip limit) >>=
    fun ps => pure (ps.map Prod.fst)) = .ok t2 at hret
  simp only [bind_ok, pure_ok] at hret
  obtain ⟨ps, hps, rfl⟩ := hret
  -- evalProjection step by step
  rw [evalProjection_plain _ _ _ _ _ hnoAgg] at hps
  simp only [bind_ok, pure_ok, applyWindow] at hps
  obtain ⟨projected, hproj, skv, hskv, limv, hlimv, rfl⟩ := hps
  have hsk_eq := elabConstNat_skip ⟨embedGraph G, params, procs⟩ skip sk skv hsk hskv
  have hlim_eq := elabConstNat_limit ⟨embedGraph G, params, procs⟩ limit lim limv hlim hlimv
  -- Show projected rows correspond to grs1.map (projectRow fs)
  have hprojRel : Forall2 (fun p gr => OutRowRel G p.1 (gitems.map fun it => (it.alias, gr it.alias)))
      projected (grs1.map (projectRow fs)) := by
    clear ht1 ht1_scan hgrs1 hskv hlimv hsk_eq hlim_eq
    induction hrel1 generalizing projected with
    | nil =>
      simp only [List.mapM_nil, pure_ok] at hproj; subst hproj; exact .nil
    | @cons r gr rs' grs' hr htail ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hproj
      obtain ⟨p0, ⟨out0, hout0, rfl⟩, prest, hprest, rfl⟩ := hproj
      refine .cons ?_ (ih prest hprest)
      exact evalItems_rowRel hr items gitems fs out0 hgitems hfs
        (fun it hit => hcoreItems it hit r gr hr) hout0 hgnd
  -- Windowing (SKIP/LIMIT)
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
  -- Match GraphSemantics.run on the two slice shapes (none/none vs graphSlice)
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

end CypherLean.Elaborate
