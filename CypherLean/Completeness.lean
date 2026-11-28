import CypherLean.Compile

/-!
# Completeness for the optional-hop slice

`optionalHop_lowers`: for the exact Graph IR that OrchidDB's Cypher planner
emits for

    MATCH (p:L) OPTIONAL MATCH (p)-[:R]->(e:M) WHERE c₁ AND … RETURN x₁ AS a₁, …

lowering succeeds whenever the mapping is valid for it: `L`, `M` and the
`(L)-[:R]->(M)` relationship each have exactly one mapping, endpoint keys pair
up, and every property mentioned is mapped. "Supported" is stated
independently of the lowerer, as the inductive predicates `CellOk` and
`PredOk`.
-/

namespace CypherLean

open GraphIR

/-- A scalar operand the fragment supports: a literal, or a mapped property of a
placed binding. -/
inductive CellOk (ctx : Ctx) : GraphIR.Expr → Prop
  | lit (l : Lit) : CellOk ctx (.lit l)
  | prop (b name a : String) (nm : NodeMapping) (x : String × String) :
      ctxLookup ctx b = .ok (a, nm) → nm.properties.filter (·.1 == name) = [x] →
      CellOk ctx (.property b name .nullOnMissing)

/-- A predicate the fragment supports. -/
inductive PredOk (ctx : Ctx) : GraphIR.Expr → Prop
  | eq (a b : GraphIR.Expr) : CellOk ctx a → CellOk ctx b → PredOk ctx (.call "cypher_eq" [a, b])
  | neq (a b : GraphIR.Expr) : CellOk ctx a → CellOk ctx b → PredOk ctx (.call "cypher_neq" [a, b])
  | and (a b : GraphIR.Expr) : PredOk ctx a → PredOk ctx b → PredOk ctx (.binary .and a b)
  | or (a b : GraphIR.Expr) : PredOk ctx a → PredOk ctx b → PredOk ctx (.binary .or a b)
  | not (a : GraphIR.Expr) : PredOk ctx a → PredOk ctx (.not a)
  | isNull (a : GraphIR.Expr) : CellOk ctx a → PredOk ctx (.isNull a)
  | isNotNull (a : GraphIR.Expr) : CellOk ctx a → PredOk ctx (.isNotNull a)
  | bool (v : Bool) : PredOk ctx (.lit (.bool v))

theorem findUnique_of_filter {items : List α} {keeps : α → Bool} {x : α} (d : String)
    (h : items.filter keeps = [x]) : findUnique items keeps d = .ok x := by
  simp [findUnique, h]

theorem lowerCell_complete {ctx : Ctx} {x : GraphIR.Expr} (h : CellOk ctx x) : ∃ y, lowerCell ctx x = .ok y := by
  cases h with
  | lit l => exact ⟨_, rfl⟩
  | prop b name a nm p hl hp =>
    refine ⟨.col a p.2, ?_⟩
    simp [lowerCell, hl, findUnique_of_filter _ hp, bind, Except.bind, pure, Except.pure]

theorem lowerPred_complete {ctx : Ctx} {x : GraphIR.Expr} (h : PredOk ctx x) : ∃ y, lowerPred ctx x = .ok y := by
  induction h with
  | eq a b ha hb =>
    obtain ⟨y1, h1⟩ := lowerCell_complete ha; obtain ⟨y2, h2⟩ := lowerCell_complete hb
    exact ⟨.eq y1 y2, by simp [lowerPred, h1, h2, bind, Except.bind, pure, Except.pure]⟩
  | neq a b ha hb =>
    obtain ⟨y1, h1⟩ := lowerCell_complete ha; obtain ⟨y2, h2⟩ := lowerCell_complete hb
    exact ⟨.neq y1 y2, by simp [lowerPred, h1, h2, bind, Except.bind, pure, Except.pure]⟩
  | and a b _ _ iha ihb =>
    obtain ⟨y1, h1⟩ := iha; obtain ⟨y2, h2⟩ := ihb
    exact ⟨.and y1 y2, by simp [lowerPred, h1, h2, bind, Except.bind, pure, Except.pure]⟩
  | or a b _ _ iha ihb =>
    obtain ⟨y1, h1⟩ := iha; obtain ⟨y2, h2⟩ := ihb
    exact ⟨.or y1 y2, by simp [lowerPred, h1, h2, bind, Except.bind, pure, Except.pure]⟩
  | not a _ ih =>
    obtain ⟨y1, h1⟩ := ih
    exact ⟨.not y1, by simp [lowerPred, h1, bind, Except.bind, pure, Except.pure]⟩
  | isNull a ha =>
    obtain ⟨y1, h1⟩ := lowerCell_complete ha
    exact ⟨.isNull y1, by simp [lowerPred, h1, bind, Except.bind, pure, Except.pure]⟩
  | isNotNull a ha =>
    obtain ⟨y1, h1⟩ := lowerCell_complete ha
    exact ⟨.isNotNull y1, by simp [lowerPred, h1, bind, Except.bind, pure, Except.pure]⟩
  | bool v => exact ⟨_, rfl⟩

theorem mapM_complete {l : List β} {f : β → Except String γ} (h : ∀ x ∈ l, ∃ y, f x = .ok y) :
    ∃ ys, l.mapM f = .ok ys := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := ih (fun z hz => h z (by simp [hz]))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys, bind, Except.bind, pure, Except.pure]⟩

/-! ## The planner's optional-hop shape -/

def cypherPolicy : Policy := ⟨.cypher, .rowSet, .bag, .nullOnMissing, .null⟩

def hopSpec (p e R M : String) : ExpandSpec :=
  ⟨"default", p, e, .bindNew, .allOf [M], none, .anyOf [R], .out, ⟨1, some 1⟩, none, none, .walk,
    .differentRelationships, .none, .none⟩

def filters (conds : List GraphIR.Expr) (n : Node) : Node := conds.foldr .graphFilter n

theorem peel_filters (conds : List GraphIR.Expr) (n : Node) (hn : ∀ c m, n ≠ .graphFilter c m) :
    peel (filters conds n) = (conds, n) := by
  induction conds with
  | nil => cases n <;> simp_all [filters, peel]
  | cons c cs ih => simp_all [filters, peel]

/-- The Graph IR emitted for
`MATCH (p:L) OPTIONAL MATCH (p)-[:R]->(e:M) WHERE conds RETURN items`. -/
def optionalHopPlan (p e L R M : String) (conds : List GraphIR.Expr) (items : List ProjectionItem) : Plan :=
  ⟨cypherPolicy, .graphReturn (items.map (·.alias)) .rowSet
    (.graphProject .replaceScope items .propagateError
      (.graphApply .optional [p] [e] .null
        (.graphApply .inner [] [p] .null .graphOneRow (.graphNodeScan "default" p (.allOf [L])))
        (filters conds (.graphApply .inner [p] [e] .null (.graphCorrelate [p])
          (.graphExpand (hopSpec p e R M) (.graphCorrelate [p]))))))⟩

/-- **Stage 1 completeness for the optional hop.** -/
theorem optionalHop_lowers (m : Mapping) (p e L R M : String) (conds : List GraphIR.Expr)
    (items : List ProjectionItem) (snm tnm : NodeMapping) (em : EdgeMapping)
    (hpe : e ≠ p)
    (hL : m.nodes.filter (fun nm => labelMatch (.allOf [L]) nm.label) = [snm])
    (hR : m.edges.filter (fun em => labelMatch (.anyOf [R]) em.relationship &&
        em.sourceLabel == snm.label && labelMatch (.allOf [M]) em.targetLabel) = [em])
    (hM : m.nodes.filter (fun nm => nm.label == em.targetLabel) = [tnm])
    (hsk : checkKeys snm.key em.sourceKey "source" = .ok ())
    (htk : checkKeys em.targetKey tnm.key "target" = .ok ())
    (hconds : ∀ c ∈ conds, PredOk [(p, ("seed", snm)), (e, ("target", tnm))] c)
    (hitems : ∀ it ∈ items, CellOk [(p, ("seed", snm)), (e, ("target", tnm))] it.expr)
    (haliases : (items.map (·.alias)).Nodup) :
    ∃ q, lowerPlan m (optionalHopPlan p e L R M conds items) = .ok q := by
  have hpeel := peel_filters conds (.graphApply .inner [p] [e] .null (.graphCorrelate [p])
    (.graphExpand (hopSpec p e R M) (.graphCorrelate [p]))) (by intros; simp)
  have hrec : recognize (optionalHopPlan p e L R M conds items).root = .ok
      ⟨items.map (·.alias), false, [], items, [],
        ⟨p, .allOf [L], [], some ⟨true, hopSpec p e R M, conds⟩⟩⟩ := by
    simp only [optionalHopPlan, recognize, splitDistinct, body?, seedBody?, chainBody?, secondBody?,
      peel, hpeel]
    simp [hopCore?, seedBody?, hopSpec, hpe]
  obtain ⟨cs, hcs⟩ := mapM_complete (fun c hc => lowerPred_complete (hconds c hc))
  obtain ⟨its, hits⟩ := mapM_complete (f := lowerItem [(p, ("seed", snm)), (e, ("target", tnm))])
    (fun it hit => by
      obtain ⟨y, hy⟩ := lowerCell_complete (hitems it hit)
      exact ⟨⟨y, it.alias⟩, by simp [lowerItem, hy, bind, Except.bind, pure, Except.pure]⟩)
  have hpol : policySupported (optionalHopPlan p e L R M conds items).policy = true := rfl
  have hsup : expandSupported (hopSpec p e R M) = true := rfl
  refine ⟨wrapReturn ⟨false, its, .join .left (.table snm.table "seed")
      (.join .inner (.table em.table "edge") (.table tnm.table "target") (keyOn "edge" em.targetKey "target" tnm.key))
      (Sql.conj (keyOn "seed" snm.key "edge" em.sourceKey :: cs)), none⟩, ?_⟩
  simp only [lowerPlan, hpol, ensure, if_true, hrec, lowerCore, bind, Except.bind, pure, Except.pure,
    beq_self_eq_true, decide_eq_true haliases, Bool.not_false, Bool.true_or, List.mapM_nil,
    findUnique_of_filter _ hL]
  simp only [hsup, if_true, hopSpec] at hR hcs hits ⊢
  simp only [findUnique_of_filter _ hR, findUnique_of_filter _ hM, hsk, htk, hcs, hits, List.append_nil,
    whereOf, if_true]
  rfl

end CypherLean
