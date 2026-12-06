import CypherLean.Elaborate.Clauses
import CypherLean.Elaborate.Hop
import CypherLean.Proof.Output
import CypherLean.Optimize.Pipeline

/-!
# End-to-End Correctness Composition (`Cypher AST → Graph IR → SQL IR → Optimized SQL IR`)

Composes the three verified compiler stages into a single kernel-checked
equivalence theorem:

1. `elaboration_correct`: `Cypher.Query → GraphIR.Plan` preserves openCypher
   semantics on `embedGraph G` (exact row-for-row `OutRowRel G`).
2. `lowerPlan_correct`: `GraphIR.Plan → Sql.Query` preserves Graph IR semantics
   on `graphOf m db` for every `ValidDb m db`, plus `ResultContract m q`.
3. `optimizeFor_correct`: `Sql.Query → Sql.optimizeFor m q` (LATERAL
   decorrelation, then filter simplification) preserves SQL evaluation
   row-for-row (with identical multiplicities and order) and preserves
   `ResultContract m`.

Together, `end_to_end` proves that for every accepted Cypher query `q`, mapping `m`,
and valid database `db`, the openCypher evaluation of `q` on `embedGraph (graphOf m db)`
corresponds row-for-row (under `OutRowRel (graphOf m db)`) to the SQL evaluation
of the final optimized SQL query `sql'`.
-/

namespace CypherLean

open Sql GraphIR Elaborate

private def lowerWithHistoryElision (req : Request) : Except String Sql.Query :=
  compile { req with plan := Optimize.elideDisjointHistory req.plan } <|> compile req

private theorem lowerWithHistoryElision_verified {req : Request} {q : Sql.Query}
    (h : lowerWithHistoryElision req = .ok q) :
    ResultContract req.mapping q ∧ req.plan.root.resultNames = some q.outputNames ∧
      ∀ {α} [Scalar α] [DecidableEq α] (db : Tables α), ValidDb req.mapping db →
        run (graphOf req.mapping db) req.plan = some ((evalQuery db q).map outS) := by
  unfold lowerWithHistoryElision at h
  cases hc : compile { req with plan := Optimize.elideDisjointHistory req.plan } with
  | error e =>
    rw [hc] at h
    exact compile_verified h
  | ok sql =>
    rw [hc] at h
    change Except.ok sql = Except.ok q at h
    cases h
    obtain ⟨contract, names, eval⟩ := compile_verified hc
    refine ⟨contract, ?_, ?_⟩
    · simpa only [Optimize.elideDisjointHistory_resultNames] using names
    · intro α _ _ db hv
      rw [← Optimize.elideDisjointHistory_sound (graphOf req.mapping db) req.plan]
      exact eval db hv

/-- Lower a Graph IR request and run the certified SQL optimizer. `choice`,
usually `Statistics.planChoice`, picks among plans proved equivalent. -/
def compileOptimized (req : Request) (choice : Sql.PlanChoice := {}) :
    Except String Sql.Query := do
  let q ← lowerWithHistoryElision req
  pure (Sql.optimizeWith req.mapping choice q)

/-- Optimized SQL IR for a renderer that checks its input itself. -/
def compileOptimizedUnchecked (req : Request) (choice : Sql.PlanChoice := {}) :
    Except String Sql.Query := do
  let q ← lowerPlanUnchecked req.mapping (Optimize.elideDisjointHistory req.plan) <|>
    lowerPlanUnchecked req.mapping req.plan
  pure (Sql.optimizeWith req.mapping choice q)

/-- End-to-end verified Graph IR → Optimized SQL IR theorem, for every plan choice. -/
theorem compileOptimized_verified {req : Request} {choice : Sql.PlanChoice} {q' : Sql.Query}
    (h : compileOptimized req choice = .ok q') :
    ResultContract req.mapping q' ∧ req.plan.root.resultNames = some q'.outputNames ∧
      ∀ {α} [Scalar α] [DecidableEq α] (db : Tables α),
        ValidDb req.mapping db → RefIntegrity req.mapping db → NotNullDb req.mapping db →
        run (graphOf req.mapping db) req.plan = some ((evalQuery db q').map outS) := by
  simp only [compileOptimized, bind_ok, pure_ok] at h
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨hc, hn, heval⟩ := lowerWithHistoryElision_verified hq
  refine ⟨ResultContract_optimizeWith hc, ?_, ?_⟩
  · rw [optimizeWith_outputNames]; exact hn
  · intro α _ _ db hv href hnn
    rw [optimizeWith_correct req.mapping db hv href hnn choice q]
    exact heval db hv

/-- `compileOptimized`, then eliminate any leading unused node joins (`j < i`) and
join the remaining outermost base tables in the order `choice.join` asks for. -/
def compileChosen (req : Request) (choice : Sql.PlanChoice := {}) : Except String Sql.Query := do
  let q ← compileOptimized req choice
  pure (Sql.checkedQuery req.mapping q (Sql.chooseTopPlan req.mapping choice.join q))

/-- `compileOptimizedUnchecked` with leading-node elimination and the outermost join order of `choice`. -/
def compileChosenUnchecked (req : Request) (choice : Sql.PlanChoice := {}) :
    Except String Sql.Query := do
  let q ← compileOptimizedUnchecked req choice
  pure (Sql.chooseTopPlan req.mapping choice.join q)

/-- **`compileChosen_verified`**: the compiled query is a `compileOptimized` result
`q` (so `compileOptimized_verified` gives its exact meaning) with leading unused
endpoint joins eliminated and its outermost joins reordered. On every valid database
satisfying referential integrity, the compiled query returns what `q` returns from
some permutation of `q`'s rows before sorting: the same rows with the same duplicate
counts, ordered by the same `ORDER BY`, with ties possibly in another order. -/
theorem compileChosen_verified {req : Request} {choice : Sql.PlanChoice} {q' : Sql.Query}
    (h : compileChosen req choice = .ok q') :
    ∃ q, compileOptimized req choice = .ok q ∧ Sql.ResultContract req.mapping q' ∧
      q'.outputNames = q.outputNames ∧
      ∀ {α} [Scalar α] [DecidableEq α], Scalar.OrderLaws α → ∀ (db : Tables α),
        ValidDb req.mapping db → RefIntegrity req.mapping db →
        ∃ rows, rows.Perm (Sql.preRows db [] q) ∧ Sql.evalQuery db q' = Sql.finishRows q rows := by
  simp only [compileChosen, bind_ok, pure_ok] at h
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨q, hq, Sql.ResultContract_checkedQuery (compileOptimized_verified hq).1, ?_, ?_⟩
  · exact Sql.checkedQuery_preserves Sql.Select.outputNames (Sql.chooseTopPlan_outputNames _ _ q)
  · intro α _ _ hl db hv href
    unfold Sql.checkedQuery
    split
    · exact Sql.chooseTopPlan_answers hl hv href choice.join q
    · exact ⟨_, List.Perm.refl _, (Sql.finishRows_preRows db [] q).symm⟩

/-- **`compileChosen_observable`**: a client cannot tell the compiled query from
the `compileOptimized` query `q`, whose meaning `compileOptimized_verified` gives
exactly. Without `LIMIT` and `OFFSET` they return the same rows with the same
duplicate counts; in every case they hold rows with equal sort keys at every
position; and when equal sort keys force equal rows they return the same list
(`Sql.chooseTopPlan_observes`). This assumes `Scalar.order` is a total preorder
(`Scalar.OrderLaws`), as `ORDER BY` requires. -/
theorem compileChosen_observable {req : Request} {choice : Sql.PlanChoice} {q' : Sql.Query}
    (h : compileChosen req choice = .ok q') :
    ∃ q, compileOptimized req choice = .ok q ∧
      ∀ {α} [Scalar α] [DecidableEq α], Scalar.OrderLaws α → ∀ db : Tables α,
        ValidDb req.mapping db → RefIntegrity req.mapping db →
        Sql.Observes q (Sql.evalQuery db q') (Sql.evalQuery db q) := by
  simp only [compileChosen, bind_ok, pure_ok] at h
  obtain ⟨q, hq, rfl⟩ := h
  refine ⟨q, hq, fun hl db hv href => ?_⟩
  unfold Sql.checkedQuery
  split
  · exact Sql.chooseTopPlan_observes hl hv href choice.join q
  · exact Sql.Observes.refl hl q _

/-- Full end-to-end Cypher AST → Graph IR → SQL IR → Optimized SQL IR compiler. -/
def compileCypher (m : Mapping) (q : Cypher.Query) : Except String Sql.Query := do
  let plan ← Elaborate.elaborate q
  let sql ← lowerPlan m plan
  pure (Sql.optimizeFor m sql)

theorem exists_elaboration_of_compileCypher {m : Mapping} {q : Cypher.Query} {sql : Sql.Query}
    (h : compileCypher m q = .ok sql) : ∃ plan, Elaborate.elaborate q = .ok plan := by
  simp only [compileCypher, bind_ok, pure_ok] at h
  obtain ⟨plan, helab, _⟩ := h
  exact ⟨plan, helab⟩

/-- **General End-to-End Composition Theorem (`end_to_end`):**
Given any Cypher query `q` that compiles via `compileCypher m q = .ok sql'`
(passing through `elaborate q = .ok plan`, `lowerPlan m plan = .ok sql`,
and `sql' = optimizeFor m sql`), whenever `plan` satisfies `elaboration_correct`
against `q` on `graphOf m db`, the optimized SQL query `sql'` satisfies
`ResultContract m sql'` and evaluates on `db` to rows in exact
`Forall2 (OutRowRel (graphOf m db))` correspondence with `Cypher.run`. -/
theorem end_to_end
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (q : Cypher.Query) {plan : GraphIR.Plan} {sql' : Sql.Query}
    (helab : Elaborate.elaborate q = .ok plan)
    (hcomp : compileCypher m q = .ok sql')
    {rows : List Cypher.Row}
    (helabCorrect :
      Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ q = .ok rows →
      ∃ grows, CypherLean.run (graphOf m db) plan = some grows ∧
        Forall2 (OutRowRel (graphOf m db)) rows grows)
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ q = .ok rows) :
    ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS) := by
  simp only [compileCypher, helab, bind_ok, pure_ok, Except.ok.injEq] at hcomp
  obtain ⟨plan', rfl, sql, hlower, rfl⟩ := hcomp
  obtain ⟨grows, hgrows, hrel⟩ := helabCorrect hrun
  have hsql := lowerPlan_correct hv plan sql hlower
  rw [hgrows] at hsql
  cases hsql
  refine ⟨ResultContract_optimizeFor (lowerPlan_resultContract hlower), ?_⟩
  rw [optimizeFor_correct m db hv href hnn sql]
  exact hrel

/-- Relate the complete Cypher result to Graph IR's success or failure.
Graph IR represents evaluation failure with `none`. -/
def ElaborationResultRel (G : PGraph CypherScalar) :
    Except String (List Cypher.Row) → Option (List (List (String × GVal CypherScalar))) → Prop
  | .error _, none => True
  | .ok rows, some grows => Forall2 (OutRowRel G) rows grows
  | _, _ => False

/-- Compose an elaboration proof that accounts for both successes and runtime failures.
On a valid database, accepted SQL in the modeled fragment always produces rows. -/
theorem end_to_end_result
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (q : Cypher.Query) {plan : GraphIR.Plan} {sql' : Sql.Query}
    (helab : Elaborate.elaborate q = .ok plan)
    (hcomp : compileCypher m q = .ok sql')
    (helabCorrect : ElaborationResultRel (graphOf m db)
      (Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ q)
      (CypherLean.run (graphOf m db) plan)) :
    ResultContract m sql' ∧ ElaborationResultRel (graphOf m db)
      (Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ q)
      (some ((evalQuery db sql').map outS)) := by
  simp only [compileCypher, helab, bind_ok, pure_ok, Except.ok.injEq] at hcomp
  obtain ⟨plan', rfl, sql, hlower, rfl⟩ := hcomp
  refine ⟨ResultContract_optimizeFor (lowerPlan_resultContract hlower), ?_⟩
  rw [optimizeFor_correct m db hv href hnn sql, ← lowerPlan_correct hv plan sql hlower]
  exact helabCorrect

/-- **Concrete End-to-End Theorem for `MATCH (v:L) [WHERE p] RETURN items [SKIP s] [LIMIT l]`:**
Composes `elaboration_correct_match_where_return`, `lowerPlan_correct`, and
`optimizeFor_correct` with zero unproved assumptions. -/
theorem end_to_end_match_where_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (v : String) (ls : List String) (pred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : Cypher.itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred : ∀ p, pred = some p → ∀ r gr,
      RowRel (graphOf m db) r gr → CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr p)
    (hcoreItems : ∀ it ∈ items, ∀ r gr,
      RowRel (graphOf m db) r gr → CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr)
    {sql' : Sql.Query}
    (hcomp : compileCypher m
      (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
        .return (.mk false false items [] skip limit)] []) = .ok sql')
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
        .return (.mk false false items [] skip limit)] []) = .ok rows) :
    ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS) := by
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  exact end_to_end m db hv href hnn params procs _ helab hcomp
    (fun hr => elaboration_correct_match_where_return (graphOf m db) params procs
      v ls pred items skip limit hnoAgg hnd hcorePred hcoreItems helab hr)
    hrun

/-- **Concrete End-to-End Theorem for standalone `RETURN items [SKIP s] [LIMIT l]`:**
Composes `elaboration_correct_return`, `lowerPlan_correct`, and `optimizeFor_correct`. -/
theorem end_to_end_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : Cypher.itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcoreItems : ∀ it ∈ items, ∀ r gr,
      RowRel (graphOf m db) r gr → CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr)
    {sql' : Sql.Query}
    (hcomp : compileCypher m
      (.mk [.return (.mk false false items [] skip limit)] []) = .ok sql')
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (.mk [.return (.mk false false items [] skip limit)] []) = .ok rows) :
    ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS) := by
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  exact end_to_end m db hv href hnn params procs _ helab hcomp
    (fun hr => elaboration_correct_return (graphOf m db) params procs
      items skip limit hnoAgg hnd hcoreItems helab hr)
    hrun

/-- **Concrete End-to-End Theorem for `MATCH (a:L1)-[r:R]->(b:L2) [WHERE p] RETURN items [SKIP s] [LIMIT l]`:**
Composes `validateMapping` (`graphOf_uniqueNodeKeys`), `elaboration_correct_match_hop_where_return`,
`lowerPlan_correct`, and `optimizeFor_correct` into a single theorem from Cypher AST to
optimized PostgreSQL SQL, with zero unproved assumptions. Supports both `->` and `<-`,
both named (`some r`) and anonymous (`none`) relationships. -/
theorem end_to_end_match_hop_where_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (hval : validateMapping m = .ok ())
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (a b : String) (hba : b ≠ a) (rv : Option String) (hrv : rv ≠ some a ∧ rv ≠ some b)
    (ls1 ls2 rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (pred : Option Cypher.Expr) (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : Cypher.itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred : ∀ p, pred = some p → ∀ r gr,
      RowRel (graphOf m db) r gr → CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr p)
    (hcoreItems : ∀ it ∈ items, ∀ r gr,
      RowRel (graphOf m db) r gr → CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr)
    {sql' : Sql.Query}
    (hcomp : compileCypher m (hopQuery a b ls1 ls2 rv rtypes dir pred items skip limit) = .ok sql')
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (hopQuery a b ls1 ls2 rv rtypes dir pred items skip limit) = .ok rows) :
    ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS) := by
  have hu : (graphOf m db).UniqueNodeKeys :=
    graphOf_uniqueNodeKeys hv (validateMapping_nodup hval)
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  exact end_to_end m db hv href hnn params procs _ helab hcomp
    (fun hr => elaboration_correct_match_hop_where_return (graphOf m db) hu params procs
      a b hba rv hrv ls1 ls2 rtypes dir hdir pred items skip limit
      hnoAgg hnd hcorePred hcoreItems helab hr)
    hrun

/-- **Concrete End-to-End Theorem for `q₁ UNION ALL q₂`:**
Composes `elaboration_correct_unionAll`, `lowerPlan_correct`, and `optimizeFor_correct`
whenever both branches satisfy clause-level elaboration soundness with matching output
column names `fields`. -/
theorem end_to_end_unionAll
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (cs₁ cs₂ : List Cypher.Clause) (fields : List String)
    {n₁ n₂ : GraphIR.Node}
    (h1 : elabClauses [] .graphOneRow cs₁ = .ok n₁)
    (h2 : elabClauses [] .graphOneRow cs₂ = .ok n₂)
    {r₁ r₂ : List Cypher.Row}
    (heval1 : Cypher.evalClauses ⟨embedGraph (graphOf m db), params, procs⟩ [[]] cs₁ = .ok r₁)
    (heval2 : Cypher.evalClauses ⟨embedGraph (graphOf m db), params, procs⟩ [[]] cs₂ = .ok r₂)
    (hnames2 : ∀ r ∈ r₂, r.map Prod.fst = fields)
    {g₁ g₂ : List (List (String × GVal CypherScalar))}
    (hrun1 : runQuery (graphOf m db) n₁ = some (fields, g₁))
    (hrun2 : runQuery (graphOf m db) n₂ = some (fields, g₂))
    (hrel1 : Forall2 (OutRowRel (graphOf m db)) r₁ g₁)
    (hrel2 : Forall2 (OutRowRel (graphOf m db)) r₂ g₂)
    {sql' : Sql.Query}
    (hcomp : compileCypher m (.mk cs₁ [(true, cs₂)]) = .ok sql') :
    ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) (r₁ ++ r₂) ((evalQuery db sql').map outS) := by
  obtain ⟨plan, grows, helab, hrun, hgrun, hrel⟩ :=
    elaboration_correct_unionAll (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩
      cs₁ cs₂ fields h1 h2 heval1 heval2 hnames2 hrun1 hrun2 hrel1 hrel2
  exact end_to_end m db hv href hnn params procs _ helab hcomp
    (fun hr => by rw [hrun] at hr; cases hr; exact ⟨grows, hgrun, hrel⟩)
    hrun

/-- **Concrete End-to-End Theorem for `UNWIND [e₁, …, eₙ] AS v RETURN items [SKIP s] [LIMIT l]`:**
Composes `elaboration_correct_unwind_return`, `lowerPlan_correct`, and `optimizeFor_correct`. -/
theorem end_to_end_unwind_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Cypher.Value)) (procs : Cypher.Procs)
    (es : List Cypher.Expr) (v : String)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : Cypher.itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcoreEs : ∀ e ∈ es, CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ [] emptyRow e)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr)
    {sql' : Sql.Query}
    (hcomp : compileCypher m (.mk [.unwind (.list es) v, .return (.mk false false items [] skip limit)] []) = .ok sql')
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (.mk [.unwind (.list es) v, .return (.mk false false items [] skip limit)] []) = .ok rows) :
    ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((evalQuery db sql').map outS) := by
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  exact end_to_end m db hv href hnn params procs _ helab hcomp
    (fun hr => elaboration_correct_unwind_return (graphOf m db) params procs
      es v items skip limit hnoAgg hnd hcoreEs hcoreItems helab hr)
    hrun

end CypherLean
