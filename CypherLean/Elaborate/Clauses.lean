import CypherLean.Elaborate.Query

/-!
# Widened `elaboration_correct` Theorems

Extends `elaboration_correct_match_where_return` (from `Elaborate.Query`) to
additional read-only openCypher 9 query shapes:

1. `elaboration_correct_return`: standalone `RETURN items [SKIP s] [LIMIT l]`
   without a `MATCH` clause.
2. `elaboration_correct_unionAll`: `q₁ UNION ALL q₂` for any two branches whose
   clause-level elaboration is sound.
3. `elaboration_correct_unwind_return`: `UNWIND expr AS v RETURN items [SKIP s] [LIMIT l]`
   over list-valued expressions.
-/

namespace CypherLean.Elaborate

open CypherLean Cypher GraphIR

/-! ## Helper: `ProjectionItem` denotation and plain `RETURN` projection -/

theorem projItems_denote (items : List Cypher.Item) {gitems : List ProjectionItem}
    (hgitems : items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems) :
    ∃ fs, gitems.mapM (fun it => (denote (α := CypherScalar) it.expr).map (it.alias, ·)) = some fs := by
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
      obtain ⟨frest, hfrest⟩ := ih hgrest
      refine ⟨(name, f0) :: frest, ?_⟩
      simp [List.mapM_cons, hf0, hfrest]

theorem projItems_aliases (items : List Cypher.Item) {gitems : List ProjectionItem}
    (hgitems : items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems) :
    gitems.map (·.alias) = items.map fun | .mk _ n _ => n := by
  induction items generalizing gitems with
  | nil => simp only [List.mapM_nil, pure_ok] at hgitems; subst hgitems; rfl
  | cons it rest ih =>
    cases it with
    | mk e name expl =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hgitems
      obtain ⟨g0, ⟨ge, _, rfl⟩, grest, hgrest, rfl⟩ := hgitems
      simp [ih hgrest]

/-! ## 1. Standalone `RETURN items [SKIP s] [LIMIT l]` -/

theorem elaborate_return_eq (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false)
    {plan : GraphIR.Plan}
    (helab : elaborate (.mk [.return (.mk false false items [] skip limit)] []) = .ok plan) :
    ∃ gitems sk lim,
      items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems ∧
      elabConstNat "SKIP" skip = .ok sk ∧
      elabConstNat "LIMIT" limit = .ok lim ∧
      plan = ⟨cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (match sk, lim with
          | none, none => .graphProject .replaceScope gitems .propagateError .graphOneRow
          | s, l => .graphSlice (s.getD 0) l none (.graphProject .replaceScope gitems .propagateError .graphOneRow))⟩ := by
  simp only [elaborate, elabClauses, elabUnions, elabClause, elabProjection, hnoAgg,
    Bool.false_eq_true, if_false, List.nil_append, List.isEmpty_nil, if_true,
    bind_ok, pure_ok, Except.ok.injEq] at helab
  obtain ⟨root0, ⟨⟨retNode, retFields, retIsRet⟩, ⟨⟨sliceNode, sliceFields⟩, ⟨gitems, hgitems, ⟨pNode, pFields⟩, hpNode, y1, hy1, sk, hsk, lim, hlim, hslice⟩, hretNode⟩, hfinal⟩, root1, hr1, rfl⟩ := helab
  cases hpNode; cases hy1; cases hslice; cases hretNode; cases hr1
  simp only [if_true, Except.ok.injEq] at hfinal
  subst hfinal
  exact ⟨gitems, sk, lim, hgitems, hsk, hlim, rfl⟩

/-- **Elaboration correctness for standalone `RETURN items [SKIP s] [LIMIT l]`:**
If a standalone `RETURN` query elaborates to `plan` and evaluates on `embedGraph G`
to `.ok rows`, then `CypherLean.run G plan` returns `some grows` in exact
`Forall2 (OutRowRel G)` correspondence with `rows`. -/
theorem elaboration_correct_return
    (G : PGraph CypherScalar) (params : List (String × Value)) (procs : Procs)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel G r gr → CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr)
    {plan : GraphIR.Plan}
    (helab : elaborate (.mk [.return (.mk false false items [] skip limit)] []) = .ok plan)
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph G, params, procs⟩
      (.mk [.return (.mk false false items [] skip limit)] []) = .ok rows) :
    ∃ grows, CypherLean.run G plan = some grows ∧ Forall2 (OutRowRel G) rows grows := by
  obtain ⟨gitems, sk, lim, hgitems, hsk, hlim, rfl⟩ :=
    elaborate_return_eq items skip limit hnoAgg helab
  unfold Cypher.run at hrun
  change ((evalClause ⟨embedGraph G, params, procs⟩ [[]] (.return (.mk false false items [] skip limit)) >>=
    fun t1 => Except.ok t1) >>= fun r0 => Except.ok r0) = .ok rows at hrun
  simp only [bind_ok, Except.ok.injEq] at hrun
  obtain ⟨r0, ⟨t1, hret, hr0⟩, hr1⟩ := hrun
  subst hr0; subst hr1
  obtain ⟨fs, hfs⟩ := projItems_denote items hgitems
  have hnamesEq := projItems_aliases items hgitems
  have hgnd : (gitems.map (·.alias)).Nodup := hnamesEq ▸ hnd
  change (evalProjection ⟨embedGraph G, params, procs⟩ [[]] (.mk false false items [] skip limit) >>=
    fun ps => pure (ps.map Prod.fst)) = .ok t1 at hret
  simp only [bind_ok, pure_ok] at hret
  obtain ⟨ps, hps, rfl⟩ := hret
  rw [evalProjection_plain _ _ _ _ _ hnoAgg] at hps
  simp only [bind_ok, pure_ok, applyWindow] at hps
  obtain ⟨projected, hproj, skv, hskv, limv, hlimv, rfl⟩ := hps
  have hsk_eq := elabConstNat_skip ⟨embedGraph G, params, procs⟩ skip sk skv hsk hskv
  have hlim_eq := elabConstNat_limit ⟨embedGraph G, params, procs⟩ limit lim limv hlim hlimv
  have hemptyRel : RowRel G [] emptyRow := fun _ _ h => by cases h
  simp only [List.mapM_cons, List.mapM_nil, bind_ok, pure_ok] at hproj
  obtain ⟨p0, ⟨out0, hout0, rfl⟩, prest, hprest, rfl⟩ := hproj
  cases hprest
  have houtRel0 : OutRowRel G out0 (gitems.map fun it => (it.alias, projectRow fs emptyRow it.alias)) :=
    evalItems_rowRel hemptyRel items gitems fs out0 hgitems hfs
      (fun it hit => hcoreItems it hit [] emptyRow hemptyRel) hout0 hgnd
  let proj : List (Cypher.Row × Cypher.Row × Option (List Cypher.Row)) := [(out0, [], none)]
  have hprojRel : Forall2 (fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) gr =>
      OutRowRel G p.1 (gitems.map fun it => (it.alias, gr it.alias)))
      proj ([emptyRow].map (projectRow fs)) :=
    Forall2.cons houtRel0 .nil
  have hwinRel : Forall2 (OutRowRel G)
      (((match limv with | some n => (proj.drop skv).take n | none => proj.drop skv).map
          fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => (p.1, p.2.1)).map Prod.fst)
      ((match lim with | some n => (([emptyRow].map (projectRow fs)).drop (sk.getD 0)).take n | none => ([emptyRow].map (projectRow fs)).drop (sk.getD 0)).map
        fun (x : BRow CypherScalar) => (gitems.map ProjectionItem.alias).map fun f => (f, x f)) := by
    rw [hsk_eq, hlim_eq]
    have hdrop := Forall2.drop skv hprojRel
    cases limv with
    | none =>
      rw [List.map_map]
      exact hdrop.map (f := fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => p.1)
        (g := fun (x : BRow CypherScalar) => (gitems.map ProjectionItem.alias).map fun f => (f, x f))
        (fun p gr h => by simpa [List.map_map, Function.comp_def] using h)
    | some n =>
      rw [List.map_map]
      exact (Forall2.take n hdrop).map (f := fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => p.1)
        (g := fun (x : BRow CypherScalar) => (gitems.map ProjectionItem.alias).map fun f => (f, x f))
        (fun p gr h => by simpa [List.map_map, Function.comp_def] using h)
  cases sk with
  | none =>
    cases lim with
    | none =>
      simp only [Option.getD_none, List.drop_zero] at hwinRel
      refine ⟨_, ?_, hwinRel⟩
      simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs]
    | some l =>
      refine ⟨_, ?_, hwinRel⟩
      simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs]
  | some s =>
    refine ⟨_, ?_, hwinRel⟩
    simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs]; rfl

/-! ## 2. `UNION ALL` Composition Theorem -/

private theorem outRowRel_zip_names (G : PGraph CypherScalar)
    {r : Cypher.Row} {g : List (String × GVal CypherScalar)}
    (h : OutRowRel G r g) {names : List String}
    (hr : r.map Prod.fst = names) :
    OutRowRel G r (names.zip (g.map Prod.snd)) := by
  induction h generalizing names with
  | nil => simp at hr; subst hr; exact .nil
  | @cons a b xs ys hab htail ih =>
    simp only [List.map_cons] at hr
    subst hr
    exact .cons ⟨rfl, hab.2⟩ (ih rfl)

/-- **Elaboration correctness for `q₁ UNION ALL q₂`:**
If both branches `cs₁` and `cs₂` elaborate to `n₁` and `n₂` and satisfy
`runQuery` correspondence (with matching column names `fields`), then
`Query.mk cs₁ [(true, cs₂)]` elaborates to `graphUnion true .byPosition n₁ n₂`
and preserves exact row-for-row `OutRowRel G` correspondence. -/
theorem elaboration_correct_unionAll
    (G : PGraph CypherScalar) (E : Env) (cs₁ cs₂ : List Cypher.Clause)
    (fields : List String)
    {n₁ n₂ : GraphIR.Node}
    (h1 : elabClauses [] .graphOneRow cs₁ = .ok n₁)
    (h2 : elabClauses [] .graphOneRow cs₂ = .ok n₂)
    {r₁ r₂ : List Cypher.Row}
    (heval1 : evalClauses E [[]] cs₁ = .ok r₁)
    (heval2 : evalClauses E [[]] cs₂ = .ok r₂)
    (hnames2 : ∀ r ∈ r₂, r.map Prod.fst = fields)
    {g₁ g₂ : List (List (String × GVal CypherScalar))}
    (hrun1 : runQuery G n₁ = some (fields, g₁))
    (hrun2 : runQuery G n₂ = some (fields, g₂))
    (hrel1 : Forall2 (OutRowRel G) r₁ g₁)
    (hrel2 : Forall2 (OutRowRel G) r₂ g₂) :
    ∃ plan grows,
      elaborate (.mk cs₁ [(true, cs₂)]) = .ok plan ∧
      Cypher.run E (.mk cs₁ [(true, cs₂)]) = .ok (r₁ ++ r₂) ∧
      CypherLean.run G plan = some grows ∧
      Forall2 (OutRowRel G) (r₁ ++ r₂) grows := by
  refine ⟨⟨cypherPolicy, .graphUnion true .byPosition n₁ n₂⟩,
    g₁ ++ g₂.map (fun row => fields.zip (row.map (·.2))), ?_, ?_, ?_, ?_⟩
  · simp [elaborate, elabUnions, h1, h2, bind_ok, pure_ok]
  · unfold Cypher.run
    change (evalClauses E [[]] cs₁ >>= fun r0 =>
      evalClauses E [[]] cs₂ >>= fun r => Except.ok (r0 ++ r)) = .ok (r₁ ++ r₂)
    simp [heval1, heval2, bind_ok]
  · simp [CypherLean.run, policySupported, cypherPolicy, runQuery, hrun1, hrun2]
  · apply Forall2.append hrel1
    have aux : ∀ (xs : List Cypher.Row) (ys : List (List (String × GVal CypherScalar))),
        Forall2 (OutRowRel G) xs ys → (∀ r ∈ xs, r.map Prod.fst = fields) →
        Forall2 (OutRowRel G) xs (ys.map fun row => fields.zip (row.map (·.2))) := by
      intro xs ys h hns
      induction h with
      | nil => exact .nil
      | cons hx _ ih =>
        exact .cons (outRowRel_zip_names G hx (hns _ (by simp)))
          (ih (fun r hr => hns r (List.mem_cons_of_mem _ hr)))
    exact aux r₂ g₂ hrel2 hnames2

/-! ## 3. `UNWIND [e₁, …, eₙ] AS v RETURN items [SKIP s] [LIMIT l]` -/

private theorem rowRel_bindV' {G : PGraph CypherScalar} {r : Cypher.Row} {gr : BRow CypherScalar}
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
        · subst hpx
          have hbeq : (k == p.1) = false := by simp [hkx]
          simp [List.lookup, hbeq, ih]
        · have hne' : (p.1 != x) = true := by simp [hpx]
          simp only [hne', ↓reduceIte, List.cons_append, List.lookup]
          by_cases hpk : k = p.1
          · subst hpk; simp
          · have hbeq : (k == p.1) = false := by simp [hpk]
            simp [hbeq, ih]
    rw [hne] at hlk
    simpa [setB, hkx] using hrel k w hlk

private theorem elabExprList_denote (G : PGraph CypherScalar)
    (params : List (String × Value)) (procs : Procs)
    (es : List Cypher.Expr) {ges : List GraphIR.Expr}
    (helab : elabExprList es = .ok ges)
    {vs : List Value}
    (heval : evalEs ⟨embedGraph G, params, procs⟩ none [] es = .ok vs)
    (hcore : ∀ e ∈ es, CoreExpr G ⟨embedGraph G, params, procs⟩ [] emptyRow e) :
    ∃ fs, denoteAll (α := CypherScalar) ges = some fs ∧
      Forall2 (fun v f => ValRel G v (f emptyRow)) vs fs := by
  induction es generalizing ges vs with
  | nil =>
    simp only [elabExprList, pure_ok, Except.ok.injEq] at helab; subst helab
    simp only [evalEs, pure_ok, Except.ok.injEq] at heval; subst heval
    exact ⟨[], rfl, .nil⟩
  | cons e rest ih =>
    simp only [elabExprList, bind_ok, pure_ok, Except.ok.injEq] at helab
    obtain ⟨ge, hge, grest, hgrest, rfl⟩ := helab
    simp only [evalEs, bind_ok, pure_ok, Except.ok.injEq] at heval
    obtain ⟨v0, hv0, vrest, hvrest, rfl⟩ := heval
    have hempty : RowRel G [] emptyRow := fun _ _ h => by cases h
    obtain ⟨f0, hf0, hvr0⟩ := elabExpr_correct hempty
      (hcore e (List.mem_cons_self ..)) hge hv0
    obtain ⟨frest, hfrest, hvrest'⟩ := ih hgrest hvrest (fun x hx => hcore x (List.mem_cons_of_mem _ hx))
    refine ⟨f0 :: frest, ?_, .cons hvr0 hvrest'⟩
    simp [denoteAll, hf0, hfrest]

private theorem elaborate_unwind_return_eq (es : List Cypher.Expr) (v : String)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false)
    {plan : GraphIR.Plan}
    (helab : elaborate (.mk [.unwind (.list es) v, .return (.mk false false items [] skip limit)] []) = .ok plan) :
    ∃ ges gitems sk lim,
      elabExprList es = .ok ges ∧
      items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems ∧
      elabConstNat "SKIP" skip = .ok sk ∧
      elabConstNat "LIMIT" limit = .ok lim ∧
      plan = ⟨cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (match sk, lim with
          | none, none => .graphProject .replaceScope gitems .propagateError
              (.graphUnwind (.list ges) v false .graphOneRow)
          | s, l => .graphSlice (s.getD 0) l none (.graphProject .replaceScope gitems .propagateError
              (.graphUnwind (.list ges) v false .graphOneRow)))⟩ := by
  simp only [elaborate, elabClauses, elabUnions, elabClause, elabExpr, elabProjection, hnoAgg,
    Bool.false_eq_true, if_false, List.nil_append, List.isEmpty_nil, if_true,
    bind_ok, pure_ok, Except.ok.injEq] at helab
  obtain ⟨root0, ⟨⟨uNode, uScope, uIsRet⟩, ⟨ge, ⟨ges, hges, rfl⟩, huNode⟩, hrest⟩, root1, hr1, rfl⟩ := helab
  cases huNode; cases hr1
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest
  obtain ⟨⟨retNode, retFields, retIsRet⟩,
    ⟨⟨sliceNode, sliceFields⟩,
      ⟨gitems, hgitems, ⟨pNode, pFields⟩, hpNode, y1, hy1, sk, hsk, lim, hlim, hslice⟩,
      hretNode⟩, hfinal⟩ := hrest
  cases hpNode; cases hy1; cases hslice; cases hretNode
  simp only [if_true, Except.ok.injEq] at hfinal
  subst hfinal
  exact ⟨ges, gitems, sk, lim, hges, hgitems, hsk, hlim, rfl⟩

/-- **Elaboration correctness for `UNWIND [e₁, …, eₙ] AS v RETURN items [SKIP s] [LIMIT l]`:**
If an `UNWIND` list literal followed by a plain `RETURN` elaborates to `plan` and
evaluates on `embedGraph G` to `.ok rows`, then `CypherLean.run G plan` returns
`some grows` in exact `Forall2 (OutRowRel G)` correspondence with `rows`. -/
theorem elaboration_correct_unwind_return
    (G : PGraph CypherScalar) (params : List (String × Value)) (procs : Procs)
    (es : List Cypher.Expr) (v : String)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcoreEs : ∀ e ∈ es, CoreExpr G ⟨embedGraph G, params, procs⟩ [] emptyRow e)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel G r gr → CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr)
    {plan : GraphIR.Plan}
    (helab : elaborate (.mk [.unwind (.list es) v, .return (.mk false false items [] skip limit)] []) = .ok plan)
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph G, params, procs⟩
      (.mk [.unwind (.list es) v, .return (.mk false false items [] skip limit)] []) = .ok rows) :
    ∃ grows, CypherLean.run G plan = some grows ∧ Forall2 (OutRowRel G) rows grows := by
  obtain ⟨ges, gitems, sk, lim, hges, hgitems, hsk, hlim, rfl⟩ :=
    elaborate_unwind_return_eq es v items skip limit hnoAgg helab
  unfold Cypher.run at hrun
  change ((evalClause ⟨embedGraph G, params, procs⟩ [[]] (.unwind (.list es) v) >>=
    fun t1 => evalClause ⟨embedGraph G, params, procs⟩ t1 (.return (.mk false false items [] skip limit)) >>=
    fun t2 => Except.ok t2) >>= fun r0 => Except.ok r0) = .ok rows at hrun
  simp only [bind_ok, Except.ok.injEq] at hrun
  obtain ⟨r0, ⟨t1, hunw, ⟨t2, hret, ht2⟩⟩, hr1⟩ := hrun
  subst ht2; subst hr1
  change ((do
    let u0 ← (do
      match ← (do return Value.list (← evalEs ⟨embedGraph G, params, procs⟩ none [] es)) with
      | .null => pure []
      | .list xs => pure (xs.map (Row.bindV [] v))
      | x => pure [Row.bindV [] v x])
    pure [u0]) >>= fun out => pure out.flatten) = .ok t1 at hunw
  simp only [bind_ok, pure_ok, Except.ok.injEq, List.flatten_cons, List.flatten_nil,
    List.append_nil] at hunw
  obtain ⟨out, ⟨u0, ⟨val, ⟨vs, hvs, rfl⟩, hu0⟩, rfl⟩, rfl⟩ := hunw
  simp only [pure_ok, Except.ok.injEq] at hu0
  subst hu0
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hret
  obtain ⟨ufs, hufs, huvs⟩ := elabExprList_denote G params procs es hges hvs hcoreEs
  have hempty : RowRel G [] emptyRow := fun _ _ h => by cases h
  have huRowRel : Forall2 (RowRel G) (vs.map (Row.bindV [] v))
      (ufs.map fun (f : Den CypherScalar) => setB emptyRow v (f emptyRow)) :=
    huvs.map (fun _ _ hv => rowRel_bindV' hempty v hv)
  obtain ⟨fs, hfs⟩ := projItems_denote items hgitems
  have hnamesEq := projItems_aliases items hgitems
  have hgnd : (gitems.map (·.alias)).Nodup := hnamesEq ▸ hnd
  change (evalProjection ⟨embedGraph G, params, procs⟩ (vs.map (Row.bindV [] v))
    (.mk false false items [] skip limit) >>= fun ps => pure (ps.map Prod.fst)) = .ok t2 at hret
  simp only [bind_ok, pure_ok] at hret
  obtain ⟨ps, hps, rfl⟩ := hret
  rw [evalProjection_plain _ _ _ _ _ hnoAgg] at hps
  simp only [bind_ok, pure_ok, applyWindow] at hps
  obtain ⟨projected, hproj, skv, hskv, limv, hlimv, rfl⟩ := hps
  have hsk_eq := elabConstNat_skip ⟨embedGraph G, params, procs⟩ skip sk skv hsk hskv
  have hlim_eq := elabConstNat_limit ⟨embedGraph G, params, procs⟩ limit lim limv hlim hlimv
  have hprojRel : Forall2 (fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) gr =>
      OutRowRel G p.1 (gitems.map fun it => (it.alias, gr it.alias)))
      projected ((ufs.map fun f => setB emptyRow v (f emptyRow)).map (projectRow fs)) := by
    have aux : ∀ (rs : List Cypher.Row) (grs : List (BRow CypherScalar))
        (ps' : List (Cypher.Row × Cypher.Row × Option (List Cypher.Row))),
        Forall2 (RowRel G) rs grs →
        rs.mapM (fun r => do return (← evalItems ⟨embedGraph G, params, procs⟩ none r items, r, none)) = .ok ps' →
        Forall2 (fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) gr =>
          OutRowRel G p.1 (gitems.map fun it => (it.alias, gr it.alias)))
          ps' (grs.map (projectRow fs)) := by
      intro rs grs ps' hrel hm
      induction hrel generalizing ps' with
      | nil =>
        simp only [List.mapM_nil, pure_ok] at hm; subst hm; exact .nil
      | @cons r gr rs' grs' hr htail ih =>
        simp only [List.mapM_cons, bind_ok, pure_ok] at hm
        obtain ⟨p0, ⟨out0, hout0, rfl⟩, prest, hprest, rfl⟩ := hm
        exact .cons
          (evalItems_rowRel hr items gitems fs out0 hgitems hfs
            (fun it hit => hcoreItems it hit r gr hr) hout0 hgnd)
          (ih prest hprest)
    exact aux _ _ projected huRowRel hproj
  have hwinRel : Forall2 (OutRowRel G)
      (((match limv with | some n => (projected.drop skv).take n | none => projected.drop skv).map
          fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => (p.1, p.2.1)).map Prod.fst)
      ((match lim with
        | some n => (((ufs.map fun (f : Den CypherScalar) => setB emptyRow v (f emptyRow)).map (projectRow fs)).drop (sk.getD 0)).take n
        | none => ((ufs.map fun (f : Den CypherScalar) => setB emptyRow v (f emptyRow)).map (projectRow fs)).drop (sk.getD 0)).map
        fun (x : BRow CypherScalar) => (gitems.map ProjectionItem.alias).map fun f => (f, x f)) := by
    rw [hsk_eq, hlim_eq]
    have hdrop := Forall2.drop skv hprojRel
    cases limv with
    | none =>
      rw [List.map_map]
      exact hdrop.map (f := fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => p.1)
        (g := fun (x : BRow CypherScalar) => (gitems.map ProjectionItem.alias).map fun f => (f, x f))
        (fun p gr h => by simpa [List.map_map, Function.comp_def] using h)
    | some n =>
      rw [List.map_map]
      exact (Forall2.take n hdrop).map (f := fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => p.1)
        (g := fun (x : BRow CypherScalar) => (gitems.map ProjectionItem.alias).map fun f => (f, x f))
        (fun p gr h => by simpa [List.map_map, Function.comp_def] using h)
  cases sk with
  | none =>
    cases lim with
    | none =>
      simp only [Option.getD_none, List.drop_zero] at hwinRel
      refine ⟨_, ?_, hwinRel⟩
      simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hufs, hfs]
    | some l =>
      refine ⟨_, ?_, hwinRel⟩
      simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hufs, hfs]
  | some s =>
    refine ⟨_, ?_, hwinRel⟩
    simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hufs, hfs]; rfl

end CypherLean.Elaborate
