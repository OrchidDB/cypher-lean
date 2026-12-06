import CypherLean.Proof.EndToEnd

/-!
# Elaboration and end-to-end correctness for additional openCypher clauses

The clause proofs cover optional node and hop matches, grouping with
`count(*)`, `count(expr)`, and `count(DISTINCT expr)`, plain `WITH`, and
`DISTINCT` up to a permutation of the output rows.
-/

namespace CypherLean.Elaborate

open CypherLean Cypher GraphIR

set_option maxHeartbeats 1200000

private theorem except_bind_pure (x : Except ε α) : (x >>= (pure : α → Except ε α)) = x := by
  cases x <;> rfl

private theorem except_pure_bind (a : α) (f : α → Except ε β) :
    ((pure a : Except ε α) >>= f) = f a := rfl

/-! ## Section 1: Shared Row, Projection, Equivalence, Grouping, and Sort Lemmas -/

theorem rowRel_bindV_mc {G : PGraph CypherScalar} {r : Cypher.Row} {gr : BRow CypherScalar}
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

theorem lookup_bindV_self_mc (r : Cypher.Row) (x : String) (v : Value) :
    (r.bindV x v).lookup x = some v := by
  unfold Row.bindV
  induction r with
  | nil => simp [List.lookup]
  | cons p rest ih =>
    simp only [List.filter_cons]
    by_cases hp : p.1 = x
    · simp [hp, ih]
    · have hne : (p.1 != x) = true := by simp [hp]
      have hbeq : (x == p.1) = false := by simp [Ne.symm hp]
      simp [hne, List.lookup, hbeq, ih]

theorem lookup_bindV_ne_mc (r : Cypher.Row) (x k : String) (v : Value) (hne : k ≠ x) :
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

theorem rowRel_null_foldl {G : PGraph CypherScalar} :
    ∀ (xs : List String) {r : Cypher.Row} {gr : BRow CypherScalar},
      RowRel G r gr →
      RowRel G (xs.foldl (fun row x => row.bindV x .null) r) (merge gr emptyRow xs)
  | [], r, gr, hrel => by
    intro k w hlk
    simp only [List.foldl_nil] at hlk
    simpa [merge] using hrel k w hlk
  | x :: rest, r, gr, hrel => by
    simp only [List.foldl_cons]
    have hstep := rowRel_null_foldl rest (rowRel_bindV_mc hrel x ValRel.null)
    intro k w hlk
    have h1 := hstep k w hlk
    have hEq : merge (setB gr x .null) emptyRow rest k = merge gr emptyRow (x :: rest) k := by
      simp only [merge, setB, emptyRow, List.mem_cons]
      by_cases hk : k ∈ rest
      · simp [hk]
      · by_cases hkx : k = x <;> simp [hk, hkx]
    rwa [hEq] at h1

/-- Direct `RowRel` extraction from `OutRowRel` over mapped field pairs. -/
theorem rowRel_of_outRowRel_fields {G : PGraph CypherScalar} {gr : BRow CypherScalar} :
    ∀ {fields : List String} {out : Cypher.Row},
      OutRowRel G out (fields.map fun f => (f, gr f)) →
      RowRel G out gr
  | [], [], .nil => fun _ _ h => by cases h
  | f :: fs, (k, v) :: rest, .cons ⟨hk, hv⟩ htail => by
    dsimp only at hk hv
    intro x w hlk
    simp only [List.lookup] at hlk
    by_cases hxk : x = k
    · subst hxk
      simp only [beq_self_eq_true, Option.some.injEq] at hlk
      subst hlk
      rw [hk]
      exact hv
    · have hbeq : (x == k) = false := beq_false_of_ne hxk
      rw [hbeq] at hlk
      exact rowRel_of_outRowRel_fields htail x w hlk

theorem outRowRel_fst_eq {G : PGraph CypherScalar} :
    ∀ {out : Cypher.Row} {g : List (String × GVal CypherScalar)},
      OutRowRel G out g → out.map Prod.fst = g.map Prod.fst
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hab htail => by
    simp [hab.1, outRowRel_fst_eq htail]

/-- Reusable correctness theorem for plain (non-aggregating, non-distinct, unordered)
`RETURN items [SKIP skip] [LIMIT limit]` on top of any clause prefix whose result
rows correspond under `Forall2 (RowRel G)`. -/
theorem plainReturn_correct
    (G : PGraph CypherScalar) (params : List (String × Value)) (procs : Procs)
    {baseNode : GraphIR.Node} {t : List Cypher.Row} {grs : List (BRow CypherScalar)}
    (hbaseEval : eval G baseNode emptyRow = some grs)
    (hbaseRel : Forall2 (RowRel G) t grs)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel G r gr → CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr)
    {gitems : List ProjectionItem} {sk lim : Option Nat}
    (hgitems : items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gitems)
    (hsk : elabConstNat "SKIP" skip = .ok sk)
    (hlim : elabConstNat "LIMIT" limit = .ok lim)
    {rows : List Cypher.Row}
    (hret : evalClause ⟨embedGraph G, params, procs⟩ t (.return (.mk false false items [] skip limit)) = .ok rows) :
    ∃ grows,
      CypherLean.run G ⟨cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (match sk, lim with
          | none, none => .graphProject .replaceScope gitems .propagateError baseNode
          | s, l => .graphSlice (s.getD 0) l none (.graphProject .replaceScope gitems .propagateError baseNode))⟩ = some grows ∧
      Forall2 (OutRowRel G) rows grows := by
  obtain ⟨fs, hfs⟩ := projItems_denote items hgitems
  have hnamesEq := projItems_aliases items hgitems
  have hgnd : (gitems.map (·.alias)).Nodup := hnamesEq ▸ hnd
  change (evalProjection ⟨embedGraph G, params, procs⟩ t (.mk false false items [] skip limit) >>=
    fun ps => pure (ps.map Prod.fst)) = .ok rows at hret
  simp only [bind_ok, pure_ok] at hret
  obtain ⟨ps, hps, rfl⟩ := hret
  rw [evalProjection_plain _ _ _ _ _ hnoAgg] at hps
  simp only [bind_ok, pure_ok, applyWindow] at hps
  obtain ⟨projected, hproj, skv, hskv, limv, hlimv, rfl⟩ := hps
  have hsk_eq := elabConstNat_skip ⟨embedGraph G, params, procs⟩ skip sk skv hsk hskv
  have hlim_eq := elabConstNat_limit ⟨embedGraph G, params, procs⟩ limit lim limv hlim hlimv
  have hprojRel : Forall2 (fun p gr => OutRowRel G p.1 (gitems.map fun it => (it.alias, gr it.alias)))
      projected (grs.map (projectRow fs)) := by
    clear hbaseEval hskv hlimv hsk_eq hlim_eq
    induction hbaseRel generalizing projected with
    | nil =>
      simp only [List.mapM_nil, pure_ok] at hproj; subst hproj; exact .nil
    | @cons r gr rs' grs' hr htail ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hproj
      obtain ⟨p0, ⟨out0, hout0, rfl⟩, prest, hprest, rfl⟩ := hproj
      exact .cons
        (evalItems_rowRel hr items gitems fs out0 hgitems hfs
          (fun it hit => hcoreItems it hit r gr hr) hout0 hgnd)
        (ih prest hprest)
  have hwinRel : Forall2 (OutRowRel G)
      (((match limv with | some n => (projected.drop skv).take n | none => projected.drop skv).map
          fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => (p.1, p.2.1)).map Prod.fst)
      ((match lim with
        | some n => ((grs.map (projectRow fs)).drop (sk.getD 0)).take n
        | none => (grs.map (projectRow fs)).drop (sk.getD 0)).map
        fun (x : BRow CypherScalar) => (gitems.map ProjectionItem.alias).map fun f => (f, x f)) := by
    rw [hsk_eq, hlim_eq]
    have hdrop := Forall2.drop skv hprojRel
    have htake : Forall2 (fun p gr => OutRowRel G p.1 (gitems.map fun it => (it.alias, gr it.alias)))
        (match limv with | some n => (projected.drop skv).take n | none => projected.drop skv)
        (match limv with | some n => ((grs.map (projectRow fs)).drop skv).take n | none => (grs.map (projectRow fs)).drop skv) := by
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
      simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs, hbaseEval]
    | some l =>
      refine ⟨_, ?_, hwinRel⟩
      simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs, hbaseEval]
  | some s =>
    refine ⟨_, ?_, hwinRel⟩
    cases lim <;> simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs, hbaseEval]

/-- Syntactic variable-scope predicate: every variable referenced by an expression
belongs to `allowed`. Used for `WITH ... WHERE` and `ORDER BY` scope agreement
between `out ++ src` and `out`. -/
inductive OnlyVars (allowed : List String) : Cypher.Expr → Prop where
  | lit (l : Cypher.Literal) : OnlyVars allowed (.lit l)
  | var {x : String} : x ∈ allowed → OnlyVars allowed (.var x)
  | prop {x k : String} : x ∈ allowed → OnlyVars allowed (.prop (.var x) k)
  | not {e} : OnlyVars allowed e → OnlyVars allowed (.not e)
  | pos {e} : OnlyVars allowed e → OnlyVars allowed (.pos e)
  | and {a b} : OnlyVars allowed a → OnlyVars allowed b → OnlyVars allowed (.and a b)
  | or {a b} : OnlyVars allowed a → OnlyVars allowed b → OnlyVars allowed (.or a b)
  | xor {a b} : OnlyVars allowed a → OnlyVars allowed b → OnlyVars allowed (.xor a b)
  | isNull {e} : OnlyVars allowed e → OnlyVars allowed (.isNull e)
  | isNotNull {e} : OnlyVars allowed e → OnlyVars allowed (.isNotNull e)
  | cmpSingle {a b : Cypher.Expr} {op : Cypher.CmpOp} :
      OnlyVars allowed a → OnlyVars allowed b → OnlyVars allowed (.cmp a [(op, b)])

private theorem lookup_append_of_mem_fst {out src : Cypher.Row} {x : String}
    (hx : x ∈ out.map Prod.fst) :
    (out ++ src).lookup x = out.lookup x := by
  induction out with
  | nil => simp at hx
  | cons p rest ih =>
    simp only [List.map_cons, List.mem_cons] at hx
    simp only [List.cons_append, List.lookup]
    by_cases hxp : x = p.1
    · subst hxp; simp
    · have hbeq : (x == p.1) = false := beq_false_of_ne hxp
      rw [hbeq]
      rcases hx with rfl | hx'
      · exact absurd rfl hxp
      · exact ih hx'

theorem evalE_append_of_onlyVars (E : Env) (out src : Cypher.Row) {e : Cypher.Expr}
    (h : OnlyVars (out.map Prod.fst) e) :
    evalE (m := Result) E none (out ++ src) e = evalE (m := Result) E none out e := by
  induction h with
  | lit _ => rfl
  | var hx =>
    change (match (out ++ src).lookup _ with | some v => pure v | none => throw _) =
      (match out.lookup _ with | some v => pure v | none => throw _)
    rw [lookup_append_of_mem_fst hx]
  | prop hx =>
    change ((match (out ++ src).lookup _ with | some v => pure v | none => throw _) >>= fun t => propOf E.G t _) =
      ((match out.lookup _ with | some v => pure v | none => throw _) >>= fun t => propOf E.G t _)
    rw [lookup_append_of_mem_fst hx]
  | not _ ih =>
    change (evalE E none (out ++ src) _ >>= fun a => Value.truth a >>= fun t => pure (Value.ofTruth (Value.not3 t))) =
      (evalE E none out _ >>= fun a => Value.truth a >>= fun t => pure (Value.ofTruth (Value.not3 t)))
    rw [ih]
  | pos _ ih =>
    change (evalE E none (out ++ src) _ >>= fun v => if v.isNumber || v.isNull then pure v else throw _) =
      (evalE E none out _ >>= fun v => if v.isNumber || v.isNull then pure v else throw _)
    rw [ih]
  | and _ _ iha ihb =>
    change (evalE E none (out ++ src) _ >>= fun a => Value.truth a >>= fun x =>
        evalE E none (out ++ src) _ >>= fun b => Value.truth b >>= fun y => pure (Value.ofTruth (Value.and3 x y))) =
      (evalE E none out _ >>= fun a => Value.truth a >>= fun x =>
        evalE E none out _ >>= fun b => Value.truth b >>= fun y => pure (Value.ofTruth (Value.and3 x y)))
    rw [iha, ihb]
  | or _ _ iha ihb =>
    change (evalE E none (out ++ src) _ >>= fun a => Value.truth a >>= fun x =>
        evalE E none (out ++ src) _ >>= fun b => Value.truth b >>= fun y => pure (Value.ofTruth (Value.or3 x y))) =
      (evalE E none out _ >>= fun a => Value.truth a >>= fun x =>
        evalE E none out _ >>= fun b => Value.truth b >>= fun y => pure (Value.ofTruth (Value.or3 x y)))
    rw [iha, ihb]
  | xor _ _ iha ihb =>
    change (evalE E none (out ++ src) _ >>= fun a => Value.truth a >>= fun x =>
        evalE E none (out ++ src) _ >>= fun b => Value.truth b >>= fun y => pure (Value.ofTruth (Value.xor3 x y))) =
      (evalE E none out _ >>= fun a => Value.truth a >>= fun x =>
        evalE E none out _ >>= fun b => Value.truth b >>= fun y => pure (Value.ofTruth (Value.xor3 x y)))
    rw [iha, ihb]
  | isNull _ ih =>
    change (evalE E none (out ++ src) _ >>= fun v => pure (Value.bool (Value.isNull v))) =
      (evalE E none out _ >>= fun v => pure (Value.bool (Value.isNull v)))
    rw [ih]
  | isNotNull _ ih =>
    change (evalE E none (out ++ src) _ >>= fun v => pure (Value.bool (!Value.isNull v))) =
      (evalE E none out _ >>= fun v => pure (Value.bool (!Value.isNull v)))
    rw [ih]
  | cmpSingle _ _ iha ihb =>
    change (evalE E none (out ++ src) _ >>= fun v =>
        (evalE E none (out ++ src) _ >>= fun w => pure (Value.and3 (some true) (Value.cmpOp _ v w))) >>=
        fun t => pure (Value.ofTruth t)) =
      (evalE E none out _ >>= fun v =>
        (evalE E none out _ >>= fun w => pure (Value.and3 (some true) (Value.cmpOp _ v w))) >>=
        fun t => pure (Value.ofTruth t))
    rw [iha, ihb]

/-! ### Exact Value Equivalence (`ExactEquivVal`) for `GROUP BY` and `DISTINCT` -/

/-- Values whose Cypher equivalence (`Value.equiv`) coincides identically with
structural equality (`=`) in `GVal CypherScalar` (no float `-0.0`/`NaN`/int-vs-float
coalescing, no list/map structural recursion). -/
inductive ExactEquivVal : Value → Prop where
  | null : ExactEquivVal .null
  | bool (b : Bool) : ExactEquivVal (.bool b)
  | int (i : Int) : ExactEquivVal (.int i)
  | string (s : String) : ExactEquivVal (.string s)
  | node (i : Nat) : ExactEquivVal (.node i)

theorem uniqueNodeKeys_nodes_nodup {G : PGraph CypherScalar} (hu : G.UniqueNodeKeys) :
    G.nodes.Nodup := by
  exact hu.2.imp fun {a b} h hab => h (congrArg GNode.label hab) (congrArg GNode.key hab)

theorem getElem?_inj_of_nodup {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} {x : α} (hi : xs[i]? = some x) (hj : xs[j]? = some x) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      simp at hi; subst hi
      cases j with
      | zero => rfl
      | succ j' =>
        simp at hj
        exact absurd (List.mem_of_getElem? hj) hnd.1
    | succ i' =>
      simp at hi
      cases j with
      | zero =>
        simp at hj; subst hj
        exact absurd (List.mem_of_getElem? hi) hnd.1
      | succ j' =>
        simp at hj
        exact congrArg Nat.succ (ih hnd.2 hi hj)

private theorem valRel_inv_null {G : PGraph CypherScalar} {g : GVal CypherScalar}
    (h : ValRel G .null g) : g = .null := by
  generalize hv : Value.null = v at h
  cases h with
  | null => rfl
  | @scalar s => cases s <;> simp [ofCypherScalar] at hv
  | _ => cases hv

private theorem valRel_inv_bool {G : PGraph CypherScalar} {b : Bool} {g : GVal CypherScalar}
    (h : ValRel G (.bool b) g) : g = .scalar (.bool b) := by
  generalize hv : Value.bool b = v at h
  cases h with
  | @scalar s =>
    cases s <;> simp [ofCypherScalar] at hv
    subst hv; rfl
  | _ => cases hv

private theorem valRel_inv_int {G : PGraph CypherScalar} {i : Int} {g : GVal CypherScalar}
    (h : ValRel G (.int i) g) : g = .scalar (.int i) := by
  generalize hv : Value.int i = v at h
  cases h with
  | @scalar s =>
    cases s <;> simp [ofCypherScalar] at hv
    subst hv; rfl
  | _ => cases hv

private theorem valRel_inv_string {G : PGraph CypherScalar} {t : String} {g : GVal CypherScalar}
    (h : ValRel G (.string t) g) : g = .scalar (.string t) := by
  generalize hv : Value.string t = v at h
  cases h with
  | @scalar s =>
    cases s <;> simp [ofCypherScalar] at hv
    subst hv; rfl
  | _ => cases hv

private theorem valRel_inv_node {G : PGraph CypherScalar} {i : Nat} {g : GVal CypherScalar}
    (h : ValRel G (.node i) g) : ∃ n, G.nodes[i]? = some n ∧ g = .node n := by
  generalize hv : Value.node i = v at h
  cases h with
  | @scalar s => cases s <;> simp [ofCypherScalar] at hv
  | @node j n hn => cases hv; exact ⟨n, hn, rfl⟩
  | _ => cases hv

theorem ValRel.equiv_eq_decide {G : PGraph CypherScalar} (hnd : G.nodes.Nodup)
    {v₁ v₂ : Value} {g₁ g₂ : GVal CypherScalar}
    (h₁ : ValRel G v₁ g₁) (h₂ : ValRel G v₂ g₂)
    (he₁ : ExactEquivVal v₁) (he₂ : ExactEquivVal v₂) :
    Value.equiv v₁ v₂ = decide (g₁ = g₂) := by
  cases he₁ with
  | null =>
    have hg₁ := valRel_inv_null h₁; subst hg₁
    cases he₂ with
    | null => rw [valRel_inv_null h₂]; simp [Value.equiv]
    | bool _ => rw [valRel_inv_bool h₂]; simp [Value.equiv, Value.eq3]
    | int _ => rw [valRel_inv_int h₂]; simp [Value.equiv, Value.eq3]
    | string _ => rw [valRel_inv_string h₂]; simp [Value.equiv, Value.eq3]
    | node _ => obtain ⟨_, _, rfl⟩ := valRel_inv_node h₂; simp [Value.equiv, Value.eq3]
  | bool b₁ =>
    have hg₁ := valRel_inv_bool h₁; subst hg₁
    cases he₂ with
    | null => rw [valRel_inv_null h₂]; simp [Value.equiv, Value.eq3]
    | bool b₂ =>
      rw [valRel_inv_bool h₂]
      by_cases h : b₁ = b₂ <;> simp [Value.equiv, Value.eq3, h]
    | int _ => rw [valRel_inv_int h₂]; simp [Value.equiv, Value.eq3, Value.isNumber]
    | string _ => rw [valRel_inv_string h₂]; simp [Value.equiv, Value.eq3, Value.isNumber]
    | node _ => obtain ⟨_, _, rfl⟩ := valRel_inv_node h₂; simp [Value.equiv, Value.eq3, Value.isNumber]
  | int i₁ =>
    have hg₁ := valRel_inv_int h₁; subst hg₁
    cases he₂ with
    | null => rw [valRel_inv_null h₂]; simp [Value.equiv, Value.eq3]
    | bool _ => rw [valRel_inv_bool h₂]; simp [Value.equiv, Value.eq3, Value.isNumber]
    | int i₂ =>
      rw [valRel_inv_int h₂]
      by_cases h : i₁ = i₂
      · subst h
        have hcmp : compare i₁ i₁ = Ordering.eq := by simp [compare, compareOfLessAndEq]
        simp [Value.equiv, Value.eq3, Value.isNumber, Value.cmpNum, hcmp, Option.orElse]
      · simp only [Value.equiv, Value.eq3, Value.isNumber, Bool.and_self, ↓reduceIte,
          Value.cmpNum, Option.orElse, Option.map_some, decide_eq_false_iff_not,
          GVal.scalar.injEq, CypherScalar.int.injEq, h, not_false_eq_true]
        have hcmp : (compare i₁ i₂ == Ordering.eq) = false := by
          simp only [compare, compareOfLessAndEq]
          by_cases hlt : i₁ < i₂
          · simp [hlt]
          · simp [hlt, h]
        simp [hcmp]
    | string _ => rw [valRel_inv_string h₂]; simp [Value.equiv, Value.eq3, Value.isNumber]
    | node _ => obtain ⟨_, _, rfl⟩ := valRel_inv_node h₂; simp [Value.equiv, Value.eq3, Value.isNumber]
  | string t₁ =>
    have hg₁ := valRel_inv_string h₁; subst hg₁
    cases he₂ with
    | null => rw [valRel_inv_null h₂]; simp [Value.equiv, Value.eq3]
    | bool _ => rw [valRel_inv_bool h₂]; simp [Value.equiv, Value.eq3, Value.isNumber]
    | int _ => rw [valRel_inv_int h₂]; simp [Value.equiv, Value.eq3, Value.isNumber]
    | string t₂ =>
      rw [valRel_inv_string h₂]
      by_cases h : t₁ = t₂ <;> simp [Value.equiv, Value.eq3, h]
    | node _ => obtain ⟨_, _, rfl⟩ := valRel_inv_node h₂; simp [Value.equiv, Value.eq3, Value.isNumber]
  | node i₁ =>
    obtain ⟨n₁, hn₁, rfl⟩ := valRel_inv_node h₁
    cases he₂ with
    | null => rw [valRel_inv_null h₂]; simp [Value.equiv, Value.eq3]
    | bool _ => rw [valRel_inv_bool h₂]; simp [Value.equiv, Value.eq3, Value.isNumber]
    | int _ => rw [valRel_inv_int h₂]; simp [Value.equiv, Value.eq3, Value.isNumber]
    | string _ => rw [valRel_inv_string h₂]; simp [Value.equiv, Value.eq3, Value.isNumber]
    | node i₂ =>
      obtain ⟨n₂, hn₂, rfl⟩ := valRel_inv_node h₂
      simp only [Value.equiv, Value.eq3, Option.some.injEq, GVal.node.injEq]
      by_cases hij : i₁ = i₂
      · subst hij; rw [hn₁] at hn₂; cases hn₂; simp
      · have hne : n₁ ≠ n₂ := fun heq => by subst heq; exact hij (getElem?_inj_of_nodup hnd hn₁ hn₂)
        simp [hij, hne]

private theorem decide_and_eq (p q : Prop) [Decidable p] [Decidable q] :
    (decide p && decide q) = decide (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem Forall2_equivList_eq_decide {G : PGraph CypherScalar} (hnd : G.nodes.Nodup) :
    ∀ {vs₁ vs₂ : List Value} {gs₁ gs₂ : List (GVal CypherScalar)},
      Forall2 (ValRel G) vs₁ gs₁ →
      Forall2 (ValRel G) vs₂ gs₂ →
      (∀ v ∈ vs₁, ExactEquivVal v) →
      (∀ v ∈ vs₂, ExactEquivVal v) →
      Value.equivList vs₁ vs₂ = decide (gs₁ = gs₂)
  | [], [], [], [], .nil, .nil, _, _ => rfl
  | [], _ :: _, [], _ :: _, .nil, .cons _ _, _, _ => rfl
  | _ :: _, [], _ :: _, [], .cons _ _, .nil, _, _ => rfl
  | v₁ :: vs₁, v₂ :: vs₂, g₁ :: gs₁, g₂ :: gs₂, .cons hv₁ ht₁, .cons hv₂ ht₂, he₁, he₂ => by
    simp only [Value.equivList, List.cons.injEq]
    rw [ValRel.equiv_eq_decide hnd hv₁ hv₂ (he₁ v₁ (by simp)) (he₂ v₂ (by simp)),
      Forall2_equivList_eq_decide hnd ht₁ ht₂
        (fun v hv => he₁ v (by simp [hv])) (fun v hv => he₂ v (by simp [hv])),
      decide_and_eq]

theorem OutRowRel.rowEquiv_eq_decide {G : PGraph CypherScalar} (hnd : G.nodes.Nodup)
    {r₁ r₂ : Cypher.Row} {g₁ g₂ : List (String × GVal CypherScalar)}
    (h₁ : OutRowRel G r₁ g₁) (h₂ : OutRowRel G r₂ g₂)
    (hnames : g₁.map Prod.fst = g₂.map Prod.fst)
    (he₁ : ∀ p ∈ r₁, ExactEquivVal p.2) (he₂ : ∀ p ∈ r₂, ExactEquivVal p.2) :
    Cypher.rowEquiv r₁ r₂ = decide (g₁.map Prod.snd = g₂.map Prod.snd) := by
  have hlen1 := Forall2.length h₁
  have hlen2 := Forall2.length h₂
  have hlenEq : g₁.length = g₂.length := by
    have := congrArg List.length hnames
    simpa using this
  unfold Cypher.rowEquiv
  have hlenR : (r₁.length == r₂.length) = true := by
    simp [hlen1, hlen2, hlenEq]
  rw [hlenR, Bool.true_and]
  clear hlen1 hlen2 hlenEq hlenR
  induction h₁ generalizing r₂ g₂ with
  | nil =>
    cases h₂ with
    | nil => rfl
    | cons _ _ => simp at hnames
  | @cons a₁ b₁ rs₁ gs₁ hab₁ ht₁ ih =>
    cases h₂ with
    | nil => simp at hnames
    | @cons a₂ b₂ rs₂ gs₂ hab₂ ht₂ =>
      simp only [List.map_cons, List.cons.injEq] at hnames
      simp only [List.zip_cons_cons, List.all_cons, List.map_cons, List.cons.injEq]
      have hnameEq : (a₁.1 == a₂.1) = true := by
        simp [hab₁.1, hab₂.1, hnames.1]
      rw [hnameEq, Bool.true_and,
        ValRel.equiv_eq_decide hnd hab₁.2 hab₂.2 (he₁ a₁ (by simp)) (he₂ a₂ (by simp)),
        ih ht₂ hnames.2 (fun p hp => he₁ p (by simp [hp])) (fun p hp => he₂ p (by simp [hp])),
        decide_and_eq]

/-! ### `Cypher.distinctBy` ↔ `CypherLean.uniqueBy` Permutation Equivalence -/

private theorem distinctBy_foldl_eq {α : Type} (eqv : α → α → Bool) :
    ∀ (xs acc : List α),
      xs.foldl (fun acc x => if acc.any (eqv · x) then acc else acc ++ [x]) acc =
      acc ++ (xs.filter fun x => !acc.any (eqv · x)).foldl
        (fun acc x => if acc.any (eqv · x) then acc else acc ++ [x]) []
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    cases h : acc.any (eqv · x) with
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact distinctBy_foldl_eq eqv xs acc
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [distinctBy_foldl_eq eqv xs (acc ++ [x])]
      rw [List.foldl_cons]
      simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [distinctBy_foldl_eq eqv (xs.filter fun y => !acc.any (eqv · y)) [x]]
      rw [List.append_assoc, List.singleton_append]
      congr 2
      change _ = (List.filter _ _).foldl _ []
      congr 1
      rw [List.filter_filter]
      apply List.filter_congr
      intro y _
      have ha : (acc ++ [x]).any (eqv · y) = (acc.any (eqv · y) || eqv x y) := by
        rw [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      have hb : [x].any (eqv · y) = eqv x y := by
        rw [List.any_cons, List.any_nil, Bool.or_false]
      rw [ha, hb]
      cases acc.any (eqv · y) <;> cases eqv x y <;> rfl
termination_by xs => xs.length
decreasing_by
  all_goals simp_wf
  all_goals try exact Nat.lt_succ_self _
  all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem distinctBy_cons {α : Type} (eqv : α → α → Bool) (x : α) (xs : List α) :
    distinctBy eqv (x :: xs) = x :: distinctBy eqv (xs.filter fun y => !eqv x y) := by
  unfold distinctBy
  rw [List.foldl_cons]
  simp only [List.any_nil, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  rw [distinctBy_foldl_eq eqv xs [x]]
  simp

private theorem count_eq_one_of_nodup_mem {β : Type} [DecidableEq β] {l : List β} {a : β}
    (hnd : l.Nodup) (hmem : a ∈ l) : l.count a = 1 := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.count_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · simp [List.count_eq_zero.mpr hnd.1]
    · have hne : x ≠ a := fun h => hnd.1 (h ▸ hmem')
      simp [hne, ih hnd.2 hmem']

private theorem uniqueBy_id_filter_ne_perm {β : Type} [DecidableEq β] (y : β) (ys : List β)
    (hmem : y ∈ ys) :
    (y :: uniqueBy id (ys.filter fun z => !decide (z = y))).Perm (uniqueBy id ys) := by
  have hnd1 : (y :: uniqueBy id (ys.filter fun z => !decide (z = y))).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, uniqueBy_id_nodup _⟩
    rw [mem_uniqueBy_id, List.mem_filter]
    simp
  have hnd2 : (uniqueBy id ys).Nodup := uniqueBy_id_nodup ys
  rw [List.perm_iff_count]
  intro a
  by_cases ha : a ∈ y :: uniqueBy id (ys.filter fun z => !decide (z = y))
  · have ha2 : a ∈ uniqueBy id ys := by
      rw [mem_uniqueBy_id]
      simp only [List.mem_cons, mem_uniqueBy_id, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not] at ha
      rcases ha with rfl | ⟨hz, _⟩
      · exact hmem
      · exact hz
    rw [count_eq_one_of_nodup_mem hnd1 ha, count_eq_one_of_nodup_mem hnd2 ha2]
  · have ha2 : a ∉ uniqueBy id ys := by
      intro hmem2
      apply ha
      rw [mem_uniqueBy_id] at hmem2
      simp only [List.mem_cons, mem_uniqueBy_id, List.mem_filter, Bool.not_eq_true',
        decide_eq_false_iff_not]
      by_cases hay : a = y
      · exact Or.inl hay
      · exact Or.inr ⟨hmem2, hay⟩
    rw [List.count_eq_zero.mpr ha, List.count_eq_zero.mpr ha2]

/-- `Cypher.distinctBy` (first-occurrence deduplication) and `CypherLean.uniqueBy id`
(last-occurrence deduplication) yield permutation-equivalent lists under any
correspondence `R` where `eqv` agrees with `=`. -/
theorem distinctBy_perm_uniqueBy_id {α β : Type} [DecidableEq β]
    {R : α → β → Prop} {eqv : α → α → Bool}
    (heqv : ∀ a b c d, R a b → R c d → eqv a c = decide (b = d)) :
    ∀ {xs : List α} {ys : List β},
      Forall2 R xs ys →
      ∃ ys', ys'.Perm (uniqueBy id ys) ∧ Forall2 R (distinctBy eqv xs) ys' := by
  have aux : ∀ (n : Nat) (xs : List α) (ys : List β),
      xs.length ≤ n → Forall2 R xs ys →
      ∃ ys', ys'.Perm (uniqueBy id ys) ∧ Forall2 R (distinctBy eqv xs) ys' := by
    intro n
    induction n with
    | zero =>
      intro xs ys hlen hrel
      cases hrel with
      | nil => exact ⟨[], .nil, .nil⟩
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs ys hlen hrel
      cases hrel with
      | nil => exact ⟨[], .nil, .nil⟩
      | @cons x y xs' ys' hxy htail =>
        rw [distinctBy_cons]
        have hfilt : Forall2 R (xs'.filter fun z => !eqv x z) (ys'.filter fun w => !decide (w = y)) :=
          htail.filter (fun a b hab => by
            rw [heqv x y a b hxy hab]
            by_cases hby : y = b <;> simp [hby, eq_comm])
        have hlt : (xs'.filter fun z => !eqv x z).length ≤ m := by
          have h1 := List.length_filter_le (fun z => !eqv x z) xs'
          simp only [List.length_cons] at hlen; omega
        obtain ⟨zs, hzsPerm, hzsRel⟩ := ih _ _ hlt hfilt
        refine ⟨y :: zs, ?_, .cons hxy hzsRel⟩
        simp only [uniqueBy, id_eq]
        by_cases hany : ys'.any (fun w => decide (w = y)) = true
        · rw [if_pos hany]
          have hmem : y ∈ ys' := by
            simp only [List.any_eq_true, decide_eq_true_eq] at hany
            obtain ⟨w, hw, rfl⟩ := hany; exact hw
          exact (hzsPerm.cons y).trans (uniqueBy_id_filter_ne_perm y ys' hmem)
        · rw [if_neg hany]
          have hfiltEq : ys'.filter (fun w => !decide (w = y)) = ys' := by
            apply List.filter_eq_self.mpr
            intro w hw
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            intro hwy; subst hwy
            exact hany (List.any_eq_true.mpr ⟨w, hw, by simp⟩)
          rw [hfiltEq] at hzsPerm
          exact hzsPerm.cons y
  intro xs ys h
  exact aux xs.length xs ys (Nat.le_refl _) h

theorem distinctBy_length_eq_uniqueBy_id {α β : Type} [DecidableEq β]
    {R : α → β → Prop} {eqv : α → α → Bool}
    (heqv : ∀ a b c d, R a b → R c d → eqv a c = decide (b = d))
    {xs : List α} {ys : List β} (h : Forall2 R xs ys) :
    (distinctBy eqv xs).length = (uniqueBy id ys).length := by
  obtain ⟨ys', hperm, hrel⟩ := distinctBy_perm_uniqueBy_id heqv h
  rw [Forall2.length hrel, hperm.length_eq]

/-! ### `Cypher.groupBy` ↔ `CypherLean.groupBy` Exact Order Correspondence -/

private theorem findIdx?_cons_eq {α : Type} (p : α → Bool) (a : α) (as : List α) :
    (a :: as).findIdx? p = if p a then some 0 else (as.findIdx? p).map (· + 1) := by
  have hgo : ∀ (k : Nat) (l : List α),
      List.findIdx?.go p l (k + 1) = (List.findIdx?.go p l k).map (· + 1) := by
    intro k l
    induction l generalizing k with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.findIdx?.go]
      cases p x <;> simp [ih]
  simp only [List.findIdx?, List.findIdx?.go]
  cases p a <;> simp [hgo 0 as]

private theorem groupBy_step_cons {α β : Type} (eq : α → α → Bool) (k₀ : α) (ys : List β)
    (rest : List (α × List β)) (xs : List (α × β)) :
    let step := fun (acc : List (α × List β)) (p : α × β) =>
      match acc.findIdx? (fun g => eq g.1 p.1) with
      | some i => acc.modify i (fun g => (g.1, g.2 ++ [p.2]))
      | none => acc ++ [(p.1, [p.2])]
    xs.foldl step ((k₀, ys) :: rest) =
      (k₀, ys ++ (xs.filter (fun p => eq k₀ p.1)).map Prod.snd) ::
        (xs.filter (fun p => !eq k₀ p.1)).foldl step rest := by
  induction xs generalizing ys rest with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.filter_cons, findIdx?_cons_eq]
    cases heq : eq k₀ x.1 with
    | true =>
      simp only [↓reduceIte, List.map_cons, Bool.not_true, Bool.false_eq_true]
      have hmod0 : ((k₀, ys) :: rest).modify 0 (fun g => (g.1, g.2 ++ [x.2])) = (k₀, ys ++ [x.2]) :: rest := rfl
      rw [hmod0, ih (ys ++ [x.2]) rest]
      simp [List.append_assoc]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.foldl_cons]
      cases hfind : rest.findIdx? (fun g => eq g.1 x.1) with
      | none =>
        simp only [Option.map_none, List.cons_append]
        exact ih ys (rest ++ [(x.1, [x.2])])
      | some j =>
        change (List.foldl
            (fun acc p =>
              match acc.findIdx? (fun g => eq g.1 p.1) with
              | some i => acc.modify i fun g => (g.1, g.2 ++ [p.2])
              | none => acc ++ [(p.1, [p.2])])
            ((k₀, ys) :: rest.modify j fun g => (g.1, g.2 ++ [x.2])) xs) = _
        exact ih ys (rest.modify j fun g => (g.1, g.2 ++ [x.2]))

theorem cypher_groupBy_cons {β : Type} (k₀ : List Value) (x₀ : β) (xs : List (List Value × β)) :
    Cypher.groupBy ((k₀, x₀) :: xs) =
      (k₀, x₀ :: (xs.filter (fun p => Value.equivList k₀ p.1)).map Prod.snd) ::
        Cypher.groupBy (xs.filter (fun p => !Value.equivList k₀ p.1)) := by
  unfold Cypher.groupBy
  rw [List.foldl_cons]
  simp only [List.findIdx?_nil, List.nil_append]
  have h := groupBy_step_cons Value.equivList k₀ [x₀] [] xs
  simpa using h

theorem cypher_groupBy_rel {β γ κ : Type} [DecidableEq κ]
    {R : β → γ → Prop} {K : List Value → κ → Prop} {gk : γ → κ}
    (heq : ∀ k₁ k₂ g₁ g₂, K k₁ g₁ → K k₂ g₂ → Value.equivList k₁ k₂ = decide (g₁ = g₂)) :
    ∀ {xs : List (List Value × β)} {ys : List γ},
      Forall2 (fun p y => K p.1 (gk y) ∧ R p.2 y) xs ys →
      Forall2 (fun cg gg =>
        (match gg with | g0 :: _ => K cg.1 (gk g0) | [] => False) ∧
        Forall2 R cg.2 gg)
        (Cypher.groupBy xs) (CypherLean.groupBy gk ys) := by
  have aux : ∀ (n : Nat) (xs : List (List Value × β)) (ys : List γ),
      xs.length ≤ n →
      Forall2 (fun p y => K p.1 (gk y) ∧ R p.2 y) xs ys →
      Forall2 (fun cg gg =>
        (match gg with | g0 :: _ => K cg.1 (gk g0) | [] => False) ∧
        Forall2 R cg.2 gg)
        (Cypher.groupBy xs) (CypherLean.groupBy gk ys) := by
    intro n
    induction n with
    | zero =>
      intro xs ys hlen hrel
      cases hrel with
      | nil => simp [Cypher.groupBy, CypherLean.groupBy]; exact .nil
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs ys hlen hrel
      cases hrel with
      | nil => simp [Cypher.groupBy, CypherLean.groupBy]; exact .nil
      | @cons p y xs' ys' hp htail =>
        obtain ⟨hpk, hpr⟩ := hp
        rcases p with ⟨k₀, x₀⟩
        rw [cypher_groupBy_cons]
        simp only [CypherLean.groupBy]
        have hsame : Forall2 (fun q z => K q.1 (gk z) ∧ R q.2 z)
            (xs'.filter fun q => Value.equivList k₀ q.1)
            (ys'.filter fun z => decide (gk z = gk y)) :=
          htail.filter (fun q z ⟨hqk, _⟩ => by
            rw [heq k₀ q.1 (gk y) (gk z) hpk hqk]
            by_cases hgy : gk y = gk z <;> simp [hgy, eq_comm])
        have hdiff : Forall2 (fun q z => K q.1 (gk z) ∧ R q.2 z)
            (xs'.filter fun q => !Value.equivList k₀ q.1)
            (ys'.filter fun z => !decide (gk z = gk y)) :=
          htail.filter (fun q z ⟨hqk, _⟩ => by
            rw [heq k₀ q.1 (gk y) (gk z) hpk hqk]
            by_cases hgy : gk y = gk z <;> simp [hgy, eq_comm])
        have hlt : (xs'.filter fun q => !Value.equivList k₀ q.1).length ≤ m := by
          have h1 := List.length_filter_le (fun q => !Value.equivList k₀ q.1) xs'
          simp only [List.length_cons] at hlen; omega
        refine .cons ⟨hpk, .cons hpr ?_⟩ (ih _ _ hlt hdiff)
        have hm := hsame.map (f := Prod.snd) (g := id) (R' := R) (fun _ _ h => h.2)
        simpa using hm
  intro xs ys h
  exact aux xs.length xs ys (Nat.le_refl _) h

/-! ### `List.mergeSort` = `CypherLean.sortBy` for Total Preorders -/

private theorem perm_insertBy {α : Type} (lt : α → α → Bool) (x : α) :
    ∀ (l : List α), (insertBy lt x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    simp only [insertBy]
    split
    · exact .refl _
    · exact ((perm_insertBy lt x ys).cons y).trans (.swap x y ys)

private theorem perm_foldl_insertBy {α : Type} (lt : α → α → Bool) :
    ∀ (l acc : List α), (l.foldl (fun a x => insertBy lt x a) acc).Perm (l ++ acc)
  | [], acc => .refl _
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.cons_append]
    have h1 := perm_foldl_insertBy lt xs (insertBy lt x acc)
    have h2 : (xs ++ insertBy lt x acc).Perm (xs ++ (x :: acc)) :=
      List.Perm.append_left xs (perm_insertBy lt x acc)
    have h3 : (xs ++ (x :: acc)).Perm (x :: (xs ++ acc)) := List.perm_middle
    exact h1.trans (h2.trans h3)

private theorem perm_sortBy {α : Type} (lt : α → α → Bool) (l : List α) :
    (sortBy lt l).Perm l := by
  simpa [sortBy] using perm_foldl_insertBy lt l []

private theorem map_insertBy {α β : Type} (f : α → β) (lt : β → β → Bool) (x : α) :
    ∀ (l : List α), (insertBy (fun a b => lt (f a) (f b)) x l).map f = insertBy lt (f x) (l.map f)
  | [] => rfl
  | y :: ys => by
    simp only [insertBy, List.map_cons]
    split <;> simp [map_insertBy]

private theorem map_sortBy {α β : Type} (f : α → β) (lt : β → β → Bool) (l : List α) :
    (sortBy (fun a b => lt (f a) (f b)) l).map f = sortBy lt (l.map f) := by
  suffices ∀ acc, (l.foldl (fun a x => insertBy (fun u v => lt (f u) (f v)) x a) acc).map f =
      (l.map f).foldl (fun a x => insertBy lt x a) (acc.map f) by
    simpa [sortBy] using this []
  induction l with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, ih, map_insertBy]

private theorem eq_of_perm_of_pairwise_asym {α : Type} {R : α → α → Prop}
    (hasym : ∀ a b, R a b → ¬R b a) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise R → l₂.Pairwise R → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hperm, _, _ => by cases hperm.length_eq
  | _ :: _, [], hperm, _, _ => by cases hperm.length_eq
  | a :: as, b :: bs, hperm, hpw1, hpw2 => by
    rw [List.pairwise_cons] at hpw1 hpw2
    by_cases hab : a = b
    · subst hab
      have htail : as.Perm bs := (List.perm_cons a).mp hperm
      exact congrArg (a :: ·) (eq_of_perm_of_pairwise_asym hasym htail hpw1.2 hpw2.2)
    · exfalso
      have ha_in : a ∈ bs := by
        have := hperm.mem_iff.mp (List.mem_cons_self ..)
        rcases List.mem_cons.mp this with rfl | h
        · exact absurd rfl hab
        · exact h
      have hb_in : b ∈ as := by
        have := hperm.mem_iff.mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp this with h | h
        · exact absurd h.symm hab
        · exact h
      exact hasym a b (hpw1.1 b hb_in) (hpw2.1 a ha_in)

private theorem sublist_two_not_rev {α : Type} {l : List α} (hnd : l.Nodup) {a b : α}
    (h1 : [a, b].Sublist l) (h2 : [b, a].Sublist l) : False := by
  induction l with
  | nil => cases h1
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases h1 with
    | cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact ih hnd.2 h1' h2'
      | cons₂ _ h2' =>
        have hb_mem : b ∈ xs := h1'.subset (by simp)
        exact hnd.1 hb_mem
    | cons₂ _ h1' =>
      cases h2 with
      | cons _ h2' =>
        have ha_mem : a ∈ xs := h2'.subset (by simp)
        exact hnd.1 ha_mem
      | cons₂ _ h2' =>
        have ha_mem : a ∈ xs := h2'.subset (by simp)
        exact hnd.1 ha_mem

private theorem mapIdxFrom_snd {α : Type} :
    ∀ (k : Nat) (xs : List α), (mapIdxFrom Prod.mk k xs).map Prod.snd = xs
  | _, [] => rfl
  | k, x :: xs => by simp [mapIdxFrom, mapIdxFrom_snd (k + 1) xs]

private theorem mapIdxFrom_fst_lt {α : Type} :
    ∀ (k : Nat) (xs : List α),
      (mapIdxFrom Prod.mk k xs).Pairwise (fun a b => a.1 < b.1) ∧
      ∀ p ∈ mapIdxFrom Prod.mk k xs, k ≤ p.1
  | _, [] => ⟨.nil, fun _ h => by cases h⟩
  | k, x :: xs => by
    obtain ⟨hpw, hge⟩ := mapIdxFrom_fst_lt (k + 1) xs
    refine ⟨List.pairwise_cons.mpr ⟨fun q hq => Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hge q hq), hpw⟩, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact Nat.le_refl k
    · exact Nat.le_trans (Nat.le_succ k) (hge p hp')

private theorem mapIdxFrom_nodup {α : Type} (k : Nat) (xs : List α) :
    (mapIdxFrom Prod.mk k xs).Nodup :=
  (mapIdxFrom_fst_lt k xs).1.imp fun h heq => Nat.ne_of_lt h (congrArg Prod.fst heq)

/-- For any total preorder `le : α → α → Bool` (with strict part `lt a b := !le b a`),
Lean's stable `List.mergeSort le` equals `CypherLean.sortBy lt`. -/
theorem mergeSort_eq_sortBy {α : Type} (le : α → α → Bool)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (htotal : ∀ a b, (le a b || le b a) = true)
    (xs : List α) :
    xs.mergeSort le = sortBy (fun a b => !le b a) xs := by
  let idx := mapIdxFrom Prod.mk 0 xs
  let leIdx : (Nat × α) → (Nat × α) → Bool := fun p q => le p.2 q.2
  let ltIdx : (Nat × α) → (Nat × α) → Bool := fun p q => !le q.2 p.2
  let strictIdx : (Nat × α) → (Nat × α) → Prop :=
    fun p q => ((!le q.2 p.2) = true) ∨ (le p.2 q.2 = true ∧ le q.2 p.2 = true ∧ p.1 < q.1)
  have htransIdx : ∀ a b c, leIdx a b = true → leIdx b c = true → leIdx a c = true :=
    fun a b c h1 h2 => htrans a.2 b.2 c.2 h1 h2
  have htotalIdx : ∀ a b, (leIdx a b || leIdx b a) = true :=
    fun a b => htotal a.2 b.2
  have hasym : ∀ a b, strictIdx a b → ¬strictIdx b a := by
    intro a b h1 h2
    rcases h1 with h1 | ⟨h1a, h1b, h1lt⟩ <;> rcases h2 with h2 | ⟨h2a, h2b, h2lt⟩
    · have ht := htotal a.2 b.2
      simp only [Bool.not_eq_true'] at h1 h2
      simp [h1, h2] at ht
    · simp only [Bool.not_eq_true'] at h1
      rw [h1] at h2a; cases h2a
    · simp only [Bool.not_eq_true'] at h2
      rw [h2] at h1a; cases h1a
    · omega
  -- 1. `idx.mergeSort leIdx` is `Pairwise strictIdx`
  have hpw_merge : (idx.mergeSort leIdx).Pairwise strictIdx := by
    rw [List.pairwise_iff_forall_sublist]
    intro p q hsub
    have hsorted := List.sorted_mergeSort htransIdx htotalIdx idx
    have hpq_le : le p.2 q.2 = true := (List.pairwise_iff_forall_sublist.mp hsorted) hsub
    cases hqp : le q.2 p.2 with
    | false => exact Or.inl (by simp [hqp])
    | true =>
      refine Or.inr ⟨hpq_le, hqp, ?_⟩
      have hnd_merge : (idx.mergeSort leIdx).Nodup :=
        (List.mergeSort_perm idx leIdx).nodup_iff.mpr (mapIdxFrom_nodup 0 xs)
      have hp_mem : p ∈ idx := (List.mergeSort_perm idx leIdx).subset (hsub.subset (by simp))
      have hq_mem : q ∈ idx := (List.mergeSort_perm idx leIdx).subset (hsub.subset (by simp))
      have hne : p ≠ q := by
        intro heq; subst heq
        exact sublist_two_not_rev hnd_merge hsub hsub
      have hidx_pw := (mapIdxFrom_fst_lt 0 xs).1
      -- Since `p ∈ idx`, `q ∈ idx`, `p ≠ q`, either `[p, q].Sublist idx` or `[q, p].Sublist idx`
      have hsub_or : ∀ {l : List (Nat × α)}, p ∈ l → q ∈ l → p ≠ q →
          [p, q].Sublist l ∨ [q, p].Sublist l := by
        intro l
        induction l with
        | nil => intro hp; cases hp
        | cons z zs ih =>
          intro hp hq hneq
          rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
          · exact absurd rfl hneq
          · exact Or.inl (.cons₂ p (List.singleton_sublist.mpr hq'))
          · exact Or.inr (.cons₂ q (List.singleton_sublist.mpr hp'))
          · rcases ih hp' hq' hneq with h1 | h2
            · exact Or.inl (.cons z h1)
            · exact Or.inr (.cons z h2)
      rcases hsub_or hp_mem hq_mem hne with hpq_sub | hqp_sub
      · exact (List.pairwise_iff_forall_sublist.mp hidx_pw) hpq_sub
      · exfalso
        have hpw_qp : List.Pairwise (fun a b => leIdx a b = true) [q, p] := by
          simp [leIdx, hqp]
        have hqp_merge := List.sublist_mergeSort htransIdx htotalIdx hpw_qp hqp_sub
        exact sublist_two_not_rev hnd_merge hsub hqp_merge
  -- 2. `sortBy ltIdx idx` is `Pairwise strictIdx`
  have hpw_sortBy : (sortBy ltIdx idx).Pairwise strictIdx := by
    have hinsert : ∀ (x : Nat × α) (acc : List (Nat × α)),
        acc.Pairwise strictIdx → (∀ z ∈ acc, z.1 < x.1) →
        (insertBy ltIdx x acc).Pairwise strictIdx := by
      intro x acc
      induction acc with
      | nil => intro _ _; simp [insertBy]
      | cons y ys ih =>
        intro hpw hlt
        rw [List.pairwise_cons] at hpw
        simp only [insertBy]
        cases hxy : ltIdx x y with
        | true =>
          simp only [↓reduceIte, List.pairwise_cons]
          refine ⟨?_, hpw.1, hpw.2⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact Or.inl hxy
          · have hyz := hpw.1 z hz'
            rcases hyz with hyz | ⟨hyz_le, _, _⟩
            · -- lt x y and lt y z -> lt x z
              refine Or.inl ?_
              simp only [ltIdx, Bool.not_eq_true'] at hxy hyz ⊢
              cases hzx : le z.2 x.2 with
              | false => rfl
              | true =>
                have hxy_le : le x.2 y.2 = true := by
                  have ht := htotal x.2 y.2; simp [hxy] at ht; exact ht
                have hzy := htrans z.2 x.2 y.2 hzx hxy_le
                rw [hzy] at hyz; cases hyz
            · -- lt x y and le y z -> lt x z
              refine Or.inl ?_
              simp only [ltIdx, Bool.not_eq_true'] at hxy ⊢
              cases hzx : le z.2 x.2 with
              | false => rfl
              | true =>
                have hyx := htrans y.2 z.2 x.2 hyz_le hzx
                rw [hyx] at hxy; cases hxy
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          refine ⟨?_, ih hpw.2 (fun z hz => hlt z (List.mem_cons_of_mem _ hz))⟩
          intro z hz
          rw [mem_insertBy] at hz
          rcases hz with rfl | hz'
          · -- strictIdx y z (here `z = x` after `rfl`)
            have hyx_le : le y.2 z.2 = true := by
              simp only [ltIdx, Bool.not_eq_false'] at hxy; exact hxy
            cases hxy_le : le z.2 y.2 with
            | false => exact Or.inl (by simp [hxy_le])
            | true => exact Or.inr ⟨hyx_le, hxy_le, hlt y (List.mem_cons_self ..)⟩
          · exact hpw.1 z hz'
    have hfold : ∀ (l acc : List (Nat × α)),
        l.Pairwise (fun a b => a.1 < b.1) →
        acc.Pairwise strictIdx →
        (∀ z ∈ acc, ∀ w ∈ l, z.1 < w.1) →
        (l.foldl (fun a x => insertBy ltIdx x a) acc).Pairwise strictIdx := by
      intro l
      induction l with
      | nil => intro acc _ hacc _; exact hacc
      | cons x rest ih =>
        intro acc hl hacc hlt
        rw [List.pairwise_cons] at hl
        simp only [List.foldl_cons]
        apply ih (insertBy ltIdx x acc) hl.2
        · exact hinsert x acc hacc (fun z hz => hlt z hz x (List.mem_cons_self ..))
        · intro z hz w hw
          rw [mem_insertBy] at hz
          rcases hz with rfl | hz'
          · exact hl.1 w hw
          · exact hlt z hz' w (List.mem_cons_of_mem _ hw)
    exact hfold idx [] (mapIdxFrom_fst_lt 0 xs).1 .nil (fun _ h => by cases h)
  -- 3. Both are permutations of `idx` and `Pairwise strictIdx`, hence equal!
  have heqIdx : idx.mergeSort leIdx = sortBy ltIdx idx :=
    eq_of_perm_of_pairwise_asym hasym
      ((List.mergeSort_perm idx leIdx).trans (perm_sortBy ltIdx idx).symm)
      hpw_merge hpw_sortBy
  have h1 := congrArg (List.map Prod.snd) heqIdx
  rw [List.map_mergeSort (s := le) (fun _ _ _ _ => rfl), map_sortBy Prod.snd (fun a b => !le b a),
    mapIdxFrom_snd] at h1
  exact h1

/-! ## Section 2: `OPTIONAL MATCH` (Directed Hop and Standalone Node) -/

/-- AST of `MATCH (p:ls1) [WHERE pred1] OPTIONAL MATCH (p)-[rv:rtypes dir]->(e:ls2) [WHERE optPred]
RETURN items [SKIP skip] [LIMIT limit]`. -/
def optHopQuery (p e : String) (ls1 ls2 : List String) (rv : Option String)
    (rtypes : List String) (dir : Cypher.Direction)
    (pred1 optPred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr) : Cypher.Query :=
  .mk [
    .match false [.mk none (.mk (.mk (some p) ls1 none) [])] pred1,
    .match true [.mk none (.mk (.mk (some p) [] none) [(.mk rv rtypes none dir none, .mk (some e) ls2 none)])] optPred,
    .return (.mk false false items [] skip limit)
  ] []

theorem elaborate_optHop_eq (p e : String) (ls1 ls2 : List String) (rv : Option String)
    (rtypes : List String) (dir : Cypher.Direction)
    (pred1 optPred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hep : e ≠ p) (hrvp : rv ≠ some p) (hnoAgg : itemsAgg items = false)
    {plan : GraphIR.Plan}
    (helab : elaborate (optHopQuery p e ls1 ls2 rv rtypes dir pred1 optPred items skip limit) = .ok plan) :
    ∃ n1 rhs gitems sk lim,
      (match pred1 with
        | none => Except.ok (GraphIR.Node.graphNodeScan "default" p (elabLabels ls1))
        | some q => elabExpr q >>= fun gq =>
            Except.ok (GraphIR.Node.graphFilter gq (.graphNodeScan "default" p (elabLabels ls1)))) = .ok n1 ∧
      (match optPred with
        | none => Except.ok (GraphIR.Node.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p]))
        | some q => elabExpr q >>= fun gq =>
            Except.ok (GraphIR.Node.graphFilter gq
              (.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p])))) = .ok rhs ∧
      items.mapM (fun | .mk ex name _ => do pure (⟨name, ← elabExpr ex⟩ : ProjectionItem)) = .ok gitems ∧
      elabConstNat "SKIP" skip = .ok sk ∧
      elabConstNat "LIMIT" limit = .ok lim ∧
      plan = ⟨cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (match sk, lim with
          | none, none => .graphProject .replaceScope gitems .propagateError
              (.graphApply .optional [p] (rv.toList ++ [e]) .null n1 rhs)
          | s, l => .graphSlice (s.getD 0) l none (.graphProject .replaceScope gitems .propagateError
              (.graphApply .optional [p] (rv.toList ++ [e]) .null n1 rhs)))⟩ := by
  have hnotc_e : ([p].contains e) = false := by simp [hep]
  have hfresh : (([PatternPart.mk none (.mk (.mk (some p) [] none)
      [(.mk rv rtypes none dir none, .mk (some e) ls2 none)])].flatMap PatternPart.vars).filter
      (![p].contains ·)) = rv.toList ++ [e] := by
    cases rv with
    | none => simp [PatternPart.vars, NodePat.var?, RelPat.var?, hep]
    | some r =>
      have hrp : r ≠ p := fun h => hrvp (congrArg some h)
      simp [PatternPart.vars, NodePat.var?, RelPat.var?, hep, hrp]
  have hself : ([p].contains p) = true := by simp
  have hchain : elabChain none p [p] (.graphCorrelate [p])
      [(.mk rv rtypes none dir none, .mk (some e) ls2 none)] =
      .ok (.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p]),
        ([p] ++ [e]) ++ match rv with | some r => if [p].contains r then [] else [r] | none => []) := by
    cases rv <;> simp [elabChain, elabPropMapFilters, elabLength, hnotc_e, hopExpandSpec, hep,
      bind, Except.bind, pure, Except.pure]
  have hm2_parts : elabMatchParts none [p] (.graphCorrelate [p])
      [.mk none (.mk (.mk (some p) [] none) [(.mk rv rtypes none dir none, .mk (some e) ls2 none)])] =
      .ok (.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p]),
        ([p] ++ [e]) ++ match rv with | some r => if [p].contains r then [] else [r] | none => []) := by
    simp only [elabMatchParts, elabPatternPart, hself, ↓reduceIte, elabPropMapFilters,
      List.foldl_nil, hchain, bind, Except.bind, pure, Except.pure]
    cases rv <;> rfl
  simp only [optHopQuery, elaborate, elabClauses, elabUnions, elabClause, matchHistoryName_node, matchHistoryName_hop,
    Option.isSome_none, elabProjection, hnoAgg, Bool.false_eq_true, if_false, List.nil_append, List.append_nil,
    List.isEmpty_nil, if_true, bind_ok, pure_ok, Except.ok.injEq] at helab
  obtain ⟨root0, ⟨⟨n1, sc1, f1⟩, hm1, hrest1⟩, root1, hr1, rfl⟩ := helab
  cases hr1
  have hm1_parts : elabMatchParts none [] .graphOneRow
      [.mk none (.mk (.mk (some p) ls1 none) [])] =
      .ok (.graphNodeScan "default" p (elabLabels ls1), [p]) := by
    simp [elabMatchParts, elabPatternPart, elabChain, elabPropMapFilters, bind, Except.bind, pure, Except.pure]
  simp only [Bool.false_eq_true, ↓reduceIte, hm1_parts, bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm1
  have hf1 : f1 = false ∧ sc1 = [p] ∧
      (match pred1 with
        | none => Except.ok (GraphIR.Node.graphNodeScan "default" p (elabLabels ls1))
        | some q => elabExpr q >>= fun gq =>
            Except.ok (GraphIR.Node.graphFilter gq (.graphNodeScan "default" p (elabLabels ls1)))) = .ok n1 := by
    cases pred1 with
    | none =>
      obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, y, rfl, rfl, rfl, rfl⟩ := hm1
      exact ⟨rfl, rfl, rfl⟩
    | some q =>
      obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, hm1'⟩ := hm1
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm1'
      obtain ⟨gq, hgq, y, rfl, rfl, rfl, rfl⟩ := hm1'
      exact ⟨rfl, rfl, by simp [hgq, bind, Except.bind]⟩
  obtain ⟨rfl, rfl, hn1⟩ := hf1
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest1
  obtain ⟨⟨n2, sc2, f2⟩, hm2, hrest2⟩ := hrest1
  simp only [hm2_parts, bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm2
  obtain ⟨⟨rhs0, rhsSc⟩, ⟨rfl, rfl⟩, hm2'⟩ := hm2
  have hf2 : f2 = false ∧
      ∃ rhs,
        (match optPred with
          | none => Except.ok (GraphIR.Node.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p]))
          | some q => elabExpr q >>= fun gq =>
              Except.ok (GraphIR.Node.graphFilter gq
                (.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p])))) = .ok rhs ∧
        n2 = .graphApply .optional [p] (rv.toList ++ [e]) .null n1 rhs := by
    cases optPred with
    | none =>
      obtain ⟨rhs, rfl, rfl, _, rfl⟩ := hm2'
      exact ⟨rfl, _, rfl, by rw [hfresh]⟩
    | some q =>
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm2'
      obtain ⟨gq, hgq, rhs, rfl, rfl, _, rfl⟩ := hm2'
      exact ⟨rfl, .graphFilter gq (.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p])),
        by simp [hgq, bind, Except.bind], by rw [hfresh]⟩
  obtain ⟨rfl, rhs, hrhs, rfl⟩ := hf2
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest2
  obtain ⟨⟨retNode, retFields, retIsRet⟩,
    ⟨⟨sliceNode, sliceFields⟩,
      ⟨gitems, hgitems, ⟨pNode, pFields⟩, hpNode, y1, hy1, sk, hsk, lim, hlim, hslice⟩,
      hretNode⟩, hfinal⟩ := hrest2
  cases hpNode; cases hy1; cases hslice; cases hretNode
  simp only [if_true, Except.ok.injEq] at hfinal
  subst hfinal
  exact ⟨n1, rhs, gitems, sk, lim, hn1, hrhs, hgitems, hsk, hlim, rfl⟩

private def evalOptPredFn (E : Env) (pred : Option Cypher.Expr) (row : Cypher.Row) : Result Bool :=
  match pred with
  | none => pure true
  | some q => do pure ((← Value.truth (← evalE E none row q)) == some true)

private theorem evalClause_match_eq (E : Env) (t : List Cypher.Row) (opt : Bool)
    (parts : List PatternPart) (pred : Option Cypher.Expr) :
    evalClause E t (.match opt parts pred) =
      (do
        let out ← t.mapM fun r => do
          let ms ← matchParts E r [] parts
          let kept ← ms.filterM fun q => evalOptPredFn E pred q.1
          if opt && kept.isEmpty then
            let fresh := (parts.flatMap PatternPart.vars).filter (!r.has ·)
            return [fresh.foldl (fun (row : Cypher.Row) x => row.bindV x .null) r]
          else return kept.map Prod.fst
        return out.flatten) := by
  cases pred <;> rfl

/-- Exact row-level correspondence for `OPTIONAL MATCH (p)-[rv:rtypes dir]->(e:ls2) [WHERE optPred]`
evaluated over a table `t1` of single-variable node rows `[(p, .node i)]`. -/
theorem evalClause_optional_hop
    (G : PGraph CypherScalar) (hu : G.UniqueNodeKeys)
    (params : List (String × Value)) (procs : Procs)
    (p e : String) (hep : e ≠ p) (rv : Option String) (hrv : rv ≠ some p ∧ rv ≠ some e)
    (ls2 rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (optPred : Option Cypher.Expr)
    (hcoreOpt : ∀ q, optPred = some q → ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr q)
    {rhs : GraphIR.Node}
    (hrhs : (match optPred with
      | none => Except.ok (GraphIR.Node.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p]))
      | some q => elabExpr q >>= fun gq =>
          Except.ok (GraphIR.Node.graphFilter gq
            (.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p])))) = .ok rhs)
    {t1 : List Cypher.Row} {grs1 : List (BRow CypherScalar)}
    (hshape : Forall2 (fun r gr => ∃ i n, G.nodes[i]? = some n ∧ r = [(p, .node i)] ∧ gr = setB emptyRow p (.node n)) t1 grs1)
    {t2 : List Cypher.Row}
    (ht2 : evalClause ⟨embedGraph G, params, procs⟩ t1
      (.match true [.mk none (.mk (.mk (some p) [] none) [(.mk rv rtypes none dir none, .mk (some e) ls2 none)])] optPred) = .ok t2) :
    ∃ grs2,
      (grs1.mapM fun l => do
        let rs ← eval G rhs (restrict l [p])
        applyRows .optional l (rv.toList ++ [e]) rs).map List.flatten = some grs2 ∧
      Forall2 (RowRel G) t2 grs2 := by
  let E : Env := ⟨embedGraph G, params, procs⟩
  let part : PatternPart := .mk none (.mk (.mk (some p) [] none) [(.mk rv rtypes none dir none, .mk (some e) ls2 none)])
  have hsupp : expandSupported (hopExpandSpec p e ls2 rv rtypes dir) = true := by
    rcases hdir with rfl | rfl <;> rfl
  have hsingle : singleHop (hopExpandSpec p e ls2 rv rtypes dir) = true := rfl
  -- Unpack `evalClause` cleanly via `evalClause_match_eq`
  change evalClause E t1 (.match true [part] optPred) = .ok t2 at ht2
  rw [evalClause_match_eq] at ht2
  simp only [Bool.true_and, bind_ok, pure_ok] at ht2
  obtain ⟨out, hout, rfl⟩ := ht2
  -- Prove per-row correspondence and collect via `mapM`
  have hper : ∀ {ts : List Cypher.Row} {gs : List (BRow CypherScalar)} {os : List (List Cypher.Row)},
      Forall2 (fun r gr => ∃ i n, G.nodes[i]? = some n ∧ r = [(p, .node i)] ∧ gr = setB emptyRow p (.node n)) ts gs →
      ts.mapM (fun r => do
        let ms ← matchParts E r [] [part]
        let kept ← ms.filterM fun (q : Cypher.Row × List Nat) => evalOptPredFn E optPred q.1
        if kept.isEmpty then
          let fresh := ([part].flatMap PatternPart.vars).filter (!r.has ·)
          return [fresh.foldl (fun (row : Cypher.Row) x => row.bindV x .null) r]
        else return kept.map Prod.fst) = .ok os →
      ∃ gparts,
        (gs.mapM fun l => do
          let rs ← eval G rhs (restrict l [p])
          applyRows .optional l (rv.toList ++ [e]) rs) = some gparts ∧
        Forall2 (RowRel G) os.flatten gparts.flatten := by
    intro ts gs os hsh hm
    induction hsh generalizing os with
    | nil =>
      simp only [List.mapM_nil, pure_ok] at hm; subst hm
      exact ⟨[], rfl, .nil⟩
    | @cons r l ts' gs' hr htail ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hm
      obtain ⟨o0, ⟨ms, hms, kept, hkept, ho0⟩, orest, horest, rfl⟩ := hm
      obtain ⟨i, n, hni, rfl, rfl⟩ := hr
      obtain ⟨grest, hgrest, hrelRest⟩ := ih horest
      -- 1. Evaluate `matchParts E [(p, .node i)] [] [part]` using `matchHop_row`
      obtain ⟨cs, hcs, hcsRel⟩ := matchHop_row G hu E rfl p e hep rv hrv ls2 rtypes dir hdir hni
      have hmatchStart : matchNode E [(p, .node i)] (.mk (some p) [] none) = .ok [([(p, .node i)], i)] := by
        unfold matchNode
        simp only [evalOpt, Option.getD_none, Option.bind, List.lookup, beq_self_eq_true, E,
          embedGraph_node?, hni, Option.map_some, embedNode, labelsMatch, List.all_nil,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte, propsMatch,
          bind, Except.bind, pure, Except.pure, EvalEffects.ofResult, id]
        rfl
      have hmp_eq : ∀ (zs : List (Cypher.Row × List Nat × Nat × List (Nat × Nat))),
          zs.mapM (fun z => matchParts E z.1 z.2.1 []) = .ok (zs.map fun z => [(z.1, z.2.1)]) := by
        intro zs; induction zs with
        | nil => rfl
        | cons z rest ih' => rw [List.mapM_cons, ih']; rfl
      have hms_val : matchParts E [(p, .node i)] [] [part] =
          .ok (cs.map fun c => (c.1, c.2.1)) := by
        unfold matchParts matchElem
        simp only [part, bind, Except.bind, pure, Except.pure]
        rw [hmatchStart]
        simp only [List.mapM_cons, List.mapM_nil, hcs, bind, Except.bind, pure, Except.pure,
          List.flatten_cons, List.flatten_nil, List.append_nil]
        rw [hmp_eq]
        simp only [Except.ok.injEq]
        clear hcs hcsRel hkept hms hmatchStart hmp_eq
        induction cs with
        | nil => rfl
        | cons c rest ih' =>
          simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
          exact congrArg _ ih'
      rw [hms_val] at hms; cases hms
      -- 2. Relate `restrict (setB emptyRow p (.node n)) [p]` to `setB emptyRow p (.node n)`
      have hrestr : restrict (setB emptyRow p (.node n)) [p] = setB emptyRow p (.node n) := by
        funext x
        simp only [restrict, setB, emptyRow, List.mem_singleton]
        by_cases hxp : x = p <;> simp [hxp]
      -- 3. Relate `kept` to `eval G rhs (restrict l [p])`
      have hfilt_fst : ∀ (predFn : Cypher.Row → Result Bool) (xs : List (Cypher.Row × List Nat)) {ys : List (Cypher.Row × List Nat)},
          xs.filterM (fun q => predFn q.1) = .ok ys →
          (xs.map Prod.fst).filterM predFn = .ok (ys.map Prod.fst) := by
        intro predFn xs
        induction xs with
        | nil => intro ys h; cases h; rfl
        | cons x rest ih' =>
          intro ys h
          rw [filterM_cons] at h
          simp only [bind_ok, pure_ok] at h
          obtain ⟨b, hb, ys', hys', hEq⟩ := h
          cases hEq
          rw [List.map_cons, filterM_cons]
          simp only [hb, ih' hys', bind, Except.bind, pure, Except.pure]
          cases b <;> rfl
      have hkept_fst := hfilt_fst (evalOptPredFn E optPred) (cs.map fun c => (c.1, c.2.1)) hkept
      have hmap_fst : (cs.map fun c => (c.1, c.2.1)).map Prod.fst = cs.map (·.1) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap_fst] at hkept_fst
      have hcsRel' : Forall2 (RowRel G) (cs.map (·.1))
          (expandRow G (hopExpandSpec p e ls2 rv rtypes dir) (setB emptyRow p (.node n))) := by
        simpa using hcsRel.map (f := fun (c : Cypher.Row × List Nat × List (Nat × Nat)) => c.1)
          (g := id) (R' := RowRel G) (fun _ _ h => h)
      have hrhs_eval : ∃ grs_rhs,
          eval G rhs (restrict (setB emptyRow p (.node n)) [p]) = some grs_rhs ∧
          Forall2 (RowRel G) (kept.map Prod.fst) grs_rhs := by
        rw [hrestr]
        cases optPred with
        | none =>
          simp only [Except.ok.injEq] at hrhs; subst hrhs
          change (cs.map (·.1)).filterM (fun _ => (pure true : Result Bool)) = .ok (kept.map Prod.fst) at hkept_fst
          have hkeq : kept.map Prod.fst = cs.map (·.1) := by
            have : ∀ l' : List Cypher.Row, l'.filterM (fun _ => (pure true : Result Bool)) = .ok l' := by
              intro l'; induction l' with
              | nil => rfl
              | cons x xs' ih' => rw [filterM_cons, ih']; rfl
            rw [this] at hkept_fst; exact (Except.ok.inj hkept_fst).symm
          rw [hkeq]
          refine ⟨_, ?_, hcsRel'⟩
          simp [eval, hsupp, hsingle]
        | some q =>
          simp only [bind_ok, Except.ok.injEq] at hrhs
          change (cs.map (·.1)).filterM (fun row => do pure ((← Value.truth (← evalE E none row q)) == some true)) =
            .ok (kept.map Prod.fst) at hkept_fst
          obtain ⟨gq, hgq, rfl⟩ := hrhs
          obtain ⟨fq, hfq⟩ := elabExpr_denote_isSome hgq
          refine ⟨_, ?_, filter_rowRel hgq hcsRel' (fun r' gr' hr' _ => hcoreOpt q rfl r' gr' hr') hkept_fst hfq⟩
          simp [eval, hsupp, hsingle, hfq]
      obtain ⟨grs_rhs, hgrs_rhs, hrel_rhs⟩ := hrhs_eval
      -- 4. Compare `if kept.isEmpty` with `applyRows .optional`
      have hlen_rhs := Forall2.length hrel_rhs
      have hempty_iff : kept.isEmpty = grs_rhs.isEmpty := by
        cases kept <;> cases grs_rhs <;> simp at hlen_rhs ⊢
      have hfresh_row : ([part].flatMap PatternPart.vars).filter (fun x => !Row.has [(p, Value.node i)] x) =
          rv.toList ++ [e] := by
        have hpe : (p == e) = false := beq_false_of_ne (Ne.symm hep)
        cases rv with
        | none => simp [part, PatternPart.vars, NodePat.var?, RelPat.var?, Row.has, hpe]
        | some r =>
          have hpr : (p == r) = false := beq_false_of_ne (fun h => hrv.1 (congrArg some h.symm))
          simp [part, PatternPart.vars, NodePat.var?, RelPat.var?, Row.has, hpe, hpr]
      have hrow0 : RowRel G [(p, .node i)] (setB emptyRow p (.node n)) := by
        intro k w hlk
        simp only [List.lookup] at hlk
        by_cases hkp : k = p
        · subst hkp; simp at hlk; subst hlk; simp [setB, ValRel.node hni]
        · have hbeq : (k == p) = false := beq_false_of_ne hkp
          simp [hbeq] at hlk
      have hmerge_pres : ∀ {r' : Cypher.Row} {gr' : BRow CypherScalar},
          RowRel G r' gr' →
          (gr' p = .node n) →
          (∀ x, x ≠ p → x ∉ rv.toList ++ [e] → gr' x = .null) →
          RowRel G r' (merge (setB emptyRow p (.node n)) gr' (rv.toList ++ [e])) := by
        intro r' gr' hr' hgp hother k w hlk
        have hv := hr' k w hlk
        have hmEq : merge (setB emptyRow p (.node n)) gr' (rv.toList ++ [e]) k = gr' k := by
          simp only [merge, setB, emptyRow]
          by_cases hk : k ∈ rv.toList ++ [e]
          · simp [hk]
          · by_cases hkp : k = p
            · subst hkp; simp [hk, hgp]
            · simp [hk, hkp, hother k hkp hk]
        rwa [hmEq]
      -- Show every `gr' ∈ grs_rhs` came from `expandRow` on `setB emptyRow p (.node n)`, so `gr' p = .node n` and other vars are `.null`.
      have hgrs_inv : ∀ gr' ∈ grs_rhs,
          gr' p = .node n ∧ ∀ x, x ≠ p → x ∉ rv.toList ++ [e] → gr' x = .null := by
        have hexp_inv : ∀ gr' ∈ expandRow G (hopExpandSpec p e ls2 rv rtypes dir) (setB emptyRow p (.node n)),
            gr' p = .node n ∧ ∀ x, x ≠ p → x ∉ rv.toList ++ [e] → gr' x = .null := by
          intro gr' hmem
          unfold expandRow at hmem
          simp only [hopExpandSpec, setB, ↓reduceIte, reduceCtorEq, List.mem_flatMap] at hmem
          obtain ⟨ed, _, hmem2⟩ := hmem
          split at hmem2
          · simp only [List.mem_map] at hmem2
            obtain ⟨t, _, rfl⟩ := hmem2
            constructor
            · cases rv with
              | none => simp [setB, Ne.symm hep]
              | some r =>
                have hpr : p ≠ r := fun h => hrv.1 (congrArg some h.symm)
                simp [setB, Ne.symm hep, hpr]
            · intro x hxp hxnot
              simp only [List.mem_append, List.mem_singleton, not_or] at hxnot
              cases rv with
              | none => simp [setB, emptyRow, hxp, hxnot.2]
              | some r =>
                have hxr : x ≠ r := by simpa using hxnot.1
                simp [setB, emptyRow, hxp, hxnot.2, hxr]
          · cases hmem2
        intro gr' hmem
        rw [hrestr] at hgrs_rhs
        cases optPred with
        | none =>
          simp only [Except.ok.injEq] at hrhs; subst hrhs
          simp [eval, hsupp, hsingle] at hgrs_rhs
          subst hgrs_rhs
          exact hexp_inv gr' hmem
        | some q =>
          simp only [bind_ok, Except.ok.injEq] at hrhs
          obtain ⟨gq, hgq, rfl⟩ := hrhs
          obtain ⟨fq, hfq⟩ := elabExpr_denote_isSome hgq
          simp [eval, hsupp, hsingle, hfq] at hgrs_rhs
          subst hgrs_rhs
          exact hexp_inv gr' (List.mem_filter.mp hmem).1
      -- Combine head and tail
      refine ⟨(if grs_rhs.isEmpty then [merge (setB emptyRow p (.node n)) emptyRow (rv.toList ++ [e])]
          else grs_rhs.map (merge (setB emptyRow p (.node n)) · (rv.toList ++ [e]))) :: grest, ?_, ?_⟩
      · simp only [List.mapM_cons]
        change ((eval G rhs (restrict (setB emptyRow p (.node n)) [p]) >>= fun rs =>
            applyRows .optional (setB emptyRow p (.node n)) (rv.toList ++ [e]) rs) >>= fun a =>
          (gs'.mapM fun l => do
            let rs ← eval G rhs (restrict l [p])
            applyRows .optional l (rv.toList ++ [e]) rs) >>= fun rest =>
          some (a :: rest)) = _
        rw [hgrs_rhs, hgrest]
        rfl
      · simp only [List.flatten_cons]
        apply Forall2.append _ hrelRest
        rw [hempty_iff] at ho0
        cases hge : grs_rhs.isEmpty with
        | true =>
          simp only [hge, ↓reduceIte, pure_ok] at ho0 ⊢
          subst ho0
          rw [hfresh_row]
          exact .cons (rowRel_null_foldl (rv.toList ++ [e]) hrow0) .nil
        | false =>
          simp only [hge, Bool.false_eq_true, ↓reduceIte, pure_ok] at ho0 ⊢
          subst ho0
          have hmapRel : ∀ {xs : List Cypher.Row} {ys : List (BRow CypherScalar)},
              Forall2 (RowRel G) xs ys →
              (∀ gr' ∈ ys, gr' p = .node n ∧ ∀ x, x ≠ p → x ∉ rv.toList ++ [e] → gr' x = .null) →
              Forall2 (RowRel G) xs (ys.map (merge (setB emptyRow p (.node n)) · (rv.toList ++ [e]))) := by
            intro xs ys hrel' hinv'
            induction hrel' with
            | nil => exact .nil
            | @cons x' y' xs'' ys'' hxy' htl' ih' =>
              obtain ⟨hgp, hoth⟩ := hinv' y' (List.mem_cons_self ..)
              exact .cons (hmerge_pres hxy' hgp hoth)
                (ih' (fun z hz => hinv' z (List.mem_cons_of_mem _ hz)))
          exact hmapRel hrel_rhs hgrs_inv
  obtain ⟨gparts, hgparts, hrel⟩ := hper hshape hout
  refine ⟨gparts.flatten, ?_, hrel⟩
  have h1 : (grs1.mapM fun l => (eval G rhs (restrict l [p])).bind fun rs => applyRows .optional l (rv.toList ++ [e]) rs) = some gparts := hgparts
  simp [h1]

/-- Helper: `MATCH (p:ls1) [WHERE pred1]` produces rows of exact shape `[(p, .node i)]`
corresponding to `setB emptyRow p (.node n)`. -/
theorem evalClause_match_node_shape
    (G : PGraph CypherScalar) (params : List (String × Value)) (procs : Procs)
    (p : String) (ls1 : List String) (pred1 : Option Cypher.Expr)
    (hcorePred1 : ∀ q, pred1 = some q → ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr q)
    {n1 : GraphIR.Node}
    (hn1 : (match pred1 with
      | none => Except.ok (GraphIR.Node.graphNodeScan "default" p (elabLabels ls1))
      | some q => elabExpr q >>= fun gq =>
          Except.ok (GraphIR.Node.graphFilter gq (.graphNodeScan "default" p (elabLabels ls1)))) = .ok n1)
    {t1 : List Cypher.Row}
    (ht1 : evalClause ⟨embedGraph G, params, procs⟩ [[]]
      (.match false [.mk none (.mk (.mk (some p) ls1 none) [])] pred1) = .ok t1) :
    ∃ grs1, eval G n1 emptyRow = some grs1 ∧
      Forall2 (fun r gr => ∃ i n, G.nodes[i]? = some n ∧ r = [(p, .node i)] ∧ gr = setB emptyRow p (.node n)) t1 grs1 := by
  let E : Env := ⟨embedGraph G, params, procs⟩
  -- Build indexed scan with exact `r = [(p, .node i)]` shape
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
      have hlab := labelsMatch_node ls1 n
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
  have hmatchA : matchNode E [] (.mk (some p) ls1 none) =
      .ok (scanNodes.map fun nr => ([(p, .node nr.id)], nr.id)) := by
    unfold matchNode
    simp only [evalOpt, Option.getD_none, Option.bind, List.lookup_nil, E, embedGraph, Row.bindV,
      List.filter_nil, List.nil_append, bind, Except.bind, pure, Except.pure]
    simp only [pure, Except.pure] at hscanNodes
    erw [hscanNodes]
  have ht1_filt := evalClause_match_singleton E p ls1 pred1 _ t1 hmatchA ht1
  have hshape0 : Forall2 (fun r gr => ∃ i n, G.nodes[i]? = some n ∧ r = [(p, .node i)] ∧ gr = setB emptyRow p (.node n))
      ((scanNodes.map fun (nr : NodeRec) => ([(p, Value.node nr.id)], nr.id)).map Prod.fst)
      ((G.nodes.filter fun n => nodeLabelMatch (elabLabels ls1) n).map fun n => setB emptyRow p (.node n)) := by
    rw [List.map_map]
    exact hscanIdx.map (f := fun (nr : NodeRec) => [(p, Value.node nr.id)])
      (g := fun n => setB emptyRow p (.node n))
      (fun nr gn hgn => ⟨nr.id, gn, hgn, rfl, rfl⟩)
  cases pred1 with
  | none =>
    simp only [Except.ok.injEq] at hn1; subst hn1
    have ht1_eq : t1 = (scanNodes.map fun nr => ([(p, .node nr.id)], nr.id)).map Prod.fst := by
      have : ∀ l : List Cypher.Row, l.filterM (fun _ => (pure true : Result Bool)) = .ok l := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih => rw [filterM_cons, ih]; rfl
      rw [this] at ht1_filt; cases ht1_filt; rfl
    subst ht1_eq
    exact ⟨_, rfl, hshape0⟩
  | some q =>
    simp only [bind_ok, Except.ok.injEq] at hn1
    obtain ⟨gq, hgq, rfl⟩ := hn1
    obtain ⟨fq, hfq⟩ := elabExpr_denote_isSome hgq
    refine ⟨((G.nodes.filter fun n => nodeLabelMatch (elabLabels ls1) n).map fun n => setB emptyRow p (.node n)).filter
      fun x => truthG (fq x) == some true, by simp [eval, hfq], ?_⟩
    -- Filter preserves the stronger shape relation
    clear ht1 hmatchA hscanNodes hscanIdx
    generalize hxs : ((scanNodes.map fun (nr : NodeRec) => ([(p, Value.node nr.id)], nr.id)).map Prod.fst) = xs at hshape0 ht1_filt
    generalize hys : ((G.nodes.filter fun n => nodeLabelMatch (elabLabels ls1) n).map fun n => setB emptyRow p (.node n)) = ys at hshape0 ⊢
    clear hxs hys
    induction hshape0 generalizing t1 with
    | nil => rw [filterM_nil] at ht1_filt; cases ht1_filt; exact .nil
    | @cons r gr rs' grs' hr htail ih =>
      rw [filterM_cons] at ht1_filt
      simp only [bind_ok, pure_ok] at ht1_filt
      obtain ⟨b, ⟨v, hv, t, ht, rfl⟩, kept', hkept', hres⟩ := ht1_filt
      obtain ⟨i, n, hni, rfl, rfl⟩ := hr
      have hrr : RowRel G [(p, .node i)] (setB emptyRow p (.node n)) := by
        intro k w hlk
        simp only [List.lookup] at hlk
        by_cases hkp : k = p
        · subst hkp; simp at hlk; subst hlk; simp [setB, ValRel.node hni]
        · have hbeq : (k == p) = false := beq_false_of_ne hkp
          simp [hbeq] at hlk
      obtain ⟨fq', hfq', hvrel⟩ := elabExpr_correct hrr (hcorePred1 q rfl _ _ hrr) hgq hv
      rw [hfq] at hfq'; cases hfq'
      have htruth : truthG (fq (setB emptyRow p (.node n))) = t := hvrel.truth_eq ht
      simp only [List.filter_cons, htruth]
      cases htt : (t == some true) with
      | true =>
        simp only [htt, ↓reduceIte, Except.ok.injEq] at hres ⊢
        subst hres
        exact .cons ⟨i, n, hni, rfl, rfl⟩ (ih hkept')
      | false =>
        simp only [htt, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hres ⊢
        subst hres
        exact ih hkept'

/-- **Elaboration correctness for `MATCH (p:L1) [WHERE p1] OPTIONAL MATCH (p)-[rv:R dir]->(e:L2) [WHERE p2] RETURN items [SKIP s] [LIMIT l]`:**
Null-padded rows for unmatched sources and duplicate rows for parallel edges match
`CypherLean.run G plan` row-for-row under `OutRowRel G`. -/
theorem elaboration_correct_optional_hop_return
    (G : PGraph CypherScalar) (hu : G.UniqueNodeKeys)
    (params : List (String × Value)) (procs : Procs)
    (p e : String) (hep : e ≠ p) (rv : Option String) (hrv : rv ≠ some p ∧ rv ≠ some e)
    (ls1 ls2 rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (pred1 optPred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred1 : ∀ q, pred1 = some q → ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr q)
    (hcoreOpt : ∀ q, optPred = some q → ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr q)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr)
    {plan : GraphIR.Plan}
    (helab : elaborate (optHopQuery p e ls1 ls2 rv rtypes dir pred1 optPred items skip limit) = .ok plan)
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph G, params, procs⟩
      (optHopQuery p e ls1 ls2 rv rtypes dir pred1 optPred items skip limit) = .ok rows) :
    ∃ grows, CypherLean.run G plan = some grows ∧ Forall2 (OutRowRel G) rows grows := by
  obtain ⟨n1, rhs, gitems, sk, lim, hn1, hrhs, hgitems, hsk, hlim, rfl⟩ :=
    elaborate_optHop_eq p e ls1 ls2 rv rtypes dir pred1 optPred items skip limit hep hrv.1 hnoAgg helab
  unfold Cypher.run optHopQuery at hrun
  change ((evalClause ⟨embedGraph G, params, procs⟩ [[]] (.match false [.mk none (.mk (.mk (some p) ls1 none) [])] pred1) >>=
    fun t1 => evalClause ⟨embedGraph G, params, procs⟩ t1
      (.match true [.mk none (.mk (.mk (some p) [] none) [(.mk rv rtypes none dir none, .mk (some e) ls2 none)])] optPred) >>=
    fun t2 => evalClause ⟨embedGraph G, params, procs⟩ t2 (.return (.mk false false items [] skip limit)) >>=
    fun t3 => Except.ok t3) >>= fun r0 => Except.ok r0) = .ok rows at hrun
  simp only [bind_ok, Except.ok.injEq] at hrun
  obtain ⟨r0, ⟨t1, ht1, t2, ht2, t3, hret, rfl⟩, rfl⟩ := hrun
  obtain ⟨grs1, hgrs1, hshape1⟩ :=
    evalClause_match_node_shape G params procs p ls1 pred1 hcorePred1 hn1 ht1
  obtain ⟨grs2, hgrs2, hrel2⟩ :=
    evalClause_optional_hop G hu params procs p e hep rv hrv ls2 rtypes dir hdir optPred hcoreOpt hrhs hshape1 ht2
  have happlyEval : eval G (.graphApply .optional [p] (rv.toList ++ [e]) .null n1 rhs) emptyRow = some grs2 := by
    simp only [Option.map_eq_some'] at hgrs2
    obtain ⟨gparts, hgparts, rfl⟩ := hgrs2
    simp only [eval, ↓reduceIte, Option.bind_eq_bind, hgrs1, Option.bind_some, Option.pure_def]
    simp only [Option.bind_eq_bind] at hgparts
    change (List.mapM (fun l => (eval G rhs (restrict l [p])).bind fun rs => applyRows ApplyKind.optional l (rv.toList ++ [e]) rs) grs1).bind (fun parts => some parts.flatten) = some gparts.flatten
    rw [hgparts]; rfl
  exact plainReturn_correct G params procs happlyEval hrel2 items skip limit hnoAgg hnd hcoreItems hgitems hsk hlim hret

/-- **End-to-End Correctness for `MATCH (p:L1) [WHERE p1] OPTIONAL MATCH (p)-[rv:R dir]->(e:L2) [WHERE p2] RETURN items [SKIP s] [LIMIT l]`:** -/
theorem end_to_end_optional_hop_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (hval : validateMapping m = .ok ())
    (params : List (String × Value)) (procs : Procs)
    (p e : String) (hep : e ≠ p) (rv : Option String) (hrv : rv ≠ some p ∧ rv ≠ some e)
    (ls1 ls2 rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (pred1 optPred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : Cypher.itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred1 : ∀ q, pred1 = some q → ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr q)
    (hcoreOpt : ∀ q, optPred = some q → ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr q)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr)
    {sql' : Sql.Query}
    (hcomp : compileCypher m (optHopQuery p e ls1 ls2 rv rtypes dir pred1 optPred items skip limit) = .ok sql')
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (optHopQuery p e ls1 ls2 rv rtypes dir pred1 optPred items skip limit) = .ok rows) :
    Sql.ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((Sql.evalQuery db sql').map outS) := by
  have hu : (graphOf m db).UniqueNodeKeys :=
    graphOf_uniqueNodeKeys hv (validateMapping_nodup hval)
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  exact end_to_end m db hv href hnn params procs _ helab hcomp
    (fun hr => elaboration_correct_optional_hop_return (graphOf m db) hu params procs
      p e hep rv hrv ls1 ls2 rtypes dir hdir pred1 optPred items skip limit
      hnoAgg hnd hcorePred1 hcoreOpt hcoreItems helab hr)
    hrun

/-! ### Standalone `OPTIONAL MATCH` node (`MATCH (p:L1) OPTIONAL MATCH (e:L2) RETURN items`) -/

/-- AST of `MATCH (p:ls1) [WHERE pred1] OPTIONAL MATCH (e:ls2) [WHERE optPred] RETURN items [SKIP skip] [LIMIT limit]`. -/
def optNodeQuery (p e : String) (ls1 ls2 : List String)
    (pred1 optPred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr) : Cypher.Query :=
  .mk [
    .match false [.mk none (.mk (.mk (some p) ls1 none) [])] pred1,
    .match true [.mk none (.mk (.mk (some e) ls2 none) [])] optPred,
    .return (.mk false false items [] skip limit)
  ] []

theorem elaborate_optNode_eq (p e : String) (ls1 ls2 : List String)
    (pred1 optPred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hep : e ≠ p) (hnoAgg : itemsAgg items = false)
    {plan : GraphIR.Plan}
    (helab : elaborate (optNodeQuery p e ls1 ls2 pred1 optPred items skip limit) = .ok plan) :
    ∃ n1 rhs gitems sk lim,
      (match pred1 with
        | none => Except.ok (GraphIR.Node.graphNodeScan "default" p (elabLabels ls1))
        | some q => elabExpr q >>= fun gq =>
            Except.ok (GraphIR.Node.graphFilter gq (.graphNodeScan "default" p (elabLabels ls1)))) = .ok n1 ∧
      (match optPred with
        | none => Except.ok (GraphIR.Node.graphApply .inner [] [e] .null (.graphCorrelate [p])
            (.graphNodeScan "default" e (elabLabels ls2)))
        | some q => elabExpr q >>= fun gq =>
            Except.ok (GraphIR.Node.graphFilter gq
              (.graphApply .inner [] [e] .null (.graphCorrelate [p])
                (.graphNodeScan "default" e (elabLabels ls2))))) = .ok rhs ∧
      items.mapM (fun | .mk ex name _ => do pure (⟨name, ← elabExpr ex⟩ : ProjectionItem)) = .ok gitems ∧
      elabConstNat "SKIP" skip = .ok sk ∧
      elabConstNat "LIMIT" limit = .ok lim ∧
      plan = ⟨cypherPolicy, .graphReturn (gitems.map ProjectionItem.alias) .rowSet
        (match sk, lim with
          | none, none => .graphProject .replaceScope gitems .propagateError
              (.graphApply .optional [p] [e] .null n1 rhs)
          | s, l => .graphSlice (s.getD 0) l none (.graphProject .replaceScope gitems .propagateError
              (.graphApply .optional [p] [e] .null n1 rhs)))⟩ := by
  have hnotc_e : ([p].contains e) = false := by simp [hep]
  have hfresh : (([PatternPart.mk none (.mk (.mk (some e) ls2 none) [])].flatMap PatternPart.vars).filter
      (![p].contains ·)) = [e] := by
    simp [PatternPart.vars, NodePat.var?, hep]
  have hm1_parts : elabMatchParts none [] .graphOneRow
      [.mk none (.mk (.mk (some p) ls1 none) [])] =
      .ok (.graphNodeScan "default" p (elabLabels ls1), [p]) := by
    simp [elabMatchParts, elabPatternPart, elabChain, elabPropMapFilters, bind, Except.bind, pure, Except.pure]
  have hm2_parts : elabMatchParts none [p] (.graphCorrelate [p])
      [.mk none (.mk (.mk (some e) ls2 none) [])] =
      .ok (.graphApply .inner [] [e] .null (.graphCorrelate [p]) (.graphNodeScan "default" e (elabLabels ls2)),
        [p, e]) := by
    simp [elabMatchParts, elabPatternPart, hnotc_e, hep, elabChain, elabPropMapFilters,
      bind, Except.bind, pure, Except.pure]
  simp only [optNodeQuery, elaborate, elabClauses, elabUnions, elabClause, matchHistoryName_node, matchHistoryName_hop,
    Option.isSome_none, elabProjection, hnoAgg, Bool.false_eq_true, if_false, List.nil_append, List.append_nil,
    List.isEmpty_nil, if_true, bind_ok, pure_ok, Except.ok.injEq] at helab
  obtain ⟨root0, ⟨⟨n1, sc1, f1⟩, hm1, hrest1⟩, root1, hr1, rfl⟩ := helab
  cases hr1
  simp only [Bool.false_eq_true, ↓reduceIte, hm1_parts, bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm1
  have hf1 : f1 = false ∧ sc1 = [p] ∧
      (match pred1 with
        | none => Except.ok (GraphIR.Node.graphNodeScan "default" p (elabLabels ls1))
        | some q => elabExpr q >>= fun gq =>
            Except.ok (GraphIR.Node.graphFilter gq (.graphNodeScan "default" p (elabLabels ls1)))) = .ok n1 := by
    cases pred1 with
    | none =>
      obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, y, rfl, rfl, rfl, rfl⟩ := hm1
      exact ⟨rfl, rfl, rfl⟩
    | some q =>
      obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, hm1'⟩ := hm1
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm1'
      obtain ⟨gq, hgq, y, rfl, rfl, rfl, rfl⟩ := hm1'
      exact ⟨rfl, rfl, by simp [hgq, bind, Except.bind]⟩
  obtain ⟨rfl, rfl, hn1⟩ := hf1
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest1
  obtain ⟨⟨n2, sc2, f2⟩, hm2, hrest2⟩ := hrest1
  simp only [hm2_parts, bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm2
  obtain ⟨⟨rhs0, rhsSc⟩, ⟨rfl, rfl⟩, hm2'⟩ := hm2
  have hf2 : f2 = false ∧
      ∃ rhs,
        (match optPred with
          | none => Except.ok (GraphIR.Node.graphApply .inner [] [e] .null (.graphCorrelate [p])
              (.graphNodeScan "default" e (elabLabels ls2)))
          | some q => elabExpr q >>= fun gq =>
              Except.ok (GraphIR.Node.graphFilter gq
                (.graphApply .inner [] [e] .null (.graphCorrelate [p])
                  (.graphNodeScan "default" e (elabLabels ls2))))) = .ok rhs ∧
        n2 = .graphApply .optional [p] [e] .null n1 rhs := by
    cases optPred with
    | none =>
      obtain ⟨rhs, rfl, rfl, _, rfl⟩ := hm2'
      exact ⟨rfl, _, rfl, by rw [hfresh]⟩
    | some q =>
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm2'
      obtain ⟨gq, hgq, rhs, rfl, rfl, _, rfl⟩ := hm2'
      exact ⟨rfl, .graphFilter gq (.graphApply .inner [] [e] .null (.graphCorrelate [p])
          (.graphNodeScan "default" e (elabLabels ls2))),
        by simp [hgq, bind, Except.bind], by rw [hfresh]⟩
  obtain ⟨rfl, rhs, hrhs, rfl⟩ := hf2
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest2
  obtain ⟨⟨retNode, retFields, retIsRet⟩,
    ⟨⟨sliceNode, sliceFields⟩,
      ⟨gitems, hgitems, ⟨pNode, pFields⟩, hpNode, y1, hy1, sk, hsk, lim, hlim, hslice⟩,
      hretNode⟩, hfinal⟩ := hrest2
  cases hpNode; cases hy1; cases hslice; cases hretNode
  simp only [if_true, Except.ok.injEq] at hfinal
  subst hfinal
  exact ⟨n1, rhs, gitems, sk, lim, hn1, hrhs, hgitems, hsk, hlim, rfl⟩

/-- **Elaboration correctness for `MATCH (p:L1) [WHERE p1] OPTIONAL MATCH (e:L2) [WHERE p2] RETURN items [SKIP s] [LIMIT l]`:** -/
theorem elaboration_correct_optional_node_return
    (G : PGraph CypherScalar) (params : List (String × Value)) (procs : Procs)
    (p e : String) (hep : e ≠ p) (ls1 ls2 : List String)
    (pred1 optPred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred1 : ∀ q, pred1 = some q → ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr q)
    (hcoreOpt : ∀ q, optPred = some q → ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr q)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr)
    {plan : GraphIR.Plan}
    (helab : elaborate (optNodeQuery p e ls1 ls2 pred1 optPred items skip limit) = .ok plan)
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph G, params, procs⟩
      (optNodeQuery p e ls1 ls2 pred1 optPred items skip limit) = .ok rows) :
    ∃ grows, CypherLean.run G plan = some grows ∧ Forall2 (OutRowRel G) rows grows := by
  let E : Env := ⟨embedGraph G, params, procs⟩
  obtain ⟨n1, rhs, gitems, sk, lim, hn1, hrhs, hgitems, hsk, hlim, rfl⟩ :=
    elaborate_optNode_eq p e ls1 ls2 pred1 optPred items skip limit hep hnoAgg helab
  unfold Cypher.run optNodeQuery at hrun
  change ((evalClause E [[]] (.match false [.mk none (.mk (.mk (some p) ls1 none) [])] pred1) >>=
    fun t1 => evalClause E t1 (.match true [.mk none (.mk (.mk (some e) ls2 none) [])] optPred) >>=
    fun t2 => evalClause E t2 (.return (.mk false false items [] skip limit)) >>=
    fun t3 => Except.ok t3) >>= fun r0 => Except.ok r0) = .ok rows at hrun
  simp only [bind_ok, Except.ok.injEq] at hrun
  obtain ⟨r0, ⟨t1, ht1, t2, ht2, t3, hret, rfl⟩, rfl⟩ := hrun
  obtain ⟨grs1, hgrs1, hshape1⟩ :=
    evalClause_match_node_shape G params procs p ls1 pred1 hcorePred1 hn1 ht1
  -- Evaluate `OPTIONAL MATCH (e:ls2) [WHERE optPred]` over `t1`
  let part : PatternPart := .mk none (.mk (.mk (some e) ls2 none) [])
  change evalClause E t1 (.match true [part] optPred) = .ok t2 at ht2
  rw [evalClause_match_eq] at ht2
  simp only [Bool.true_and, bind_ok, pure_ok] at ht2
  obtain ⟨out, hout, rfl⟩ := ht2
  -- Scan `e` once via indexed helper
  have hscanE_aux : ∀ (k : Nat) (ns : List (GNode CypherScalar)),
      (∀ j n, ns[j]? = some n → G.nodes[k + j]? = some n) →
      ∃ rs, (mapIdxFrom embedNode k ns).filterM
        (fun n => if !labelsMatch ls2 n.labels then pure false else propsMatch n.props .null) = .ok rs ∧
      Forall2 (fun nr gn => G.nodes[nr.id]? = some gn) rs
        (ns.filter fun n => nodeLabelMatch (elabLabels ls2) n) := by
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
      have hlab := labelsMatch_node ls2 n
      rw [mapIdxFrom, filterM_cons]
      cases hlm : nodeLabelMatch (elabLabels ls2) n with
      | false =>
        refine ⟨rsRest, ?_, ?_⟩
        · simp only [embedNode, hlab, hlm, Bool.not_false, ↓reduceIte, bind, Except.bind, pure, Except.pure]
          simp only [pure, Except.pure] at hrsRest; rw [hrsRest]; rfl
        · simp [hlm, hrelRest]
      | true =>
        refine ⟨embedNode k n :: rsRest, ?_, ?_⟩
        · simp only [embedNode, hlab, hlm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (propsMatch (embedProps n.props) .null >>= fun b =>
            List.filterM (fun n => if (!labelsMatch ls2 n.labels) = true then pure false else propsMatch n.props .null)
              (mapIdxFrom embedNode (k + 1) rest) >>= fun ys =>
            Except.ok (if b = true then embedNode k n :: ys else ys)) = Except.ok (embedNode k n :: rsRest)
          rw [hrsRest]; rfl
        · simp only [List.filter_cons, hlm, ↓reduceIte]; exact .cons hn0 hrelRest
  obtain ⟨scanE, hscanE, hscanEIdx⟩ := hscanE_aux 0 G.nodes (fun j n h => by simpa using h)
  have hper : ∀ {ts : List Cypher.Row} {gs : List (BRow CypherScalar)} {os : List (List Cypher.Row)},
      Forall2 (fun r gr => ∃ i n, G.nodes[i]? = some n ∧ r = [(p, .node i)] ∧ gr = setB emptyRow p (.node n)) ts gs →
      ts.mapM (fun r => do
        let ms ← matchParts E r [] [part]
        let kept ← ms.filterM fun (q : Cypher.Row × List Nat) => evalOptPredFn E optPred q.1
        if kept.isEmpty then
          let fresh := ([part].flatMap PatternPart.vars).filter (!r.has ·)
          return [fresh.foldl (fun (row : Cypher.Row) x => row.bindV x .null) r]
        else return kept.map Prod.fst) = .ok os →
      ∃ gparts,
        (gs.mapM fun l => do
          let rs ← eval G rhs (restrict l [p])
          applyRows .optional l [e] rs) = some gparts ∧
        Forall2 (RowRel G) os.flatten gparts.flatten := by
    intro ts gs os hsh hm
    induction hsh generalizing os with
    | nil => simp only [List.mapM_nil, pure_ok] at hm; subst hm; exact ⟨[], rfl, .nil⟩
    | @cons r l ts' gs' hr htail ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hm
      obtain ⟨o0, ⟨ms, hms, kept, hkept, ho0⟩, orest, horest, rfl⟩ := hm
      obtain ⟨i, n, hni, rfl, rfl⟩ := hr
      obtain ⟨grest, hgrest, hrelRest⟩ := ih horest
      have hnot_e : ([(p, Value.node i)] : Cypher.Row).lookup e = none := by
        have hbeq : (e == p) = false := beq_false_of_ne hep
        simp [List.lookup, hbeq]
      have hmatchE : matchNode E [(p, .node i)] (.mk (some e) ls2 none) =
          .ok (scanE.map fun nr => (Row.bindV [(p, .node i)] e (.node nr.id), nr.id)) := by
        unfold matchNode
        simp only [evalOpt, Option.getD_none, Option.bind, hnot_e, E, embedGraph,
          bind, Except.bind, pure, Except.pure]
        simp only [pure, Except.pure] at hscanE
        erw [hscanE]
      have hms_val : matchParts E [(p, .node i)] [] [part] =
          .ok (scanE.map fun nr => (Row.bindV [(p, .node i)] e (.node nr.id), ([] : List Nat))) := by
        unfold matchParts matchElem
        simp only [part, bind, Except.bind, pure, Except.pure]
        rw [hmatchE]
        have h1 : ∀ xs : List (Cypher.Row × Nat),
            xs.mapM (fun (r1, s) => (Except.ok [(r1, ([] : List Nat), s, ([] : List (Nat × Nat)))] : Result _)) =
              .ok (xs.map fun p => [(p.1, [], p.2, [])]) := by
          intro xs; induction xs with
          | nil => rfl
          | cons x rest ih' => rw [List.mapM_cons, ih']; rfl
        dsimp only
        have h2 : ∀ (xs : List (Cypher.Row × Nat)),
            xs.mapM (m := Result) (fun (r1, s) => do
              let cs ← matchChain E r1 [] s []
              pure (cs.map fun (r2, u, st) => ((r2 : Cypher.Row), u, s, st))) =
            .ok (xs.map fun p => [(p.1, [], p.2, [])]) := by
          intro xs; induction xs with
          | nil => rfl
          | cons x rest ih' => rw [List.mapM_cons, ih']; rfl
        have h2' := h2 (scanE.map fun nr => (Row.bindV [(p, .node i)] e (.node nr.id), nr.id))
        simp only [bind, Except.bind, pure, Except.pure] at h2'
        rw [h2']
        dsimp only
        have h3 : ∀ (xs : List (Cypher.Row × List Nat × Nat × List (Nat × Nat))),
            xs.mapM (fun (r1, u, _, _) => matchParts E r1 u []) = .ok (xs.map fun z => [(z.1, z.2.1)]) := by
          intro xs; induction xs with
          | nil => rfl
          | cons x rest ih' => rw [List.mapM_cons, ih']; rfl
        rw [h3]
        simp only [Except.ok.injEq]
        clear h1 h2 h3 hmatchE hscanE hscanEIdx hms hkept ho0
        clear h2'
        induction scanE with
        | nil => rfl
        | cons x rest ih' =>
          simpa only [List.map_cons, List.flatten_cons, List.singleton_append] using
            congrArg ((Row.bindV [(p, .node i)] e (.node x.id), ([] : List Nat)) :: ·) ih'
      rw [hms_val] at hms; cases hms
      have hrow0 : RowRel G [(p, .node i)] (setB emptyRow p (.node n)) := by
        intro k w hlk
        simp only [List.lookup] at hlk
        by_cases hkp : k = p
        · subst hkp; simp at hlk; subst hlk; simp [setB, ValRel.node hni]
        · have hbeq : (k == p) = false := beq_false_of_ne hkp
          simp [hbeq] at hlk
      have hrestr : restrict (setB emptyRow p (.node n)) [p] = setB emptyRow p (.node n) := by
        funext x; simp only [restrict, setB, emptyRow, List.mem_singleton]
        by_cases hxp : x = p <;> simp [hxp]
      have hmerge_setB : ∀ m : GNode CypherScalar,
          merge (setB emptyRow p (.node n)) (setB emptyRow e (.node m)) [e] =
          setB (setB emptyRow p (.node n)) e (.node m) := by
        intro m; funext x
        simp only [merge, setB, emptyRow, List.mem_singleton]
        by_cases hxe : x = e <;> simp [hxe]
      have hinner_eval : eval G (.graphApply .inner [] [e] .null (.graphCorrelate [p])
          (.graphNodeScan "default" e (elabLabels ls2))) (setB emptyRow p (.node n)) =
          some ((G.nodes.filter fun m => nodeLabelMatch (elabLabels ls2) m).map fun m =>
            setB (setB emptyRow p (.node n)) e (.node m)) := by
        simp only [eval, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, Option.bind, List.mapM_cons,
          List.mapM_nil, applyRows, Option.pure_def, List.flatten_cons, List.flatten_nil,
          List.append_nil, List.map_map, Option.some.injEq]
        apply List.map_congr_left
        intro m _
        exact hmerge_setB m
      have hscanRel : Forall2 (RowRel G)
          (scanE.map fun nr => Row.bindV [(p, Value.node i)] e (.node nr.id))
          ((G.nodes.filter fun m => nodeLabelMatch (elabLabels ls2) m).map fun m =>
            setB (setB emptyRow p (.node n)) e (.node m)) :=
        hscanEIdx.map (fun nr m hm => rowRel_bindV_mc hrow0 e (.node hm))
      have hfilt_fst : ∀ (predFn : Cypher.Row → Result Bool) (xs : List (Cypher.Row × List Nat)) {ys : List (Cypher.Row × List Nat)},
          xs.filterM (fun q => predFn q.1) = .ok ys →
          (xs.map Prod.fst).filterM predFn = .ok (ys.map Prod.fst) := by
        intro predFn xs
        induction xs with
        | nil => intro ys h; cases h; rfl
        | cons x rest ih' =>
          intro ys h
          rw [filterM_cons] at h
          simp only [bind_ok, pure_ok] at h
          obtain ⟨b, hb, ys', hys', hEq⟩ := h; cases hEq
          rw [List.map_cons, filterM_cons]
          simp only [hb, ih' hys', bind, Except.bind, pure, Except.pure]
          cases b <;> rfl
      have hkept_fst := hfilt_fst (evalOptPredFn E optPred)
        (scanE.map fun nr => (Row.bindV [(p, Value.node i)] e (.node nr.id), ([] : List Nat))) hkept
      have hmap_fst : (scanE.map fun nr => (Row.bindV [(p, Value.node i)] e (.node nr.id), ([] : List Nat))).map Prod.fst =
          scanE.map fun nr => Row.bindV [(p, Value.node i)] e (.node nr.id) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap_fst] at hkept_fst
      have hrhs_eval : ∃ grs_rhs,
          eval G rhs (restrict (setB emptyRow p (.node n)) [p]) = some grs_rhs ∧
          Forall2 (RowRel G) (kept.map Prod.fst) grs_rhs ∧
          ∀ gr' ∈ grs_rhs, gr' p = .node n ∧ ∀ x, x ≠ p → x ≠ e → gr' x = .null := by
        rw [hrestr]
        cases optPred with
        | none =>
          simp only [Except.ok.injEq] at hrhs; subst hrhs
          change (scanE.map _).filterM (fun _ => (pure true : Result Bool)) = .ok (kept.map Prod.fst) at hkept_fst
          have hkeq : kept.map Prod.fst = scanE.map fun nr => Row.bindV [(p, Value.node i)] e (.node nr.id) := by
            have : ∀ l' : List Cypher.Row, l'.filterM (fun _ => (pure true : Result Bool)) = .ok l' := by
              intro l'; induction l' with
              | nil => rfl
              | cons x xs' ih' => rw [filterM_cons, ih']; rfl
            rw [this] at hkept_fst; exact (Except.ok.inj hkept_fst).symm
          rw [hkeq]
          refine ⟨_, hinner_eval, hscanRel, ?_⟩
          intro gr' hmem
          simp only [List.mem_map] at hmem
          obtain ⟨m, _, rfl⟩ := hmem
          exact ⟨by simp [setB, Ne.symm hep], fun x hxp hxe => by simp [setB, emptyRow, hxp, hxe]⟩
        | some q =>
          simp only [bind_ok, Except.ok.injEq] at hrhs
          obtain ⟨gq, hgq, rfl⟩ := hrhs
          obtain ⟨fq, hfq⟩ := elabExpr_denote_isSome hgq
          change (scanE.map _).filterM (fun row => do pure ((← Value.truth (← evalE E none row q)) == some true)) =
            .ok (kept.map Prod.fst) at hkept_fst
          refine ⟨_, by
            change (denote gq >>= fun f =>
              eval G (.graphApply .inner [] [e] .null (.graphCorrelate [p])
                (.graphNodeScan "default" e (elabLabels ls2))) (setB emptyRow p (.node n)) >>= fun rows =>
              some (rows.filter fun r => truthG (f r) == some true)) = _
            rw [hfq, hinner_eval]
            rfl,
            filter_rowRel hgq hscanRel (fun r' gr' hr' _ => hcoreOpt q rfl r' gr' hr') hkept_fst hfq, ?_⟩
          intro gr' hmem
          have hmem' := (List.mem_filter.mp hmem).1
          simp only [List.mem_map] at hmem'
          obtain ⟨m, _, rfl⟩ := hmem'
          exact ⟨by simp [setB, Ne.symm hep], fun x hxp hxe => by simp [setB, emptyRow, hxp, hxe]⟩
      obtain ⟨grs_rhs, hgrs_rhs, hrel_rhs, hinv_rhs⟩ := hrhs_eval
      have hlen_rhs := Forall2.length hrel_rhs
      have hempty_iff : kept.isEmpty = grs_rhs.isEmpty := by
        cases kept <;> cases grs_rhs <;> simp at hlen_rhs ⊢
      have hfresh_row : ([part].flatMap PatternPart.vars).filter (fun x => !Row.has [(p, Value.node i)] x) = [e] := by
        have hpe : (p == e) = false := beq_false_of_ne (Ne.symm hep)
        simp [part, PatternPart.vars, NodePat.var?, Row.has, hpe]
      refine ⟨(if grs_rhs.isEmpty then [merge (setB emptyRow p (.node n)) emptyRow [e]]
          else grs_rhs.map (merge (setB emptyRow p (.node n)) · [e])) :: grest, ?_, ?_⟩
      · simp only [List.mapM_cons]
        change ((eval G rhs (restrict (setB emptyRow p (.node n)) [p]) >>= fun rs =>
            applyRows .optional (setB emptyRow p (.node n)) [e] rs) >>= fun a =>
          (gs'.mapM fun l => do
            let rs ← eval G rhs (restrict l [p])
            applyRows .optional l [e] rs) >>= fun rest =>
          some (a :: rest)) = _
        rw [hgrs_rhs, hgrest]; rfl
      · simp only [List.flatten_cons]
        apply Forall2.append _ hrelRest
        rw [hempty_iff] at ho0
        cases hge : grs_rhs.isEmpty with
        | true =>
          simp only [hge, ↓reduceIte, pure_ok] at ho0 ⊢
          subst ho0
          rw [hfresh_row]
          exact .cons (rowRel_null_foldl [e] hrow0) .nil
        | false =>
          simp only [hge, Bool.false_eq_true, ↓reduceIte, pure_ok] at ho0 ⊢
          subst ho0
          have hmapRel : ∀ {xs : List Cypher.Row} {ys : List (BRow CypherScalar)},
              Forall2 (RowRel G) xs ys →
              (∀ gr' ∈ ys, gr' p = .node n ∧ ∀ x, x ≠ p → x ≠ e → gr' x = .null) →
              Forall2 (RowRel G) xs (ys.map (merge (setB emptyRow p (.node n)) · [e])) := by
            intro xs ys hrel' hinv'
            induction hrel' with
            | nil => exact .nil
            | @cons x' y' xs'' ys'' hxy' htl' ih' =>
              obtain ⟨hgp, hoth⟩ := hinv' y' (List.mem_cons_self ..)
              refine .cons ?_ (ih' (fun z hz => hinv' z (List.mem_cons_of_mem _ hz)))
              intro k w hlk
              have hv := hxy' k w hlk
              have hmEq : merge (setB emptyRow p (.node n)) y' [e] k = y' k := by
                simp only [merge, setB, emptyRow, List.mem_singleton]
                by_cases hke : k = e
                · simp [hke]
                · by_cases hkp : k = p
                  · subst hkp; simp [hke, hgp]
                  · simp [hke, hkp, hoth k hkp hke]
              change ValRel G w (merge (setB emptyRow p (.node n)) y' [e] k)
              rwa [hmEq]
          exact hmapRel hrel_rhs hinv_rhs
  obtain ⟨gparts, hgparts, hrel2⟩ := hper hshape1 hout
  have happlyEval : eval G (.graphApply .optional [p] [e] .null n1 rhs) emptyRow = some gparts.flatten := by
    simp only [eval, ↓reduceIte, Option.bind_eq_bind, hgrs1, Option.bind_some, Option.pure_def]
    have h1 : (grs1.mapM fun l => (eval G rhs (restrict l [p])).bind fun rs => applyRows .optional l [e] rs) = some gparts := hgparts
    change (grs1.mapM fun l => (eval G rhs (restrict l [p])).bind fun rs => applyRows .optional l [e] rs).bind (fun parts => some parts.flatten) = some gparts.flatten
    rw [h1]; rfl
  exact plainReturn_correct G params procs happlyEval hrel2 items skip limit hnoAgg hnd hcoreItems hgitems hsk hlim hret

/-- **End-to-End Correctness for `MATCH (p:L1) [WHERE p1] OPTIONAL MATCH (e:L2) [WHERE p2] RETURN items [SKIP s] [LIMIT l]`:** -/
theorem end_to_end_optional_node_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Value)) (procs : Procs)
    (p e : String) (hep : e ≠ p) (ls1 ls2 : List String)
    (pred1 optPred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : Cypher.itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred1 : ∀ q, pred1 = some q → ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr q)
    (hcoreOpt : ∀ q, optPred = some q → ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr q)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr)
    {sql' : Sql.Query}
    (hcomp : compileCypher m (optNodeQuery p e ls1 ls2 pred1 optPred items skip limit) = .ok sql')
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (optNodeQuery p e ls1 ls2 pred1 optPred items skip limit) = .ok rows) :
    Sql.ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((Sql.evalQuery db sql').map outS) := by
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  exact end_to_end m db hv href hnn params procs _ helab hcomp
    (fun hr => elaboration_correct_optional_node_return (graphOf m db) params procs
      p e hep ls1 ls2 pred1 optPred items skip limit hnoAgg hnd hcorePred1 hcoreOpt hcoreItems helab hr)
    hrun

/-! ## Section 3: Aggregation (`GROUP BY` + `count(*)`, `count(e)`, `count(DISTINCT e)`) -/

/-- Supported items in an aggregating `RETURN`:
- grouping key expression (`e.hasAgg = false`, `CoreExpr`, exact-equiv scalar/node values)
- `count(*)`
- `count(a)` (with `a.hasAgg = false` and `CoreExpr`)
- `count(DISTINCT a)` (with `a.hasAgg = false`, `CoreExpr`, and exact-equiv values) -/
inductive CoreAggItem (G : PGraph CypherScalar) (E : Env) : Cypher.Item → Prop where
  | group (e : Cypher.Expr) (name : String) (expl : Bool) :
      e.hasAgg = false →
      (∀ r gr, RowRel G r gr → CoreExpr G E r gr e) →
      (∀ r v, evalE E none r e = .ok v → ExactEquivVal v) →
      CoreAggItem G E (.mk e name expl)
  | countStar (name : String) (expl : Bool) :
      CoreAggItem G E (.mk .countStar name expl)
  | countExpr (fnName : String) (a : Cypher.Expr) (name : String) (expl : Bool) :
      fnName.toLower = "count" →
      a.hasAgg = false →
      (∀ r gr, RowRel G r gr → CoreExpr G E r gr a) →
      CoreAggItem G E (.mk (.fn fnName false [a]) name expl)
  | countDistinct (fnName : String) (a : Cypher.Expr) (name : String) (expl : Bool) :
      fnName.toLower = "count" →
      a.hasAgg = false →
      (∀ r gr, RowRel G r gr → CoreExpr G E r gr a) →
      (∀ r v, evalE E none r a = .ok v → ExactEquivVal v) →
      CoreAggItem G E (.mk (.fn fnName true [a]) name expl)

private theorem isAggregateName_count (fnName : String) (h : fnName.toLower = "count") :
    isAggregateName fnName = true := by
  simp [isAggregateName, aggregateNames, h]

private theorem hasAgg_fn_count (fnName : String) (dist : Bool) (a : Cypher.Expr)
    (h : fnName.toLower = "count") :
    (Cypher.Expr.fn fnName dist [a]).hasAgg = true := by
  simp [Expr.hasAgg, isAggregateName_count fnName h]

private theorem evalGroupKeys_rel
    {G : PGraph CypherScalar} {params : List (String × Value)} {procs : Procs}
    {r : Cypher.Row} {gr : BRow CypherScalar} (hrow : RowRel G r gr) :
    ∀ (items : List Cypher.Item) (grpItems : List ProjectionItem) (gs : List (String × Den CypherScalar))
      (ks : List Value),
      (∀ it ∈ items, CoreAggItem G ⟨embedGraph G, params, procs⟩ it) →
      (items.filter (!·.expr.hasAgg)).mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok grpItems →
      grpItems.mapM (fun it => (denote (α := CypherScalar) it.expr).map (it.alias, ·)) = some gs →
      groupKeys ⟨embedGraph G, params, procs⟩ r items = .ok ks →
      Forall2 (ValRel G) ks (gs.map (·.2 gr)) ∧ ∀ v ∈ ks, ExactEquivVal v := by
  intro items
  induction items with
  | nil =>
    intro grpItems gs ks _ hgi hgs hks
    simp only [List.filter_nil, List.mapM_nil, pure_ok] at hgi; subst hgi
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hgs; subst hgs
    change Except.ok [] = .ok ks at hks; cases hks
    exact ⟨.nil, fun _ h => by cases h⟩
  | cons it rest ih =>
    intro grpItems gs ks hcore hgi hgs hks
    have hci := hcore it (List.mem_cons_self ..)
    have hrest := fun x hx => hcore x (List.mem_cons_of_mem _ hx)
    cases hci with
    | group e name expl hno hce hex =>
      simp only [List.filter_cons, Item.expr, hno, Bool.not_false, ↓reduceIte,
        List.mapM_cons, bind_ok, pure_ok] at hgi
      obtain ⟨g0, ⟨ge, hge, rfl⟩, grest, hgrest, rfl⟩ := hgi
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some, Option.map_eq_some',
        Option.pure_def, Option.some.injEq] at hgs
      obtain ⟨p0, ⟨f0, hf0, rfl⟩, frest, hfrest, rfl⟩ := hgs
      rw [groupKeys] at hks
      simp only [hno, Bool.false_eq_true, ↓reduceIte, bind_ok, pure_ok] at hks
      obtain ⟨k0, hv0, v0, hv, krest, hkrest, rfl⟩ := hks
      cases hv
      obtain ⟨f0', hf0', hvr0⟩ := elabExpr_correct hrow (hce r gr hrow) hge hv0
      rw [hf0] at hf0'; cases hf0'
      obtain ⟨htail, htex⟩ := ih grest frest krest hrest hgrest hfrest hkrest
      refine ⟨.cons hvr0 htail, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hex r v hv0
      · exact htex v hv'
    | countStar name expl =>
      simp only [List.filter_cons, Item.expr, Expr.hasAgg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgi
      rw [groupKeys] at hks
      simp only [Expr.hasAgg, ↓reduceIte, except_pure_bind, List.nil_append, except_bind_pure] at hks
      exact ih grpItems gs ks hrest hgi hgs hks
    | countExpr fnName a name expl hfn hno _ =>
      have hha := hasAgg_fn_count fnName false a hfn
      simp only [List.filter_cons, Item.expr, hha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgi
      rw [groupKeys] at hks
      simp only [hha, ↓reduceIte, except_pure_bind, List.nil_append, except_bind_pure] at hks
      exact ih grpItems gs ks hrest hgi hgs hks
    | countDistinct fnName a name expl hfn hno _ _ =>
      have hha := hasAgg_fn_count fnName true a hfn
      simp only [List.filter_cons, Item.expr, hha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgi
      rw [groupKeys] at hks
      simp only [hha, ↓reduceIte, except_pure_bind, List.nil_append, except_bind_pure] at hks
      exact ih grpItems gs ks hrest hgi hgs hks

private theorem count_name_lower : "count".toLower = "count" := by
  unfold String.toLower String.map
  iterate 6 (rw [String.mapAux]; split <;> first | rfl | dsimp only)
  rename_i h
  exact False.elim (h (by rfl))

set_option maxHeartbeats 2000000 in
private theorem evalAggItem_rel
    {G : PGraph CypherScalar} (hndG : G.nodes.Nodup)
    {params : List (String × Value)} {procs : Procs}
    {gRows : List Cypher.Row} {gGrs : List (BRow CypherScalar)}
    (hgRel : Forall2 (RowRel G) gRows gGrs)
    {it : Cypher.Item} (hcore : CoreAggItem G ⟨embedGraph G, params, procs⟩ it)
    (hha : it.expr.hasAgg = true)
    {ac : AggCall} (hac : elabAggCall it = .ok ac)
    {da : String × AggKind × Bool × Option (Den CypherScalar)}
    (hda : (do
      let f ← match ac.arg with | some e => (denote (α := CypherScalar) e).map some | none => some none
      pure (ac.alias, ac.kind, ac.distinct, f)) = some da)
    {rep : Cypher.Row} {v : Value}
    (hv : evalE ⟨embedGraph G, params, procs⟩ (some gRows) rep it.expr = .ok v) :
    ∃ gv, aggG da.2.1 da.2.2.1 da.2.2.2 gGrs = some gv ∧ ValRel G v gv := by
  let E : Env := ⟨embedGraph G, params, procs⟩
  cases hcore with
  | group _ _ _ hno _ _ =>
    simp [Item.expr, hno] at hha
  | countStar name expl =>
    simp only [elabAggCall, Except.ok.injEq] at hac; subst hac
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Option.bind] at hda; subst hda
    change Except.ok (Value.int gRows.length) = .ok v at hv; cases hv
    refine ⟨.scalar (Scalar.ofNat gGrs.length), rfl, ?_⟩
    rw [Forall2.length hgRel]
    exact ValRel.scalar (s := .int gGrs.length)
  | countExpr fnName a name expl hfn _ hca =>
    rw [elabAggCall] at hac <;> try exact hfn
    simp only [bind_ok, Except.ok.injEq] at hac
    obtain ⟨ga, hga, rfl⟩ := hac
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.map_eq_some',
      Option.pure_def, Option.some.injEq] at hda
    obtain ⟨_, ⟨fa, hfa, rfl⟩, rfl⟩ := hda
    have hcount : isAggregateName fnName.toLower = true := by
      rw [hfn]
      exact isAggregateName_count _ count_name_lower
    rw [Item.expr, evalE_groupFunction _ _ _ _ _ _ hcount, hfn] at hv
    change (gRows.mapM (fun row => evalEs E none row [a]) >>= fun argss =>
      aggregate "count" _ argss) = .ok v at hv
    simp only [bind_ok] at hv
    obtain ⟨argss, hargss, hagg⟩ := hv
    change Except.ok (Value.int ((argss.map (·.headD .null)).filter (!·.isNull)).length) = .ok v at hagg
    simp only [Except.ok.injEq] at hagg
    subst hagg
    -- Relate `argss.map (·.headD .null)` to `gGrs.map fa`
    have hargsRel : Forall2 (ValRel G) (argss.map (·.headD .null)) (gGrs.map fa) := by
      clear hha
      induction hgRel generalizing argss with
      | nil => simp only [List.mapM_nil, pure_ok] at hargss; subst hargss; exact .nil
      | @cons r gr rs' grs' hr htl ih =>
        simp only [List.mapM_cons, bind_ok, pure_ok] at hargss
        obtain ⟨a0, ha0, arest, harest, rfl⟩ := hargss
        change (evalE E none r a >>= fun x => Except.ok [x]) = .ok a0 at ha0
        simp only [bind_ok, Except.ok.injEq] at ha0
        obtain ⟨x0, hx0, rfl⟩ := ha0
        obtain ⟨fa', hfa', hvr⟩ := elabExpr_correct hr (hca r gr hr) hga hx0
        rw [hfa] at hfa'; cases hfa'
        exact .cons hvr (ih arest harest)
    have hnonNull := hargsRel.filter (p := fun x => !x.isNull) (q := fun x => !x.isNull)
      (fun _ _ h => congrArg (!·) h.isNull)
    refine ⟨.scalar (Scalar.ofNat ((gGrs.map fa).filter (!·.isNull)).length), rfl, ?_⟩
    rw [Forall2.length hnonNull]
    exact ValRel.scalar (s := .int _)
  | countDistinct fnName a name expl hfn _ hca hex =>
    rw [elabAggCall] at hac <;> try exact hfn
    simp only [bind_ok, Except.ok.injEq] at hac
    obtain ⟨ga, hga, rfl⟩ := hac
    simp only [Option.bind_eq_bind, Option.bind_eq_some, Option.map_eq_some',
      Option.pure_def, Option.some.injEq] at hda
    obtain ⟨_, ⟨fa, hfa, rfl⟩, rfl⟩ := hda
    have hcount : isAggregateName fnName.toLower = true := by
      rw [hfn]
      exact isAggregateName_count _ count_name_lower
    rw [Item.expr, evalE_groupFunction _ _ _ _ _ _ hcount, hfn] at hv
    change (gRows.mapM (fun row => evalEs E none row [a]) >>= fun argss =>
      aggregate "count" _ argss) = .ok v at hv
    simp only [bind_ok] at hv
    obtain ⟨argss, hargss, hagg⟩ := hv
    change Except.ok (Value.int (distinctBy Value.equiv ((argss.map (·.headD .null)).filter (!·.isNull))).length) = .ok v at hagg
    simp only [Except.ok.injEq] at hagg
    subst hagg
    have hargsRel : Forall2 (ValRel G) (argss.map (·.headD .null)) (gGrs.map fa) ∧
        ∀ x ∈ argss.map (·.headD .null), ExactEquivVal x := by
      clear hha
      induction hgRel generalizing argss with
      | nil => simp only [List.mapM_nil, pure_ok] at hargss; subst hargss; exact ⟨.nil, fun _ h => by cases h⟩
      | @cons r gr rs' grs' hr htl ih =>
        simp only [List.mapM_cons, bind_ok, pure_ok] at hargss
        obtain ⟨a0, ha0, arest, harest, rfl⟩ := hargss
        change (evalE E none r a >>= fun x => Except.ok [x]) = .ok a0 at ha0
        simp only [bind_ok, Except.ok.injEq] at ha0
        obtain ⟨x0, hx0, rfl⟩ := ha0
        obtain ⟨fa', hfa', hvr⟩ := elabExpr_correct hr (hca r gr hr) hga hx0
        rw [hfa] at hfa'; cases hfa'
        obtain ⟨htr, hte⟩ := ih arest harest
        refine ⟨.cons hvr htr, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hex r x hx0
        · exact hte x hx'
    obtain ⟨hrel_a, hex_a⟩ := hargsRel
    have hnonNull := hrel_a.filter (p := fun x => !x.isNull) (q := fun x => !x.isNull)
      (fun _ _ h => congrArg (!·) h.isNull)
    have hnonNullEx : ∀ x ∈ (argss.map (·.headD .null)).filter (!·.isNull), ExactEquivVal x :=
      fun x hx => hex_a x (List.mem_filter.mp hx).1
    -- Lift `hnonNull` to `(ExactEquivVal x ∧ ValRel G x y)` so we can apply `distinctBy_length_eq_uniqueBy_id`
    have hnonNull' : Forall2 (fun x y => ExactEquivVal x ∧ ValRel G x y)
        ((argss.map (·.headD .null)).filter (!·.isNull))
        ((gGrs.map fa).filter (!·.isNull)) := by
      clear hrel_a hex_a hargss
      generalize hxs : ((argss.map (·.headD .null)).filter (!·.isNull)) = xs at hnonNull hnonNullEx
      generalize hys : ((gGrs.map fa).filter (!·.isNull)) = ys at hnonNull
      clear hxs hys
      induction hnonNull with
      | nil => exact .nil
      | cons hxy _ ih =>
        exact .cons ⟨hnonNullEx _ (List.mem_cons_self ..), hxy⟩
          (ih (fun z hz => hnonNullEx z (List.mem_cons_of_mem _ hz)))
    have hlenEq := distinctBy_length_eq_uniqueBy_id
      (R := fun x y => ExactEquivVal x ∧ ValRel G x y) (eqv := Value.equiv)
      (fun a b c d hab hcd => ValRel.equiv_eq_decide hndG hab.2 hcd.2 hab.1 hcd.1)
      hnonNull'
    refine ⟨.scalar (Scalar.ofNat (uniqueBy id ((gGrs.map fa).filter (!·.isNull))).length), rfl, ?_⟩
    rw [hlenEq]
    exact ValRel.scalar (s := .int _)

private theorem aggItems_denote (G : PGraph CypherScalar) (E : Env) :
    ∀ (items : List Cypher.Item) {aggs : List AggCall},
      (∀ it ∈ items, CoreAggItem G E it) →
      (items.filter (·.expr.hasAgg)).mapM elabAggCall = .ok aggs →
      ∃ das, denoteAggs (α := CypherScalar) aggs = some das ∧
        das.map Prod.fst = (items.filter (·.expr.hasAgg)).map fun | .mk _ n _ => n := by
  intro items
  induction items with
  | nil =>
    intro aggs _ haggs
    simp only [List.filter_nil, List.mapM_nil, pure_ok] at haggs; subst haggs
    exact ⟨[], rfl, rfl⟩
  | cons it rest ih =>
    intro aggs hcore haggs
    have hci := hcore it (List.mem_cons_self ..)
    have hrest := fun x hx => hcore x (List.mem_cons_of_mem _ hx)
    cases hci with
    | group e name expl hno _ _ =>
      simp only [List.filter_cons, Item.expr, hno, Bool.false_eq_true, ↓reduceIte] at haggs ⊢
      exact ih hrest haggs
    | countStar name expl =>
      simp only [List.filter_cons, Item.expr, Expr.hasAgg, ↓reduceIte, List.mapM_cons,
        bind_ok, pure_ok] at haggs ⊢
      obtain ⟨a0, ha0, arest, harest, rfl⟩ := haggs
      simp only [elabAggCall, Except.ok.injEq] at ha0
      subst ha0
      obtain ⟨drest, hdrest, hnames⟩ := ih hrest harest
      exact ⟨(name, .countRows, false, none) :: drest, by simp [denoteAggs, hdrest, Bind.bind, Option.bind, pure], by simpa only [List.map_cons] using congrArg (name :: ·) hnames⟩
    | countExpr fnName a name expl hfn _ _ =>
      have hha := hasAgg_fn_count fnName false a hfn
      simp only [List.filter_cons, Item.expr, hha, ↓reduceIte, List.mapM_cons,
        bind_ok, pure_ok] at haggs ⊢
      obtain ⟨a0, ha0, arest, harest, rfl⟩ := haggs
      simp only [elabAggCall, hfn, bind_ok, Except.ok.injEq] at ha0
      obtain ⟨ga, hga, rfl⟩ := ha0
      obtain ⟨fa, hfa⟩ := elabExpr_denote_isSome hga
      obtain ⟨drest, hdrest, hnames⟩ := ih hrest harest
      exact ⟨(name, .countRows, false, some fa) :: drest,
        by simp [denoteAggs, hfa, hdrest, Bind.bind, Option.bind, pure], by simpa only [List.map_cons] using congrArg (name :: ·) hnames⟩
    | countDistinct fnName a name expl hfn _ _ _ =>
      have hha := hasAgg_fn_count fnName true a hfn
      simp only [List.filter_cons, Item.expr, hha, ↓reduceIte, List.mapM_cons,
        bind_ok, pure_ok] at haggs ⊢
      obtain ⟨a0, ha0, arest, harest, rfl⟩ := haggs
      simp only [elabAggCall, hfn, bind_ok, Except.ok.injEq] at ha0
      obtain ⟨ga, hga, rfl⟩ := ha0
      obtain ⟨fa, hfa⟩ := elabExpr_denote_isSome hga
      obtain ⟨drest, hdrest, hnames⟩ := ih hrest harest
      exact ⟨(name, .countDistinct, true, some fa) :: drest,
        by simp [denoteAggs, hfa, hdrest, Bind.bind, Option.bind, pure], by simpa only [List.map_cons] using congrArg (name :: ·) hnames⟩

private theorem evalGroupedItems_rel
    {G : PGraph CypherScalar} (hndG : G.nodes.Nodup)
    {params : List (String × Value)} {procs : Procs}
    {gRows : List Cypher.Row} {gGrs : List (BRow CypherScalar)}
    (hgRel : Forall2 (RowRel G) gRows gGrs)
    (rep : Cypher.Row) :
    ∀ (items : List Cypher.Item)
      (grpItems : List ProjectionItem) (aggItems : List AggCall)
      (gs : List (String × Den CypherScalar))
      (das : List (String × AggKind × Bool × Option (Den CypherScalar)))
      (keys : List Value) (out : Cypher.Row),
      (∀ it ∈ items, CoreAggItem G ⟨embedGraph G, params, procs⟩ it) →
      (items.map fun | .mk _ n _ => n).Nodup →
      (items.filter (!·.expr.hasAgg)).mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok grpItems →
      (items.filter (·.expr.hasAgg)).mapM elabAggCall = .ok aggItems →
      grpItems.mapM (fun it => (denote (α := CypherScalar) it.expr).map (it.alias, ·)) = some gs →
      denoteAggs (α := CypherScalar) aggItems = some das →
      Forall2 (ValRel G) keys (gs.map (·.2 (gGrs.headD emptyRow))) →
      evalGroupedItems ⟨embedGraph G, params, procs⟩ gRows rep keys items = .ok out →
      ∃ vals,
        das.mapM (fun a => (aggG a.2.1 a.2.2.1 a.2.2.2 gGrs).map (a.1, ·)) = some vals ∧
        OutRowRel G out ((items.map fun | .mk _ n _ => n).map fun f => (f, groupRow gs (gGrs.headD emptyRow) vals f)) := by
  intro items
  induction items with
  | nil =>
    intro grpItems aggItems gs das keys out _ _ hgi hai hgs hdas hkeys hout
    simp only [List.filter_nil, List.mapM_nil, pure_ok] at hgi hai; subst hgi; subst hai
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hgs; subst hgs
    simp only [denoteAggs, Option.some.injEq] at hdas; subst hdas
    change Except.ok [] = .ok out at hout; cases hout
    exact ⟨[], rfl, .nil⟩
  | cons it rest ih =>
    intro grpItems aggItems gs das keys out hcore hnd hgi hai hgs hdas hkeys hout
    have hci := hcore it (List.mem_cons_self ..)
    have hrest := fun x hx => hcore x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hha : it.expr.hasAgg = true
    · cases it with
      | mk expr name expl =>
          simp only [List.filter_cons, hha, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            List.mapM_cons, bind_ok, pure_ok] at hgi hai
          obtain ⟨ac0, hac0, arest, harest, rfl⟩ := hai
          let arg := match ac0.arg with
            | some e => (denote (α := CypherScalar) e).map some
            | none => some none
          have hpack : (arg.bind fun f => (denoteAggs arest).bind fun ds =>
              some ((ac0.alias, ac0.kind, ac0.distinct, f) :: ds)) = some das := by
            rw [denoteAggs] at hdas
            cases ha : ac0.arg <;>
              simpa only [arg, ha, Option.bind_eq_bind, Option.pure_def] using hdas
          simp only [Option.bind_eq_some, Option.some.injEq] at hpack
          obtain ⟨fa0, hfa0, drest, hdrest, rfl⟩ := hpack
          have hda0 : (do
              let f ← match ac0.arg with | some e => (denote (α := CypherScalar) e).map some | none => some none
              pure (ac0.alias, ac0.kind, ac0.distinct, f)) = some (ac0.alias, ac0.kind, ac0.distinct, fa0) := by
            have hp : arg.bind (fun f => some (ac0.alias, ac0.kind, ac0.distinct, f)) =
                some (ac0.alias, ac0.kind, ac0.distinct, fa0) := by
              rw [hfa0]
              rfl
            cases ha : ac0.arg <;>
              simpa only [arg, ha, Option.bind_eq_bind, Option.pure_def] using hp
          have hnameEq : ac0.alias = name := by
            cases hci with
            | group _ _ _ hno _ _ => simp [Item.expr, hno] at hha
            | countStar _ _ =>
              simp only [elabAggCall, Except.ok.injEq] at hac0
              subst ac0
              rfl
            | countExpr fnName a name expl hfn _ _
            | countDistinct fnName a name expl hfn _ _ _ =>
              rw [elabAggCall] at hac0 <;> try exact hfn
              simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Except.ok.injEq] at hac0
              obtain ⟨_, _, rfl⟩ := hac0
              rfl
          have hhe : expr.hasAgg = true := hha
          simp only [evalGroupedItems, hhe, ↓reduceIte] at hout
          simp only [bind_ok, pure_ok] at hout
          obtain ⟨v0, hv0, orest, horest, rfl⟩ := hout
          obtain ⟨gv0, hgv0, hvr0⟩ := evalAggItem_rel hndG hgRel hci hha hac0 hda0 hv0
          obtain ⟨vrest, hvrest, hrelRest⟩ := ih grpItems arest gs drest keys orest
            hrest hnd.2 hgi harest hgs hdrest hkeys horest
          refine ⟨(ac0.alias, gv0) :: vrest, ?_, .cons ⟨rfl, ?_⟩ ?_⟩
          · simp [List.mapM_cons, hgv0, hvrest]
          · simp [groupRow, hnameEq, hvr0]
          · have hcongr : (rest.map fun | .mk _ n _ => n).map (fun f => (f, groupRow gs (gGrs.headD emptyRow) ((ac0.alias, gv0) :: vrest) f)) =
                (rest.map fun | .mk _ n _ => n).map (fun f => (f, groupRow gs (gGrs.headD emptyRow) vrest f)) := by
              apply List.map_congr_left
              intro f hf
              have hne : (ac0.alias == f) = false := by
                rw [hnameEq]; apply beq_false_of_ne; intro heq; exact hnd.1 (heq ▸ hf)
              simp [groupRow, List.find?_cons, hne]
            rw [hcongr]
            exact hrelRest

    · cases hci with
      | countStar name expl => exact False.elim (hha rfl)
      | countExpr fnName a name expl hfn _ _ =>
        exact False.elim (hha (hasAgg_fn_count fnName false a hfn))
      | countDistinct fnName a name expl hfn _ _ _ =>
        exact False.elim (hha (hasAgg_fn_count fnName true a hfn))
      | group e name expl hno hce hex =>
        simp only [List.filter_cons, Item.expr, hno, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          List.mapM_cons, bind_ok, pure_ok] at hgi hai
        obtain ⟨g0, ⟨ge, hge, rfl⟩, grest, hgrest, rfl⟩ := hgi
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some, Option.map_eq_some',
          Option.pure_def, Option.some.injEq] at hgs
        obtain ⟨p0, ⟨f0, hf0, rfl⟩, gsRest, hgsRest, rfl⟩ := hgs
        cases keys with
        | nil => cases hkeys
        | cons k0 krest =>
          cases hkeys with
          | cons hk0 hkrest =>
            simp only [evalGroupedItems, hno, Bool.false_eq_true, ↓reduceIte] at hout
            simp only [bind_ok, pure_ok] at hout
            obtain ⟨orest, horest, rfl⟩ := hout
            obtain ⟨vals, hvals, hrelRest⟩ := ih grest aggItems gsRest das krest orest
              hrest hnd.2 hgrest hai hgsRest hdas hkrest horest
            -- Show `name ∉ vals.map Prod.fst` (since all names in `vals` come from `rest`)
            have hvalsNames : vals.map Prod.fst = (rest.filter (·.expr.hasAgg)).map fun | .mk _ n _ => n := by
              have h1 : vals.map Prod.fst = das.map Prod.fst := by
                clear hrelRest horest hk0 hkrest hnd hcore hdas
                induction das generalizing vals with
                | nil => simp at hvals; subst hvals; rfl
                | cons a as ih' =>
                  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some,
                    Option.map_eq_some', Option.pure_def, Option.some.injEq] at hvals
                  obtain ⟨v0, ⟨_, _, rfl⟩, vrest, hvrest, rfl⟩ := hvals
                  exact congrArg (a.1 :: ·) (ih' vrest hvrest)
              obtain ⟨das', hdas', hdasNames⟩ := aggItems_denote G ⟨embedGraph G, params, procs⟩ rest hrest hai
              rw [hdas] at hdas'; cases hdas'
              exact h1.trans hdasNames
            have hnot_in_vals : vals.find? (·.1 == name) = none := by
              apply List.find?_eq_none.mpr
              intro p hp
              simp only [beq_iff_eq]
              intro hpeq
              have hmem : name ∈ (rest.filter (·.expr.hasAgg)).map fun | .mk _ n _ => n := by
                rw [← hvalsNames]
                exact List.mem_map.mpr ⟨p, hp, hpeq⟩
              have hmem' : name ∈ rest.map fun | .mk _ n _ => n := by
                simp only [List.mem_map, List.mem_filter] at hmem ⊢
                obtain ⟨x, ⟨hx, _⟩, rfl⟩ := hmem
                exact ⟨x, hx, rfl⟩
              exact hnd.1 hmem'
            refine ⟨vals, hvals, .cons ⟨rfl, ?_⟩ ?_⟩
            · simpa [groupRow, hnot_in_vals] using hk0
            · have hcongr : (rest.map fun | .mk _ n _ => n).map (fun f => (f, groupRow ((name, f0) :: gsRest) (gGrs.headD emptyRow) vals f)) =
                  (rest.map fun | .mk _ n _ => n).map (fun f => (f, groupRow gsRest (gGrs.headD emptyRow) vals f)) := by
                apply List.map_congr_left
                intro f hf
                have hne : (name == f) = false := by
                  apply beq_false_of_ne; intro heq; exact hnd.1 (heq ▸ hf)
                simp [groupRow, List.find?_cons, hne]
              rw [hcongr]
              exact hrelRest
  /-- Reusable correctness theorem for aggregating `RETURN items [SKIP s] [LIMIT l]`
(with `GROUP BY` + `count(*)` / `count(e)` / `count(DISTINCT e)`) on top of any clause
prefix whose result rows correspond under `Forall2 (RowRel G)`. -/
theorem aggReturn_correct
    (G : PGraph CypherScalar) (hndG : G.nodes.Nodup)
    (params : List (String × Value)) (procs : Procs)
    {baseNode : GraphIR.Node} {t : List Cypher.Row} {grs : List (BRow CypherScalar)}
    (hbaseEval : eval G baseNode emptyRow = some grs)
    (hbaseRel : Forall2 (RowRel G) t grs)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hhasAgg : itemsAgg items = true)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcoreItems : ∀ it ∈ items, CoreAggItem G ⟨embedGraph G, params, procs⟩ it)
    {grpItems : List ProjectionItem} {aggItems : List AggCall} {sk lim : Option Nat}
    (hgrp : (items.filter (!·.expr.hasAgg)).mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok grpItems)
    (hagg : (items.filter (·.expr.hasAgg)).mapM elabAggCall = .ok aggItems)
    (hsk : elabConstNat "SKIP" skip = .ok sk)
    (hlim : elabConstNat "LIMIT" limit = .ok lim)
    {rows : List Cypher.Row}
    (hret : evalClause ⟨embedGraph G, params, procs⟩ t (.return (.mk false false items [] skip limit)) = .ok rows) :
    let fields := items.map fun | .mk _ n _ => n
    let aggNode := GraphIR.Node.graphAggregate grpItems aggItems fields baseNode
    ∃ grows,
      CypherLean.run G ⟨cypherPolicy, .graphReturn fields .rowSet
        (match sk, lim with
          | none, none => aggNode
          | s, l => .graphSlice (s.getD 0) l none aggNode)⟩ = some grows ∧
      Forall2 (OutRowRel G) rows grows := by
  let E : Env := ⟨embedGraph G, params, procs⟩
  let fields := items.map fun | .mk _ n _ => n
  obtain ⟨gs, hgs⟩ := projItems_denote (items.filter (!·.expr.hasAgg)) hgrp
  obtain ⟨das, hdas, _⟩ := aggItems_denote G E items hcoreItems hagg
  -- Unpack `evalClause` / `evalProjection` for aggregating `RETURN`
  change (evalProjection E t (.mk false false items [] skip limit) >>= fun ps => pure (ps.map Prod.fst)) = .ok rows at hret
  simp only [bind_ok, pure_ok] at hret
  obtain ⟨ps, hps, rfl⟩ := hret
  rw [evalProjection] at hps
  simp only [hhasAgg, ↓reduceIte, Bool.false_eq_true, List.nil_append, applyDistinct,
    bind_ok, pure_ok, except_pure_bind, applyWindow] at hps
  obtain ⟨keyed, hkeyed, projected, hproj, skv, hskv, limv, hlimv, rfl⟩ := hps
  have hsk_eq := elabConstNat_skip E skip sk skv hsk hskv
  have hlim_eq := elabConstNat_limit E limit lim limv hlim hlimv
  -- 1. Keyed rows correspond
  have hkeyedRel : Forall2 (fun p gr =>
      (Forall2 (ValRel G) p.1 (gs.map (·.2 gr)) ∧ ∀ v ∈ p.1, ExactEquivVal v) ∧ RowRel G p.2 gr)
      keyed grs := by
    clear hproj hbaseEval hskv hlimv hsk_eq hlim_eq
    induction hbaseRel generalizing keyed with
    | nil => simp only [List.mapM_nil, pure_ok] at hkeyed; subst hkeyed; exact .nil
    | @cons r gr rs' grs' hr htl ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hkeyed
      obtain ⟨p0, ⟨ks0, hks0, rfl⟩, prest, hprest, rfl⟩ := hkeyed
      exact .cons ⟨evalGroupKeys_rel hr items grpItems gs ks0 hcoreItems hgrp hgs hks0, hr⟩ (ih prest hprest)
  -- 2. Compare groups (both `gs.isEmpty` and `!gs.isEmpty` cases)
  have hgs_empty_iff : gs.isEmpty = items.all (·.expr.hasAgg) := by
    have hlen1 : gs.length = grpItems.length := by
      clear hproj hkeyed hkeyedRel hbaseEval hbaseRel hskv hlimv
      clear hgrp
      induction grpItems generalizing gs with
      | nil => simp at hgs; subst hgs; rfl
      | cons g rest ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some, Option.map_eq_some',
          Option.pure_def, Option.some.injEq] at hgs
        obtain ⟨_, ⟨_, _, rfl⟩, grest, hgrest, rfl⟩ := hgs
        exact congrArg Nat.succ (ih grest hgrest)
    have hlen2 : grpItems.length = (items.filter (!·.expr.hasAgg)).length := by
      have hna := projItems_aliases (items.filter (!·.expr.hasAgg)) hgrp
      have := congrArg List.length hna
      simpa using this
    cases hall : items.all (·.expr.hasAgg) with
    | true =>
      have hnil : items.filter (!·.expr.hasAgg) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [List.all_eq_true.mp hall x hx]
      rw [hnil] at hlen2
      have : gs.length = 0 := hlen1.trans hlen2
      cases gs with
      | nil => rfl
      | cons _ _ => simp at this
    | false =>
      have hne : items.filter (!·.expr.hasAgg) ≠ [] := by
        intro hnil
        have : items.all (·.expr.hasAgg) = true := by
          rw [List.all_eq_true]
          intro x hx
          have hf := (List.filter_eq_nil_iff.mp hnil) x hx
          simpa using hf
        rw [this] at hall; cases hall
      have hpos : 0 < gs.length := by
        rw [hlen1, hlen2]
        cases h : items.filter (!·.expr.hasAgg) with
        | nil => exact absurd h hne
        | cons _ _ => simp
      cases gs with
      | nil => simp at hpos
      | cons _ _ => rfl
  let cGroups :=
    if (Cypher.groupBy keyed).isEmpty && items.all (·.expr.hasAgg) then [([], [])]
    else Cypher.groupBy keyed
  let gGroups := if gs.isEmpty then [grs] else CypherLean.groupBy (fun x => gs.map (·.2 x)) grs
  have hgroupsRel : Forall2 (fun cg gg =>
      Forall2 (ValRel G) cg.1 (gs.map (·.2 (gg.headD emptyRow))) ∧ Forall2 (RowRel G) cg.2 gg)
      cGroups gGroups := by
    dsimp only [cGroups, gGroups]
    rw [hgs_empty_iff]
    cases hall : items.all (·.expr.hasAgg) with
    | true =>
      have hgs_nil : gs = [] := by
        have he : gs.isEmpty = true := hgs_empty_iff.trans hall
        exact List.isEmpty_iff.mp he
      subst hgs_nil
      cases hkeyedRel with
      | nil =>
        simp [Cypher.groupBy]
        exact .cons ⟨.nil, .nil⟩ .nil
      | @cons p0 gr0 prest grs' hp0 htl =>
        have hk0 : p0.1 = [] := by simpa using hp0.1.1.length
        have hall_nil : ∀ p ∈ prest, p.1 = [] := by
          intro p hp
          clear hproj hkeyed hbaseEval hbaseRel
          induction htl with
          | nil => cases hp
          | cons hq _ ih =>
            rcases List.mem_cons.mp hp with rfl | hp'
            · have := hq.1.1.length; simpa using this
            · exact ih hp'
        have hgb_eq : Cypher.groupBy (p0 :: prest) = [([], p0.2 :: prest.map Prod.snd)] := by
          rcases p0 with ⟨k0, r0⟩
          simp only at hk0; subst hk0
          rw [cypher_groupBy_cons]
          have hf1 : prest.filter (fun p => Value.equivList [] p.1) = prest :=
            List.filter_eq_self.mpr (fun p hp => by rw [hall_nil p hp]; rfl)
          have hf2 : prest.filter (fun p => !Value.equivList [] p.1) = [] :=
            List.filter_eq_nil_iff.mpr (fun p hp => by rw [hall_nil p hp]; simp [Value.equivList])
          rw [hf1, hf2]; rfl
        rw [hgb_eq]
        simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        refine .cons ⟨.nil, .cons hp0.2 ?_⟩ .nil
        have hm := htl.map (f := Prod.snd) (g := id) (R' := RowRel G) (fun _ _ h => h.2)
        simpa using hm
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hgb := cypher_groupBy_rel
        (R := RowRel G)
        (K := fun ks gks => Forall2 (ValRel G) ks gks ∧ ∀ v ∈ ks, ExactEquivVal v)
        (gk := fun x => gs.map (·.2 x))
        (fun k₁ k₂ g₁ g₂ h₁ h₂ => Forall2_equivList_eq_decide hndG h₁.1 h₂.1 h₁.2 h₂.2)
        hkeyedRel
      refine hgb.imp fun cg gg h => ?_
      cases gg with
      | nil => exact False.elim h.1
      | cons g0 gs' => exact ⟨h.1.1, h.2⟩
  -- 3. Evaluate each group
  have haggEval : ∃ gOutRows,
      aggregateRows gs das grs = some gOutRows ∧
      Forall2 (fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) gr =>
        OutRowRel G p.1 (fields.map fun f => (f, gr f))) projected gOutRows := by
    unfold aggregateRows
    change ∃ gOutRows,
      (gGroups.mapM fun g => do
        let vals ← das.mapM fun a => (aggG a.2.1 a.2.2.1 a.2.2.2 g).map (a.1, ·)
        pure (groupRow gs (g.headD emptyRow) vals)) = some gOutRows ∧ _
    clear hbaseEval hkeyedRel hskv hlimv hsk_eq hlim_eq
    change (cGroups.mapM (fun (keys, rows) => do
      let rep := rows.headD []
      let out ← evalGroupedItems E rows rep keys items
      pure (out, rep, some rows))) = .ok projected at hproj
    generalize cGroups = cgs at hproj hgroupsRel
    generalize gGroups = ggs at hgroupsRel ⊢
    induction hgroupsRel generalizing projected with
    | nil =>
      simp only [List.mapM_nil, pure_ok] at hproj; subst hproj
      exact ⟨[], rfl, .nil⟩
    | @cons cg gg cgs' ggs' hcg htl ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hproj
      obtain ⟨p0, ⟨out0, hout0, rfl⟩, prest, hprest, rfl⟩ := hproj
      obtain ⟨vals0, hvals0, houtRel0⟩ := evalGroupedItems_rel hndG hcg.2 (cg.2.headD [])
        items grpItems aggItems gs das cg.1 out0 hcoreItems hnd hgrp hagg hgs hdas hcg.1 hout0
      obtain ⟨gRest, hgRest, hrelRest⟩ := ih prest hprest
      refine ⟨groupRow gs (gg.headD emptyRow) vals0 :: gRest, ?_, .cons houtRel0 hrelRest⟩
      change List.mapM (fun g =>
        (das.mapM fun a => (aggG a.2.1 a.2.2.1 a.2.2.2 g).map (a.1, ·)).bind
          (fun vals => some (groupRow gs (g.headD emptyRow) vals))) ggs' = some gRest at hgRest
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, hvals0, hgRest, Option.bind_some]
      rfl
  obtain ⟨gOutRows, hgOutRows, hprojRel⟩ := haggEval
  -- 4. Apply SKIP/LIMIT window
  have hwinRel : Forall2 (OutRowRel G)
      (((match limv with | some n => (projected.drop skv).take n | none => projected.drop skv).map
          fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => (p.1, p.2.1)).map Prod.fst)
      ((match lim with
        | some n => (gOutRows.drop (sk.getD 0)).take n
        | none => gOutRows.drop (sk.getD 0)).map
        fun (x : BRow CypherScalar) => fields.map fun f => (f, x f)) := by
    rw [hsk_eq, hlim_eq]
    have hdrop := Forall2.drop skv hprojRel
    have htake : Forall2 (fun p gr => OutRowRel G p.1 (fields.map fun f => (f, gr f)))
        (match limv with | some n => (projected.drop skv).take n | none => projected.drop skv)
        (match limv with | some n => (gOutRows.drop skv).take n | none => gOutRows.drop skv) := by
      cases limv with
      | none => exact hdrop
      | some n => exact Forall2.take n hdrop
    rw [List.map_map]
    exact htake.map (f := fun (p : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => p.1)
      (g := fun (x : BRow CypherScalar) => fields.map fun f => (f, x f))
      (fun _ _ h => h)
  cases sk with
  | none =>
    cases lim with
    | none =>
      simp only [Option.getD_none, List.drop_zero] at hwinRel
      refine ⟨_, ?_, hwinRel⟩
      simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hgs, hdas,
        hbaseEval, hgOutRows, fields, Function.comp_def, Bind.bind, Option.bind, pure]
    | some l =>
      refine ⟨_, ?_, hwinRel⟩
      simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hgs, hdas,
        hbaseEval, hgOutRows, fields, Function.comp_def, Bind.bind, Option.bind, pure]
  | some s =>
    refine ⟨_, ?_, hwinRel⟩
    cases lim <;> simp [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval, hgs, hdas,
      hbaseEval, hgOutRows, fields, Function.comp_def, Bind.bind, Option.bind, pure]

/-- **Elaboration correctness for `MATCH (v:L) [WHERE p] RETURN <group/count items> [SKIP s] [LIMIT l]`:** -/
theorem elaboration_correct_match_agg_return
    (G : PGraph CypherScalar) (hndG : G.nodes.Nodup)
    (params : List (String × Value)) (procs : Procs)
    (v : String) (ls : List String) (pred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hhasAgg : itemsAgg items = true)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred : ∀ q, pred = some q → ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr q)
    (hcoreItems : ∀ it ∈ items, CoreAggItem G ⟨embedGraph G, params, procs⟩ it)
    {plan : GraphIR.Plan}
    (helab : elaborate (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
      .return (.mk false false items [] skip limit)] []) = .ok plan)
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph G, params, procs⟩
      (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
        .return (.mk false false items [] skip limit)] []) = .ok rows) :
    ∃ grows, CypherLean.run G plan = some grows ∧ Forall2 (OutRowRel G) rows grows := by
  -- Unpack elaboration
  have hm1_parts : elabMatchParts none [] .graphOneRow
      [.mk none (.mk (.mk (some v) ls none) [])] =
      .ok (.graphNodeScan "default" v (elabLabels ls), [v]) := by
    simp [elabMatchParts, elabPatternPart, elabChain, elabPropMapFilters, bind, Except.bind, pure, Except.pure]
  simp only [elaborate, elabClauses, elabUnions, elabClause, matchHistoryName_node,
    matchHistoryName_hop, Option.isSome_none, elabProjection, hhasAgg,
    ↓reduceIte, Bool.false_eq_true, if_false, List.nil_append, List.append_nil, List.isEmpty_nil,
    bind_ok, pure_ok, Except.ok.injEq] at helab
  obtain ⟨root0, ⟨⟨n1, sc1, f1⟩, hm1, hrest1⟩, root1, hr1, rfl⟩ := helab
  cases hr1
  simp only [Bool.false_eq_true, ↓reduceIte, hm1_parts, bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm1
  have hf1 : f1 = false ∧
      (match pred with
        | none => Except.ok (GraphIR.Node.graphNodeScan "default" v (elabLabels ls))
        | some q => elabExpr q >>= fun gq =>
            Except.ok (GraphIR.Node.graphFilter gq (.graphNodeScan "default" v (elabLabels ls)))) = .ok n1 := by
    cases pred with
    | none =>
      obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, y, rfl, rfl, _, rfl⟩ := hm1; exact ⟨rfl, rfl⟩
    | some q =>
      obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, hm1'⟩ := hm1
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm1'
      obtain ⟨gq, hgq, y, rfl, rfl, _, rfl⟩ := hm1'
      exact ⟨rfl, by simp [hgq, bind, Except.bind]⟩
  obtain ⟨rfl, hn1⟩ := hf1
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest1
  obtain ⟨⟨retNode, retFields, retIsRet⟩,
    ⟨⟨sliceNode, sliceFields⟩,
      ⟨grpItems, hgrp, aggItems, hagg, ⟨pNode, pFields⟩, hpNode, y1, hy1, sk, hsk, lim, hlim, hslice⟩,
      hretNode⟩, hfinal⟩ := hrest1
  cases hpNode; cases hy1; cases hslice; cases hretNode
  simp only [if_true, Except.ok.injEq] at hfinal; subst hfinal
  -- Unpack Cypher.run
  unfold Cypher.run at hrun
  change ((evalClause ⟨embedGraph G, params, procs⟩ [[]] (.match false [.mk none (.mk (.mk (some v) ls none) [])] pred) >>=
    fun t1 => evalClause ⟨embedGraph G, params, procs⟩ t1 (.return (.mk false false items [] skip limit)) >>=
    fun t2 => Except.ok t2) >>= fun r0 => Except.ok r0) = .ok rows at hrun
  simp only [bind_ok, Except.ok.injEq] at hrun
  obtain ⟨r0, ⟨t1, ht1, t2, hret, rfl⟩, rfl⟩ := hrun
  obtain ⟨grs1, hgrs1, hshape1⟩ :=
    evalClause_match_node_shape G params procs v ls pred hcorePred hn1 ht1
  have hrel1 : Forall2 (RowRel G) t1 grs1 :=
    hshape1.imp fun r gr ⟨i, n, hni, hr, hgr⟩ => by
      subst hr; subst hgr
      intro k w hlk; simp only [List.lookup] at hlk
      by_cases hkv : k = v
      · subst hkv; simp at hlk; subst hlk; simp [setB, ValRel.node hni]
      · simp [beq_false_of_ne hkv] at hlk
  exact aggReturn_correct G hndG params procs hgrs1 hrel1 items skip limit hhasAgg hnd hcoreItems
    hgrp hagg hsk hlim hret

/-- **End-to-End Correctness for `MATCH (v:L) [WHERE p] RETURN <group/count items> [SKIP s] [LIMIT l]`:** -/
theorem end_to_end_match_agg_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (hval : validateMapping m = .ok ())
    (params : List (String × Value)) (procs : Procs)
    (v : String) (ls : List String) (pred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hhasAgg : Cypher.itemsAgg items = true)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred : ∀ q, pred = some q → ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr q)
    (hcoreItems : ∀ it ∈ items, CoreAggItem (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ it)
    {sql' : Sql.Query}
    (hcomp : compileCypher m (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
      .return (.mk false false items [] skip limit)] []) = .ok sql')
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
        .return (.mk false false items [] skip limit)] []) = .ok rows) :
    Sql.ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((Sql.evalQuery db sql').map outS) := by
  have hndG : (graphOf m db).nodes.Nodup :=
    uniqueNodeKeys_nodes_nodup (graphOf_uniqueNodeKeys hv (validateMapping_nodup hval))
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  exact end_to_end m db hv href hnn params procs _ helab hcomp
    (fun hr => elaboration_correct_match_agg_return (graphOf m db) hndG params procs
      v ls pred items skip limit hhasAgg hnd hcorePred hcoreItems helab hr)
    hrun

/-- **Elaboration correctness for `MATCH (p:L1) [WHERE p1] OPTIONAL MATCH (p)-[rv:R dir]->(e:L2) [WHERE p2] RETURN <group/count items> [SKIP s] [LIMIT l]`:**
Directly covers `MATCH (p:L1) OPTIONAL MATCH (p)-[:R]->(e:L2) RETURN p.k AS k, count(e.prop) AS n`,
`count(*)`, `count(DISTINCT ...)`, and general grouping + counting over optional hops. -/
theorem elaboration_correct_optional_hop_count
    (G : PGraph CypherScalar) (hu : G.UniqueNodeKeys)
    (params : List (String × Value)) (procs : Procs)
    (p e : String) (hep : e ≠ p) (rv : Option String) (hrv : rv ≠ some p ∧ rv ≠ some e)
    (ls1 ls2 rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (pred1 optPred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hhasAgg : itemsAgg items = true)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred1 : ∀ q, pred1 = some q → ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr q)
    (hcoreOpt : ∀ q, optPred = some q → ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr q)
    (hcoreItems : ∀ it ∈ items, CoreAggItem G ⟨embedGraph G, params, procs⟩ it)
    {plan : GraphIR.Plan}
    (helab : elaborate (optHopQuery p e ls1 ls2 rv rtypes dir pred1 optPred items skip limit) = .ok plan)
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph G, params, procs⟩
      (optHopQuery p e ls1 ls2 rv rtypes dir pred1 optPred items skip limit) = .ok rows) :
    ∃ grows, CypherLean.run G plan = some grows ∧ Forall2 (OutRowRel G) rows grows := by
  -- Unpack elaboration with `itemsAgg items = true`
  have hnotc_e : ([p].contains e) = false := by simp [hep]
  have hfresh : (([PatternPart.mk none (.mk (.mk (some p) [] none)
      [(.mk rv rtypes none dir none, .mk (some e) ls2 none)])].flatMap PatternPart.vars).filter
      (![p].contains ·)) = rv.toList ++ [e] := by
    cases rv with
    | none => simp [PatternPart.vars, NodePat.var?, RelPat.var?, hep]
    | some r =>
      have hrp : r ≠ p := fun h => hrv.1 (congrArg some h)
      simp [PatternPart.vars, NodePat.var?, RelPat.var?, hep, hrp]
  have hself : ([p].contains p) = true := by simp
  have hchain : elabChain none p [p] (.graphCorrelate [p])
      [(.mk rv rtypes none dir none, .mk (some e) ls2 none)] =
      .ok (.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p]),
        ([p] ++ [e]) ++ match rv with | some r => if [p].contains r then [] else [r] | none => []) := by
    cases rv <;> simp [elabChain, elabPropMapFilters, elabLength, hnotc_e, hopExpandSpec, hep,
      bind, Except.bind, pure, Except.pure]
  have hm2_parts : elabMatchParts none [p] (.graphCorrelate [p])
      [.mk none (.mk (.mk (some p) [] none) [(.mk rv rtypes none dir none, .mk (some e) ls2 none)])] =
      .ok (.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p]),
        ([p] ++ [e]) ++ match rv with | some r => if [p].contains r then [] else [r] | none => []) := by
    simp only [elabMatchParts, elabPatternPart, hself, ↓reduceIte, elabPropMapFilters,
      List.foldl_nil, hchain, bind, Except.bind, pure, Except.pure]
    cases rv <;> rfl
  have hm1_parts : elabMatchParts none [] .graphOneRow
      [.mk none (.mk (.mk (some p) ls1 none) [])] =
      .ok (.graphNodeScan "default" p (elabLabels ls1), [p]) := by
    simp [elabMatchParts, elabPatternPart, elabChain, elabPropMapFilters, bind, Except.bind, pure, Except.pure]
  simp only [optHopQuery, elaborate, elabClauses, elabUnions, elabClause, matchHistoryName_node, matchHistoryName_hop,
    Option.isSome_none, elabProjection, hhasAgg, ↓reduceIte, Bool.false_eq_true, if_false, List.nil_append, List.append_nil,
    List.isEmpty_nil, bind_ok, pure_ok, Except.ok.injEq] at helab
  obtain ⟨root0, ⟨⟨n1, sc1, f1⟩, hm1, hrest1⟩, root1, hr1, rfl⟩ := helab
  cases hr1
  simp only [Bool.false_eq_true, ↓reduceIte, hm1_parts, bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm1
  have hf1 : f1 = false ∧ sc1 = [p] ∧
      (match pred1 with
        | none => Except.ok (GraphIR.Node.graphNodeScan "default" p (elabLabels ls1))
        | some q => elabExpr q >>= fun gq =>
            Except.ok (GraphIR.Node.graphFilter gq (.graphNodeScan "default" p (elabLabels ls1)))) = .ok n1 := by
    cases pred1 with
    | none =>
      obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, y, rfl, rfl, rfl, rfl⟩ := hm1; exact ⟨rfl, rfl, rfl⟩
    | some q =>
      obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, hm1'⟩ := hm1
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm1'
      obtain ⟨gq, hgq, y, rfl, rfl, rfl, rfl⟩ := hm1'
      exact ⟨rfl, rfl, by simp [hgq, bind, Except.bind]⟩
  obtain ⟨rfl, rfl, hn1⟩ := hf1
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest1
  obtain ⟨⟨n2, sc2, f2⟩, hm2, hrest2⟩ := hrest1
  simp only [hm2_parts, bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm2
  obtain ⟨⟨rhs0, rhsSc⟩, ⟨rfl, rfl⟩, hm2'⟩ := hm2
  have hf2 : f2 = false ∧
      ∃ rhs,
        (match optPred with
          | none => Except.ok (GraphIR.Node.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p]))
          | some q => elabExpr q >>= fun gq =>
              Except.ok (GraphIR.Node.graphFilter gq
                (.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p])))) = .ok rhs ∧
        n2 = .graphApply .optional [p] (rv.toList ++ [e]) .null n1 rhs := by
    cases optPred with
    | none =>
      obtain ⟨rhs, rfl, rfl, _, rfl⟩ := hm2'; exact ⟨rfl, _, rfl, by rw [hfresh]⟩
    | some q =>
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm2'
      obtain ⟨gq, hgq, rhs, rfl, rfl, _, rfl⟩ := hm2'
      exact ⟨rfl, .graphFilter gq (.graphExpand (hopExpandSpec p e ls2 rv rtypes dir) (.graphCorrelate [p])),
        by simp [hgq, bind, Except.bind], by rw [hfresh]⟩
  obtain ⟨rfl, rhs, hrhs, rfl⟩ := hf2
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest2
  obtain ⟨⟨retNode, retFields, retIsRet⟩,
    ⟨⟨sliceNode, sliceFields⟩,
      ⟨grpItems, hgrp, aggItems, hagg, ⟨pNode, pFields⟩, hpNode, y1, hy1, sk, hsk, lim, hlim, hslice⟩,
      hretNode⟩, hfinal⟩ := hrest2
  cases hpNode; cases hy1; cases hslice; cases hretNode
  simp only [if_true, Except.ok.injEq] at hfinal; subst hfinal
  -- Unpack Cypher.run
  unfold Cypher.run optHopQuery at hrun
  change ((evalClause ⟨embedGraph G, params, procs⟩ [[]] (.match false [.mk none (.mk (.mk (some p) ls1 none) [])] pred1) >>=
    fun t1 => evalClause ⟨embedGraph G, params, procs⟩ t1
      (.match true [.mk none (.mk (.mk (some p) [] none) [(.mk rv rtypes none dir none, .mk (some e) ls2 none)])] optPred) >>=
    fun t2 => evalClause ⟨embedGraph G, params, procs⟩ t2 (.return (.mk false false items [] skip limit)) >>=
    fun t3 => Except.ok t3) >>= fun r0 => Except.ok r0) = .ok rows at hrun
  simp only [bind_ok, Except.ok.injEq] at hrun
  obtain ⟨r0, ⟨t1, ht1, t2, ht2, t3, hret, rfl⟩, rfl⟩ := hrun
  obtain ⟨grs1, hgrs1, hshape1⟩ :=
    evalClause_match_node_shape G params procs p ls1 pred1 hcorePred1 hn1 ht1
  obtain ⟨grs2, hgrs2, hrel2⟩ :=
    evalClause_optional_hop G hu params procs p e hep rv hrv ls2 rtypes dir hdir optPred hcoreOpt hrhs hshape1 ht2
  have happlyEval : eval G (.graphApply .optional [p] (rv.toList ++ [e]) .null n1 rhs) emptyRow = some grs2 := by
    simp only [Option.map_eq_some'] at hgrs2
    obtain ⟨gparts, hgparts, rfl⟩ := hgrs2
    simp only [eval, ↓reduceIte, Option.bind_eq_bind, hgrs1, Option.bind_some, Option.pure_def]
    simp only [Option.bind_eq_bind] at hgparts
    change (List.mapM (fun l => (eval G rhs (restrict l [p])).bind fun rs => applyRows ApplyKind.optional l (rv.toList ++ [e]) rs) grs1).bind (fun parts => some parts.flatten) = some gparts.flatten
    rw [hgparts]; rfl
  exact aggReturn_correct G (uniqueNodeKeys_nodes_nodup hu) params procs happlyEval hrel2
    items skip limit hhasAgg hnd hcoreItems hgrp hagg hsk hlim hret

/-- **End-to-End Correctness for `MATCH (p:L1) [WHERE p1] OPTIONAL MATCH (p)-[rv:R dir]->(e:L2) [WHERE p2] RETURN <group/count items> [SKIP s] [LIMIT l]`:** -/
theorem end_to_end_optional_match_agg
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (hval : validateMapping m = .ok ())
    (params : List (String × Value)) (procs : Procs)
    (p e : String) (hep : e ≠ p) (rv : Option String) (hrv : rv ≠ some p ∧ rv ≠ some e)
    (ls1 ls2 rtypes : List String) (dir : Cypher.Direction) (hdir : dir = .right ∨ dir = .left)
    (pred1 optPred : Option Cypher.Expr)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hhasAgg : Cypher.itemsAgg items = true)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred1 : ∀ q, pred1 = some q → ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr q)
    (hcoreOpt : ∀ q, optPred = some q → ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr q)
    (hcoreItems : ∀ it ∈ items, CoreAggItem (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ it)
    {sql' : Sql.Query}
    (hcomp : compileCypher m (optHopQuery p e ls1 ls2 rv rtypes dir pred1 optPred items skip limit) = .ok sql')
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (optHopQuery p e ls1 ls2 rv rtypes dir pred1 optPred items skip limit) = .ok rows) :
    Sql.ResultContract m sql' ∧
    Forall2 (OutRowRel (graphOf m db)) rows ((Sql.evalQuery db sql').map outS) := by
  have hu : (graphOf m db).UniqueNodeKeys :=
    graphOf_uniqueNodeKeys hv (validateMapping_nodup hval)
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  exact end_to_end m db hv href hnn params procs _ helab hcomp
    (fun hr => elaboration_correct_optional_hop_count (graphOf m db) hu params procs
      p e hep rv hrv ls1 ls2 rtypes dir hdir pred1 optPred items skip limit
      hhasAgg hnd hcorePred1 hcoreOpt hcoreItems helab hr)
    hrun

/-! ## Section 4: `DISTINCT` (`MATCH (v:L) [WHERE p] RETURN DISTINCT items`) -/

private theorem map_uniqueBy_outRows {fields : List String}
    (rows : List (BRow CypherScalar)) :
    (uniqueBy (fun (x : BRow CypherScalar) => fields.map x) rows).map
      (fun x => fields.map fun f => (f, x f)) =
    uniqueBy id (rows.map fun x => fields.map fun f => (f, x f)) := by
  have hkeyEq : ∀ (x y : BRow CypherScalar),
      (fields.map x = fields.map y) ↔
      (fields.map fun f => (f, x f)) = (fields.map fun f => (f, y f)) := by
    intro x y
    constructor
    · intro h
      induction fields with
      | nil => rfl
      | cons f fs ih =>
        simp only [List.map_cons, List.cons.injEq] at h ⊢
        exact ⟨congrArg (f, ·) h.1, ih h.2⟩
    · intro h
      have := congrArg (List.map Prod.snd) h
      simpa [List.map_map, Function.comp_def] using this
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp only [uniqueBy, List.map_cons]
    have hany : xs.any (fun y => decide (fields.map y = fields.map x)) =
        (xs.map fun y => fields.map fun f => (f, y f)).any
          (fun z => decide (id z = id (fields.map fun f => (f, x f)))) := by
      rw [List.any_map]
      congr 1
      funext y
      simp only [Function.comp_def, id_eq]
      exact decide_eq_decide.mpr (hkeyEq y x)
    rw [hany]
    split
    · exact ih
    · simp only [List.map_cons, ih]

/-- **Elaboration correctness for `MATCH (v:L) [WHERE p] RETURN DISTINCT items`:**
Note: `Cypher.distinctBy` retains the first occurrence of each distinct row whereas
`GraphSemantics.uniqueBy` retains the last occurrence, so their outputs agree as
duplicate-free sets (permutations up to `OutRowRel G`), with identical cardinality
and `grows.Nodup`. -/
theorem elaboration_correct_match_distinct_return
    (G : PGraph CypherScalar) (hndG : G.nodes.Nodup)
    (params : List (String × Value)) (procs : Procs)
    (v : String) (ls : List String) (pred : Option Cypher.Expr)
    (items : List Cypher.Item)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred : ∀ q, pred = some q → ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr q)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr)
    (hexactItems : ∀ it ∈ items, ∀ r v', evalE ⟨embedGraph G, params, procs⟩ none r it.expr = .ok v' →
      ExactEquivVal v')
    {plan : GraphIR.Plan}
    (helab : elaborate (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
      .return (.mk true false items [] none none)] []) = .ok plan)
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph G, params, procs⟩
      (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
        .return (.mk true false items [] none none)] []) = .ok rows) :
    ∃ grows grows',
      CypherLean.run G plan = some grows ∧
      grows.Nodup ∧
      grows'.Perm grows ∧
      Forall2 (OutRowRel G) rows grows' := by
  let E : Env := ⟨embedGraph G, params, procs⟩
  -- Unpack elaboration
  have hm1_parts : elabMatchParts none [] .graphOneRow
      [.mk none (.mk (.mk (some v) ls none) [])] =
      .ok (.graphNodeScan "default" v (elabLabels ls), [v]) := by
    simp [elabMatchParts, elabPatternPart, elabChain, elabPropMapFilters, bind, Except.bind, pure, Except.pure]
  simp only [elaborate, elabClauses, elabUnions, elabClause, matchHistoryName_node,
    matchHistoryName_hop, Option.isSome_none, elabProjection, hnoAgg,
    ↓reduceIte, Bool.false_eq_true, if_false, List.nil_append, List.append_nil, List.isEmpty_nil,
    elabConstNat, bind_ok, pure_ok, Except.ok.injEq] at helab
  obtain ⟨root0, ⟨⟨n1, sc1, f1⟩, hm1, hrest1⟩, root1, hr1, rfl⟩ := helab
  cases hr1
  simp only [Bool.false_eq_true, ↓reduceIte, hm1_parts, bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm1
  have hf1 : f1 = false ∧
      (match pred with
        | none => Except.ok (GraphIR.Node.graphNodeScan "default" v (elabLabels ls))
        | some q => elabExpr q >>= fun gq =>
            Except.ok (GraphIR.Node.graphFilter gq (.graphNodeScan "default" v (elabLabels ls)))) = .ok n1 := by
    cases pred with
    | none => obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, y, rfl, rfl, _, rfl⟩ := hm1; exact ⟨rfl, rfl⟩
    | some q =>
      obtain ⟨⟨_, _⟩, ⟨rfl, rfl⟩, hm1'⟩ := hm1
      simp only [bind_ok, Except.ok.injEq, Prod.mk.injEq] at hm1'
      obtain ⟨gq, hgq, y, rfl, rfl, _, rfl⟩ := hm1'
      exact ⟨rfl, by simp [hgq, bind, Except.bind]⟩
  obtain ⟨rfl, hn1⟩ := hf1
  simp only [Bool.false_eq_true, if_false, bind_ok, pure_ok, Except.ok.injEq] at hrest1
  obtain ⟨⟨retNode, retFields, retIsRet⟩,
    ⟨⟨sliceNode, sliceFields⟩,
      ⟨gitems, hgitems, ⟨pNode, pFields⟩, hpNode, y1, hy1, sk, hsk, lim, hlim, hslice⟩,
      hretNode⟩, hfinal⟩ := hrest1
  cases hpNode; cases hy1; cases hsk; cases hlim; cases hslice; cases hretNode
  simp only [if_true, Except.ok.injEq] at hfinal; subst hfinal
  -- Unpack Cypher.run
  unfold Cypher.run at hrun
  change ((evalClause E [[]] (.match false [.mk none (.mk (.mk (some v) ls none) [])] pred) >>=
    fun t1 => evalClause E t1 (.return (.mk true false items [] none none)) >>=
    fun t2 => Except.ok t2) >>= fun r0 => Except.ok r0) = .ok rows at hrun
  simp only [bind_ok, Except.ok.injEq] at hrun
  obtain ⟨r0, ⟨t1, ht1, t2, hret, rfl⟩, rfl⟩ := hrun
  obtain ⟨grs1, hgrs1, hshape1⟩ :=
    evalClause_match_node_shape G params procs v ls pred hcorePred hn1 ht1
  have hrel1 : Forall2 (RowRel G) t1 grs1 :=
    hshape1.imp fun r gr ⟨i, n, hni, hr, hgr⟩ => by
      subst hr; subst hgr
      intro k w hlk; simp only [List.lookup] at hlk
      by_cases hkv : k = v
      · subst hkv; simp at hlk; subst hlk; simp [setB, ValRel.node hni]
      · simp [beq_false_of_ne hkv] at hlk
  obtain ⟨fs, hfs⟩ := projItems_denote items hgitems
  have hnamesEq := projItems_aliases items hgitems
  have hgnd : (gitems.map (·.alias)).Nodup := hnamesEq ▸ hnd
  let fields := gitems.map ProjectionItem.alias
  -- Unpack `evalProjection` with `distinct = true`
  change (evalProjection E t1 (.mk true false items [] none none) >>= fun ps => pure (ps.map Prod.fst)) = .ok t2 at hret
  simp only [bind_ok, pure_ok] at hret
  obtain ⟨ps, hps, rfl⟩ := hret
  rw [evalProjection] at hps
  simp only [hnoAgg, Bool.false_eq_true, ↓reduceIte, List.nil_append, applyDistinct,
    evalSkip, evalLimit, except_pure_bind, applyWindow, bind_ok, pure_ok, List.drop_zero] at hps
  obtain ⟨projected, hproj, rfl⟩ := hps
  -- Relate `projected.map Prod.fst` to `(grs1.map (projectRow fs)).map (fun x => fields.map fun f => (f, x f))`
  have hprojRel : Forall2 (fun (r : Cypher.Row) (g : List (String × GVal CypherScalar)) =>
      OutRowRel G r g ∧ g.map Prod.fst = fields ∧ ∀ p ∈ r, ExactEquivVal p.2)
      (projected.map Prod.fst)
      ((grs1.map (projectRow fs)).map fun x => fields.map fun f => (f, x f)) := by
    have hmap_ex : ∀ (r : Cypher.Row) (its : List Cypher.Item) (out : Cypher.Row),
        (∀ it ∈ its, ∀ r' v', evalE E none r' it.expr = .ok v' → ExactEquivVal v') →
        evalItems E none r its = .ok out → ∀ p ∈ out, ExactEquivVal p.2 := by
      intro r its
      induction its with
      | nil => intro out _ hout; change Except.ok [] = .ok out at hout; cases hout; intro _ h; cases h
      | cons it rest ih =>
        cases it with
        | mk e name expl =>
          intro out hex hout
          change (evalE E none r e >>= fun v0 => evalItems E none r rest >>= fun orest => pure ((name, v0) :: orest)) = .ok out at hout
          simp only [bind_ok, pure_ok] at hout
          obtain ⟨v0, hv0, orest, horest, rfl⟩ := hout
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hex (.mk e name expl) (List.mem_cons_self ..) r v0 hv0
          · exact ih orest (fun x hx => hex x (List.mem_cons_of_mem _ hx)) horest p hp'
    clear hgrs1 hshape1 ht1
    induction hrel1 generalizing projected with
    | nil => simp only [List.mapM_nil, pure_ok] at hproj; subst hproj; exact .nil
    | @cons r gr rs' grs' hr htl ih =>
      simp only [List.mapM_cons, bind_ok, pure_ok] at hproj
      obtain ⟨p0, ⟨out0, hout0, rfl⟩, prest, hprest, rfl⟩ := hproj
      refine .cons ⟨?_, by simp [fields], hmap_ex r items out0 hexactItems hout0⟩ (ih prest hprest)
      have h1 := evalItems_rowRel hr items gitems fs out0 hgitems hfs
        (fun it hit => hcoreItems it hit r gr hr) hout0 hgnd
      simpa [fields, List.map_map, Function.comp_def] using h1
  -- Show `(distinctBy (fun a b => rowEquiv a.1 b.1) projected).map (fun p => (p.1, p.2.1)) |>.map Prod.fst`
  -- equals `distinctBy rowEquiv (projected.map Prod.fst)`!
  have hdist_map : ∀ (xs : List (Cypher.Row × Cypher.Row × Option (List Cypher.Row))),
      ((distinctBy (fun a b => rowEquiv a.1 b.1) xs).map fun p => (p.1, p.2.1)).map Prod.fst =
      distinctBy rowEquiv (xs.map Prod.fst) := by
    intro xs
    have aux : ∀ (n : Nat) (l : List (Cypher.Row × Cypher.Row × Option (List Cypher.Row))),
        l.length ≤ n →
        (distinctBy (fun a b => rowEquiv a.1 b.1) l).map Prod.fst = distinctBy rowEquiv (l.map Prod.fst) := by
      intro n
      induction n with
      | zero => intro l hl; cases l <;> simp at hl ⊢; rfl
      | succ m ih =>
        intro l hl
        cases l with
        | nil => rfl
        | cons x rest =>
          rw [distinctBy_cons, List.map_cons, List.map_cons, distinctBy_cons]
          congr 1
          have hlt : (rest.filter fun y => !rowEquiv x.1 y.1).length ≤ m := by
            have := List.length_filter_le (fun (y : Cypher.Row × Cypher.Row × Option (List Cypher.Row)) => !rowEquiv x.1 y.1) rest
            simp only [List.length_cons] at hl; omega
          rw [ih _ hlt, List.filter_map]
          rfl
    rw [List.map_map]
    exact aux xs.length xs (Nat.le_refl _)
  rw [hdist_map]
  -- Now apply `distinctBy_perm_uniqueBy_id`!
  have hrowEq : ∀ a b c d,
      (OutRowRel G a b ∧ b.map Prod.fst = fields ∧ ∀ p ∈ a, ExactEquivVal p.2) →
      (OutRowRel G c d ∧ d.map Prod.fst = fields ∧ ∀ p ∈ c, ExactEquivVal p.2) →
      rowEquiv a c = decide (b = d) := by
    intro a b c d ⟨hab, hbf, hae⟩ ⟨hcd, hdf, hce⟩
    rw [OutRowRel.rowEquiv_eq_decide hndG hab hcd (hbf.trans hdf.symm) hae hce]
    apply decide_eq_decide.mpr
    constructor
    · intro hsnd
      have hfst := hbf.trans hdf.symm
      clear hab hcd hbf hdf hae hce
      induction b generalizing d with
      | nil => cases d <;> simp at hfst ⊢
      | cons x xs ih =>
        cases d with
        | nil => simp at hfst
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hfst hsnd
          have hxy : x = y := Prod.ext hfst.1 hsnd.1
          rw [hxy, ih ys hsnd.2 hfst.2]
    · intro h; exact congrArg (List.map Prod.snd) h
  obtain ⟨grows', hperm, hrel'⟩ := distinctBy_perm_uniqueBy_id hrowEq hprojRel
  refine ⟨uniqueBy id ((grs1.map (projectRow fs)).map fun x => fields.map fun f => (f, x f)),
    grows', ?_, uniqueBy_id_nodup _, hperm, hrel'.imp fun _ _ h => h.1⟩
  simp only [CypherLean.run, policySupported, cypherPolicy, runQuery, runReturn, eval,
    Bool.and_self, decide_true, BEq.beq, ↓reduceIte, Option.bind_eq_bind, hfs, hgrs1, Option.bind_some,
    Option.bind, Option.pure_def, Option.map_some, Option.some.injEq]
  simpa [fields, cypherPolicy, Bind.bind, Option.bind, pure] using
    map_uniqueBy_outRows (fields := fields) (grs1.map (projectRow fs))

/-- **End-to-End Correctness for `MATCH (v:L) [WHERE p] RETURN DISTINCT items`:**
Proves `Sql.ResultContract m sql'`, duplicate-freeness (`Nodup`), and exact multiset
(permutation) correspondence under `OutRowRel (graphOf m db)`. -/
theorem end_to_end_match_distinct_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (hval : validateMapping m = .ok ())
    (params : List (String × Value)) (procs : Procs)
    (v : String) (ls : List String) (pred : Option Cypher.Expr)
    (items : List Cypher.Item)
    (hnoAgg : Cypher.itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hcorePred : ∀ q, pred = some q → ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr q)
    (hcoreItems : ∀ it ∈ items, ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr)
    (hexactItems : ∀ it ∈ items, ∀ r v', evalE ⟨embedGraph (graphOf m db), params, procs⟩ none r it.expr = .ok v' →
      ExactEquivVal v')
    {sql' : Sql.Query}
    (hcomp : compileCypher m (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
      .return (.mk true false items [] none none)] []) = .ok sql')
    {rows : List Cypher.Row}
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (.mk [.match false [.mk none (.mk (.mk (some v) ls none) [])] pred,
        .return (.mk true false items [] none none)] []) = .ok rows) :
    Sql.ResultContract m sql' ∧
    ((Sql.evalQuery db sql').map outS).Nodup ∧
    ∃ sqlRows', sqlRows'.Perm ((Sql.evalQuery db sql').map outS) ∧
      Forall2 (OutRowRel (graphOf m db)) rows sqlRows' := by
  have hndG : (graphOf m db).nodes.Nodup :=
    uniqueNodeKeys_nodes_nodup (graphOf_uniqueNodeKeys hv (validateMapping_nodup hval))
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  obtain ⟨grows, grows', hgrun, hgnodup, hperm, hrel⟩ :=
    elaboration_correct_match_distinct_return (graphOf m db) hndG params procs
      v ls pred items hnoAgg hnd hcorePred hcoreItems hexactItems helab hrun
  simp only [compileCypher, helab, bind_ok, pure_ok, Except.ok.injEq] at hcomp
  obtain ⟨plan', rfl, sql, hlower, rfl⟩ := hcomp
  have hsql := lowerPlan_correct hv plan sql hlower
  rw [hgrun] at hsql; cases hsql
  refine ⟨Sql.ResultContract_optimizeFor (lowerPlan_resultContract hlower), ?_, ?_⟩
  · rw [Sql.optimizeFor_correct m db hv href hnn sql]; exact hgnodup
  · rw [Sql.optimizeFor_correct m db hv href hnn sql]; exact ⟨grows', hperm, hrel⟩

/-- A plain WITH clause passes the same projected rows to the next clause on both sides. -/
theorem plainWith_correct
    (G : PGraph CypherScalar) (params : List (String × Value)) (procs : Procs)
    {base : GraphIR.Node} {rows : List Cypher.Row} {grows : List (BRow CypherScalar)}
    (hbase : eval G base emptyRow = some grows) (hrel : Forall2 (RowRel G) rows grows)
    (items : List Cypher.Item) (skip limit : Option Cypher.Expr)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hitems : ∀ it ∈ items, ∀ r gr, RowRel G r gr →
      CoreExpr G ⟨embedGraph G, params, procs⟩ r gr it.expr)
    {gs : List ProjectionItem} {sk lim : Option Nat} {out : List Cypher.Row}
    (hgs : items.mapM (fun | .mk e name _ => do pure (⟨name, ← elabExpr e⟩ : ProjectionItem)) = .ok gs)
    (hsk : elabConstNat "SKIP" skip = .ok sk) (hlim : elabConstNat "LIMIT" limit = .ok lim)
    (hwith : evalClause ⟨embedGraph G, params, procs⟩ rows
      (.with (.mk false false items [] skip limit) none) = .ok out) :
    let projected := Node.graphProject .replaceScope gs .propagateError base
    let node := match sk, lim with
      | none, none => projected
      | s, l => Node.graphSlice (s.getD 0) l none projected
    ∃ result, eval G node emptyRow = some result ∧ Forall2 (RowRel G) out result := by
  have hfilter : ∀ xs : List (Cypher.Row × Cypher.Row),
      xs.filterM (fun _ => (Except.ok true : Result Bool)) = .ok xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [filterM_cons]
      change (ps.filterM (fun _ => Except.ok true) >>= fun ys => Except.ok (p :: ys)) = _
      rw [ih]
      rfl
  have hreturn : evalClause ⟨embedGraph G, params, procs⟩ rows
      (.return (.mk false false items [] skip limit)) = .ok out := by
    let E : Env := ⟨embedGraph G, params, procs⟩
    let proj : Cypher.Projection := .mk false false items [] skip limit
    change (evalProjection E rows proj >>= fun ps =>
      ps.filterM (fun _ => Except.ok true) >>= fun kept => Except.ok (kept.map Prod.fst)) =
        .ok out at hwith
    change (evalProjection E rows proj >>= fun ps => Except.ok (ps.map Prod.fst)) = .ok out
    simp only [bind_ok, hfilter, Except.ok.injEq] at hwith ⊢
    obtain ⟨ps, hps, _, rfl, rfl⟩ := hwith
    exact ⟨ps, hps, rfl⟩
  obtain ⟨returned, hreturned, hout⟩ :=
    plainReturn_correct G params procs hbase hrel items skip limit hnoAgg hnd hitems hgs hsk hlim hreturn
  let node := match sk, lim with
    | none, none => Node.graphProject .replaceScope gs .propagateError base
    | s, l => .graphSlice (s.getD 0) l none (.graphProject .replaceScope gs .propagateError base)
  change run G ⟨cypherPolicy, .graphReturn (gs.map ProjectionItem.alias) .rowSet node⟩ =
    some returned at hreturned
  change ∃ result, eval G node emptyRow = some result ∧ Forall2 (RowRel G) out result
  simp only [run, if_pos (show policySupported cypherPolicy = true by rfl), runQuery,
    runReturn, Option.map_map] at hreturned
  change ((eval G node emptyRow).map fun rs =>
    rs.map (outG (gs.map ProjectionItem.alias))) = some returned at hreturned
  cases he : eval G node emptyRow with
  | none => rw [he] at hreturned; cases hreturned
  | some result =>
    rw [he] at hreturned
    have hrows : result.map (outG (gs.map ProjectionItem.alias)) = returned :=
      Option.some.inj hreturned
    subst returned
    refine ⟨result, rfl, ?_⟩
    clear hwith hreturn hreturned he
    induction result generalizing out with
    | nil => cases hout; exact .nil
    | cons row rest ih =>
      cases out with
      | nil => cases hout
      | cons r rs =>
        cases hout with
        | cons hrow hrest =>
          exact .cons (rowRel_of_outRowRel_fields hrow) (ih hrest)

/-- End-to-end correspondence for plain WITH followed by RETURN. -/
theorem end_to_end_with_return
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Value)) (procs : Procs)
    (withItems returnItems : List Cypher.Item)
    (hwithPlain : itemsAgg withItems = false) (hreturnPlain : itemsAgg returnItems = false)
    (hwithNames : (withItems.map fun | .mk _ n _ => n).Nodup)
    (hreturnNames : (returnItems.map fun | .mk _ n _ => n).Nodup)
    (hwithItems : ∀ it ∈ withItems, ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr)
    (hreturnItems : ∀ it ∈ returnItems, ∀ r gr, RowRel (graphOf m db) r gr →
      CoreExpr (graphOf m db) ⟨embedGraph (graphOf m db), params, procs⟩ r gr it.expr)
    {sql : Sql.Query} {rows : List Cypher.Row}
    (hcomp : compileCypher m (.mk [
      .with (.mk false false withItems [] none none) none,
      .return (.mk false false returnItems [] none none)] []) = .ok sql)
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩ (.mk [
      .with (.mk false false withItems [] none none) none,
      .return (.mk false false returnItems [] none none)] []) = .ok rows) :
    Sql.ResultContract m sql ∧
      Forall2 (OutRowRel (graphOf m db)) rows ((Sql.evalQuery db sql).map outS) := by
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  refine end_to_end m db hv href hnn params procs _ helab hcomp (fun hr => ?_) hrun
  let project : Cypher.Item → Except String ProjectionItem :=
    fun | .mk e name _ => do pure ⟨name, ← elabExpr e⟩
  have hshape : ∃ witems ritems,
      withItems.mapM project = .ok witems ∧ returnItems.mapM project = .ok ritems ∧
      plan = ⟨cypherPolicy, .graphReturn (ritems.map ProjectionItem.alias) .rowSet
        (.graphProject .replaceScope ritems .propagateError
          (.graphProject .replaceScope witems .propagateError .graphOneRow))⟩ := by
    have hp (items : List Cypher.Item) (scope : List String) (input : Node)
        (hn : itemsAgg items = false) :
        elabProjection scope input (.mk false false items [] none none) =
          (items.mapM project >>= fun gs =>
            .ok (.graphProject .replaceScope gs .propagateError input, gs.map ProjectionItem.alias)) := by
      simp only [elabProjection, hn, Bool.false_eq_true, if_false, List.nil_append,
        List.isEmpty_nil, if_true, elabConstNat, bind, Except.bind, pure, Except.pure, project]
      rfl
    simp only [elaborate, elabClauses, elabUnions, elabClause, hp _ _ _ hwithPlain,
      hp _ _ _ hreturnPlain, bind_ok, pure_ok, Except.ok.injEq] at helab
    cases hw : withItems.mapM project with
    | error e => simp [hw, bind, Except.bind] at helab
    | ok witems =>
      cases hret : returnItems.mapM project with
      | error e => simp [hw, hret, bind, Except.bind] at helab
      | ok ritems =>
        simp [hw, hret, bind, Except.bind, pure, Except.pure] at helab
        exact ⟨witems, ritems, rfl, rfl, helab.symm⟩
  obtain ⟨witems, ritems, hwitems, hritems, rfl⟩ := hshape
  let G := graphOf m db
  let E : Env := ⟨embedGraph G, params, procs⟩
  change (evalClause E [[]] (.with (.mk false false withItems [] none none) none) >>= fun t =>
    evalClause E t (.return (.mk false false returnItems [] none none)) >>= fun rs =>
    Except.ok rs) >>= (fun rs => Except.ok rs) = .ok rows at hr
  simp only [except_bind_pure, bind_ok, Except.ok.injEq] at hr
  obtain ⟨_, ⟨t, ht, _, hr, rfl⟩, rfl⟩ := hr
  have emptyRel : RowRel G [] emptyRow := fun _ _ h => by cases h
  have hbase : eval G .graphOneRow emptyRow = some [emptyRow] := rfl
  obtain ⟨grows, hgrows, hrel⟩ := plainWith_correct G params procs hbase (.cons emptyRel .nil)
    withItems none none hwithPlain hwithNames hwithItems hwitems rfl rfl ht
  exact plainReturn_correct G params procs hgrows hrel returnItems none none
    hreturnPlain hreturnNames hreturnItems hritems rfl rfl hr

/-- On a standalone scalar projection, ORDER BY preserves the single projected row. -/
theorem end_to_end_return_order
    (m : Mapping) (db : Tables CypherScalar) (hv : ValidDb m db) (href : RefIntegrity m db)
    (hnn : NotNullDb m db)
    (params : List (String × Value)) (procs : Procs)
    (items : List Cypher.Item) (key : String) (dir : Cypher.SortDir)
    (hnoAgg : itemsAgg items = false)
    (hnd : (items.map fun | .mk _ n _ => n).Nodup)
    (hitems : ∀ it ∈ items, CoreExpr (graphOf m db)
      ⟨embedGraph (graphOf m db), params, procs⟩ [] emptyRow it.expr)
    {sql : Sql.Query} {rows : List Cypher.Row}
    (hcomp : compileCypher m (.mk [.return (.mk false false items [(.var key, dir)] none none)] []) = .ok sql)
    (hrun : Cypher.run ⟨embedGraph (graphOf m db), params, procs⟩
      (.mk [.return (.mk false false items [(.var key, dir)] none none)] []) = .ok rows) :
    Sql.ResultContract m sql ∧
      Forall2 (OutRowRel (graphOf m db)) rows ((Sql.evalQuery db sql).map outS) := by
  obtain ⟨plan, helab⟩ := exists_elaboration_of_compileCypher hcomp
  refine end_to_end m db hv href hnn params procs _ helab hcomp (fun hr => ?_) hrun
  let project : Cypher.Item → Except String ProjectionItem :=
    fun | .mk e name _ => do pure ⟨name, ← elabExpr e⟩
  have hshape : ∃ gs, items.mapM project = .ok gs ∧
      plan = ⟨cypherPolicy, .graphReturn (gs.map ProjectionItem.alias) .rowSet
        (.graphSort [⟨.binding key, elabSortDir dir, elabNullsOrder dir⟩]
          (.graphProject .replaceScope gs .propagateError .graphOneRow))⟩ := by
    have hp : elabProjection [] .graphOneRow (.mk false false items [(.var key, dir)] none none) =
        (items.mapM project >>= fun gs =>
          .ok (.graphSort [⟨.binding key, elabSortDir dir, elabNullsOrder dir⟩]
            (.graphProject .replaceScope gs .propagateError .graphOneRow), gs.map ProjectionItem.alias)) := by
      simp only [elabProjection, hnoAgg, Bool.false_eq_true, if_false, List.nil_append,
        List.isEmpty_cons, List.mapM_cons, List.mapM_nil, elabExpr, elabConstNat,
        bind, Except.bind, pure, Except.pure, project]
      rfl
    simp only [elaborate, elabClauses, elabUnions, elabClause, hp] at helab
    cases he : items.mapM project with
    | error e => simp [he, bind, Except.bind] at helab
    | ok gs =>
      simp [he, bind, Except.bind, pure, Except.pure] at helab
      exact ⟨gs, rfl, helab.symm⟩
  obtain ⟨gs, hgs, rfl⟩ := hshape
  let G := graphOf m db
  let E : Env := ⟨embedGraph G, params, procs⟩
  change (evalClause E [[]] (.return (.mk false false items [(.var key, dir)] none none)) >>=
    fun rs => Except.ok rs) >>= (fun rs => Except.ok rs) = .ok rows at hr
  simp only [bind_ok, Except.ok.injEq] at hr
  obtain ⟨_, ⟨_, hr, rfl⟩, rfl⟩ := hr
  change (evalProjection E [[]] (.mk false false items [(.var key, dir)] none none) >>=
    fun ps => Except.ok (ps.map Prod.fst)) = _ at hr
  rw [evalProjection_order_single _ _ _ _ _ hnoAgg] at hr
  simp only [bind_ok, pure_ok, Except.ok.injEq, List.map_cons, List.map_nil] at hr
  obtain ⟨_, ⟨out, heval, _, _, rfl⟩, rfl⟩ := hr
  obtain ⟨fs, hfs⟩ := projItems_denote items hgs
  have hemp : RowRel G [] emptyRow := fun _ _ h => by cases h
  have hgnd : (gs.map ProjectionItem.alias).Nodup := projItems_aliases items hgs ▸ hnd
  have ho := evalItems_rowRel hemp items gs fs out hgs hfs (fun it hi => hitems it hi) heval hgnd
  refine ⟨_, ?_, Forall2.cons ho .nil⟩
  simp [run, policySupported, cypherPolicy, runQuery, runReturn, eval, hfs,
    denoteSortKeys, denote, CypherLean.sortKeys, sortBy, insertBy, List.map_map, Function.comp_def]

end CypherLean.Elaborate
