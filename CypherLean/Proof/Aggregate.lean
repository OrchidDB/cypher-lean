import CypherLean.Proof.Quant
import CypherLean.Proof.Group

/-!
# Aggregation and GROUP BY
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

mutual
theorem noAgg_grp (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ e : Sql.Expr, e.noAgg = true → evalExpr db T grp e = evalExpr db T [] e
  | .col .., _ | .lit _, _ | .exists _, _ | .sub _, _ => rfl
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [Sql.Expr.noAgg, Bool.and_eq_true] at h
    simp only [evalExpr, noAgg_grp db T grp a h.1, noAgg_grp db T grp b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [Sql.Expr.noAgg] at h
    simp only [evalExpr, noAgg_grp db T grp a h]
  | .caseWhen arms d, h => by
    simp only [Sql.Expr.noAgg, Bool.and_eq_true] at h
    simp only [evalExpr, noAggArms_grp db T grp arms h.1, noAgg_grp db T grp d h.2]
  | .countStar, h | .agg .., h => by simp [Sql.Expr.noAgg] at h
  | .array xs, h | .fn _ xs, h => by simp only [evalExpr, noAggValues_grp db T grp xs h]

theorem noAggValues_grp (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ xs, noAggValues xs = true → evalValues db T grp xs = evalValues db T [] xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [noAggValues, Bool.and_eq_true] at h
    simp only [evalValues, noAgg_grp db T grp x h.1, noAggValues_grp db T grp xs h.2]

theorem noAggArms_grp (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Sql.Expr × Sql.Expr), noAggArms arms = true → evalArms db T grp arms = evalArms db T [] arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [noAggArms, Bool.and_eq_true] at h
    simp only [evalArms, noAgg_grp db T grp c h.1.1, noAgg_grp db T grp v h.1.2, noAggArms_grp db T grp rest h.2]
end

/-- Two members of a list with pairwise-distinct keys and equal keys are equal. -/
theorem pairwise_unique {R : β → β → Prop} : ∀ {l : List β}, l.Pairwise R → ∀ {x y}, x ∈ l → y ∈ l →
    ¬R x y → ¬R y x → x = y
  | [], _, _, _, hx, _, _, _ => by simp at hx
  | z :: zs, h, x, y, hx, hy, hxy, hyx => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd (h.1 y hy') hxy
    · exact absurd (h.1 x hx') hyx
    · exact pairwise_unique h.2 hx' hy' hxy hyx

theorem node_key_unique {m : Mapping} {db : Tables α} (hv : ValidDb m db) {nm : NodeMapping} (hnm : nm ∈ m.nodes)
    {r s : Row α} (hr : r ∈ db nm.table) (hs : s ∈ db nm.table) (h : nm.key.map r = nm.key.map s) : r = s :=
  pairwise_unique (hv.1 nm hnm).2 hr hs (fun h' => h' h) (fun h' => h' h.symm)

theorem edge_id_unique {m : Mapping} {db : Tables α} (hv : ValidDb m db) {em : EdgeMapping} (hem : em ∈ m.edges)
    {r s : Row α} (hr : r ∈ db em.table) (hs : s ∈ db em.table) (h : em.id.map r = em.id.map s) : r = s :=
  pairwise_unique (hv.2 em hem).2 hr hs (fun h' => h' h) (fun h' => h' h.symm)

theorem evalKeys_map (db : Tables α) (T : Stack α) :
    ∀ ks : List Sql.Expr, evalKeys db T ks = ks.map (evalExpr db T [])
  | [] => rfl
  | _ :: rest => by simp [evalKeys, evalKeys_map db T rest]

theorem lookupCell_evalItems (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ (items : List (Sql.Expr × String)), (items.map (·.2)).Nodup → ∀ q ∈ items,
      lookupCell (evalItems db T grp items) q.2 = evalExpr db T grp q.1
  | [], _, q, hq => by simp at hq
  | (e, n) :: rest, hnd, q, hq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp [evalItems, lookupCell]
    · have hne : (n == q.2) = false := by
        simp only [beq_eq_false_iff_ne]; intro h; exact hnd.1 (h ▸ List.mem_map_of_mem hq')
      have := lookupCell_evalItems db T grp rest hnd.2 q hq'
      simp only [lookupCell, evalItems, List.find?_cons, hne] at this ⊢
      exact this

theorem lookupCol_derived (S : Stack α) (lc : Row α) (c : String) : lookupCol (S ++ [[lc]]) S.length 0 c = lc c := by
  simp [lookupCol]

theorem groupItem_ok {m : Mapping} {db : Tables α} (hv : ValidDb m db) {ctx : Ctx} {it : ProjectionItem}
    {cols : List (Sql.Expr × String)} {keys : List Sql.Expr} {mk : Nat → Nat → Slot}
    (h : groupItem ctx it = .ok (cols, keys, mk)) :
    ∃ f, denote (α := α) it.expr = some f ∧ keys = cols.map (·.1) ∧
      (∀ x T y T', Agrees m db ctx x T → Agrees m db ctx y T' →
        (f x = f y ↔ keys.map (evalExpr db T []) = keys.map (evalExpr db T' []))) ∧
      (∀ x T (S : Stack α) (lc : Row α), Agrees m db ctx x T →
        (∀ q ∈ cols, lc q.2 = evalExpr db T [] q.1) → SlotAgrees m db (S ++ [[lc]]) (f x) (mk S.length 0)) := by
  unfold groupItem at h
  split at h
  · rename_i b hb
    simp only [bind_ok] at h
    obtain ⟨s, hs, h⟩ := h
    cases s with
    | node l p nm pre =>
      simp only [bind_ok, ensure_ok, pure_ok, Prod.mk.injEq] at h
      obtain ⟨_, hk, rfl, rfl, rfl⟩ := h
      refine ⟨fun x => x b, by rw [hb]; rfl, rfl, ?_, ?_⟩
      · intro x T y T' hx hy
        have ax := hx b _ (ctxLookup_ok hs)
        have ay := hy b _ (ctxLookup_ok hs)
        obtain ⟨c0, cs, hc0⟩ := List.exists_cons_of_ne_nil (by simpa using hk : nm.key ≠ [])
        have hc0m : c0 ∈ nodeCols nm := mem_nodeCols_key (by rw [hc0]; simp)
        simp only [List.map_map, Function.comp_def, evalExpr]
        rcases ax with ⟨hnm, r1, hr1, hv1, hc1⟩ | ⟨hv1, hc1⟩ <;> rcases ay with ⟨_, r2, hr2, hv2, hc2⟩ | ⟨hv2, hc2⟩
        · rw [hv1, hv2, GVal.node.injEq, nodeOf_eq_iff_key hv hnm hr1 hr2]
          constructor
          · intro h
            have heq := key_row_unique (hv.1 nm hnm).2 hr1 hr2 h
            subst r2
            apply List.map_congr_left
            intro c hc
            rw [hc1 c hc, hc2 c hc]
          · intro h
            apply List.map_congr_left
            intro c hc
            have hcol := mem_nodeCols_key (nm := nm) hc
            rw [← hc1 c hcol, ← hc2 c hcol]
            exact List.map_inj_left.mp h c hcol
        · rw [hv1, hv2]; simp only [reduceCtorEq, false_iff]
          intro h
          have := List.map_inj_left.mp h c0 hc0m
          rw [hc1 c0 hc0m, hc2 c0 hc0m] at this
          have hs := (hv.1 nm hnm).1 r1 hr1 c0 (by rw [hc0]; simp)
          simp [this] at hs
        · rw [hv1, hv2]; simp only [reduceCtorEq, false_iff]
          intro h
          rename_i hnm2
          have := List.map_inj_left.mp h c0 hc0m
          rw [hc1 c0 hc0m, hc2 c0 hc0m] at this
          have hs := (hv.1 nm hnm2).1 r2 hr2 c0 (by rw [hc0]; simp)
          simp [← this] at hs
        · rw [hv1, hv2]; simp only [true_iff]
          apply List.map_congr_left; intro c hc; rw [hc1 c hc, hc2 c hc]
      · intro x T S lc hx hlc
        have ax := hx b _ (ctxLookup_ok hs)
        have hcol : ∀ c ∈ nodeCols nm, lc (it.alias ++ "." ++ c) = lookupCol T l p (pre ++ c) := by
          intro c hc
          have := hlc (Sql.Expr.col l p (pre ++ c), it.alias ++ "." ++ c) (List.mem_map_of_mem hc)
          simpa [evalExpr] using this
        rcases ax with ⟨hnm, r1, hr1, hv1, hc1⟩ | ⟨hv1, hc1⟩
        · exact .inl ⟨hnm, r1, hr1, hv1, fun c hc => by rw [lookupCol_derived, hcol c hc, hc1 c hc]⟩
        · exact .inr ⟨hv1, fun c hc => by rw [lookupCol_derived, hcol c hc, hc1 c hc]⟩
    | val e =>
      simp only [pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨fun x => x b, by rw [hb]; rfl, rfl, ?_, ?_⟩
      · intro x T y T' hx hy
        have ax : x b = ofCell (evalExpr db T [] e) := hx b _ (ctxLookup_ok hs)
        have ay : y b = ofCell (evalExpr db T' [] e) := hy b _ (ctxLookup_ok hs)
        show x b = y b ↔ _
        rw [ax, ay]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        exact ⟨ofCell_inj _ _, congrArg _⟩
      · intro x T S lc hx hlc
        have ax : x b = ofCell (evalExpr db T [] e) := hx b _ (ctxLookup_ok hs)
        show x b = ofCell (evalExpr db (S ++ [[lc]]) [] (.col S.length 0 it.alias))
        rw [ax, evalExpr, lookupCol_derived, hlc (e, it.alias) (by simp)]
    | rel _ _ _ => cases h
    | path _ => cases h
    | untracked => cases h
  · rename_i e hne
    simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨x0, hx0, rfl, rfl, rfl⟩ := h
    obtain ⟨f, hf, ef⟩ := lowerExpr_ok m db hv ctx _ x0 hx0
    refine ⟨f, hf, rfl, ?_, ?_⟩
    · intro x T y T' hx hy
      rw [ef x T hx, ef y T' hy]; simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact ⟨ofCell_inj _ _, congrArg _⟩
    · intro x T S lc hx hlc
      show f x = ofCell (evalExpr db (S ++ [[lc]]) [] (.col S.length 0 it.alias))
      rw [ef x T hx, evalExpr, lookupCol_derived, hlc (x0, it.alias) (by simp)]

theorem Forall2.filter_nonnull {R : GVal α → Option α → Prop} (hn : ∀ v c, R v c → (v.isNull = true ↔ c = none)) :
    ∀ {vs cs}, Forall2 R vs cs → Forall2 (fun v a => R v (some a)) (vs.filter (!·.isNull)) (cs.filterMap id)
  | _, _, .nil => .nil
  | _, _, .cons (x := v) (y := c) h hs => by
    cases c with
    | none =>
      have : v.isNull = true := (hn v none h).mpr rfl
      simp [List.filter_cons, this]; exact Forall2.filter_nonnull hn hs
    | some a =>
      have : v.isNull = false := by
        cases hv : v.isNull
        · rfl
        · have := (hn v (some a) h).mp hv; cases this
      simp [List.filter_cons, this]; exact .cons h (Forall2.filter_nonnull hn hs)

/-- `count` and `count(DISTINCT …)` agree on corresponding values. -/
theorem counts_agree {R : GVal α → Option α → Prop} (hn : ∀ v c, R v c → (v.isNull = true ↔ c = none))
    (hinj : ∀ v1 c1 v2 c2, R v1 c1 → R v2 c2 → (v1 = v2 ↔ c1 = c2)) {vs cs} (h : Forall2 R vs cs) :
    (vs.filter (!·.isNull)).length = (cs.filterMap id).length ∧
      (uniqueBy id (vs.filter (!·.isNull))).length = (uniqueBy id (cs.filterMap id)).length := by
  have hf := Forall2.filter_nonnull hn h
  refine ⟨hf.length', ?_⟩
  exact (hf.uniqueBy (f := id) (g := id) fun a b c d hab hcd => by
    simpa using hinj a (some b) c (some d) hab hcd).length'

/-- How an aggregate argument reads in the graph and in SQL. -/
structure ArgOk (m : Mapping) (db : Tables α) (ctx : Ctx) (kind : AggKind) (f : Den α) (x : Sql.Expr) : Prop where
  rel : ∃ R : GVal α → Option α → Prop,
    (∀ v c, R v c → (v.isNull = true ↔ c = none)) ∧
    (∀ v1 c1 v2 c2, R v1 c1 → R v2 c2 → (v1 = v2 ↔ c1 = c2)) ∧
    (∀ y T, Agrees m db ctx y T → R (f y) (evalExpr db T [] x))
  scalar : countable kind = false → ∀ y T, Agrees m db ctx y T → f y = ofCell (evalExpr db T [] x)

theorem ArgOk.of_val {m : Mapping} {db : Tables α} {ctx : Ctx} {kind : AggKind} {f : Den α} {x : Sql.Expr}
    (h : ∀ y T, Agrees m db ctx y T → f y = ofCell (evalExpr db T [] x)) : ArgOk m db ctx kind f x where
  rel := ⟨fun v c => v = ofCell c, fun v c h => by subst h; cases c <;> simp [ofCell, GVal.isNull],
    fun v1 c1 v2 c2 h1 h2 => by subst h1 h2; exact ⟨ofCell_inj _ _, congrArg _⟩, h⟩
  scalar := fun _ => h

theorem aggArg_some {m : Mapping} {db : Tables α} (hv : ValidDb m db) {ctx : Ctx} {kind : AggKind}
    {e : GraphIR.Expr} {x : Sql.Expr} (h : aggArg ctx kind (some e) = .ok (some x)) :
    ∃ f, denote (α := α) e = some f ∧ ArgOk m db ctx kind f x := by
  by_cases hb : ∃ b, e = .binding b
  · obtain ⟨b, rfl⟩ := hb
    simp only [aggArg, bind_ok] at h
    obtain ⟨s, hs, h⟩ := h
    refine ⟨fun y => y b, rfl, ?_⟩
    cases s with
    | val e' =>
      dsimp only at h
      simp only [pure_ok, Option.some.injEq] at h; subst h
      exact .of_val fun y T hy => hy b _ (ctxLookup_ok hs)
    | node l p nm pre =>
      dsimp only at h
      by_cases hk : countable kind = true
      · rw [if_pos hk] at h
        cases hc0 : nm.key with
        | nil => simp [hc0, keyCol, Except.map] at h
        | cons c0 cs0 =>
          cases cs0 with
          | nil =>
            simp only [hc0, keyCol, Except.map, Option.some.injEq, Except.ok.injEq] at h; subst h
            refine ⟨⟨fun v c => (nm ∈ m.nodes ∧ ∃ r ∈ db nm.table, v = .node (nodeOf nm r) ∧ c = r c0) ∨
                (v = .null ∧ c = none), ?_, ?_, ?_⟩, fun hc => by simp [hk] at hc⟩
            · rintro v c (⟨hnm, r, hr, rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · have := (hv.1 nm hnm).1 r hr c0 (by rw [hc0]; simp)
                simp only [GVal.isNull, Bool.false_eq_true, false_iff]; intro h0; simp [h0] at this
              · simp [GVal.isNull]
            · rintro v1 c1 v2 c2 (⟨hnm, r1, hr1, rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨_, r2, hr2, rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · constructor
                · intro h; simp only [GVal.node.injEq, nodeOf, GNode.mk.injEq, hc0] at h; simpa using h.2.1
                · intro h; rw [node_key_unique hv hnm hr1 hr2 (by simp [hc0, h])]
              · simp only [reduceCtorEq, false_iff]; intro h0
                have := (hv.1 nm hnm).1 r1 hr1 c0 (by rw [hc0]; simp); simp [h0] at this
              · simp only [reduceCtorEq, false_iff]; intro h0
                rename_i hnm2
                have := (hv.1 nm hnm2).1 r2 hr2 c0 (by rw [hc0]; simp); simp [← h0] at this
              · simp
            · intro y T hy
              have hc0m : c0 ∈ nodeCols nm := mem_nodeCols_key (by rw [hc0]; simp)
              rcases hy b _ (ctxLookup_ok hs) with ⟨hnm, r, hr, hv', hc⟩ | ⟨hv', hc⟩
              · exact .inl ⟨hnm, r, hr, hv', by simp [evalExpr, hc c0 hc0m]⟩
              · exact .inr ⟨hv', by simp [evalExpr, hc c0 hc0m]⟩
          | cons c1 cs1 =>
            simp only [hc0, keyCol, Except.map, Option.some.injEq, Except.ok.injEq] at h; subst h
            refine ⟨⟨fun v c => (nm ∈ m.nodes ∧ ∃ r ∈ db nm.table, v = .node (nodeOf nm r) ∧
                c = some (Scalar.nullableList (nm.key.map r))) ∨ (v = .null ∧ c = none), ?_, ?_, ?_⟩,
              fun hc => by simp [hk] at hc⟩
            · rintro v c (⟨_, _, _, rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [GVal.isNull]
            · rintro v1 c1 v2 c2 (⟨hnm, r1, hr1, rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨_, r2, hr2, rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · constructor
                · intro h; simp only [GVal.node.injEq, nodeOf, GNode.mk.injEq] at h; rw [h.2.1]
                · intro h; simp only [Option.some.injEq] at h
                  rw [node_key_unique hv hnm hr1 hr2 (Scalar.nullableList_inj _ _ h)]
              · simp
              · simp
              · simp
            · intro y T hy
              have hev : ∀ (r : Row α), (∀ c ∈ nodeCols nm, lookupCol T l p (pre ++ c) = r c) →
                  evalValues db T [] ((c0 :: c1 :: cs1).map fun k => Sql.Expr.col l p (pre ++ k)) = nm.key.map r := by
                intro r hrc
                rw [hc0]
                have hgo : ∀ ks : List String, (∀ k ∈ ks, k ∈ nm.key) →
                    evalValues db T [] (ks.map fun k => Sql.Expr.col l p (pre ++ k)) = ks.map r := by
                  intro ks; induction ks with
                  | nil => intro _; rfl
                  | cons k ks ih =>
                    intro hks
                    simp only [List.map_cons, evalValues, evalExpr]
                    rw [hrc k (mem_nodeCols_key (hks k (List.mem_cons_self ..))),
                      ih (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'))]
                exact hgo (c0 :: c1 :: cs1) (fun k hk => by rw [hc0]; exact hk)
              rcases hy b _ (ctxLookup_ok hs) with ⟨hnm, r, hr, hv', hc⟩ | ⟨hv', hc⟩
              · refine .inl ⟨hnm, r, hr, hv', ?_⟩
                have hne : (r c0).isSome = true := (hv.1 nm hnm).1 r hr c0 (by rw [hc0]; simp)
                have hc0e : lookupCol T l p (pre ++ c0) = r c0 := hc c0 (mem_nodeCols_key (by rw [hc0]; simp))
                cases hr0 : r c0 with
                | none => simp [hr0] at hne
                | some a =>
                  have hv1 := hev r hc
                  simp only [List.map_cons] at hv1
                  simp [evalExpr, evalArms, caseCell, hc0e, hr0, isTrue, truthOf, Scalar.truth_ofBool, hv1]
              · refine .inr ⟨hv', ?_⟩
                have hc0e : lookupCol T l p (pre ++ c0) = none := hc c0 (mem_nodeCols_key (by rw [hc0]; simp))
                simp [evalExpr, evalArms, caseCell, hc0e, isTrue, truthOf, Scalar.truth_ofBool, Scalar.ofLit_null]
      · rw [if_neg hk] at h; cases h
    | rel r props id =>
      dsimp only at h
      by_cases hk : countable kind = true
      · rw [if_pos hk] at h
        cases r with
        | computed ce => simp [keyCol, Except.map] at h
        | table em =>
          cases hidl : id with
          | nil => simp [hidl, keyCol, Except.map] at h
          | cons c rest =>
          cases rest with
          | cons c2 cs =>
            simp only [hidl, keyCol, Except.map, Option.some.injEq, Except.ok.injEq] at h; subst h
            refine ⟨⟨fun v c' => (em ∈ m.edges ∧ ∃ r ∈ db em.table, v = .edge (edgeOf em r) ∧
                c' = some (Scalar.nullableList (em.id.map r))) ∨ (v = .null ∧ c' = none), ?_, ?_, ?_⟩,
              fun hc => by simp [hk] at hc⟩
            · rintro v c' (⟨_, _, _, rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [GVal.isNull]
            · rintro v1 c1 v2 c2 (⟨hem, r1, hr1, rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨_, r2, hr2, rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · constructor
                · intro h; simp only [GVal.edge.injEq, edgeOf, GEdge.mk.injEq] at h; rw [h.2.1]
                · intro h; simp only [Option.some.injEq] at h
                  rw [edge_id_unique hv hem hr1 hr2 (Scalar.nullableList_inj _ _ h)]
              · simp
              · simp
              · simp
            · intro y T hy
              have hev : ∀ (es : List Sql.Expr), evalValues db T [] es = es.map (evalExpr db T []) := by
                intro es; induction es with | nil => rfl | cons e es ih => simp [evalValues, ih]
              rcases hy b _ (ctxLookup_ok hs) with ⟨e, hv', hfrom, _, hids⟩ | ⟨hv', _, hnone⟩
              · obtain ⟨hem, row, hrow, rfl⟩ := hfrom
                refine .inl ⟨hem, row, hrow, hv', ?_⟩
                rw [hidl] at hids
                have hce : (evalExpr db T [] c).isSome = true := by
                  cases hid' : em.id with
                  | nil => simp [edgeOf, hid'] at hids
                  | cons i0 is =>
                    simp only [List.map_cons, edgeOf, hid', List.cons.injEq] at hids
                    rw [hids.1]
                    exact (hv.2 em hem).1 row hrow i0 (by rw [hid']; simp)
                cases hc0 : evalExpr db T [] c with
                | none => simp [hc0] at hce
                | some a =>
                  simp [evalExpr, evalArms, caseCell, hc0, isTrue, truthOf, Scalar.truth_ofBool, hev, hids, edgeOf]
              · refine .inr ⟨hv', ?_⟩
                have hc0 : evalExpr db T [] c = none := hnone c (by rw [hidl]; simp)
                simp [evalExpr, evalArms, caseCell, hc0, isTrue, truthOf, Scalar.truth_ofBool, Scalar.ofLit_null]
          | nil =>
            have hid : id = [c] := hidl
            simp only [hidl, keyCol, Except.map, Option.some.injEq, Except.ok.injEq] at h; subst h
            refine ⟨⟨fun v c' => (em ∈ m.edges ∧ ∃ r ∈ db em.table, v = .edge (edgeOf em r) ∧ [c'] = em.id.map r) ∨
                (v = .null ∧ c' = none), ?_, ?_, ?_⟩, fun hc => by simp [hk] at hc⟩
            · rintro v c' (⟨hem, r, hr, rfl, hc'⟩ | ⟨rfl, rfl⟩)
              · simp only [GVal.isNull, Bool.false_eq_true, false_iff]
                intro h0; subst h0
                cases hid' : em.id with
                | nil => simp [hid'] at hc'
                | cons c0 cs =>
                  simp [hid'] at hc'
                  have := (hv.2 em hem).1 r hr c0 (by rw [hid']; simp)
                  simp [← hc'.1] at this
              · simp [GVal.isNull]
            · rintro v1 c1 v2 c2 (⟨hem, r1, hr1, rfl, h1⟩ | ⟨rfl, rfl⟩) (⟨_, r2, hr2, rfl, h2⟩ | ⟨rfl, rfl⟩)
              · constructor
                · intro h; simp only [GVal.edge.injEq, edgeOf, GEdge.mk.injEq] at h
                  have : [c1] = [c2] := by rw [h1, h2, h.2.1]
                  simpa using this
                · intro h; rw [edge_id_unique hv hem hr1 hr2 (by rw [← h1, ← h2, h])]
              · simp only [reduceCtorEq, false_iff]; intro h0; subst h0
                cases hid' : em.id with
                | nil => simp [hid'] at h1
                | cons c0 cs =>
                  simp [hid'] at h1
                  have := (hv.2 em hem).1 r1 hr1 c0 (by rw [hid']; simp); simp [← h1.1] at this
              · simp only [reduceCtorEq, false_iff]; intro h0; subst h0
                rename_i hem2
                cases hid' : em.id with
                | nil => simp [hid'] at h2
                | cons c0 cs =>
                  simp [hid'] at h2
                  have := (hv.2 em hem2).1 r2 hr2 c0 (by rw [hid']; simp); simp [← h2.1] at this
              · simp
            · intro y T hy
              rcases hy b _ (ctxLookup_ok hs) with ⟨e, hv', hfrom, _, hids⟩ | ⟨hv', _, hnone⟩
              · obtain ⟨hem, row, hrow, rfl⟩ := hfrom
                exact .inl ⟨hem, row, hrow, hv', by rw [hid] at hids; simpa [edgeOf] using hids⟩
              · exact .inr ⟨hv', hnone c (by rw [hid]; simp)⟩
      · rw [if_neg hk] at h; cases h
    | path _ =>
      dsimp only at h
      by_cases hk : countable kind = true
      · rw [if_pos hk] at h; simp [keyCol, Except.map] at h
      · rw [if_neg hk] at h; cases h
    | untracked =>
      dsimp only at h
      by_cases hk : countable kind = true
      · rw [if_pos hk] at h; simp [keyCol, Except.map] at h
      · rw [if_neg hk] at h; cases h
  · have heq : aggArg ctx kind (some e) = (lowerExpr ctx e).map some := by
      cases e <;> first | (exfalso; exact hb ⟨_, rfl⟩) | rfl
    rw [heq] at h
    simp only [Except.map] at h
    split at h
    · cases h
    · rename_i x0 hx0
      simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
      obtain ⟨f, hf, ef⟩ := lowerExpr_ok m db hv ctx e _ hx0
      exact ⟨f, hf, .of_val ef⟩

def aggDen (a : AggCall) : Option (Option (Den α)) :=
  match a.arg with
  | some e => (denote e).map some
  | none => some none

theorem aggArg_none {ctx : Ctx} {kind : AggKind} {arg : Option GraphIR.Expr} (h : aggArg ctx kind arg = .ok none) :
    arg = none := by
  cases arg with
  | none => rfl
  | some e =>
    exfalso
    by_cases hb : ∃ b, e = .binding b
    · obtain ⟨b, rfl⟩ := hb
      simp only [aggArg, bind_ok] at h
      obtain ⟨s, _, h⟩ := h
      cases s <;> dsimp only at h
      all_goals first
        | (simp [pure_ok] at h)
        | (by_cases hk : countable kind = true
           · rw [if_pos hk] at h; simp [keyCol, Except.map] at h
           · rw [if_neg hk] at h; cases h)
        | (by_cases hk : countable kind = true
           · rw [if_pos hk] at h; revert h; simp only [keyCol, Except.map]; split <;> simp
           · rw [if_neg hk] at h; cases h)
        | (by_cases hk : countable kind = true
           · rw [if_pos hk] at h; revert h; simp only [keyCol, Except.map]
             split <;> (try split) <;> simp
           · rw [if_neg hk] at h; cases h)
    · have heq : aggArg ctx kind (some e) = (lowerExpr ctx e).map some := by
        cases e <;> first | (exfalso; exact hb ⟨_, rfl⟩) | rfl
      rw [heq] at h
      revert h; simp only [Except.map]; split <;> simp

theorem dropLast_snoc' (S : Stack α) (lv : Level α) : (S ++ [lv]).dropLast = S := by simp

theorem argRel_forall2 {m : Mapping} {db : Tables α} {ctx : Ctx} {kind : AggKind} {f : Den α} {x : Sql.Expr}
    (hok : ArgOk m db ctx kind f x) (S : Stack α) {g grp} (hrel : Forall2 (fun y lv => Agrees m db ctx y (S ++ [lv])) g grp) :
    ∃ R : GVal α → Option α → Prop, (∀ v c, R v c → (v.isNull = true ↔ c = none)) ∧
      (∀ v1 c1 v2 c2, R v1 c1 → R v2 c2 → (v1 = v2 ↔ c1 = c2)) ∧
      Forall2 R (g.map f) (grp.map fun lv => evalExpr db (S ++ [lv]) [] x) := by
  obtain ⟨R, hn, hinj, hR⟩ := hok.rel
  exact ⟨R, hn, hinj, hrel.map fun y lv h => hR y _ h⟩

theorem scalar_cells {m : Mapping} {db : Tables α} {ctx : Ctx} {kind : AggKind} {f : Den α} {x : Sql.Expr}
    (hok : ArgOk m db ctx kind f x) (hk : countable kind = false) (S : Stack α) {g grp}
    (hrel : Forall2 (fun y lv => Agrees m db ctx y (S ++ [lv])) g grp) :
    g.map (cellOf ∘ f) = grp.map fun lv => evalExpr db (S ++ [lv]) [] x :=
  Forall2.map_eq (fun y lv h => by simp [hok.scalar hk y _ h, cellOf_ofCell]) hrel

theorem evalAgg (db : Tables α) (S : Stack α) (rep : Level α) (grp : List (Level α)) (fn : AggFn) (x : Sql.Expr) :
    evalExpr db (S ++ [rep]) grp (.agg fn x) = aggCells fn (grp.map fun lv => evalExpr db (S ++ [lv]) [] x) := by
  simp [evalExpr]

theorem lowerAgg_ok {m : Mapping} {db : Tables α} (hv : ValidDb m db) {ctx : Ctx} {a : AggCall} {x : Sql.Expr}
    (h : lowerAgg ctx a = .ok x) :
    ∃ d, aggDen (α := α) a = some d ∧ ∀ (S : Stack α) (g : List (BRow α)) (grp : List (Level α)) (rep : Level α),
      Forall2 (fun y lv => Agrees m db ctx y (S ++ [lv])) g grp →
        aggG a.kind a.distinct d g = some (ofCell (evalExpr db (S ++ [rep]) grp x)) := by
  simp only [lowerAgg, bind_ok] at h
  obtain ⟨arg, harg, h⟩ := h
  cases arg with
  | none =>
    have ha := aggArg_none harg
    refine ⟨none, by simp [aggDen, ha], fun S g grp rep hrel => ?_⟩
    cases hk : a.kind <;> cases hd : a.distinct <;> simp [hk, hd, pure_ok] at h
    subst h
    simp [aggG, evalExpr, ofCell, hrel.length']
  | some x' =>
    cases harg' : a.arg with
    | none => simp [harg', aggArg, pure_ok] at harg
    | some e =>
      rw [harg'] at harg
      obtain ⟨f, hf, hok⟩ := aggArg_some hv harg
      refine ⟨some f, by simp [aggDen, harg', hf], fun S g grp rep hrel => ?_⟩
      obtain ⟨R, hn, hinj, hR⟩ := argRel_forall2 hok S hrel
      have hc := counts_agree hn hinj hR
      cases hk : a.kind <;> cases hd : a.distinct <;> simp [hk, hd, pure_ok] at h <;> subst h <;>
        simp only [aggG, evalAgg, aggCells, ofCell, hc.1, hc.2, Bool.false_eq_true, if_false, if_true,
          List.map_map] <;>
        first
        | rfl
        | (rw [scalar_cells hok (by simp [countable, hk]) S hrel])

/-- A group item's denotation and its SQL columns, keys and output slot. -/
def GroupOk (m : Mapping) (db : Tables α) (ctx : Ctx) (d : String × Den α)
    (gi : List (Sql.Expr × String) × List Sql.Expr × (Nat → Nat → Slot)) : Prop :=
  gi.2.1 = gi.1.map (·.1) ∧
  (∀ x T y T', Agrees m db ctx x T → Agrees m db ctx y T' →
    (d.2 x = d.2 y ↔ gi.2.1.map (evalExpr db T []) = gi.2.1.map (evalExpr db T' []))) ∧
  (∀ x T (S : Stack α) (lc : Row α), Agrees m db ctx x T →
    (∀ q ∈ gi.1, lc q.2 = evalExpr db T [] q.1) → SlotAgrees m db (S ++ [[lc]]) (d.2 x) (gi.2.2 S.length 0))

theorem groups_ok {m : Mapping} {db : Tables α} (hv : ValidDb m db) (ctx : Ctx) :
    ∀ (group : List ProjectionItem) gs, group.mapM (groupItem ctx) = .ok gs →
      ∃ gsD, group.mapM (fun it => (denote (α := α) it.expr).map (it.alias, ·)) = some gsD ∧
        gsD.map (·.1) = group.map (·.alias) ∧ Forall2 (GroupOk m db ctx) gsD gs
  | [], gs, h => by simp [pure_ok] at h; subst h; exact ⟨[], rfl, rfl, .nil⟩
  | it :: rest, gs, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨⟨cols, keys, mk⟩, hi, gs', hgs', rfl⟩ := h
    obtain ⟨f, hf, hk, hA, hB⟩ := groupItem_ok hv hi
    obtain ⟨gsD, hgsD, hn, hrel⟩ := groups_ok hv ctx rest gs' hgs'
    exact ⟨(it.alias, f) :: gsD, by simp [List.mapM_cons, hf, hgsD], by simp [hn],
      .cons ⟨hk, hA, hB⟩ hrel⟩

def AggOk (m : Mapping) (db : Tables α) (ctx : Ctx) (ad : String × AggKind × Bool × Option (Den α))
    (q : Sql.Expr × String) : Prop :=
  ad.1 = q.2 ∧ ∀ (S : Stack α) (g : List (BRow α)) (grp : List (Level α)) (rep : Level α),
    Forall2 (fun y lv => Agrees m db ctx y (S ++ [lv])) g grp →
      aggG ad.2.1 ad.2.2.1 ad.2.2.2 g = some (ofCell (evalExpr db (S ++ [rep]) grp q.1))

theorem aggs_ok {m : Mapping} {db : Tables α} (hv : ValidDb m db) (ctx : Ctx) :
    ∀ (aggs : List AggCall) as, aggs.mapM (fun a => (fun x => (x, a.alias)) <$> lowerAgg ctx a) = .ok as →
      ∃ asD, denoteAggs (α := α) aggs = some asD ∧ asD.map (·.1) = aggs.map (·.alias) ∧ Forall2 (AggOk m db ctx) asD as
  | [], as, h => by simp [pure_ok] at h; subst h; exact ⟨[], rfl, rfl, .nil⟩
  | a :: rest, as, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨q, hq, as', has', rfl⟩ := h
    simp only [Functor.map, Except.map] at hq
    split at hq
    · cases hq
    · rename_i x hx
      simp only [Except.ok.injEq] at hq; subst hq
      obtain ⟨d, hd, hval⟩ := lowerAgg_ok hv hx
      obtain ⟨asD, hasD, hn, hrel⟩ := aggs_ok hv ctx rest as' has'
      refine ⟨(a.alias, a.kind, a.distinct, d) :: asD, ?_, by simp [hn], .cons ⟨rfl, hval⟩ hrel⟩
      simp only [denoteAggs, hasD, Option.bind_eq_bind, Option.some_bind]
      unfold aggDen at hd
      cases ha : a.arg with
      | none => simp [ha] at hd; subst hd; rfl
      | some e =>
        simp only [ha] at hd
        cases hden : denote (α := α) e with
        | none => simp [hden] at hd
        | some f => simp [hden] at hd; subst hd; simp [hden]

def lookupBy (l : List (String × β)) (x : String) : Option β := (l.find? (·.1 == x)).map (·.2)

theorem lookupBy_cons (b : String) (v : β) (l : List (String × β)) (x : String) :
    lookupBy ((b, v) :: l) x = if x = b then some v else lookupBy l x := by
  by_cases h : x = b
  · subst h; simp [lookupBy]
  · have : (b == x) = false := by simp; exact Ne.symm h
    simp [lookupBy, List.find?_cons, this, h]

theorem lookupBy_parallel {P : β → γ → Prop} :
    ∀ {L1 : List (String × β)} {L2 : List (String × γ)}, Forall2 (fun p q => p.1 = q.1 ∧ P p.2 q.2) L1 L2 →
      ∀ x, (∀ a, lookupBy L1 x = some a → ∃ b, lookupBy L2 x = some b ∧ P a b) ∧
        (lookupBy L1 x = none → lookupBy L2 x = none)
  | _, _, .nil, x => ⟨fun a h => by simp [lookupBy] at h, fun _ => rfl⟩
  | _, _, .cons (x := (n1, a1)) (y := (n2, b1)) ⟨hn, hp⟩ hs, x => by
    simp only at hn; subst hn
    rw [lookupBy_cons, lookupBy_cons]
    by_cases hx : x = n1
    · simp only [hx, if_true, Option.some.injEq]
      exact ⟨fun a h => ⟨b1, rfl, h ▸ hp⟩, fun h => by cases h⟩
    · simp only [hx, if_false]; exact lookupBy_parallel hs x

theorem lookupBy_none {l : List (String × β)} {x : String} (h : x ∉ l.map (·.1)) : lookupBy l x = none := by
  induction l with
  | nil => rfl
  | cons q rest ih =>
    obtain ⟨b, v⟩ := q
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [lookupBy_cons, if_neg h.1]; exact ih h.2

theorem lookupBy_mem {l : List (String × β)} {x : String} {v : β} (h : lookupBy l x = some v) : x ∈ l.map (·.1) := by
  induction l with
  | nil => simp [lookupBy] at h
  | cons q rest ih =>
    obtain ⟨b, w⟩ := q
    rw [lookupBy_cons] at h
    split at h
    · rename_i hx; simp [hx]
    · simp [ih h]

theorem ctxSlot_eq_lookupBy (ctx : Ctx) (x : String) : ctxSlot ctx x = lookupBy ctx x := rfl

/-- The derived GROUP BY table of an aggregation. -/
def aggFrag (lvl : Nat) (group : List ProjectionItem) (aggs : List AggCall) (F : Frag)
    (gs : List (List (Sql.Expr × String) × List Sql.Expr × (Nat → Nat → Slot))) (as : List (Sql.Expr × String)) : Frag :=
  ⟨[.item (.derived (.mk false ((gs.map (·.1)).flatten ++ as) F.froms F.conds (some (gs.map (·.2.1)).flatten) [] 0 none))],
    [], (group.zip gs).map (fun p => (p.1.alias, p.2.2.2 lvl 0)) ++ aggs.map fun a => (a.alias, Slot.val (.col lvl 0 a.alias))⟩

theorem keyEquiv {m : Mapping} {db : Tables α} {ctx : Ctx} :
    ∀ {gsD : List (String × Den α)} {gs}, Forall2 (GroupOk m db ctx) gsD gs →
      ∀ x T y T', Agrees m db ctx x T → Agrees m db ctx y T' →
        (gsD.map (·.2 x) = gsD.map (·.2 y) ↔
          (gs.map (·.2.1)).flatten.map (evalExpr db T []) = (gs.map (·.2.1)).flatten.map (evalExpr db T' []))
  | _, _, .nil, _, _, _, _, _, _ => by simp
  | _, _, .cons (x := d) (y := gi) hg hs, x, T, y, T', hx, hy => by
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.cons.injEq]
    rw [hg.2.1 x T y T' hx hy, keyEquiv hs x T y T' hx hy]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2]
    · intro h
      exact List.append_inj h (by simp)

theorem Forall2.zip_left {R : β → γ → Prop} : ∀ {xs ys}, Forall2 R xs ys → xs.length = ys.length := Forall2.length'

/-- Group output slots line up with the group denotations. -/
theorem groupSlots {m : Mapping} {db : Tables α} {ctx : Ctx} (lvl : Nat) (rep : BRow α) (T T' : Stack α)
    (lc : Row α) (hrep : Agrees m db ctx rep T) (hT' : T'.length = lvl + 1 ∧ ∃ S : Stack α, S.length = lvl ∧ T' = S ++ [[lc]]) :
    ∀ (group : List ProjectionItem) gs (gsD : List (String × Den α)), Forall2 (GroupOk m db ctx) gsD gs →
      gsD.map (·.1) = group.map (·.alias) → (∀ gi ∈ gs, ∀ q ∈ gi.1, lc q.2 = evalExpr db T [] q.1) →
      Forall2 (fun p q => p.1 = q.1 ∧ SlotAgrees m db T' (q.2 rep) p.2) ((group.zip gs).map fun p => (p.1.alias, p.2.2.2 lvl 0)) gsD
  | [], _, _, h, hn, _ => by cases h <;> simp_all; exact .nil
  | it :: rest, gi :: gs, d :: gsD, .cons hg hs, hn, hc => by
    simp only [List.map_cons, List.cons.injEq] at hn
    obtain ⟨S, hS, rfl⟩ := hT'.2
    refine .cons ⟨hn.1.symm, ?_⟩ (groupSlots lvl rep _ _ lc hrep hT' rest gs gsD hs hn.2 fun g hg q hq => hc g (by simp [hg]) q hq)
    have := hg.2.2 rep T S lc hrep (hc gi (by simp))
    rw [hS] at this; exact this
  | _ :: _, [], _, h, hn, _ => by cases h; simp at hn
  | _ :: _, _ :: _, [], h, _, _ => by cases h

theorem Forall2.mem_right {R : β → γ → Prop} : ∀ {xs ys}, Forall2 R xs ys → ∀ y ∈ ys, ∃ x, x ∈ xs ∧ R x y
  | _, _, .nil, y, hy => by simp at hy
  | _, _, .cons h hs, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, by simp, h⟩
    · obtain ⟨x, hx, hr⟩ := Forall2.mem_right hs y hy; exact ⟨x, by simp [hx], hr⟩

theorem groupRow_eq (gs : List (String × Den α)) (rep : BRow α) (vals : List (String × GVal α)) (x : String) :
    groupRow gs rep vals x = match lookupBy vals x with
      | some v => v
      | none => match lookupBy gs x with
        | some f => f rep
        | none => .null := by
  simp only [groupRow, lookupBy]
  cases vals.find? (·.1 == x) with
  | some p => rfl
  | none =>
    simp only [Option.map_none']
    cases gs.find? (·.1 == x) with
    | some p => rfl
    | none => rfl

theorem as_names {ctx : Ctx} : ∀ {aggs : List AggCall} {as : List (Sql.Expr × String)},
    aggs.mapM (fun a => (fun x => (x, a.alias)) <$> lowerAgg ctx a) = .ok as → Forall2 (fun a q => q.2 = a.alias) aggs as
  | [], as, h => by simp [pure_ok] at h; subst h; exact .nil
  | a :: rest, as, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨q, hq, as', has', rfl⟩ := h
    simp only [Functor.map, Except.map] at hq
    split at hq
    · cases hq
    · simp only [Except.ok.injEq] at hq; subst hq; exact .cons rfl (as_names has')

theorem aggSlots {P : Slot → GVal α → Prop} (lvl : Nat) :
    ∀ {aggs : List AggCall} {as : List (Sql.Expr × String)} {vals : List (String × GVal α)},
      Forall2 (fun a q => q.2 = a.alias) aggs as →
      Forall2 (fun v q => v.1 = q.2 ∧ P (.val (.col lvl 0 q.2)) v.2) vals as →
      Forall2 (fun p v => p.1 = v.1 ∧ P p.2 v.2) (aggs.map fun a => (a.alias, Slot.val (.col lvl 0 a.alias))) vals
  | [], [], [], .nil, .nil => .nil
  | a :: aggs, q :: as, v :: vals, .cons h1 hs1, .cons h2 hs2 => by
    refine .cons ⟨by rw [h2.1, h1], ?_⟩ (aggSlots lvl hs1 hs2)
    show P (.val (.col lvl 0 a.alias)) v.2
    rw [← h1]; exact h2.2

theorem mem_groupBy_ne_nil [DecidableEq δ] (k : β → δ) (n : Nat) :
    ∀ {l : List β}, l.length ≤ n → ∀ g ∈ CypherLean.groupBy k l, g ≠ [] := by
  induction n with
  | zero => intro l hl g hg; cases l with
    | nil => rw [groupBy_nil] at hg; simp at hg
    | cons => simp at hl
  | succ n ih =>
    intro l hl g hg
    cases l with
    | nil => rw [groupBy_nil] at hg; simp at hg
    | cons x xs =>
      rw [groupBy_cons] at hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp
      · exact ih (by simp at hl; exact Nat.le_trans (List.length_filter_le _ _) (by omega)) g hg

theorem lookupBy_some_of_mem {l : List (String × β)} {x : String} (h : x ∈ l.map (·.1)) :
    lookupBy l x ≠ none := by
  induction l with
  | nil => simp at h
  | cons q rest ih =>
    obtain ⟨b, v⟩ := q
    rw [lookupBy_cons]
    split
    · simp
    · rename_i hx; simp only [List.map_cons, List.mem_cons] at h
      exact ih (h.resolve_left hx)

theorem groupRow_closed (lvl : Nat) (group : List ProjectionItem) (aggs : List AggCall) (F : Frag)
    (gs : List (List (Sql.Expr × String) × List Sql.Expr × (Nat → Nat → Slot))) (as : List (Sql.Expr × String))
    (gsD : List (String × Den α)) (rep : BRow α) (vals : List (String × GVal α))
    (hG : gsD.map (·.1) = group.map (·.alias)) (hlen : group.length = gs.length)
    (hV : vals.map (·.1) = aggs.map (·.alias)) :
    Closed (aggFrag lvl group aggs F gs as).ctx (groupRow gsD rep vals) := by
  intro b hb
  rw [ctxSlot_eq_lookupBy] at hb
  have hnot : b ∉ (aggFrag lvl group aggs F gs as).ctx.map (·.1) := fun h => lookupBy_some_of_mem h hb
  have hnames : (aggFrag lvl group aggs F gs as).ctx.map (·.1) = group.map (·.alias) ++ aggs.map (·.alias) := by
    simp only [aggFrag, List.map_append, List.map_map, Function.comp_def]
    congr 1
    have : ∀ (l1 : List ProjectionItem) (l2 : List (List (Sql.Expr × String) × List Sql.Expr × (Nat → Nat → Slot))),
        l1.length = l2.length → (l1.zip l2).map (fun p => p.1.alias) = l1.map (·.alias) := by
      intro l1; induction l1 with
      | nil => intro l2 _; rfl
      | cons x xs ih => intro l2 h; cases l2 with
        | nil => simp at h
        | cons y ys => simp at h; simp [ih ys h]
    exact this group gs hlen
  rw [hnames, List.mem_append, not_or, ← hG, ← hV] at hnot
  rw [groupRow_eq, lookupBy_none hnot.2, lookupBy_none hnot.1]

theorem sim_aggregate {octx : Ctx} {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl : Nat} {input : Node}
    {group : List ProjectionItem} {aggs : List AggCall} {fields : List String} {F : Frag}
    {gs : List (List (Sql.Expr × String) × List Sql.Expr × (Nat → Nat → Slot))} {as : List (Sql.Expr × String)}
    (ih : Sim m db lvl 0 octx input F)
    (hgs : group.mapM (groupItem F.ctx) = .ok gs)
    (has : aggs.mapM (fun a => (fun x => (x, a.alias)) <$> lowerAgg F.ctx a) = .ok as)
    (hnd : ((gs.map (·.1)).flatten ++ as).map (·.2) |>.Nodup)
    (hnames : ((group.map (·.alias)) ++ aggs.map (·.alias)).Nodup)
    (hkeys : (gs.all fun g => !g.2.1.isEmpty && g.2.1.all Sql.Expr.noAgg) = true) :
    Sim m db lvl 0 octx (.graphAggregate group aggs fields input) (aggFrag lvl group aggs F gs as) := by
  intro S lv0 r hS h0 hag hcl
  have hlv0 : lv0 = [] := List.eq_nil_of_length_eq_zero h0
  subst hlv0
  obtain ⟨rows, hrows, hrel, _⟩ := ih S [] r hS rfl hag hcl
  obtain ⟨gsD, hgsD, hnG, relG⟩ := groups_ok (α := α) hv F.ctx group gs hgs
  obtain ⟨asD, hasD, hnA, relA⟩ := aggs_ok (α := α) hv F.ctx aggs as has
  have hasn := as_names has
  have hkeys' := List.all_eq_true.mp hkeys
  let items := (gs.map (·.1)).flatten ++ as
  have hitems : ∀ (T : Stack α) (grp : List (Level α)) q, q ∈ items →
      lookupCell (evalItems db T grp items) q.2 = evalExpr db T grp q.1 :=
    fun T grp q hq => lookupCell_evalItems db T grp items hnd q hq
  -- one output row per group
  have per : ∀ (g : List (BRow α)) (grp : List (Level α)),
      Forall2 (fun y lv => Agrees m db F.ctx y (S ++ [lv])) g grp → (group ≠ [] → g ≠ []) →
      ∃ z, ((asD.mapM fun a => (aggG a.2.1 a.2.2.1 a.2.2.2 g).map (a.1, ·)).bind
          fun vals => some (groupRow gsD (g.headD emptyRow) vals)) = some z ∧
        (Agrees m db (aggFrag lvl group aggs F gs as).ctx z
          (S ++ [[lookupCell (evalItems db (S ++ [grp.headD []]) grp items)]]) ∧
         Closed (aggFrag lvl group aggs F gs as).ctx z) := by
    intro g grp hg hne
    obtain ⟨vals, hvals, hrelv⟩ := Forall2.mapM_some
      (f := fun (a : String × AggKind × Bool × Option (Den α)) => (aggG a.2.1 a.2.2.1 a.2.2.2 g).map (a.1, ·))
      (R' := fun (v : String × GVal α) (q : Sql.Expr × String) => v.1 = q.2 ∧ v.2 = ofCell (evalExpr db (S ++ [grp.headD []]) grp q.1))
      (fun ad q hq => ⟨(ad.1, ofCell (evalExpr db (S ++ [grp.headD []]) grp q.1)),
        by simp only [hq.2 S g grp (grp.headD []) hg]; rfl, hq.1, rfl⟩) relA
    refine ⟨_, by rw [hvals]; rfl, ?_, groupRow_closed lvl group aggs F gs as gsD _ vals hnG
      (by have := congrArg List.length hnG; simp at this; rw [← this]; exact Forall2.length' relG)
      (by rw [Forall2.map_eq (g := fun q => q.2) (fun v q h => h.1) hrelv]
          exact Forall2.map_eq (fun a q h => h.symm) hasn |>.symm)⟩
    intro x sl hsl
    simp only [aggFrag] at hsl
    rw [ctxSlot_append] at hsl
    -- aggregate slots and values line up
    have hA := aggSlots (P := fun s v => SlotAgrees m db
        (S ++ [[lookupCell (evalItems db (S ++ [grp.headD []]) grp items)]]) v s) lvl hasn
      (hrelv.imp_mem fun v q hq h => ⟨h.1, by
        show v.2 = ofCell (evalExpr db (S ++ [[lookupCell (evalItems db (S ++ [grp.headD []]) grp items)]]) []
          (.col lvl 0 q.2))
        rw [h.2, evalExpr, ← hS, lookupCol_derived, hitems _ grp q (List.mem_append_right _ hq)]⟩)
    rw [groupRow_eq]
    cases hG : ctxSlot (List.map (fun p => (p.1.alias, p.2.2.2 lvl 0)) (group.zip gs)) x with
    | some p =>
      simp only [hG, Option.some_or, Option.some.injEq] at hsl
      subst hsl
      have hx : (lookupBy (List.map (fun p => (p.1.alias, p.2.2.2 lvl 0)) (group.zip gs)) x) = some p := hG
      have hxG : x ∈ group.map (·.alias) := by
        have := lookupBy_mem hx
        simp only [List.map_map, Function.comp_def] at this
        obtain ⟨⟨it, gi⟩, hm, rfl⟩ := List.mem_map.mp this
        exact List.mem_map_of_mem (List.of_mem_zip hm).1
      have hxA : x ∉ vals.map (·.1) := by
        have hvn : vals.map (·.1) = aggs.map (·.alias) := by
          rw [Forall2.map_eq (g := fun q => q.2) (fun v q h => h.1) hrelv]
          exact Forall2.map_eq (fun a q h => h.symm) hasn |>.symm
        rw [hvn]; intro hm
        exact (List.pairwise_append.mp hnames).2.2 x hxG x hm rfl
      rw [lookupBy_none hxA]
      have hne' : g ≠ [] := hne (by rintro rfl; simp at hxG)
      obtain ⟨y0, ys, rfl⟩ := List.exists_cons_of_ne_nil hne'
      cases hg with
      | @cons _ lv0' _ lvs hy0 _ =>
        simp only [List.headD_cons]
        have hGS := groupSlots (ctx := F.ctx) lvl y0 (S ++ [lv0'])
          (S ++ [[lookupCell (evalItems db (S ++ [lv0']) (lv0' :: lvs) items)]])
          (lookupCell (evalItems db (S ++ [lv0']) (lv0' :: lvs) items)) hy0 ⟨by simp [hS], S, hS, rfl⟩
          group gs gsD relG hnG (fun gi hgi q hq => by
            rw [hitems (S ++ [lv0']) (lv0' :: lvs) q (List.mem_append_left _ (List.mem_flatten.mpr ⟨gi.1, List.mem_map_of_mem hgi, hq⟩))]
            have hk := hkeys' gi hgi
            simp only [Bool.and_eq_true, List.all_eq_true] at hk
            obtain ⟨d, _, hd⟩ := Forall2.mem_right relG gi hgi
            have hq1 : q.1 ∈ gi.2.1 := by rw [hd.1]; exact List.mem_map_of_mem hq
            exact noAgg_grp db _ _ q.1 (hk.2 q.1 hq1))
        obtain ⟨f, hf, hP⟩ := ((lookupBy_parallel (P := fun (s : Slot) (f : Den α) => SlotAgrees m db
          (S ++ [[lookupCell (evalItems db (S ++ [lv0']) (lv0' :: lvs) items)]]) (f y0) s) hGS x).1 p hx)
        simp only [hf, List.headD_cons]
        exact hP
    | none =>
      simp only [hG, Option.none_or] at hsl
      obtain ⟨v, hv', hP⟩ := (lookupBy_parallel (P := fun s v => SlotAgrees m db
        (S ++ [[lookupCell (evalItems db (S ++ [grp.headD []]) grp items)]]) v s) hA x).1 sl hsl
      simp only [hv']
      exact hP
  -- the SQL rows of the derived table
  have hsql : fragRows db S [] (aggFrag lvl group aggs F gs as) =
      (evalSelect db S (.mk false items F.froms F.conds (some (gs.map (·.2.1)).flatten) [] 0 none)).map
        fun row => [lookupCell row] := by
    simp [fragRows, aggFrag, evalFroms, evalItem, holdsAll, items]
    exact List.filter_eq_self.mpr fun _ _ => rfl
  rw [hsql]
  have hkept : Forall2 (fun y lv => Agrees m db F.ctx y (S ++ [lv])) rows
      ((evalFroms db S F.froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) F.conds) := hrel
  by_cases hg0 : group = []
  · subst hg0
    simp only [List.mapM_nil, pure_ok] at hgs; subst hgs
    have hgsD0 : gsD = [] := by simpa using hnG
    subst hgsD0
    obtain ⟨z, hz, hzag⟩ := per rows _ hkept (fun h => absurd rfl h)
    simp only [List.map_nil, List.flatten_nil, evalSelect, Bool.false_eq_true, if_false, orderRows_nil, window,
      List.drop_zero, List.map_cons, List.map_nil]
    refine ⟨[z], ?_, .cons hzag.1 .nil, by simpa using hzag.2⟩
    simp only [eval, hgsD, hasD, hrows, Option.bind_eq_bind, Option.some_bind, aggregateRows,
      List.isEmpty_nil, if_true, List.mapM_cons, List.mapM_nil, Option.pure_def] at hz ⊢
    rw [hz]; rfl
  · obtain ⟨it0, group', rfl⟩ := List.exists_cons_of_ne_nil hg0
    -- the key list is non-empty
    obtain ⟨gi0, gs', rfl⟩ : ∃ gi0 gs', gs = gi0 :: gs' := by
      cases gs with
      | nil =>
        exfalso
        simp only [List.mapM_cons, bind_ok, pure_ok] at hgs
        obtain ⟨_, _, _, _, h⟩ := hgs
        cases List.mapM (groupItem F.ctx) group' <;> simp [Functor.map, Except.map] at h
      | cons g gs' => exact ⟨g, gs', rfl⟩
    have hk0 := hkeys' gi0 (by simp)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hk0
    obtain ⟨k0, ks0, hk0'⟩ := List.exists_cons_of_ne_nil (by simpa using hk0.1 : gi0.2.1 ≠ [])
    have hK : ((gi0 :: gs').map (·.2.1)).flatten = k0 :: (ks0 ++ (gs'.map (·.2.1)).flatten) := by
      simp [hk0']
    have hgsDne : gsD.isEmpty = false := by
      cases gsD with
      | nil => simp at hnG
      | cons _ _ => rfl
    have hgrp := Forall2.groupBy (kG := fun x => gsD.map (·.2 x))
      (kS := fun lv => evalKeys db (S ++ [lv]) ((gi0 :: gs').map (·.2.1)).flatten)
      (fun a b c d hab hcd => by
        show _ ↔ evalKeys db (S ++ [b]) _ = evalKeys db (S ++ [d]) _
        rw [evalKeys_map, evalKeys_map]; exact keyEquiv relG a _ c _ hab hcd) rows.length (Nat.le_refl _) hkept
    rw [hK] at hgrp
    rw [hK]
    simp only [evalSelect, Bool.false_eq_true, if_false, orderRows_nil, window, List.drop_zero, List.map_map]
    have hrel' := hgrp.imp_mem fun g grp hgm h => (⟨h, hgm⟩ : _ ∧ _)
    obtain ⟨zs, hzs, hrelz⟩ := Forall2.mapM_some
      (R' := fun z (grp : List (Level α)) => Agrees m db (aggFrag lvl (it0 :: group') aggs F (gi0 :: gs') as).ctx z
        (S ++ [[lookupCell (evalItems db (S ++ [grp.headD []]) grp items)]]) ∧
        Closed (aggFrag lvl (it0 :: group') aggs F (gi0 :: gs') as).ctx z)
      (fun g grp hgg => by
        obtain ⟨h, hgm⟩ := hgg
        have hgne : grp ≠ [] := mem_groupBy_ne_nil _ _ (Nat.le_refl _) grp hgm
        obtain ⟨z, hz, hzag⟩ := per g grp h (fun _ => by
          intro hgnil; subst hgnil; cases h; exact hgne rfl)
        exact ⟨z, by simpa [Option.pure_def] using hz, hzag⟩) hrel'
    obtain ⟨hrelz, hclz⟩ := Forall2.split hrelz
    refine ⟨zs, ?_, ?_, hclz⟩
    · simp only [eval, hgsD, hasD, hrows, Option.bind_eq_bind, Option.some_bind, aggregateRows, hgsDne,
        Bool.false_eq_true, if_false]
      simp only [Option.pure_def]; simpa using hzs
    · have := hrelz.map (f := id)
        (g := fun (grp : List (Level α)) => [lookupCell (evalItems db (S ++ [grp.headD []]) grp items)])
        (R' := fun z lv => Agrees m db (aggFrag lvl (it0 :: group') aggs F (gi0 :: gs') as).ctx z (S ++ [lv]))
        (fun z grp h => h)
      simpa [List.map_map, Function.comp_def] using this

end CypherLean
