import CypherLean.Proof.Optional

/-!
# EXISTS / NOT EXISTS and correlated subqueries
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

theorem lookupCol_push (T ext : Stack α) (l p : Nat) (c : String) (hl : l < T.length) :
    lookupCol (T ++ ext) l p c = lookupCol T l p c := by
  simp [lookupCol, List.getElem?_append_left hl]

mutual
theorem levelsBelow_push (db : Tables α) (T ext : Stack α) :
    ∀ e : Sql.Expr, e.levelsBelow T.length = true → evalExpr db (T ++ ext) [] e = evalExpr db T [] e
  | .col l p c, h => by
    simp only [Sql.Expr.levelsBelow, decide_eq_true_eq] at h
    simp only [evalExpr, lookupCol_push T ext l p c h]
  | .lit _, _ => rfl
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [Sql.Expr.levelsBelow, Bool.and_eq_true] at h
    simp only [evalExpr, levelsBelow_push db T ext a h.1, levelsBelow_push db T ext b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [Sql.Expr.levelsBelow] at h
    simp only [evalExpr, levelsBelow_push db T ext a h]
  | .caseWhen arms d, h => by
    simp only [Sql.Expr.levelsBelow, Bool.and_eq_true] at h
    simp only [evalExpr, levelsBelowArms_push db T ext arms h.1, levelsBelow_push db T ext d h.2]
  | .countStar, h | .agg _ _, h | .exists _, h | .sub _, h => by simp [Sql.Expr.levelsBelow] at h

  | .array xs, h | .fn _ xs, h => by simp only [evalExpr, belowValues_push db T ext xs h]

theorem belowValues_push (db : Tables α) (T ext : Stack α) :
    ∀ xs, belowValues T.length xs = true → evalValues db (T ++ ext) [] xs = evalValues db T [] xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [belowValues, Bool.and_eq_true] at h
    simp only [evalValues, levelsBelow_push db T ext x h.1, belowValues_push db T ext xs h.2]

theorem levelsBelowArms_push (db : Tables α) (T ext : Stack α) :
    ∀ arms : List (Sql.Expr × Sql.Expr), levelsBelowArms T.length arms = true →
      evalArms db (T ++ ext) [] arms = evalArms db T [] arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [levelsBelowArms, Bool.and_eq_true] at h
    simp only [evalArms, levelsBelow_push db T ext c h.1.1, levelsBelow_push db T ext v h.1.2,
      levelsBelowArms_push db T ext rest h.2]
end

theorem Agrees.push {m : Mapping} {db : Tables α} {ctx : Ctx} {g : BRow α} {T : Stack α}
    (h : Agrees m db ctx g T) (hb : ctx.all (fun p => p.2.levelsBelow T.length) = true) (ext : Stack α) :
    Agrees m db ctx g (T ++ ext) := by
  intro x s hs
  have hsb := List.all_eq_true.mp hb _ (ctxSlot_mem hs)
  have ha := h x s hs
  have pe := fun (e : Sql.Expr) (he : e.levelsBelow T.length = true) => levelsBelow_push db T ext e he
  cases s with
  | node l p nm pre =>
    simp only [Slot.levelsBelow, decide_eq_true_eq] at hsb
    rcases ha with ⟨hnm, row, hrow, hv, hc⟩ | ⟨hv, hc⟩
    · exact .inl ⟨hnm, row, hrow, hv, fun c hc' => by rw [lookupCol_push T ext l p _ hsb]; exact hc c hc'⟩
    · exact .inr ⟨hv, fun c hc' => by rw [lookupCol_push T ext l p _ hsb]; exact hc c hc'⟩
  | rel r props id =>
    simp only [Slot.levelsBelow, Bool.and_eq_true, List.all_eq_true] at hsb
    rcases ha with ⟨e, hv, hfrom, hprops, hids⟩ | ⟨hv, hprops, hids⟩
    · refine .inl ⟨e, hv, hfrom, fun q hq => by rw [pe q.2 (hsb.1 q hq)]; exact hprops q hq, ?_⟩
      rw [← hids]; apply List.map_congr_left; intro x hx; exact pe x (hsb.2 x hx)
    · exact .inr ⟨hv, fun q hq => by rw [pe q.2 (hsb.1 q hq)]; exact hprops q hq,
        fun x hx => by rw [pe x (hsb.2 x hx)]; exact hids x hx⟩
  | val e =>
    simp only [Slot.levelsBelow] at hsb
    show _ = ofCell _; rw [pe e hsb]; exact ha
  | path es =>
    simp only [Slot.levelsBelow, List.all_eq_true] at hsb
    show Forall2 _ _ _
    refine (show Forall2 _ _ _ from ha).imp_mem fun x y hy hxy => ⟨hxy.1, ?_⟩
    rw [← hxy.2]; apply List.map_congr_left; intro e he; exact pe e (hsb y hy e he)
  | untracked => trivial

theorem orderRows_nil (rows : List (OutRow α)) : orderRows [] rows = rows := by
  have : (fun x y : OutRow α => cmpKeys (([] : List (Nat × SortDir × NullsOrder)).map fun k => (k.2.1, k.2.2))
      (([] : List (Nat × SortDir × NullsOrder)).map fun k => (x[k.1]?.bind (·.2)))
      (([] : List (Nat × SortDir × NullsOrder)).map fun k => (y[k.1]?.bind (·.2))) == .lt) = fun _ _ => false := by
    funext x y; simp [cmpKeys]
  simp only [orderRows, this, sortBy_never]

/-- A subquery without grouping or ordering returns one row per fragment row. -/
theorem evalSelect_plain (db : Tables α) (T : Stack α) (items : List (Sql.Expr × String)) (F : Frag) :
    evalSelect db T (.mk false items F.froms F.conds none [] 0 none) =
      (fragRows db T [] F).map fun lv => evalItems db (T ++ [lv]) [lv] items := by
  simp [evalSelect, orderRows_nil, window, fragRows, List.map_map, Function.comp_def]

theorem flatMap_ite_filter (l : List β) (p : β → Bool) : l.flatMap (fun x => if p x then [x] else []) = l.filter p := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases h : p x <;> simp [h, ih, List.filter_cons]

theorem sim_applyExists {m : Mapping} {db : Tables α} {lvl base : Nat} {octx : Ctx} {left right : Node}
    {L R : Frag} {corr outs : List String} (kind : ApplyKind) (hk : kind = .semi ∨ kind = .anti)
    (hL : Sim m db lvl base octx left L)
    (hb : (corrCtx L.ctx corr).all (fun p => p.2.levelsBelow (lvl + 1)) = true)
    (hR : Sim m db (lvl + 1) 0 (corrCtx L.ctx corr) right R) :
    Sim m db lvl base octx (.graphApply kind corr outs .null left right)
      ⟨L.froms, L.conds ++ [if kind = .semi then Sql.Expr.exists (.mk false [(.lit (.int 1), "one")] R.froms R.conds none [] 0 none)
        else .not (.exists (.mk false [(.lit (.int 1), "one")] R.froms R.conds none [] 0 none))], L.ctx⟩ := by
  intro S lv0 r hS h0 hag hcl
  obtain ⟨ls, hls, hrelL, hclL⟩ := hL S lv0 r hS h0 hag hcl
  rw [fragRows_addConds, ← flatMap_ite_filter]
  have step : ∀ g lv, (Agrees m db L.ctx g (S ++ [lv]) ∧ Closed L.ctx g) →
      ∃ zs, ((eval (graphOf m db) right (restrict g corr)).bind fun rs => applyRows kind g outs rs) = some zs ∧
        Forall2 (fun g lv => Agrees m db L.ctx g (S ++ [lv]) ∧ Closed L.ctx g) zs
          (if holdsAll db (S ++ [lv]) [if kind = .semi then Sql.Expr.exists (.mk false [(.lit (.int 1), "one")] R.froms R.conds none [] 0 none)
            else .not (.exists (.mk false [(.lit (.int 1), "one")] R.froms R.conds none [] 0 none))] then [lv] else []) := by
    rintro g lv ⟨hg, hgc⟩
    have hag' : Agrees m db (corrCtx L.ctx corr) (restrict g corr) ((S ++ [lv]) ++ [[]]) :=
      (hg.corr corr).push (by simpa [hS] using hb) _
    obtain ⟨rs, hrs, hrelR, _⟩ := hR (S ++ [lv]) [] (restrict g corr) (by simp [hS]) rfl hag' (hgc.corr corr)
    have hE : (evalSelect db (S ++ [lv]) (.mk false [(.lit (.int 1), "one")] R.froms R.conds none [] 0 none)).isEmpty =
        rs.isEmpty := by
      rw [evalSelect_plain db (S ++ [lv]) _ R, hrelR.isEmpty]
      cases fragRows db (S ++ [lv]) [] R <;> rfl
    rcases hk with rfl | rfl
    · refine ⟨_, by simp only [hrs, Option.some_bind, applyRows]; rfl, ?_⟩
      simp only [applyRows, if_true, holdsAll, evalExpr, hE, Bool.and_true, isTrue, truthOf, Option.bind,
        Scalar.truth_ofBool]
      cases rs.isEmpty <;> simp <;> first | exact .nil | exact .cons ⟨hg, hgc⟩ .nil
    · refine ⟨_, by simp only [hrs, Option.some_bind, applyRows]; rfl, ?_⟩
      simp only [applyRows, reduceCtorEq, if_false, holdsAll, evalExpr, hE, Bool.and_true, isTrue, truthOf,
        notCell, boolCell, not3, Option.bind, Scalar.truth_ofBool]
      cases rs.isEmpty <;> simp [Scalar.truth_ofBool] <;> first | exact .nil | exact .cons ⟨hg, hgc⟩ .nil
  obtain ⟨parts, hparts, hrel⟩ := Forall2.mapM_flatten step (Forall2.join hrelL hclL)
  obtain ⟨hrel, hcl⟩ := Forall2.split hrel
  refine ⟨_, ?_, hrel, hcl⟩
  simp only [eval, if_true, hls, Option.bind_eq_bind, Option.some_bind]
  rw [hparts]; rfl

theorem sim_applyScalar {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat} {octx : Ctx}
    {left inner : Node} {L R : Frag} {corr : List String} {value : GraphIR.Expr} {alias : String} {v : Sql.Expr}
    (hL : Sim m db lvl base octx left L)
    (hb : (corrCtx L.ctx corr).all (fun p => p.2.levelsBelow (lvl + 1)) = true)
    (hR : Sim m db (lvl + 1) 0 (corrCtx L.ctx corr) inner R) (hvx : lowerExpr R.ctx value = .ok v) :
    Sim m db lvl base octx (.graphApply .scalar corr [alias] .null left (.graphCollect value false [] alias inner))
      ⟨L.froms, L.conds, (alias, .val (.sub (.mk false [(.agg .collectList v, alias)] R.froms R.conds (some []) [] 0 none)))
        :: L.ctx⟩ := by
  intro S lv0 r hS h0 hag hcl
  obtain ⟨ls, hls, hrelL, hclL⟩ := hL S lv0 r hS h0 hag hcl
  obtain ⟨f, hf, ef⟩ := lowerExpr_ok m db hv R.ctx value v hvx
  have step : ∀ g lv, (Agrees m db L.ctx g (S ++ [lv]) ∧ Closed L.ctx g) →
      ∃ zs, ((eval (graphOf m db) (.graphCollect value false [] alias inner) (restrict g corr)).bind
          fun rs => applyRows .scalar g [alias] rs) = some zs ∧
        Forall2 (fun g lv => Agrees m db ((alias, .val (.sub (.mk false [(.agg .collectList v, alias)] R.froms R.conds
          (some []) [] 0 none))) :: L.ctx) g (S ++ [lv]) ∧ Closed ((alias, .val (.sub (.mk false
          [(.agg .collectList v, alias)] R.froms R.conds (some []) [] 0 none))) :: L.ctx) g) zs [lv] := by
    rintro g lv ⟨hg, hgc⟩
    have hag' : Agrees m db (corrCtx L.ctx corr) (restrict g corr) ((S ++ [lv]) ++ [[]]) :=
      (hg.corr corr).push (by simpa [hS] using hb) _
    obtain ⟨rs, hrs, hrelR, _⟩ := hR (S ++ [lv]) [] (restrict g corr) (by simp [hS]) rfl hag' (hgc.corr corr)
    have hcells : rs.map (cellOf ∘ f) =
        (fragRows db (S ++ [lv]) [] R).map fun lv' => evalExpr db ((S ++ [lv]) ++ [lv']) [] v :=
      Forall2.map_eq (fun g' lv' h => by simp [ef g' _ h, cellOf_ofCell]) hrelR
    refine ⟨_, by simp [eval, hf, hrs, applyRows]; rfl, .cons ⟨?_, ?_⟩ .nil⟩
    rotate_left
    · intro x hx
      rw [ctxSlot_cons] at hx
      split at hx
      · cases hx
      · rename_i hne
        simp only [CypherLean.merge, List.mem_singleton, hne, if_false]; exact hgc x hx
    intro x s hs
    rw [ctxSlot_cons] at hs
    split at hs
    · rename_i hx; subst hx; cases hs
      show CypherLean.merge g _ [x] x = ofCell _
      simp only [CypherLean.merge, List.mem_singleton, if_true, setB, hcells]
      simp [evalExpr, evalSelect, fragRows, evalItems, orderRows_nil, window, List.map_map, Function.comp_def]
    · rename_i hx
      simp only [CypherLean.merge, List.mem_singleton, hx, if_false]
      exact hg x s hs
  obtain ⟨parts, hparts, hrel⟩ := Forall2.mapM_flatten step (Forall2.join hrelL hclL)
  obtain ⟨hrel, hcl⟩ := Forall2.split hrel
  refine ⟨_, ?_, by simpa [fragRows] using hrel, hcl⟩
  rw [eval]
  simp only [if_true, hls, Option.bind_eq_bind, Option.some_bind]
  rw [hparts]; rfl

end CypherLean
