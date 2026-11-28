import CypherLean.Proof.Stage

namespace CypherLean
open Sql GraphIR
variable {α : Type} [Scalar α] [DecidableEq α]

theorem singleRow_result (G : PGraph α) : ∀ (n : Node) (r : BRow α) (rs : List (BRow α)),
    n.singleRow = true → eval G n r = some rs → ∃ x, rs = [x] := by
  intro n
  induction n using GraphIR.Node.singleRow.induct with
  | case1 | case2 => intro r rs _ h; simp [eval] at h; subst rs; exact ⟨_,rfl⟩
  | case3 aggs fields input =>
    intro r rs _ h
    simp only [eval, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.some_bind] at h
    cases ha : denoteAggs (α := α) aggs <;> simp [ha] at h
    cases hi : eval G input r <;> simp [hi, aggregateRows, List.mapM_cons] at h
    obtain ⟨y, _, hy⟩ := Option.bind_eq_some.mp h
    exact ⟨y, (Option.some.inj hy).symm⟩
  | case4 mode its ep child ih =>
    intro r rs hs h
    simp only [eval] at h
    split at h <;> try contradiction
    cases hf : its.mapM (fun it => (denote (α := α) it.expr).map (it.alias, ·)) <;>
      simp [hf] at h
    cases hr : eval G child r <;> simp [hr] at h
    obtain ⟨x,rfl⟩ := ih r _ hs hr
    exact ⟨_,h.symm⟩
  | case5 corr outs om left right ih =>
    intro r rs hs h
    simp only [eval] at h
    split at h <;> try contradiction
    cases hl : eval G left r <;> simp [hl] at h
    obtain ⟨x,rfl⟩ := ih r _ hs hl
    cases hr : eval G right (restrict x corr) <;> simp [hr, List.mapM_cons] at h
    rename_i ys
    cases ys with
    | nil => simp [applyRows] at h
    | cons y ys =>
      cases ys <;> simp [applyRows] at h
      exact ⟨_, h.symm⟩
  | case6 n h1 h2 h3 h4 h5 =>
    intro r rs hs _
    simp [GraphIR.Node.singleRow.eq_6 n h1 h2 h3 h4 h5] at hs

theorem sim_scalarRows {m : Mapping} {db : Tables α} {lvl base : Nat} {ctx : Ctx} {left right : Node}
    {L R : Frag} {corr outs : List String} {items : List (Sql.Expr × String)}
    (hl : Sim m db lvl base ctx left L) (hsc : L.scoped lvl (base + width L.froms))
    (one : right.singleRow) (hb : (corrCtx L.ctx corr).all (·.2.levelsBelow (lvl + 1)))
    (hr : Sim m db (lvl+1) 0 (corrCtx L.ctx corr) right R)
    (hi : outs.mapM (returnItem R.ctx) = .ok items) :
    Sim m db lvl base ctx (.graphApply .scalar corr outs .null left right) (scalarFrag lvl base outs L R items) := by
  intro S lv0 r hS h0 ha hc
  obtain ⟨ls,hls,rel,closed⟩ := hl S lv0 r hS h0 ha hc
  let q := Sql.Select.mk false items R.froms R.conds none [] 0 none
  let slots := stageCtx lvl outs (base + width L.froms)
  have step : ∀ g lv, ((Agrees m db L.ctx g (S ++ [lv]) ∧ Closed L.ctx g) ∧ lv ∈ fragRows db S lv0 L) →
      ∃ zs, ((eval (graphOf m db) right (restrict g corr)).bind fun rs => applyRows .scalar g outs rs) = some zs ∧
        Forall2 (fun g lv => Agrees m db (mergeCtx L.ctx slots outs) g (S ++ [lv]) ∧
          Closed (mergeCtx L.ctx slots outs) g) zs (evalFroms db S [.item (.lateral q)] [lv]) := by
    rintro g lv ⟨⟨hag,hcl⟩,hmem⟩
    have len : lv.length = base + width L.froms := by
      obtain ⟨e,rfl,he⟩ := fragRows_prefix hmem
      simp [h0,he]
    obtain ⟨rs,hrs,rr,_⟩ := hr (S ++ [lv]) [] (restrict g corr) (by simp [hS]) rfl
      ((hag.corr corr).push (by simpa [hS] using hb) _) (hcl.corr corr)
    obtain ⟨x,rfl⟩ := singleRow_result _ right _ rs one hrs
    have inv {xs : List (Level α)} {P : BRow α → Level α → Prop}
        (rel : Forall2 P [x] xs) : ∃ lvR, xs = [lvR] ∧ P x lvR := by
      cases rel with
      | cons hx tail => cases tail; exact ⟨_, rfl, hx⟩
    obtain ⟨lvR, hrows, hx⟩ := inv rr
    let o := evalItems db ((S ++ [lv]) ++ [lvR]) [lvR] items
    have shape := returnItems_ok R.ctx outs items hi x _ [lvR] hx
    have result : evalSelect db (S ++ [lv]) q = [o] := by
      rw [evalSelect_plain db _ _ R]
      rw [hrows]; rfl
    refine ⟨[merge g x outs], by simp [hrs, applyRows], ?_⟩
    simp [evalFroms, evalItem, result]
    apply Forall2.cons _ Forall2.nil
    have xag : Agrees m db slots x (S ++ [lv ++ [lookupCell o]]) := by
      simpa only [slots, ← hS, ← len] using stage_agrees (m := m) (db := db) S lv outs x o shape
    have ag := Agrees.merge (Agrees.grow S lv [lookupCell o] _ (Nat.le_of_eq len.symm)
      (hS ▸ (Frag.scoped_parts hsc).2) hag) xag outs
    refine ⟨ag, ?_⟩
    intro b hnone
    rw [mergeCtx, ctxSlot_append, ctxSlot_filter slots (fun x => decide (x ∈ outs)),
      ctxSlot_filter L.ctx (fun x => decide (x ∉ outs))] at hnone
    by_cases hbin : b ∈ outs
    · exfalso
      apply lookupBy_some_of_mem (l := slots) (x := b)
      · simpa [slots, stageCtx, Function.comp_def] using hbin
      · simpa [hbin, ctxSlot_eq_lookupBy] using hnone
    · simpa [merge, hbin] using hcl b (by simpa [hbin] using hnone)
  obtain ⟨parts,hparts,rel2⟩ := Forall2.mapM_flatten step
    ((Forall2.join rel closed).imp_mem fun x y hy h => (⟨h,hy⟩ : _ ∧ _))
  obtain ⟨rag,rcl⟩ := Forall2.split rel2
  refine ⟨parts.flatten, by simp [eval, hls, hparts], ?_, rcl⟩
  have hf := fragRows_append db S lv0 L [.item (.lateral q)] [] (by rw [hS,h0]; exact (Frag.scoped_parts hsc).1)
  simp only [List.append_nil, holdsAll, List.filter_eq_self.mpr (fun _ _ => rfl)] at hf
  change Forall2 _ _ (fragRows db S lv0 ⟨L.froms ++ [.item (.lateral q)], L.conds, _⟩)
  unfold fragRows
  rw [hf]
  exact rag

end CypherLean
