import CypherLean.Proof.Ops
import CypherLean.Proof.Kleene

/-!
# OPTIONAL MATCH and LEFT JOIN
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

theorem isTrue_boolCell (b : Option Bool) : isTrue (boolCell (α := α) b) = (b == some true) := by
  cases b <;> simp [isTrue, boolCell, truthOf, Scalar.truth_ofBool]

theorem and3_eq_true (a b : Option Bool) : (and3 a b == some true) = ((a == some true) && (b == some true)) := by
  rw [← Kleene.isTrue_ofOption (and3 a b), Kleene.ofOption_and,
    Kleene.isTrue_and, Kleene.isTrue_ofOption, Kleene.isTrue_ofOption]

theorem isTrue_andCell (a b : Option α) : isTrue (andCell a b) = (isTrue a && isTrue b) := by
  have := isTrue_boolCell (α := α) (and3 (truthOf a) (truthOf b))
  rw [andCell, this, and3_eq_true]; rfl

theorem holdsAll_conjE (db : Tables α) (T : Stack α) :
    ∀ cs : List Sql.Expr, holdsAll db T cs = isTrue (evalExpr db T [] (conjE cs))
  | [] => by simp [holdsAll, conjE, evalExpr, Scalar.ofLit_bool, isTrue, truthOf, Scalar.truth_ofBool]
  | [e] => by simp [holdsAll, conjE]
  | e :: e' :: es => by
    rw [holdsAll, holdsAll_conjE db T (e' :: es)]
    simp only [conjE, evalExpr, isTrue_andCell]

theorem asItems_ok : ∀ {fs : List From} {is : List Item}, asItems fs = .ok is → fs = is.map .item
  | [], is, h => by simp [asItems, pure_ok] at h; subst h; rfl
  | .item i :: rest, is, h => by
    simp only [asItems, bind_ok, pure_ok] at h
    obtain ⟨is', h1, rfl⟩ := h
    simp [asItems_ok h1]
  | .leftJoin _ _ :: _, is, h => by simp [asItems] at h

theorem evalFroms_items (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)), evalFroms db S (is.map .item) acc = crossItems db S is acc
  | [], _ => rfl
  | _ :: rest, acc => by simp only [List.map_cons, evalFroms, crossItems]; exact evalFroms_items db S rest _

/-- Positions `w` and up of level `k` hold all-NULL rows. -/
def NullFrom (k w : Nat) (T : Stack α) : Prop :=
  ∀ lv, T[k]? = some lv → ∀ p row, w ≤ p → lv[p]? = some row → ∀ c, row c = none

mutual
theorem strict_none (db : Tables α) (k w : Nat) (T : Stack α) (hn : NullFrom k w T) :
    ∀ e : Sql.Expr, e.strict k w = true → evalExpr db T [] e = none
  | .col l p c, h => by
    simp only [Sql.Expr.strict, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hp⟩ := h
    simp only [evalExpr, lookupCol]
    split
    · rename_i lv hlv
      split
      · rename_i row hrow; exact hn lv hlv p row hp hrow c
      · rfl
    · rfl
  | .cmp op a b, h => by
    simp only [Sql.Expr.strict, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with h | h
    · rw [strict_none db k w T hn a h]; rfl
    · rw [strict_none db k w T hn b h]; cases evalExpr db T [] a <;> rfl
  | .arith op a b, h => by
    simp only [Sql.Expr.strict, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with h | h
    · rw [strict_none db k w T hn a h]; rfl
    · rw [strict_none db k w T hn b h]; cases evalExpr db T [] a <;> rfl
  | .abs a, h => by
    simp only [Sql.Expr.strict] at h; simp only [evalExpr, strict_none db k w T hn a h]; rfl
  | .size a, h => by
    simp only [Sql.Expr.strict] at h; simp only [evalExpr, strict_none db k w T hn a h]; rfl
  | .strPred op a b, h => by
    simp only [Sql.Expr.strict, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with h | h
    · rw [strict_none db k w T hn a h]; rfl
    · rw [strict_none db k w T hn b h]; cases evalExpr db T [] a <;> rfl
  | .caseWhen [(c, v)] (.lit .null), h => by
    simp only [Sql.Expr.strict] at h
    simp only [evalExpr, evalArms, caseCell, nullFalse_false db k w T hn c h, Bool.false_eq_true, if_false,
      Scalar.ofLit_null]
  | .lit _, h | .and _ _, h | .or _ _, h | .not _, h | .isNull _, h | .isNotNull _, h | .countStar, h
  | .agg _ _, h | .exists _, h | .sub _, h | .fn _ _, h => by simp [Sql.Expr.strict] at h
  | .caseWhen [] _, h | .caseWhen (_ :: _ :: _) _, h => by simp [Sql.Expr.strict] at h
  | .caseWhen [_] (.col ..), h | .caseWhen [_] (.cmp ..), h | .caseWhen [_] (.arith ..), h
  | .caseWhen [_] (.and ..), h | .caseWhen [_] (.or ..), h | .caseWhen [_] (.not ..), h
  | .caseWhen [_] (.isNull ..), h | .caseWhen [_] (.isNotNull ..), h | .caseWhen [_] (.caseWhen ..), h
  | .caseWhen [_] (.size ..), h | .caseWhen [_] (.abs ..), h | .caseWhen [_] (.strPred ..), h
  | .caseWhen [_] (.fn ..), h | .caseWhen [_] .countStar, h
  | .caseWhen [_] (.agg ..), h | .caseWhen [_] (.exists ..), h | .caseWhen [_] (.sub ..), h => by
    simp [Sql.Expr.strict] at h
  | .caseWhen [_] (.lit (.bool _)), h | .caseWhen [_] (.lit (.int _)), h | .caseWhen [_] (.lit (.float _)), h
  | .caseWhen [_] (.lit (.string _)), h => by simp [Sql.Expr.strict] at h

theorem nullFalse_false (db : Tables α) (k w : Nat) (T : Stack α) (hn : NullFrom k w T) :
    ∀ e : Sql.Expr, Sql.Expr.nullFalse k w e = true → isTrue (evalExpr db T [] e) = false
  | .isNotNull a, h => by
    simp only [Sql.Expr.nullFalse] at h
    simp [evalExpr, strict_none db k w T hn a h, isTrue, truthOf, Scalar.truth_ofBool]
  | .and a b, h => by
    simp only [Sql.Expr.nullFalse, Bool.or_eq_true] at h
    simp only [evalExpr, isTrue_andCell]
    rcases h with h | h
    · rw [nullFalse_false db k w T hn a h]; rfl
    · rw [nullFalse_false db k w T hn b h]; simp
  | .cmp op a b, h => by
    simp only [Sql.Expr.nullFalse, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with h | h
    · rw [strict_none db k w T hn a h]; rfl
    · rw [strict_none db k w T hn b h]; cases evalExpr db T [] a <;> rfl
  | .strPred op a b, h => by
    simp only [Sql.Expr.nullFalse, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with h | h
    · rw [strict_none db k w T hn a h]; rfl
    · rw [strict_none db k w T hn b h]; cases evalExpr db T [] a <;> rfl
  | .col .., h | .lit _, h | .arith .., h | .or .., h | .not _, h | .isNull _, h | .caseWhen .., h
  | .size _, h | .abs _, h | .fn _ _, h | .countStar, h | .agg .., h | .exists _, h | .sub _, h => by
    simp [Sql.Expr.nullFalse] at h
end

theorem ctxSlot_untrack (ctx : Ctx) (x : String) :
    ctxSlot (untrackPaths ctx) x = (ctxSlot ctx x).map fun s => match s with
      | .path _ => .untracked
      | s => s := by
  induction ctx with
  | nil => simp [ctxSlot, untrackPaths]
  | cons q rest ih =>
    obtain ⟨b, sl⟩ := q
    have : untrackPaths ((b, sl) :: rest) = (b, match sl with | .path _ => .untracked | s => s) :: untrackPaths rest := by
      cases sl <;> rfl
    rw [this, ctxSlot_cons, ctxSlot_cons]
    split
    · simp
    · exact ih

theorem Agrees.untrack {m : Mapping} {db : Tables α} {ctx : Ctx} {g : BRow α} {T : Stack α}
    (h : Agrees m db ctx g T) : Agrees m db (untrackPaths ctx) g T := by
  intro x s hs
  rw [ctxSlot_untrack] at hs
  cases hc : ctxSlot ctx x with
  | none => simp [hc] at hs
  | some s0 =>
    simp only [hc, Option.map_some', Option.some.injEq] at hs
    have := h x s0 hc
    cases s0 <;> (try subst hs) <;> first | exact this | trivial

theorem NullFrom.pad (S : Stack α) (lv : Level α) (is : List Item) :
    NullFrom S.length lv.length (S ++ [lv ++ is.map fun _ => nullRow]) := by
  intro x hx p row hp hrow c
  simp at hx; subst hx
  rw [List.getElem?_append_right hp] at hrow
  simp only [List.getElem?_map] at hrow
  cases h : is[p - lv.length]? <;> simp [h] at hrow
  subst hrow; rfl

theorem SlotAgrees.null_of_strict {m : Mapping} {db : Tables α} {k w : Nat} {T : Stack α} (hn : NullFrom k w T)
    (s : Slot) (hs : s.strict k w = true) : SlotAgrees m db T .null s := by
  cases s with
  | node l p nm pre =>
    refine .inr ⟨rfl, fun c _ => ?_⟩
    have := strict_none db k w T hn (.col l p (pre ++ c)) (by simpa [Sql.Expr.strict, Slot.strict] using hs)
    simpa [evalExpr] using this
  | rel r props id =>
    simp only [Slot.strict, Bool.and_eq_true, List.all_eq_true] at hs
    exact .inr ⟨rfl, fun q hq => strict_none db k w T hn _ (hs.1.1 q hq),
      fun x hx => strict_none db k w T hn _ (hs.1.2 x hx)⟩
  | val e =>
    show GVal.null = ofCell _
    rw [strict_none db k w T hn e (by simpa [Slot.strict] using hs)]; rfl
  | path es => simp [Slot.strict] at hs
  | untracked => trivial

theorem fragRows_leftJoin (db : Tables α) (S : Stack α) (lv0 : Level α) (L : Frag) (lj : From) (ctx : Ctx)
    (hs : exprsScoped S.length (lv0.length + width L.froms) S.length L.conds = true) :
    fragRows db S lv0 ⟨L.froms ++ [lj], L.conds, ctx⟩ =
      (fragRows db S lv0 L).flatMap fun lv => evalFroms db S [lj] [lv] := by
  have := fragRows_append db S lv0 L [lj] [] hs
  simp only [List.append_nil] at this
  simp only [fragRows] at this ⊢
  rw [this]
  apply flatMap_congr'
  intro lv _
  exact List.filter_eq_self.mpr fun _ _ => by simp [holdsAll]

theorem Closed.untrack {ctx : Ctx} {g : BRow α} (h : Closed ctx g) : Closed (untrackPaths ctx) g := by
  intro b hb
  apply h b
  have : ∀ c : Ctx, ctxSlot (untrackPaths c) b = none → ctxSlot c b = none := by
    intro c
    induction c with
    | nil => intro; rfl
    | cons q rest ih =>
      obtain ⟨x, sl⟩ := q
      have hu : untrackPaths ((x, sl) :: rest) = (x, match sl with
          | .path _ => Slot.untracked
          | s => s) :: untrackPaths rest := by
        simp only [untrackPaths, List.map_cons]; cases sl <;> rfl
      rw [hu, ctxSlot_cons, ctxSlot_cons]
      split
      · intro h; cases h
      · exact ih
  exact this ctx hb

theorem sim_applyOptional {m : Mapping} {db : Tables α} {lvl base : Nat} {octx : Ctx} {left right : Node}
    {L R : Frag} {corr outs : List String} {items : List Item} (hL : Sim m db lvl base octx left L)
    (hsc : L.scoped lvl (base + width L.froms) = true)
    (hR : Sim m db lvl (base + width L.froms) (corrCtx L.ctx corr) right R)
    (hitems : asItems R.froms = .ok items)
    (hstrict : ((untrackPaths R.ctx).filter fun p => p.1 ∈ outs).all
      (fun p => p.2.strict lvl (base + width L.froms)) = true) :
    Sim m db lvl base octx (.graphApply .optional corr outs .null left right)
      ⟨L.froms ++ [.leftJoin items (conjE R.conds)], L.conds, mergeCtx L.ctx (untrackPaths R.ctx) outs⟩ := by
  intro S lv0 r hS h0 hag hcl
  obtain ⟨ls, hls, hrelL, hclL⟩ := hL S lv0 r hS h0 hag hcl
  obtain ⟨hsc1, hsc2⟩ := Frag.scoped_parts hsc
  rw [fragRows_leftJoin db S lv0 L _ _ (by rw [hS, h0]; exact hsc1)]
  have hRf := asItems_ok hitems
  have step : ∀ g lv, ((Agrees m db L.ctx g (S ++ [lv]) ∧ Closed L.ctx g) ∧ lv ∈ fragRows db S lv0 L) →
      ∃ zs, ((eval (graphOf m db) right (restrict g corr)).bind fun rs => applyRows .optional g outs rs) = some zs ∧
        Forall2 (fun g lv => Agrees m db (mergeCtx L.ctx (untrackPaths R.ctx) outs) g (S ++ [lv]) ∧
          Closed (mergeCtx L.ctx (untrackPaths R.ctx) outs) g) zs
          (evalFroms db S [.leftJoin items (conjE R.conds)] [lv]) := by
    rintro g lv ⟨⟨hg, hgc⟩, hlv⟩
    obtain ⟨e, rfl, he⟩ := fragRows_prefix hlv
    obtain ⟨rs, hrs, hrelR, hclR⟩ := hR S (lv0 ++ e) (restrict g corr) hS (by simp [h0, he]) (hg.corr corr)
      (hgc.corr corr)
    have hms : ((crossItems db S items [lv0 ++ e]).filter fun lv' =>
        isTrue (evalExpr db (S ++ [lv']) [] (conjE R.conds))) = fragRows db S (lv0 ++ e) R := by
      simp only [fragRows, hRf, evalFroms_items, holdsAll_conjE]
    have hgrow : ∀ ext : Level α, Agrees m db L.ctx g (S ++ [lv0 ++ e ++ ext]) := fun ext =>
      Agrees.grow S (lv0 ++ e) ext (base + width L.froms) (by simp [h0, he]) (by rw [hS]; exact hsc2) hg
    refine ⟨_, by simp [hrs]; rfl, ?_⟩
    simp only [evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil, hms]
    simp only [applyRows, hrelR.isEmpty]
    split
    · -- no match: one padded row
      refine .cons ⟨?_, Closed.merge hgc (closed_empty _)⟩ .nil
      intro x s hs
      simp only [mergeCtx] at hs
      rw [ctxSlot_append, ctxSlot_filter (untrackPaths R.ctx) (fun x => decide (x ∈ outs)),
        ctxSlot_filter L.ctx (fun x => decide (x ∉ outs))] at hs
      by_cases hx : x ∈ outs
      · simp only [hx, decide_true, if_true, not_true_eq_false, decide_false, Bool.false_eq_true, if_false,
          Option.or_none] at hs
        simp only [CypherLean.merge, hx, if_true, emptyRow]
        have hmem : (x, s) ∈ (untrackPaths R.ctx).filter fun p => p.1 ∈ outs :=
          List.mem_filter.mpr ⟨ctxSlot_mem hs, by simpa using hx⟩
        have hk := List.all_eq_true.mp hstrict _ hmem
        apply SlotAgrees.null_of_strict (k := lvl) (w := base + width L.froms) _ s hk
        have := NullFrom.pad S (lv0 ++ e) items
        rw [hS] at this; simpa [h0, he] using this
      · simp only [hx, decide_false, Bool.false_eq_true, if_false, not_false_eq_true, decide_true, if_true,
          Option.none_or] at hs
        simp only [CypherLean.merge, hx, if_false]
        exact hgrow _ x s hs
    · have hrelR' := (Forall2.join hrelR hclR).imp_mem fun x y hy hxy => (⟨hxy, hy⟩ : _ ∧ _)
      have := hrelR'.map (f := fun x => CypherLean.merge g x outs) (g := id)
        (R' := fun g lv => Agrees m db (mergeCtx L.ctx (untrackPaths R.ctx) outs) g (S ++ [lv]) ∧
          Closed (mergeCtx L.ctx (untrackPaths R.ctx) outs) g)
        (fun g' lv' ⟨⟨hg', hgc'⟩, hlv'⟩ => by
          obtain ⟨e', rfl, _⟩ := fragRows_prefix hlv'
          exact ⟨Agrees.merge (hgrow e') hg'.untrack outs, Closed.merge hgc hgc'.untrack⟩)
      simpa using this
  have hrel' := (Forall2.join hrelL hclL).imp_mem fun x y hy hxy => (⟨hxy, hy⟩ : _ ∧ _)
  obtain ⟨parts, hparts, hrel⟩ := Forall2.mapM_flatten step hrel'
  obtain ⟨hrel, hcl⟩ := Forall2.split hrel
  refine ⟨_, ?_, hrel, hcl⟩
  simp only [eval, if_true, hls, Option.bind_eq_bind, Option.some_bind]
  rw [hparts]; rfl

end CypherLean
