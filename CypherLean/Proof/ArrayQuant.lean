import CypherLean.Proof.Unwind

namespace CypherLean
open Sql GraphIR
variable {α : Type} [Scalar α] [DecidableEq α]

private def elemRow (v : Option α) : Row α := fun c => if c = "value" then v else none

private theorem empty_map (f : β → γ) (xs : List β) : (xs.map f).isEmpty = xs.isEmpty := by cases xs <;> rfl

private theorem witness_eval (db : Tables α) (T : Stack α) (a p : Sql.Expr) (n : Nat)
    (ha : a.levelsBelow T.length) :
    evalExpr db T [] (arrayWitness a p n) =
      some (Scalar.ofBool (!((((evalExpr db T [] a).toList.flatMap Scalar.elements).filter
        fun c => isTrue (evalExpr db (T ++ [[elemRow c]]) [] p)).drop n).isEmpty)) := by
  simp [arrayWitness, evalExpr, evalSelect, evalFroms, evalItem, orderRows_nil, window,
    holdsAll, elemRow, levelsBelow_push db T [[]] a ha, List.filter_map, List.map_map,
    Function.comp_def, ← List.map_drop, empty_map]
  rfl

private theorem isEmpty_filter {β} (xs : List β) (p : β → Bool) :
    !(xs.filter p).isEmpty = xs.any p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h, ih]

private theorem quant_result (db : Tables α) (T : Stack α) (a p : Sql.Expr) (kind : QuantifierKind)
    (ha : a.levelsBelow T.length) :
    evalExpr db T [] (arrayQuantSql kind a p) = boolCell ((evalExpr db T [] a).bind fun v =>
      arrayTruth kind ((Scalar.elements v).map fun c => truthOf (evalExpr db (T ++ [[elemRow c]]) [] p))) := by
  let truth := fun c => truthOf (evalExpr db (T ++ [[elemRow c]]) [] p)
  let f := Sql.Expr.lit (.bool false)
  let t := Sql.Expr.lit (.bool true)
  have hfalse (c : Option α) : isTrue (evalExpr db (T ++ [[elemRow c]]) [] (.not p)) = (truth c == some false) := by
    simp only [evalExpr, notCell, isTrue, truthOf_boolCell, truth]
    cases truthOf (evalExpr db (T ++ [[elemRow c]]) [] p) with
    | none => rfl
    | some b => cases b <;> rfl
  have hnull (c : Option α) : isTrue (evalExpr db (T ++ [[elemRow c]]) []
      (.caseWhen [(p,f),(.not p,f)] t)) = (truth c == none) := by
    simp only [evalExpr, evalArms, notCell, caseCell, isTrue, truthOf_boolCell,
      f, t, Scalar.ofLit_bool, truth]
    cases truthOf (evalExpr db (T ++ [[elemRow c]]) [] p) with
    | none => simp [not3, truthOf, Scalar.truth_ofBool]
    | some b => cases b <;> simp [not3, truthOf, Scalar.truth_ofBool]
  have htrue (c : Option α) : isTrue (evalExpr db (T ++ [[elemRow c]]) [] p) = (truth c == some true) := rfl
  have test (b : Bool) : isTrue (some (Scalar.ofBool (α := α) b)) = b := by
    cases b <;> simp [isTrue, truthOf, Scalar.truth_ofBool]
  have choose (b : Bool) (x y : Option Bool) :
      boolCell (α := α) (if b then x else y) = (if b then boolCell x else boolCell y) := by cases b <;> rfl
  dsimp only [f,t] at hnull
  have unknown (v : Option Bool) :
      isTrue (if v = some true then some (Scalar.ofBool (α := α) false)
        else if v = some false then some (Scalar.ofBool false) else some (Scalar.ofBool true)) =
        (v == none) := by cases v with
      | none => simp [test]
      | some b => cases b <;> simp [test]
  have tailEmpty (f : Option α → Option Bool) (xs : List (Option α)) : (xs.map f).tail = [] ↔ xs.tail = [] := by
    cases xs <;> simp
  have distribute (c : Prop) [Decidable c] (x y : Option Bool) :
      (if c then x else y).map (Scalar.ofBool (α := α)) =
      (if c then x.map Scalar.ofBool else y.map Scalar.ofBool) := by split <;> rfl
  cases kind <;>
    simp only [arrayQuantSql, evalExpr.eq_10, evalArms, evalExpr.eq_8, evalExpr.eq_2,
      caseCell, witness_eval db T a _ _ ha, Scalar.ofLit_bool, Scalar.ofLit_null]
  all_goals
    cases h : evalExpr db T [] a with
    | none => simp [test, boolCell]
    | some v =>
      simp [test, arrayTruth, List.filter_map, ← List.map_drop, empty_map, hfalse, hnull, htrue,
        ← show (fun c => truthOf (evalExpr db (T ++ [[elemRow c]]) [] p)) = truth from rfl,
        List.contains_eq_any_beq, List.any_map, Function.comp_def, choose, boolCell, isEmpty_filter, unknown, distribute]
      all_goals split <;> simp_all [truth, unknown, distribute, tailEmpty]

private theorem ctxSlot_mask (n : Nat) (b : String) :
    ∀ ctx : Ctx, ctxSlot (ctx.map fun p => if p.2.levelsBelow n then p else (p.1, .untracked)) b =
      (ctxSlot ctx b).map fun s => if s.levelsBelow n then s else .untracked
  | [] => rfl
  | hd :: tl => by
    simp only [List.map_cons, ctxSlot, List.find?]
    by_cases hlb : hd.2.levelsBelow n = true <;> by_cases hbe : (hd.1 == b) = true
    · simp [Option.map, hlb, hbe]
    · have hbe' : (hd.1 == b) = false := by cases hc : (hd.1 == b) <;> simp_all
      simp only [hlb, ↓reduceIte, hbe']
      exact ctxSlot_mask n b tl
    · simp [Option.map, hlb, hbe]
    · have hbe' : (hd.1 == b) = false := by cases hc : (hd.1 == b) <;> simp_all
      simp only [hlb, Bool.false_eq_true, ↓reduceIte, hbe']
      exact ctxSlot_mask n b tl

private theorem agrees_mask_below {m : Mapping} {db : Tables α} {n : Nat} {g : BRow α} {T : Stack α}
    {ctx : Ctx} (h : Agrees m db ctx g T) :
    Agrees m db (ctx.map fun p => if p.2.levelsBelow n then p else (p.1, .untracked)) g T := by
  intro b s hs
  rw [ctxSlot_mask] at hs
  cases h0 : ctxSlot ctx b with
  | none => simp [h0] at hs
  | some s0 =>
    rw [h0] at hs
    simp only [Option.map, Option.some.injEq] at hs
    by_cases hlb : s0.levelsBelow n = true
    · rw [if_pos hlb] at hs; subst hs; exact h b s0 h0
    · rw [if_neg hlb] at hs; subst hs; trivial

theorem sim_arrayQuant {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat}
    {octx : Ctx} {input : Node} {F : Frag} {kind : QuantifierKind} {item out : String}
    {e pred : GraphIR.Expr} {a p : Sql.Expr} (hn : ∀ xs, e ≠ .list xs)
    (ih : Sim m db lvl base octx input F) (he : lowerExpr F.ctx e = .ok a)
    (ha : a.levelsBelow (lvl+1))
    (hp : lowerExpr ((item,.val (.col (lvl+1) 0 "value")) ::
      F.ctx.map fun p => if p.2.levelsBelow (lvl+1) then p else (p.1, .untracked)) pred = .ok p) :
    Sim m db lvl base octx (.graphQuantifier kind item e pred out input)
      ⟨F.froms,F.conds,(out,.val (arrayQuantSql kind a p)) :: F.ctx⟩ := by
  intro S lv r hs h0 hag hcl
  obtain ⟨rs,hrs,rel,closed⟩ := ih S lv r hs h0 hag hcl
  obtain ⟨f,hf,ef⟩ := lowerExpr_ok m db hv _ _ _ he
  obtain ⟨g,hg,eg⟩ := lowerExpr_ok m db hv _ _ _ hp
  let value := fun x : BRow α => ofCell (boolCell (α := α) ((cellOf (f x)).bind fun v =>
    arrayTruth kind ((Scalar.elements v).map fun c => truthG (g (setB x item (ofCell c)))) ))
  refine ⟨rs.map (fun x => setB x out (value x)), ?_, ?_, ?_⟩
  · cases e <;> first | exact False.elim (hn _ rfl) | simp [eval, hf, hg, hrs, value]
  · have lift := rel.map (f := fun x => setB x out (value x)) (g := id)
        (R' := fun x lv => Agrees m db ((out, .val (arrayQuantSql kind a p)) :: F.ctx) x (S ++ [lv])) (by
      intro x lv hx
      apply hx.bindVal
      rw [quant_result _ _ _ _ _ (by simpa [hs] using ha)]
      simp only [value, ef x _ hx, cellOf_ofCell]
      congr 3
      funext v
      congr 1
      apply List.map_congr_left
      intro c _
      have hfc : (F.ctx.map fun p => if p.2.levelsBelow (lvl+1) then p else (p.1, .untracked)).all
          (·.2.levelsBelow (lvl+1)) = true := by
        simp only [List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
        intro q _
        split <;> simp_all [Slot.levelsBelow]
      have hxf := agrees_mask_below (n := lvl+1) hx
      have pushed := hxf.push (by simp [hs, hfc]) [[elemRow c]]
      have itemValue : ofCell c = ofCell (evalExpr db ((S ++ [lv]) ++ [[elemRow c]]) [] (.col (lvl+1) 0 "value")) := by
        have width : lvl+1 = (S ++ [lv]).length := by simp [hs]
        rw [evalExpr, width, lookupCol_derived]
        simp [elemRow]
      rw [eg _ _ (pushed.bindVal item _ _ itemValue), truthG_ofCell])
    simpa [fragRows] using lift
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (closed y hy).setB _ _ _

end CypherLean
