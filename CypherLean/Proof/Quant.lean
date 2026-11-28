import CypherLean.Proof.Exists

/-!
# List quantifiers
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

theorem truthOf_boolCell (b : Option Bool) : truthOf (boolCell (α := α) b) = b := by
  cases b <;> simp [truthOf, boolCell, Scalar.truth_ofBool]

theorem eval_andAll (db : Tables α) (T : Stack α) :
    ∀ ps : List Sql.Expr, evalExpr db T [] (andAll ps) =
      boolCell ((ps.map fun p => truthOf (evalExpr db T [] p)).foldr and3 (some true))
  | [] => by simp [andAll, evalExpr, Scalar.ofLit_bool, boolCell]
  | p :: ps => by
    have := eval_andAll db T ps
    simp only [andAll, List.foldr_cons] at this ⊢
    simp only [evalExpr, andCell, this, truthOf_boolCell, List.map_cons, List.foldr_cons]

theorem eval_orAll (db : Tables α) (T : Stack α) :
    ∀ ps : List Sql.Expr, evalExpr db T [] (orAll ps) =
      boolCell ((ps.map fun p => truthOf (evalExpr db T [] p)).foldr or3 (some false))
  | [] => by simp [orAll, evalExpr, Scalar.ofLit_bool, boolCell]
  | p :: ps => by
    have := eval_orAll db T ps
    simp only [orAll, List.foldr_cons] at this ⊢
    simp only [evalExpr, orCell, this, truthOf_boolCell, List.map_cons, List.foldr_cons]

theorem Agrees.bindVal {m : Mapping} {db : Tables α} {ctx : Ctx} {g : BRow α} {T : Stack α}
    (h : Agrees m db ctx g T) (b : String) (e : Sql.Expr) (v : GVal α) (hv : v = ofCell (evalExpr db T [] e)) :
    Agrees m db ((b, .val e) :: ctx) (setB g b v) T := by
  intro x s hs
  rw [ctxSlot_cons] at hs
  split at hs
  · rename_i hx; subst hx; cases hs; simp only [setB, if_true]; exact hv
  · rename_i hx; simp only [setB, hx, if_false]; exact h x s hs

/-- Each element's predicate, lowered with the item bound to that element. -/
theorem preds_ok {m : Mapping} {db : Tables α} (hv : ValidDb m db) (ctx : Ctx) (item : String) (pred : GraphIR.Expr)
    (p : Den α) (hp : denote pred = some p) :
    ∀ (fs : List (Den α)) (vs : List Sql.Expr), Forall2 (fun f y => ExprOk m db ctx f y) fs vs →
      ∀ ps, vs.mapM (fun v => lowerExpr ((item, .val v) :: ctx) pred) = .ok ps →
        ∀ g T, Agrees m db ctx g T →
          fs.map (fun f => truthG (p (setB g item (f g)))) = ps.map fun q => truthOf (evalExpr db T [] q)
  | [], [], .nil, ps, h, _, _, _ => by simp [pure_ok] at h; subst h; rfl
  | f :: fs, v :: vs, .cons hf hrest, ps, h, g, T, hag => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨q, hq, qs, hqs, rfl⟩ := h
    obtain ⟨p', hp', ep⟩ := lowerExpr_ok m db hv _ pred q hq
    rw [hp] at hp'; cases hp'
    have hag' := hag.bindVal item v (f g) (hf g T hag)
    simp only [List.map_cons, ep _ T hag', truthG_ofCell, preds_ok hv ctx item pred p hp fs vs hrest qs hqs g T hag]

theorem Forall2.mapM_some {R : β → γ → Prop} {R' : δ → γ → Prop} {f : β → Option δ}
    (hf : ∀ x y, R x y → ∃ z, f x = some z ∧ R' z y) :
    ∀ {xs ys}, Forall2 R xs ys → ∃ zs, xs.mapM f = some zs ∧ Forall2 R' zs ys
  | _, _, .nil => ⟨[], rfl, .nil⟩
  | _, _, .cons h hs => by
    obtain ⟨z, hz, hzr⟩ := hf _ _ h
    obtain ⟨zs, hzs, hrel⟩ := Forall2.mapM_some hf hs
    exact ⟨z :: zs, by simp [List.mapM_cons, hz, hzs], .cons hzr hrel⟩

theorem eval_singleSql (db : Tables α) (T : Stack α) (ps : List Sql.Expr) :
    evalExpr db T [] (singleSql ps) =
      boolCell (singleTruth (ps.map fun p => truthOf (evalExpr db T [] p))) := by
  induction ps with
  | nil => simp [singleSql, singleTruth, evalExpr, boolCell, Scalar.ofLit_bool]
  | cons p ps ih =>
    simp only [singleSql, evalExpr, List.map_cons, singleTruth, ih, eval_orAll,
      orCell, andCell, notCell, truthOf_boolCell]

theorem quant_eval (db : Tables α) (T : Stack α) (kind : QuantifierKind) (ps : List Sql.Expr) (e : Sql.Expr)
    (h : quantSql kind ps = .ok e) :
    ∃ res : Option Bool, quantify kind (ps.map fun q => truthOf (evalExpr db T [] q)) = some res ∧
      boolCell (α := α) res = evalExpr db T [] e := by
  cases kind with
  | all => simp [quantSql, pure_ok] at h; subst h; exact ⟨_, rfl, (eval_andAll db T ps).symm⟩
  | any => simp [quantSql, pure_ok] at h; subst h; exact ⟨_, rfl, (eval_orAll db T ps).symm⟩
  | none =>
    simp [quantSql, pure_ok] at h; subst h
    refine ⟨_, rfl, ?_⟩
    simp only [evalExpr, notCell, eval_orAll, truthOf_boolCell]
  | single => simp [quantSql, pure_ok] at h; subst h; exact ⟨_, rfl, (eval_singleSql db T ps).symm⟩

theorem sim_quantifier {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat} {octx : Ctx} {input : Node}
    {F : Frag} {kind : QuantifierKind} {item output : String} {xs : List GraphIR.Expr} {pred : GraphIR.Expr}
    {vs ps : List Sql.Expr} {e q0 : Sql.Expr} (ih : Sim m db lvl base octx input F)
    (hq0 : lowerExpr ((item, .val (.lit .null)) :: F.ctx) pred = .ok q0)
    (hvs : lowerAll F.ctx xs = .ok vs) (hps : vs.mapM (fun v => lowerExpr ((item, .val v) :: F.ctx) pred) = .ok ps)
    (he : quantSql kind ps = .ok e) :
    Sim m db lvl base octx (.graphQuantifier kind item (.list xs) pred output input)
      ⟨F.froms, F.conds, (output, .val e) :: F.ctx⟩ := by
  intro S lv0 r hS h0 hag hcl
  obtain ⟨rs, hrs, hrel, hclR⟩ := ih S lv0 r hS h0 hag hcl
  obtain ⟨fs, hfs, hrelf⟩ := lowerAll_ok m db hv F.ctx xs vs hvs
  have hpred : ∃ p, denote (α := α) pred = some p := by
    obtain ⟨p, hp, _⟩ := lowerExpr_ok m db hv _ pred q0 hq0
    exact ⟨p, hp⟩
  obtain ⟨p, hp⟩ := hpred
  have step : ∀ x lv, (Agrees m db F.ctx x (S ++ [lv]) ∧ Closed F.ctx x) →
      ∃ z, (do let res ← quantify kind (fs.map fun f => truthG (p (setB x item (f x))))
               pure (setB x output (ofCell (boolCell res)))) = some z ∧
        (Agrees m db ((output, .val e) :: F.ctx) z (S ++ [lv]) ∧ Closed ((output, .val e) :: F.ctx) z) := by
    rintro x lv ⟨hx, hxc⟩
    rw [preds_ok hv F.ctx item pred p hp fs vs hrelf ps hps x _ hx]
    obtain ⟨res, hres, hval⟩ := quant_eval db (S ++ [lv]) kind ps e he
    refine ⟨_, by rw [hres]; rfl, hx.bindVal output e _ (by rw [hval]), hxc.setB _ _ _⟩
  obtain ⟨zs, hzs, hrelz⟩ := Forall2.mapM_some step (Forall2.join hrel hclR)
  obtain ⟨hrelz, hclz⟩ := Forall2.split hrelz
  refine ⟨zs, ?_, by simpa [fragRows] using hrelz, hclz⟩
  simp only [eval, hfs, hp, hrs, Option.bind_eq_bind, Option.some_bind]
  exact hzs

end CypherLean
