import CypherLean.Lower

/-!
# Expression lowering is correct

`Agrees ctx r env` says that, for every binding the lowering context places
in a relation alias, the graph row binds a node whose properties are read
from that relation's row, or binds NULL while the relation's columns are all
NULL (an unmatched LEFT JOIN). Under that correspondence a lowered
expression evaluates in SQL exactly as the original evaluates on the graph.
-/

namespace CypherLean

open GraphIR

variable {α : Type} [Scalar α] [DecidableEq α]

def Agrees (ctx : Ctx) (r : BRow α) (env : Sql.Env α) : Prop :=
  ∀ b a nm, ctxLookup ctx b = .ok (a, nm) →
    (∃ row, r b = .node (nodeOf nm row) ∧ env a = row) ∨ (r b = .null ∧ env a = fun _ => none)

theorem find?_of_filter {l : List β} {p : β → Bool} {x : β} (h : l.filter p = [x]) :
    l.find? p = some x := by
  rw [← List.head?_filter, h]; rfl

omit [Scalar α] [DecidableEq α] in
theorem prop_nodeOf (nm : NodeMapping) (row : Row α) (name : String) (p : String × String) (d : String)
    (h : findUnique nm.properties (·.1 == name) d = .ok p) : (nodeOf nm row).prop name = row p.2 := by
  have hf : nm.properties.find? (·.1 == name) = some p := find?_of_filter (findUnique_filter h)
  simp [GNode.prop, nodeOf, List.find?_map, Function.comp_def, hf]

omit [DecidableEq α] in
theorem lowerCell_correct {ctx : Ctx} {x : GraphIR.Expr} {y : Sql.Expr} (h : lowerCell ctx x = .ok y) :
    ∃ f, denoteCell (α := α) x = some f ∧ ∀ r env, Agrees ctx r env → Sql.evalCell env y = f r := by
  match x, h with
  | .lit l, h =>
    simp only [lowerCell, Except.ok.injEq] at h; subst h
    exact ⟨_, rfl, fun _ _ _ => rfl⟩
  | .property b name .nullOnMissing, h =>
    simp only [lowerCell, bind_ok, pure_ok] at h
    obtain ⟨⟨a, nm⟩, hl, p, hp, rfl⟩ := h
    refine ⟨_, rfl, fun r env hag => ?_⟩
    rcases hag b a nm hl with ⟨row, hr, he⟩ | ⟨hr, he⟩
    · simp only [Sql.evalCell, hr, he, prop_nodeOf nm row name p _ hp]
    · simp only [Sql.evalCell, hr, he]

theorem lowerPred_correct : ∀ {ctx : Ctx} {x : GraphIR.Expr} {y : Sql.Expr}, lowerPred ctx x = .ok y →
    ∃ f, denotePred (α := α) x = some f ∧ ∀ r env, Agrees ctx r env → Sql.evalPred env y = f r
  | ctx, .call name [a, b], y, h => by
    simp only [lowerPred] at h
    by_cases he : name = "cypher_eq"
    · rw [if_pos he] at h
      simp only [bind_ok, pure_ok] at h
      obtain ⟨x1, h1, x2, h2, rfl⟩ := h
      obtain ⟨f1, hf1, e1⟩ := lowerCell_correct (α := α) h1
      obtain ⟨f2, hf2, e2⟩ := lowerCell_correct (α := α) h2
      refine ⟨fun r => eq3 (f1 r) (f2 r), ?_, fun r env hag => ?_⟩
      · simp only [denotePred, if_pos he, hf1, hf2]; rfl
      · simp [Sql.evalPred, e1 r env hag, e2 r env hag]
    rw [if_neg he] at h
    by_cases hn : name = "cypher_neq"
    · rw [if_pos hn] at h
      simp only [bind_ok, pure_ok] at h
      obtain ⟨x1, h1, x2, h2, rfl⟩ := h
      obtain ⟨f1, hf1, e1⟩ := lowerCell_correct (α := α) h1
      obtain ⟨f2, hf2, e2⟩ := lowerCell_correct (α := α) h2
      refine ⟨fun r => not3 (eq3 (f1 r) (f2 r)), ?_, fun r env hag => ?_⟩
      · simp only [denotePred, if_neg he, if_pos hn, hf1, hf2]; rfl
      · simp [Sql.evalPred, e1 r env hag, e2 r env hag]
    · rw [if_neg hn] at h; cases h
  | ctx, .binary .and a b, y, h => by
    simp only [lowerPred, bind_ok, pure_ok] at h
    obtain ⟨x1, h1, x2, h2, rfl⟩ := h
    obtain ⟨f1, hf1, e1⟩ := lowerPred_correct h1
    obtain ⟨f2, hf2, e2⟩ := lowerPred_correct h2
    exact ⟨_, by simp [denotePred, hf1, hf2]; rfl,
      fun r env hag => by simp [Sql.evalPred, e1 r env hag, e2 r env hag]⟩
  | ctx, .binary .or a b, y, h => by
    simp only [lowerPred, bind_ok, pure_ok] at h
    obtain ⟨x1, h1, x2, h2, rfl⟩ := h
    obtain ⟨f1, hf1, e1⟩ := lowerPred_correct h1
    obtain ⟨f2, hf2, e2⟩ := lowerPred_correct h2
    exact ⟨_, by simp [denotePred, hf1, hf2]; rfl,
      fun r env hag => by simp [Sql.evalPred, e1 r env hag, e2 r env hag]⟩
  | ctx, .not a, y, h => by
    simp only [lowerPred, bind_ok, pure_ok] at h
    obtain ⟨x1, h1, rfl⟩ := h
    obtain ⟨f1, hf1, e1⟩ := lowerPred_correct h1
    exact ⟨_, by simp [denotePred, hf1]; rfl, fun r env hag => by simp [Sql.evalPred, e1 r env hag]⟩
  | ctx, .isNull a, y, h => by
    simp only [lowerPred, bind_ok, pure_ok] at h
    obtain ⟨x1, h1, rfl⟩ := h
    obtain ⟨f1, hf1, e1⟩ := lowerCell_correct (α := α) h1
    exact ⟨_, by simp [denotePred, hf1]; rfl, fun r env hag => by simp [Sql.evalPred, e1 r env hag]⟩
  | ctx, .isNotNull a, y, h => by
    simp only [lowerPred, bind_ok, pure_ok] at h
    obtain ⟨x1, h1, rfl⟩ := h
    obtain ⟨f1, hf1, e1⟩ := lowerCell_correct (α := α) h1
    exact ⟨_, by simp [denotePred, hf1]; rfl, fun r env hag => by simp [Sql.evalPred, e1 r env hag]⟩
  | ctx, .lit (.bool b), y, h => by
    simp only [lowerPred, Except.ok.injEq] at h; subst h
    exact ⟨_, rfl, fun _ _ _ => rfl⟩

theorem lowerPreds_correct {ctx : Ctx} {cs : List GraphIR.Expr} {cs' : List Sql.Expr}
    (h : cs.mapM (lowerPred ctx) = .ok cs') :
    ∃ fs, cs.mapM (denotePred (α := α)) = some fs ∧
      ∀ r env, Agrees ctx r env → (cs'.all fun c => Sql.holds env c) = (fs.all fun f => f r == some true) := by
  induction cs generalizing cs' with
  | nil =>
    simp only [List.mapM_nil, pure_ok] at h; subst h
    exact ⟨[], rfl, fun _ _ _ => rfl⟩
  | cons c cs ih =>
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨c', hc, cs'', hcs, rfl⟩ := h
    obtain ⟨f, hf, ef⟩ := lowerPred_correct (α := α) hc
    obtain ⟨fs, hfs, efs⟩ := ih hcs
    refine ⟨f :: fs, by simp [List.mapM_cons, hf, hfs], fun r env hag => ?_⟩
    rw [List.all_cons, List.all_cons, efs r env hag]
    simp only [Sql.holds, ef r env hag]

theorem lowerItems_correct {ctx : Ctx} {items : List ProjectionItem} {items' : List Sql.Item}
    (h : items.mapM (lowerItem ctx) = .ok items') :
    ∃ fs, items.mapM (fun it => (denoteVal (α := α) it.expr).map (it.alias, ·)) = some fs ∧
      fs.map (·.1) = items.map (·.alias) ∧ items'.map (·.name) = items.map (·.alias) ∧
      ∀ r env, Agrees ctx r env →
        fs.map (fun p => (p.1, p.2 r)) = (Sql.project items' env).map (fun p => (p.1, ofCell p.2)) := by
  induction items generalizing items' with
  | nil =>
    simp only [List.mapM_nil, pure_ok] at h; subst h
    exact ⟨[], rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | cons it is ih =>
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨i', hi, is', his, rfl⟩ := h
    simp only [lowerItem, bind_ok, pure_ok] at hi
    obtain ⟨e, he, rfl⟩ := hi
    obtain ⟨f, hf, ef⟩ := lowerCell_correct (α := α) he
    have hv : denoteVal (α := α) it.expr = some fun r => ofCell (f r) := by
      cases hx : it.expr <;> simp_all [denoteVal, lowerCell]
    obtain ⟨fs, hfs, hn, hn', efs⟩ := ih his
    refine ⟨(it.alias, fun r => ofCell (f r)) :: fs, by simp [List.mapM_cons, hv, hfs], by simp [hn],
      by simp [hn'], fun r env hag => ?_⟩
    simp only [List.map_cons, Sql.project, ef r env hag] at efs ⊢
    rw [efs r env hag]

theorem whereOf_all (env : Sql.Env α) (es : List Sql.Expr) :
    (whereOf es).all (Sql.holds env) = es.all (Sql.holds env) := by
  cases es with
  | nil => rfl
  | cons e es =>
    simp only [whereOf, Option.all_some]
    apply Bool.eq_iff_iff.mpr
    simp only [Sql.holds, beq_iff_eq, Sql.evalPred_conj, List.all_eq_true]

end CypherLean
