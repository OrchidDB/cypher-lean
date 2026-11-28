import CypherLean.Proof.ExpandMain

namespace CypherLean
open Sql GraphIR
variable {α : Type} [Scalar α] [DecidableEq α]

private def unwindCells (outer : Bool) (xs : List (Option α)) :=
  if outer && xs.isEmpty then [none] else xs

private theorem unwindQuery_rows (db : Tables α) (T : Stack α) (b : String) (outer : Bool) :
    ∀ es : List Sql.Expr, (∀ e ∈ es, e.levelsBelow T.length = true ∧ e.noAgg = true) →
      evalSelect db T (unwindQuery b outer es) =
        (unwindCells outer (es.map (evalExpr db T []))).map (fun v => [(b,v)]) := by
  have one (e : Sql.Expr) (h : e.levelsBelow T.length = true ∧ e.noAgg = true) :
      evalSelect db T (.mk false [(e,b)] [] [] none [] 0 none) = [[(b,evalExpr db T [] e)]] := by
    simp [evalSelect, evalFroms, holdsAll, orderRows_nil, window, evalItems,
      noAgg_grp db _ _ e h.2, levelsBelow_push db T [[]] e h.1]
  intro es
  induction es using unwindQuery.induct with
  | case1 =>
    intro _
    cases outer <;> simp [unwindQuery, evalSelect, orderRows_nil, window, evalFroms,
      holdsAll, evalItems, evalExpr, Scalar.ofLit_null, unwindCells]
  | case2 e =>
    intro h
    simpa [unwindQuery, unwindCells] using one e (h e (by simp))
  | case3 e f rest ih =>
    intro h
    rw [unwindQuery, evalSelect, one e (h e (by simp)), ih (fun v hv => h v (by simp [hv]))]
    simp [unwindCells, Function.comp_def]

theorem sim_unwindList {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat}
    {octx : Ctx} {input : Node} {F : Frag} {b : String} {xs : List GraphIR.Expr} {vs : List Sql.Expr}
    (outer : Bool) (ih : Sim m db lvl base octx input F) (hsc : F.scoped lvl (base + width F.froms))
    (hvs : lowerAll F.ctx xs = .ok vs) (hp : vs.all fun e => e.levelsBelow (lvl + 1) && e.noAgg) :
    Sim m db lvl base octx (.graphUnwind (.list xs) b outer input)
      ⟨F.froms ++ [.item (.lateral (unwindQuery b outer vs))], F.conds,
        (b, .val (.col lvl (base + width F.froms) b)) :: F.ctx⟩ := by
  obtain ⟨fs, hfs, hrel⟩ := lowerAll_ok m db hv F.ctx xs vs hvs
  let rows := fun g : BRow α =>
    if outer && fs.isEmpty then [setB g b .null] else fs.map fun f => setB g b (f g)
  rw [← List.append_nil F.conds]
  apply sim_of_rows (cs := []) rows ih hsc
  · intro r
    simp only [eval, hfs, Option.bind_eq_bind, Option.some_bind]
    cases eval (graphOf m db) input r <;> rfl
  · intro S lv g hS hlv hag hcl
    let T := S ++ [lv]
    have hq := unwindQuery_rows db T b outer vs (fun e he => by
      simpa [T, hS, Bool.and_eq_true] using List.all_eq_true.mp hp e he)
    have vals := hrel.map_eq' (f := fun f => f g) (g := fun e => ofCell (evalExpr db T [] e))
      (fun f e h => h g T hag)
    let cells := vs.map (evalExpr db T [])
    have hg : rows g = (unwindCells outer cells).map (fun c => setB g b (ofCell c)) := by
      have len := hrel.length'
      have empty : fs.isEmpty = vs.isEmpty := by cases fs <;> cases vs <;> simp_all
      unfold rows unwindCells cells
      have hem : (vs.map (evalExpr db T [])).isEmpty = fs.isEmpty := by cases vs <;> simpa using empty.symm
      rw [hem]
      split
      · rfl
      · simpa only [List.map_map, Function.comp_def] using congrArg (List.map (setB g b)) vals
    rw [hg]
    simp [evalFroms, evalItem, ← show T = S ++ [lv] from rfl, hq, holdsAll,
      List.map_map, Function.comp_def, List.filter_eq_self.mpr]
    apply Forall2.of_map
    intro c _
    let row := lookupCell [(b,c)]
    have scope := (Frag.scoped_parts hsc).2
    have grown := Agrees.grow S lv [row] _ (Nat.le_of_eq hlv.symm) (hS ▸ scope) hag
    refine ⟨grown.bindVal b _ _ ?_, hcl.setB _ _ _⟩
    simp [evalExpr, ← hS, ← hlv, lookupCol_last, row, lookupCell]

theorem sim_unwindArray {m : Mapping} {db : Tables α} (hv : ValidDb m db) {lvl base : Nat}
    {octx : Ctx} {input : Node} {F : Frag} {b : String} {e : GraphIR.Expr} {v : Sql.Expr}
    (hn : ∀ xs, e ≠ .list xs) (ih : Sim m db lvl base octx input F)
    (hsc : F.scoped lvl (base + width F.froms)) (hx : lowerExpr F.ctx e = .ok v) :
    Sim m db lvl base octx (.graphUnwind e b false input)
      ⟨F.froms ++ [.item (.unnest v)], F.conds,
        (b, .val (.col lvl (base + width F.froms) "value")) :: F.ctx⟩ := by
  obtain ⟨f, hf, hvx⟩ := lowerExpr_ok m db hv _ _ _ hx
  let rows := fun g : BRow α => ((cellOf (f g)).toList.flatMap Scalar.elements).map (fun c => setB g b (ofCell c))
  rw [← List.append_nil F.conds]
  apply sim_of_rows (cs := []) rows ih hsc
  · intro r
    cases e <;> first | exact False.elim (hn _ rfl) | simp [eval, hf, rows, Option.map_eq_bind, Function.comp_def]
  · intro S lv g hS hlv hag hcl
    simp [rows, hvx _ _ hag, cellOf_ofCell, evalFroms, evalItem, holdsAll, List.map_map,
      Function.comp_def, List.filter_eq_self.mpr]
    apply Forall2.of_map
    intro c _
    let row := fun k : String => if k = "value" then c else none
    have scope := (Frag.scoped_parts hsc).2
    have grown := Agrees.grow S lv [row] _ (Nat.le_of_eq hlv.symm) (hS ▸ scope) hag
    refine ⟨grown.bindVal b _ _ ?_, hcl.setB _ _ _⟩
    simp [evalExpr, ← hS, ← hlv, lookupCol_last, row]

end CypherLean
