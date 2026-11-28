import CypherLean.Proof.Main

namespace CypherLean
open Sql GraphIR
variable {α : Type} [Scalar α] [DecidableEq α]

theorem lowerReturn_correct {m : Mapping} {db : Tables α} (hv : ValidDb m db) (fields : List String) (input : Node)
    (q : Sql.Select) (h : lowerReturn m (.graphReturn fields .rowSet input) = .ok q) :
    runReturn (graphOf m db) (.graphReturn fields .rowSet input) =
      some (fields, (evalSelect db [] q).map outS) := by
  simp only [lowerReturn, bind_ok, ensure_ok, pure_ok] at h
  obtain ⟨_, hdk, _, hnd, F, hF, items, hitems, ord, hord, rfl⟩ := h
  obtain ⟨kd, hkd, hdir, hval⟩ := ordinal_ok (α := α) fields _ ord hord
  have hsim := lower_sim hv _ 0 0 [] F hF [] [] emptyRow rfl rfl (fun b s hs => by simp [ctxSlot] at hs)
    (closed_empty [])
  obtain ⟨rows, hrows, hrel, _⟩ := hsim
  -- the SQL rows
  have hrel1 : Forall2 (fun x o => outG fields x = outS o) rows
      ((fragRows db [] [] F).map fun lv => evalItems db ([] ++ [lv]) [lv] items) := by
    have := hrel.map (f := id) (g := fun lv => evalItems db ([] ++ [lv]) [lv] items)
      (R' := fun x o => outG fields x = outS o) (fun x lv hx => returnItems_ok F.ctx fields items hitems x _ _ hx)
    simpa using this
  -- DISTINCT
  have hrel2 : Forall2 (fun x o => outG fields x = outS o)
      (match (peelDistinct (peelSort (peelSlice input).2.2).2).1 with
        | some ks => uniqueBy (fun x => ks.map x) rows
        | none => rows)
      (if ((peelDistinct (peelSort (peelSlice input).2.2).2).1).isSome then
        uniqueBy id ((fragRows db [] [] F).map fun lv => evalItems db ([] ++ [lv]) [lv] items)
       else (fragRows db [] [] F).map fun lv => evalItems db ([] ++ [lv]) [lv] items) := by
    cases hd : (peelDistinct (peelSort (peelSlice input).2.2).2).1 with
    | none => simpa using hrel1
    | some ks =>
      simp only [hd, Option.all_some, beq_iff_eq] at hdk; subst hdk
      simp only [Option.isSome_some, if_true]
      exact hrel1.uniqueBy fun a b c d hab hcd => by
        rw [← outG_eq, hab, hcd]; exact ⟨outS_inj _ _, congrArg _⟩
  -- ORDER BY
  have hrel3 := hrel2.sortBy (lt := fun x y => cmpKeys (kd.map fun k => (k.2.1, k.2.2)) (kd.map fun k => cellOf (k.1 x))
      (kd.map fun k => cellOf (k.1 y)) == .lt)
    (lt' := fun x y => cmpKeys (ord.map fun k => (k.2.1, k.2.2)) (ord.map fun k => x[k.1]?.bind (·.2))
      (ord.map fun k => y[k.1]?.bind (·.2)) == .lt)
    (fun a b c d hab hcd => by simp only [hdir, hval a b hab, hval c d hcd])
  -- SKIP / LIMIT
  have hrel4 := Forall2.windowed (peelSlice input).1 (peelSlice input).2.1 hrel3
  have hf := hrel4.map_eq' (fun x o h => h)
  simp only [runReturn]
  rw [eval_peelSlice, eval_peelSort, hkd, Option.some_bind, eval_peelDistinct, hrows]
  simp only [Option.map_some', Option.some.injEq, Prod.mk.injEq, true_and]
  simp only [evalSelect, sortKeys, orderRows, List.map_map, Function.comp_def]
  simpa [fragRows, outG] using hf

end CypherLean
