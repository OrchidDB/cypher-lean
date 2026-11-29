import CypherLean.Proof.Main

namespace CypherLean
open Sql GraphIR
variable {α : Type} [Scalar α] [DecidableEq α]

theorem lowerReturn_correct {m : Mapping} {db : Tables α} (hv : ValidDb m db) (fields : List String) (input : Node)
    (q : Sql.Select) (h : lowerReturn m (.graphReturn fields .rowSet input) = .ok q) :
    runReturn (graphOf m db) (.graphReturn fields .rowSet input) =
      some (fields, (evalSelect db [] q).map outS) := by
  simp only [lowerReturn, bind_ok, ensure_ok] at h
  obtain ⟨_, hdk, _, hnd, F, hF, items, hitems, h⟩ := h
  have hsim := lower_sim hv _ 0 0 [] F hF [] [] emptyRow rfl rfl (fun b s hs => by simp [ctxSlot] at hs)
    (closed_empty [])
  obtain ⟨rows, hrows, hrel, _⟩ := hsim
  have hlen_items : items.length = fields.length := by
    have : ∀ (l : List String) (its : List (Sql.Expr × String)), l.mapM (returnItem F.ctx) = .ok its → its.length = l.length := by
      intro l; induction l with
      | nil => intro its h; simp [pure_ok] at h; subst h; rfl
      | cons a as ih =>
        intro its h; simp only [List.mapM_cons, bind_ok, pure_ok] at h
        obtain ⟨_, _, _, h2, rfl⟩ := h; simp [ih _ h2]
    exact this fields items hitems
  cases hord0 : (peelSort (peelSlice input).2.2).1.mapM (ordinal fields) with
  | ok ord =>
    simp only [hord0, pure_ok] at h; subst q
    obtain ⟨kd, hkd, hdir, hval⟩ := ordinal_ok (α := α) fields _ ord hord0
    have hrel1 : Forall2 (fun x o => outG fields x = outS o) rows
        ((fragRows db [] [] F).map fun lv => evalItems db ([] ++ [lv]) [lv] items) := by
      have := hrel.map (f := id) (g := fun lv => evalItems db ([] ++ [lv]) [lv] items)
        (R' := fun x o => outG fields x = outS o) (fun x lv hx => returnItems_ok F.ctx fields items hitems x _ _ hx)
      simpa using this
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
    have hrel3 := hrel2.sortBy (lt := fun x y => cmpKeys (kd.map fun k => (k.2.1, k.2.2)) (kd.map fun k => cellOf (k.1 x))
        (kd.map fun k => cellOf (k.1 y)) == .lt)
      (lt' := fun x y => cmpKeys (ord.map fun k => (k.2.1, k.2.2)) (ord.map fun k => x[k.1]?.bind (·.2))
        (ord.map fun k => y[k.1]?.bind (·.2)) == .lt)
      (fun a b c d hab hcd => by simp only [hdir, hval a b hab, hval c d hcd])
    have hrel4 := Forall2.windowed (peelSlice input).1 (peelSlice input).2.1 hrel3
    have hf := hrel4.map_eq' (fun x o h => h)
    simp only [runReturn]
    rw [eval_peelSlice, eval_peelSort, hkd, Option.some_bind, eval_peelDistinct, hrows]
    simp only [Option.map_some', Option.some.injEq, Prod.mk.injEq, true_and]
    simp only [evalSelect, sortKeys, orderRows, List.map_map, Function.comp_def]
    simpa [fragRows, outG] using hf
  | error _ =>
    simp only [hord0] at h
    cases hd : (peelDistinct (peelSort (peelSlice input).2.2).2).1 with
    | none =>
      simp only [hd, bind_ok, pure_ok] at h
      obtain ⟨⟨extra, ord⟩, hord, rfl⟩ := h
      obtain ⟨kd, hkd, hdir, hval⟩ := lowerSortKeysLoop_ok (α := α) hv F.ctx fields fields.length _ extra ord (Nat.le_refl _) hord
      let P := fun (x : BRow α) (o : OutRow α) =>
        ∃ lv, Agrees m db F.ctx x ([] ++ [lv]) ∧ o = evalItems db ([] ++ [lv]) [lv] (items ++ extra)
      have hrel1 : Forall2 P rows ((fragRows db [] [] F).map fun lv => evalItems db ([] ++ [lv]) [lv] (items ++ extra)) := by
        simpa using hrel.map (f := id) (g := fun lv => evalItems db ([] ++ [lv]) [lv] (items ++ extra))
          (R' := P) (fun x lv hx => ⟨lv, hx, rfl⟩)
      have hrel3 := hrel1.sortBy (lt := fun x y => cmpKeys (kd.map fun k => (k.2.1, k.2.2)) (kd.map fun k => cellOf (k.1 x))
          (kd.map fun k => cellOf (k.1 y)) == .lt)
        (lt' := fun x y => cmpKeys (ord.map fun k => (k.2.1, k.2.2)) (ord.map fun k => x[k.1]?.bind (·.2))
          (ord.map fun k => y[k.1]?.bind (·.2)) == .lt)
        (fun a b c d hab hcd => by
          obtain ⟨lv1, hag1, rfl⟩ := hab
          obtain ⟨lv2, hag2, rfl⟩ := hcd
          have hv1 := hval a ([] ++ [lv1]) [lv1] (evalItems db ([] ++ [lv1]) [lv1] items) hag1
            (by rw [evalItems_length, hlen_items])
            (by rw [List.take_of_length_le (by rw [evalItems_length, hlen_items]; exact Nat.le_refl _)]; exact returnItems_ok F.ctx fields items hitems a _ _ hag1)
          have hv2 := hval c ([] ++ [lv2]) [lv2] (evalItems db ([] ++ [lv2]) [lv2] items) hag2
            (by rw [evalItems_length, hlen_items])
            (by rw [List.take_of_length_le (by rw [evalItems_length, hlen_items]; exact Nat.le_refl _)]; exact returnItems_ok F.ctx fields items hitems c _ _ hag2)
          dsimp only
          simp only [evalItems_append, hdir, hv1, hv2])
      have hrel4 := Forall2.windowed (peelSlice input).1 (peelSlice input).2.1 hrel3
      have hrel5 : Forall2 (fun x o => outG fields x = outS o)
          (window (peelSlice input).1 (peelSlice input).2.1 (sortKeys kd rows))
          ((window (peelSlice input).1 (peelSlice input).2.1 (orderRows ord
            ((fragRows db [] [] F).map fun lv => evalItems db ([] ++ [lv]) [lv] (items ++ extra)))).map fun o =>
            evalItems db ([] ++ [[lookupCell o]]) [[lookupCell o]] (fields.map fun f => (.col 0 0 f, f))) := by
        simpa [sortKeys, orderRows] using hrel4.map (f := id)
          (g := fun o => evalItems db ([] ++ [[lookupCell o]]) [[lookupCell o]] (fields.map fun f => (.col 0 0 f, f)))
          (R' := fun x o => outG fields x = outS o) (fun x o hx => by
            obtain ⟨lv, hag, rfl⟩ := hx
            apply outS_wrap db [] fields x _
            rw [evalItems_append, List.take_append_of_le_length (by rw [evalItems_length, hlen_items]; exact Nat.le_refl _),
              List.take_of_length_le (by rw [evalItems_length, hlen_items]; exact Nat.le_refl _)]
            exact returnItems_ok F.ctx fields items hitems x _ _ hag)
      have hf := hrel5.map_eq' (fun x o h => h)
      simp only [runReturn]
      rw [eval_peelSlice, eval_peelSort, hkd, Option.some_bind, eval_peelDistinct, hd, hrows]
      simp only [Option.map_some', Option.some.injEq, Prod.mk.injEq, true_and]
      simpa [fragRows, outG, evalSelect, evalFroms, evalItem, holdsAll, orderRows_nil, window,
        List.filter_eq_self.mpr, Function.comp_def] using hf
    | some ks =>
      simp only [hd, Option.all_some, beq_iff_eq] at hdk; subst ks
      simp only [hd, bind_ok, pure_ok] at h
      obtain ⟨⟨extra, ord⟩, hord, rfl⟩ := h
      obtain ⟨kd, hkd, hdir, hval⟩ := lowerSortKeysLoop_ok (α := α) hv (stageCtx 0 fields) fields fields.length _ extra ord (Nat.le_refl _) hord
      let projected := (fragRows db [] [] F).map fun lv => evalItems db ([] ++ [lv]) [lv] items
      have hrel1 : Forall2 (fun x o => outG fields x = outS o) rows projected := by
        simpa [projected] using hrel.map (f := id) (g := fun lv => evalItems db ([] ++ [lv]) [lv] items)
          (R' := fun x o => outG fields x = outS o) (fun x lv hx => returnItems_ok F.ctx fields items hitems x _ _ hx)
      have hrel2 : Forall2 (fun x o => outG fields x = outS o) (uniqueBy (fun x => fields.map x) rows) (uniqueBy id projected) :=
        hrel1.uniqueBy fun a b c d hab hcd => by rw [← outG_eq, hab, hcd]; exact ⟨outS_inj _ _, congrArg _⟩
      let qDist := Sql.Select.mk true items F.froms F.conds none [] 0 none
      have hqDist : evalSelect db [] qDist = uniqueBy id projected := by
        simp [qDist, evalSelect, projected, fragRows, orderRows_nil, window, Function.comp_def]
      let baseItems := fields.map fun f => (Sql.Expr.col 0 0 f, f)
      have hlen_base : baseItems.length = fields.length := by simp [baseItems]
      have hbase_out : ∀ x row0, outG fields x = outS row0 →
          outG fields x = outS (evalItems db ([] ++ [[lookupCell row0]]) [[lookupCell row0]] baseItems) := by
        intro x row0 hxo
        have hlen0 : fields.length = row0.length := by
          have := congrArg List.length hxo; simpa [outG, outS] using this
        exact outS_wrap db [] fields x row0 (by rw [List.take_of_length_le (Nat.le_of_eq hlen0.symm)]; exact hxo)
      let P := fun (x : BRow α) (o : OutRow α) =>
        ∃ row0, outG fields x = outS row0 ∧ o = evalItems db ([] ++ [[lookupCell row0]]) [[lookupCell row0]] (baseItems ++ extra)
      have hp2 : Forall2 P (uniqueBy (fun x => fields.map x) rows)
          ((evalSelect db [] qDist).map fun row0 => evalItems db ([] ++ [[lookupCell row0]]) [[lookupCell row0]] (baseItems ++ extra)) := by
        rw [hqDist]
        simpa using hrel2.map (f := id) (g := fun row0 => evalItems db ([] ++ [[lookupCell row0]]) [[lookupCell row0]] (baseItems ++ extra))
          (R' := P) (fun x row0 hx => ⟨row0, hx, rfl⟩)
      have hrel3 := hp2.sortBy (lt := fun x y => cmpKeys (kd.map fun k => (k.2.1, k.2.2)) (kd.map fun k => cellOf (k.1 x))
          (kd.map fun k => cellOf (k.1 y)) == .lt)
        (lt' := fun x y => cmpKeys (ord.map fun k => (k.2.1, k.2.2)) (ord.map fun k => x[k.1]?.bind (·.2))
          (ord.map fun k => y[k.1]?.bind (·.2)) == .lt)
        (fun a b c d hab hcd => by
          obtain ⟨r1, hr1, rfl⟩ := hab
          obtain ⟨r2, hr2, rfl⟩ := hcd
          have hag1 := stage_agrees (m := m) (db := db) [] [] fields a r1 hr1
          have hag2 := stage_agrees (m := m) (db := db) [] [] fields c r2 hr2
          have hv1 := hval a ([] ++ [[lookupCell r1]]) [[lookupCell r1]]
            (evalItems db ([] ++ [[lookupCell r1]]) [[lookupCell r1]] baseItems) (by simpa using hag1)
            (by rw [evalItems_length, hlen_base])
            (by rw [List.take_of_length_le (by rw [evalItems_length, hlen_base]; exact Nat.le_refl _)]; exact hbase_out a r1 hr1)
          have hv2 := hval c ([] ++ [[lookupCell r2]]) [[lookupCell r2]]
            (evalItems db ([] ++ [[lookupCell r2]]) [[lookupCell r2]] baseItems) (by simpa using hag2)
            (by rw [evalItems_length, hlen_base])
            (by rw [List.take_of_length_le (by rw [evalItems_length, hlen_base]; exact Nat.le_refl _)]; exact hbase_out c r2 hr2)
          dsimp only
          simp only [evalItems_append, hdir, hv1, hv2])
      have hrel4 := Forall2.windowed (peelSlice input).1 (peelSlice input).2.1 hrel3
      have hrel5 : Forall2 (fun x o => outG fields x = outS o)
          (window (peelSlice input).1 (peelSlice input).2.1 (sortKeys kd (uniqueBy (fun x => fields.map x) rows)))
          ((window (peelSlice input).1 (peelSlice input).2.1 (orderRows ord
            ((evalSelect db [] qDist).map fun row0 => evalItems db ([] ++ [[lookupCell row0]]) [[lookupCell row0]] (baseItems ++ extra)))).map fun o =>
            evalItems db ([] ++ [[lookupCell o]]) [[lookupCell o]] baseItems) := by
        simpa [sortKeys, orderRows] using hrel4.map (f := id)
          (g := fun o => evalItems db ([] ++ [[lookupCell o]]) [[lookupCell o]] baseItems)
          (R' := fun x o => outG fields x = outS o) (fun x o hx => by
            obtain ⟨r0, hr0, rfl⟩ := hx
            apply outS_wrap db [] fields x _
            rw [evalItems_append, List.take_append_of_le_length (by rw [evalItems_length, hlen_base]; exact Nat.le_refl _),
              List.take_of_length_le (by rw [evalItems_length, hlen_base]; exact Nat.le_refl _)]
            exact hbase_out x r0 hr0)
      have hf := hrel5.map_eq' (fun x o h => h)
      simp only [runReturn]
      rw [eval_peelSlice, eval_peelSort, hkd, Option.some_bind, eval_peelDistinct, hd, hrows]
      simp only [Option.map_some', Option.some.injEq, Prod.mk.injEq, true_and]
      simpa [fragRows, outG, qDist, baseItems, evalSelect, evalFroms, evalItem, holdsAll, orderRows_nil, window,
        List.filter_eq_self.mpr, Function.comp_def] using hf

end CypherLean
