import CypherLean.Proof.Return

/-!
# The end-to-end theorem

`lowerPlan_correct`: if the lowerer accepts a Graph IR plan, then for every
database satisfying the mapping's key discipline, the Graph IR semantics over
the mapped property graph is defined and equals the SQL IR result, row for
row, with the same multiplicities and in the same order.
-/

namespace CypherLean

open Sql GraphIR

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

theorem outS_names (o : OutRow α) : (outS o).map (·.1) = o.map (·.1) := by
  simp [outS, Function.comp_def]

theorem zip_self (o : OutRow α) : (o.map (·.1)).zip (o.map (·.2)) = o := by
  exact (List.zip_of_prod rfl rfl).symm

theorem outS_zip (names : List String) (cs : List (Option α)) :
    outS (names.zip cs) = names.zip (cs.map ofCell) := by
  exact List.zip_map_right.symm

theorem zip_map_snd (names : List String) (o : OutRow α) :
    (names.zip (o.map (·.2))).map (fun c => (c.1, ofCell c.2)) = names.zip (o.map fun x => ofCell x.2) := by
  simpa [List.map_map, Function.comp_def] using outS_zip names (o.map (·.2))

theorem lowerReturn_names {m : Mapping} {db : Tables α} (hv : ValidDb m db) {fields : List String} {input : Node}
    {q : Sql.Select} (h : lowerReturn m (.graphReturn fields .rowSet input) = .ok q) :
    ∀ o ∈ evalSelect db [] q, o.map (·.1) = fields := by
  have hc := lowerReturn_correct hv fields input q h
  simp only [runReturn] at hc
  cases he : eval (graphOf m db) input emptyRow with
  | none => simp [he] at hc
  | some rows =>
    simp only [he, Option.map_some', Option.some.injEq, Prod.mk.injEq, true_and] at hc
    intro o ho
    have : outS o ∈ rows.map fun x => fields.map fun f => (f, x f) := by rw [hc]; exact List.mem_map_of_mem ho
    obtain ⟨x, _, hx⟩ := List.mem_map.mp this
    rw [← outS_names, ← hx]; simp [Function.comp_def]

theorem lowerReturn_shape {m : Mapping} {n : Node} {q : Sql.Select} (h : lowerReturn m n = .ok q) :
    ∃ fields input, n = .graphReturn fields .rowSet input := by
  unfold lowerReturn at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

private theorem lookupCell_member {r : OutRow α} (nd : (r.map Prod.fst).Nodup)
    {c : String × Option α} (hc : c ∈ r) : lookupCell r c.1 = c.2 := by
  induction r with
  | nil => cases hc
  | cons a rest ih =>
    obtain ⟨hne, htail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hc with rfl | hm
    · simp [lookupCell]
    · have hn : a.1 ≠ c.1 := fun h => hne (h ▸ List.mem_map_of_mem hm)
      simpa [lookupCell, hn] using ih htail hm

private theorem reselect (db : Tables α) (r : OutRow α) (nd : (r.map Prod.fst).Nodup) :
    evalItems db [[lookupCell r]] [[lookupCell r]]
      ((r.map Prod.fst).map fun n => (.col 0 0 n, n)) = r := by
  have aux (xs : OutRow α) (h : ∀ c ∈ xs, c ∈ r) :
      evalItems db [[lookupCell r]] [[lookupCell r]]
        ((xs.map Prod.fst).map fun n => (.col 0 0 n, n)) = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.map_cons, evalItems, evalExpr]
      rw [ih (fun c hc => h c (by simp [hc]))]
      exact congrArg (· :: xs) (Prod.ext rfl (lookupCell_member nd (h a (by simp))))
  exact aux r (fun _ => id)

private theorem selectDistinct (db : Tables α) (q : Query) (names : List String) (nd : names.Nodup)
    (hn : ∀ o ∈ evalQuery db q, o.map Prod.fst = names) :
    evalQuery db (.mk true (names.map fun n => (.col 0 0 n, n)) [.item (.derived q)] [] none [] 0 none) =
      uniqueBy id (evalQuery db q) := by
  simp [evalQuery, evalSelect, evalFroms, evalItem, holdsAll, window,
    orderRows_nil, List.map_map, Function.comp_def, List.filter_eq_self.mpr]
  apply congrArg (uniqueBy id)
  apply Eq.trans _ (List.map_id (evalSelect db [] q))
  apply List.map_congr_left
  intro o ho
  have namesEq := hn o ho
  rw [← namesEq]
  exact reselect db o (namesEq ▸ nd)

private theorem distinctOut (xs : List (OutRow α)) :
    uniqueBy id (xs.map outS) = (uniqueBy id xs).map outS := by
  have h : Forall2 (fun x y => x = outS y) (xs.map outS) xs := by
    induction xs with
    | nil => exact .nil
    | cons a xs ih => exact .cons rfl ih
  have h' := h.uniqueBy (f := id) (g := id) fun _ _ _ _ ha hb => by
    rw [ha, hb]; exact ⟨outS_inj _ _, congrArg outS⟩
  simpa using h'.map_eq' (f := id) (g := outS) (fun _ _ e => e)

/-- Successful branches have the advertised column names on every row.
This lets a parent union align its children by position without losing cells. -/
theorem lowerQuery_correct {m : Mapping} {db : Tables α} (hv : ValidDb m db) :
    ∀ (n : Node) (fields : List String) (q : Sql.Query), lowerQuery m n = .ok (fields, q) →
      runQuery (graphOf m db) n = some (fields, (evalQuery db q).map outS) ∧
      ∀ o ∈ evalQuery db q, o.map (·.1) = fields := by
  intro n
  induction n using lowerQuery.induct with
  | case1 all l r ihL ihR =>
    intro fields q h
    simp only [lowerQuery, bind_ok] at h
    obtain ⟨⟨fl, a⟩, ha, ⟨fr, b⟩, hb, h⟩ := h
    simp only [bind_ok, ensure_ok, beq_iff_eq, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, hlen, _, hnd, rfl, rfl⟩ := h
    obtain ⟨hl, hna⟩ := ihL fl a ha
    obtain ⟨hr, hnb⟩ := ihR fr b hb
    have keep (o : OutRow α) (ho : o ∈ evalQuery db a) :
        fl.zip (o.map (·.2)) = o := by rw [← hna o ho, zip_self]
    let union := Sql.Select.unionAll fl a b
    have hn : ∀ o ∈ evalQuery db union, o.map (·.1) = fl := by
      intro o ho
      simp only [union, evalQuery, evalSelect, List.mem_append, List.mem_map] at ho
      rcases ho with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [keep x hx, hna x hx]
      · have len := congrArg List.length (hnb x hx)
        simp only [List.length_map] at len
        exact List.map_fst_zip (by simp [hlen, len])
    have combined : (evalQuery db a).map outS ++
        ((evalQuery db b).map outS).map (fun row => fl.zip (row.map (·.2))) =
        (evalQuery db union).map outS := by
      simp only [union, evalQuery, evalSelect, List.map_append, List.map_map]
      congr 1 <;> apply List.map_congr_left <;> intro o ho
      · simp [Function.comp_def, keep o ho]
      · simp only [Function.comp_apply, outS, List.map_map, Function.comp_def, zip_map_snd]
    cases all with
    | true =>
      exact ⟨by simpa only [runQuery, hl, hr, Option.bind_eq_bind, Option.some_bind, hlen, if_true, pure, Option.some.injEq, Prod.mk.injEq, true_and] using combined, hn⟩
    | false =>
      have rows : evalQuery db (unionResult false fl a b) = uniqueBy id (evalQuery db union) := by
        exact selectDistinct db union fl (of_decide_eq_true hnd) hn
      constructor
      · simp only [runQuery, hl, hr, Option.bind_eq_bind, Option.some_bind, hlen, if_true, Bool.false_eq_true, if_false, pure, rows, combined, distinctOut]
      · intro o ho
        rw [rows, mem_uniqueBy_id] at ho
        exact hn o ho
  | case2 fs input =>
    intro fields q h
    simp only [lowerQuery, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, hq, rfl, rfl⟩ := h
    exact ⟨lowerReturn_correct hv fs input _ hq, lowerReturn_names hv hq⟩
  | case3 n hu hr =>
    intro fields q h
    simp [lowerQuery.eq_3 m n hu hr] at h

theorem lowerPlan_parts {m : Mapping} {p : Plan} {q : Sql.Query} (h : lowerPlan m p = .ok q) :
    policySupported p.policy ∧ (∃ fields, lowerQuery m p.root = .ok (fields, q)) ∧
      checkOutput m q = .ok () := by
  simp only [lowerPlan, bind_ok, ensure_ok] at h
  obtain ⟨_, hpol, ⟨fields, result⟩, hq, u, hc, h⟩ := h
  cases h
  exact ⟨hpol, ⟨fields, hq⟩, hc⟩

theorem lowerPlan_correct {m : Mapping} {db : Tables α} (hv : ValidDb m db) (p : Plan) (q : Sql.Query)
    (h : lowerPlan m p = .ok q) :
    run (graphOf m db) p = some ((evalQuery db q).map outS) := by
  obtain ⟨hpol, ⟨fields, hq⟩, _⟩ := lowerPlan_parts h
  simp [run, hpol, (lowerQuery_correct hv _ fields q hq).1]

end CypherLean
