import CypherLean.Proof.Plan
import CypherLean.Compile

namespace CypherLean.Sql

/-- Independent obligations on the result tree. Column types are conditional
on the declared mapping and on scalar expressions being defined. -/
inductive ResultContract (m : Mapping) : Select → Prop where
  | select {d items froms cond grp ord off lim} :
      (∃ schema, (Select.mk d items froms cond grp ord off lim).outputSchema m [] = some schema) →
      (items.map Prod.snd).Nodup →
      (∀ n ∈ items.map Prod.snd, validOutputName n = true) →
      (∀ k ∈ ord, k.1 < items.length) →
      ResultContract m (.mk d items froms cond grp ord off lim)
  | unionAll {names a b left right} :
      ResultContract m a → ResultContract m b →
      names = a.outputNames → names.length = b.outputNames.length →
      a.outputSchema m [] = some left → b.outputSchema m [] = some right →
      Forall2 OutputType.Compatible (left.map Prod.snd) (right.map Prod.snd) →
      ResultContract m (.unionAll names a b)

private theorem merged_compatible : ∀ {xs ys ts}, mergeOutputs xs ys = some ts →
    Forall2 OutputType.Compatible xs ys
  | [], [], _, _ => .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h
  | a :: as, b :: bs, _, h => by
    simp only [mergeOutputs] at h
    cases hm : a.merge b <;> simp [hm] at h
    cases ht : mergeOutputs as bs <;> simp [ht] at h
    apply Forall2.cons _ (merged_compatible ht)
    unfold OutputType.merge at hm
    by_cases ha : a = .nullLit
    · exact Or.inr (Or.inl ha)
    · by_cases hb : b = .nullLit ∨ a = b
      · exact hb.elim (fun h => Or.inr (Or.inr h)) Or.inl
      · simp [ha, hb] at hm

private theorem merge_preserves {a b t : OutputType} (h : a.merge b = some t) :
    (a = .nullLit ∨ a = t.resolved) ∧ (b = .nullLit ∨ b = t.resolved) := by
  have same (v : OutputType) : v = .nullLit ∨ v = v.resolved := by cases v <;> simp [OutputType.resolved]
  by_cases ha : a = .nullLit
  · simp [OutputType.merge, ha] at h
    exact ⟨.inl ha, h ▸ same b⟩
  · by_cases hb : b = .nullLit ∨ a = b
    · simp [OutputType.merge, ha, hb] at h
      subst t
      exact ⟨same a, hb.elim Or.inl (fun he => he ▸ same a)⟩
    · simp [OutputType.merge, ha, hb] at h

theorem mergeOutputs_preserves {xs ys ts : List OutputType} (h : mergeOutputs xs ys = some ts) :
    Forall2 (fun x t => x = .nullLit ∨ x = t) xs ts ∧
    Forall2 (fun y t => y = .nullLit ∨ y = t) ys ts := by
  induction xs generalizing ys ts with
  | nil =>
    cases ys <;> simp [mergeOutputs] at h
    subst ts
    exact ⟨.nil, .nil⟩
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [mergeOutputs] at h
      cases hm : x.merge y <;> simp [hm] at h
      cases ht : mergeOutputs xs ys <;> simp [ht] at h
      subst ts
      obtain ⟨hx, hy⟩ := merge_preserves hm
      obtain ⟨hxs, hys⟩ := ih ht
      exact ⟨.cons hx hxs, .cons hy hys⟩

theorem checkOutput_sound {m : Mapping} : ∀ q, checkOutput m q = .ok () → ResultContract m q
  | .mk .., h => by
    simp only [checkOutput, bind_ok, ensure_ok, decide_eq_true_eq, List.all_eq_true,
      List.length_map] at h
    obtain ⟨_, hn, _, hd, _, ho, _, _, ht⟩ := h
    exact .select (Option.isSome_iff_exists.mp ht) hd hn ho
  | .unionAll names a b, h => by
    simp only [checkOutput, bind_ok, ensure_ok, beq_iff_eq] at h
    obtain ⟨_, ha, _, hb, _, hn, _, hw, h⟩ := h
    cases hl : a.outputSchema m [] <;> simp [hl] at h
    cases hr : b.outputSchema m [] <;> simp [hr, ensure_ok] at h
    exact .unionAll (checkOutput_sound a ha) (checkOutput_sound b hb) hn hw hl hr
      (merged_compatible (Option.isSome_iff_exists.mp h).choose_spec)

theorem ResultContract.names {m : Mapping} {q : Query} (h : ResultContract m q) :
    q.outputNames.Nodup ∧ ∀ n ∈ q.outputNames, validOutputName n = true := by
  induction h with
  | select _ hd hn _ => exact ⟨hd, hn⟩
  | unionAll _ _ hn _ _ _ _ ih _ => simpa only [Select.outputNames, hn] using ih

private theorem evalItems_names {α} [Scalar α] [DecidableEq α] (db : Tables α) (s : Stack α)
    (g : List (Level α)) : ∀ items, (evalItems db s g items).map Prod.fst = items.map Prod.snd
  | [] => rfl
  | (_, _) :: items => by simp [evalItems, evalItems_names db s g items]

private theorem window_subset {xs : List β} {off lim} : window off lim xs ⊆ xs := by
  cases lim with
  | none => exact List.drop_subset ..
  | some n => exact List.Subset.trans (List.take_subset ..) (List.drop_subset ..)

/-- Schema preservation holds even on databases that violate graph key constraints. -/
theorem ResultContract.rowNames {m : Mapping} {q : Query} (h : ResultContract m q)
    {α} [Scalar α] [DecidableEq α] (db : Tables α) (s : Stack α) :
    ∀ o ∈ evalSelect db s q, o.map Prod.fst = q.outputNames := by
  induction h with
  | @select d items froms cond grp ord off lim _ _ _ _ =>
    intro o ho
    rcases grp with _ | (_ | ⟨_, _⟩)
    all_goals
      simp only [evalSelect] at ho
      have hm := mem_sortBy.mp (window_subset ho)
      cases d <;> simp only [Bool.false_eq_true, if_false, if_true, mem_uniqueBy_id] at hm
      all_goals
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
        apply evalItems_names
  | unionAll _ _ hn hw _ _ _ ihL ihR =>
    intro o ho
    simp only [evalSelect, List.mem_append, List.mem_map] at ho
    rcases ho with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · apply List.map_fst_zip
      simpa [Select.outputNames, hn] using Nat.le_of_eq (congrArg List.length (ihL x hx)).symm
    · apply List.map_fst_zip
      simpa [Select.outputNames, hw] using Nat.le_of_eq (congrArg List.length (ihR x hx)).symm

/-- Sorting preserves the entire bag, even for a scalar comparator with ties. -/
private theorem insert_perm (lt : β → β → Bool) (x : β) :
    ∀ xs, (insertBy lt x xs).Perm (x :: xs)
  | [] => .refl _
  | y :: ys => by
    simp only [insertBy]
    split
    · exact .refl _
    · exact ((insert_perm lt x ys).cons y).trans (.swap x y ys)

theorem sortBy_perm (lt : β → β → Bool) (xs : List β) : (sortBy lt xs).Perm xs := by
  suffices ∀ ys acc : List β,
      (ys.foldl (fun a x => insertBy lt x a) acc).Perm (ys ++ acc) by
    simpa [sortBy] using this xs []
  intro ys
  induction ys with
  | nil => intro acc; exact .refl _
  | cons x ys ih =>
    intro acc
    exact (ih _).trans (((insert_perm lt x acc).append_left ys).trans List.perm_middle)

private theorem unique_nodup [DecidableEq β] : ∀ xs : List β, (uniqueBy id xs).Nodup
  | [] => .nil
  | x :: xs => by
    simp only [uniqueBy]
    split
    · exact unique_nodup xs
    · rename_i h
      simp_all [List.any_eq_true, mem_uniqueBy_id, unique_nodup xs]

theorem evalSelect_distinct {α} [Scalar α] [DecidableEq α] (db : Tables α) (s : Stack α)
    (items froms cond grp ord off lim) :
    (evalSelect db s (.mk true items froms cond grp ord off lim)).Nodup := by
  have sorted (xs : List (OutRow α)) : (orderRows ord (uniqueBy id xs)).Nodup :=
    (sortBy_perm _ _).nodup_iff.mpr (unique_nodup xs)
  rcases grp with _ | (_ | ⟨_, _⟩) <;> simp only [evalSelect, if_true]
  all_goals
    cases lim with
    | none => exact (sorted _).sublist (List.drop_sublist ..)
    | some n => exact (sorted _).sublist ((List.take_sublist ..).trans (List.drop_sublist ..))

theorem evalSelect_limit {α} [Scalar α] [DecidableEq α] (db : Tables α) (s : Stack α)
    (d items froms cond grp ord off n) :
    (evalSelect db s (.mk d items froms cond grp ord off (some n))).length ≤ n := by
  rcases grp with _ | (_ | ⟨_, _⟩) <;> simp only [evalSelect, window] <;> apply List.length_take_le

theorem window_tie_keys {key : β → κ} {xs ys : List β}
    (same : xs.map key = ys.map key) (off : Nat) (lim : Option Nat) :
    (window off lim xs).map key = (window off lim ys).map key := by
  cases lim <;> simp [window, List.map_take, List.map_drop, same]

theorem window_total_keys {key : β → κ} {xs ys : List β}
    (perm : xs.Perm ys) (same : xs.map key = ys.map key)
    (separates : ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → x = y)
    (off : Nat) (lim : Option Nat) : window off lim xs = window off lim ys := by
  suffices xs = ys by rw [this]
  induction xs generalizing ys with
  | nil => exact List.Perm.nil_eq perm
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      obtain ⟨hxy, hkeys⟩ := List.cons.inj same
      have he := separates x (by simp) y (perm.mem_iff.mpr (by simp)) hxy
      subst y
      exact congrArg (List.cons x) (ih (List.Perm.cons_inv perm) hkeys
        (fun a ha b hb => separates a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)))

end CypherLean.Sql

namespace CypherLean
open Sql GraphIR

/-- The declared RETURN columns can be read without evaluating either IR. -/
def GraphIR.Node.resultNames : Node → Option (List String)
  | .graphReturn fields .rowSet _ => some fields
  | .graphUnion _ .byPosition l _ => l.resultNames
  | _ => none

private theorem returnItemNames (ctx : Ctx) : ∀ (fields : List String) (items : List (Sql.Expr × String)),
    fields.mapM (returnItem ctx) = .ok items → items.map Prod.snd = fields
  | [], items, h => by simpa [pure_ok] using congrArg (List.map Prod.snd) (Except.ok.inj h).symm
  | f :: fs, _, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨it, hi, rest, hrest, rfl⟩ := h
    simp only [returnItem, bind_ok] at hi
    obtain ⟨slot, _, hi⟩ := hi
    cases slot <;> try contradiction
    simp only [bind_ok, pure_ok] at hi
    obtain ⟨_, _, rfl⟩ := hi
    simp [returnItemNames ctx fs rest hrest]

private theorem lowerQuery_declaredNames {m : Mapping} : ∀ n fields q,
    lowerQuery m n = .ok (fields, q) → n.resultNames = some fields ∧ q.outputNames = fields := by
  intro n
  induction n using lowerQuery.induct with
  | case1 all l r ih _ =>
    intro fields q h
    simp only [lowerQuery, bind_ok] at h
    obtain ⟨⟨fl, a⟩, ha, ⟨fr, b⟩, _, h⟩ := h
    simp only [bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, _, _, _, rfl, rfl⟩ := h
    refine ⟨(ih fl a ha).1, ?_⟩
    cases all <;> simp [unionResult, Sql.Select.outputNames, Function.comp_def]
  | case2 fs input =>
    intro fields q h
    simp only [lowerQuery, bind_ok, pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, hq, rfl, rfl⟩ := h
    simp only [lowerReturn, bind_ok, pure_ok] at hq
    obtain ⟨_, _, _, _, F, _, items, hi, hq⟩ := hq
    refine ⟨rfl, ?_⟩
    cases hord : (peelSort (peelSlice input).2.2).1.mapM (ordinal fs) with
    | ok ord =>
      rw [hord] at hq; simp only [pure_ok] at hq; subst hq
      exact returnItemNames F.ctx fs items hi
    | error _ =>
      rw [hord] at hq
      cases hd : (peelDistinct (peelSort (peelSlice input).2.2).2).1 with
      | none =>
        rw [hd] at hq; simp only [bind_ok, pure_ok] at hq
        obtain ⟨_, _, rfl⟩ := hq
        simp [Sql.Select.outputNames, Function.comp_def]
      | some _ =>
        rw [hd] at hq; simp only [bind_ok, pure_ok] at hq
        obtain ⟨_, _, rfl⟩ := hq
        simp [Sql.Select.outputNames, Function.comp_def]
  | case3 n hu hr =>
    intro fields q h
    simp [lowerQuery.eq_3 m n hu hr] at h

theorem lowerPlan_resultContract {m : Mapping} {p : Plan} {q : Query} (h : lowerPlan m p = .ok q) :
    ResultContract m q := checkOutput_sound q (lowerPlan_parts h).2.2

/-- Every accepted plan has the graph-declared schema, including on empty results.
Every SQL result row has that schema on every database. -/
theorem lowerPlan_schema {m : Mapping} {p : Plan} {q : Query} (h : lowerPlan m p = .ok q) :
    p.root.resultNames = some q.outputNames ∧ q.outputNames.Nodup ∧
    (∀ n ∈ q.outputNames, validOutputName n = true) ∧
    ∀ {α} [Scalar α] [DecidableEq α] (db : Tables α), ∀ o ∈ evalQuery db q,
      o.map Prod.fst = q.outputNames := by
  obtain ⟨fs, hq⟩ := (lowerPlan_parts h).2.1
  obtain ⟨hn, he⟩ := lowerQuery_declaredNames _ _ _ hq
  have contract := lowerPlan_resultContract h
  exact ⟨he ▸ hn, contract.names.1, contract.names.2, fun db => contract.rowNames db []⟩

private theorem lookupCell_append_left {α} (r extra : OutRow α) (f : String) (hf : f ∈ r.map Prod.fst) :
    lookupCell (r ++ extra) f = lookupCell r f := by
  induction r with
  | nil => cases hf
  | cons c cs ih =>
    simp only [lookupCell, List.cons_append, List.find?_cons]
    cases hb : (c.1 == f) with
    | true => rfl
    | false =>
      have hf' : f ∈ cs.map Prod.fst := by
        rcases List.mem_cons.mp hf with rfl | h'
        · simp at hb
        · exact h'
      exact ih hf'

private theorem wrap_row_eq {α} [Scalar α] [DecidableEq α] (db : Tables α)
    (fs : List String) (hnd : fs.Nodup) (r : OutRow α) (hr : r.map Prod.fst = fs) (extra : OutRow α) :
    evalItems db [[lookupCell (r ++ extra)]] [[lookupCell (r ++ extra)]] (fs.map fun f => (.col 0 0 f, f)) = r := by
  have hgo : ∀ (gs : List String) (r0 : OutRow α), gs.Nodup → r0.map Prod.fst = gs →
      (∀ f ∈ gs, lookupCell (r ++ extra) f = lookupCell r0 f) →
      evalItems db [[lookupCell (r ++ extra)]] [[lookupCell (r ++ extra)]] (gs.map fun f => (.col 0 0 f, f)) = r0 := by
    intro gs
    induction gs with
    | nil =>
      intro r0 _ hr0 _; cases r0 with | nil => rfl | cons _ _ => simp at hr0
    | cons g gs ih =>
      intro r0 hnd0 hr0 hlook
      rw [List.nodup_cons] at hnd0
      cases r0 with
      | nil => simp at hr0
      | cons c cs =>
        simp only [List.map_cons, List.cons.injEq] at hr0
        obtain ⟨hc1, hcs⟩ := hr0
        simp only [List.map_cons, evalItems, evalExpr, lookupCol, List.getElem?_cons_zero, List.cons.injEq]
        refine ⟨?_, ih cs hnd0.2 hcs (fun f hf => ?_)⟩
        · have h1 := hlook g (List.mem_cons_self ..)
          simp only [lookupCell, List.find?_cons, hc1, beq_self_eq_true] at h1
          exact Prod.ext hc1.symm h1
        · have h1 := hlook f (List.mem_cons_of_mem _ hf)
          have hne : (c.1 == f) = false := by
            apply beq_false_of_ne; intro heq; rw [hc1] at heq; exact hnd0.1 (heq ▸ hf)
          simpa [lookupCell, List.find?_cons, hne] using h1
  exact hgo fs r hnd hr (fun f hf => lookupCell_append_left r extra f (by rw [hr]; exact hf))

private theorem nodup_map_inj_on {f : β → γ} : ∀ {xs : List β}, xs.Nodup →
    (∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) → (xs.map f).Nodup
  | [], _, _ => .nil
  | x :: xs, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_inj_on hnd.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    have := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) hyx
    subst this; exact hnd.1 hy

private theorem filter_const_true (xs : List β) : xs.filter (fun _ => true) = xs :=
  List.filter_eq_self.mpr (fun _ _ => rfl)

private theorem evalItems_fst {α} [Scalar α] [DecidableEq α] (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ items : List (Sql.Expr × String), (evalItems db T grp items).map Prod.fst = items.map Prod.snd
  | [] => rfl
  | _ :: xs => by simp [evalItems, evalItems_fst db T grp xs]

/-- Bounds and uniqueness follow from the source RETURN modifiers, even for
SQL databases that do not satisfy the mapped graph's key discipline. -/
theorem lowerReturn_modifiers {m : Mapping} {fs : List String} {input : Node} {q : Query}
    (h : lowerReturn m (.graphReturn fs .rowSet input) = .ok q)
    {α} [Scalar α] [DecidableEq α] (db : Tables α) :
    ((peelDistinct (peelSort (peelSlice input).2.2).2).1.isSome = true →
      (evalQuery db q).Nodup) ∧
    (∀ n, (peelSlice input).2.1 = some n → (evalQuery db q).length ≤ n) := by
  simp only [lowerReturn, bind_ok, ensure_ok] at h
  obtain ⟨_, _, _, hnd, F, _, items, hitems, h⟩ := h
  have hnd' : fs.Nodup := of_decide_eq_true hnd
  cases hord : (peelSort (peelSlice input).2.2).1.mapM (ordinal fs) with
  | ok ord =>
    rw [hord] at h; simp only [pure_ok] at h; subst h
    constructor
    · intro hd; rw [hd]; apply evalSelect_distinct
    · intro n hn; rw [hn]; apply evalSelect_limit
  | error _ =>
    rw [hord] at h
    cases hd0 : (peelDistinct (peelSort (peelSlice input).2.2).2).1 with
    | none =>
      rw [hd0] at h; simp only [bind_ok, pure_ok] at h
      obtain ⟨⟨extra, ord⟩, _, rfl⟩ := h
      constructor
      · intro hd; simp at hd
      · intro n hn
        simp only [evalQuery, evalSelect, evalFroms, evalItem, holdsAll, orderRows_nil, window,
          Bool.false_eq_true, if_false, List.drop_zero, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append, filter_const_true, List.length_map, hn]
        exact List.length_take_le _ _
    | some ks =>
      rw [hd0] at h; simp only [bind_ok, pure_ok] at h
      obtain ⟨⟨extra, ord⟩, _, rfl⟩ := h
      constructor
      · intro _
        let qDist := Sql.Select.mk true items F.froms F.conds none [] 0 none
        let baseItems := fs.map fun f => (Sql.Expr.col 0 0 f, f)
        have hnodup0 : (evalSelect db [] qDist).Nodup := evalSelect_distinct db [] items F.froms F.conds none [] 0 none
        have hnames0 : ∀ r ∈ evalSelect db [] qDist, r.map Prod.fst = fs := by
          intro r hr
          simp only [qDist, evalSelect, orderRows_nil, window, List.drop_zero, if_true] at hr
          have hmem := mem_uniqueBy_id.mp hr
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hmem
          rw [evalItems_fst, returnItemNames F.ctx fs items hitems]
        let fProj : OutRow α → OutRow α := fun o => evalItems db [[lookupCell o]] [[lookupCell o]] baseItems
        let fLift : OutRow α → OutRow α := fun r => evalItems db [[lookupCell r]] [[lookupCell r]] (baseItems ++ extra)
        have hinv : ∀ r ∈ evalSelect db [] qDist, fProj (fLift r) = r := by
          intro r hr
          have h1 : evalItems db [[lookupCell r]] [[lookupCell r]] baseItems = r := by
            have := wrap_row_eq db fs hnd' r (hnames0 r hr) []
            simpa [baseItems] using this
          simp only [fProj, fLift, evalItems_append, h1]
          exact wrap_row_eq db fs hnd' r (hnames0 r hr) _
        have hnd1 : ((evalSelect db [] qDist).map fLift).Nodup := by
          apply nodup_map_inj_on hnodup0
          intro a ha b hb hab
          have := congrArg fProj hab
          rwa [hinv a ha, hinv b hb] at this
        have hnd2 : (window (peelSlice input).1 (peelSlice input).2.1 (orderRows ord ((evalSelect db [] qDist).map fLift))).Nodup := by
          have hs : (orderRows ord ((evalSelect db [] qDist).map fLift)).Nodup :=
            (sortBy_perm _ _).nodup_iff.mpr hnd1
          cases (peelSlice input).2.1 with
          | none => exact hs.sublist (List.drop_sublist ..)
          | some n => exact hs.sublist ((List.take_sublist ..).trans (List.drop_sublist ..))
        have hsub : ∀ o ∈ window (peelSlice input).1 (peelSlice input).2.1 (orderRows ord ((evalSelect db [] qDist).map fLift)),
            ∃ r ∈ evalSelect db [] qDist, o = fLift r := by
          intro o ho
          have hm1 : o ∈ orderRows ord ((evalSelect db [] qDist).map fLift) := by
            cases hl : (peelSlice input).2.1 with
            | none => simp [window, hl] at ho; exact List.mem_of_mem_drop ho
            | some n => simp [window, hl] at ho; exact List.mem_of_mem_drop (List.mem_of_mem_take ho)
          have hm2 : o ∈ (evalSelect db [] qDist).map fLift := (sortBy_perm _ _).mem_iff.mp hm1
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm2
          exact ⟨r, hr, rfl⟩
        have hnd3 : ((window (peelSlice input).1 (peelSlice input).2.1 (orderRows ord ((evalSelect db [] qDist).map fLift))).map fProj).Nodup := by
          apply nodup_map_inj_on hnd2
          intro x hx y hy hxy
          obtain ⟨rx, hrx, rfl⟩ := hsub x hx
          obtain ⟨ry, hry, rfl⟩ := hsub y hy
          rw [hinv rx hrx, hinv ry hry] at hxy
          rw [hxy]
        simpa [evalQuery, evalSelect, evalFroms, evalItem, holdsAll, orderRows_nil, window,
          filter_const_true, Function.comp_def, qDist, baseItems, fProj, fLift] using hnd3
      · intro n hn
        simp only [evalQuery, evalSelect, evalFroms, evalItem, holdsAll, orderRows_nil, window,
          Bool.false_eq_true, if_false, List.drop_zero, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append, filter_const_true, List.length_map, hn]
        exact List.length_take_le _ _

/-- Successful Graph IR lowering preserves the declared columns and results. -/
theorem compile_verified {req : Request} {q : Query} (h : compile req = .ok q) :
    ResultContract req.mapping q ∧ req.plan.root.resultNames = some q.outputNames ∧
      ∀ {α} [Scalar α] [DecidableEq α] (db : Tables α), ValidDb req.mapping db →
        run (graphOf req.mapping db) req.plan = some ((evalQuery db q).map outS) :=
  ⟨lowerPlan_resultContract h, (lowerPlan_schema h).1, fun _ hv => lowerPlan_correct hv _ _ h⟩

end CypherLean
