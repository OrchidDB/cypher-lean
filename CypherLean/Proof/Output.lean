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
    obtain ⟨_, _, _, _, F, _, items, hi, _, _, rfl⟩ := hq
    exact ⟨rfl, returnItemNames F.ctx fs items hi⟩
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

/-- Bounds and uniqueness follow from the source RETURN modifiers, even for
SQL databases that do not satisfy the mapped graph's key discipline. -/
theorem lowerReturn_modifiers {m : Mapping} {fs : List String} {input : Node} {q : Query}
    (h : lowerReturn m (.graphReturn fs .rowSet input) = .ok q)
    {α} [Scalar α] [DecidableEq α] (db : Tables α) :
    ((peelDistinct (peelSort (peelSlice input).2.2).2).1.isSome = true →
      (evalQuery db q).Nodup) ∧
    (∀ n, (peelSlice input).2.1 = some n → (evalQuery db q).length ≤ n) := by
  simp only [lowerReturn, bind_ok, pure_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  constructor
  · intro hd
    rw [hd]
    apply evalSelect_distinct
  · intro n hn
    rw [hn]
    apply evalSelect_limit

/-- Successful Graph IR lowering preserves the declared columns and results. -/
theorem compile_verified {req : Request} {q : Query} (h : compile req = .ok q) :
    ResultContract req.mapping q ∧ req.plan.root.resultNames = some q.outputNames ∧
      ∀ {α} [Scalar α] [DecidableEq α] (db : Tables α), ValidDb req.mapping db →
        run (graphOf req.mapping db) req.plan = some ((evalQuery db q).map outS) :=
  ⟨lowerPlan_resultContract h, (lowerPlan_schema h).1, fun _ hv => lowerPlan_correct hv _ _ h⟩

end CypherLean
