import CypherLean.Optimize.RecTrailReduce
import CypherLean.Proof.Scope
import CypherLean.Proof.WellFormed
import CypherLean.Output

/-!
# Formally Verified Recursive Predicate Pushdown Across the Fixed-Point Boundary

When an unbounded variable-length traversal (`*1..`, `*0..`, `*min..`) is lowered to
`Sql.Item.recTrail` (`LATERAL (WITH RECURSIVE ...)`), outer `WHERE` predicates on the
target node initially sit *outside* the fixed point.

Whenever the relational mapping guarantees that a key coordinate `idx` is preserved
across every edge — i.e., `near[idx] = far[idx]` (such as a shared partition/tenant key
column in a composite key `(tenant, id)`) — an outer equality predicate

```sql
target."t.<key_idx>" = rhs    (or  rhs = target."t.<key_idx>")
```

is **provably invariant across every hop of the recursion**. `recPushdown` pushes such
predicates across the `WITH RECURSIVE` boundary into `recTrail.keyFilters`, where they
filter:
1. the base case (`srcKey[idx] = rhs`, short-circuiting the recursion immediately when false),
2. the mapped edge table scan (`_e.<near[idx]> = rhs`) at every recursive step, and
3. the mapped target table scan (`_t.<targetKey[idx]> = rhs`) at every recursive step,

and removes the redundant conjunct from the outer `WHERE`.

Soundness (`recPushdown_sound`) is proved for every `Scalar` and every database `db`
(exact row-for-row equality, preserving multiplicities, NULLs, and order), reusing
`recTrailStep_gt_avail` from `RecTrailReduce.lean` to justify shrinking the fixed-point
iteration bound from `edges.length` to `edges'.length`.
-/

namespace CypherLean.Sql

open CypherLean CypherLean.Optimize

set_option linter.unusedSectionVars false

/-! ## Part 1: Fixed-Point Invariance & Pushdown Theorems for `recTrail` -/

section CoreProof
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem isTrue_cmpCell_eq_iff (a b : Option α) :
    isTrue (cmpCell .eq a b) = true ↔ ∃ x, a = some x ∧ b = some x := by
  cases a with
  | none => simp [cmpCell, isTrue, truthOf]
  | some x =>
    cases b with
    | none => simp [cmpCell, isTrue, truthOf]
    | some y =>
      simp only [cmpCell, cmpVal, isTrue, truthOf, Option.bind, Scalar.truth_ofBool,
        beq_iff_eq, Option.some.injEq, decide_eq_true_eq]
      constructor
      · intro h; subst h; exact ⟨x, rfl, rfl⟩
      · rintro ⟨z, h1, h2⟩; cases h1; cases h2; rfl

private theorem isTrue_cmpCell_eq_comm (a b : Option α) :
    isTrue (cmpCell .eq a b) = isTrue (cmpCell .eq b a) := by
  cases h1 : isTrue (cmpCell .eq a b) with
  | true =>
    obtain ⟨x, ha, hb⟩ := (isTrue_cmpCell_eq_iff a b).mp h1
    symm; exact (isTrue_cmpCell_eq_iff b a).mpr ⟨x, hb, ha⟩
  | false =>
    cases h2 : isTrue (cmpCell .eq b a) with
    | false => rfl
    | true =>
      obtain ⟨x, hb, ha⟩ := (isTrue_cmpCell_eq_iff b a).mp h2
      have := (isTrue_cmpCell_eq_iff a b).mpr ⟨x, ha, hb⟩
      rw [h1] at this; cases this

private theorem keyEq_getElem?_eq {xs ys : List (Option α)} {idx : Nat} {a b : Option α}
    (h : keyEq xs ys = true) (hx : xs[idx]? = some a) (hy : ys[idx]? = some b) :
    a = b ∧ a.isSome = true := by
  obtain ⟨rfl, hsome⟩ := (keyEq_eq_iff xs ys).mp h
  rw [hx] at hy; cases hy
  exact ⟨rfl, hsome a (List.mem_of_getElem? hx)⟩

private theorem outRow_tCol (tr : Row α) (tCol : String) :
    (fun c : String => match c.data with | 't' :: '.' :: rest => tr ⟨rest⟩ | _ => none)
      ("t." ++ tCol) = tr tCol := by
  have hd : ("t." ++ tCol).data = 't' :: '.' :: tCol.data := by
    simp [String.data_append]
  dsimp only
  rw [hd]
  cases tCol; rfl

private theorem getElem?_join_of_some {xs : List (Option α)} {idx : Nat} {a : Option α}
    (h : xs[idx]? = some a) : xs[idx]?.join = a := by
  rw [h]; rfl

private theorem keyEq_join_eq {xs ys : List (Option α)} {idx : Nat} {a : Option α}
    (h : keyEq xs ys = true) (hy : ys[idx]? = some a) :
    xs[idx]?.join = a := by
  obtain ⟨rfl, _⟩ := (keyEq_eq_iff xs ys).mp h
  exact getElem?_join_of_some hy

/-- **Key Invariance of `recTrailStep`**: when `near[idx] = far[idx] = eCol` and
`targetKey[idx] = tCol`, every row produced by `recTrailStep` at depth `k ≥ 1` has
column `"t." ++ tCol` equal to `curKey[idx]?.join`. -/
theorem recTrailStep_key_invariant (edges targets : List (Row α))
    (near far edgeId targetKey : List String) (idx : Nat) (eCol tCol : String)
    (hnear : near[idx]? = some eCol) (hfar : far[idx]? = some eCol)
    (htk : targetKey[idx]? = some tCol) :
    ∀ (k : Nat) (curKey : List (Option α)) (usedIds : List (List (Option α))) (out : Row α),
      out ∈ recTrailStep edges targets near far edgeId targetKey k curKey usedIds →
      out ("t." ++ tCol) = curKey[idx]?.join
  | 0, _, _, _, h => by simp [recTrailStep] at h
  | 1, curKey, usedIds, out, h => by
    simp only [recTrailStep, List.mem_flatMap] at h
    obtain ⟨er, _, her⟩ := h
    split at her
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [List.mem_map, List.mem_filter] at her
      obtain ⟨tr, ⟨_, hfarEq⟩, rfl⟩ := her
      have hd : ("t." ++ tCol).data = 't' :: '.' :: tCol.data := by simp [String.data_append]
      dsimp only
      rw [hd]
      have h1 : (near.map er)[idx]? = some (er eCol) := by simp [hnear]
      have h2 : (far.map er)[idx]? = some (er eCol) := by simp [hfar]
      have h3 : (targetKey.map tr)[idx]? = some (tr tCol) := by simp [htk]
      have hc := keyEq_join_eq hcond.1 h1
      have ⟨hft, _⟩ := keyEq_getElem?_eq hfarEq h2 h3
      cases tCol; dsimp only; rw [hc, hft]; rfl
    · simp at her
  | k + 2, curKey, usedIds, out, h => by
    simp only [recTrailStep, List.mem_flatMap] at h
    obtain ⟨er, _, her⟩ := h
    split at her
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      simp only [List.mem_flatMap, List.mem_filter] at her
      obtain ⟨tr, ⟨_, hfarEq⟩, hout⟩ := her
      have ih := recTrailStep_key_invariant edges targets near far edgeId targetKey idx eCol tCol
        hnear hfar htk (k + 1) (targetKey.map tr) (usedIds ++ [edgeId.map er]) out hout
      have h1 : (near.map er)[idx]? = some (er eCol) := by simp [hnear]
      have h2 : (far.map er)[idx]? = some (er eCol) := by simp [hfar]
      have h3 : (targetKey.map tr)[idx]? = some (tr tCol) := by simp [htk]
      have hc := keyEq_join_eq hcond.1 h1
      have ⟨hft, _⟩ := keyEq_getElem?_eq hfarEq h2 h3
      rw [ih, getElem?_join_of_some h3, ← hft, hc]
    · simp at her

private theorem flatMap_filter_eq {β γ : Type} (p : β → Bool) (f : β → List γ) :
    ∀ xs : List β, (∀ x ∈ xs, f x ≠ [] → p x = true) →
      (xs.filter p).flatMap f = xs.flatMap f
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, List.flatMap_cons]
    cases hp : p x with
    | true =>
      simp only [↓reduceIte, List.flatMap_cons]
      rw [flatMap_filter_eq p f xs (fun y hy => h y (List.mem_cons_of_mem x hy))]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnil : f x = [] := by
        cases hfx : f x with
        | nil => rfl
        | cons _ _ =>
          have := h x (List.mem_cons_self ..) (by rw [hfx]; exact List.cons_ne_nil _ _)
          rw [hp] at this; cases this
      rw [hnil, List.nil_append]
      exact flatMap_filter_eq p f xs (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem filter_filter_eq {β : Type} (p q : β → Bool) :
    ∀ xs : List β, (∀ x ∈ xs, q x = true → p x = true) →
      (xs.filter p).filter q = xs.filter q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons]
    cases hq : q x with
    | true =>
      have hp := h x (List.mem_cons_self ..) hq
      simp only [hp, hq, ↓reduceIte, List.filter_cons]
      rw [filter_filter_eq p q xs (fun y hy => h y (List.mem_cons_of_mem x hy))]
    | false =>
      cases hp : p x with
      | true =>
        simp only [↓reduceIte, List.filter_cons, hq, Bool.false_eq_true]
        exact filter_filter_eq p q xs (fun y hy => h y (List.mem_cons_of_mem x hy))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact filter_filter_eq p q xs (fun y hy => h y (List.mem_cons_of_mem x hy))

/-- **Fixed-Point Step Pushdown**: when `near[idx] = far[idx] = eCol`, `targetKey[idx] = tCol`,
and `curKey[idx] = v`, filtering `edges` by `er eCol = v` and `targets` by `tr tCol = v`
leaves `recTrailStep` completely unchanged at every depth `k`. -/
theorem recTrailStep_filter_eq_of_match (edges targets : List (Row α))
    (near far edgeId targetKey : List String) (idx : Nat) (eCol tCol : String) (v : Option α)
    (hnear : near[idx]? = some eCol) (hfar : far[idx]? = some eCol)
    (htk : targetKey[idx]? = some tCol) :
    ∀ (k : Nat) (curKey : List (Option α)) (usedIds : List (List (Option α))),
      isTrue (cmpCell .eq (curKey[idx]?.join) v) = true →
      recTrailStep
        (edges.filter fun er => isTrue (cmpCell .eq (er eCol) v))
        (targets.filter fun tr => isTrue (cmpCell .eq (tr tCol) v))
        near far edgeId targetKey k curKey usedIds =
      recTrailStep edges targets near far edgeId targetKey k curKey usedIds
  | 0, _, _, _ => rfl
  | 1, curKey, usedIds, hmatch => by
    simp only [recTrailStep]
    rw [flatMap_filter_eq]
    · apply List.flatMap_congr_mem; intro er _
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have h1 : (near.map er)[idx]? = some (er eCol) := by simp [hnear]
        have h2 : (far.map er)[idx]? = some (er eCol) := by simp [hfar]
        have her_eq : er eCol = curKey[idx]?.join := (keyEq_join_eq hcond.1 h1).symm
        congr 1
        apply filter_filter_eq
        intro tr _ hfarEq
        have h3 : (targetKey.map tr)[idx]? = some (tr tCol) := by simp [htk]
        have ⟨hft, _⟩ := keyEq_getElem?_eq hfarEq h2 h3
        rw [← hft, her_eq]; exact hmatch
      · rfl
    · intro er _ hne
      split at hne
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have h1 : (near.map er)[idx]? = some (er eCol) := by simp [hnear]
        rw [← keyEq_join_eq hcond.1 h1]; exact hmatch
      · exact absurd rfl hne
  | k + 2, curKey, usedIds, hmatch => by
    simp only [recTrailStep]
    rw [flatMap_filter_eq]
    · apply List.flatMap_congr_mem; intro er _
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have h1 : (near.map er)[idx]? = some (er eCol) := by simp [hnear]
        have h2 : (far.map er)[idx]? = some (er eCol) := by simp [hfar]
        have her_eq : er eCol = curKey[idx]?.join := (keyEq_join_eq hcond.1 h1).symm
        have htfilt : (targets.filter fun tr => isTrue (cmpCell .eq (tr tCol) v)).filter
            (fun tr => keyEq (far.map er) (targetKey.map tr)) =
            targets.filter (fun tr => keyEq (far.map er) (targetKey.map tr)) := by
          apply filter_filter_eq
          intro tr _ hfarEq
          have h3 : (targetKey.map tr)[idx]? = some (tr tCol) := by simp [htk]
          have ⟨hft, _⟩ := keyEq_getElem?_eq hfarEq h2 h3
          rw [← hft, her_eq]; exact hmatch
        rw [htfilt]
        apply List.flatMap_congr_mem; intro tr htr
        simp only [List.mem_filter] at htr
        have h3 : (targetKey.map tr)[idx]? = some (tr tCol) := by simp [htk]
        have ⟨hft, _⟩ := keyEq_getElem?_eq htr.2 h2 h3
        have hnext : isTrue (cmpCell .eq ((targetKey.map tr)[idx]?.join) v) = true := by
          rw [getElem?_join_of_some h3, ← hft, her_eq]; exact hmatch
        exact recTrailStep_filter_eq_of_match edges targets near far edgeId targetKey idx eCol tCol v
          hnear hfar htk (k + 1) (targetKey.map tr) (usedIds ++ [edgeId.map er]) hnext
      · rfl
    · intro er _ hne
      split at hne
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have h1 : (near.map er)[idx]? = some (er eCol) := by simp [hnear]
        rw [← keyEq_join_eq hcond.1 h1]; exact hmatch
      · exact absurd rfl hne
where
  List.flatMap_congr_mem {β γ : Type} {xs : List β} {f g : β → List γ}
      (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem filter_flatMap_eq {β γ : Type} (p : γ → Bool) (f : β → List γ) (xs : List β) :
    (xs.flatMap f).filter p = xs.flatMap (fun x => (f x).filter p) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons, List.filter_append, ih]

/-- **Fixed-Point Boundary Pushdown for `evalRecTrail`**:
filtering the output of `evalRecTrail` by `row ("t." ++ tCol) = v` is identically equal
to checking `srcKey[idx] = v` at the base case and running `evalRecTrail` on the
filtered mapped tables `edges'` and `targets'` (including the shrunk iteration bound
`edges'.length`, justified via `recTrailStep_gt_avail`). -/
theorem evalRecTrail_filter_pushdown (edges targets : List (Row α))
    (near far edgeId targetKey : List String) (minDepth : Nat)
    (srcKey : List (Option α)) (srcRow : OutRow α) (priorIds : List (List (Option α)))
    (idx : Nat) (eCol tCol : String) (v : Option α)
    (hnear : near[idx]? = some eCol) (hfar : far[idx]? = some eCol)
    (htk : targetKey[idx]? = some tCol)
    (hbase : minDepth = 0 → lookupCell srcRow ("t." ++ tCol) = srcKey[idx]?.join) :
    (evalRecTrail edges targets near far edgeId targetKey minDepth srcKey srcRow priorIds).filter
      (fun row => isTrue (cmpCell .eq (row ("t." ++ tCol)) v)) =
    if isTrue (cmpCell .eq (srcKey[idx]?.join) v) then
      evalRecTrail
        (edges.filter fun er => isTrue (cmpCell .eq (er eCol) v))
        (targets.filter fun tr => isTrue (cmpCell .eq (tr tCol) v))
        near far edgeId targetKey minDepth srcKey srcRow priorIds
    else [] := by
  unfold evalRecTrail
  by_cases hbad : (srcKey.any Option.isNone || srcKey.isEmpty) = true
  · simp [hbad]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    let edges' := edges.filter fun er => isTrue (cmpCell .eq (er eCol) v)
    let targets' := targets.filter fun tr => isTrue (cmpCell .eq (tr tCol) v)
    cases hmatch : isTrue (cmpCell .eq (srcKey[idx]?.join) v) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [filter_flatMap_eq, List.flatMap_eq_nil_iff]
      intro k hk
      cases k with
      | zero =>
        have hmin0 : minDepth = 0 := by
          simp only [List.mem_range'] at hk
          obtain ⟨_, _, h0⟩ := hk; omega
        simp only [List.filter_cons, List.filter_nil, hbase hmin0, hmatch, Bool.false_eq_true, ↓reduceIte]
      | succ k' =>
        rw [List.filter_eq_nil_iff]
        intro out hout
        have hinv := recTrailStep_key_invariant edges targets near far edgeId targetKey idx eCol tCol
          hnear hfar htk (k' + 1) srcKey priorIds out hout
        rw [hinv, hmatch]; decide
    | true =>
      simp only [↓reduceIte]
      -- First, every row produced by `evalRecTrail` already satisfies `row ("t." ++ tCol) = v`.
      have hkeep : ∀ k ∈ List.range' minDepth (edges.length + 1 - minDepth),
          (match k with
            | 0 => [lookupCell srcRow]
            | k' + 1 => recTrailStep edges targets near far edgeId targetKey (k' + 1) srcKey priorIds).filter
            (fun row => isTrue (cmpCell .eq (row ("t." ++ tCol)) v)) =
          match k with
            | 0 => [lookupCell srcRow]
            | k' + 1 => recTrailStep edges' targets' near far edgeId targetKey (k' + 1) srcKey priorIds := by
        intro k hk
        cases k with
        | zero =>
          have hmin0 : minDepth = 0 := by
            simp only [List.mem_range'] at hk
            obtain ⟨_, _, h0⟩ := hk; omega
          simp only [List.filter_cons, List.filter_nil, hbase hmin0, hmatch, ↓reduceIte]
        | succ k' =>
          have hfilt_self : (recTrailStep edges targets near far edgeId targetKey (k' + 1) srcKey priorIds).filter
              (fun row => isTrue (cmpCell .eq (row ("t." ++ tCol)) v)) =
              recTrailStep edges targets near far edgeId targetKey (k' + 1) srcKey priorIds := by
            rw [List.filter_eq_self]
            intro out hout
            have hinv := recTrailStep_key_invariant edges targets near far edgeId targetKey idx eCol tCol
              hnear hfar htk (k' + 1) srcKey priorIds out hout
            rw [hinv]; exact hmatch
          rw [hfilt_self]
          exact (recTrailStep_filter_eq_of_match edges targets near far edgeId targetKey idx eCol tCol v
            hnear hfar htk (k' + 1) srcKey priorIds hmatch).symm
      rw [filter_flatMap_eq]
      have hcongr_aux : ∀ (l : List Nat) (f g : Nat → List (Row α)),
          (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g := by
        intro l f g hfg
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.flatMap_cons, hfg x (List.mem_cons_self ..),
            ih (fun y hy => hfg y (List.mem_cons_of_mem x hy))]
      refine (hcongr_aux _ _ _ hkeep).trans ?_
      -- Now shrink the depth range from `edges.length` to `edges'.length` using `recTrailStep_gt_avail`.
      have hle : edges'.length ≤ edges.length := List.length_filter_le _ _
      have hsplit : edges.length + 1 - minDepth =
          (edges'.length + 1 - minDepth) + ((edges.length + 1 - minDepth) - (edges'.length + 1 - minDepth)) := by
        omega
      rw [hsplit, ← List.range'_append, List.flatMap_append]
      have htail_nil : (List.range' (minDepth + 1 * (edges'.length + 1 - minDepth))
          ((edges.length + 1 - minDepth) - (edges'.length + 1 - minDepth))).flatMap
          (fun k => match k with
            | 0 => [lookupCell srcRow]
            | k' + 1 => recTrailStep edges' targets' near far edgeId targetKey (k' + 1) srcKey priorIds) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro k hk
        simp only [List.mem_range', Nat.one_mul] at hk
        cases k with
        | zero => omega
        | succ k' =>
          apply recTrailStep_gt_avail
          have hav : availEdges edges' edgeId priorIds ≤ edges'.length := List.length_filter_le _ _
          omega
      rw [htail_nil, List.append_nil]
      rfl

/-- Adding one invariant key filter `(idx, v)` to `evalRecTrailKeyFiltered` is identically
equal to filtering its output by `row ("t." ++ tCol) = v`. -/
theorem evalRecTrailKeyFiltered_snoc (edges targets : List (Row α))
    (near far edgeId targetKey : List String) (minDepth : Nat)
    (srcKey : List (Option α)) (srcRow : OutRow α) (priorIds : List (List (Option α)))
    (keyVals : List (Nat × Option α))
    (idx : Nat) (eCol tCol : String) (v : Option α)
    (hnear : near[idx]? = some eCol) (hfar : far[idx]? = some eCol)
    (htk : targetKey[idx]? = some tCol)
    (hbase : minDepth = 0 → lookupCell srcRow ("t." ++ tCol) = srcKey[idx]?.join) :
    (evalRecTrailKeyFiltered edges targets near far edgeId targetKey minDepth srcKey srcRow priorIds keyVals).filter
      (fun row => isTrue (cmpCell .eq (row ("t." ++ tCol)) v)) =
    evalRecTrailKeyFiltered edges targets near far edgeId targetKey minDepth srcKey srcRow priorIds
      (keyVals ++ [(idx, v)]) := by
  unfold evalRecTrailKeyFiltered
  have hne : (keyVals ++ [(idx, v)]).isEmpty = false := by
    cases keyVals <;> rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  cases keyVals with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append, List.all_cons, List.all_nil,
      Bool.and_true, hnear, htk]
    rw [evalRecTrail_filter_pushdown edges targets near far edgeId targetKey minDepth srcKey srcRow priorIds
      idx eCol tCol v hnear hfar htk hbase]
    cases isTrue (cmpCell .eq (srcKey[idx]?.join) v) <;> rfl
  | cons kv rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hall_app : ∀ {β : Type} (p : β → Bool) (xs : List β) (y : β),
        (xs ++ [y]).all p = (xs.all p && p y) := by
      intro β p xs y; simp
    rw [hall_app]
    cases hbase0 : ((kv :: rest).all fun x => isTrue (cmpCell .eq (srcKey[x.1]?.join) x.2)) with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Bool.false_and]
      rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      rw [evalRecTrail_filter_pushdown _ _ near far edgeId targetKey minDepth srcKey srcRow priorIds
        idx eCol tCol v hnear hfar htk hbase]
      cases hmatch : isTrue (cmpCell .eq (srcKey[idx]?.join) v) with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        congr 1
        · rw [List.filter_filter]; congr 1; funext er; rw [hall_app]; dsimp only; rw [hnear, Bool.and_comm]
        · rw [List.filter_filter]; congr 1; funext tr; rw [hall_app]; dsimp only; rw [htk, Bool.and_comm]

end CoreProof

/-! ## Part 2: Expression Independence & Outer `WHERE` Extraction -/

mutual
/-- `true` iff `e` contains no subqueries (`exists`/`sub`) and every column reference
`(l, p)` satisfies `l < lvl ∨ (l = lvl ∧ p < pos)`. -/
def Expr.noPosFrom (lvl pos : Nat) : Expr → Bool
  | .col l p _ => decide (l < lvl) || (l == lvl && decide (p < pos))
  | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.noPosFrom lvl pos && b.noPosFrom lvl pos
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => a.noPosFrom lvl pos
  | .caseWhen arms d => armsNoPosFrom lvl pos arms && d.noPosFrom lvl pos
  | .array xs | .fn _ xs => exprsNoPosFrom lvl pos xs
  | .exists _ | .sub _ => false

def armsNoPosFrom (lvl pos : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.noPosFrom lvl pos && v.noPosFrom lvl pos && armsNoPosFrom lvl pos rest

def exprsNoPosFrom (lvl pos : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => e.noPosFrom lvl pos && exprsNoPosFrom lvl pos rest
end

section NoPosFromProof
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem lookupCol_append_right (S : Stack α) (lv ext : Level α) (l p : Nat) (c : String)
    (h : (decide (l < S.length) || (l == S.length && decide (p < lv.length))) = true) :
    lookupCol (S ++ [lv ++ ext]) l p c = lookupCol (S ++ [lv]) l p c := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  unfold lookupCol
  rcases h with hlt | ⟨rfl, hplt⟩
  · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
    rw [List.getElem?_append_left hplt]

private theorem evalExpr_noPosFrom_aux (db : Tables α) (S : Stack α) (lv ext : Level α) :
    ∀ n,
    (∀ e : Expr, sizeOf e ≤ n → e.noPosFrom S.length lv.length = true →
      evalExpr db (S ++ [lv ++ ext]) [] e = evalExpr db (S ++ [lv]) [] e) ∧
    (∀ arms : List (Expr × Expr), sizeOf arms ≤ n → armsNoPosFrom S.length lv.length arms = true →
      evalArms db (S ++ [lv ++ ext]) [] arms = evalArms db (S ++ [lv]) [] arms) ∧
    (∀ es : List Expr, sizeOf es ≤ n → exprsNoPosFrom S.length lv.length es = true →
      evalValues db (S ++ [lv ++ ext]) [] es = evalValues db (S ++ [lv]) [] es)
  | 0 => ⟨fun e h => by cases e <;> simp at h,
          fun a h => by cases a <;> simp at h,
          fun es h => by cases es <;> simp at h⟩
  | n + 1 => by
    obtain ⟨ihE, ihA, ihV⟩ := evalExpr_noPosFrom_aux db S lv ext n
    refine ⟨?_, ?_, ?_⟩
    · intro e hsz hnp
      cases e with
      | col l p c =>
        simp only [Expr.noPosFrom] at hnp
        exact lookupCol_append_right S lv ext l p c hnp
      | lit _ | countStar => rfl
      | cmp op a b =>
        simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
        simp only [evalExpr, ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2]
      | arith op a b =>
        simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
        simp only [evalExpr, ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2]
      | and a b =>
        simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
        simp only [evalExpr, ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2]
      | or a b =>
        simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
        simp only [evalExpr, ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2]
      | strPred op a b =>
        simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
        simp only [evalExpr, ihE a (by simp at hsz; omega) hnp.1, ihE b (by simp at hsz; omega) hnp.2]
      | not a =>
        simp only [Expr.noPosFrom] at hnp
        simp only [evalExpr, ihE a (by simp at hsz; omega) hnp]
      | isNull a =>
        simp only [Expr.noPosFrom] at hnp
        simp only [evalExpr, ihE a (by simp at hsz; omega) hnp]
      | isNotNull a =>
        simp only [Expr.noPosFrom] at hnp
        simp only [evalExpr, ihE a (by simp at hsz; omega) hnp]
      | size a =>
        simp only [Expr.noPosFrom] at hnp
        simp only [evalExpr, ihE a (by simp at hsz; omega) hnp]
      | abs a =>
        simp only [Expr.noPosFrom] at hnp
        simp only [evalExpr, ihE a (by simp at hsz; omega) hnp]
      | agg _ _ => rfl
      | caseWhen arms d =>
        simp only [Expr.noPosFrom, Bool.and_eq_true] at hnp
        simp only [evalExpr, ihA arms (by simp at hsz; omega) hnp.1, ihE d (by simp at hsz; omega) hnp.2]
      | array xs =>
        simp only [Expr.noPosFrom] at hnp
        simp only [evalExpr, ihV xs (by simp at hsz; omega) hnp]
      | fn name xs =>
        simp only [Expr.noPosFrom] at hnp
        simp only [evalExpr, ihV xs (by simp at hsz; omega) hnp]
      | «exists» _ => simp [Expr.noPosFrom] at hnp
      | sub _ => simp [Expr.noPosFrom] at hnp
    · intro arms hsz hnp
      cases arms with
      | nil => rfl
      | cons p rest =>
        cases p with | mk c v =>
        simp only [armsNoPosFrom, Bool.and_eq_true] at hnp
        simp only [evalArms, ihE c (by simp at hsz; omega) hnp.1.1,
          ihE v (by simp at hsz; omega) hnp.1.2, ihA rest (by simp at hsz; omega) hnp.2]
    · intro es hsz hnp
      cases es with
      | nil => rfl
      | cons e rest =>
        simp only [exprsNoPosFrom, Bool.and_eq_true] at hnp
        simp only [evalValues, ihE e (by simp at hsz; omega) hnp.1,
          ihV rest (by simp at hsz; omega) hnp.2]

theorem evalExpr_noPosFrom (db : Tables α) (S : Stack α) (lv ext : Level α) (e : Expr)
    (h : e.noPosFrom S.length lv.length = true) :
    evalExpr db (S ++ [lv ++ ext]) [] e = evalExpr db (S ++ [lv]) [] e :=
  (evalExpr_noPosFrom_aux db S lv ext (sizeOf e)).1 e (Nat.le_refl _) h

end NoPosFromProof

/-- Decidable syntactic equality for `.col` expressions (used for the `minDepth = 0` base check). -/
def colExprEq : Expr → Expr → Bool
  | .col l1 p1 c1, .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2
  | _, _ => false

theorem colExprEq_eq {e1 e2 : Expr} (h : colExprEq e1 e2 = true) : e1 = e2 := by
  cases e1 <;> cases e2 <;> simp [colExprEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

/-- Check if an outer `WHERE` conjunct `cond` is a pushable invariant key equality for
a `recTrail` item at `(lvl, pos)`. Returns `some (idx, rhs)` when `cond` is
`col lvl pos ("t." ++ tk[idx]) = rhs` (or symmetric), `near[idx] = far[idx]`,
`rhs.noPosFrom lvl pos`, and (if `minD = 0`) `sc` binds `"t." ++ tk[idx]` to `sk[idx]`. -/
def matchRecKeyCond (lvl pos : Nat) (near far tk : List String) (minD : Nat)
    (sk : List Expr) (sc : List (String × Expr)) (cond : Expr) : Option (Nat × Expr) :=
  let tryPair (lhs rhs : Expr) : Option (Nat × Expr) :=
    match lhs with
    | .col l p col =>
      if l == lvl && p == pos && rhs.noPosFrom lvl pos then
        match col.data with
        | 't' :: '.' :: rest =>
          let tCol : String := ⟨rest⟩
          match tk.findIdx? (· == tCol) with
          | some idx =>
            match near[idx]?, far[idx]?, sk[idx]? with
            | some eCol1, some eCol2, some skExpr =>
              if eCol1 == eCol2 then
                let baseOk :=
                  if minD == 0 then
                    match sc.find? (·.1 == col) with
                    | some (_, e) => colExprEq e skExpr
                    | none => false
                  else true
                if baseOk then some (idx, rhs) else none
              else none
            | _, _, _ => none
          | none => none
        | _ => none
      else none
    | _ => none
  match cond with
  | .cmp .eq a b =>
    match tryPair a b with
    | some res => some res
    | none => tryPair b a
  | _ => none

/-! ## Part 3: Partitioning Outer `WHERE` Conjuncts & Rewriting `From` / `Select` -/

/-- Partition `filter` into `(pushedKeyFilters, remainingFilter)` for a `recTrail` at `(lvl, pos)`. -/
def extractRecKeyFilters (lvl pos : Nat) (near far tk : List String) (minD : Nat)
    (sk : List Expr) (sc : List (String × Expr)) :
    List Expr → List (Nat × Expr) × List Expr
  | [] => ([], [])
  | c :: rest =>
    let (kf, rem) := extractRecKeyFilters lvl pos near far tk minD sk sc rest
    match matchRecKeyCond lvl pos near far tk minD sk sc c with
    | some p => (p :: kf, rem)
    | none => (kf, c :: rem)

/-- Scan `froms` left-to-right, pushing invariant key filters from `filter` into any
`.item (.recTrail ...)` entry. -/
def pushRecFroms (lvl pos : Nat) : List From → List Expr → List From × List Expr
  | [], filter => ([], filter)
  | .item (.recTrail et near far eid tt tk tc minD sk sc prior kf) :: rest, filter =>
    let (pushed, rem1) := extractRecKeyFilters lvl pos near far tk minD sk sc filter
    let (rest', rem2) := pushRecFroms lvl (pos + 1) rest rem1
    (.item (.recTrail et near far eid tt tk tc minD sk sc prior (kf ++ pushed)) :: rest', rem2)
  | f :: rest, filter =>
    let (rest', rem) := pushRecFroms lvl (pos + f.width) rest filter
    (f :: rest', rem)

mutual
/-- Recursively push invariant key filters across `WITH RECURSIVE` (`recTrail`) boundaries
in `q` and all nested `.derived`/`.lateral` subqueries and `UNION ALL` branches. -/
def Select.recPushdown (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let froms1 := fromsRecPushdown lvl froms
    let (froms2, filter2) := pushRecFroms lvl 0 froms1 filter
    .mk d items froms2 filter2 grp ord off lim
  | .unionAll names a b => .unionAll names (a.recPushdown lvl) (b.recPushdown lvl)

def Item.recPushdown (lvl : Nat) : Item → Item
  | .derived q => .derived (q.recPushdown lvl)
  | .lateral q => .lateral (q.recPushdown (lvl + 1))
  | i => i

def itemListRecPushdown (lvl : Nat) : List Item → List Item
  | [] => []
  | i :: rest => i.recPushdown lvl :: itemListRecPushdown lvl rest

def fromsRecPushdown (lvl : Nat) : List From → List From
  | [] => []
  | .item i :: rest => .item (i.recPushdown lvl) :: fromsRecPushdown lvl rest
  | .leftJoin is on :: rest => .leftJoin (itemListRecPushdown lvl is) on :: fromsRecPushdown lvl rest
end

/-- Top-level recursive predicate pushdown pass. -/
def recPushdown (q : Query) : Query := q.recPushdown 0

/-! ## Part 4: Soundness Proof (`recPushdown_sound`) -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalFroms_append (db : Tables α) (S : Stack α) (fs1 fs2 : List From) (acc : List (Level α)) :
    evalFroms db S (fs1 ++ fs2) acc = evalFroms db S fs2 (evalFroms db S fs1 acc) := by
  induction fs1 generalizing acc with
  | nil => rfl
  | cons f rest ih =>
    cases f <;> simp only [List.cons_append, evalFroms] <;> exact ih _

private theorem crossItems_flatMap (db : Tables α) (S : Stack α) (is : List Item)
    {β : Type} (xs : List β) (f : β → List (Level α)) :
    crossItems db S is (xs.flatMap f) = xs.flatMap (fun x => crossItems db S is (f x)) := by
  induction is generalizing xs f with
  | nil => rfl
  | cons i rest ih =>
    simp only [crossItems]
    have h1 : (xs.flatMap f).flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) =
        xs.flatMap (fun x => (f x).flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row])) := by
      induction xs with
      | nil => rfl
      | cons x r ihx => simp only [List.flatMap_cons, List.flatMap_append, ihx]
    rw [h1, ih]

private theorem evalFroms_flatMap (db : Tables α) (S : Stack α) (fs : List From)
    {β : Type} (xs : List β) (f : β → List (Level α)) :
    evalFroms db S fs (xs.flatMap f) = xs.flatMap (fun x => evalFroms db S fs (f x)) := by
  induction fs generalizing xs f with
  | nil => rfl
  | cons fr rest ih =>
    cases fr with
    | item i =>
      simp only [evalFroms]
      have h1 : (xs.flatMap f).flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) =
          xs.flatMap (fun x => (f x).flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row])) := by
        induction xs with
        | nil => rfl
        | cons x r ihx => simp only [List.flatMap_cons, List.flatMap_append, ihx]
      rw [h1, ih]
    | leftJoin is on =>
      simp only [evalFroms]
      have h1 : (xs.flatMap f).flatMap (fun lv =>
            let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
            if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) =
          xs.flatMap (fun x => (f x).flatMap (fun lv =>
            let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
            if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms)) := by
        induction xs with
        | nil => rfl
        | cons x r ihx => simp only [List.flatMap_cons, List.flatMap_append, ihx]
      rw [h1, ih]

private theorem crossItems_extends (db : Tables α) (S : Stack α) (is : List Item) :
    ∀ (acc : List (Level α)) (lv' : Level α),
      lv' ∈ crossItems db S is acc →
      ∃ lv ∈ acc, ∃ ext : Level α, lv' = lv ++ ext ∧ ext.length = is.length := by
  induction is with
  | nil =>
    intro acc lv' h; exact ⟨lv', h, [], by simp, rfl⟩
  | cons i rest ih =>
    intro acc lv' h
    simp only [crossItems] at h
    obtain ⟨lv1, hlv1, ext2, rfl, hlen2⟩ := ih _ lv' h
    simp only [List.mem_flatMap, List.mem_map] at hlv1
    obtain ⟨lv0, hlv0, row, _, rfl⟩ := hlv1
    exact ⟨lv0, hlv0, row :: ext2, by simp [List.append_assoc], by simp [hlen2]⟩

private theorem evalFroms_extends (db : Tables α) (S : Stack α) (fs : List From) :
    ∀ (acc : List (Level α)) (lv' : Level α),
      lv' ∈ evalFroms db S fs acc →
      ∃ lv ∈ acc, ∃ ext : Level α, lv' = lv ++ ext := by
  induction fs with
  | nil =>
    intro acc lv' h; exact ⟨lv', h, [], by simp⟩
  | cons fr rest ih =>
    intro acc lv' h
    cases fr with
    | item i =>
      simp only [evalFroms] at h
      obtain ⟨lv1, hlv1, ext2, rfl⟩ := ih _ lv' h
      simp only [List.mem_flatMap, List.mem_map] at hlv1
      obtain ⟨lv0, hlv0, row, _, rfl⟩ := hlv1
      exact ⟨lv0, hlv0, row :: ext2, by simp [List.append_assoc]⟩
    | leftJoin is on =>
      simp only [evalFroms] at h
      obtain ⟨lv1, hlv1, ext2, rfl⟩ := ih _ lv' h
      simp only [List.mem_flatMap] at hlv1
      obtain ⟨lv0, hlv0, hms⟩ := hlv1
      split at hms
      · simp only [List.mem_singleton] at hms; subst hms
        exact ⟨lv0, hlv0, (is.map fun _ => nullRow) ++ ext2, by simp [List.append_assoc]⟩
      · simp only [List.mem_filter] at hms
        obtain ⟨lv2, hlv2, ext1, rfl, _⟩ := crossItems_extends db S is [lv0] lv1 hms.1
        simp only [List.mem_singleton] at hlv2; subst hlv2
        exact ⟨lv2, hlv0, ext1 ++ ext2, by simp [List.append_assoc]⟩

private theorem evalFroms_length (db : Tables α) (S : Stack α) (fs : List From) (pos : Nat) :
    ∀ (acc : List (Level α)), (∀ lv ∈ acc, lv.length = pos) →
      ∀ lv' ∈ evalFroms db S fs acc, lv'.length = pos + fs.foldl (fun n f => n + f.width) 0 := by
  induction fs generalizing pos with
  | nil =>
    intro acc hacc lv' hlv'
    simpa using hacc lv' hlv'
  | cons fr rest ih =>
    intro acc hacc lv' hlv'
    have hfold : ∀ (init : Nat) (l : List From),
        l.foldl (fun n f => n + f.width) init = init + l.foldl (fun n f => n + f.width) 0 := by
      intro init l
      induction l generalizing init with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.foldl_cons]
        rw [ihx (init + x.width), ihx (0 + x.width)]
        omega
    simp only [List.foldl_cons]
    rw [hfold (0 + fr.width) rest]
    cases fr with
    | item i =>
      simp only [evalFroms] at hlv'
      have hnext : ∀ lv1 ∈ acc.flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]),
          lv1.length = pos + 1 := by
        intro lv1 h1
        simp only [List.mem_flatMap, List.mem_map] at h1
        obtain ⟨lv0, hlv0, row, _, rfl⟩ := h1
        simp [hacc lv0 hlv0]
      have hres := ih (pos + 1) _ hnext lv' hlv'
      simp only [From.width] at hres ⊢
      omega
    | leftJoin is on =>
      simp only [evalFroms] at hlv'
      have hnext : ∀ lv1 ∈ acc.flatMap (fun lv =>
            let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
            if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms),
          lv1.length = pos + is.length := by
        intro lv1 h1
        simp only [List.mem_flatMap] at h1
        obtain ⟨lv0, hlv0, hms⟩ := h1
        split at hms
        · simp only [List.mem_singleton] at hms; subst hms
          simp [hacc lv0 hlv0]
        · simp only [List.mem_filter] at hms
          obtain ⟨lv2, hlv2, ext1, rfl, hlen1⟩ := crossItems_extends db S is [lv0] lv1 hms.1
          simp only [List.mem_singleton] at hlv2; subst hlv2
          simp [hacc lv2 hlv0, hlen1]
      have hres := ih (pos + is.length) _ hnext lv' hlv'
      simp only [From.width] at hres ⊢
      omega

private theorem lookupCell_evalNamedExprs_of_find (db : Tables α) (S : Stack α)
    (sc : List (String × Expr)) (col : String) (e : Expr)
    (h : sc.find? (·.1 == col) = some (col, e)) :
    lookupCell (evalNamedExprs db S [] sc) col = evalExpr db S [] e := by
  induction sc with
  | nil => simp at h
  | cons p rest ih =>
    cases p with | mk n e' =>
    simp only [List.find?] at h
    cases hbeq : (n == col) with
    | true =>
      simp only [hbeq] at h
      cases h
      simp [lookupCell, evalNamedExprs, List.find?, hbeq]
    | false =>
      simp only [hbeq] at h
      simp only [lookupCell, evalNamedExprs, List.find?, hbeq]
      exact ih h

private theorem evalValues_getElem?_of_some (db : Tables α) (S : Stack α)
    (sk : List Expr) (idx : Nat) (e : Expr) (h : sk[idx]? = some e) :
    (evalValues db S [] sk)[idx]? = some (evalExpr db S [] e) := by
  induction sk generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h; rfl
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at h
      exact ih idx' h

private theorem findIdx?_go_getElem? {β : Type} (p : β → Bool) :
    ∀ (xs : List β) (k i : Nat), List.findIdx?.go p xs k = some i →
    k ≤ i ∧ ∃ x, xs[i - k]? = some x ∧ p x = true
  | [], _, _, h => by simp [List.findIdx?.go] at h
  | x :: xs, k, i, h => by
    simp only [List.findIdx?.go] at h
    cases hpx : p x with
    | true =>
      simp only [hpx, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨Nat.le_refl _, x, by simp, hpx⟩
    | false =>
      simp only [hpx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hle, y, hy, hpy⟩ := findIdx?_go_getElem? p xs (k + 1) i h
      refine ⟨by omega, y, ?_, hpy⟩
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      rw [hsub]; exact hy

private theorem matchRecKeyCond_spec (lvl pos : Nat) (near far tk : List String) (minD : Nat)
    (sk : List Expr) (sc : List (String × Expr)) (cond : Expr) (idx : Nat) (rhs : Expr)
    (h : matchRecKeyCond lvl pos near far tk minD sk sc cond = some (idx, rhs)) :
    ∃ eCol tCol skExpr,
      tk[idx]? = some tCol ∧
      near[idx]? = some eCol ∧
      far[idx]? = some eCol ∧
      sk[idx]? = some skExpr ∧
      rhs.noPosFrom lvl pos = true ∧
      (minD = 0 → sc.find? (·.1 == "t." ++ tCol) = some ("t." ++ tCol, skExpr)) ∧
      (cond = .cmp .eq (.col lvl pos ("t." ++ tCol)) rhs ∨
       cond = .cmp .eq rhs (.col lvl pos ("t." ++ tCol))) := by
  unfold matchRecKeyCond at h
  cases cond with
  | cmp op a b =>
    cases op with
    | eq =>
      dsimp only at h
      -- Helper for a single `(lhs, rhs)` orientation.
      have htry : ∀ (lhs rhs' : Expr),
          (match lhs with
            | .col l p col =>
              if (l == lvl && p == pos && rhs'.noPosFrom lvl pos) = true then
                match col.data with
                | 't' :: '.' :: rest =>
                  let tCol : String := ⟨rest⟩
                  match tk.findIdx? (· == tCol) with
                  | some i =>
                    match near[i]?, far[i]?, sk[i]? with
                    | some eCol1, some eCol2, some skExpr =>
                      if (eCol1 == eCol2) = true then
                        let baseOk :=
                          if (minD == 0) = true then
                            match sc.find? (·.1 == col) with
                            | some (_, e) => colExprEq e skExpr
                            | none => false
                          else true
                        if baseOk = true then some (i, rhs') else none
                      else none
                    | _, _, _ => none
                  | none => none
                | _ => none
              else none
            | _ => none) = some (idx, rhs) →
          ∃ eCol tCol skExpr,
            tk[idx]? = some tCol ∧ near[idx]? = some eCol ∧ far[idx]? = some eCol ∧
            sk[idx]? = some skExpr ∧ rhs.noPosFrom lvl pos = true ∧
            (minD = 0 → sc.find? (·.1 == "t." ++ tCol) = some ("t." ++ tCol, skExpr)) ∧
            lhs = .col lvl pos ("t." ++ tCol) ∧ rhs' = rhs := by
        intro lhs rhs' ht
        cases lhs with
        | col l p col =>
          dsimp only at ht
          split at ht
          · rename_i hlp
            simp only [Bool.and_eq_true, beq_iff_eq] at hlp
            rcases hlp with ⟨⟨rfl, rfl⟩, hnp⟩
            split at ht
            · rename_i rest heq
              have hcol_eq : col = "t." ++ ⟨rest⟩ := by
                cases col with | mk d =>
                simp only at heq; subst heq; rfl
              cases hf : tk.findIdx? (· == (⟨rest⟩ : String)) with
              | none => rw [hf] at ht; cases ht
              | some i =>
                rw [hf] at ht; dsimp only at ht
                have htk_i : tk[i]? = some ⟨rest⟩ := by
                  obtain ⟨_, x, hx, hpx⟩ := findIdx?_go_getElem? (· == (⟨rest⟩ : String)) tk 0 i hf
                  simp only [Nat.sub_zero] at hx
                  rw [hx, beq_iff_eq.mp hpx]
                cases hn : near[i]? with
                | none => rw [hn] at ht; cases ht
                | some eCol1 =>
                  rw [hn] at ht
                  cases hfa : far[i]? with
                  | none => rw [hfa] at ht; cases ht
                  | some eCol2 =>
                    rw [hfa] at ht
                    cases hsk : sk[i]? with
                    | none => rw [hsk] at ht; cases ht
                    | some skExpr =>
                      rw [hsk] at ht; dsimp only at ht
                      split at ht
                      · rename_i heeq
                        have heeq' : eCol1 = eCol2 := beq_iff_eq.mp heeq
                        subst heeq'
                        cases hmin : (minD == 0) with
                        | false =>
                          simp only [hmin, Bool.false_eq_true, ↓reduceIte] at ht
                          cases ht
                          exact ⟨eCol1, ⟨rest⟩, skExpr, htk_i, hn, hfa, hsk, hnp,
                            fun h0 => by simp [h0] at hmin, hcol_eq ▸ rfl, rfl⟩
                        | true =>
                          simp only [hmin, ↓reduceIte] at ht
                          cases hsc : sc.find? (·.1 == col) with
                          | none => simp [hsc] at ht
                          | some psc =>
                            cases psc with | mk nsc esc =>
                            simp only [hsc] at ht
                            split at ht
                            · rename_i hceq
                              cases ht
                              have hceq' := colExprEq_eq hceq
                              subst hceq'
                              have hpred := List.find?_some (p := fun (x : String × Expr) => x.1 == col) hsc
                              have hnsc : nsc = col := beq_iff_eq.mp hpred
                              subst hnsc
                              exact ⟨eCol1, ⟨rest⟩, esc, htk_i, hn, hfa, hsk, hnp,
                                fun _ => by rwa [← hcol_eq], hcol_eq ▸ rfl, rfl⟩
                            · cases ht
                      · cases ht
            · cases ht
          · cases ht
        | _ => cases ht
      cases h1 : (match a with
        | .col l p col =>
          if (l == lvl && p == pos && b.noPosFrom lvl pos) = true then
            match col.data with
            | 't' :: '.' :: rest =>
              let tCol : String := ⟨rest⟩
              match tk.findIdx? (· == tCol) with
              | some i =>
                match near[i]?, far[i]?, sk[i]? with
                | some eCol1, some eCol2, some skExpr =>
                  if (eCol1 == eCol2) = true then
                    let baseOk :=
                      if (minD == 0) = true then
                        match sc.find? (fun (p : String × Expr) => p.1 == col) with
                        | some (_, e) => colExprEq e skExpr
                        | none => false
                      else true
                    if baseOk = true then some (i, b) else none
                  else none
                | _, _, _ => none
              | none => none
            | _ => none
          else none
        | _ => none) with
      | some res =>
        rw [h1] at h; cases h
        obtain ⟨eCol, tCol, skExpr, h1', h2', h3', h4', h5', h6', rfl, rfl⟩ := htry a b h1
        exact ⟨eCol, tCol, skExpr, h1', h2', h3', h4', h5', h6', Or.inl rfl⟩
      | none =>
        rw [h1] at h
        obtain ⟨eCol, tCol, skExpr, h1', h2', h3', h4', h5', h6', rfl, rfl⟩ := htry b a h
        exact ⟨eCol, tCol, skExpr, h1', h2', h3', h4', h5', h6', Or.inr rfl⟩
    | _ => simp at h
  | _ => simp at h

private theorem holdsAll_cons (db : Tables α) (S : Stack α) (c : Expr) (rest : List Expr) :
    holdsAll db S (c :: rest) = (isTrue (evalExpr db S [] c) && holdsAll db S rest) := rfl

private theorem filter_holdsAll_cons (db : Tables α) (S : Stack α) (c : Expr) (rest : List Expr)
    (lvs : List (Level α)) :
    lvs.filter (fun lv => holdsAll db (S ++ [lv]) (c :: rest)) =
    (lvs.filter (fun lv => isTrue (evalExpr db (S ++ [lv]) [] c))).filter
      (fun lv => holdsAll db (S ++ [lv]) rest) := by
  rw [List.filter_filter]
  congr 1; funext lv
  rw [holdsAll_cons, Bool.and_comm]

/-- Pushing one invariant key equality `cond` into a `recTrail` at position `pos` preserves
the filtered `evalFroms` result identically (rows, multiplicities, and order). -/
private theorem push_one_recKeyCond (db : Tables α) (S : Stack α)
    (et : String) (near far eid : List String) (tt : String) (tk tc : List String)
    (minD : Nat) (sk : List Expr) (sc : List (String × Expr))
    (prior : List (List Expr)) (kf : List (Nat × Expr))
    (restFroms : List From) (acc : List (Level α)) (pos : Nat)
    (hacc : ∀ lv ∈ acc, lv.length = pos)
    (cond : Expr) (idx : Nat) (rhs : Expr)
    (hmatch : matchRecKeyCond S.length pos near far tk minD sk sc cond = some (idx, rhs)) :
    (evalFroms db S (.item (.recTrail et near far eid tt tk tc minD sk sc prior kf) :: restFroms) acc).filter
      (fun lv => isTrue (evalExpr db (S ++ [lv]) [] cond)) =
    evalFroms db S (.item (.recTrail et near far eid tt tk tc minD sk sc prior (kf ++ [(idx, rhs)])) :: restFroms) acc := by
  obtain ⟨eCol, tCol, skExpr, htk, hnear, hfar, hsk, hnp, hbaseSc, hcond⟩ :=
    matchRecKeyCond_spec S.length pos near far tk minD sk sc cond idx rhs hmatch
  simp only [evalFroms]
  rw [evalFroms_flatMap, evalFroms_flatMap, filter_flatMap_eq]
  -- Pointwise on each `lv ∈ acc` (with `lv.length = pos`).
  clear hmatch
  induction acc with
  | nil => rfl
  | cons lv lvs ih =>
    simp only [List.flatMap_cons]
    have hlv : lv.length = pos := hacc lv (List.mem_cons_self ..)
    have hih := ih (fun x hx => hacc x (List.mem_cons_of_mem lv hx))
    rw [hih]; congr 1
    -- For each `row` emitted by `recTrail` on `lv`, `cond` depends only on `lv` and `row`.
    have hrow_eval : ∀ (row : Row α) (lv' : Level α),
        lv' ∈ evalFroms db S restFroms [lv ++ [row]] →
        isTrue (evalExpr db (S ++ [lv']) [] cond) =
        isTrue (cmpCell .eq (row ("t." ++ tCol)) (evalExpr db (S ++ [lv]) [] rhs)) := by
      intro row lv' hlv'
      obtain ⟨lv1, hlv1, ext, rfl⟩ := evalFroms_extends db S restFroms [lv ++ [row]] lv' hlv'
      simp only [List.mem_singleton] at hlv1; subst hlv1
      have hassoc : (lv ++ [row]) ++ ext = lv ++ (row :: ext) := by simp [List.append_assoc]
      have hcol_val : evalExpr db (S ++ [(lv ++ [row]) ++ ext]) [] (.col S.length pos ("t." ++ tCol)) =
          row ("t." ++ tCol) := by
        simp only [evalExpr, lookupCol]
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
        rw [hassoc, List.getElem?_append_right (by omega), hlv, Nat.sub_self, List.getElem?_cons_zero]
      have hrhs_val : evalExpr db (S ++ [(lv ++ [row]) ++ ext]) [] rhs = evalExpr db (S ++ [lv]) [] rhs := by
        rw [hassoc]
        exact evalExpr_noPosFrom db S lv (row :: ext) rhs (hlv ▸ hnp)
      rcases hcond with rfl | rfl
      · rw [evalExpr, hcol_val, hrhs_val]
      · rw [evalExpr, hcol_val, hrhs_val]
        exact isTrue_cmpCell_eq_comm _ _
    -- Pull the filter on `cond` back across `evalFroms db S restFroms` onto `evalItem`.
    have hmap_flat : ∀ (rows : List (Row α)),
        (evalFroms db S restFroms (rows.map fun row => lv ++ [row])).filter
          (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] cond)) =
        evalFroms db S restFroms
          ((rows.filter fun row => isTrue (cmpCell .eq (row ("t." ++ tCol)) (evalExpr db (S ++ [lv]) [] rhs))).map
            fun row => lv ++ [row]) := by
      intro rows
      have h1 : rows.map (fun row => lv ++ [row]) = rows.flatMap (fun row => [lv ++ [row]]) := by
        induction rows with | nil => rfl | cons _ _ ihr => simp [ihr]
      have h2 : (rows.filter fun row => isTrue (cmpCell .eq (row ("t." ++ tCol)) (evalExpr db (S ++ [lv]) [] rhs))).map
            (fun row => lv ++ [row]) =
          (rows.filter fun row => isTrue (cmpCell .eq (row ("t." ++ tCol)) (evalExpr db (S ++ [lv]) [] rhs))).flatMap
            (fun row => [lv ++ [row]]) := by
        induction (rows.filter _) with | nil => rfl | cons _ _ ihr => simp [ihr]
      rw [h1, h2, evalFroms_flatMap, evalFroms_flatMap, filter_flatMap_eq]
      clear h1 h2
      induction rows with
      | nil => rfl
      | cons r rs ihr =>
        simp only [List.flatMap_cons, List.filter_cons]
        cases hcond_r : isTrue (cmpCell .eq (r ("t." ++ tCol)) (evalExpr db (S ++ [lv]) [] rhs)) with
        | true =>
          simp only [↓reduceIte, List.flatMap_cons]
          have hkeep_r : (evalFroms db S restFroms [lv ++ [r]]).filter
              (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] cond)) =
              evalFroms db S restFroms [lv ++ [r]] := by
            rw [List.filter_eq_self]
            intro lv' hlv'
            rw [hrow_eval r lv' hlv', hcond_r]
          rw [hkeep_r]
          exact congrArg (evalFroms db S restFroms [lv ++ [r]] ++ ·) ihr
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hdrop_r : (evalFroms db S restFroms [lv ++ [r]]).filter
              (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] cond)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro lv' hlv'
            rw [hrow_eval r lv' hlv', hcond_r]; simp
          rw [hdrop_r, List.nil_append]
          exact ihr
    rw [hmap_flat]
    have hitem_eq : (evalItem db S lv (.recTrail et near far eid tt tk tc minD sk sc prior kf)).filter
        (fun row => isTrue (cmpCell .eq (row ("t." ++ tCol)) (evalExpr db (S ++ [lv]) [] rhs))) =
        evalItem db S lv (.recTrail et near far eid tt tk tc minD sk sc prior (kf ++ [(idx, rhs)])) := by
      simp only [evalItem]
      have hkf_append : ∀ l : List (Nat × Expr),
          evalKeyFilters db (S ++ [lv]) [] (l ++ [(idx, rhs)]) =
          evalKeyFilters db (S ++ [lv]) [] l ++ [(idx, evalExpr db (S ++ [lv]) [] rhs)] := by
        intro l
        induction l with
        | nil => rfl
        | cons p r' ihk => cases p; simp [evalKeyFilters, ihk]
      rw [hkf_append]
      apply evalRecTrailKeyFiltered_snoc (db et) (db tt) near far eid tk minD
        (evalValues db (S ++ [lv]) [] sk) (evalNamedExprs db (S ++ [lv]) [] sc)
        (evalValueLists db (S ++ [lv]) [] prior) (evalKeyFilters db (S ++ [lv]) [] kf)
        idx eCol tCol (evalExpr db (S ++ [lv]) [] rhs) hnear hfar htk
      intro hmin0
      have hsc := hbaseSc hmin0
      rw [lookupCell_evalNamedExprs_of_find db (S ++ [lv]) sc ("t." ++ tCol) skExpr hsc]
      have hsk_eval := evalValues_getElem?_of_some db (S ++ [lv]) sk idx skExpr hsk
      rw [getElem?_join_of_some hsk_eval]
    rw [hitem_eq]

private theorem extractRecKeyFilters_sound (db : Tables α) (S : Stack α)
    (et : String) (near far eid : List String) (tt : String) (tk tc : List String)
    (minD : Nat) (sk : List Expr) (sc : List (String × Expr))
    (prior : List (List Expr)) (restFroms : List From) (acc : List (Level α)) (pos : Nat)
    (hacc : ∀ lv ∈ acc, lv.length = pos) :
    ∀ (filter : List Expr) (kf : List (Nat × Expr)),
      let res := extractRecKeyFilters S.length pos near far tk minD sk sc filter
      (evalFroms db S (.item (.recTrail et near far eid tt tk tc minD sk sc prior kf) :: restFroms) acc).filter
        (fun lv => holdsAll db (S ++ [lv]) filter) =
      (evalFroms db S (.item (.recTrail et near far eid tt tk tc minD sk sc prior (kf ++ res.1)) :: restFroms) acc).filter
        (fun lv => holdsAll db (S ++ [lv]) res.2)
  | [], kf => by
    simp only [extractRecKeyFilters, List.append_nil]
  | c :: rest, kf => by
    simp only [extractRecKeyFilters]
    cases hm : matchRecKeyCond S.length pos near far tk minD sk sc c with
    | none =>
      dsimp only
      rw [filter_holdsAll_cons, filter_holdsAll_cons]
      have hcomm : ∀ (lvs : List (Level α)) (f1 f2 : Level α → Bool),
          (lvs.filter f1).filter f2 = (lvs.filter f2).filter f1 := by
        intro lvs f1 f2; rw [List.filter_filter, List.filter_filter]
        congr 1; funext x; exact Bool.and_comm _ _
      rw [hcomm, extractRecKeyFilters_sound db S et near far eid tt tk tc minD sk sc prior restFroms acc pos hacc rest kf,
        hcomm]
    | some p =>
      cases p with | mk idx rhs =>
      dsimp only
      rw [filter_holdsAll_cons]
      rw [push_one_recKeyCond db S et near far eid tt tk tc minD sk sc prior kf restFroms acc pos hacc c idx rhs hm]
      have hih := extractRecKeyFilters_sound db S et near far eid tt tk tc minD sk sc prior restFroms acc pos hacc
        rest (kf ++ [(idx, rhs)])
      simpa [List.append_assoc] using hih

private theorem pushRecFroms_sound (db : Tables α) (S : Stack α) :
    ∀ (froms : List From) (pos : Nat) (acc : List (Level α)) (filter : List Expr),
      (∀ lv ∈ acc, lv.length = pos) →
      let res := pushRecFroms S.length pos froms filter
      (evalFroms db S froms acc).filter (fun lv => holdsAll db (S ++ [lv]) filter) =
      (evalFroms db S res.1 acc).filter (fun lv => holdsAll db (S ++ [lv]) res.2)
  | [], _, _, _, _ => rfl
  | .item (.recTrail et near far eid tt tk tc minD sk sc prior kf) :: rest, pos, acc, filter, hacc => by
    simp only [pushRecFroms]
    have h1 := extractRecKeyFilters_sound db S et near far eid tt tk tc minD sk sc prior rest acc pos hacc filter kf
    rw [h1]
    let res1 := extractRecKeyFilters S.length pos near far tk minD sk sc filter
    simp only [evalFroms]
    apply pushRecFroms_sound db S rest (pos + 1) _ res1.2
    intro lv1 hlv1
    simp only [List.mem_flatMap, List.mem_map] at hlv1
    obtain ⟨lv0, hlv0, _, _, rfl⟩ := hlv1
    simp [hacc lv0 hlv0]
  | .item (.table n) :: rest, pos, acc, filter, hacc => by
    simp only [pushRecFroms, evalFroms, From.width]
    apply pushRecFroms_sound db S rest (pos + 1) _ filter
    intro lv1 hlv1
    simp only [List.mem_flatMap, List.mem_map] at hlv1
    obtain ⟨lv0, hlv0, _, _, rfl⟩ := hlv1
    simp [hacc lv0 hlv0]
  | .item (.derived q) :: rest, pos, acc, filter, hacc => by
    simp only [pushRecFroms, evalFroms, From.width]
    apply pushRecFroms_sound db S rest (pos + 1) _ filter
    intro lv1 hlv1
    simp only [List.mem_flatMap, List.mem_map] at hlv1
    obtain ⟨lv0, hlv0, _, _, rfl⟩ := hlv1
    simp [hacc lv0 hlv0]
  | .item (.lateral q) :: rest, pos, acc, filter, hacc => by
    simp only [pushRecFroms, evalFroms, From.width]
    apply pushRecFroms_sound db S rest (pos + 1) _ filter
    intro lv1 hlv1
    simp only [List.mem_flatMap, List.mem_map] at hlv1
    obtain ⟨lv0, hlv0, _, _, rfl⟩ := hlv1
    simp [hacc lv0 hlv0]
  | .item (.unnest e) :: rest, pos, acc, filter, hacc => by
    simp only [pushRecFroms, evalFroms, From.width]
    apply pushRecFroms_sound db S rest (pos + 1) _ filter
    intro lv1 hlv1
    simp only [List.mem_flatMap, List.mem_map] at hlv1
    obtain ⟨lv0, hlv0, _, _, rfl⟩ := hlv1
    simp [hacc lv0 hlv0]
  | .item (.magicRecTrail ..) :: rest, pos, acc, filter, hacc => by
    simp only [pushRecFroms, evalFroms, From.width]
    apply pushRecFroms_sound db S rest (pos + 1) _ filter
    intro lv1 hlv1
    simp only [List.mem_flatMap, List.mem_map] at hlv1
    obtain ⟨lv0, hlv0, _, _, rfl⟩ := hlv1
    simp [hacc lv0 hlv0]
  | .leftJoin is on :: rest, pos, acc, filter, hacc => by
    simp only [pushRecFroms, evalFroms, From.width]
    apply pushRecFroms_sound db S rest (pos + is.length) _ filter
    intro lv1 hlv1
    simp only [List.mem_flatMap] at hlv1
    obtain ⟨lv0, hlv0, hms⟩ := hlv1
    split at hms
    · simp only [List.mem_singleton] at hms; subst hms
      simp [hacc lv0 hlv0]
    · simp only [List.mem_filter] at hms
      obtain ⟨lv2, hlv2, ext1, rfl, hlen1⟩ := crossItems_extends db S is [lv0] lv1 hms.1
      simp only [List.mem_singleton] at hlv2; subst hlv2
      simp [hacc lv2 hlv0, hlen1]

private theorem itemListRecPushdown_map_nullRow (lvl : Nat) :
    ∀ is : List Item, (itemListRecPushdown lvl is).map (fun _ => (nullRow : Row α)) =
      is.map (fun _ => nullRow)
  | [] => rfl
  | _ :: rest => by simp [itemListRecPushdown, itemListRecPushdown_map_nullRow lvl rest]

private theorem flatMap_congr_rp {β γ : Type} {xs : List β} {f g : β → List γ}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem evalSelect_mk_congr (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (f1 f2 : List From) (fl1 fl2 : List Expr)
    (grp : Option (List Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat)
    (hrows : (evalFroms db S f1 [[]]).filter (fun lv => holdsAll db (S ++ [lv]) fl1) =
             (evalFroms db S f2 [[]]).filter (fun lv => holdsAll db (S ++ [lv]) fl2)) :
    evalSelect db S (.mk d items f1 fl1 grp ord off lim) =
    evalSelect db S (.mk d items f2 fl2 grp ord off lim) := by
  unfold evalSelect
  simp only [hrows]

private theorem recPushdown_aux (db : Tables α) :
    ∀ n,
    (∀ q : Select, sizeOf q ≤ n → ∀ S : Stack α,
      evalSelect db S (q.recPushdown S.length) = evalSelect db S q) ∧
    (∀ i : Item, sizeOf i ≤ n → ∀ (S : Stack α) (cur : Level α),
      evalItem db S cur (i.recPushdown S.length) = evalItem db S cur i) ∧
    (∀ is : List Item, sizeOf is ≤ n → ∀ (S : Stack α) (acc : List (Level α)),
      crossItems db S (itemListRecPushdown S.length is) acc = crossItems db S is acc) ∧
    (∀ fs : List From, sizeOf fs ≤ n → ∀ (S : Stack α) (acc : List (Level α)),
      evalFroms db S (fromsRecPushdown S.length fs) acc = evalFroms db S fs acc)
  | 0 => ⟨fun q h => by cases q <;> simp at h,
          fun i h => by cases i <;> simp at h,
          fun is h => by cases is <;> simp at h,
          fun fs h => by cases fs <;> simp at h⟩
  | n + 1 => by
    obtain ⟨ihQ, ihI, ihIL, ihF⟩ := recPushdown_aux db n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q hsz S
      cases q with
      | unionAll names a b =>
        simp only [Select.recPushdown, evalSelect]
        rw [ihQ a (by simp at hsz; omega) S, ihQ b (by simp at hsz; omega) S]
      | mk d items froms filter grp ord off lim =>
        simp only [Select.recPushdown]
        have hpush := pushRecFroms_sound db S (fromsRecPushdown S.length froms) 0 [[]] filter
          (fun lv hlv => by simp at hlv; subst hlv; rfl)
        have hfroms := ihF froms (by simp at hsz; omega) S [[]]
        exact evalSelect_mk_congr db S d items _ froms _ filter grp ord off lim (by rw [← hpush, hfroms])
    · intro i hsz S cur
      cases i with
      | derived q =>
        simp only [Item.recPushdown, evalItem, ihQ q (by simp at hsz; omega) S]
      | lateral q =>
        simp only [Item.recPushdown, evalItem]
        have hlen : S.length + 1 = (S ++ [cur]).length := by simp
        rw [hlen, ihQ q (by simp at hsz; omega) (S ++ [cur])]
      | table _ | unnest _ | recTrail _ _ _ _ _ _ _ _ _ _ _ _ | magicRecTrail _ _ _ _ _ _ _ _ _ _ => rfl
    · intro is hsz S acc
      cases is with
      | nil => rfl
      | cons i rest =>
        simp only [itemListRecPushdown, crossItems]
        rw [ihIL rest (by simp at hsz; omega) S]
        congr 1
        apply flatMap_congr_rp; intro cur _
        rw [ihI i (by simp at hsz; omega) S cur]
    · intro fs hsz S acc
      cases fs with
      | nil => rfl
      | cons f rest =>
        cases f with
        | item i =>
          simp only [fromsRecPushdown, evalFroms]
          rw [ihF rest (by simp at hsz; omega) S]
          congr 1
          apply flatMap_congr_rp; intro cur _
          rw [ihI i (by simp at hsz; omega) S cur]
        | leftJoin is on =>
          simp only [fromsRecPushdown, evalFroms]
          rw [ihF rest (by simp at hsz; omega) S]
          congr 1
          apply flatMap_congr_rp; intro cur _
          rw [ihIL is (by simp at hsz; omega) S [cur], itemListRecPushdown_map_nullRow]

/-- **`recPushdown_sound`**: recursive predicate pushdown across the `WITH RECURSIVE`
boundary is exact (same rows, multiplicities, NULLs, and order on every database). -/
theorem recPushdown_sound (db : Tables α) (q : Query) :
    evalQuery db (recPushdown q) = evalQuery db q :=
  (recPushdown_aux db (sizeOf q)).1 q (Nat.le_refl _) []

theorem Select.recPushdown_outputNames (lvl : Nat) :
    ∀ q : Select, (q.recPushdown lvl).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem recPushdown_outputNames (q : Query) : (recPushdown q).outputNames = q.outputNames :=
  Select.recPushdown_outputNames 0 q

end Soundness

end CypherLean.Sql
