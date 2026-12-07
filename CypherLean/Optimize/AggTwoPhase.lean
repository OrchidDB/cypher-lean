import CypherLean.Sql.Traverse
import CypherLean.Optimize.ExprSimplify
import CypherLean.Optimize.EmptyUnionElim

/-!
# Certified Two-Phase Aggregation, Distinct-Split, Shared-Distinct, and Union-All Pushdown

Four verified, semantics-preserving SQL IR optimization passes for aggregates:

1. **`aggTwoPhaseSplit` (`agg.two-phase`):**
   Splits a grouped `SELECT` with decomposable aggregates (`COUNT(*)`, `COUNT(e)`, `SUM(e)`,
   `MIN(e)`, `MAX(e)`) into a local partial aggregate grouped by `groupKeys ++ extraPartitionKeys`
   followed by a global rollup (`COUNT → COALESCE(SUM(p), 0)`, `SUM → SUM(p)`, `MIN → MIN(p)`,
   `MAX → MAX(p)`). Proved sound under `TwoPhaseAggLaws α` (`aggTwoPhaseSplit_sound`,
   `aggTwoPhaseSplitWith_sound`) with exact list equality and output-name preservation
   (`aggTwoPhaseSplit_outputNames`, `aggTwoPhaseSplitWith_outputNames`).

2. **`aggDistinctSplit` (`agg.distinct-split`):**
   Rewrites a grouped `COUNT(DISTINCT k)` query into a two-stage query that first deduplicates
   `(groupKeys, k)` via `GROUP BY groupKeys, k` and then computes `COUNT(k)` grouped by
   `groupKeys`. Proved unconditionally sound (`aggDistinctSplit_sound`) with exact list equality
   and output-name preservation (`aggDistinctSplit_outputNames`).

3. **`aggDistinctSharedState` (`agg.distinct-shared-state`):**
   When a grouped query computes multiple distinct/deduplication-invariant aggregates over the
   same expression `k` (e.g. multiple `COUNT(DISTINCT k)`, or `COUNT(DISTINCT k)` alongside
   `MIN(k)` / `MAX(k)`), factors out a single deduplicated `(groupKeys, k)` derived table so all
   aggregates on `k` share one deduplication pass without `DISTINCT`. Proved sound under
   `DistinctAggLaws α` (`aggDistinctSharedState_sound`) with exact list equality and output-name
   preservation (`aggDistinctSharedState_outputNames`).

4. **`aggPushdownUnionAll` (`setop.agg-pushdown`):**
   Pushes decomposable aggregates (`COUNT(*)`, `COUNT(e)`, `SUM(e)`, `MIN(e)`, `MAX(e)`) into
   both branches of a `UNION ALL` derived table and rolls up the partial results in the outer
   query. Proved sound under `TwoPhaseAggLaws α` (`aggPushdownUnionAll_sound`) with exact list
   equality and output-name preservation (`aggPushdownUnionAll_outputNames`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Algebraic Laws -/

/-- Algebraic laws on `Scalar` required for two-phase aggregate splitting (`agg.two-phase`)
and aggregate pushdown into `UNION ALL` (`setop.agg-pushdown`). -/
structure TwoPhaseAggLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  /-- Summing partial `Nat` counts yields the total `Nat` count (including empty `[] ↦ 0`). -/
  sum_ofNat : ∀ ns : List Nat,
    aggCells (α := α) .sum (ns.map fun n => some (Scalar.ofNat (α := α) n)) =
      some (Scalar.ofNat (α := α) ns.sum)
  /-- `SUM` decomposes over partitions: `SUM(map SUM gss) = SUM(flatten gss)`. -/
  sum_flatten : ∀ gss : List (List (Option α)),
    aggCells .sum (gss.map (aggCells .sum)) = aggCells .sum gss.flatten
  /-- `SUM` is permutation-invariant (`Scalar.arith` associativity/commutativity). -/
  sum_perm : ∀ {xs ys : List (Option α)}, xs.Perm ys → aggCells .sum xs = aggCells .sum ys
  /-- `MIN` decomposes over partitions: `MIN(map MIN gss) = MIN(flatten gss)`. -/
  min_flatten : ∀ gss : List (List (Option α)),
    aggCells .min (gss.map (aggCells .min)) = aggCells .min gss.flatten
  /-- `MIN` is permutation-invariant (`Scalar.order` associativity/commutativity). -/
  min_perm : ∀ {xs ys : List (Option α)}, xs.Perm ys → aggCells .min xs = aggCells .min ys
  /-- `MAX` decomposes over partitions: `MAX(map MAX gss) = MAX(flatten gss)`. -/
  max_flatten : ∀ gss : List (List (Option α)),
    aggCells .max (gss.map (aggCells .max)) = aggCells .max gss.flatten
  /-- `MAX` is permutation-invariant (`Scalar.order` associativity/commutativity). -/
  max_perm : ∀ {xs ys : List (Option α)}, xs.Perm ys → aggCells .max xs = aggCells .max ys

/-- Algebraic laws for deduplication-invariant aggregates (`MIN`, `MAX`) used by
`aggDistinctSharedState`. -/
structure DistinctAggLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  /-- `MIN` depends only on the set of non-NULL values present. -/
  min_set_eq : ∀ {xs ys : List (Option α)},
    (∀ a : α, some a ∈ xs ↔ some a ∈ ys) → aggCells .min xs = aggCells .min ys
  /-- `MAX` depends only on the set of non-NULL values present. -/
  max_set_eq : ∀ {xs ys : List (Option α)},
    (∀ a : α, some a ∈ xs ↔ some a ∈ ys) → aggCells .max xs = aggCells .max ys

/-! ## Shared Syntactic & Naming Helpers -/

/-- `COALESCE(e, 0)` expressed in core SQL IR via `CASE WHEN e IS NULL THEN 0 ELSE e END`. -/
private def atpCoalesceZero (e : Expr) : Expr :=
  .caseWhen [(.isNull e, .lit (.int 0))] e

/-- Internal column name for the `i`-th group key in a local/dedup derived table. -/
private def atpKeyCol (i : Nat) : String :=
  "__atp_k" ++ toString i

/-- Internal column name for the `i`-th partial aggregate in a local derived table. -/
private def atpAggCol (i : Nat) : String :=
  "__atp_a" ++ toString i

/-- Internal column name for the deduplicated value expression in a distinct-split derived table. -/
private def atpDistinctValCol : String :=
  "__atp_dv"

/-- Decidable `Nodup` check for lists of strings. -/
private def atpNodupStr : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && atpNodupStr xs

private theorem atpNodupStr_nodup : ∀ {xs : List String}, atpNodupStr xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [atpNodupStr, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, atpNodupStr_nodup h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hx
    rw [hc] at h
    cases h.1

mutual
/-- Returns `true` when `e` contains no top-level aggregate (`COUNT(*)` or `agg`) outside
subqueries; such expressions evaluate identically regardless of the current group `grp`. -/
private def atpNoAgg : Expr → Bool
  | .col .. | .lit _ | .exists _ | .sub _ => true
  | .countStar | .agg .. => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    atpNoAgg a && atpNoAgg b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => atpNoAgg a
  | .caseWhen arms d => atpNoAggArms arms && atpNoAgg d
  | .fn _ xs | .array xs => atpNoAggExprs xs

private def atpNoAggExprs : List Expr → Bool
  | [] => true
  | e :: es => atpNoAgg e && atpNoAggExprs es

private def atpNoAggArms : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => atpNoAgg c && atpNoAgg v && atpNoAggArms rest
end

/-- Find the index of an expression syntactically equal to `e` in `ks`. -/
private def atpFindKeyIdx (e : Expr) : List Expr → Nat → Option Nat
  | [], _ => none
  | k :: rest, idx => if exprSynEq e k then some idx else atpFindKeyIdx e rest (idx + 1)

private theorem atpFindKeyIdx_some {e : Expr} :
    ∀ {ks : List Expr} {base idx : Nat},
      atpFindKeyIdx e ks base = some idx →
      ∃ offset, idx = base + offset ∧ ks[offset]? = some e
  | [], _, _, h => by cases h
  | k :: rest, base, idx, h => by
    simp only [atpFindKeyIdx] at h
    split at h
    · rename_i heq
      cases h
      exact ⟨0, by omega, by simp [exprSynEq_eq e k heq]⟩
    · obtain ⟨off, hidx, hget⟩ := atpFindKeyIdx_some h
      exact ⟨off + 1, by omega, by simpa using hget⟩

/-- Build `(k_i, "__atp_k<i>")` inner projection items for `ks`. -/
private def atpKeyInnerItems : List Expr → Nat → List (Expr × String)
  | [], _ => []
  | k :: rest, i => (k, atpKeyCol i) :: atpKeyInnerItems rest (i + 1)

/-- Build `(.col lvl 0 "__atp_k<i>")` outer group-by expressions for `ks`. -/
private def atpOuterKeyExprs (lvl : Nat) : List Expr → Nat → List Expr
  | [], _ => []
  | _ :: rest, i => .col lvl 0 (atpKeyCol i) :: atpOuterKeyExprs lvl rest (i + 1)

private theorem atpKeyInnerItems_mem :
    ∀ (ks : List Expr) (base offset : Nat) (e : Expr),
      ks[offset]? = some e →
      (e, atpKeyCol (base + offset)) ∈ atpKeyInnerItems ks base
  | [], _, _, _, h => by cases h
  | k :: rest, base, 0, e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [atpKeyInnerItems]
  | k :: rest, base, offset + 1, e, h => by
    simp only [List.getElem?_cons_succ] at h
    have hrec := atpKeyInnerItems_mem rest (base + 1) offset e h
    have hidx : base + 1 + offset = base + (offset + 1) := by omega
    rw [hidx] at hrec
    exact List.mem_cons_of_mem _ hrec

private theorem atpNoAggExprs_mem :
    ∀ {ks : List Expr}, atpNoAggExprs ks = true → ∀ k ∈ ks, atpNoAgg k = true
  | [], _, _, h => by cases h
  | k0 :: rest, h, k, hk => by
    simp only [atpNoAggExprs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hk with rfl | hmem
    · exact h.1
    · exact atpNoAggExprs_mem h.2 k hmem

/-! ## Core Semantic & `groupBy` Lemmas -/

section CoreLemmas
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem atp_evalExpr_noAgg (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, atpNoAgg e = true → evalExpr db T grp e = evalExpr db T [] e
  | .col .., _ | .lit _, _ | .exists _, _ | .sub _, _ => rfl
  | .countStar, h | .agg .., h => by cases h
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [atpNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, atp_evalExpr_noAgg db T grp a h.1, atp_evalExpr_noAgg db T grp b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [atpNoAgg] at h
    simp only [evalExpr, atp_evalExpr_noAgg db T grp a h]
  | .caseWhen arms d, h => by
    simp only [atpNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, atp_evalArms_noAgg db T grp arms h.1, atp_evalExpr_noAgg db T grp d h.2]
  | .fn _ xs, h | .array xs, h => by
    simp only [atpNoAgg] at h
    simp only [evalExpr, atp_evalValues_noAgg db T grp xs h]

private theorem atp_evalValues_noAgg (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, atpNoAggExprs xs = true → evalValues db T grp xs = evalValues db T [] xs
  | [], _ => rfl
  | e :: es, h => by
    simp only [atpNoAggExprs, Bool.and_eq_true] at h
    simp only [evalValues, atp_evalExpr_noAgg db T grp e h.1, atp_evalValues_noAgg db T grp es h.2]

private theorem atp_evalArms_noAgg (db : Tables α) (T : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), atpNoAggArms arms = true →
      evalArms db T grp arms = evalArms db T [] arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [atpNoAggArms, Bool.and_eq_true] at h
    simp only [evalArms, atp_evalExpr_noAgg db T grp c h.1.1, atp_evalExpr_noAgg db T grp v h.1.2,
      atp_evalArms_noAgg db T grp rest h.2]
end

private theorem atp_evalExpr_coalesceZero_some (db : Tables α) (T : Stack α) (grp : List (Level α))
    (e : Expr) (v : α) (he : evalExpr db T grp e = some v) :
    evalExpr db T grp (atpCoalesceZero e) = some v := by
  simp [atpCoalesceZero, evalExpr, evalArms, caseCell, isTrue, truthOf, he, Scalar.truth_ofBool]

private theorem atp_evalKeys_append (db : Tables α) (T : Stack α) :
    ∀ (ks1 ks2 : List Expr),
      evalKeys db T (ks1 ++ ks2) = evalKeys db T ks1 ++ evalKeys db T ks2
  | [], _ => rfl
  | _ :: rest, ks2 => by simp [evalKeys, atp_evalKeys_append db T rest ks2]

private theorem atp_evalKeys_length (db : Tables α) (T : Stack α) :
    ∀ ks : List Expr, (evalKeys db T ks).length = ks.length
  | [] => rfl
  | _ :: rest => by simp [evalKeys, atp_evalKeys_length db T rest]

private theorem atp_evalKeys_prefix_eq (db : Tables α) (S : Stack α)
    (ks extra : List Expr) (lv1 lv2 : Level α)
    (h : evalKeys db (S ++ [lv1]) (ks ++ extra) = evalKeys db (S ++ [lv2]) (ks ++ extra)) :
    evalKeys db (S ++ [lv1]) ks = evalKeys db (S ++ [lv2]) ks := by
  rw [atp_evalKeys_append, atp_evalKeys_append] at h
  have hlen : (evalKeys db (S ++ [lv1]) ks).length = (evalKeys db (S ++ [lv2]) ks).length := by
    rw [atp_evalKeys_length, atp_evalKeys_length]
  exact (List.append_inj h hlen).1

private theorem atp_evalKeys_getElem? (db : Tables α) (T : Stack α) :
    ∀ (ks : List Expr) (offset : Nat) (e : Expr),
      ks[offset]? = some e →
      (evalKeys db T ks)[offset]? = some (evalExpr db T [] e)
  | [], _, _, h => by cases h
  | k :: rest, 0, e, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp [evalKeys]
  | _ :: rest, offset + 1, e, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [evalKeys, List.getElem?_cons_succ]
    exact atp_evalKeys_getElem? db T rest offset e h

private theorem atp_evalKeys_outer (db : Tables α) (S : Stack α)
    (innerItems : List (Expr × String)) (hnd : (innerItems.map Prod.snd).Nodup)
    (cur : Level α) (grp : List (Level α)) :
    ∀ (ks : List Expr) (base : Nat),
      (∀ k ∈ ks, atpNoAgg k = true) →
      (∀ (offset : Nat) (e : Expr), ks[offset]? = some e →
        (e, atpKeyCol (base + offset)) ∈ innerItems) →
      evalKeys db (S ++ [[lookupCell (evalItems db (S ++ [cur]) grp innerItems)]])
        (atpOuterKeyExprs S.length ks base) =
      evalKeys db (S ++ [cur]) ks
  | [], _, _, _ => rfl
  | k :: rest, base, hnoagg, hmem => by
    simp only [atpOuterKeyExprs, evalKeys]
    congr 1
    · simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]
      have hndRow : ((evalItems db (S ++ [cur]) grp innerItems).map Prod.fst).Nodup := by
        rw [evalItems_map_fst]; exact hnd
      have hm0 : (k, atpKeyCol base) ∈ innerItems := by
        simpa using hmem 0 k rfl
      have hmemRow : (atpKeyCol base, evalExpr db (S ++ [cur]) grp k) ∈
          evalItems db (S ++ [cur]) grp innerItems := by
        rw [evalItems_eq]
        exact List.mem_map.mpr ⟨(k, atpKeyCol base), hm0, rfl⟩
      rw [lookupCell_nodup_mem hndRow hmemRow]
      exact atp_evalExpr_noAgg db (S ++ [cur]) grp k (hnoagg k List.mem_cons_self)
    · exact atp_evalKeys_outer db S innerItems hnd cur grp rest (base + 1)
        (fun x hx => hnoagg x (List.mem_cons_of_mem _ hx))
        (fun off e he => by
          have h1 := hmem (off + 1) e (by simpa using he)
          have hidx : base + (off + 1) = base + 1 + off := by omega
          rwa [← hidx])

omit [Scalar α] [DecidableEq α] in
private theorem atp_filter_append_perm {β : Type} (p : β → Bool) (xs : List β) :
    (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs := by
  induction xs with
  | nil => exact .refl []
  | cons x xs ih =>
    cases hpx : p x with
    | true =>
      simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle (l₁ := xs.filter p) (a := x) (l₂ := xs.filter fun y => !p y)).trans (ih.cons x)

omit [Scalar α] [DecidableEq α] in
private theorem atp_groupBy_flatten_perm {β κ : Type} [DecidableEq κ]
    (key : β → κ) (xs : List β) :
    (groupBy key xs).flatten.Perm xs := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n → (groupBy key xs).flatten.Perm xs := by
    intro n; induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy, List.flatten_cons, List.cons_append]
        have hrec := ih (rest.filter fun y => !decide (key y = key x))
          (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
        exact ((hrec.append_left _).trans (atp_filter_append_perm _ rest)).cons x
  exact aux xs.length xs (Nat.le_refl _)

omit [Scalar α] [DecidableEq α] in
private theorem atp_groupBy_head_key {β κ : Type} [DecidableEq κ]
    (key : β → κ) (d : β) (xs : List β) :
    ∀ g ∈ groupBy key xs, ∀ y ∈ g, key y = key (g.headD d) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ∀ g ∈ groupBy key xs, ∀ y ∈ g, key y = key (g.headD d) := by
    intro n; induction n with
    | zero =>
      intro xs hl g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl g hg y hy
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x rest =>
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | hr
        · simp only [List.headD_cons]
          rcases List.mem_cons.mp hy with rfl | hf
          · rfl
          · exact decide_eq_true_eq.mp (List.mem_filter.mp hf).2
        · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)) g hr y hy
  exact aux xs.length xs (Nat.le_refl _)

omit [Scalar α] [DecidableEq α] in
private theorem atp_groupBy_pairwise_key {β κ : Type} [DecidableEq κ]
    (key : β → κ) (d : β) (xs : List β) :
    (groupBy key xs).Pairwise (fun g1 g2 => key (g1.headD d) ≠ key (g2.headD d)) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      (groupBy key xs).Pairwise (fun g1 g2 => key (g1.headD d) ≠ key (g2.headD d)) := by
    intro n; induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy]
        rw [List.pairwise_cons]
        refine ⟨fun g2 hg2 => ?_,
          ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))⟩
        have hne : g2 ≠ [] := groupBy_nonempty key _ g2 hg2
        cases g2 with
        | nil => exact absurd rfl hne
        | cons y ys =>
          simp only [List.headD_cons]
          have hy := groupBy_mem_subset key _ (y :: ys) hg2 y List.mem_cons_self
          have hfilt := (List.mem_filter.mp hy).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfilt
          exact fun h => hfilt h.symm
  exact aux xs.length xs (Nat.le_refl _)

omit [Scalar α] [DecidableEq α] in
private theorem atp_groupBy_filter_respects {β κ : Type} [DecidableEq κ]
    (key : β → κ) (d : β) (p : β → Bool)
    (hresp : ∀ a b, key a = key b → p a = p b) (xs : List β) :
    (groupBy key xs).filter (fun g => p (g.headD d)) = groupBy key (xs.filter p) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      (groupBy key xs).filter (fun g => p (g.headD d)) = groupBy key (xs.filter p) := by
    intro n; induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        have hlt : (rest.filter (fun y => !decide (key y = key x))).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
        cases hpx : p x with
        | true =>
          simp only [groupBy, List.filter_cons, List.headD_cons, hpx, ↓reduceIte]
          congr 1
          · congr 1
            rw [List.filter_filter]
            apply List.filter_congr
            intro y _
            cases hky : decide (key y = key x) with
            | true =>
              have hpy : p y = true := (hresp y x (decide_eq_true_eq.mp hky)).trans hpx
              simp [hpy]
            | false => simp
          · rw [ih _ hlt, List.filter_filter, List.filter_filter]
            apply congrArg (groupBy key)
            apply List.filter_congr
            intro y _
            exact Bool.and_comm _ _
        | false =>
          simp only [groupBy, List.filter_cons, List.headD_cons, hpx, Bool.false_eq_true, ↓reduceIte]
          rw [ih _ hlt, List.filter_filter]
          apply congrArg (groupBy key)
          apply List.filter_congr
          intro y _
          cases hpy : p y with
          | false => simp
          | true =>
            have hne : key y ≠ key x := fun heq => by
              have := hresp y x heq; rw [hpy, hpx] at this; cases this
            simp [hne]
  exact aux xs.length xs (Nat.le_refl _)

omit [Scalar α] [DecidableEq α] in
private theorem atp_groupBy_refine {β κ₁ κ₂ : Type} [DecidableEq κ₁] [DecidableEq κ₂]
    (k₁ : β → κ₁) (k₂ : β → κ₂) (d : β)
    (href : ∀ a b, k₂ a = k₂ b → k₁ a = k₁ b) (xs : List β) :
    Forall2 (fun (coarse : List (List β)) (orig : List β) =>
      coarse ≠ [] ∧ (∀ fg ∈ coarse, fg ≠ []) ∧
      coarse.flatten.Perm orig ∧
      (coarse.headD []).headD d = orig.headD d ∧
      (∀ fg ∈ coarse, ∀ y ∈ fg, k₁ y = k₁ (orig.headD d)) ∧
      (coarse.map (fun fg => k₂ (fg.headD d))).Nodup)
      (groupBy (fun fg => k₁ (fg.headD d)) (groupBy k₂ xs))
      (groupBy k₁ xs) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      Forall2 (fun (coarse : List (List β)) (orig : List β) =>
        coarse ≠ [] ∧ (∀ fg ∈ coarse, fg ≠ []) ∧
        coarse.flatten.Perm orig ∧
        (coarse.headD []).headD d = orig.headD d ∧
        (∀ fg ∈ coarse, ∀ y ∈ fg, k₁ y = k₁ (orig.headD d)) ∧
        (coarse.map (fun fg => k₂ (fg.headD d))).Nodup)
        (groupBy (fun fg => k₁ (fg.headD d)) (groupBy k₂ xs))
        (groupBy k₁ xs) := by
    intro n; induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]; exact .nil
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]; exact .nil
      | cons x rest =>
        let fg1 := x :: rest.filter (fun y => decide (k₂ y = k₂ x))
        let rem := rest.filter (fun y => !decide (k₂ y = k₂ x))
        have hrespEq : ∀ a b, k₂ a = k₂ b → decide (k₁ a = k₁ x) = decide (k₁ b = k₁ x) := by
          intro a b hab; rw [href a b hab]
        have hrespNe : ∀ a b, k₂ a = k₂ b → (!decide (k₁ a = k₁ x)) = (!decide (k₁ b = k₁ x)) := by
          intro a b hab; rw [href a b hab]
        have hfEq : (groupBy k₂ rem).filter (fun g => decide (k₁ (g.headD d) = k₁ x)) =
            groupBy k₂ (rem.filter (fun y => decide (k₁ y = k₁ x))) :=
          atp_groupBy_filter_respects k₂ d (fun y => decide (k₁ y = k₁ x)) hrespEq rem
        have hfNe : (groupBy k₂ rem).filter (fun g => !decide (k₁ (g.headD d) = k₁ x)) =
            groupBy k₂ (rem.filter (fun y => !decide (k₁ y = k₁ x))) :=
          atp_groupBy_filter_respects k₂ d (fun y => !decide (k₁ y = k₁ x)) hrespNe rem
        have hremNe : rem.filter (fun y => !decide (k₁ y = k₁ x)) =
            rest.filter (fun y => !decide (k₁ y = k₁ x)) := by
          simp only [rem, List.filter_filter]
          apply List.filter_congr
          intro y _
          cases h1 : decide (k₁ y = k₁ x) with
          | true => simp
          | false =>
            have hne : k₂ y ≠ k₂ x := fun heq => by
              have := href y x heq; simp [this] at h1
            simp [hne]
        simp only [groupBy, List.headD_cons]
        change Forall2 _
          ((fg1 :: (groupBy k₂ rem).filter (fun g => decide (k₁ (g.headD d) = k₁ x))) ::
            groupBy (fun fg => k₁ (fg.headD d))
              ((groupBy k₂ rem).filter (fun g => !decide (k₁ (g.headD d) = k₁ x))))
          ((x :: rest.filter (fun y => decide (k₁ y = k₁ x))) ::
            groupBy k₁ (rest.filter (fun y => !decide (k₁ y = k₁ x))))
        rw [hfEq, hfNe, hremNe]
        apply Forall2.cons
        · refine ⟨List.cons_ne_nil _ _, ?_, ?_, rfl, ?_, ?_⟩
          · intro fg hfg
            rcases List.mem_cons.mp hfg with rfl | hmem
            · exact List.cons_ne_nil _ _
            · exact groupBy_nonempty k₂ _ fg hmem
          · simp only [List.flatten_cons, fg1, List.cons_append]
            apply List.Perm.cons
            have h1 : (groupBy k₂ (rem.filter (fun y => decide (k₁ y = k₁ x)))).flatten.Perm
                (rem.filter (fun y => decide (k₁ y = k₁ x))) :=
              atp_groupBy_flatten_perm k₂ _
            have h2 : rest.filter (fun y => decide (k₂ y = k₂ x)) =
                (rest.filter (fun y => decide (k₁ y = k₁ x))).filter (fun y => decide (k₂ y = k₂ x)) := by
              rw [List.filter_filter]
              apply List.filter_congr
              intro y _
              cases h2y : decide (k₂ y = k₂ x) with
              | false => simp
              | true => simp [href y x (decide_eq_true_eq.mp h2y)]
            have h3 : rem.filter (fun y => decide (k₁ y = k₁ x)) =
                (rest.filter (fun y => decide (k₁ y = k₁ x))).filter (fun y => !decide (k₂ y = k₂ x)) := by
              simp only [rem, List.filter_filter]
              apply List.filter_congr
              intro y _
              exact Bool.and_comm _ _
            rw [h3] at h1 ⊢
            rw [h2]
            exact (h1.append_left _).trans (atp_filter_append_perm _ _)
          · intro fg hfg y hy
            simp only [List.headD_cons]
            rcases List.mem_cons.mp hfg with rfl | hmem
            · rcases List.mem_cons.mp hy with rfl | hfy
              · rfl
              · exact href y x (decide_eq_true_eq.mp (List.mem_filter.mp hfy).2)
            · have hyMem := groupBy_mem_subset k₂ _ fg hmem y hy
              exact decide_eq_true_eq.mp (List.mem_filter.mp hyMem).2
          · have hpw : (groupBy k₂ (x :: rest)).Pairwise
                (fun g1 g2 => k₂ (g1.headD d) ≠ k₂ (g2.headD d)) :=
              atp_groupBy_pairwise_key k₂ d (x :: rest)
            simp only [groupBy] at hpw
            rw [List.pairwise_cons] at hpw
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ?_⟩
            · intro hmem
              obtain ⟨fg, hfg, hkeq⟩ := List.mem_map.mp hmem
              have hfgIn : fg ∈ (groupBy k₂ rem).filter (fun g => decide (k₁ (g.headD d) = k₁ x)) := by
                rw [hfEq]; exact hfg
              exact hpw.1 fg (List.mem_filter.mp hfgIn).1 hkeq.symm
            · have hpwSub : ((groupBy k₂ rem).filter (fun g => decide (k₁ (g.headD d) = k₁ x))).Pairwise
                  (fun g1 g2 => k₂ (g1.headD d) ≠ k₂ (g2.headD d)) := hpw.2.filter _
              rw [hfEq] at hpwSub
              exact List.pairwise_map.mpr hpwSub
        · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
  exact aux xs.length xs (Nat.le_refl _)

omit [Scalar α] [DecidableEq α] in
private theorem atp_groupBy_all_same {β κ : Type} [DecidableEq κ]
    (key : β → κ) (c : κ) (xs : List β) (hall : ∀ x ∈ xs, key x = c) :
    groupBy key xs = if xs.isEmpty then [] else [xs] := by
  cases xs with
  | nil => simp [groupBy]
  | cons x rest =>
    simp only [groupBy, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hkx : key x = c := hall x List.mem_cons_self
    have hf1 : rest.filter (fun y => decide (key y = key x)) = rest :=
      List.filter_eq_self.mpr fun y hy => by
        simp [hall y (List.mem_cons_of_mem _ hy), hkx]
    have hf2 : rest.filter (fun y => !decide (key y = key x)) = [] :=
      List.filter_eq_nil_iff.mpr fun y hy => by
        simp [hall y (List.mem_cons_of_mem _ hy), hkx]
    rw [hf1, hf2]
    simp [groupBy]

omit [Scalar α] [DecidableEq α] in
private theorem atp_groupBy_unique_keys {β κ : Type} [DecidableEq κ]
    (key : β → κ) (xs : List β) (hpw : xs.Pairwise (fun a b => key a ≠ key b)) :
    groupBy key xs = xs.map fun x => [x] := by
  induction xs with
  | nil => simp [groupBy]
  | cons x rest ih =>
    rw [List.pairwise_cons] at hpw
    simp only [groupBy, List.map_cons]
    have hf1 : rest.filter (fun y => decide (key y = key x)) = [] :=
      List.filter_eq_nil_iff.mpr fun y hy => by
        simp only [decide_eq_true_eq]
        exact fun h => hpw.1 y hy h.symm
    have hf2 : rest.filter (fun y => !decide (key y = key x)) = rest :=
      List.filter_eq_self.mpr fun y hy => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact fun h => hpw.1 y hy h.symm
    rw [hf1, hf2, ih hpw.2]

omit [Scalar α] [DecidableEq α] in
private theorem atp_groupBy_append {β κ : Type} [DecidableEq κ]
    (key : β → κ) (d : β) (a b : List β) :
    Forall2 (fun (coarse : List (List β)) (orig : List β) =>
      coarse ≠ [] ∧ (∀ fg ∈ coarse, fg ≠ []) ∧
      coarse.flatten = orig ∧
      (coarse.headD []).headD d = orig.headD d)
      (groupBy (fun fg => key (fg.headD d)) (groupBy key a ++ groupBy key b))
      (groupBy key (a ++ b)) := by
  have aux : ∀ (n : Nat) (a b : List β), a.length ≤ n →
      Forall2 (fun (coarse : List (List β)) (orig : List β) =>
        coarse ≠ [] ∧ (∀ fg ∈ coarse, fg ≠ []) ∧
        coarse.flatten = orig ∧
        (coarse.headD []).headD d = orig.headD d)
        (groupBy (fun fg => key (fg.headD d)) (groupBy key a ++ groupBy key b))
        (groupBy key (a ++ b)) := by
    intro n; induction n with
    | zero =>
      intro a b hl
      cases a with
      | nil =>
        simp only [groupBy, List.nil_append]
        rw [atp_groupBy_unique_keys _ _ (atp_groupBy_pairwise_key key d b)]
        have hne : ∀ g ∈ groupBy key b, g ≠ [] := groupBy_nonempty key b
        clear hl
        generalize groupBy key b = gb at hne ⊢
        induction gb with
        | nil => exact .nil
        | cons g gs ihg =>
          exact .cons
            ⟨List.cons_ne_nil _ _,
             fun fg hfg => by simp at hfg; subst hfg; exact hne fg List.mem_cons_self,
             by simp, by simp⟩
            (ihg fun x hx => hne x (List.mem_cons_of_mem _ hx))
      | cons _ _ => simp at hl
    | succ m ih =>
      intro a b hl
      cases a with
      | nil =>
        exact ih [] b (Nat.zero_le m)
      | cons x rest =>
        let fg1 := x :: rest.filter (fun y => decide (key y = key x))
        let remA := rest.filter (fun y => !decide (key y = key x))
        have hrespEq : ∀ u v, key u = key v → decide (key u = key x) = decide (key v = key x) := by
          intro u v huv; rw [huv]
        have hrespNe : ∀ u v, key u = key v → (!decide (key u = key x)) = (!decide (key v = key x)) := by
          intro u v huv; rw [huv]
        have haEq : (groupBy key remA).filter (fun g => decide (key (g.headD d) = key x)) = [] := by
          rw [atp_groupBy_filter_respects key d _ hrespEq remA]
          have hnil : remA.filter (fun y => decide (key y = key x)) = [] := by
            simp only [remA, List.filter_filter]
            exact List.filter_eq_nil_iff.mpr fun y _ => by simp
          rw [hnil]; simp [groupBy]
        have haNe : (groupBy key remA).filter (fun g => !decide (key (g.headD d) = key x)) =
            groupBy key remA := by
          rw [atp_groupBy_filter_respects key d _ hrespNe remA]
          have hself : remA.filter (fun y => !decide (key y = key x)) = remA := by
            simp only [remA, List.filter_filter]
            apply List.filter_congr; intro y _; simp
          rw [hself]
        have hbEq : (groupBy key b).filter (fun g => decide (key (g.headD d) = key x)) =
            groupBy key (b.filter (fun y => decide (key y = key x))) :=
          atp_groupBy_filter_respects key d _ hrespEq b
        have hbNe : (groupBy key b).filter (fun g => !decide (key (g.headD d) = key x)) =
            groupBy key (b.filter (fun y => !decide (key y = key x))) :=
          atp_groupBy_filter_respects key d _ hrespNe b
        simp only [groupBy, List.cons_append, List.headD_cons, List.filter_append]
        change Forall2 _
          ((fg1 :: ((groupBy key remA).filter (fun g => decide (key (g.headD d) = key x)) ++
            (groupBy key b).filter (fun g => decide (key (g.headD d) = key x)))) ::
            groupBy (fun fg => key (fg.headD d))
              ((groupBy key remA).filter (fun g => !decide (key (g.headD d) = key x)) ++
                (groupBy key b).filter (fun g => !decide (key (g.headD d) = key x))))
          ((x :: (rest.filter (fun y => decide (key y = key x)) ++
            b.filter (fun y => decide (key y = key x)))) ::
            groupBy key (remA ++ b.filter (fun y => !decide (key y = key x))))
        rw [haEq, List.nil_append, hbEq, haNe, hbNe]
        apply Forall2.cons
        · refine ⟨List.cons_ne_nil _ _, ?_, ?_, rfl⟩
          · intro fg hfg
            rcases List.mem_cons.mp hfg with rfl | hmem
            · exact List.cons_ne_nil _ _
            · exact groupBy_nonempty key _ fg hmem
          · simp only [List.flatten_cons, fg1, List.cons_append]
            congr 1; congr 1
            have hall : ∀ y ∈ b.filter (fun y => decide (key y = key x)), key y = key x :=
              fun y hy => decide_eq_true_eq.mp (List.mem_filter.mp hy).2
            rw [atp_groupBy_all_same key (key x) _ hall]
            cases hb : b.filter (fun y => decide (key y = key x)) with
            | nil => simp
            | cons _ _ => simp
        · exact ih remA (b.filter (fun y => !decide (key y = key x)))
            (Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega))
  exact aux a.length a b (Nat.le_refl _)

omit [Scalar α] [DecidableEq α] in
private theorem atp_map_eq_of_forall2_mem {β γ δ : Type} {R : β → γ → Prop}
    {xs : List β} {ys : List γ} {f : β → δ} {g : γ → δ}
    (h : Forall2 R xs ys) (heq : ∀ x ∈ xs, ∀ y, R x y → f x = g y) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons hxy _ ih =>
    simp only [List.map_cons]
    congr 1
    · exact heq _ List.mem_cons_self _ hxy
    · exact ih fun x hx y hrel => heq x (List.mem_cons_of_mem _ hx) y hrel

omit [Scalar α] [DecidableEq α] in
private theorem atp_flatten_length {β : Type} :
    ∀ gss : List (List β), gss.flatten.length = (gss.map List.length).sum
  | [] => rfl
  | g :: gs => by simp [List.flatten_cons, atp_flatten_length gs]

omit [Scalar α] [DecidableEq α] in
private theorem atp_flatten_map {β γ : Type} (f : β → γ) :
    ∀ gss : List (List β), (gss.map (List.map f)).flatten = gss.flatten.map f
  | [] => rfl
  | g :: gs => by simp only [List.map_cons, List.flatten_cons, List.map_append, atp_flatten_map f gs]

omit [Scalar α] [DecidableEq α] in
private theorem atp_filterMap_flatten {β γ : Type} (f : β → Option γ) :
    ∀ gss : List (List β), (gss.map (List.filterMap f)).flatten = gss.flatten.filterMap f
  | [] => rfl
  | g :: gs => by
    simp only [List.map_cons, List.flatten_cons, List.filterMap_append, atp_filterMap_flatten f gs]

omit [Scalar α] [DecidableEq α] in
private theorem atp_filterMap_perm {β γ : Type} (f : β → Option γ) {xs ys : List β}
    (h : xs.Perm ys) : (xs.filterMap f).Perm (ys.filterMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
    simp only [List.filterMap_cons]
    cases f x with
    | none => exact ih
    | some v => exact ih.cons v
  | swap x y _ =>
    simp only [List.filterMap_cons]
    cases f x <;> cases f y
    · exact .refl _
    · exact .refl _
    · exact .refl _
    · exact .swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

omit [Scalar α] [DecidableEq α] in
private theorem atp_nodup_filterMap_id {β : Type} :
    ∀ {xs : List (Option β)}, xs.Nodup → (xs.filterMap id).Nodup
  | [], _ => .nil
  | none :: rest, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [List.filterMap_cons, id]
    exact atp_nodup_filterMap_id hnd.2
  | some v :: rest, hnd => by
    simp only [List.nodup_cons] at hnd
    simp only [List.filterMap_cons, id, List.nodup_cons]
    refine ⟨fun hv => hnd.1 ?_, atp_nodup_filterMap_id hnd.2⟩
    obtain ⟨o, ho, hsome⟩ := List.mem_filterMap.mp hv
    cases o with
    | none => cases hsome
    | some w => cases hsome; exact ho

omit [Scalar α] [DecidableEq α] in
private theorem atp_nodup_perm_of_mem_iff {β : Type} [DecidableEq β] :
    ∀ {xs ys : List β}, xs.Nodup → ys.Nodup → (∀ x, x ∈ xs ↔ x ∈ ys) → xs.Perm ys
  | [], ys, _, _, hiff => by
    cases ys with
    | nil => exact .nil
    | cons y _ => exact absurd ((hiff y).mpr List.mem_cons_self) (List.not_mem_nil)
  | x :: xs, ys, hndx, hndy, hiff => by
    simp only [List.nodup_cons] at hndx
    have hxIn : x ∈ ys := (hiff x).mp List.mem_cons_self
    have hpermY : (x :: ys.erase x).Perm ys := (List.perm_cons_erase hxIn).symm
    have hndErase : (ys.erase x).Nodup := hndy.erase x
    have hiffRest : ∀ z, z ∈ xs ↔ z ∈ ys.erase x := by
      intro z
      constructor
      · intro hz
        have hne : z ≠ x := fun h => hndx.1 (h ▸ hz)
        exact (List.mem_erase_of_ne hne).mpr ((hiff z).mp (List.mem_cons_of_mem _ hz))
      · intro hz
        have hmemY : z ∈ ys := List.mem_of_mem_erase hz
        have hne : z ≠ x := fun h => by
          rw [h] at hz
          have hndCons : (x :: ys.erase x).Nodup := (hpermY.nodup_iff).mpr hndy
          exact (List.nodup_cons.mp hndCons).1 hz
        rcases List.mem_cons.mp ((hiff z).mpr hmemY) with rfl | hrest
        · exact absurd rfl hne
        · exact hrest
    exact ((atp_nodup_perm_of_mem_iff hndx.2 hndErase hiffRest).cons x).trans hpermY

omit [Scalar α] [DecidableEq α] in
private theorem atp_zip_map_fst_snd :
    ∀ {xs : List (String × Option α)} {ns : List String},
      xs.map Prod.fst = ns → ns.zip (xs.map Prod.snd) = xs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, b) :: rest, n :: nrest, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    exact congrArg ((a, b) :: ·) (atp_zip_map_fst_snd hrest)

omit [Scalar α] [DecidableEq α] in
private theorem atp_zip_fst_of_len :
    ∀ {ns : List String} {vs : List (Option α)},
      ns.length = vs.length → (ns.zip vs).map Prod.fst = ns
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | n :: nrest, v :: vrest, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    exact congrArg (n :: ·) (atp_zip_fst_of_len h)

private theorem atp_evalSelect_row_names_of_arity (db : Tables α) (S : Stack α) :
    ∀ (q : Select), branchesMatchArity q = true →
      ∀ (row : OutRow α), row ∈ evalSelect db S q → row.map Prod.fst = q.outputNames
  | .mk d items froms filter grp ord off lim, _, row, hmem => by
    unfold evalSelect at hmem
    have hwin : ∀ {rows : List (OutRow α)}, row ∈ window off lim rows → row ∈ rows := by
      intro rows h
      unfold window at h
      split at h
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
      · exact List.mem_of_mem_drop h
    have h1 := mem_sortBy.mp (hwin hmem)
    have h2 : ∃ p : Level α × List (Level α), row = evalItems db (S ++ [p.1]) p.2 items := by
      cases d with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp h1
        exact ⟨p, rfl⟩
      | true =>
        simp only [↓reduceIte] at h1
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp (mem_uniqueBy_id.mp h1)
        exact ⟨p, rfl⟩
    obtain ⟨p, rfl⟩ := h2
    exact evalItems_map_fst db (S ++ [p.1]) p.2 items
  | .unionAll names a b, har, row, hmem => by
    simp only [branchesMatchArity, Bool.and_eq_true, beq_iff_eq] at har
    obtain ⟨⟨⟨hal, hbl⟩, hba⟩, hbb⟩ := har
    unfold evalSelect at hmem
    simp only [Select.outputNames]
    rcases List.mem_append.mp hmem with ha | hb
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      have hrn := atp_evalSelect_row_names_of_arity db S a hba r hr
      apply atp_zip_fst_of_len
      have hlen : (r.map Prod.fst).length = a.outputNames.length := congrArg List.length hrn
      simp only [List.length_map] at hlen ⊢
      omega
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      have hrn := atp_evalSelect_row_names_of_arity db S b hbb r hr
      apply atp_zip_fst_of_len
      have hlen : (r.map Prod.fst).length = b.outputNames.length := congrArg List.length hrn
      simp only [List.length_map] at hlen ⊢
      omega

end CoreLemmas

/-! ## Pass 1: Two-Phase (Local/Global) Aggregate Splitting (`agg.two-phase`) -/

/-- Decomposable aggregate kinds supported by two-phase splitting and `UNION ALL` pushdown. -/
private inductive AtpAggKind where
  | countStar
  | count (arg : Expr)
  | sum (arg : Expr)
  | min (arg : Expr)
  | max (arg : Expr)

/-- Classify an expression as a decomposable aggregate, if applicable. -/
private def atpClassifyAgg : Expr → Option AtpAggKind
  | .countStar => some .countStar
  | .agg .count arg => some (.count arg)
  | .agg .sum arg => some (.sum arg)
  | .agg .min arg => some (.min arg)
  | .agg .max arg => some (.max arg)
  | _ => none

/-- Local partial aggregate expression for `kind`. -/
private def atpLocalAggExpr : AtpAggKind → Expr
  | .countStar => .countStar
  | .count arg => .agg .count arg
  | .sum arg => .agg .sum arg
  | .min arg => .agg .min arg
  | .max arg => .agg .max arg

/-- Global rollup expression for `kind` referencing partial column `alias` at `(lvl, 0)`. -/
private def atpGlobalAggExpr (lvl : Nat) (alias : String) : AtpAggKind → Expr
  | .countStar => atpCoalesceZero (.agg .sum (.col lvl 0 alias))
  | .count _ => atpCoalesceZero (.agg .sum (.col lvl 0 alias))
  | .sum _ => .agg .sum (.col lvl 0 alias)
  | .min _ => .agg .min (.col lvl 0 alias)
  | .max _ => .agg .max (.col lvl 0 alias)

/-- Plan the local partial aggregates and global outer items for a grouped `SELECT`.
Returns `some (localAggItems, outerItems, hasAgg)` if every item is either a decomposable
aggregate or (when `ks ≠ []`) a group-key expression with no embedded aggregates. -/
private def atpPlanTwoPhaseItems (lvl : Nat) (ks : List Expr) :
    List (Expr × String) → Nat → Option (List (Expr × String) × List (Expr × String) × Bool)
  | [], _ => some ([], [], false)
  | (e, outName) :: rest, aggIdx =>
    match atpClassifyAgg e with
    | some kind =>
      match atpPlanTwoPhaseItems lvl ks rest (aggIdx + 1) with
      | some (locRest, outRest, _) =>
        let alias := atpAggCol aggIdx
        some ((atpLocalAggExpr kind, alias) :: locRest,
              (atpGlobalAggExpr lvl alias kind, outName) :: outRest,
              true)
      | none => none
    | none =>
      if ks.isEmpty then none
      else if atpNoAgg e then
        match atpFindKeyIdx e ks 0 with
        | some kIdx =>
          match atpPlanTwoPhaseItems lvl ks rest aggIdx with
          | some (locRest, outRest, hasAgg) =>
            some (locRest, (.col lvl 0 (atpKeyCol kIdx), outName) :: outRest, hasAgg)
          | none => none
        | none => none
      else none

private theorem atpPlanTwoPhaseItems_names (lvl : Nat) (ks : List Expr) :
    ∀ (items : List (Expr × String)) (aggIdx : Nat) (loc out : List (Expr × String)) (ha : Bool),
      atpPlanTwoPhaseItems lvl ks items aggIdx = some (loc, out, ha) →
      out.map Prod.snd = items.map Prod.snd
  | [], _, _, _, _, h => by cases h; rfl
  | (e, outName) :: rest, aggIdx, loc, out, ha, h => by
    simp only [atpPlanTwoPhaseItems] at h
    cases hc : atpClassifyAgg e with
    | some kind =>
      rw [hc] at h
      cases hp : atpPlanTwoPhaseItems lvl ks rest (aggIdx + 1) with
      | none => rw [hp] at h; cases h
      | some tri =>
        rcases tri with ⟨lr, or_, hr⟩
        rw [hp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [List.map_cons]
        exact congrArg (outName :: ·) (atpPlanTwoPhaseItems_names lvl ks rest (aggIdx + 1) lr or_ hr hp)
    | none =>
      rw [hc] at h
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases hf : atpFindKeyIdx e ks 0 with
          | none => rw [hf] at h; cases h
          | some kIdx =>
            rw [hf] at h
            cases hp : atpPlanTwoPhaseItems lvl ks rest aggIdx with
            | none => rw [hp] at h; cases h
            | some tri =>
              rcases tri with ⟨lr, or_, hr⟩
              rw [hp] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [List.map_cons]
              exact congrArg (outName :: ·) (atpPlanTwoPhaseItems_names lvl ks rest aggIdx lr or_ hr hp)
        · cases h

/-- Extract the first column reference at level `lvl` inside `e` not already in `ks`. -/
private def atpFirstExtraCol (lvl : Nat) (ks : List Expr) : Expr → Option Expr
  | c@(.col l _ _) =>
    if l == lvl && !ks.any (exprSynEq c) then some c else none
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    atpFirstExtraCol lvl ks a <|> atpFirstExtraCol lvl ks b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => atpFirstExtraCol lvl ks a
  | _ => none

/-- Pick a default `extraPartitionKeys` list from the aggregate arguments of `items`. -/
private def atpPickExtraKeys (lvl : Nat) (ks : List Expr) : List (Expr × String) → List Expr
  | [] => []
  | (e, _) :: rest =>
    match atpClassifyAgg e with
    | some (.count arg) | some (.sum arg) | some (.min arg) | some (.max arg) =>
      match atpFirstExtraCol lvl ks arg with
      | some c => [c]
      | none => atpPickExtraKeys lvl ks rest
    | _ => atpPickExtraKeys lvl ks rest

/-- Split one grouped `Select` into local partial aggregation (grouped by `ks ++ extraKeys`)
followed by global rollup (grouped by `ks`). -/
def aggTwoPhaseSplitSelect (extraKeys : List Expr) (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter (some ks) ord off lim) =>
    if atpNoAggExprs ks then
      match atpPlanTwoPhaseItems lvl ks items 0 with
      | some (locAggs, outerItems, true) =>
        let innerItems := atpKeyInnerItems ks 0 ++ locAggs
        if atpNodupStr (innerItems.map Prod.snd) then
          let innerSelect := Select.mk false innerItems froms filter (some (ks ++ extraKeys)) [] 0 none
          let outerKs := atpOuterKeyExprs lvl ks 0
          Select.mk d outerItems [.item (.derived innerSelect)] [] (some outerKs) ord off lim
        else q
      | _ => q
    else q
  | q => q

/-- **`aggTwoPhaseSplitWith`** (`agg.two-phase`): two-phase local/global aggregate splitting
with explicit `extraPartitionKeys` on the top-level `Select` (and `UNION ALL` branches). -/
def aggTwoPhaseSplitWith (extraPartitionKeys : List Expr) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (aggTwoPhaseSplitSelect extraPartitionKeys) 0

/-- **`aggTwoPhaseSplit`** (`agg.two-phase`): bottom-up certified two-phase local/global
aggregate splitting using automatically chosen partition keys. -/
def aggTwoPhaseSplit (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it)
    (fun lvl s =>
      match s with
      | .mk _ items _ _ (some ks) _ _ _ =>
        aggTwoPhaseSplitSelect (atpPickExtraKeys lvl ks items) lvl s
      | _ => s)
    0

private theorem aggTwoPhaseSplitSelect_outputNames (extraKeys : List Expr) (lvl : Nat) :
    ∀ q : Select, (aggTwoPhaseSplitSelect extraKeys lvl q).outputNames = q.outputNames
  | .mk d items froms filter (some ks) ord off lim => by
    simp only [aggTwoPhaseSplitSelect]
    split
    · cases hp : atpPlanTwoPhaseItems lvl ks items 0 with
      | none => rfl
      | some tri =>
        rcases tri with ⟨locAggs, outerItems, ha⟩
        cases ha with
        | false => rfl
        | true =>
          dsimp only
          split
          · simp only [Select.outputNames]
            exact atpPlanTwoPhaseItems_names lvl ks items 0 locAggs outerItems true hp
          · rfl
    · rfl
  | .mk _ _ _ _ none _ _ _ | .unionAll .. => rfl

theorem aggTwoPhaseSplitWith_outputNames (extraPartitionKeys : List Expr) (q : Query) :
    (aggTwoPhaseSplitWith extraPartitionKeys q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (aggTwoPhaseSplitSelect_outputNames extraPartitionKeys) 0 q

theorem aggTwoPhaseSplit_outputNames (q : Query) :
    (aggTwoPhaseSplit q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _
    (fun lvl s => by
      cases s with
      | unionAll _ _ _ => rfl
      | mk _ items _ _ grp _ _ _ =>
        cases grp with
        | none => rfl
        | some ks => exact aggTwoPhaseSplitSelect_outputNames (atpPickExtraKeys lvl ks items) lvl _)
    0 q

section TwoPhaseSound
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Evaluate a single decomposable aggregate rollup over a partition `coarse` of `orig`. -/
private theorem atp_evalGlobalAgg_eq (hl : TwoPhaseAggLaws α) (db : Tables α) (S : Stack α)
    (innerItems : List (Expr × String)) (hnd : (innerItems.map Prod.snd).Nodup)
    (alias : String) (kind : AtpAggKind) (hmem : (atpLocalAggExpr kind, alias) ∈ innerItems)
    (outerCur : Level α) (coarse : List (List (Level α))) (orig : List (Level α))
    (hperm : coarse.flatten.Perm orig) :
    evalExpr db (S ++ [outerCur])
      (coarse.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])
      (atpGlobalAggExpr S.length alias kind) =
    evalExpr db (S ++ [orig.headD []]) orig (atpLocalAggExpr kind) := by
  have hlookup : ∀ fg : List (Level α),
      lookupCol ((S ++ [outerCur]).dropLast ++
        [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]]) S.length 0 alias =
      evalExpr db (S ++ [fg.headD []]) fg (atpLocalAggExpr kind) := by
    intro fg
    simp only [List.dropLast_concat, lookupCol,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    have hndRow : ((evalItems db (S ++ [fg.headD []]) fg innerItems).map Prod.fst).Nodup := by
      rw [evalItems_map_fst]; exact hnd
    have hmemRow : (alias, evalExpr db (S ++ [fg.headD []]) fg (atpLocalAggExpr kind)) ∈
        evalItems db (S ++ [fg.headD []]) fg innerItems := by
      rw [evalItems_eq]
      exact List.mem_map.mpr ⟨(atpLocalAggExpr kind, alias), hmem, rfl⟩
    exact lookupCell_nodup_mem hndRow hmemRow
  cases kind with
  | countStar =>
    have hsum : evalExpr db (S ++ [outerCur])
        (coarse.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])
        (.agg .sum (.col S.length 0 alias)) =
        some (Scalar.ofNat (α := α) orig.length) := by
      simp only [evalExpr, List.map_map, Function.comp_def]
      have hcongr :
          (coarse.map fun fg => lookupCol ((S ++ [outerCur]).dropLast ++
            [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]]) S.length 0 alias) =
          (coarse.map List.length).map (fun n => some (Scalar.ofNat (α := α) n)) := by
        rw [List.map_map]
        apply List.map_congr_left; intro fg _
        rw [hlookup fg]; rfl
      rw [hcongr, hl.sum_ofNat, ← atp_flatten_length coarse, hperm.length_eq]
    simpa [atpGlobalAggExpr, atpLocalAggExpr, evalExpr] using
      atp_evalExpr_coalesceZero_some db (S ++ [outerCur]) _ _ _ hsum
  | count arg =>
    let f : Level α → Option α := fun lv => evalExpr db (S ++ [lv]) [] arg
    have hsum : evalExpr db (S ++ [outerCur])
        (coarse.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])
        (.agg .sum (.col S.length 0 alias)) =
        some (Scalar.ofNat (α := α) ((orig.map f).filterMap id).length) := by
      simp only [evalExpr, List.map_map, Function.comp_def]
      have hcongr :
          (coarse.map fun fg => lookupCol ((S ++ [outerCur]).dropLast ++
            [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]]) S.length 0 alias) =
          (coarse.map fun fg => ((fg.map f).filterMap id).length).map
            (fun n => some (Scalar.ofNat (α := α) n)) := by
        rw [List.map_map]
        apply List.map_congr_left; intro fg _
        rw [hlookup fg]
        simp only [atpLocalAggExpr, evalExpr, aggCells, List.dropLast_concat, Function.comp_def, f]
      rw [hcongr, hl.sum_ofNat]
      have hlen : (coarse.map fun fg => ((fg.map f).filterMap id).length).sum =
          ((orig.map f).filterMap id).length := by
        have h1 : (coarse.map fun fg => ((fg.map f).filterMap id).length).sum =
            ((coarse.map fun fg => (fg.map f).filterMap id).flatten).length := by
          rw [atp_flatten_length, List.map_map]; rfl
        rw [h1]
        have h2 : (coarse.map fun fg => (fg.map f).filterMap id).flatten =
            ((coarse.map (List.map f)).map (List.filterMap id)).flatten := by
          rw [List.map_map]; rfl
        rw [h2, atp_filterMap_flatten, atp_flatten_map]
        exact (atp_filterMap_perm id (hperm.map f)).length_eq
      rw [hlen]
    have hres := atp_evalExpr_coalesceZero_some db (S ++ [outerCur]) _ _ _ hsum
    simpa [atpGlobalAggExpr, atpLocalAggExpr, evalExpr, aggCells, List.dropLast_concat, f] using hres
  | sum arg =>
    let f : Level α → Option α := fun lv => evalExpr db (S ++ [lv]) [] arg
    simp only [atpGlobalAggExpr, atpLocalAggExpr, evalExpr, List.map_map, Function.comp_def,
      List.dropLast_concat]
    have hcongr :
        (coarse.map fun fg => lookupCol (S ++
          [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]]) S.length 0 alias) =
        (coarse.map (List.map f)).map (aggCells .sum) := by
      rw [List.map_map]
      apply List.map_congr_left; intro fg _
      have hl1 := hlookup fg
      simp only [List.dropLast_concat] at hl1
      rw [hl1]
      simp only [atpLocalAggExpr, evalExpr, List.dropLast_concat, Function.comp_def, f]
    rw [hcongr, hl.sum_flatten, atp_flatten_map]
    exact hl.sum_perm (hperm.map f)
  | min arg =>
    let f : Level α → Option α := fun lv => evalExpr db (S ++ [lv]) [] arg
    simp only [atpGlobalAggExpr, atpLocalAggExpr, evalExpr, List.map_map, Function.comp_def,
      List.dropLast_concat]
    have hcongr :
        (coarse.map fun fg => lookupCol (S ++
          [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]]) S.length 0 alias) =
        (coarse.map (List.map f)).map (aggCells .min) := by
      rw [List.map_map]
      apply List.map_congr_left; intro fg _
      have hl1 := hlookup fg
      simp only [List.dropLast_concat] at hl1
      rw [hl1]
      simp only [atpLocalAggExpr, evalExpr, List.dropLast_concat, Function.comp_def, f]
    rw [hcongr, hl.min_flatten, atp_flatten_map]
    exact hl.min_perm (hperm.map f)
  | max arg =>
    let f : Level α → Option α := fun lv => evalExpr db (S ++ [lv]) [] arg
    simp only [atpGlobalAggExpr, atpLocalAggExpr, evalExpr, List.map_map, Function.comp_def,
      List.dropLast_concat]
    have hcongr :
        (coarse.map fun fg => lookupCol (S ++
          [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]]) S.length 0 alias) =
        (coarse.map (List.map f)).map (aggCells .max) := by
      rw [List.map_map]
      apply List.map_congr_left; intro fg _
      have hl1 := hlookup fg
      simp only [List.dropLast_concat] at hl1
      rw [hl1]
      simp only [atpLocalAggExpr, evalExpr, List.dropLast_concat, Function.comp_def, f]
    rw [hcongr, hl.max_flatten, atp_flatten_map]
    exact hl.max_perm (hperm.map f)

private theorem atp_evalTwoPhaseItems_eq (hl : TwoPhaseAggLaws α) (db : Tables α) (S : Stack α)
    (ks : List Expr) (innerItems : List (Expr × String))
    (hnd : (innerItems.map Prod.snd).Nodup)
    (hkeysIn : ∀ (off : Nat) (e : Expr), ks[off]? = some e → (e, atpKeyCol off) ∈ innerItems)
    (outerCur : Level α) (coarse : List (List (Level α))) (orig : List (Level α))
    (hperm : coarse.flatten.Perm orig)
    (hhead : ks ≠ [] →
      ∃ fg0, outerCur = [lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems)] ∧
        fg0.headD [] = orig.headD []) :
    ∀ (items : List (Expr × String)) (aggIdx : Nat)
      (locAggs outerItems : List (Expr × String)) (ha : Bool),
      atpPlanTwoPhaseItems S.length ks items aggIdx = some (locAggs, outerItems, ha) →
      (∀ p ∈ locAggs, p ∈ innerItems) →
      evalItems db (S ++ [outerCur])
        (coarse.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])
        outerItems =
      evalItems db (S ++ [orig.headD []]) orig items
  | [], _, _, _, _, hplan, _ => by cases hplan; rfl
  | (e, outName) :: rest, aggIdx, locAggs, outerItems, ha, hplan, hlocIn => by
    simp only [atpPlanTwoPhaseItems] at hplan
    cases hc : atpClassifyAgg e with
    | some kind =>
      rw [hc] at hplan
      cases hp : atpPlanTwoPhaseItems S.length ks rest (aggIdx + 1) with
      | none => rw [hp] at hplan; cases hplan
      | some tri =>
        rcases tri with ⟨lr, or_, hr⟩
        rw [hp] at hplan
        simp only [Option.some.injEq, Prod.mk.injEq] at hplan
        obtain ⟨rfl, rfl, rfl⟩ := hplan
        simp only [evalItems]
        have heEq : atpLocalAggExpr kind = e := by
          cases e <;> simp [atpClassifyAgg] at hc
          · subst hc; rfl
          · rename_i fn arg; cases fn <;> simp at hc <;> (subst hc; rfl)
        congr 1
        · congr 1
          rw [← heEq]
          exact atp_evalGlobalAgg_eq hl db S innerItems hnd (atpAggCol aggIdx) kind
            (hlocIn _ List.mem_cons_self) outerCur coarse orig hperm
        · exact atp_evalTwoPhaseItems_eq hl db S ks innerItems hnd hkeysIn outerCur coarse orig
            hperm hhead rest (aggIdx + 1) lr or_ hr hp
            (fun p hpMem => hlocIn p (List.mem_cons_of_mem _ hpMem))
    | none =>
      rw [hc] at hplan
      dsimp only at hplan
      split at hplan
      · cases hplan
      · rename_i hneKs
        have hksNe : ks ≠ [] := by intro h; subst h; simp at hneKs
        split at hplan
        · rename_i hnoagg
          cases hf : atpFindKeyIdx e ks 0 with
          | none => rw [hf] at hplan; cases hplan
          | some kIdx =>
            rw [hf] at hplan
            cases hp : atpPlanTwoPhaseItems S.length ks rest aggIdx with
            | none => rw [hp] at hplan; cases hplan
            | some tri =>
              rcases tri with ⟨lr, or_, hr⟩
              rw [hp] at hplan
              simp only [Option.some.injEq, Prod.mk.injEq] at hplan
              obtain ⟨rfl, rfl, rfl⟩ := hplan
              simp only [evalItems]
              congr 1
              · congr 1
                obtain ⟨fg0, rfl, hfgHead⟩ := hhead hksNe
                obtain ⟨off, rfl, hget⟩ := atpFindKeyIdx_some hf
                simp only [Nat.zero_add] at *
                simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero]
                have hndRow : ((evalItems db (S ++ [fg0.headD []]) fg0 innerItems).map Prod.fst).Nodup := by
                  rw [evalItems_map_fst]; exact hnd
                have hmemRow : (atpKeyCol off, evalExpr db (S ++ [fg0.headD []]) fg0 e) ∈
                    evalItems db (S ++ [fg0.headD []]) fg0 innerItems := by
                  rw [evalItems_eq]
                  exact List.mem_map.mpr ⟨(e, atpKeyCol off), hkeysIn off e hget, rfl⟩
                rw [lookupCell_nodup_mem hndRow hmemRow,
                  atp_evalExpr_noAgg db (S ++ [fg0.headD []]) fg0 e hnoagg,
                  atp_evalExpr_noAgg db (S ++ [orig.headD []]) orig e hnoagg,
                  hfgHead]
              · exact atp_evalTwoPhaseItems_eq hl db S ks innerItems hnd hkeysIn outerCur coarse orig
                  hperm hhead rest aggIdx lr or_ hr hp hlocIn
        · cases hplan

private theorem aggTwoPhaseSplitSelect_sound (hl : TwoPhaseAggLaws α) (extraKeys : List Expr)
    (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (aggTwoPhaseSplitSelect extraKeys S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | none => rfl
    | some ks =>
      simp only [aggTwoPhaseSplitSelect]
      split
      · rename_i hnoaggKs
        cases hp : atpPlanTwoPhaseItems S.length ks items 0 with
        | none => rfl
        | some tri =>
          rcases tri with ⟨locAggs, outerItems, ha⟩
          cases ha with
          | false => rfl
          | true =>
            dsimp only
            split
            · rename_i hndBool
              cases ks with
              | nil =>
                -- GROUP BY () case
                have hnd : ((atpKeyInnerItems [] 0 ++ locAggs).map Prod.snd).Nodup :=
                  atpNodupStr_nodup hndBool
                let innerItems := atpKeyInnerItems [] 0 ++ locAggs
                let innerSelect := Select.mk false innerItems froms filter (some ([] ++ extraKeys)) [] 0 none
                let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
                have hkeysIn : ∀ (off : Nat) (e : Expr), ([][off]? : Option Expr) = some e →
                    (e, atpKeyCol off) ∈ innerItems := fun _ _ h => by cases h
                have hlocIn : ∀ p ∈ locAggs, p ∈ innerItems := fun p hp => List.mem_append_right _ hp
                unfold evalSelect
                apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
                have hinnerFrom :
                    ((evalFroms db S [.item (.derived innerSelect)] [[]]).filter
                      fun lv => holdsAll db (S ++ [lv]) []) =
                    (evalSelect db S innerSelect).map fun r => [lookupCell r] := by
                  simp only [evalFroms, evalItem, holdsAll, List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, List.nil_append, List.filter_eq_self.mpr (fun _ _ => rfl),
                    List.map_map, Function.comp_def]
                rw [hinnerFrom]
                simp only [atpOuterKeyExprs, List.nil_append, List.map_cons, List.map_nil]
                congr 1
                cases extraKeys with
                | nil =>
                  have hinnerEval :
                      (evalSelect db S innerSelect).map (fun r => [lookupCell r]) =
                      ([kept] : List (List (Level α))).map
                        fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)] := by
                    simp only [innerSelect, evalSelect, List.nil_append, orderRows_nil, window,
                      List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
                    rfl
                  rw [hinnerEval]
                  have hperm : ([kept] : List (List (Level α))).flatten.Perm kept := by simp
                  exact atp_evalTwoPhaseItems_eq hl db S [] innerItems hnd hkeysIn _ [kept] kept hperm
                    (fun h => absurd rfl h) items 0 locAggs outerItems true hp hlocIn
                | cons e es =>
                  let gs := groupBy (fun lv => evalKeys db (S ++ [lv]) (e :: es)) kept
                  have hinnerEval :
                      (evalSelect db S innerSelect).map (fun r => [lookupCell r]) =
                      gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)] := by
                    simp only [innerSelect, evalSelect, List.nil_append, orderRows_nil, window,
                      List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
                    rfl
                  rw [hinnerEval]
                  have hperm : gs.flatten.Perm kept := atp_groupBy_flatten_perm _ kept
                  exact atp_evalTwoPhaseItems_eq hl db S [] innerItems hnd hkeysIn _ gs kept hperm
                    (fun h => absurd rfl h) items 0 locAggs outerItems true hp hlocIn
              | cons k ks' =>
                -- Non-empty GROUP BY (k :: ks') case
                have hnd : ((atpKeyInnerItems (k :: ks') 0 ++ locAggs).map Prod.snd).Nodup :=
                  atpNodupStr_nodup hndBool
                let innerItems := atpKeyInnerItems (k :: ks') 0 ++ locAggs
                let innerSelect := Select.mk false innerItems froms filter (some ((k :: ks') ++ extraKeys)) [] 0 none
                let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
                have hkeysIn : ∀ (off : Nat) (e : Expr), (k :: ks')[off]? = some e →
                    (e, atpKeyCol off) ∈ innerItems := fun off e he =>
                  List.mem_append_left _ (by simpa using atpKeyInnerItems_mem (k :: ks') 0 off e he)
                have hlocIn : ∀ p ∈ locAggs, p ∈ innerItems := fun p hp => List.mem_append_right _ hp
                have hnoaggMem : ∀ x ∈ k :: ks', atpNoAgg x = true := atpNoAggExprs_mem hnoaggKs
                unfold evalSelect
                apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
                have hinnerFrom :
                    ((evalFroms db S [.item (.derived innerSelect)] [[]]).filter
                      fun lv => holdsAll db (S ++ [lv]) []) =
                    (evalSelect db S innerSelect).map fun r => [lookupCell r] := by
                  simp only [evalFroms, evalItem, holdsAll, List.flatMap_cons, List.flatMap_nil,
                    List.append_nil, List.nil_append, List.filter_eq_self.mpr (fun _ _ => rfl),
                    List.map_map, Function.comp_def]
                rw [hinnerFrom]
                let k1 : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) (k :: ks')
                let k2 : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) ((k :: ks') ++ extraKeys)
                let gs := groupBy k2 kept
                have hinnerEval :
                    (evalSelect db S innerSelect).map (fun r => [lookupCell r]) =
                    gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)] := by
                  simp only [innerSelect, evalSelect, List.cons_append, orderRows_nil, window,
                    List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
                  rfl
                rw [hinnerEval]
                have houterKey : ∀ fg : List (Level α),
                    evalKeys db (S ++ [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]])
                      (atpOuterKeyExprs S.length (k :: ks') 0) =
                    k1 (fg.headD []) := fun fg =>
                  atp_evalKeys_outer db S innerItems hnd (fg.headD []) fg (k :: ks') 0 hnoaggMem
                    (fun off e he => by simpa using hkeysIn off e he)
                have hgrpMap :
                    groupBy (fun lv => evalKeys db (S ++ [lv]) (atpOuterKeyExprs S.length (k :: ks') 0))
                      (gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]) =
                    (groupBy (fun fg => k1 (fg.headD [])) gs).map
                      (List.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]) := by
                  rw [groupBy_map]
                  congr 1
                  exact congrArg (fun fn => groupBy fn gs) (funext houterKey)
                simp only [atpOuterKeyExprs, List.map_map, Function.comp_def]
                change (groupBy (fun lv => evalKeys db (S ++ [lv]) (atpOuterKeyExprs S.length (k :: ks') 0))
                    (gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])).map
                    (fun g => evalItems db (S ++ [g.headD []]) g outerItems) =
                  (groupBy k1 kept).map (fun g => evalItems db (S ++ [g.headD []]) g items)
                rw [hgrpMap, List.map_map]
                have href : Forall2 (fun (coarse : List (List (Level α))) (orig : List (Level α)) =>
                    coarse ≠ [] ∧ (∀ fg ∈ coarse, fg ≠ []) ∧
                    coarse.flatten.Perm orig ∧
                    (coarse.headD []).headD [] = orig.headD [] ∧
                    (∀ fg ∈ coarse, ∀ y ∈ fg, k1 y = k1 (orig.headD [])) ∧
                    (coarse.map (fun fg => k2 (fg.headD []))).Nodup)
                    (groupBy (fun fg => k1 (fg.headD [])) gs) (groupBy k1 kept) :=
                  atp_groupBy_refine k1 k2 [] (fun a b hab => atp_evalKeys_prefix_eq db S (k :: ks') extraKeys a b hab) kept
                exact atp_map_eq_of_forall2_mem href fun coarse _ orig hrel => by
                  obtain ⟨hcNe, _, hperm, hhd, _, _⟩ := hrel
                  cases coarse with
                  | nil => exact absurd rfl hcNe
                  | cons fg0 fgs =>
                    simp only [Function.comp_def, List.map_cons, List.headD_cons] at hhd ⊢
                    exact atp_evalTwoPhaseItems_eq hl db S (k :: ks') innerItems hnd hkeysIn
                      [lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems)]
                      (fg0 :: fgs) orig hperm (fun _ => ⟨fg0, rfl, hhd⟩)
                      items 0 locAggs outerItems true hp hlocIn
            · rfl
      · rfl

/-- **`aggTwoPhaseSplitWith_sound`**: two-phase aggregate splitting with explicit
`extraPartitionKeys` preserves `evalQuery db` under `TwoPhaseAggLaws α`. -/
theorem aggTwoPhaseSplitWith_sound (hl : TwoPhaseAggLaws α) (extraPartitionKeys : List Expr)
    (db : Tables α) (q : Query) :
    evalQuery db (aggTwoPhaseSplitWith extraPartitionKeys q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (aggTwoPhaseSplitSelect_sound hl extraPartitionKeys db) [] q

/-- **`aggTwoPhaseSplit_sound`**: automatic two-phase aggregate splitting preserves
`evalQuery db` under `TwoPhaseAggLaws α`. -/
theorem aggTwoPhaseSplit_sound (hl : TwoPhaseAggLaws α) (db : Tables α) (q : Query) :
    evalQuery db (aggTwoPhaseSplit q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S s => by
      cases s with
      | unionAll _ _ _ => rfl
      | mk _ items _ _ grp _ _ _ =>
        cases grp with
        | none => rfl
        | some ks => exact aggTwoPhaseSplitSelect_sound hl (atpPickExtraKeys S.length ks items) db S _)
    [] q

end TwoPhaseSound

/-! ## Pass 2: Two-Stage `COUNT(DISTINCT k)` Split (`agg.distinct-split`) -/

/-- Find the argument `k` of the first `.agg .countDistinct k` in `items`. -/
private def atpFindDistinctTarget : List (Expr × String) → Option Expr
  | [] => none
  | (.agg .countDistinct arg, _) :: _ => some arg
  | _ :: rest => atpFindDistinctTarget rest

/-- Plan outer items for `agg.distinct-split`: every item must be either `.agg .countDistinct arg`
matching `target` (rewritten to `.agg .count (.col lvl 0 "__atp_dv")`) or a group key in `ks`. -/
private def atpPlanDistinctSplitItems (lvl : Nat) (ks : List Expr) (target : Expr) :
    List (Expr × String) → Option (List (Expr × String) × Bool)
  | [] => some ([], false)
  | (e, outName) :: rest =>
    match e with
    | .agg .countDistinct arg =>
      if exprSynEq arg target then
        match atpPlanDistinctSplitItems lvl ks target rest with
        | some (outRest, _) =>
          some ((.agg .count (.col lvl 0 atpDistinctValCol), outName) :: outRest, true)
        | none => none
      else none
    | _ =>
      if ks.isEmpty then none
      else if atpNoAgg e then
        match atpFindKeyIdx e ks 0 with
        | some kIdx =>
          match atpPlanDistinctSplitItems lvl ks target rest with
          | some (outRest, hasCnt) =>
            some ((.col lvl 0 (atpKeyCol kIdx), outName) :: outRest, hasCnt)
          | none => none
        | none => none
      else none

private theorem atpPlanDistinctSplitItems_names (lvl : Nat) (ks : List Expr) (target : Expr) :
    ∀ (items : List (Expr × String)) (out : List (Expr × String)) (hc : Bool),
      atpPlanDistinctSplitItems lvl ks target items = some (out, hc) →
      out.map Prod.snd = items.map Prod.snd
  | [], _, _, h => by cases h; rfl
  | (e, outName) :: rest, out, hc, h => by
    simp only [atpPlanDistinctSplitItems] at h
    cases e with
    | agg fn arg =>
      cases fn with
      | countDistinct =>
        dsimp only at h
        split at h
        · cases hp : atpPlanDistinctSplitItems lvl ks target rest with
          | none => rw [hp] at h; cases h
          | some pr =>
            rcases pr with ⟨or_, hr⟩
            rw [hp] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [List.map_cons]
            exact congrArg (outName :: ·) (atpPlanDistinctSplitItems_names lvl ks target rest or_ hr hp)
        · cases h
      | countStar | count | sum | avg | min | max | collect | collectDistinct | collectList =>
        simp [atpNoAgg] at h
    | _ =>
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases hf : atpFindKeyIdx _ ks 0 with
          | none => rw [hf] at h; cases h
          | some kIdx =>
            rw [hf] at h
            cases hp : atpPlanDistinctSplitItems lvl ks target rest with
            | none => rw [hp] at h; cases h
            | some pr =>
              rcases pr with ⟨or_, hr⟩
              rw [hp] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [List.map_cons]
              exact congrArg (outName :: ·) (atpPlanDistinctSplitItems_names lvl ks target rest or_ hr hp)
        · cases h

/-- Apply two-stage `COUNT(DISTINCT k)` split to one `Select` at level `lvl`. -/
def aggDistinctSplitSelect (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter (some ks) ord off lim) =>
    if atpNoAggExprs ks then
      match atpFindDistinctTarget items with
      | none => q
      | some target =>
        if atpNoAgg target then
          match atpPlanDistinctSplitItems lvl ks target items with
          | some (outerItems, true) =>
            let innerItems := atpKeyInnerItems ks 0 ++ [(target, atpDistinctValCol)]
            if atpNodupStr (innerItems.map Prod.snd) then
              let innerSelect := Select.mk false innerItems froms filter (some (ks ++ [target])) [] 0 none
              let outerKs := atpOuterKeyExprs lvl ks 0
              Select.mk d outerItems [.item (.derived innerSelect)] [] (some outerKs) ord off lim
            else q
          | _ => q
        else q
    else q
  | q => q

/-- **`aggDistinctSplit`** (`agg.distinct-split`): bottom-up two-stage `COUNT(DISTINCT k)` split. -/
def aggDistinctSplit (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) aggDistinctSplitSelect 0

private theorem aggDistinctSplitSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (aggDistinctSplitSelect lvl q).outputNames = q.outputNames
  | .mk d items froms filter (some ks) ord off lim => by
    simp only [aggDistinctSplitSelect]
    split
    · cases ht : atpFindDistinctTarget items with
      | none => rfl
      | some target =>
        dsimp only
        split
        · cases hp : atpPlanDistinctSplitItems lvl ks target items with
          | none => rfl
          | some pr =>
            rcases pr with ⟨outerItems, hc⟩
            cases hc with
            | false => rfl
            | true =>
              dsimp only
              split
              · simp only [Select.outputNames]
                exact atpPlanDistinctSplitItems_names lvl ks target items outerItems true hp
              · rfl
        · rfl
    · rfl
  | .mk _ _ _ _ none _ _ _ | .unionAll .. => rfl

theorem aggDistinctSplit_outputNames (q : Query) :
    (aggDistinctSplit q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ aggDistinctSplitSelect_outputNames 0 q

section DistinctSplitSound
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Core deduplication equivalence: when `coarse` is a list of non-empty fine groups whose
flattened elements are a permutation of `orig` and whose `target` values are pairwise distinct
and constant within each fine group, `COUNT` over the fine-group `target` values equals
`COUNT(DISTINCT target)` over `orig`. -/
private theorem atp_count_dedup_eq (db : Tables α) (S : Stack α) (target : Expr)
    (coarse : List (List (Level α))) (orig : List (Level α))
    (hnonempty : ∀ fg ∈ coarse, fg ≠ [])
    (hperm : coarse.flatten.Perm orig)
    (hconst : ∀ fg ∈ coarse, ∀ y ∈ fg,
      evalExpr db (S ++ [y]) [] target = evalExpr db (S ++ [fg.headD []]) [] target)
    (hndVals : (coarse.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target).Nodup) :
    aggCells .count (coarse.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target) =
    aggCells .countDistinct (orig.map fun lv => evalExpr db (S ++ [lv]) [] target) := by
  let vs := coarse.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target
  let ws := orig.map fun lv => evalExpr db (S ++ [lv]) [] target
  simp only [aggCells]
  congr 2
  have hnd1 : (vs.filterMap id).Nodup := atp_nodup_filterMap_id hndVals
  have hnd2 : (uniqueBy id (ws.filterMap id)).Nodup := uniqueBy_id_nodup _
  have hmemIff : ∀ a : α, a ∈ vs.filterMap id ↔ a ∈ uniqueBy id (ws.filterMap id) := by
    intro a
    rw [mem_uniqueBy_id]
    simp only [List.mem_filterMap, id, Option.some.injEq]
    constructor
    · rintro ⟨o, ho, rfl⟩
      refine ⟨some a, ?_, rfl⟩
      obtain ⟨fg, hfg, hval⟩ := List.mem_map.mp ho
      have hne := hnonempty fg hfg
      have hhdMem : fg.headD [] ∈ fg := by
        cases fg with
        | nil => exact absurd rfl hne
        | cons x _ => exact List.mem_cons_self
      have hflat : fg.headD [] ∈ coarse.flatten := List.mem_flatten.mpr ⟨fg, hfg, hhdMem⟩
      exact List.mem_map.mpr ⟨fg.headD [], hperm.subset hflat, hval⟩
    · rintro ⟨o, ho, rfl⟩
      refine ⟨some a, ?_, rfl⟩
      obtain ⟨lv, hlv, hval⟩ := List.mem_map.mp ho
      have hflat : lv ∈ coarse.flatten := hperm.symm.subset hlv
      obtain ⟨fg, hfg, hlvFg⟩ := List.mem_flatten.mp hflat
      exact List.mem_map.mpr ⟨fg, hfg, (hconst fg hfg lv hlvFg).symm.trans hval⟩
  exact (atp_nodup_perm_of_mem_iff hnd1 hnd2 hmemIff).length_eq

/-- Extract `Nodup` of the last element of `(ks ++ [target])` when all `ks` prefixes are equal. -/
private theorem atp_nodup_last_of_same_prefix {β γ : Type}
    (f : β → List γ) (g : β → γ) (c : List γ) (xs : List β)
    (hpref : ∀ x ∈ xs, f x = c)
    (hnd : (xs.map fun x => f x ++ [g x]).Nodup) :
    (xs.map g).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨fun hmem => hnd.1 ?_, ih (fun y hy => hpref y (List.mem_cons_of_mem _ hy)) hnd.2⟩
    obtain ⟨y, hy, hgy⟩ := List.mem_map.mp hmem
    refine List.mem_map.mpr ⟨y, hy, ?_⟩
    rw [hpref y (List.mem_cons_of_mem _ hy), hpref x List.mem_cons_self, hgy]

private theorem atp_evalDistinctSplitItems_eq (db : Tables α) (S : Stack α)
    (ks : List Expr) (target : Expr) (htargetNoAgg : atpNoAgg target = true)
    (innerItems : List (Expr × String)) (hnd : (innerItems.map Prod.snd).Nodup)
    (hkeysIn : ∀ (off : Nat) (e : Expr), ks[off]? = some e → (e, atpKeyCol off) ∈ innerItems)
    (htargetIn : (target, atpDistinctValCol) ∈ innerItems)
    (outerCur : Level α) (coarse : List (List (Level α))) (orig : List (Level α))
    (hnonempty : ∀ fg ∈ coarse, fg ≠ [])
    (hperm : coarse.flatten.Perm orig)
    (hconst : ∀ fg ∈ coarse, ∀ y ∈ fg,
      evalExpr db (S ++ [y]) [] target = evalExpr db (S ++ [fg.headD []]) [] target)
    (hndVals : (coarse.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target).Nodup)
    (hhead : ks ≠ [] →
      ∃ fg0, outerCur = [lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems)] ∧
        fg0.headD [] = orig.headD []) :
    ∀ (items : List (Expr × String)) (outerItems : List (Expr × String)) (hc : Bool),
      atpPlanDistinctSplitItems S.length ks target items = some (outerItems, hc) →
      evalItems db (S ++ [outerCur])
        (coarse.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])
        outerItems =
      evalItems db (S ++ [orig.headD []]) orig items
  | [], _, _, hplan => by cases hplan; rfl
  | (e, outName) :: rest, outerItems, hc, hplan => by
    simp only [atpPlanDistinctSplitItems] at hplan
    cases e with
    | agg fn arg =>
      cases fn with
      | countDistinct =>
        dsimp only at hplan
        split at hplan
        · rename_i heq
          have hargEq : arg = target := exprSynEq_eq arg target heq
          subst hargEq
          cases hp : atpPlanDistinctSplitItems S.length ks arg rest with
          | none => rw [hp] at hplan; cases hplan
          | some pr =>
            rcases pr with ⟨or_, hr⟩
            rw [hp] at hplan
            simp only [Option.some.injEq, Prod.mk.injEq] at hplan
            obtain ⟨rfl, rfl⟩ := hplan
            simp only [evalItems]
            congr 1
            · congr 1
              simp only [evalExpr, List.map_map, Function.comp_def, List.dropLast_concat]
              have hcongr :
                  (coarse.map fun fg => lookupCol (S ++
                    [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]])
                    S.length 0 atpDistinctValCol) =
                  coarse.map fun fg => evalExpr db (S ++ [fg.headD []]) [] arg := by
                apply List.map_congr_left; intro fg _
                simp only [lookupCol,
                  List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
                have hndRow : ((evalItems db (S ++ [fg.headD []]) fg innerItems).map Prod.fst).Nodup := by
                  rw [evalItems_map_fst]; exact hnd
                have hmemRow : (atpDistinctValCol, evalExpr db (S ++ [fg.headD []]) fg arg) ∈
                    evalItems db (S ++ [fg.headD []]) fg innerItems := by
                  rw [evalItems_eq]
                  exact List.mem_map.mpr ⟨(arg, atpDistinctValCol), htargetIn, rfl⟩
                rw [lookupCell_nodup_mem hndRow hmemRow]
                exact atp_evalExpr_noAgg db (S ++ [fg.headD []]) fg arg htargetNoAgg
              rw [hcongr]
              exact atp_count_dedup_eq db S arg coarse orig hnonempty hperm hconst hndVals
            · exact atp_evalDistinctSplitItems_eq db S ks arg htargetNoAgg innerItems hnd hkeysIn
                htargetIn outerCur coarse orig hnonempty hperm hconst hndVals hhead rest or_ hr hp
        · cases hplan
      | countStar | count | sum | avg | min | max | collect | collectDistinct | collectList =>
        simp [atpNoAgg] at hplan
    | _ =>
      dsimp only at hplan
      split at hplan
      · cases hplan
      · rename_i hneKs
        have hksNe : ks ≠ [] := by intro h; subst h; simp at hneKs
        split at hplan
        · rename_i hnoagg
          cases hf : atpFindKeyIdx _ ks 0 with
          | none => rw [hf] at hplan; cases hplan
          | some kIdx =>
            rw [hf] at hplan
            cases hp : atpPlanDistinctSplitItems S.length ks target rest with
            | none => rw [hp] at hplan; cases hplan
            | some pr =>
              rcases pr with ⟨or_, hr⟩
              rw [hp] at hplan
              simp only [Option.some.injEq, Prod.mk.injEq] at hplan
              obtain ⟨rfl, rfl⟩ := hplan
              simp only [evalItems]
              congr 1
              · congr 1
                obtain ⟨fg0, rfl, hfgHead⟩ := hhead hksNe
                obtain ⟨off, rfl, hget⟩ := atpFindKeyIdx_some hf
                simp only [Nat.zero_add] at *
                have hndRow : ((evalItems db (S ++ [fg0.headD []]) fg0 innerItems).map Prod.fst).Nodup := by
                  rw [evalItems_map_fst]; exact hnd
                have hmemRow := (List.mem_map
                  (f := fun q : Expr × String => (q.2, evalExpr db (S ++ [fg0.headD []]) fg0 q.1))).mpr
                  ⟨(_, atpKeyCol off), hkeysIn off _ hget, rfl⟩
                rw [← evalItems_eq] at hmemRow
                have hlhs : evalExpr db (S ++ [[lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems)]])
                    (coarse.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])
                    (.col S.length 0 (atpKeyCol off)) =
                    lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems) (atpKeyCol off) := by
                  simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero]
                rw [hlhs, lookupCell_nodup_mem hndRow hmemRow,
                  atp_evalExpr_noAgg db (S ++ [fg0.headD []]) fg0 _ hnoagg,
                  atp_evalExpr_noAgg db (S ++ [orig.headD []]) orig _ hnoagg,
                  hfgHead]
              · exact atp_evalDistinctSplitItems_eq db S ks target htargetNoAgg innerItems hnd hkeysIn
                  htargetIn outerCur coarse orig hnonempty hperm hconst hndVals hhead rest or_ hr hp
        · cases hplan

private theorem aggDistinctSplitSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (aggDistinctSplitSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | none => rfl
    | some ks =>
      simp only [aggDistinctSplitSelect]
      split
      · rename_i hnoaggKs
        cases ht : atpFindDistinctTarget items with
        | none => rfl
        | some target =>
          dsimp only
          split
          · rename_i htargetNoAgg
            cases hp : atpPlanDistinctSplitItems S.length ks target items with
            | none => rfl
            | some pr =>
              rcases pr with ⟨outerItems, hc⟩
              cases hc with
              | false => rfl
              | true =>
                dsimp only
                split
                · rename_i hndBool
                  let innerItems := atpKeyInnerItems ks 0 ++ [(target, atpDistinctValCol)]
                  have hnd : (innerItems.map Prod.snd).Nodup := atpNodupStr_nodup hndBool
                  let innerSelect := Select.mk false innerItems froms filter (some (ks ++ [target])) [] 0 none
                  let outerKs := atpOuterKeyExprs S.length ks 0
                  let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
                  have hkeysIn : ∀ (off : Nat) (e : Expr), ks[off]? = some e →
                      (e, atpKeyCol off) ∈ innerItems := fun off e he =>
                    List.mem_append_left _ (by simpa using atpKeyInnerItems_mem ks 0 off e he)
                  have htargetIn : (target, atpDistinctValCol) ∈ innerItems :=
                    List.mem_append_right _ List.mem_cons_self
                  have hnoaggMem : ∀ k ∈ ks, atpNoAgg k = true := atpNoAggExprs_mem hnoaggKs
                  unfold evalSelect
                  apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
                  have hinnerFrom :
                      ((evalFroms db S [.item (.derived innerSelect)] [[]]).filter
                        fun lv => holdsAll db (S ++ [lv]) []) =
                      (evalSelect db S innerSelect).map fun r => [lookupCell r] := by
                    simp only [evalFroms, evalItem, holdsAll, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, List.nil_append, List.filter_eq_self.mpr (fun _ _ => rfl),
                      List.map_map, Function.comp_def]
                  rw [hinnerFrom]
                  cases ks with
                  | nil =>
                    -- GROUP BY () case
                    let gs := groupBy (fun lv => evalKeys db (S ++ [lv]) [target]) kept
                    have hinnerEval :
                        (evalSelect db S innerSelect).map (fun r => [lookupCell r]) =
                        gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)] := by
                      simp only [innerSelect, evalSelect, List.nil_append, orderRows_nil, window,
                        List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
                      rfl
                    simp only [outerKs, atpOuterKeyExprs, List.map_cons, List.map_nil]
                    congr 1
                    rw [hinnerEval]
                    have hnonempty : ∀ fg ∈ gs, fg ≠ [] := groupBy_nonempty _ kept
                    have hperm : gs.flatten.Perm kept := atp_groupBy_flatten_perm _ kept
                    have hconst : ∀ fg ∈ gs, ∀ y ∈ fg,
                        evalExpr db (S ++ [y]) [] target = evalExpr db (S ++ [fg.headD []]) [] target := by
                      intro fg hfg y hy
                      have hk := atp_groupBy_head_key (fun lv => evalKeys db (S ++ [lv]) [target]) [] kept fg hfg y hy
                      simp only [evalKeys, List.cons.injEq, and_true] at hk
                      exact hk
                    have hndVals : (gs.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target).Nodup := by
                      have hpw := atp_groupBy_pairwise_key (fun lv => evalKeys db (S ++ [lv]) [target]) [] kept
                      unfold List.Nodup
                      rw [List.pairwise_map]
                      refine hpw.imp fun {g1 g2} hne heq => hne ?_
                      simp only [evalKeys, heq]
                    exact atp_evalDistinctSplitItems_eq db S [] target htargetNoAgg innerItems hnd
                      hkeysIn htargetIn _ gs kept hnonempty hperm hconst hndVals
                      (fun h => absurd rfl h) items outerItems true hp
                  | cons k ks' =>
                    -- Non-empty GROUP BY (k :: ks') case
                    let k1 : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) (k :: ks')
                    let k2 : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) ((k :: ks') ++ [target])
                    let gs := groupBy k2 kept
                    have hinnerEval :
                        (evalSelect db S innerSelect).map (fun r => [lookupCell r]) =
                        gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)] := by
                      simp only [innerSelect, evalSelect, List.cons_append, orderRows_nil, window,
                        List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
                      rfl
                    rw [hinnerEval]
                    have houterKey : ∀ fg : List (Level α),
                        evalKeys db (S ++ [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]])
                          (atpOuterKeyExprs S.length (k :: ks') 0) =
                        k1 (fg.headD []) := fun fg =>
                      atp_evalKeys_outer db S innerItems hnd (fg.headD []) fg (k :: ks') 0 hnoaggMem
                        (fun off e he => by simpa using hkeysIn off e he)
                    have hgrpMap :
                        groupBy (fun lv => evalKeys db (S ++ [lv]) (atpOuterKeyExprs S.length (k :: ks') 0))
                          (gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]) =
                        (groupBy (fun fg => k1 (fg.headD [])) gs).map
                          (List.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]) := by
                      rw [groupBy_map]
                      congr 1
                      exact congrArg (fun fn => groupBy fn gs) (funext houterKey)
                    simp only [outerKs, atpOuterKeyExprs, List.map_map, Function.comp_def]
                    change (groupBy (fun lv => evalKeys db (S ++ [lv]) (atpOuterKeyExprs S.length (k :: ks') 0))
                        (gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])).map
                        (fun g => evalItems db (S ++ [g.headD []]) g outerItems) =
                      (groupBy k1 kept).map (fun g => evalItems db (S ++ [g.headD []]) g items)
                    rw [hgrpMap, List.map_map]
                    have href : Forall2 (fun (coarse : List (List (Level α))) (orig : List (Level α)) =>
                        coarse ≠ [] ∧ (∀ fg ∈ coarse, fg ≠ []) ∧
                        coarse.flatten.Perm orig ∧
                        (coarse.headD []).headD [] = orig.headD [] ∧
                        (∀ fg ∈ coarse, ∀ y ∈ fg, k1 y = k1 (orig.headD [])) ∧
                        (coarse.map (fun fg => k2 (fg.headD []))).Nodup)
                        (groupBy (fun fg => k1 (fg.headD [])) gs) (groupBy k1 kept) :=
                      atp_groupBy_refine k1 k2 [] (fun a b hab => atp_evalKeys_prefix_eq db S (k :: ks') [target] a b hab) kept
                    have hcoarseSub : ∀ coarse ∈ groupBy (fun fg => k1 (fg.headD [])) gs,
                        ∀ fg ∈ coarse, fg ∈ gs :=
                      groupBy_mem_subset (fun fg => k1 (fg.headD [])) gs
                    exact atp_map_eq_of_forall2_mem href fun coarse hcoarse orig hrel => by
                      obtain ⟨hcNe, hfgNe, hperm, hhd, hk1Eq, hndK2⟩ := hrel
                      have hfgInGs : ∀ fg ∈ coarse, fg ∈ gs := hcoarseSub coarse hcoarse
                      have hconst : ∀ fg ∈ coarse, ∀ y ∈ fg,
                          evalExpr db (S ++ [y]) [] target = evalExpr db (S ++ [fg.headD []]) [] target := by
                        intro fg hfg y hy
                        have hk := atp_groupBy_head_key k2 [] kept fg (hfgInGs fg hfg) y hy
                        simp only [k2, atp_evalKeys_append] at hk
                        have hlen : (evalKeys db (S ++ [y]) (k :: ks')).length =
                            (evalKeys db (S ++ [fg.headD []]) (k :: ks')).length := by
                          rw [atp_evalKeys_length, atp_evalKeys_length]
                        have htEq := (List.append_inj hk hlen).2
                        simp only [evalKeys, List.cons.injEq, and_true] at htEq
                        exact htEq
                      have hndVals : (coarse.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target).Nodup := by
                        have hndK2' : (coarse.map fun fg =>
                            k1 (fg.headD []) ++ [evalExpr db (S ++ [fg.headD []]) [] target]).Nodup := by
                          have hfun : (fun fg : List (Level α) => k2 (fg.headD [])) =
                              (fun fg : List (Level α) =>
                                k1 (fg.headD []) ++ [evalExpr db (S ++ [fg.headD []]) [] target]) := by
                            funext fg
                            simp only [k2, k1, atp_evalKeys_append, evalKeys]
                          rwa [← hfun]
                        exact atp_nodup_last_of_same_prefix
                          (fun fg => k1 (fg.headD []))
                          (fun fg => evalExpr db (S ++ [fg.headD []]) [] target)
                          (k1 (orig.headD [])) coarse
                          (fun fg hfg => by
                            have hne := hfgNe fg hfg
                            have hhdM : fg.headD [] ∈ fg := by
                              cases fg with
                              | nil => exact absurd rfl hne
                              | cons x _ => exact List.mem_cons_self
                            exact hk1Eq fg hfg (fg.headD []) hhdM)
                          hndK2'
                      cases coarse with
                      | nil => exact absurd rfl hcNe
                      | cons fg0 fgs =>
                        simp only [Function.comp_def, List.map_cons, List.headD_cons] at hhd ⊢
                        exact atp_evalDistinctSplitItems_eq db S (k :: ks') target htargetNoAgg
                          innerItems hnd hkeysIn htargetIn
                          [lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems)]
                          (fg0 :: fgs) orig hfgNe hperm hconst hndVals
                          (fun _ => ⟨fg0, rfl, hhd⟩) items outerItems true hp
                · rfl
          · rfl
      · rfl

/-- **`aggDistinctSplit_sound`**: two-stage `COUNT(DISTINCT k)` splitting preserves
`evalQuery db` unconditionally. -/
theorem aggDistinctSplit_sound (db : Tables α) (q : Query) :
    evalQuery db (aggDistinctSplit q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (aggDistinctSplitSelect_sound db) [] q

end DistinctSplitSound

/-! ## Pass 3: Shared Distinct Aggregate State (`agg.distinct-shared-state`) -/

/-- Plan outer items for `agg.distinct-shared-state`: every item is either a
distinct/dedup-invariant aggregate over `target` (`COUNT(DISTINCT target)`, `MIN(target)`,
`MAX(target)`) or (when `ks ≠ []`) a group key in `ks`. Returns
`some (outerItems, numSharedAggs, hasCountDistinct)`. -/
private def atpPlanSharedDistinctItems (lvl : Nat) (ks : List Expr) (target : Expr) :
    List (Expr × String) → Option (List (Expr × String) × Nat × Bool)
  | [] => some ([], 0, false)
  | (e, outName) :: rest =>
    match e with
    | .agg .countDistinct arg =>
      if exprSynEq arg target then
        match atpPlanSharedDistinctItems lvl ks target rest with
        | some (outRest, cnt, _) =>
          some ((.agg .count (.col lvl 0 atpDistinctValCol), outName) :: outRest, cnt + 1, true)
        | none => none
      else none
    | .agg .min arg =>
      if exprSynEq arg target then
        match atpPlanSharedDistinctItems lvl ks target rest with
        | some (outRest, cnt, hcd) =>
          some ((.agg .min (.col lvl 0 atpDistinctValCol), outName) :: outRest, cnt + 1, hcd)
        | none => none
      else none
    | .agg .max arg =>
      if exprSynEq arg target then
        match atpPlanSharedDistinctItems lvl ks target rest with
        | some (outRest, cnt, hcd) =>
          some ((.agg .max (.col lvl 0 atpDistinctValCol), outName) :: outRest, cnt + 1, hcd)
        | none => none
      else none
    | _ =>
      if ks.isEmpty then none
      else if atpNoAgg e then
        match atpFindKeyIdx e ks 0 with
        | some kIdx =>
          match atpPlanSharedDistinctItems lvl ks target rest with
          | some (outRest, cnt, hcd) =>
            some ((.col lvl 0 (atpKeyCol kIdx), outName) :: outRest, cnt, hcd)
          | none => none
        | none => none
      else none

private theorem atpPlanSharedDistinctItems_names (lvl : Nat) (ks : List Expr) (target : Expr) :
    ∀ (items : List (Expr × String)) (out : List (Expr × String)) (cnt : Nat) (hcd : Bool),
      atpPlanSharedDistinctItems lvl ks target items = some (out, cnt, hcd) →
      out.map Prod.snd = items.map Prod.snd
  | [], _, _, _, h => by cases h; rfl
  | (e, outName) :: rest, out, cnt, hcd, h => by
    simp only [atpPlanSharedDistinctItems] at h
    cases e with
    | agg fn arg =>
      cases fn with
      | countDistinct | min | max =>
        dsimp only at h
        split at h
        · cases hp : atpPlanSharedDistinctItems lvl ks target rest with
          | none => rw [hp] at h; cases h
          | some tri =>
            rcases tri with ⟨or_, cr, hr⟩
            rw [hp] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [List.map_cons]
            exact congrArg (outName :: ·) (atpPlanSharedDistinctItems_names lvl ks target rest or_ cr hr hp)
        · cases h
      | countStar | count | sum | avg | collect | collectDistinct | collectList =>
        simp [atpNoAgg] at h
    | _ =>
      dsimp only at h
      split at h
      · cases h
      · split at h
        · cases hf : atpFindKeyIdx _ ks 0 with
          | none => rw [hf] at h; cases h
          | some kIdx =>
            rw [hf] at h
            cases hp : atpPlanSharedDistinctItems lvl ks target rest with
            | none => rw [hp] at h; cases h
            | some tri =>
              rcases tri with ⟨or_, cr, hr⟩
              rw [hp] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [List.map_cons]
              exact congrArg (outName :: ·) (atpPlanSharedDistinctItems_names lvl ks target rest or_ cr hr hp)
        · cases h

/-- Apply shared-distinct-state factoring to one `Select` at level `lvl`. Fires when there are
at least 2 shared aggregates over the same `target` expression (including at least one
`COUNT(DISTINCT target)`). -/
def aggDistinctSharedStateSelect (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter (some ks) ord off lim) =>
    if atpNoAggExprs ks then
      match atpFindDistinctTarget items with
      | none => q
      | some target =>
        if atpNoAgg target then
          match atpPlanSharedDistinctItems lvl ks target items with
          | some (outerItems, cnt, true) =>
            let innerItems := atpKeyInnerItems ks 0 ++ [(target, atpDistinctValCol)]
            if cnt ≥ 2 && atpNodupStr (innerItems.map Prod.snd) then
              let innerSelect := Select.mk false innerItems froms filter (some (ks ++ [target])) [] 0 none
              let outerKs := atpOuterKeyExprs lvl ks 0
              Select.mk d outerItems [.item (.derived innerSelect)] [] (some outerKs) ord off lim
            else q
          | _ => q
        else q
    else q
  | q => q

/-- **`aggDistinctSharedState`** (`agg.distinct-shared-state`): bottom-up factoring of multiple
distinct/dedup-invariant aggregates over the same expression into one deduplicated derived table. -/
def aggDistinctSharedState (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) aggDistinctSharedStateSelect 0

private theorem aggDistinctSharedStateSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (aggDistinctSharedStateSelect lvl q).outputNames = q.outputNames
  | .mk d items froms filter (some ks) ord off lim => by
    simp only [aggDistinctSharedStateSelect]
    split
    · cases ht : atpFindDistinctTarget items with
      | none => rfl
      | some target =>
        dsimp only
        split
        · cases hp : atpPlanSharedDistinctItems lvl ks target items with
          | none => rfl
          | some tri =>
            rcases tri with ⟨outerItems, cnt, hcd⟩
            cases hcd with
            | false => rfl
            | true =>
              dsimp only
              split
              · simp only [Select.outputNames]
                exact atpPlanSharedDistinctItems_names lvl ks target items outerItems cnt true hp
              · rfl
        · rfl
    · rfl
  | .mk _ _ _ _ none _ _ _ | .unionAll .. => rfl

theorem aggDistinctSharedState_outputNames (q : Query) :
    (aggDistinctSharedState q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ aggDistinctSharedStateSelect_outputNames 0 q

section DistinctSharedSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem atp_some_mem_iff_dedup (db : Tables α) (S : Stack α) (target : Expr)
    (coarse : List (List (Level α))) (orig : List (Level α))
    (hnonempty : ∀ fg ∈ coarse, fg ≠ [])
    (hperm : coarse.flatten.Perm orig)
    (hconst : ∀ fg ∈ coarse, ∀ y ∈ fg,
      evalExpr db (S ++ [y]) [] target = evalExpr db (S ++ [fg.headD []]) [] target) :
    ∀ a : α,
      some a ∈ (coarse.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target) ↔
      some a ∈ (orig.map fun lv => evalExpr db (S ++ [lv]) [] target) := by
  intro a
  constructor
  · intro hmem
    obtain ⟨fg, hfg, hval⟩ := List.mem_map.mp hmem
    have hne := hnonempty fg hfg
    have hhdMem : fg.headD [] ∈ fg := by
      cases fg with
      | nil => exact absurd rfl hne
      | cons x _ => exact List.mem_cons_self
    have hflat : fg.headD [] ∈ coarse.flatten := List.mem_flatten.mpr ⟨fg, hfg, hhdMem⟩
    exact List.mem_map.mpr ⟨fg.headD [], hperm.subset hflat, hval⟩
  · intro hmem
    obtain ⟨lv, hlv, hval⟩ := List.mem_map.mp hmem
    have hflat : lv ∈ coarse.flatten := hperm.symm.subset hlv
    obtain ⟨fg, hfg, hlvFg⟩ := List.mem_flatten.mp hflat
    exact List.mem_map.mpr ⟨fg, hfg, (hconst fg hfg lv hlvFg).symm.trans hval⟩

private theorem atp_evalSharedDistinctItems_eq (hl : DistinctAggLaws α) (db : Tables α) (S : Stack α)
    (ks : List Expr) (target : Expr) (htargetNoAgg : atpNoAgg target = true)
    (innerItems : List (Expr × String)) (hnd : (innerItems.map Prod.snd).Nodup)
    (hkeysIn : ∀ (off : Nat) (e : Expr), ks[off]? = some e → (e, atpKeyCol off) ∈ innerItems)
    (htargetIn : (target, atpDistinctValCol) ∈ innerItems)
    (outerCur : Level α) (coarse : List (List (Level α))) (orig : List (Level α))
    (hnonempty : ∀ fg ∈ coarse, fg ≠ [])
    (hperm : coarse.flatten.Perm orig)
    (hconst : ∀ fg ∈ coarse, ∀ y ∈ fg,
      evalExpr db (S ++ [y]) [] target = evalExpr db (S ++ [fg.headD []]) [] target)
    (hndVals : (coarse.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target).Nodup)
    (hhead : ks ≠ [] →
      ∃ fg0, outerCur = [lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems)] ∧
        fg0.headD [] = orig.headD []) :
    ∀ (items : List (Expr × String)) (outerItems : List (Expr × String)) (cnt : Nat) (hcd : Bool),
      atpPlanSharedDistinctItems S.length ks target items = some (outerItems, cnt, hcd) →
      evalItems db (S ++ [outerCur])
        (coarse.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])
        outerItems =
      evalItems db (S ++ [orig.headD []]) orig items
  | [], _, _, _, hplan => by cases hplan; rfl
  | (e, outName) :: rest, outerItems, cnt, hcd, hplan => by
    have hvalLookup :
        (coarse.map fun fg => lookupCol (S ++
          [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]])
          S.length 0 atpDistinctValCol) =
        coarse.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target := by
      apply List.map_congr_left; intro fg _
      simp only [lookupCol,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      have hndRow : ((evalItems db (S ++ [fg.headD []]) fg innerItems).map Prod.fst).Nodup := by
        rw [evalItems_map_fst]; exact hnd
      have hmemRow : (atpDistinctValCol, evalExpr db (S ++ [fg.headD []]) fg target) ∈
          evalItems db (S ++ [fg.headD []]) fg innerItems := by
        rw [evalItems_eq]
        exact List.mem_map.mpr ⟨(target, atpDistinctValCol), htargetIn, rfl⟩
      rw [lookupCell_nodup_mem hndRow hmemRow]
      exact atp_evalExpr_noAgg db (S ++ [fg.headD []]) fg target htargetNoAgg
    simp only [atpPlanSharedDistinctItems] at hplan
    cases e with
    | agg fn arg =>
      cases fn with
      | countDistinct =>
        dsimp only at hplan
        split at hplan
        · rename_i heq
          have hargEq : arg = target := exprSynEq_eq arg target heq
          subst hargEq
          cases hp : atpPlanSharedDistinctItems S.length ks arg rest with
          | none => rw [hp] at hplan; cases hplan
          | some tri =>
            rcases tri with ⟨or_, cr, hr⟩
            rw [hp] at hplan
            simp only [Option.some.injEq, Prod.mk.injEq] at hplan
            obtain ⟨rfl, rfl, rfl⟩ := hplan
            simp only [evalItems]
            congr 1
            · congr 1
              simp only [evalExpr, List.map_map, Function.comp_def, List.dropLast_concat]
              rw [hvalLookup]
              exact atp_count_dedup_eq db S arg coarse orig hnonempty hperm hconst hndVals
            · exact atp_evalSharedDistinctItems_eq hl db S ks arg htargetNoAgg innerItems hnd
                hkeysIn htargetIn outerCur coarse orig hnonempty hperm hconst hndVals hhead
                rest or_ cr hr hp
        · cases hplan
      | min =>
        dsimp only at hplan
        split at hplan
        · rename_i heq
          have hargEq : arg = target := exprSynEq_eq arg target heq
          subst hargEq
          cases hp : atpPlanSharedDistinctItems S.length ks arg rest with
          | none => rw [hp] at hplan; cases hplan
          | some tri =>
            rcases tri with ⟨or_, cr, hr⟩
            rw [hp] at hplan
            simp only [Option.some.injEq, Prod.mk.injEq] at hplan
            obtain ⟨rfl, rfl, rfl⟩ := hplan
            simp only [evalItems]
            congr 1
            · congr 1
              simp only [evalExpr, List.map_map, Function.comp_def, List.dropLast_concat]
              rw [hvalLookup]
              exact hl.min_set_eq (atp_some_mem_iff_dedup db S arg coarse orig hnonempty hperm hconst)
            · exact atp_evalSharedDistinctItems_eq hl db S ks arg htargetNoAgg innerItems hnd
                hkeysIn htargetIn outerCur coarse orig hnonempty hperm hconst hndVals hhead
                rest or_ cr hr hp
        · cases hplan
      | max =>
        dsimp only at hplan
        split at hplan
        · rename_i heq
          have hargEq : arg = target := exprSynEq_eq arg target heq
          subst hargEq
          cases hp : atpPlanSharedDistinctItems S.length ks arg rest with
          | none => rw [hp] at hplan; cases hplan
          | some tri =>
            rcases tri with ⟨or_, cr, hr⟩
            rw [hp] at hplan
            simp only [Option.some.injEq, Prod.mk.injEq] at hplan
            obtain ⟨rfl, rfl, rfl⟩ := hplan
            simp only [evalItems]
            congr 1
            · congr 1
              simp only [evalExpr, List.map_map, Function.comp_def, List.dropLast_concat]
              rw [hvalLookup]
              exact hl.max_set_eq (atp_some_mem_iff_dedup db S arg coarse orig hnonempty hperm hconst)
            · exact atp_evalSharedDistinctItems_eq hl db S ks arg htargetNoAgg innerItems hnd
                hkeysIn htargetIn outerCur coarse orig hnonempty hperm hconst hndVals hhead
                rest or_ cr hr hp
        · cases hplan
      | countStar | count | sum | avg | collect | collectDistinct | collectList =>
        simp [atpNoAgg] at hplan
    | _ =>
      dsimp only at hplan
      split at hplan
      · cases hplan
      · rename_i hneKs
        have hksNe : ks ≠ [] := by intro h; subst h; simp at hneKs
        split at hplan
        · rename_i hnoagg
          cases hf : atpFindKeyIdx _ ks 0 with
          | none => rw [hf] at hplan; cases hplan
          | some kIdx =>
            rw [hf] at hplan
            cases hp : atpPlanSharedDistinctItems S.length ks target rest with
            | none => rw [hp] at hplan; cases hplan
            | some tri =>
              rcases tri with ⟨or_, cr, hr⟩
              rw [hp] at hplan
              simp only [Option.some.injEq, Prod.mk.injEq] at hplan
              obtain ⟨rfl, rfl, rfl⟩ := hplan
              simp only [evalItems]
              congr 1
              · congr 1
                obtain ⟨fg0, rfl, hfgHead⟩ := hhead hksNe
                obtain ⟨off, rfl, hget⟩ := atpFindKeyIdx_some hf
                simp only [Nat.zero_add] at *
                have hndRow : ((evalItems db (S ++ [fg0.headD []]) fg0 innerItems).map Prod.fst).Nodup := by
                  rw [evalItems_map_fst]; exact hnd
                have hmemRow := (List.mem_map
                  (f := fun q : Expr × String => (q.2, evalExpr db (S ++ [fg0.headD []]) fg0 q.1))).mpr
                  ⟨(_, atpKeyCol off), hkeysIn off _ hget, rfl⟩
                rw [← evalItems_eq] at hmemRow
                have hlhs : evalExpr db (S ++ [[lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems)]])
                    (coarse.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])
                    (.col S.length 0 (atpKeyCol off)) =
                    lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems) (atpKeyCol off) := by
                  simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero]
                rw [hlhs, lookupCell_nodup_mem hndRow hmemRow,
                  atp_evalExpr_noAgg db (S ++ [fg0.headD []]) fg0 _ hnoagg,
                  atp_evalExpr_noAgg db (S ++ [orig.headD []]) orig _ hnoagg,
                  hfgHead]
              · exact atp_evalSharedDistinctItems_eq hl db S ks target htargetNoAgg innerItems hnd
                  hkeysIn htargetIn outerCur coarse orig hnonempty hperm hconst hndVals hhead
                  rest or_ cr hr hp
        · cases hplan

private theorem aggDistinctSharedStateSelect_sound (hl : DistinctAggLaws α)
    (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (aggDistinctSharedStateSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | none => rfl
    | some ks =>
      simp only [aggDistinctSharedStateSelect]
      split
      · rename_i hnoaggKs
        cases ht : atpFindDistinctTarget items with
        | none => rfl
        | some target =>
          dsimp only
          split
          · rename_i htargetNoAgg
            cases hp : atpPlanSharedDistinctItems S.length ks target items with
            | none => rfl
            | some tri =>
              rcases tri with ⟨outerItems, cnt, hcd⟩
              cases hcd with
              | false => rfl
              | true =>
                dsimp only
                split
                · rename_i hcond
                  simp only [Bool.and_eq_true] at hcond
                  let innerItems := atpKeyInnerItems ks 0 ++ [(target, atpDistinctValCol)]
                  have hnd : (innerItems.map Prod.snd).Nodup := atpNodupStr_nodup hcond.2
                  let innerSelect := Select.mk false innerItems froms filter (some (ks ++ [target])) [] 0 none
                  let outerKs := atpOuterKeyExprs S.length ks 0
                  let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
                  have hkeysIn : ∀ (off : Nat) (e : Expr), ks[off]? = some e →
                      (e, atpKeyCol off) ∈ innerItems := fun off e he =>
                    List.mem_append_left _ (by simpa using atpKeyInnerItems_mem ks 0 off e he)
                  have htargetIn : (target, atpDistinctValCol) ∈ innerItems :=
                    List.mem_append_right _ List.mem_cons_self
                  have hnoaggMem : ∀ k ∈ ks, atpNoAgg k = true := atpNoAggExprs_mem hnoaggKs
                  unfold evalSelect
                  apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
                  have hinnerFrom :
                      ((evalFroms db S [.item (.derived innerSelect)] [[]]).filter
                        fun lv => holdsAll db (S ++ [lv]) []) =
                      (evalSelect db S innerSelect).map fun r => [lookupCell r] := by
                    simp only [evalFroms, evalItem, holdsAll, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, List.nil_append, List.filter_eq_self.mpr (fun _ _ => rfl),
                      List.map_map, Function.comp_def]
                  rw [hinnerFrom]
                  cases ks with
                  | nil =>
                    let gs := groupBy (fun lv => evalKeys db (S ++ [lv]) [target]) kept
                    have hinnerEval :
                        (evalSelect db S innerSelect).map (fun r => [lookupCell r]) =
                        gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)] := by
                      simp only [innerSelect, evalSelect, List.nil_append, orderRows_nil, window,
                        List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
                      rfl
                    simp only [outerKs, atpOuterKeyExprs, List.map_cons, List.map_nil]
                    congr 1
                    rw [hinnerEval]
                    have hnonempty : ∀ fg ∈ gs, fg ≠ [] := groupBy_nonempty _ kept
                    have hperm : gs.flatten.Perm kept := atp_groupBy_flatten_perm _ kept
                    have hconst : ∀ fg ∈ gs, ∀ y ∈ fg,
                        evalExpr db (S ++ [y]) [] target = evalExpr db (S ++ [fg.headD []]) [] target := by
                      intro fg hfg y hy
                      have hk := atp_groupBy_head_key (fun lv => evalKeys db (S ++ [lv]) [target]) [] kept fg hfg y hy
                      simp only [evalKeys, List.cons.injEq, and_true] at hk
                      exact hk
                    have hndVals : (gs.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target).Nodup := by
                      have hpw := atp_groupBy_pairwise_key (fun lv => evalKeys db (S ++ [lv]) [target]) [] kept
                      unfold List.Nodup
                      rw [List.pairwise_map]
                      refine hpw.imp fun {g1 g2} hne heq => hne ?_
                      simp only [evalKeys, heq]
                    exact atp_evalSharedDistinctItems_eq hl db S [] target htargetNoAgg innerItems hnd
                      hkeysIn htargetIn _ gs kept hnonempty hperm hconst hndVals
                      (fun h => absurd rfl h) items outerItems cnt true hp
                  | cons k ks' =>
                    let k1 : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) (k :: ks')
                    let k2 : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) ((k :: ks') ++ [target])
                    let gs := groupBy k2 kept
                    have hinnerEval :
                        (evalSelect db S innerSelect).map (fun r => [lookupCell r]) =
                        gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)] := by
                      simp only [innerSelect, evalSelect, List.cons_append, orderRows_nil, window,
                        List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
                      rfl
                    rw [hinnerEval]
                    have houterKey : ∀ fg : List (Level α),
                        evalKeys db (S ++ [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]])
                          (atpOuterKeyExprs S.length (k :: ks') 0) =
                        k1 (fg.headD []) := fun fg =>
                      atp_evalKeys_outer db S innerItems hnd (fg.headD []) fg (k :: ks') 0 hnoaggMem
                        (fun off e he => by simpa using hkeysIn off e he)
                    have hgrpMap :
                        groupBy (fun lv => evalKeys db (S ++ [lv]) (atpOuterKeyExprs S.length (k :: ks') 0))
                          (gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]) =
                        (groupBy (fun fg => k1 (fg.headD [])) gs).map
                          (List.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]) := by
                      rw [groupBy_map]
                      congr 1
                      exact congrArg (fun fn => groupBy fn gs) (funext houterKey)
                    simp only [outerKs, atpOuterKeyExprs, List.map_map, Function.comp_def]
                    change (groupBy (fun lv => evalKeys db (S ++ [lv]) (atpOuterKeyExprs S.length (k :: ks') 0))
                        (gs.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])).map
                        (fun g => evalItems db (S ++ [g.headD []]) g outerItems) =
                      (groupBy k1 kept).map (fun g => evalItems db (S ++ [g.headD []]) g items)
                    rw [hgrpMap, List.map_map]
                    have href : Forall2 (fun (coarse : List (List (Level α))) (orig : List (Level α)) =>
                        coarse ≠ [] ∧ (∀ fg ∈ coarse, fg ≠ []) ∧
                        coarse.flatten.Perm orig ∧
                        (coarse.headD []).headD [] = orig.headD [] ∧
                        (∀ fg ∈ coarse, ∀ y ∈ fg, k1 y = k1 (orig.headD [])) ∧
                        (coarse.map (fun fg => k2 (fg.headD []))).Nodup)
                        (groupBy (fun fg => k1 (fg.headD [])) gs) (groupBy k1 kept) :=
                      atp_groupBy_refine k1 k2 [] (fun a b hab => atp_evalKeys_prefix_eq db S (k :: ks') [target] a b hab) kept
                    have hcoarseSub : ∀ coarse ∈ groupBy (fun fg => k1 (fg.headD [])) gs,
                        ∀ fg ∈ coarse, fg ∈ gs :=
                      groupBy_mem_subset (fun fg => k1 (fg.headD [])) gs
                    exact atp_map_eq_of_forall2_mem href fun coarse hcoarse orig hrel => by
                      obtain ⟨hcNe, hfgNe, hperm, hhd, hk1Eq, hndK2⟩ := hrel
                      have hfgInGs : ∀ fg ∈ coarse, fg ∈ gs := hcoarseSub coarse hcoarse
                      have hconst : ∀ fg ∈ coarse, ∀ y ∈ fg,
                          evalExpr db (S ++ [y]) [] target = evalExpr db (S ++ [fg.headD []]) [] target := by
                        intro fg hfg y hy
                        have hk := atp_groupBy_head_key k2 [] kept fg (hfgInGs fg hfg) y hy
                        simp only [k2, atp_evalKeys_append] at hk
                        have hlen : (evalKeys db (S ++ [y]) (k :: ks')).length =
                            (evalKeys db (S ++ [fg.headD []]) (k :: ks')).length := by
                          rw [atp_evalKeys_length, atp_evalKeys_length]
                        have htEq := (List.append_inj hk hlen).2
                        simp only [evalKeys, List.cons.injEq, and_true] at htEq
                        exact htEq
                      have hndVals : (coarse.map fun fg => evalExpr db (S ++ [fg.headD []]) [] target).Nodup := by
                        have hndK2' : (coarse.map fun fg =>
                            k1 (fg.headD []) ++ [evalExpr db (S ++ [fg.headD []]) [] target]).Nodup := by
                          have hfun : (fun fg : List (Level α) => k2 (fg.headD [])) =
                              (fun fg : List (Level α) =>
                                k1 (fg.headD []) ++ [evalExpr db (S ++ [fg.headD []]) [] target]) := by
                            funext fg
                            simp only [k2, k1, atp_evalKeys_append, evalKeys]
                          rwa [← hfun]
                        exact atp_nodup_last_of_same_prefix
                          (fun fg => k1 (fg.headD []))
                          (fun fg => evalExpr db (S ++ [fg.headD []]) [] target)
                          (k1 (orig.headD [])) coarse
                          (fun fg hfg => by
                            have hne := hfgNe fg hfg
                            have hhdM : fg.headD [] ∈ fg := by
                              cases fg with
                              | nil => exact absurd rfl hne
                              | cons x _ => exact List.mem_cons_self
                            exact hk1Eq fg hfg (fg.headD []) hhdM)
                          hndK2'
                      cases coarse with
                      | nil => exact absurd rfl hcNe
                      | cons fg0 fgs =>
                        simp only [Function.comp_def, List.map_cons, List.headD_cons] at hhd ⊢
                        exact atp_evalSharedDistinctItems_eq hl db S (k :: ks') target htargetNoAgg
                          innerItems hnd hkeysIn htargetIn
                          [lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems)]
                          (fg0 :: fgs) orig hfgNe hperm hconst hndVals
                          (fun _ => ⟨fg0, rfl, hhd⟩) items outerItems cnt true hp
                · rfl
          · rfl
      · rfl

/-- **`aggDistinctSharedState_sound`**: factoring multiple distinct/dedup-invariant aggregates
on the same expression into a single deduplicated derived table preserves `evalQuery db` under
`DistinctAggLaws α`. -/
theorem aggDistinctSharedState_sound (hl : DistinctAggLaws α) (db : Tables α) (q : Query) :
    evalQuery db (aggDistinctSharedState q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (aggDistinctSharedStateSelect_sound hl db) [] q

end DistinctSharedSound

/-! ## Pass 4: Aggregate Pushdown into `UNION ALL` (`setop.agg-pushdown`) -/

/-- Push decomposable aggregates over a `UNION ALL` derived table into both branches,
rolling up the partial aggregates in the outer query. -/
def aggPushdownUnionAllSelect (lvl : Nat) : Select → Select
  | q@(.mk d items [.item (.derived (.unionAll names q1 q2))] [] (some ks) ord off lim) =>
    if q1.outputNames == names && q2.outputNames == names &&
        branchesMatchArity q1 && branchesMatchArity q2 &&
        atpNoAggExprs ks then
      match atpPlanTwoPhaseItems lvl ks items 0 with
      | some (locAggs, outerItems, true) =>
        let innerItems := atpKeyInnerItems ks 0 ++ locAggs
        if atpNodupStr (innerItems.map Prod.snd) then
          let branch1 := Select.mk false innerItems [.item (.derived q1)] [] (some ks) [] 0 none
          let branch2 := Select.mk false innerItems [.item (.derived q2)] [] (some ks) [] 0 none
          let unionPartial := Select.unionAll (innerItems.map Prod.snd) branch1 branch2
          let outerKs := atpOuterKeyExprs lvl ks 0
          Select.mk d outerItems [.item (.derived unionPartial)] [] (some outerKs) ord off lim
        else q
      | _ => q
    else q
  | q => q

/-- **`aggPushdownUnionAll`** (`setop.agg-pushdown`): bottom-up aggregate pushdown into
`UNION ALL` branches. -/
def aggPushdownUnionAll (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) aggPushdownUnionAllSelect 0

private theorem aggPushdownUnionAllSelect_outputNames (lvl : Nat) (q : Select) :
    (aggPushdownUnionAllSelect lvl q).outputNames = q.outputNames := by
  unfold aggPushdownUnionAllSelect
  split
  · rename_i d items names q1 q2 ks ord off lim
    split
    · cases hp : atpPlanTwoPhaseItems lvl ks items 0 with
      | none => rfl
      | some tri =>
        rcases tri with ⟨locAggs, outerItems, ha⟩
        cases ha with
        | false => rfl
        | true =>
          dsimp only
          split
          · simp only [Select.outputNames]
            exact atpPlanTwoPhaseItems_names lvl ks items 0 locAggs outerItems true hp
          · rfl
    · rfl
  · rfl

theorem aggPushdownUnionAll_outputNames (q : Query) :
    (aggPushdownUnionAll q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ aggPushdownUnionAllSelect_outputNames 0 q

section PushdownUnionAllSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem atp_unionAll_rename_id (db : Tables α) (S : Stack α)
    (names : List String) (q : Select)
    (hnames : q.outputNames = names) (har : branchesMatchArity q = true) :
    (evalSelect db S q).map (fun row => names.zip (row.map Prod.snd)) = evalSelect db S q := by
  have h : (evalSelect db S q).map (fun row => names.zip (row.map Prod.snd)) =
      (evalSelect db S q).map id := by
    apply List.map_congr_left
    intro row hrow
    have hfst := atp_evalSelect_row_names_of_arity db S q har row hrow
    rw [hnames] at hfst
    exact atp_zip_map_fst_snd hfst
  simpa using h

private theorem aggPushdownUnionAllSelect_sound (hl : TwoPhaseAggLaws α)
    (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (aggPushdownUnionAllSelect S.length q) = evalSelect db S q := by
  unfold aggPushdownUnionAllSelect
  split
  · rename_i d items names q1 q2 ks ord off lim
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨hq1Names, hq2Names⟩, hq1Ar⟩, hq2Ar⟩, hnoaggKs⟩ := hcond
      cases hp : atpPlanTwoPhaseItems S.length ks items 0 with
      | none => rfl
      | some tri =>
        rcases tri with ⟨locAggs, outerItems, ha⟩
        cases ha with
        | false => rfl
        | true =>
          dsimp only
          split
          · rename_i hndBool
            let innerItems := atpKeyInnerItems ks 0 ++ locAggs
            have hnd : (innerItems.map Prod.snd).Nodup := atpNodupStr_nodup hndBool
            let branch1 := Select.mk false innerItems [.item (.derived q1)] [] (some ks) [] 0 none
            let branch2 := Select.mk false innerItems [.item (.derived q2)] [] (some ks) [] 0 none
            let unionPartial := Select.unionAll (innerItems.map Prod.snd) branch1 branch2
            let outerKs := atpOuterKeyExprs S.length ks 0
            have hkeysIn : ∀ (off : Nat) (e : Expr), ks[off]? = some e →
                (e, atpKeyCol off) ∈ innerItems := fun off e he =>
              List.mem_append_left _ (by simpa using atpKeyInnerItems_mem ks 0 off e he)
            have hlocIn : ∀ p ∈ locAggs, p ∈ innerItems := fun p hp => List.mem_append_right _ hp
            have hnoaggMem : ∀ k ∈ ks, atpNoAgg k = true := atpNoAggExprs_mem hnoaggKs
            let lvs1 : List (Level α) := (evalSelect db S q1).map fun r => [lookupCell r]
            let lvs2 : List (Level α) := (evalSelect db S q2).map fun r => [lookupCell r]
            have horigKept :
                ((evalFroms db S [.item (.derived (.unionAll names q1 q2))] [[]]).filter
                  fun lv => holdsAll db (S ++ [lv]) []) = lvs1 ++ lvs2 := by
              simp only [evalFroms, evalItem, evalSelect, holdsAll, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, List.nil_append,
                List.filter_eq_self.mpr (fun _ _ => rfl),
                atp_unionAll_rename_id db S names q1 hq1Names hq1Ar,
                atp_unionAll_rename_id db S names q2 hq2Names hq2Ar,
                List.map_append, List.map_map, Function.comp_def, lvs1, lvs2]
            have hunionPartial :
                evalSelect db S unionPartial = evalSelect db S branch1 ++ evalSelect db S branch2 := by
              simp only [unionPartial, evalSelect]
              rw [atp_unionAll_rename_id db S (innerItems.map Prod.snd) branch1 rfl rfl,
                atp_unionAll_rename_id db S (innerItems.map Prod.snd) branch2 rfl rfl]
            have hnewKept :
                ((evalFroms db S [.item (.derived unionPartial)] [[]]).filter
                  fun lv => holdsAll db (S ++ [lv]) []) =
                (evalSelect db S branch1).map (fun r => [lookupCell r]) ++
                (evalSelect db S branch2).map (fun r => [lookupCell r]) := by
              simp only [evalFroms, evalItem, hunionPartial, holdsAll, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, List.nil_append,
                List.filter_eq_self.mpr (fun _ _ => rfl), List.map_append, List.map_map,
                Function.comp_def]
            have hbranch1From :
                ((evalFroms db S [.item (.derived q1)] [[]]).filter
                  fun lv => holdsAll db (S ++ [lv]) []) = lvs1 := by
              simp only [evalFroms, evalItem, holdsAll, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.nil_append, List.filter_eq_self.mpr (fun _ _ => rfl),
                List.map_map, Function.comp_def, lvs1]
            have hbranch2From :
                ((evalFroms db S [.item (.derived q2)] [[]]).filter
                  fun lv => holdsAll db (S ++ [lv]) []) = lvs2 := by
              simp only [evalFroms, evalItem, holdsAll, List.flatMap_cons, List.flatMap_nil,
                List.append_nil, List.nil_append, List.filter_eq_self.mpr (fun _ _ => rfl),
                List.map_map, Function.comp_def, lvs2]
            unfold evalSelect
            apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
            rw [horigKept, hnewKept]
            cases ks with
            | nil =>
              -- GROUP BY () case
              have hb1 : (evalSelect db S branch1).map (fun r => [lookupCell r]) =
                  [[lookupCell (evalItems db (S ++ [lvs1.headD []]) lvs1 innerItems)]] := by
                simp only [branch1, evalSelect, hbranch1From, orderRows_nil, window,
                  List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
              have hb2 : (evalSelect db S branch2).map (fun r => [lookupCell r]) =
                  [[lookupCell (evalItems db (S ++ [lvs2.headD []]) lvs2 innerItems)]] := by
                simp only [branch2, evalSelect, hbranch2From, orderRows_nil, window,
                  List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
              simp only [outerKs, atpOuterKeyExprs, List.map_cons, List.map_nil]
              congr 1
              rw [hb1, hb2]
              have hpair :
                  [[lookupCell (evalItems db (S ++ [lvs1.headD []]) lvs1 innerItems)]] ++
                  [[lookupCell (evalItems db (S ++ [lvs2.headD []]) lvs2 innerItems)]] =
                  ([lvs1, lvs2]).map fun fg =>
                    [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)] := rfl
              rw [hpair]
              have hperm : ([lvs1, lvs2]).flatten.Perm (lvs1 ++ lvs2) := by
                simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
                exact .refl _
              exact atp_evalTwoPhaseItems_eq hl db S [] innerItems hnd hkeysIn _ [lvs1, lvs2]
                (lvs1 ++ lvs2) hperm (fun h => absurd rfl h) items 0 locAggs outerItems true hp hlocIn
            | cons k ks' =>
              -- Non-empty GROUP BY (k :: ks') case
              let keyFn : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) (k :: ks')
              let gs1 := groupBy keyFn lvs1
              let gs2 := groupBy keyFn lvs2
              have hb1 : (evalSelect db S branch1).map (fun r => [lookupCell r]) =
                  gs1.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)] := by
                simp only [branch1, evalSelect, hbranch1From, orderRows_nil, window,
                  List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
                rfl
              have hb2 : (evalSelect db S branch2).map (fun r => [lookupCell r]) =
                  gs2.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)] := by
                simp only [branch2, evalSelect, hbranch2From, orderRows_nil, window,
                  List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
                rfl
              rw [hb1, hb2, ← List.map_append]
              have houterKey : ∀ fg : List (Level α),
                  evalKeys db (S ++ [[lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]])
                    (atpOuterKeyExprs S.length (k :: ks') 0) =
                  keyFn (fg.headD []) := fun fg =>
                atp_evalKeys_outer db S innerItems hnd (fg.headD []) fg (k :: ks') 0 hnoaggMem
                  (fun off e he => by simpa using hkeysIn off e he)
              have hgrpMap :
                  groupBy (fun lv => evalKeys db (S ++ [lv]) (atpOuterKeyExprs S.length (k :: ks') 0))
                    ((gs1 ++ gs2).map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]) =
                  (groupBy (fun fg => keyFn (fg.headD [])) (gs1 ++ gs2)).map
                    (List.map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)]) := by
                rw [groupBy_map]
                congr 1
                exact congrArg (fun fn => groupBy fn (gs1 ++ gs2)) (funext houterKey)
              simp only [outerKs, atpOuterKeyExprs, List.map_map, Function.comp_def]
              change (groupBy (fun lv => evalKeys db (S ++ [lv]) (atpOuterKeyExprs S.length (k :: ks') 0))
                  ((gs1 ++ gs2).map fun fg => [lookupCell (evalItems db (S ++ [fg.headD []]) fg innerItems)])).map
                  (fun g => evalItems db (S ++ [g.headD []]) g outerItems) =
                (groupBy keyFn (lvs1 ++ lvs2)).map (fun g => evalItems db (S ++ [g.headD []]) g items)
              rw [hgrpMap, List.map_map]
              have happ := atp_groupBy_append keyFn [] lvs1 lvs2
              exact atp_map_eq_of_forall2_mem happ fun coarse _ orig hrel => by
                obtain ⟨hcNe, _, hflatEq, hhd⟩ := hrel
                cases coarse with
                | nil => exact absurd rfl hcNe
                | cons fg0 fgs =>
                  simp only [Function.comp_def, List.map_cons, List.headD_cons] at hhd ⊢
                  exact atp_evalTwoPhaseItems_eq hl db S (k :: ks') innerItems hnd hkeysIn
                    [lookupCell (evalItems db (S ++ [fg0.headD []]) fg0 innerItems)]
                    (fg0 :: fgs) orig (hflatEq ▸ List.Perm.refl _) (fun _ => ⟨fg0, rfl, hhd⟩)
                    items 0 locAggs outerItems true hp hlocIn
          · rfl
    · rfl
  · rfl

/-- **`aggPushdownUnionAll_sound`**: pushing decomposable aggregates into `UNION ALL`
branches preserves `evalQuery db` under `TwoPhaseAggLaws α`. -/
theorem aggPushdownUnionAll_sound (hl : TwoPhaseAggLaws α) (db : Tables α) (q : Query) :
    evalQuery db (aggPushdownUnionAll q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (aggPushdownUnionAllSelect_sound hl db) [] q

end PushdownUnionAllSound

end CypherLean.Sql
