import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Optimize.OrderContract

/-!
# Verified Aggregate Domain Restriction, Group-By Top-K, and Limited Distinct

Three verified DuckDB-inspired aggregation and distinct optimizations:

1. **`agg.domain-restriction`** (`aggDomainRestrict`):
   DuckDB's `DuplicateEliminatedDomainOptimizer` — when an outer query inner-joins
   a grouped derived table `d` with a base table `outerTbl` on grouping key(s)
   `d.k = outerTbl.k`, pushes a semi-join filter
   `EXISTS (SELECT 1 FROM outerTbl WHERE outerTbl.k = inner.k)` into `d`'s `WHERE`
   clause so `d` only aggregates keys present in the outer domain.
   - `aggDomainRestrict_sound`: unconditional `evalQuery db` preservation.
   - `aggDomainRestrict_outputNames`: output column names are unchanged.

2. **`agg.groupby-top-key`** (`groupByTopKey` + `topKeyFilter`):
   DuckDB's `GroupByTopKey` — when a `SELECT` has `GROUP BY ks`, `ORDER BY` over
   projected grouping keys, `OFFSET 0`, and `LIMIT n` (no `DISTINCT`, no `HAVING`),
   models the pre-aggregation top-K key filter (`topKeyFilter`) and rewrites the
   query to restrict input rows to the top `n` distinct group keys before
   aggregation.
   - `topKeyFilter_groupBy_sortBy_take`: filtering input rows with `topKeyFilter`
     before `groupBy` + projection + `ORDER BY` + `LIMIT n` produces the exact same
     result under `TotalPreorder`.
   - `groupByTopKey_sound`: exact `evalQuery db` preservation under `Scalar.OrderLaws`.
   - `groupByTopKey_outputNames`: output column names are unchanged.

3. **`agg.limited-distinct`** (`limitedDistinct` + `takeDistinct`):
   DuckDB's `PhysicalLimitedDistinct` — for `SELECT DISTINCT ... LIMIT n` (with
   no `ORDER BY`, `OFFSET 0`) and `SELECT g FROM t GROUP BY g LIMIT n` (no
   aggregates, no `ORDER BY`, `OFFSET 0`), defines early-terminating `takeDistinct`
   semantics, plan classification (`classifyLimitedDistinct`), and `LIMIT 0`
   simplification (`limitedDistinct`).
   - `evalLimitedDistinct_eq_take_dedup`: stopping once `n` distinct tuples are
     collected equals full first-appearance deduplication followed by `take n`.
   - `evalLimitedDistinctSelect_groupBy_eq`: exact `evalSelect` equality for
     eligible `GROUP BY g LIMIT n` queries.
   - `evalLimitedDistinctSelect_distinct_observable`: `Observable` contract,
     `Nodup`, and membership preservation for eligible `SELECT DISTINCT ... LIMIT n`.
   - `limitedDistinct_sound`: unconditional `evalQuery db` preservation.
   - `limitedDistinct_outputNames`: output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared helpers -/

mutual
/-- Whether an expression contains no aggregate functions (`.countStar` or `.agg`),
so its evaluation does not depend on the `grp` argument. -/
private def adtNoAgg : Expr → Bool
  | .col .. | .lit _ => true
  | .countStar | .agg .. => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    adtNoAgg a && adtNoAgg b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => adtNoAgg a
  | .caseWhen arms e => adtNoAggArms arms && adtNoAgg e
  | .array xs | .fn _ xs => adtNoAggExprs xs
  | .exists _ | .sub _ => true

private def adtNoAggArms : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => adtNoAgg c && adtNoAgg v && adtNoAggArms rest

private def adtNoAggExprs : List Expr → Bool
  | [] => true
  | e :: rest => adtNoAgg e && adtNoAggExprs rest
end

mutual
/-- Conservative syntactic equality on SQL expressions (returns `false` for subqueries). -/
private def adtExprEq : Expr → Expr → Bool
  | .col l1 p1 c1, b => match b with | .col l2 p2 c2 => l1 == l2 && p1 == p2 && c1 == c2 | _ => false
  | .lit v1, b => match b with | .lit v2 => v1 == v2 | _ => false
  | .countStar, b => match b with | .countStar => true | _ => false
  | .cmp o1 a1 b1, b => match b with | .cmp o2 a2 b2 => o1 == o2 && adtExprEq a1 a2 && adtExprEq b1 b2 | _ => false
  | .arith o1 a1 b1, b => match b with | .arith o2 a2 b2 => o1 == o2 && adtExprEq a1 a2 && adtExprEq b1 b2 | _ => false
  | .and a1 b1, b => match b with | .and a2 b2 => adtExprEq a1 a2 && adtExprEq b1 b2 | _ => false
  | .or a1 b1, b => match b with | .or a2 b2 => adtExprEq a1 a2 && adtExprEq b1 b2 | _ => false
  | .not a1, b => match b with | .not a2 => adtExprEq a1 a2 | _ => false
  | .isNull a1, b => match b with | .isNull a2 => adtExprEq a1 a2 | _ => false
  | .isNotNull a1, b => match b with | .isNotNull a2 => adtExprEq a1 a2 | _ => false
  | .caseWhen arms1 e1, b => match b with | .caseWhen arms2 e2 => adtArmsEq arms1 arms2 && adtExprEq e1 e2 | _ => false
  | .size a1, b => match b with | .size a2 => adtExprEq a1 a2 | _ => false
  | .abs a1, b => match b with | .abs a2 => adtExprEq a1 a2 | _ => false
  | .strPred o1 a1 b1, b => match b with | .strPred o2 a2 b2 => o1 == o2 && adtExprEq a1 a2 && adtExprEq b1 b2 | _ => false
  | .fn n1 xs1, b => match b with | .fn n2 xs2 => n1 == n2 && adtExprsEq xs1 xs2 | _ => false
  | .agg f1 a1, b => match b with | .agg f2 a2 => f1 == f2 && adtExprEq a1 a2 | _ => false
  | .array xs1, b => match b with | .array xs2 => adtExprsEq xs1 xs2 | _ => false
  | .exists _, _ | .sub _, _ => false

private def adtArmsEq : List (Expr × Expr) → List (Expr × Expr) → Bool
  | [], [] => true
  | (c1, v1) :: r1, (c2, v2) :: r2 => adtExprEq c1 c2 && adtExprEq v1 v2 && adtArmsEq r1 r2
  | _, _ => false

private def adtExprsEq : List Expr → List Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => adtExprEq x y && adtExprsEq xs ys
  | _, _ => false
end

mutual
private theorem adtExprEq_eq : ∀ a b : Expr, adtExprEq a b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> first
    | rfl
    | (simp only [adtExprEq] at h; cases h)
    | (simp only [adtExprEq, Bool.and_eq_true, beq_iff_eq] at h
       try (obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl)
       try (obtain ⟨⟨rfl, ha⟩, hb⟩ := h; rw [adtExprEq_eq _ _ ha, adtExprEq_eq _ _ hb])
       try (obtain ⟨ha, hb⟩ := h; rw [adtExprEq_eq _ _ ha, adtExprEq_eq _ _ hb])
       try (obtain ⟨ha, hb⟩ := h; rw [adtArmsEq_eq _ _ ha, adtExprEq_eq _ _ hb])
       try (obtain ⟨rfl, ha⟩ := h; rw [adtExprEq_eq _ _ ha])
       try (obtain ⟨rfl, ha⟩ := h; rw [adtExprsEq_eq _ _ ha])
       try (rw [adtExprEq_eq _ _ h])
       try (rw [adtExprsEq_eq _ _ h])
       try (subst h; rfl)
       try rfl)

private theorem adtArmsEq_eq : ∀ as bs : List (Expr × Expr), adtArmsEq as bs = true → as = bs
  | [], [], _ => rfl
  | (c1, v1) :: r1, (c2, v2) :: r2, h => by
    simp only [adtArmsEq, Bool.and_eq_true] at h
    rw [adtExprEq_eq c1 c2 h.1.1, adtExprEq_eq v1 v2 h.1.2, adtArmsEq_eq r1 r2 h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [adtArmsEq] at h

private theorem adtExprsEq_eq : ∀ xs ys : List Expr, adtExprsEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [adtExprsEq, Bool.and_eq_true] at h
    rw [adtExprEq_eq x y h.1, adtExprsEq_eq xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [adtExprsEq] at h
end

/-- `allCols` predicate checking that every column reference has level `≤ maxLvl`. -/
private def adtLeLvlPred (maxLvl : Nat) (l _ : Nat) (_ : String) : Bool :=
  decide (l ≤ maxLvl)

/-- `IS NOT DISTINCT FROM` encoded in SQL IR: `(a = b) OR (a IS NULL AND b IS NULL)`. -/
private def adtIsNotDistinctFrom (a b : Expr) : Expr :=
  .or (.cmp .eq a b) (.and (.isNull a) (.isNull b))

/-- First-appearance deduplication with an accumulator of already-seen elements. -/
def dedupFirstAux {β : Type} [DecidableEq β] (seen : List β) : List β → List β
  | [] => []
  | x :: xs =>
    if x ∈ seen then dedupFirstAux seen xs
    else x :: dedupFirstAux (x :: seen) xs

/-- First-appearance deduplication (matching streaming hash-set `DISTINCT` and `groupBy` order). -/
def dedupFirst {β : Type} [DecidableEq β] (xs : List β) : List β :=
  dedupFirstAux [] xs

section SharedLemmas
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem adt_evalExpr_noAgg (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, adtNoAgg e = true → evalExpr db S grp e = evalExpr db S [] e
  | .col .., _ | .lit _, _ | .exists _, _ | .sub _, _ => rfl
  | .countStar, h | .agg .., h => by simp [adtNoAgg] at h
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [adtNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, adt_evalExpr_noAgg db S grp a h.1, adt_evalExpr_noAgg db S grp b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [adtNoAgg] at h
    simp only [evalExpr, adt_evalExpr_noAgg db S grp a h]
  | .caseWhen arms e, h => by
    simp only [adtNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, adt_evalArms_noAgg db S grp arms h.1, adt_evalExpr_noAgg db S grp e h.2]
  | .array xs, h | .fn _ xs, h => by
    simp only [adtNoAgg] at h
    simp only [evalExpr, adt_evalValues_noAgg db S grp xs h]

private theorem adt_evalArms_noAgg (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), adtNoAggArms arms = true →
      evalArms db S grp arms = evalArms db S [] arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [adtNoAggArms, Bool.and_eq_true] at h
    simp only [evalArms, adt_evalExpr_noAgg db S grp c h.1.1,
      adt_evalExpr_noAgg db S grp v h.1.2, adt_evalArms_noAgg db S grp rest h.2]

private theorem adt_evalValues_noAgg (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, adtNoAggExprs xs = true →
      evalValues db S grp xs = evalValues db S [] xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [adtNoAggExprs, Bool.and_eq_true] at h
    simp only [evalValues, adt_evalExpr_noAgg db S grp e h.1,
      adt_evalValues_noAgg db S grp rest h.2]
end

private theorem adt_lookupCol_append_le (S : Stack α) (lv : Level α) (row : Row α) (ext : Stack α)
    (l p : Nat) (c : String) (hl : adtLeLvlPred S.length l p c = true) :
    lookupCol (S ++ [lv, [row]] ++ ext) l p c = lookupCol (S ++ [lv] ++ ext) l p c := by
  simp only [adtLeLvlPred, decide_eq_true_eq] at hl
  unfold lookupCol
  have hlt1 : l < (S ++ [lv]).length := by simp; omega
  have hlt2 : l < (S ++ [lv, [row]]).length := by simp; omega
  rw [List.getElem?_append_left hlt2, List.getElem?_append_left hlt1]
  by_cases hls : l < S.length
  · rw [List.getElem?_append_left hls, List.getElem?_append_left hls]
  · have heq : l = S.length := by omega
    subst heq
    rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self]
    rfl

private theorem adt_evalExpr_append_row_le (db : Tables α) (S : Stack α) (lv : Level α) (row : Row α)
    (e : Expr) (h : e.allCols none (adtLeLvlPred S.length) 0 = true) :
    evalExpr db (S ++ [lv, [row]]) [] e = evalExpr db (S ++ [lv]) [] e := by
  let R : Nat → Stack α → Stack α → Prop := fun _ S1 S2 =>
    ∃ ext, S1 = S ++ [lv] ++ ext ∧ S2 = S ++ [lv, [row]] ++ ext
  exact evalExpr_allCols_congr (R := R)
    (fun _ S1 S2 lv' ⟨ext, h1, h2⟩ =>
      ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
    (fun _ _ _ _ hst => by simp at hst)
    (fun _ S1 S2 l p c ⟨ext, h1, h2⟩ hp => by
      subst h1; subst h2
      exact adt_lookupCol_append_le S lv row ext l p c hp)
    ⟨[], by simp, by simp⟩ .nil e h

private theorem adt_isTrue_isNotDistinctFrom (db : Tables α) (S : Stack α) (a b : Expr) :
    isTrue (evalExpr db S [] (adtIsNotDistinctFrom a b)) =
      decide (evalExpr db S [] a = evalExpr db S [] b) := by
  simp only [adtIsNotDistinctFrom, evalExpr]
  cases ha : evalExpr db S [] a <;> cases hb : evalExpr db S [] b
  · simp [cmpCell, isTrue, truthOf, andCell, orCell, and3, or3, boolCell, Scalar.truth_ofBool]
  · simp [cmpCell, isTrue, truthOf, andCell, orCell, and3, or3, boolCell, Scalar.truth_ofBool]
  · simp [cmpCell, isTrue, truthOf, andCell, orCell, and3, or3, boolCell, Scalar.truth_ofBool]
  · rename_i va vb
    by_cases heq : va = vb
    · subst heq
      simp [cmpCell, cmpVal, isTrue, truthOf, andCell, orCell, and3, or3, boolCell, Scalar.truth_ofBool]
    · simp [cmpCell, cmpVal, heq, isTrue, truthOf, andCell, orCell, and3, or3, boolCell, Scalar.truth_ofBool]

private def adtHeadP {γ : Type} (P : γ → Bool) : List γ → Bool
  | [] => false
  | x :: _ => P x

private theorem adt_groupBy_filter_respects {β γ : Type} [DecidableEq β]
    (key : γ → β) (P : γ → Bool) (hP : ∀ x y, key x = key y → P x = P y) :
    ∀ xs : List γ,
      groupBy key (xs.filter P) =
        (groupBy key xs).filter (adtHeadP P) := by
  suffices ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      groupBy key (xs.filter P) =
        (groupBy key xs).filter (adtHeadP P) by
    intro xs; exact this xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons x rest =>
      have hlen_rest : (rest.filter fun y => !decide (key y = key x)).length ≤ m :=
        Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)
      have hcomm : (rest.filter P).filter (fun y => !decide (key y = key x)) =
          (rest.filter (fun y => !decide (key y = key x))).filter P := by
        rw [List.filter_filter, List.filter_filter]
        exact List.filter_congr fun y _ => Bool.and_comm _ _
      cases hPx : P x with
      | true =>
        simp only [List.filter_cons, hPx, ↓reduceIte, groupBy, adtHeadP]
        have hsame : (rest.filter P).filter (fun y => decide (key y = key x)) =
            rest.filter (fun y => decide (key y = key x)) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro r _
          by_cases hk : key r = key x
          · have hPr : P r = true := (hP r x hk).trans hPx
            simp [hk, hPr]
          · simp [hk]
        rw [hsame, hcomm, ih _ hlen_rest]
      | false =>
        simp only [List.filter_cons, hPx, Bool.false_eq_true, ↓reduceIte, groupBy, adtHeadP]
        have hdrop : rest.filter P = (rest.filter (fun y => !decide (key y = key x))).filter P := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro r _
          by_cases hk : key r = key x
          · have hPr : P r = false := (hP r x hk).trans hPx
            simp [hk, hPr]
          · simp [hk]
        rw [hdrop, ih _ hlen_rest]

private theorem adt_uniqueBy_id_filter {β : Type} [DecidableEq β] (Q : β → Bool) :
    ∀ xs : List β, uniqueBy id (xs.filter Q) = (uniqueBy id xs).filter Q
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, uniqueBy]
    cases hQx : Q x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact adt_uniqueBy_id_filter Q xs
      · simp [List.filter_cons, hQx, adt_uniqueBy_id_filter Q xs]
    | true =>
      simp only [↓reduceIte, uniqueBy]
      have hany : ((xs.filter Q).any fun y => decide (id y = id x)) =
          (xs.any fun y => decide (id y = id x)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_filter, id, decide_eq_true_eq]
        constructor
        · rintro ⟨y, ⟨hy, _⟩, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨hy, hQx⟩, rfl⟩
      rw [hany]
      split
      · exact adt_uniqueBy_id_filter Q xs
      · simp [List.filter_cons, hQx, adt_uniqueBy_id_filter Q xs]

private theorem adt_dedupFirstAux_congr_seen {β : Type} [DecidableEq β]
    {s₁ s₂ : List β} (hs : ∀ x, x ∈ s₁ ↔ x ∈ s₂) :
    ∀ xs : List β, dedupFirstAux s₁ xs = dedupFirstAux s₂ xs
  | [] => rfl
  | x :: xs => by
    simp only [dedupFirstAux, hs x]
    split
    · exact adt_dedupFirstAux_congr_seen hs xs
    · exact congrArg (x :: ·) (adt_dedupFirstAux_congr_seen (fun y => by simp [hs y]) xs)

private theorem adt_dedupFirstAux_cons_seen {β : Type} [DecidableEq β] (v : β) :
    ∀ (ys seen : List β),
      dedupFirstAux (v :: seen) ys =
        dedupFirstAux seen (ys.filter fun y => !decide (y = v))
  | [], _ => rfl
  | y :: ys, seen => by
    simp only [dedupFirstAux, List.filter_cons]
    by_cases hyv : y = v
    · subst hyv
      simp [adt_dedupFirstAux_cons_seen y ys seen]
    · have hmem : (y ∈ v :: seen) ↔ (y ∈ seen) := by simp [hyv]
      simp only [hyv, decide_false, Bool.not_false, ↓reduceIte, dedupFirstAux, hmem]
      split
      · exact adt_dedupFirstAux_cons_seen v ys seen
      · refine congrArg (y :: ·) ?_
        rw [adt_dedupFirstAux_congr_seen (s₂ := v :: y :: seen) (fun z => by simp [or_left_comm])]
        exact adt_dedupFirstAux_cons_seen v ys (y :: seen)

private theorem adt_groupBy_map_key_eq_dedupFirst {β γ : Type} [DecidableEq β]
    (key : γ → β) (d : γ) :
    ∀ xs : List γ, (groupBy key xs).map (fun g => key (g.headD d)) = dedupFirst (xs.map key) := by
  suffices ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      (groupBy key xs).map (fun g => key (g.headD d)) = dedupFirst (xs.map key) by
    intro xs; exact this xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy, dedupFirst, dedupFirstAux]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy, dedupFirst, dedupFirstAux]
    | cons x rest =>
      simp only [groupBy, List.map_cons, List.headD_cons, dedupFirst, dedupFirstAux,
        List.not_mem_nil, ↓reduceIte]
      refine congrArg (key x :: ·) ?_
      rw [adt_dedupFirstAux_cons_seen]
      have hfilt : (rest.map key).filter (fun y => !decide (y = key x)) =
          (rest.filter fun y => !decide (key y = key x)).map key := by
        rw [List.filter_map]; rfl
      rw [hfilt]
      exact ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega))

private theorem adt_mem_dedupFirstAux {β : Type} [DecidableEq β] {x : β} :
    ∀ {seen xs : List β}, x ∈ dedupFirstAux seen xs ↔ x ∈ xs ∧ x ∉ seen
  | _, [] => by simp [dedupFirstAux]
  | seen, y :: ys => by
    simp only [dedupFirstAux]
    split
    · rename_i hy
      rw [adt_mem_dedupFirstAux]
      constructor
      · rintro ⟨hx, hns⟩; exact ⟨List.mem_cons_of_mem _ hx, hns⟩
      · rintro ⟨hx, hns⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd hy hns
        · exact ⟨hx', hns⟩
    · rename_i hy
      simp only [List.mem_cons, adt_mem_dedupFirstAux, not_or]
      constructor
      · rintro (rfl | ⟨hx, hne, hns⟩)
        · exact ⟨Or.inl rfl, hy⟩
        · exact ⟨Or.inr hx, hns⟩
      · rintro ⟨rfl | hx, hns⟩
        · exact Or.inl rfl
        · by_cases hxy : x = y
          · exact Or.inl hxy
          · exact Or.inr ⟨hx, hxy, hns⟩

private theorem adt_mem_dedupFirst {β : Type} [DecidableEq β] {x : β} {xs : List β} :
    x ∈ dedupFirst xs ↔ x ∈ xs := by
  simp [dedupFirst, adt_mem_dedupFirstAux]

private theorem adt_dedupFirstAux_nodup {β : Type} [DecidableEq β] :
    ∀ (seen xs : List β), (dedupFirstAux seen xs).Nodup
  | _, [] => .nil
  | seen, x :: xs => by
    simp only [dedupFirstAux]
    split
    · exact adt_dedupFirstAux_nodup seen xs
    · refine List.nodup_cons.mpr ⟨fun hx => ?_, adt_dedupFirstAux_nodup (x :: seen) xs⟩
      exact (adt_mem_dedupFirstAux.mp hx).2 (List.mem_cons_self ..)

private theorem adt_dedupFirst_nodup {β : Type} [DecidableEq β] (xs : List β) :
    (dedupFirst xs).Nodup :=
  adt_dedupFirstAux_nodup [] xs

private theorem adt_perm_of_nodup_mem {β : Type} [DecidableEq β] :
    ∀ {l₁ l₂ : List β}, l₁.Nodup → l₂.Nodup → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁.Perm l₂
  | [], l₂, _, _, hmem => by
    cases l₂ with
    | nil => exact .nil
    | cons y _ => exact absurd ((hmem y).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | x :: xs, l₂, h1, h2, hmem => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h1
    have hxl2 : x ∈ l₂ := (hmem x).mp (List.mem_cons_self ..)
    have hperm2 : l₂.Perm (x :: l₂.erase x) := List.perm_cons_erase hxl2
    have h2' : (l₂.erase x).Nodup := h2.erase x
    have hmem' : ∀ y, y ∈ xs ↔ y ∈ l₂.erase x := by
      intro y
      by_cases hyx : y = x
      · subst hyx
        have hnot : y ∉ l₂.erase y := (List.nodup_cons.mp (hperm2.nodup_iff.mp h2)).1
        exact ⟨fun h => absurd h hx, fun h => absurd h hnot⟩
      · rw [List.mem_erase_of_ne hyx]
        constructor
        · intro hy; exact (hmem y).mp (List.mem_cons_of_mem _ hy)
        · intro hy
          rcases List.mem_cons.mp ((hmem y).mpr hy) with rfl | hys
          · exact absurd rfl hyx
          · exact hys
    exact ((adt_perm_of_nodup_mem hxs h2' hmem').cons x).trans hperm2.symm

private theorem adt_dedupFirst_perm_uniqueBy {β : Type} [DecidableEq β] (xs : List β) :
    (dedupFirst xs).Perm (uniqueBy id xs) :=
  adt_perm_of_nodup_mem (adt_dedupFirst_nodup xs) (uniqueBy_id_nodup xs)
    fun x => by rw [adt_mem_dedupFirst, mem_uniqueBy_id]

private theorem adt_lookupCell_evalItems_find? (db : Tables α) (T : Stack α) (grp : List (Level α))
    (nm : String) (e : Expr) :
    ∀ {its : List (Expr × String)},
      its.find? (fun p => p.2 == nm) = some (e, nm) →
      lookupCell (evalItems db T grp its) nm = evalExpr db T grp e
  | [], h => by simp at h
  | (e', n') :: rest, h => by
    simp only [List.find?_cons] at h
    cases hEq : (n' == nm) with
    | true =>
      simp only [hEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      simp [evalItems, lookupCell, hEq]
    | false =>
      simp only [hEq] at h
      simp only [evalItems, lookupCell, List.find?_cons, hEq]
      exact adt_lookupCell_evalItems_find? db T grp nm e h

end SharedLemmas

/-! ## Part 1: Aggregate Domain Restriction (`agg.domain-restriction`) -/

/-- Collect `(position, tableName)` for every inner-joined base table in `froms`. -/
private def adtInnerTables (pos : Nat) : List From → List (Nat × String)
  | [] => []
  | .item (.table tbl) :: rest => (pos, tbl) :: adtInnerTables (pos + 1) rest
  | f :: rest => adtInnerTables (pos + f.width) rest

/-- Extract equi-join column pairs `(derivedColName, outerColName)` from `filter`
connecting `(lvl, dPos)` and `(lvl, oPos)`. -/
private def adtEquiJoinPairs (lvl dPos oPos : Nat) : List Expr → List (String × String)
  | [] => []
  | .cmp .eq (.col l1 p1 c1) (.col l2 p2 c2) :: rest =>
    if l1 == lvl && p1 == dPos && l2 == lvl && p2 == oPos then
      (c1, c2) :: adtEquiJoinPairs lvl dPos oPos rest
    else if l1 == lvl && p1 == oPos && l2 == lvl && p2 == dPos then
      (c2, c1) :: adtEquiJoinPairs lvl dPos oPos rest
    else adtEquiJoinPairs lvl dPos oPos rest
  | _ :: rest => adtEquiJoinPairs lvl dPos oPos rest

/-- Resolve each `(outName, outerCol)` equi-join pair against `innerItems` and `innerKeys`,
keeping only pairs where `outName` maps directly to an aggregate-free grouping key `kExpr`
whose column references stay at level `≤ lvl`. -/
private def adtResolveKeyPairs (lvl : Nat) (innerItems : List (Expr × String))
    (innerKeys : List Expr) : List (String × String) → List (String × Expr × String)
  | [] => []
  | (outName, outerCol) :: rest =>
    match innerItems.find? (fun p => p.2 == outName) with
    | some (kExpr, _) =>
      if innerKeys.any (adtExprEq kExpr) && adtNoAgg kExpr &&
          kExpr.allCols none (adtLeLvlPred lvl) 0 then
        (outName, kExpr, outerCol) :: adtResolveKeyPairs lvl innerItems innerKeys rest
      else adtResolveKeyPairs lvl innerItems innerKeys rest
    | none => adtResolveKeyPairs lvl innerItems innerKeys rest

/-- Build the pushed semi-join `EXISTS` predicate for outer table `outerTbl` and resolved
key pairs `(outName, innerKeyExpr, outerCol)`. -/
private def adtDomainSemiPred (lvl : Nat) (outerTbl : String)
    (pairs : List (String × Expr × String)) : Expr :=
  let eqs := pairs.map fun (_, kExpr, outerCol) =>
    Expr.cmp .eq (.col (lvl + 1) 0 outerCol) kExpr
  .exists (.mk false [(.lit (.int 1), "_")] [.item (.table outerTbl)] eqs none [] 0 none)

/-- Push one domain-restriction semi-join from `(oPos, outerTbl)` into grouped derived
query `qInner` at position `dPos`. -/
private def adtRestrictDerivedOne (lvl dPos oPos : Nat) (outerTbl : String)
    (outerFilter : List Expr) : Select → Select
  | q@(.mk innerD innerItems innerFroms innerFilter (some innerKeys) [] 0 none) =>
    if oPos == dPos || innerKeys.isEmpty then q
    else
      let rawPairs := adtEquiJoinPairs lvl dPos oPos outerFilter
      let pairs := adtResolveKeyPairs lvl innerItems innerKeys rawPairs
      if pairs.isEmpty then q
      else
        let pred := adtDomainSemiPred lvl outerTbl pairs
        .mk innerD innerItems innerFroms (innerFilter ++ [pred]) (some innerKeys) [] 0 none
  | q => q

/-- Push domain-restriction semi-joins from all inner-joined outer tables into `qInner`. -/
private def adtRestrictDerivedAll (lvl dPos : Nat) (outerFilter : List Expr) :
    List (Nat × String) → Select → Select
  | [], q => q
  | (oPos, outerTbl) :: rest, q =>
    adtRestrictDerivedAll lvl dPos outerFilter rest
      (adtRestrictDerivedOne lvl dPos oPos outerTbl outerFilter q)

/-- Rewrite all inner-joined grouped derived tables in `froms`. -/
private def adtRestrictFroms (lvl : Nat) (outerTables : List (Nat × String))
    (outerFilter : List Expr) (pos : Nat) : List From → List From
  | [] => []
  | .item (.derived qInner) :: rest =>
    .item (.derived (adtRestrictDerivedAll lvl pos outerFilter outerTables qInner)) ::
      adtRestrictFroms lvl outerTables outerFilter (pos + 1) rest
  | f :: rest =>
    f :: adtRestrictFroms lvl outerTables outerFilter (pos + f.width) rest

/-- Local `agg.domain-restriction` rewrite on a single `Select`. -/
def adtAggDomainRestrictSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let outerTables := adtInnerTables 0 froms
    .mk d items (adtRestrictFroms lvl outerTables filter 0 froms) filter grp ord off lim
  | q => q

/-- Full `agg.domain-restriction` pass over a SQL query (`DuplicateEliminatedDomainOptimizer`). -/
def aggDomainRestrict (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) adtAggDomainRestrictSelect 0

theorem aggDomainRestrict_outputNames (q : Query) :
    (aggDomainRestrict q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => by cases s <;> rfl) 0 q

section AggDomainSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem adt_evalFroms_innerTable_mem (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (startPos : Nat) (acc : List (Level α))
      (_hacc : ∀ a ∈ acc, a.length = startPos)
      {oPos : Nat} {outerTbl : String},
      (oPos, outerTbl) ∈ adtInnerTables startPos fs →
      ∀ lv ∈ evalFroms db S fs acc, ∃ r ∈ db outerTbl, lv[oPos]? = some r
  | [], _, _, _, _, _, hmem, _, _ => by simp [adtInnerTables] at hmem
  | .item (.table tbl) :: rest, startPos, acc, hacc, oPos, outerTbl, hmem, lv, hlv => by
    simp only [adtInnerTables, List.mem_cons, Prod.mk.injEq] at hmem
    simp only [evalFroms, evalItem] at hlv
    rcases hmem with ⟨rfl, rfl⟩ | hrest
    · obtain ⟨a', ha', ext, rfl, _⟩ := evalFroms_prefix_acc db S rest _ lv hlv
      obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp ha'
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
      refine ⟨r, hr, ?_⟩
      have halen : a.length = oPos := hacc a ha
      rw [List.append_assoc, List.getElem?_append_right (by omega), halen, Nat.sub_self]
      rfl
    · refine adt_evalFroms_innerTable_mem db S rest (startPos + 1) _ ?_ hrest lv hlv
      intro a' ha'
      obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp ha'
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
      simp [hacc a ha]
  | .item (.derived q) :: rest, startPos, acc, hacc, oPos, outerTbl, hmem, lv, hlv => by
    simp only [adtInnerTables, From.width] at hmem
    simp only [evalFroms] at hlv
    refine adt_evalFroms_innerTable_mem db S rest (startPos + 1) _ ?_ hmem lv hlv
    intro a' ha'
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp ha'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    simp [hacc a ha]
  | .item (.lateral q) :: rest, startPos, acc, hacc, oPos, outerTbl, hmem, lv, hlv => by
    simp only [adtInnerTables, From.width] at hmem
    simp only [evalFroms] at hlv
    refine adt_evalFroms_innerTable_mem db S rest (startPos + 1) _ ?_ hmem lv hlv
    intro a' ha'
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp ha'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    simp [hacc a ha]
  | .item (.unnest e) :: rest, startPos, acc, hacc, oPos, outerTbl, hmem, lv, hlv => by
    simp only [adtInnerTables, From.width] at hmem
    simp only [evalFroms] at hlv
    refine adt_evalFroms_innerTable_mem db S rest (startPos + 1) _ ?_ hmem lv hlv
    intro a' ha'
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp ha'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    simp [hacc a ha]
  | .item (.recTrail ..) :: rest, startPos, acc, hacc, oPos, outerTbl, hmem, lv, hlv => by
    simp only [adtInnerTables, From.width] at hmem
    simp only [evalFroms] at hlv
    refine adt_evalFroms_innerTable_mem db S rest (startPos + 1) _ ?_ hmem lv hlv
    intro a' ha'
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp ha'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    simp [hacc a ha]
  | .item (.magicRecTrail ..) :: rest, startPos, acc, hacc, oPos, outerTbl, hmem, lv, hlv => by
    simp only [adtInnerTables, From.width] at hmem
    simp only [evalFroms] at hlv
    refine adt_evalFroms_innerTable_mem db S rest (startPos + 1) _ ?_ hmem lv hlv
    intro a' ha'
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp ha'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    simp [hacc a ha]
  | .item (.reach ..) :: rest, startPos, acc, hacc, oPos, outerTbl, hmem, lv, hlv => by
    simp only [adtInnerTables, From.width] at hmem
    simp only [evalFroms] at hlv
    refine adt_evalFroms_innerTable_mem db S rest (startPos + 1) _ ?_ hmem lv hlv
    intro a' ha'
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp ha'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    simp [hacc a ha]
  | .item (.minDepthReach ..) :: rest, startPos, acc, hacc, oPos, outerTbl, hmem, lv, hlv => by
    simp only [adtInnerTables, From.width] at hmem
    simp only [evalFroms] at hlv
    refine adt_evalFroms_innerTable_mem db S rest (startPos + 1) _ ?_ hmem lv hlv
    intro a' ha'
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp ha'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    simp [hacc a ha]
  | .item (.windowAgg ..) :: rest, startPos, acc, hacc, oPos, outerTbl, hmem, lv, hlv => by
    simp only [adtInnerTables, From.width] at hmem
    simp only [evalFroms] at hlv
    refine adt_evalFroms_innerTable_mem db S rest (startPos + 1) _ ?_ hmem lv hlv
    intro a' ha'
    obtain ⟨a, ha, hrow⟩ := List.mem_flatMap.mp ha'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    simp [hacc a ha]
  | .leftJoin is on :: rest, startPos, acc, hacc, oPos, outerTbl, hmem, lv, hlv => by
    simp only [adtInnerTables, From.width] at hmem
    simp only [evalFroms] at hlv
    refine adt_evalFroms_innerTable_mem db S rest (startPos + is.length) _ ?_ hmem lv hlv
    intro a' ha'
    obtain ⟨a, ha, hstep⟩ := List.mem_flatMap.mp ha'
    split at hstep
    · simp only [List.mem_singleton] at hstep
      subst hstep; simp [hacc a ha]
    · obtain ⟨ext, rfl, hlen⟩ := crossItems_prefix db S is a a' (List.mem_filter.mp hstep).1
      simp [hacc a ha, hlen]

private theorem adt_equiJoinPairs_mem {lvl dPos oPos : Nat} {c1 c2 : String} :
    ∀ {fs : List Expr}, (c1, c2) ∈ adtEquiJoinPairs lvl dPos oPos fs →
      Expr.cmp .eq (.col lvl dPos c1) (.col lvl oPos c2) ∈ fs ∨
      Expr.cmp .eq (.col lvl oPos c2) (.col lvl dPos c1) ∈ fs
  | [], h => by simp [adtEquiJoinPairs] at h
  | e :: rest, h => by
    cases e with
    | cmp op a b =>
      cases op with
      | eq =>
        cases a with
        | col l1 p1 n1 =>
          cases b with
          | col l2 p2 n2 =>
            simp only [adtEquiJoinPairs] at h
            split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hcond
              rcases List.mem_cons.mp h with heq | hrest
              · cases heq; exact Or.inl (List.mem_cons_self ..)
              · exact (adt_equiJoinPairs_mem hrest).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
            · split at h
              · rename_i hcond
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hcond
                rcases List.mem_cons.mp h with heq | hrest
                · cases heq; exact Or.inr (List.mem_cons_self ..)
                · exact (adt_equiJoinPairs_mem hrest).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
              · exact (adt_equiJoinPairs_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
          | _ =>
            simp only [adtEquiJoinPairs] at h
            exact (adt_equiJoinPairs_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
        | _ =>
          simp only [adtEquiJoinPairs] at h
          exact (adt_equiJoinPairs_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
      | _ =>
        simp only [adtEquiJoinPairs] at h
        exact (adt_equiJoinPairs_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    | _ =>
      simp only [adtEquiJoinPairs] at h
      exact (adt_equiJoinPairs_mem h).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

private theorem adt_resolveKeyPairs_mem {lvl : Nat} {innerItems : List (Expr × String)}
    {innerKeys : List Expr} {outName outerCol : String} {kExpr : Expr} :
    ∀ {raw : List (String × String)},
      (outName, kExpr, outerCol) ∈ adtResolveKeyPairs lvl innerItems innerKeys raw →
        (outName, outerCol) ∈ raw ∧
        innerItems.find? (fun p => p.2 == outName) = some (kExpr, outName) ∧
        kExpr ∈ innerKeys ∧
        adtNoAgg kExpr = true ∧
        kExpr.allCols none (adtLeLvlPred lvl) 0 = true
  | [], h => by simp [adtResolveKeyPairs] at h
  | (oN, oC) :: rest, h => by
    simp only [adtResolveKeyPairs] at h
    cases hf : innerItems.find? (fun p => p.2 == oN) with
    | none =>
      rw [hf] at h
      have ih := adt_resolveKeyPairs_mem h
      exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
    | some p =>
      rw [hf] at h
      dsimp only at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, List.any_eq_true] at hcond
        rcases List.mem_cons.mp h with heq | hrest
        · cases heq
          have hp2 : p.2 = outName := by
            have := List.find?_some hf
            simpa using this
          have hpair : p = (p.1, outName) := by cases p; simp_all
          obtain ⟨k', hk', hkeq⟩ := hcond.1.1
          have hkeq' : p.1 = k' := adtExprEq_eq p.1 k' hkeq
          exact ⟨List.mem_cons_self .., hpair ▸ hf, hkeq' ▸ hk', hcond.1.2, hcond.2⟩
        · have ih := adt_resolveKeyPairs_mem hrest
          exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩
      · have ih := adt_resolveKeyPairs_mem h
        exact ⟨List.mem_cons_of_mem _ ih.1, ih.2⟩

private theorem adt_all_congr {β : Type} {f g : β → Bool} :
    ∀ {xs : List β}, (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: rest, h => by
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      adt_all_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem adt_exists_false_of_all_false {β : Type} {f : β → Bool} :
    ∀ {xs : List β}, xs.all f = false → ∃ x ∈ xs, f x = false
  | [], h => by simp at h
  | x :: rest, h => by
    simp only [List.all_cons] at h
    cases hx : f x with
    | false => exact ⟨x, List.mem_cons_self .., hx⟩
    | true =>
      simp only [hx, Bool.true_and] at h
      obtain ⟨y, hy, hfy⟩ := adt_exists_false_of_all_false h
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

private theorem adt_isTrue_domainSemiPred (db : Tables α) (S : Stack α) (cur : Level α)
    (outerTbl : String) (pairs : List (String × Expr × String))
    (hle : ∀ p ∈ pairs, p.2.1.allCols none (adtLeLvlPred S.length) 0 = true) :
    isTrue (evalExpr db (S ++ [cur]) [] (adtDomainSemiPred S.length outerTbl pairs)) =
      (db outerTbl).any fun rOuter =>
        pairs.all fun p => isTrue (cmpCell .eq (rOuter p.2.2) (evalExpr db (S ++ [cur]) [] p.2.1)) := by
  simp only [adtDomainSemiPred, evalExpr, isTrue_ofBool]
  unfold evalSelect
  simp only [Bool.false_eq_true, ↓reduceIte, orderRows_nil, window, List.drop_zero,
    evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  have hisEmpty : ∀ {β γ : Type} (l : List β) (f : β → γ), (l.map f).isEmpty = l.isEmpty := by
    intro _ _ l _; cases l <;> rfl
  rw [hisEmpty, hisEmpty, List.filter_map, hisEmpty]
  have hfilt : ((db outerTbl).filter fun rOuter =>
      holdsAll db (S ++ [cur] ++ [[rOuter]])
        (pairs.map fun p => Expr.cmp .eq (.col (S.length + 1) 0 p.2.2) p.2.1)) =
      ((db outerTbl).filter fun rOuter =>
        pairs.all fun p => isTrue (cmpCell .eq (rOuter p.2.2) (evalExpr db (S ++ [cur]) [] p.2.1))) := by
    apply List.filter_congr
    intro rOuter _
    rw [holdsAll_all, List.all_map]
    apply adt_all_congr
    intro p hp
    simp only [Function.comp, evalExpr]
    have h1 : lookupCol (S ++ [cur] ++ [[rOuter]]) (S.length + 1) 0 p.2.2 = rOuter p.2.2 := by
      unfold lookupCol
      rw [List.getElem?_append_right (by simp)]
      have : S.length + 1 - (S ++ [cur]).length = 0 := by simp
      rw [this]; rfl
    have h2 : evalExpr db (S ++ [cur] ++ [[rOuter]]) [] p.2.1 = evalExpr db (S ++ [cur]) [] p.2.1 := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using
        adt_evalExpr_append_row_le db S cur rOuter p.2.1 (hle p hp)
    rw [h1, h2]
  have hcomp : (fun rOuter => holdsAll db (S ++ [cur] ++ [[rOuter]])
      (pairs.map fun p => Expr.cmp .eq (.col (S.length + 1) 0 p.2.2) p.2.1)) =
      ((fun lv => holdsAll db (S ++ [cur] ++ [lv])
        (pairs.map fun p => Expr.cmp .eq (.col (S.length + 1) 0 p.2.2) p.2.1)) ∘ fun r => [r]) := rfl
  rw [← hcomp, hfilt]
  cases h : ((db outerTbl).filter fun rOuter =>
      pairs.all fun p => isTrue (cmpCell .eq (rOuter p.2.2) (evalExpr db (S ++ [cur]) [] p.2.1))) with
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true]
    symm
    cases hany : (db outerTbl).any (fun rOuter =>
        pairs.all fun p => isTrue (cmpCell .eq (rOuter p.2.2) (evalExpr db (S ++ [cur]) [] p.2.1))) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨r, hr, hall⟩ := List.any_eq_true.mp hany
      have hmem : r ∈ ((db outerTbl).filter fun rOuter =>
          pairs.all fun p => isTrue (cmpCell .eq (rOuter p.2.2) (evalExpr db (S ++ [cur]) [] p.2.1))) :=
        List.mem_filter.mpr ⟨hr, hall⟩
      rw [h] at hmem; cases hmem
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.not_false]
    symm
    apply List.any_eq_true.mpr
    have hmem : r ∈ ((db outerTbl).filter fun rOuter =>
        pairs.all fun p => isTrue (cmpCell .eq (rOuter p.2.2) (evalExpr db (S ++ [cur]) [] p.2.1))) := by
      rw [h]; exact List.mem_cons_self ..
    exact ⟨r, List.mem_filter.mp hmem⟩

private theorem adt_evalExpr_mem_evalKeys (db : Tables α) (S₁ S₂ : Stack α) {e : Expr} :
    ∀ {ks : List Expr}, e ∈ ks → evalKeys db S₁ ks = evalKeys db S₂ ks →
      evalExpr db S₁ [] e = evalExpr db S₂ [] e
  | [], h, _ => by cases h
  | k :: rest, h, heq => by
    simp only [evalKeys, List.cons.injEq] at heq
    rcases List.mem_cons.mp h with rfl | hrest
    · exact heq.1
    · exact adt_evalExpr_mem_evalKeys db S₁ S₂ hrest heq.2

private theorem adt_evalSelect_restrictDerivedOne (db : Tables α) (S : Stack α)
    (dPos oPos : Nat) (outerTbl : String) (outerFilter : List Expr) (qInner : Select) :
    ∃ Q : OutRow α → Bool,
      evalSelect db S (adtRestrictDerivedOne S.length dPos oPos outerTbl outerFilter qInner) =
        (evalSelect db S qInner).filter Q ∧
      ∀ row ∈ evalSelect db S qInner, Q row = false →
        ∀ lv : Level α, lv[dPos]? = some (lookupCell row) →
          (∃ rOuter ∈ db outerTbl, lv[oPos]? = some rOuter) →
          holdsAll db (S ++ [lv]) outerFilter = false := by
  cases qInner with
  | unionAll _ _ _ =>
    exact ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ h => by simp at h⟩
  | mk innerD innerItems innerFroms innerFilter grp ord off lim =>
    cases grp with
    | none => exact ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ h => by simp at h⟩
    | some innerKeys =>
      cases ord with
      | cons _ _ => exact ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ h => by simp at h⟩
      | nil =>
        cases off with
        | succ _ => exact ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ h => by simp at h⟩
        | zero =>
          cases lim with
          | some _ => exact ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ h => by simp at h⟩
          | none =>
            simp only [adtRestrictDerivedOne]
            split
            · exact ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ h => by simp at h⟩
            · rename_i hne_keys
              have hne : innerKeys ≠ [] := by
                simp only [Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff, not_or] at hne_keys
                exact hne_keys.2
              cases hks : innerKeys with
              | nil => exact absurd hks hne
              | cons k0 krest =>
                split
                · exact ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ h => by simp at h⟩
                · let rawPairs := adtEquiJoinPairs S.length dPos oPos outerFilter
                  let pairs := adtResolveKeyPairs S.length innerItems (k0 :: krest) rawPairs
                  let pred := adtDomainSemiPred S.length outerTbl pairs
                  let Q : OutRow α → Bool := fun row =>
                    (db outerTbl).any fun rOuter =>
                      pairs.all fun p => isTrue (cmpCell .eq (rOuter p.2.2) (lookupCell row p.1))
                  refine ⟨Q, ?_, ?_⟩
                  · -- Prove evalSelect db S qInner' = (evalSelect db S qInner).filter Q
                    unfold evalSelect
                    simp only [orderRows_nil, window, List.drop_zero]
                    let P : Level α → Bool := fun cur =>
                      (db outerTbl).any fun rOuter =>
                        pairs.all fun p => isTrue (cmpCell .eq (rOuter p.2.2) (evalExpr db (S ++ [cur]) [] p.2.1))
                    have hP_pred : ∀ cur, isTrue (evalExpr db (S ++ [cur]) [] pred) = P cur := fun cur =>
                      adt_isTrue_domainSemiPred db S cur outerTbl pairs
                        (fun p hp => (adt_resolveKeyPairs_mem hp).2.2.2.2)
                    have hkept :
                        ((evalFroms db S innerFroms [[]]).filter fun lv =>
                            holdsAll db (S ++ [lv]) (innerFilter ++ [pred])) =
                        (((evalFroms db S innerFroms [[]]).filter fun lv =>
                            holdsAll db (S ++ [lv]) innerFilter).filter P) := by
                      rw [List.filter_filter]
                      apply List.filter_congr
                      intro lv _
                      rw [holdsAll_append, holdsAll_single, hP_pred, Bool.and_comm]
                    dsimp only [pred, pairs, rawPairs] at hkept
                    rw [hkept]
                    have hP_resp : ∀ x y : Level α,
                        evalKeys db (S ++ [x]) (k0 :: krest) = evalKeys db (S ++ [y]) (k0 :: krest) →
                        P x = P y := by
                      intro x y hkeq
                      dsimp only [P]
                      apply congrArg (List.any (db outerTbl))
                      funext rOuter
                      apply adt_all_congr
                      intro p hp
                      have hkmem : p.2.1 ∈ k0 :: krest := (adt_resolveKeyPairs_mem hp).2.2.1
                      rw [adt_evalExpr_mem_evalKeys db (S ++ [x]) (S ++ [y]) hkmem hkeq]
                    rw [adt_groupBy_filter_respects (fun lv => evalKeys db (S ++ [lv]) (k0 :: krest)) P hP_resp]
                    have hmap_filt :
                        ((((groupBy (fun lv => evalKeys db (S ++ [lv]) (k0 :: krest))
                            ((evalFroms db S innerFroms [[]]).filter fun lv =>
                              holdsAll db (S ++ [lv]) innerFilter)).filter
                            (adtHeadP P)).map
                            fun g => (g.headD [], g)).map
                            fun p => evalItems db (S ++ [p.1]) p.2 innerItems) =
                        ((((groupBy (fun lv => evalKeys db (S ++ [lv]) (k0 :: krest))
                            ((evalFroms db S innerFroms [[]]).filter fun lv =>
                              holdsAll db (S ++ [lv]) innerFilter)).map
                            fun g => (g.headD [], g)).map
                            fun p => evalItems db (S ++ [p.1]) p.2 innerItems).filter Q) := by
                      rw [List.map_map, List.map_map, List.filter_map]
                      congr 1
                      apply List.filter_congr
                      intro g hg
                      have hgne := groupBy_nonempty (fun lv => evalKeys db (S ++ [lv]) (k0 :: krest)) _ g hg
                      cases g with
                      | nil => exact absurd rfl hgne
                      | cons hd tl =>
                        simp only [Function.comp, List.headD_cons, adtHeadP]
                        dsimp only [P, Q]
                        apply congrArg (List.any (db outerTbl))
                        funext rOuter
                        apply adt_all_congr
                        intro p hp
                        have hres := adt_resolveKeyPairs_mem hp
                        rw [adt_lookupCell_evalItems_find? db (S ++ [hd]) (hd :: tl) p.1 p.2.1 hres.2.1,
                          adt_evalExpr_noAgg db (S ++ [hd]) (hd :: tl) p.2.1 hres.2.2.2.1]
                    cases innerD with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hmap_filt
                    | true => simp only [↓reduceIte]; rw [hmap_filt]; exact adt_uniqueBy_id_filter Q _
                  · -- Prove Q row = false implies outerFilter fails
                    intro row _ hQfalse lv hlvD ⟨rOuter, hrOuter, hlvO⟩
                    have hall_false : (pairs.all fun p =>
                        isTrue (cmpCell .eq (rOuter p.2.2) (lookupCell row p.1))) = false := by
                      cases h : pairs.all fun p =>
                          isTrue (cmpCell .eq (rOuter p.2.2) (lookupCell row p.1)) with
                      | false => rfl
                      | true =>
                        exfalso
                        have htrue : Q row = true := List.any_eq_true.mpr ⟨rOuter, hrOuter, h⟩
                        rw [htrue] at hQfalse; cases hQfalse
                    obtain ⟨p, hp, hcmp_false⟩ := adt_exists_false_of_all_false hall_false
                    have hraw := (adt_resolveKeyPairs_mem hp).1
                    have heq_mem := adt_equiJoinPairs_mem hraw
                    rw [holdsAll_all]
                    cases hfa : outerFilter.all (fun e => isTrue (evalExpr db (S ++ [lv]) [] e)) with
                    | false => rfl
                    | true =>
                      exfalso
                      have hall := List.all_eq_true.mp hfa
                      have hlookupD : lookupCol (S ++ [lv]) S.length dPos p.1 = lookupCell row p.1 := by
                        unfold lookupCol
                        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                          List.getElem?_cons_zero]
                        dsimp only
                        rw [hlvD]
                      have hlookupO : lookupCol (S ++ [lv]) S.length oPos p.2.2 = rOuter p.2.2 := by
                        unfold lookupCol
                        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                          List.getElem?_cons_zero]
                        dsimp only
                        rw [hlvO]
                      rcases heq_mem with h1 | h2
                      · have ht := hall _ h1
                        simp only [evalExpr, hlookupD, hlookupO] at ht
                        rw [cmpCell_eq_comm] at ht
                        rw [ht] at hcmp_false; cases hcmp_false
                      · have ht := hall _ h2
                        simp only [evalExpr, hlookupD, hlookupO] at ht
                        rw [ht] at hcmp_false; cases hcmp_false

private theorem adt_evalSelect_restrictDerivedAll (db : Tables α) (S : Stack α)
    (dPos : Nat) (outerFilter : List Expr) (fsFull : List From)
    (hfull : ∀ oPos outerTbl, (oPos, outerTbl) ∈ adtInnerTables 0 fsFull →
      ∀ lv ∈ evalFroms db S fsFull [[]], ∃ r ∈ db outerTbl, lv[oPos]? = some r) :
    ∀ (ots : List (Nat × String)),
      (∀ p ∈ ots, p ∈ adtInnerTables 0 fsFull) →
      ∀ (qInner : Select),
        ∃ Q : OutRow α → Bool,
          evalSelect db S (adtRestrictDerivedAll S.length dPos outerFilter ots qInner) =
            (evalSelect db S qInner).filter Q ∧
          ∀ row ∈ evalSelect db S qInner, Q row = false →
            ∀ lv ∈ evalFroms db S fsFull [[]],
              lv[dPos]? = some (lookupCell row) →
              holdsAll db (S ++ [lv]) outerFilter = false
  | [], _, qInner => ⟨fun _ => true, (List.filter_eq_self.mpr fun _ _ => rfl).symm, fun _ _ h => by simp at h⟩
  | (oPos, outerTbl) :: rest, hots, qInner => by
    obtain ⟨Q1, hEq1, hFail1⟩ :=
      adt_evalSelect_restrictDerivedOne db S dPos oPos outerTbl outerFilter qInner
    obtain ⟨Q2, hEq2, hFail2⟩ :=
      adt_evalSelect_restrictDerivedAll db S dPos outerFilter fsFull hfull rest
        (fun p hp => hots p (List.mem_cons_of_mem _ hp))
        (adtRestrictDerivedOne S.length dPos oPos outerTbl outerFilter qInner)
    refine ⟨fun r => Q1 r && Q2 r, ?_, ?_⟩
    · simp only [adtRestrictDerivedAll, hEq2, hEq1, List.filter_filter]
      apply List.filter_congr
      intro r _; exact Bool.and_comm _ _
    · intro row hrow hfalse lv hlv hlvD
      cases hq1 : Q1 row with
      | false =>
        exact hFail1 row hrow hq1 lv hlvD
          (hfull oPos outerTbl (hots _ (List.mem_cons_self ..)) lv hlv)
      | true =>
        have hq2 : Q2 row = false := by simpa [hq1] using hfalse
        have hrow1 : row ∈ evalSelect db S (adtRestrictDerivedOne S.length dPos oPos outerTbl outerFilter qInner) := by
          rw [hEq1]; exact List.mem_filter.mpr ⟨hrow, hq1⟩
        exact hFail2 row hrow1 hq2 lv hlv hlvD

private theorem adt_filter_derived_step (db : Tables α) (S : Stack α)
    (pre suf : List From) (outerFilter : List Expr)
    (qInner qInner' : Select) (Q : OutRow α → Bool)
    (hEq : evalSelect db S qInner' = (evalSelect db S qInner).filter Q)
    (hFail : ∀ row ∈ evalSelect db S qInner, Q row = false →
      ∀ lv ∈ evalFroms db S (pre ++ [.item (.derived qInner)] ++ suf) [[]],
        lv[width pre]? = some (lookupCell row) →
        holdsAll db (S ++ [lv]) outerFilter = false) :
    ((evalFroms db S (pre ++ [.item (.derived qInner')] ++ suf) [[]]).filter
        fun lv => holdsAll db (S ++ [lv]) outerFilter) =
    ((evalFroms db S (pre ++ [.item (.derived qInner)] ++ suf) [[]]).filter
        fun lv => holdsAll db (S ++ [lv]) outerFilter) := by
  have hshape : ∀ q : Select,
      ((evalFroms db S (pre ++ [.item (.derived q)] ++ suf) [[]]).filter
        fun lv => holdsAll db (S ++ [lv]) outerFilter) =
      (evalFroms db S pre [[]]).flatMap fun lv1 =>
        (evalSelect db S q).flatMap fun row =>
          (evalFroms db S suf [lv1 ++ [lookupCell row]]).filter
            fun lv => holdsAll db (S ++ [lv]) outerFilter := by
    intro q
    rw [evalFroms_append, evalFroms_append]
    simp only [evalFroms, evalItem]
    rw [evalFroms_flatMap_fn, List.filter_flatMap]
    apply flatMap_congr'
    intro lv1 _
    rw [List.map_map, evalFroms_flatMap, List.flatMap_map, List.filter_flatMap]
    rfl
  rw [hshape qInner', hshape qInner, hEq]
  apply flatMap_congr'
  intro lv1 hlv1
  have hlv1_len : lv1.length = width pre := by
    have := evalFroms_width_eq db S pre 0 [[]] (fun _ h => by simp at h; simp [h]) lv1 hlv1
    simpa using this
  have hmem_full : ∀ row ∈ evalSelect db S qInner,
      ∀ lv ∈ evalFroms db S suf [lv1 ++ [lookupCell row]],
        lv ∈ evalFroms db S (pre ++ [.item (.derived qInner)] ++ suf) [[]] := by
    intro row hrow lv hlv
    rw [evalFroms_append, evalFroms_append]
    simp only [evalFroms, evalItem]
    rw [evalFroms_flatMap]
    refine List.mem_flatMap.mpr ⟨lv1 ++ [lookupCell row], ?_, hlv⟩
    refine List.mem_flatMap.mpr ⟨lv1, hlv1, ?_⟩
    exact List.mem_map.mpr ⟨lookupCell row, List.mem_map.mpr ⟨row, hrow, rfl⟩, rfl⟩
  have haux : ∀ rows : List (OutRow α),
      (∀ row ∈ rows, row ∈ evalSelect db S qInner) →
      (rows.filter Q).flatMap (fun row =>
        (evalFroms db S suf [lv1 ++ [lookupCell row]]).filter
          fun lv => holdsAll db (S ++ [lv]) outerFilter) =
      rows.flatMap (fun row =>
        (evalFroms db S suf [lv1 ++ [lookupCell row]]).filter
          fun lv => holdsAll db (S ++ [lv]) outerFilter) := by
    intro rows hsub
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.filter_cons, List.flatMap_cons]
      cases hQr : Q r with
      | true =>
        simp only [↓reduceIte, List.flatMap_cons]
        exact congrArg (_ ++ ·) (ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnil : ((evalFroms db S suf [lv1 ++ [lookupCell r]]).filter
            fun lv => holdsAll db (S ++ [lv]) outerFilter) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro lv hlv
          have hpos : lv[width pre]? = some (lookupCell r) := by
            obtain ⟨ext, rfl, _⟩ := evalFroms_prefix db S suf (lv1 ++ [lookupCell r]) lv hlv
            rw [List.append_assoc, List.getElem?_append_right (by omega), hlv1_len, Nat.sub_self]
            rfl
          have hfalse := hFail r (hsub r (List.mem_cons_self ..)) hQr lv
            (hmem_full r (hsub r (List.mem_cons_self ..)) lv hlv) hpos
          simp [hfalse]
        rw [hnil, List.nil_append]
        exact ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
  exact haux _ (fun _ h => h)

private theorem adt_innerTables_restrictFroms (lvl : Nat) (ots : List (Nat × String))
    (outerFilter : List Expr) :
    ∀ (pos : Nat) (fs : List From),
      adtInnerTables pos (adtRestrictFroms lvl ots outerFilter pos fs) = adtInnerTables pos fs
  | _, [] => rfl
  | pos, .item (.derived _) :: rest => by
    simp only [adtRestrictFroms, adtInnerTables, From.width]
    exact adt_innerTables_restrictFroms lvl ots outerFilter (pos + 1) rest
  | pos, .item (.table tbl) :: rest => by
    simp only [adtRestrictFroms, adtInnerTables, From.width]
    exact congrArg ((pos, tbl) :: ·) (adt_innerTables_restrictFroms lvl ots outerFilter (pos + 1) rest)
  | pos, .item (.lateral _) :: rest => by
    simp only [adtRestrictFroms, adtInnerTables, From.width]
    exact adt_innerTables_restrictFroms lvl ots outerFilter (pos + 1) rest
  | pos, .item (.unnest _) :: rest => by
    simp only [adtRestrictFroms, adtInnerTables, From.width]
    exact adt_innerTables_restrictFroms lvl ots outerFilter (pos + 1) rest
  | pos, .item (.recTrail ..) :: rest => by
    simp only [adtRestrictFroms, adtInnerTables, From.width]
    exact adt_innerTables_restrictFroms lvl ots outerFilter (pos + 1) rest
  | pos, .item (.magicRecTrail ..) :: rest => by
    simp only [adtRestrictFroms, adtInnerTables, From.width]
    exact adt_innerTables_restrictFroms lvl ots outerFilter (pos + 1) rest
  | pos, .item (.reach ..) :: rest => by
    simp only [adtRestrictFroms, adtInnerTables, From.width]
    exact adt_innerTables_restrictFroms lvl ots outerFilter (pos + 1) rest
  | pos, .item (.minDepthReach ..) :: rest => by
    simp only [adtRestrictFroms, adtInnerTables, From.width]
    exact adt_innerTables_restrictFroms lvl ots outerFilter (pos + 1) rest
  | pos, .item (.windowAgg ..) :: rest => by
    simp only [adtRestrictFroms, adtInnerTables, From.width]
    exact adt_innerTables_restrictFroms lvl ots outerFilter (pos + 1) rest
  | pos, .leftJoin is on :: rest => by
    simp only [adtRestrictFroms, adtInnerTables, From.width]
    exact adt_innerTables_restrictFroms lvl ots outerFilter (pos + is.length) rest

private theorem adt_innerTables_append :
    ∀ (pre suf : List From) (pos : Nat),
      adtInnerTables pos (pre ++ suf) =
        adtInnerTables pos pre ++ adtInnerTables (pos + width pre) suf
  | [], suf, pos => by simp [adtInnerTables, width]
  | f :: rest, suf, pos => by
    have hstep : pos + f.width + width rest = pos + width (f :: rest) := by
      simp [width]; omega
    cases f with
    | leftJoin is on =>
      simp only [List.cons_append, adtInnerTables, From.width] at hstep ⊢
      rw [adt_innerTables_append rest suf (pos + is.length), hstep]
    | item it =>
      cases it with
      | table tbl =>
        simp only [List.cons_append, adtInnerTables, From.width] at hstep ⊢
        rw [adt_innerTables_append rest suf (pos + 1), hstep]
      | derived _ | lateral _ | unnest _ | recTrail _ _ _ _ _ _ _ _ _ _ _ _
      | magicRecTrail _ _ _ _ _ _ _ _ _ _ | reach _ _ _ _ _ _ | minDepthReach _ _ _ _ _ _
      | windowAgg _ _ _ _ =>
        simp only [List.cons_append, adtInnerTables, From.width] at hstep ⊢
        rw [adt_innerTables_append rest suf (pos + 1), hstep]

private theorem adt_restrictFroms_filter_eq (db : Tables α) (S : Stack α)
    (ots : List (Nat × String)) (outerFilter : List Expr) :
    ∀ (suf pre : List From),
      (∀ p ∈ ots, p ∈ adtInnerTables 0 (pre ++ suf)) →
      ((evalFroms db S (pre ++ adtRestrictFroms S.length ots outerFilter (width pre) suf) [[]]).filter
          fun lv => holdsAll db (S ++ [lv]) outerFilter) =
      ((evalFroms db S (pre ++ suf) [[]]).filter
          fun lv => holdsAll db (S ++ [lv]) outerFilter)
  | [], pre, _ => by simp [adtRestrictFroms]
  | f :: rest, pre, hots => by
    have hstep : ∀ f' : From,
        f'.width = f.width →
        (∀ p ∈ ots, p ∈ adtInnerTables 0 ((pre ++ [f']) ++ rest)) →
        ((evalFroms db S ((pre ++ [f']) ++ rest) [[]]).filter fun lv => holdsAll db (S ++ [lv]) outerFilter) =
        ((evalFroms db S (pre ++ f :: rest) [[]]).filter fun lv => holdsAll db (S ++ [lv]) outerFilter) →
        ((evalFroms db S (pre ++ f' :: adtRestrictFroms S.length ots outerFilter (width pre + f.width) rest) [[]]).filter
          fun lv => holdsAll db (S ++ [lv]) outerFilter) =
        ((evalFroms db S (pre ++ f :: rest) [[]]).filter
          fun lv => holdsAll db (S ++ [lv]) outerFilter) := by
      intro f' hwf hots' hmid
      have hw : width (pre ++ [f']) = width pre + f.width := by
        rw [width_append, ← hwf]; simp [width]
      have hreassoc : pre ++ f' :: adtRestrictFroms S.length ots outerFilter (width pre + f.width) rest =
          (pre ++ [f']) ++ adtRestrictFroms S.length ots outerFilter (width (pre ++ [f'])) rest := by
        rw [hw, List.append_assoc]; rfl
      rw [hreassoc, adt_restrictFroms_filter_eq db S ots outerFilter rest (pre ++ [f']) hots', hmid]
    cases f with
    | leftJoin is on =>
      simp only [adtRestrictFroms]
      exact hstep (.leftJoin is on) rfl (by simpa [List.append_assoc] using hots)
        (by simp [List.append_assoc])
    | item it =>
      cases it with
      | derived qInner =>
        simp only [adtRestrictFroms, From.width]
        let qInner' := adtRestrictDerivedAll S.length (width pre) outerFilter ots qInner
        have hfull : ∀ oPos outerTbl, (oPos, outerTbl) ∈ adtInnerTables 0 (pre ++ [.item (.derived qInner)] ++ rest) →
            ∀ lv ∈ evalFroms db S (pre ++ [.item (.derived qInner)] ++ rest) [[]],
              ∃ r ∈ db outerTbl, lv[oPos]? = some r := fun oPos outerTbl hmem lv hlv =>
          adt_evalFroms_innerTable_mem db S _ 0 [[]] (fun _ h => by simp at h; simp [h]) hmem lv hlv
        have hots_re : ∀ p ∈ ots, p ∈ adtInnerTables 0 (pre ++ [.item (.derived qInner)] ++ rest) := by
          simpa [List.append_assoc] using hots
        obtain ⟨Q, hEq, hFail⟩ :=
          adt_evalSelect_restrictDerivedAll db S (width pre) outerFilter
            (pre ++ [.item (.derived qInner)] ++ rest) hfull ots hots_re qInner
        have hmid :
            ((evalFroms db S ((pre ++ [.item (.derived qInner')]) ++ rest) [[]]).filter
              fun lv => holdsAll db (S ++ [lv]) outerFilter) =
            ((evalFroms db S (pre ++ .item (.derived qInner) :: rest) [[]]).filter
              fun lv => holdsAll db (S ++ [lv]) outerFilter) := by
          simpa [List.append_assoc] using
            adt_filter_derived_step db S pre rest outerFilter qInner qInner' Q hEq hFail
        have hots' : ∀ p ∈ ots, p ∈ adtInnerTables 0 ((pre ++ [.item (.derived qInner')]) ++ rest) := by
          intro p hp
          have hp0 := hots_re p hp
          rw [adt_innerTables_append, adt_innerTables_append] at hp0 ⊢
          simpa [adtInnerTables, width, From.width] using hp0
        exact hstep (.item (.derived qInner')) rfl hots' hmid
      | table _ | lateral _ | unnest _ | recTrail _ _ _ _ _ _ _ _ _ _ _ _ | magicRecTrail _ _ _ _ _ _ _ _ _ _
      | reach _ _ _ _ _ _ | minDepthReach _ _ _ _ _ _ | windowAgg _ _ _ _ =>
        simp only [adtRestrictFroms]
        exact hstep _ rfl (by simpa [List.append_assoc] using hots) (by simp [List.append_assoc])

theorem adtAggDomainRestrictSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (adtAggDomainRestrictSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [adtAggDomainRestrictSelect]
    refine evalSelect_mk_congr db S S d items items _ froms filter filter grp grp ord off lim ?_ (fun _ => rfl) (fun _ => rfl)
    have h := adt_restrictFroms_filter_eq db S (adtInnerTables 0 froms) filter froms [] (fun _ hp => hp)
    simpa [width] using h

/-- **`aggDomainRestrict_sound`**: unconditional soundness of `agg.domain-restriction`
(`DuplicateEliminatedDomainOptimizer`). -/
theorem aggDomainRestrict_sound (db : Tables α) (q : Query) :
    evalQuery db (aggDomainRestrict q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (adtAggDomainRestrictSelect_sound db) [] q

end AggDomainSoundness

/-! ## Part 2: Group-By Top-K (`agg.groupby-top-key`) -/

/-- Filter input rows to those whose group key is among the top `n` distinct group keys
under `cmp` (breaking ties by order of first appearance, matching `groupBy`). -/
def topKeyFilter {β γ : Type} [DecidableEq β] (key : γ → β) (cmp : β → β → Ordering)
    (n : Nat) (xs : List γ) : List γ :=
  let topKeys := (sortBy (fun a b => cmp a b == .lt) (dedupFirst (xs.map key))).take n
  xs.filter fun x => decide (key x ∈ topKeys)

/-- Shift column references at level `≥ lvl` up by 1 (when inserting a level at `lvl`). -/
private def adtShiftUp (lvl : Nat) (l p : Nat) (c : String) : Expr :=
  if l < lvl then .col l p c else .col (l + 1) p c

/-- Find the first index of `e` in `xs`. -/
private def adtFindExprIdx (e : Expr) : List Expr → Nat → Option Nat
  | [], _ => none
  | x :: rest, i => if adtExprEq x e then some i else adtFindExprIdx e rest (i + 1)

/-- Map each `(ordIdx, dir, nulls)` in `ord` to `(keyIdx, dir, nulls)` when `items[ordIdx]`
projects `ks[keyIdx]`. -/
private def adtMapOrdToKeys (items : List (Expr × String)) (ks : List Expr) :
    List (Nat × SortDir × NullsOrder) → Option (List (Nat × SortDir × NullsOrder))
  | [] => some []
  | (ordIdx, dir, nulls) :: rest =>
    match items[ordIdx]? with
    | some (e, _) =>
      match adtFindExprIdx e ks 0 with
      | some keyIdx =>
        match adtMapOrdToKeys items ks rest with
        | some mapped => some ((keyIdx, dir, nulls) :: mapped)
        | none => none
      | none => none
    | none => none

/-- Build the top-K key-filter `EXISTS` predicate for `GroupByTopKey`. -/
private def adtTopKeyExistsPred (lvl : Nat) (froms : List From) (filter : List Expr)
    (ks : List Expr) (topKOrd : List (Nat × SortDir × NullsOrder)) (n : Nat) : Expr :=
  let topKItems : List (Expr × String) :=
    ks.zipIdx.map fun (k, i) => (k, "_tk" ++ toString i)
  let topKSub : Select := .mk false topKItems froms filter (some ks) topKOrd 0 (some n)
  let topKSubShifted : Select := topKSub.mapCols none (adtShiftUp lvl) 0
  let matchPreds : List Expr :=
    ks.zipIdx.map fun (k, i) => adtIsNotDistinctFrom (.col (lvl + 1) 0 ("_tk" ++ toString i)) k
  .exists (.mk false [(.lit (.int 1), "_")] [.item (.derived topKSubShifted)] matchPreds none [] 0 none)

/-- Local `agg.groupby-top-key` rewrite on a single `Select`. -/
def adtGroupByTopKeySelect (lvl : Nat) : Select → Select
  | q@(.mk false items froms filter (some ks) ord 0 (some n)) =>
    if ks.isEmpty || ord.isEmpty then q
    else if !ks.all (fun k => adtNoAgg k && k.allCols none (adtLeLvlPred lvl) 0) then q
    else if !decide (((List.range ks.length).map fun i => "_tk" ++ toString i).Nodup) then q
    else
      match adtMapOrdToKeys items ks ord with
      | none => q
      | some topKOrd =>
        let pred := adtTopKeyExistsPred lvl froms filter ks topKOrd n
        .mk false items froms (filter ++ [pred]) (some ks) ord 0 (some n)
  | q => q

/-- Full `agg.groupby-top-key` pass over a SQL query (`GroupByTopKey`). -/
def groupByTopKey (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) adtGroupByTopKeySelect 0

theorem groupByTopKey_outputNames (q : Query) :
    (groupByTopKey q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => by
    cases s with
    | unionAll _ _ _ => rfl
    | mk d items froms filter grp ord off lim =>
      cases d with
      | true => rfl
      | false =>
        cases grp with
        | none => rfl
        | some ks =>
          cases off with
          | succ _ => rfl
          | zero =>
            cases lim with
            | none => rfl
            | some n =>
              simp only [adtGroupByTopKeySelect]
              split
              · rfl
              · split
                · rfl
                · split
                  · rfl
                  · cases adtMapOrdToKeys items ks ord <;> rfl) 0 q

section TopKeySoundness

/-! ### Stability of `sortBy` under `filter` and exactness of `topKeyFilter` -/

private theorem adt_insertBy_filter_false {γ : Type} (lt : γ → γ → Bool) (pred : γ → Bool)
    (x : γ) (hx : pred x = false) :
    ∀ acc : List γ, (insertBy lt x acc).filter pred = acc.filter pred
  | [] => by simp [insertBy, hx]
  | y :: ys => by
    simp only [insertBy]
    split
    · simp [List.filter_cons, hx]
    · simp only [List.filter_cons, adt_insertBy_filter_false lt pred x hx ys]

private theorem adt_insertBy_all_lt {γ : Type} {cmp : γ → γ → Ordering} (x : γ) :
    ∀ {ys : List γ}, (∀ z ∈ ys, cmp x z = .lt) →
      insertBy (fun a b => cmp a b == .lt) x ys = x :: ys
  | [], _ => rfl
  | y :: ys, h => by
    simp [insertBy, h y (List.mem_cons_self ..)]

private theorem adt_insertBy_filter_true {γ : Type} {cmp : γ → γ → Ordering}
    (hcmp : TotalPreorder cmp) (pred : γ → Bool) (x : γ) (hx : pred x = true) :
    ∀ {acc : List γ}, SortedBy cmp acc →
      insertBy (fun a b => cmp a b == .lt) x (acc.filter pred) =
        (insertBy (fun a b => cmp a b == .lt) x acc).filter pred
  | [], _ => by simp [insertBy, hx]
  | y :: ys, hs => by
    simp only [SortedBy, List.pairwise_cons] at hs
    obtain ⟨hy, hys⟩ := hs
    simp only [insertBy, List.filter_cons]
    by_cases hxy : (cmp x y == .lt) = true
    · have hxy' : cmp x y = .lt := by simpa using hxy
      cases hPy : pred y with
      | true =>
        simp [insertBy, hxy, hPy, hx]
      | false =>
        simp only [hxy, hPy, ↓reduceIte, List.filter_cons, hx, Bool.false_eq_true]
        apply adt_insertBy_all_lt
        intro z hz
        have hzm : z ∈ ys := (List.mem_filter.mp hz).1
        have hyz : cmp y z ≠ .gt := fun hgt => hy z hzm ((hcmp.gt_iff_lt y z).mp hgt)
        exact hcmp.lt_of_lt_of_le hxy' hyz
    · have hxyf : (cmp x y == .lt) = false := by cases h : (cmp x y == .lt) <;> simp_all
      cases hPy : pred y with
      | true =>
        simp only [hxyf, hPy, Bool.false_eq_true, ↓reduceIte, insertBy, List.filter_cons]
        exact congrArg (y :: ·) (adt_insertBy_filter_true hcmp pred x hx hys)
      | false =>
        simp only [hxyf, hPy, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        exact adt_insertBy_filter_true hcmp pred x hx hys

private theorem adt_sortBy_filter {γ : Type} {cmp : γ → γ → Ordering}
    (hcmp : TotalPreorder cmp) (pred : γ → Bool) (xs : List γ) :
    sortBy (fun a b => cmp a b == .lt) (xs.filter pred) =
      (sortBy (fun a b => cmp a b == .lt) xs).filter pred := by
  suffices ∀ (xs acc : List γ), SortedBy cmp acc →
      (xs.filter pred).foldl (fun a x => insertBy (fun u v => cmp u v == .lt) x a) (acc.filter pred) =
        (xs.foldl (fun a x => insertBy (fun u v => cmp u v == .lt) x a) acc).filter pred by
    simpa [sortBy] using this xs [] List.Pairwise.nil
  intro xs
  induction xs with
  | nil => intro acc _; rfl
  | cons x rest ih =>
    intro acc hacc
    simp only [List.filter_cons, List.foldl_cons]
    cases hPx : pred x with
    | true =>
      simp only [↓reduceIte, List.foldl_cons]
      rw [adt_insertBy_filter_true hcmp pred x hPx hacc]
      exact ih _ (sorted_insertBy hcmp x acc hacc)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← adt_insertBy_filter_false (fun u v => cmp u v == .lt) pred x hPx acc]
      exact ih _ (sorted_insertBy hcmp x acc hacc)

private theorem adt_groupBy_keys_nodup {β γ : Type} [DecidableEq β] (key : γ → β) (d : γ)
    (xs : List γ) : ((groupBy key xs).map fun g => key (g.headD d)).Nodup := by
  rw [adt_groupBy_map_key_eq_dedupFirst]
  exact adt_dedupFirst_nodup _

private theorem adt_nodup_append_disjoint {β : Type} :
    ∀ {a b : List β}, (a ++ b).Nodup → ∀ x ∈ a, x ∉ b
  | [], _, _, _, h => by cases h
  | y :: ys, b, hnd, x, hx => by
    obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · intro hxb; exact hy (List.mem_append_right _ hxb)
    · exact adt_nodup_append_disjoint hys x hx'

private theorem adt_filter_take_of_nodup_map {β γ : Type} [DecidableEq β]
    (f : γ → β) (n : Nat) {l : List γ} (hnd : (l.map f).Nodup) :
    l.filter (fun x => decide (f x ∈ (l.take n).map f)) = l.take n := by
  have hsplit : l.take n ++ l.drop n = l := List.take_append_drop n l
  have h1 : (l.take n).filter (fun x => decide (f x ∈ (l.take n).map f)) = l.take n :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have h2 : (l.drop n).filter (fun x => decide (f x ∈ (l.take n).map f)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp only [decide_eq_true_eq]
    intro hmem
    have hnd' : ((l.take n).map f ++ (l.drop n).map f).Nodup := by
      rw [← List.map_append, List.take_append_drop]; exact hnd
    exact adt_nodup_append_disjoint hnd' (f x) hmem (List.mem_map.mpr ⟨x, hx, rfl⟩)
  calc l.filter (fun x => decide (f x ∈ (l.take n).map f))
      = (l.take n ++ l.drop n).filter (fun x => decide (f x ∈ (l.take n).map f)) := by rw [hsplit]
    _ = l.take n := by rw [List.filter_append, h1, h2, List.append_nil]

private theorem adt_sortBy_map_congr {γ δ : Type} {f : γ → δ} {lt₁ : γ → γ → Bool}
    {lt₂ : δ → δ → Bool} {xs : List γ} (P : γ → Prop)
    (hP : ∀ x ∈ xs, P x)
    (hlt : ∀ a b, P a → P b → lt₁ a b = lt₂ (f a) (f b)) :
    sortBy lt₂ (xs.map f) = (sortBy lt₁ xs).map f := by
  let R : γ → δ → Prop := fun x y => P x ∧ y = f x
  have hF : Forall2 R xs (xs.map f) := by
    simpa [List.map_id] using Forall2.of_map (R := R) (f := id) (g := f) (fun x hx => ⟨hP x hx, rfl⟩)
  have hS : Forall2 R (sortBy lt₁ xs) (sortBy lt₂ (xs.map f)) :=
    Forall2.sortBy_eq (fun a₁ a₂ b₁ b₂ ⟨haP, haEq⟩ ⟨hbP, hbEq⟩ => by
      subst haEq; subst hbEq; exact hlt a₁ b₁ haP hbP) hF
  have hM := Forall2.map_eq (f := f) (g := id) (fun _ _ ⟨_, hEq⟩ => hEq.symm) hS
  simpa [List.map_id] using hM.symm

/-- **`topKeyFilter_groupBy_sortBy_take`**: filtering input rows with `topKeyFilter`
before `groupBy`, group projection, `ORDER BY`, and `LIMIT n` produces the exact same
result as aggregating all input rows, sorting, and taking `n` (under `TotalPreorder`). -/
theorem topKeyFilter_groupBy_sortBy_take {β γ δ : Type} [DecidableEq β]
    {cmp : β → β → Ordering} (hcmp : TotalPreorder cmp)
    (key : γ → β) (d : γ) (f : List γ → δ) (rowCmpFn : δ → δ → Ordering)
    (hrc : ∀ g₁ g₂, g₁ ≠ [] → g₂ ≠ [] →
      rowCmpFn (f g₁) (f g₂) = cmp (key (g₁.headD d)) (key (g₂.headD d)))
    (n : Nat) (xs : List γ) :
    (sortBy (fun a b => rowCmpFn a b == .lt)
        ((groupBy key (topKeyFilter key cmp n xs)).map f)).take n =
    (sortBy (fun a b => rowCmpFn a b == .lt)
        ((groupBy key xs).map f)).take n := by
  let keyOf : List γ → β := fun g => key (g.headD d)
  let cmpG : List γ → List γ → Ordering := fun g₁ g₂ => cmp (keyOf g₁) (keyOf g₂)
  have hcmpG : TotalPreorder cmpG :=
    { swap := fun _ _ => hcmp.swap _ _
      trans := fun _ _ _ => hcmp.trans _ _ _ }
  let groups := groupBy key xs
  let topKeys := (sortBy (fun a b => cmp a b == .lt) (dedupFirst (xs.map key))).take n
  have htopKeys_eq : topKeys = ((sortBy (fun a b => cmpG a b == .lt) groups).take n).map keyOf := by
    dsimp only [topKeys]
    rw [← adt_groupBy_map_key_eq_dedupFirst key d xs]
    rw [adt_sortBy_map_congr (f := keyOf) (P := fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => rfl)]
    rw [List.map_take]
  have hgb_filt : groupBy key (topKeyFilter key cmp n xs) =
      groups.filter (fun g => decide (keyOf g ∈ topKeys)) := by
    unfold topKeyFilter
    rw [adt_groupBy_filter_respects key (fun x => decide (key x ∈ topKeys))
      (fun x y hxy => by simp [hxy])]
    apply List.filter_congr
    intro g hg
    have hne := groupBy_nonempty key xs g hg
    cases g with
    | nil => exact absurd rfl hne
    | cons hd tl => rfl
  have hsort_lhs : sortBy (fun a b => rowCmpFn a b == .lt)
      ((groupBy key (topKeyFilter key cmp n xs)).map f) =
      (sortBy (fun a b => cmpG a b == .lt) (groupBy key (topKeyFilter key cmp n xs))).map f :=
    adt_sortBy_map_congr (P := fun g => g ≠ [])
      (fun g hg => groupBy_nonempty key _ g hg)
      (fun g₁ g₂ h1 h2 => by simp [cmpG, keyOf, hrc g₁ g₂ h1 h2])
  have hsort_rhs : sortBy (fun a b => rowCmpFn a b == .lt) (groups.map f) =
      (sortBy (fun a b => cmpG a b == .lt) groups).map f :=
    adt_sortBy_map_congr (P := fun g => g ≠ [])
      (fun g hg => groupBy_nonempty key xs g hg)
      (fun g₁ g₂ h1 h2 => by simp [cmpG, keyOf, hrc g₁ g₂ h1 h2])
  rw [hsort_lhs, hsort_rhs, hgb_filt, adt_sortBy_filter hcmpG]
  have hnd : ((sortBy (fun a b => cmpG a b == .lt) groups).map keyOf).Nodup :=
    ((perm_sortBy _ groups).map keyOf).nodup_iff.mpr (adt_groupBy_keys_nodup key d xs)
  rw [htopKeys_eq, adt_filter_take_of_nodup_map keyOf n hnd]
  rw [List.map_take, List.take_take, Nat.min_self]

section GroupByTopKeySelectSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem adt_lookupCol_shiftUp (S : Stack α) (cur : Level α) (ext : Stack α)
    (l p : Nat) (c : String) :
    evalExpr db (S ++ [cur] ++ ext) grp2 (adtShiftUp S.length l p c) =
      lookupCol (S ++ ext) l p c := by
  simp only [adtShiftUp]
  split
  · rename_i hlt
    simp only [evalExpr, lookupCol]
    rw [List.append_assoc, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rename_i hnlt
    have hge : S.length ≤ l := Nat.le_of_not_lt hnlt
    simp only [evalExpr, lookupCol]
    have hlen1 : (S ++ [cur]).length = S.length + 1 := by simp
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right hge, hlen1]
    have hsub : l + 1 - (S.length + 1) = l - S.length := by omega
    rw [hsub]

mutual
private theorem adt_exprAllCols_true : ∀ e : Expr, e.allCols none (fun _ _ _ => true) 0 = true
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp [Expr.allCols, adt_exprAllCols_true a, adt_exprAllCols_true b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => adt_exprAllCols_true a
  | .caseWhen arms e => by simp [Expr.allCols, adt_armsAllCols_true arms, adt_exprAllCols_true e]
  | .array xs | .fn _ xs => adt_exprsAllCols_true xs
  | .exists s | .sub s => adt_selectAllCols_true s

private theorem adt_armsAllCols_true : ∀ arms : List (Expr × Expr), armsAllCols none (fun _ _ _ => true) 0 arms = true
  | [] => rfl
  | (c, v) :: rest => by simp [armsAllCols, adt_exprAllCols_true c, adt_exprAllCols_true v, adt_armsAllCols_true rest]

private theorem adt_exprsAllCols_true : ∀ xs : List Expr, exprsAllCols none (fun _ _ _ => true) 0 xs = true
  | [] => rfl
  | e :: rest => by simp [exprsAllCols, adt_exprAllCols_true e, adt_exprsAllCols_true rest]

private theorem adt_exprListsAllCols_true : ∀ xss : List (List Expr), exprListsAllCols none (fun _ _ _ => true) 0 xss = true
  | [] => rfl
  | xs :: rest => by simp [exprListsAllCols, adt_exprsAllCols_true xs, adt_exprListsAllCols_true rest]

private theorem adt_namedExprsAllCols_true : ∀ xs : List (String × Expr), namedExprsAllCols none (fun _ _ _ => true) 0 xs = true
  | [] => rfl
  | (_, e) :: rest => by simp [namedExprsAllCols, adt_exprAllCols_true e, adt_namedExprsAllCols_true rest]

private theorem adt_keyFiltersAllCols_true : ∀ kf : List (Nat × Expr), keyFiltersAllCols none (fun _ _ _ => true) 0 kf = true
  | [] => rfl
  | (_, e) :: rest => by simp [keyFiltersAllCols, adt_exprAllCols_true e, adt_keyFiltersAllCols_true rest]

private theorem adt_itemsAllCols_true : ∀ its : List (Expr × String), itemsAllCols none (fun _ _ _ => true) 0 its = true
  | [] => rfl
  | (e, _) :: rest => by simp [itemsAllCols, adt_exprAllCols_true e, adt_itemsAllCols_true rest]

private theorem adt_itemAllCols_true : ∀ i : Item, i.allCols none (fun _ _ _ => true) 0 = true
  | .table _ | .windowAgg .. => rfl
  | .derived s => by simp [Item.allCols, adt_selectAllCols_true s]
  | .lateral s => by simp [Item.allCols, nextDepth, adt_selectAllCols_true s]
  | .unnest e => by simp [Item.allCols, nextDepth, adt_exprAllCols_true e]
  | .reach _ _ _ _ _ sk | .minDepthReach _ _ _ _ _ sk => by simp [Item.allCols, nextDepth, adt_exprsAllCols_true sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp [Item.allCols, nextDepth, adt_exprsAllCols_true sk, adt_namedExprsAllCols_true sc,
      adt_exprListsAllCols_true prior, adt_keyFiltersAllCols_true kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp [Item.allCols, adt_selectAllCols_true seed, adt_keyFiltersAllCols_true kf]

private theorem adt_itemListAllCols_true : ∀ is : List Item, itemListAllCols none (fun _ _ _ => true) 0 is = true
  | [] => rfl
  | i :: rest => by simp [itemListAllCols, adt_itemAllCols_true i, adt_itemListAllCols_true rest]

private theorem adt_fromsAllCols_true : ∀ fs : List From, fromsAllCols none (fun _ _ _ => true) 0 fs = true
  | [] => rfl
  | .item i :: rest => by simp [fromsAllCols, adt_itemAllCols_true i, adt_fromsAllCols_true rest]
  | .leftJoin is on :: rest => by
    simp [fromsAllCols, nextDepth, adt_itemListAllCols_true is, adt_exprAllCols_true on, adt_fromsAllCols_true rest]

private theorem adt_optExprsAllCols_true : ∀ opt : Option (List Expr), optExprsAllCols none (fun _ _ _ => true) 0 opt = true
  | none => rfl
  | some ks => adt_exprsAllCols_true ks

private theorem adt_selectAllCols_true : ∀ s : Select, s.allCols none (fun _ _ _ => true) 0 = true
  | .mk _ its fs flt grp _ _ _ => by
    simp [Select.allCols, nextDepth, adt_itemsAllCols_true its, adt_fromsAllCols_true fs,
      adt_exprsAllCols_true flt, adt_optExprsAllCols_true grp]
  | .unionAll _ a b => by simp [Select.allCols, adt_selectAllCols_true a, adt_selectAllCols_true b]
end

private theorem adt_evalSelect_shiftUp (db : Tables α) (S : Stack α) (cur : Level α)
    (q : Select) :
    evalSelect db (S ++ [cur]) (q.mapCols none (adtShiftUp S.length) 0) = evalSelect db S q := by
  let R : Nat → Stack α → Stack α → Prop := fun _ S1 S2 =>
    ∃ ext, S1 = S ++ ext ∧ S2 = S ++ [cur] ++ ext
  have hs : MapColsSpec db none (fun _ _ _ => true) (adtShiftUp S.length) R :=
    { push := fun _ _ _ lv ⟨ext, h1, h2⟩ _ =>
        ⟨ext ++ [lv], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩
      onStop := fun _ _ _ _ hst => by simp at hst
      onCol := fun _ _ _ _ _ l p c ⟨ext, h1, h2⟩ _ _ => by
        subst h1; subst h2
        exact adt_lookupCol_shiftUp S cur ext l p c }
  exact evalSelect_mapCols hs ⟨[], by simp, by simp⟩ q (adt_selectAllCols_true q)

private theorem adt_findExprIdx_some {e : Expr} :
    ∀ {ks : List Expr} {start idx : Nat},
      adtFindExprIdx e ks start = some idx →
      start ≤ idx ∧ ks[idx - start]? = some e
  | [], _, _, h => by simp [adtFindExprIdx] at h
  | x :: rest, start, idx, h => by
    simp only [adtFindExprIdx] at h
    split at h
    · rename_i heq
      simp only [Option.some.injEq] at h
      subst h
      have hxe : x = e := adtExprEq_eq x e heq
      exact ⟨Nat.le_refl _, by simp [hxe]⟩
    · obtain ⟨hle, hget⟩ := adt_findExprIdx_some h
      refine ⟨by omega, ?_⟩
      have hsub : idx - start = (idx - (start + 1)) + 1 := by omega
      rw [hsub]
      exact hget

private theorem adt_lookupCell_tkRow (db : Tables α) (T : Stack α) (grp : List (Level α))
    (ks : List Expr) (hnoAgg : ∀ k ∈ ks, adtNoAgg k = true)
    (hnd : ((List.range ks.length).map fun i => "_tk" ++ toString i).Nodup)
    {i : Nat} (hi : i < ks.length) :
    lookupCell (evalItems db T grp (ks.zipIdx.map fun p => (p.1, "_tk" ++ toString p.2)))
      ("_tk" ++ toString i) = evalExpr db T [] (ks[i]'hi) := by
  have hnd_out : ((evalItems db T grp (ks.zipIdx.map fun p => (p.1, "_tk" ++ toString p.2))).map Prod.fst).Nodup := by
    rw [evalItems_map_fst, List.map_map]
    have hmap : ((ks.zipIdx.map fun p => "_tk" ++ toString p.2)) =
        ((List.range ks.length).map fun j => "_tk" ++ toString j) := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp [List.getElem_zipIdx]
    exact hmap ▸ hnd
  have hmem : ("_tk" ++ toString i, evalExpr db T [] (ks[i]'hi)) ∈
      evalItems db T grp (ks.zipIdx.map fun p => (p.1, "_tk" ++ toString p.2)) := by
    rw [evalItems_eq, List.map_map]
    refine List.mem_map.mpr ⟨(ks[i]'hi, i), ?_, ?_⟩
    · have hget : (ks.zipIdx)[i]'(by simp [hi]) = (ks[i]'hi, i) := by simp [List.getElem_zipIdx]
      rw [← hget]
      exact List.getElem_mem _
    · simp only [Function.comp, adt_evalExpr_noAgg db T grp (ks[i]'hi) (hnoAgg _ (List.getElem_mem hi))]
  exact lookupCell_nodup_mem hnd_out hmem

private theorem adt_topKRow_eq_evalKeys (db : Tables α) (S : Stack α) (cur : Level α)
    (ks : List Expr) (row : OutRow α) (T : Stack α) (grp : List (Level α))
    (hnoAgg : ∀ k ∈ ks, adtNoAgg k = true)
    (hle : ∀ k ∈ ks, k.allCols none (adtLeLvlPred S.length) 0 = true)
    (hnd : ((List.range ks.length).map fun i => "_tk" ++ toString i).Nodup)
    (hrow : row = evalItems db T grp (ks.zipIdx.map fun p => (p.1, "_tk" ++ toString p.2))) :
    holdsAll db (S ++ [cur, [lookupCell row]])
      (ks.zipIdx.map fun p => adtIsNotDistinctFrom (.col (S.length + 1) 0 ("_tk" ++ toString p.2)) p.1) =
    decide (evalKeys db T ks = evalKeys db (S ++ [cur]) ks) := by
  have haux : ∀ (ks' : List Expr) (start : Nat),
      (∀ k ∈ ks', adtNoAgg k = true) →
      (∀ k ∈ ks', k.allCols none (adtLeLvlPred S.length) 0 = true) →
      (∀ (j : Nat) (hj : j < ks'.length),
        lookupCell row ("_tk" ++ toString (start + j)) = evalExpr db T [] (ks'[j]'hj)) →
      holdsAll db (S ++ [cur, [lookupCell row]])
        ((ks'.zipIdx start).map fun p =>
          adtIsNotDistinctFrom (.col (S.length + 1) 0 ("_tk" ++ toString p.2)) p.1) =
      decide (evalKeys db T ks' = evalKeys db (S ++ [cur]) ks') := by
    intro ks'
    induction ks' with
    | nil => intro _ _ _ _; simp [holdsAll, evalKeys]
    | cons k rest ih =>
      intro start hna hle' hlk
      simp only [List.zipIdx_cons, List.map_cons, holdsAll, evalKeys, List.cons.injEq]
      rw [adt_isTrue_isNotDistinctFrom]
      have h1 : evalExpr db (S ++ [cur, [lookupCell row]]) [] (.col (S.length + 1) 0 ("_tk" ++ toString start)) =
          lookupCell row ("_tk" ++ toString start) := by
        simp only [evalExpr, lookupCol]
        rw [List.getElem?_append_right (by omega)]
        have : S.length + 1 - S.length = 1 := by omega
        rw [this]; rfl
      have h2 : evalExpr db (S ++ [cur, [lookupCell row]]) [] k = evalExpr db (S ++ [cur]) [] k :=
        adt_evalExpr_append_row_le db S cur (lookupCell row) k (hle' k (List.mem_cons_self ..))
      have h3 : lookupCell row ("_tk" ++ toString start) = evalExpr db T [] k := by
        simpa using hlk 0 (by simp)
      rw [h1, h2, h3]
      have ih' := ih (start + 1)
        (fun x hx => hna x (List.mem_cons_of_mem _ hx))
        (fun x hx => hle' x (List.mem_cons_of_mem _ hx))
        (fun j hj => by
          have := hlk (j + 1) (by simp; omega)
          have hidx : start + (j + 1) = (start + 1) + j := by omega
          simpa [hidx] using this)
      rw [ih']
      by_cases ha : evalExpr db T [] k = evalExpr db (S ++ [cur]) [] k <;>
        by_cases hb : evalKeys db T rest = evalKeys db (S ++ [cur]) rest <;>
        simp [ha, hb]
  exact haux ks 0 hnoAgg hle fun j hj => by
    subst hrow
    simpa using adt_lookupCell_tkRow db T grp ks hnoAgg hnd hj

private theorem adt_rowCmp_topK_eq (db : Tables α) (S : Stack α)
    (items : List (Expr × String)) (ks : List Expr)
    (hnoAgg : ∀ k ∈ ks, adtNoAgg k = true) :
    ∀ {ord topKOrd : List (Nat × SortDir × NullsOrder)},
      adtMapOrdToKeys items ks ord = some topKOrd →
      ∀ (p₁ p₂ : Level α × List (Level α)),
        rowCmp ord (evalItems db (S ++ [p₁.1]) p₁.2 items) (evalItems db (S ++ [p₂.1]) p₂.2 items) =
        cmpKeys (topKOrd.map fun k => (k.2.1, k.2.2))
          (topKOrd.map fun k => (evalKeys db (S ++ [p₁.1]) ks)[k.1]?.join)
          (topKOrd.map fun k => (evalKeys db (S ++ [p₂.1]) ks)[k.1]?.join)
  | [], _, h, _, _ => by
    simp only [adtMapOrdToKeys, Option.some.injEq] at h
    subst h; rfl
  | (ordIdx, dir, nulls) :: rest, topKOrd, h, p₁, p₂ => by
    simp only [adtMapOrdToKeys] at h
    cases hitem : items[ordIdx]? with
    | none => simp [hitem] at h
    | some it =>
      obtain ⟨e, nm⟩ := it
      rw [hitem] at h
      dsimp only at h
      cases hidx : adtFindExprIdx e ks 0 with
      | none => simp [hidx] at h
      | some keyIdx =>
        rw [hidx] at h
        cases hrest : adtMapOrdToKeys items ks rest with
        | none => simp [hrest] at h
        | some mapped =>
          rw [hrest] at h
          simp only [Option.some.injEq] at h
          subst h
          have hkget : ks[keyIdx]? = some e := by
            have := (adt_findExprIdx_some hidx).2
            simpa using this
          have hkmem : e ∈ ks := List.mem_of_getElem? hkget
          have hna : adtNoAgg e = true := hnoAgg e hkmem
          have hgetCell : ∀ p : Level α × List (Level α),
              ((evalItems db (S ++ [p.1]) p.2 items)[ordIdx]?.bind Prod.snd) =
              ((evalKeys db (S ++ [p.1]) ks)[keyIdx]?.join) := by
            intro p
            rw [evalItems_eq, List.getElem?_map, hitem, evalKeys_map, List.getElem?_map, hkget]
            simp [adt_evalExpr_noAgg db (S ++ [p.1]) p.2 e hna]
          simp only [rowCmp, List.map_cons, cmpKeys, hgetCell p₁, hgetCell p₂]
          have ih := adt_rowCmp_topK_eq db S items ks hnoAgg hrest p₁ p₂
          simp only [rowCmp] at ih
          cases cmpKey dir nulls ((evalKeys db (S ++ [p₁.1]) ks)[keyIdx]?.join)
              ((evalKeys db (S ++ [p₂.1]) ks)[keyIdx]?.join) <;> simp [ih]

private theorem adt_rowCmp_topKItems_eq (db : Tables α) (S : Stack α)
    (ks : List Expr) (hnoAgg : ∀ k ∈ ks, adtNoAgg k = true)
    (topKOrd : List (Nat × SortDir × NullsOrder))
    (p₁ p₂ : Level α × List (Level α)) :
    let topKItems := ks.zipIdx.map fun (k, i) => (k, "_tk" ++ toString i)
    rowCmp topKOrd (evalItems db (S ++ [p₁.1]) p₁.2 topKItems)
      (evalItems db (S ++ [p₂.1]) p₂.2 topKItems) =
    cmpKeys (topKOrd.map fun k => (k.2.1, k.2.2))
      (topKOrd.map fun k => (evalKeys db (S ++ [p₁.1]) ks)[k.1]?.join)
      (topKOrd.map fun k => (evalKeys db (S ++ [p₂.1]) ks)[k.1]?.join) := by
  intro topKItems
  have hcell : ∀ (p : Level α × List (Level α)) (idx : Nat),
      ((evalItems db (S ++ [p.1]) p.2 topKItems)[idx]?.bind Prod.snd) =
      ((evalKeys db (S ++ [p.1]) ks)[idx]?.join) := by
    intro p idx
    rw [evalItems_eq, evalKeys_map]
    by_cases hlt : idx < ks.length
    · have hget1 : topKItems[idx]? = some (ks[idx], "_tk" ++ toString idx) := by
        simp [topKItems, hlt]
      have hget2 : ks[idx]? = some ks[idx] := List.getElem?_eq_getElem hlt
      rw [List.getElem?_map, hget1, List.getElem?_map, hget2]
      simp [adt_evalExpr_noAgg db (S ++ [p.1]) p.2 ks[idx] (hnoAgg ks[idx] (List.getElem_mem hlt))]
    · have hge : ks.length ≤ idx := Nat.le_of_not_lt hlt
      have hlen : topKItems.length = ks.length := by simp [topKItems]
      rw [List.getElem?_map, List.getElem?_eq_none (by omega),
        List.getElem?_map, List.getElem?_eq_none hge]
      rfl
  simp only [rowCmp, hcell]

theorem adtGroupByTopKeySelect_sound (hl : Scalar.OrderLaws α) (db : Tables α) (S : Stack α)
    (q : Select) :
    evalSelect db S (adtGroupByTopKeySelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | true => rfl
    | false =>
      cases grp with
      | none => rfl
      | some ks =>
        cases off with
        | succ _ => rfl
        | zero =>
          cases lim with
          | none => rfl
          | some n =>
            simp only [adtGroupByTopKeySelect]
            by_cases hEmp : (ks.isEmpty || ord.isEmpty) = true
            · simp [hEmp]
            · simp only [hEmp, ↓reduceIte]
              have hks_ne : ks ≠ [] := by
                simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hEmp
                exact hEmp.1
              by_cases hallKs : ks.all (fun k => adtNoAgg k && k.allCols none (adtLeLvlPred S.length) 0) = true
              · simp only [hallKs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                by_cases hndTk : ((List.range ks.length).map fun i => "_tk" ++ toString i).Nodup
                · simp only [decide_eq_true hndTk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases hmap : adtMapOrdToKeys items ks ord with
                  | none => rfl
                  | some topKOrd =>
                    simp only []
                    have hnoAgg : ∀ k ∈ ks, adtNoAgg k = true := fun k hk =>
                      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hallKs k hk)).1
                    have hle : ∀ k ∈ ks, k.allCols none (adtLeLvlPred S.length) 0 = true := fun k hk =>
                      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hallKs k hk)).2
                    cases hks : ks with
                    | nil => exact absurd hks hks_ne
                    | cons k0 krest =>
                      have hnoAgg' : ∀ k ∈ k0 :: krest, adtNoAgg k = true := hks ▸ hnoAgg
                      have hle' : ∀ k ∈ k0 :: krest, k.allCols none (adtLeLvlPred S.length) 0 = true := hks ▸ hle
                      have hndTk' : ((List.range (k0 :: krest).length).map fun i => "_tk" ++ toString i).Nodup :=
                        hks ▸ hndTk
                      let pred := adtTopKeyExistsPred S.length froms filter (k0 :: krest) topKOrd n
                      let keyFn : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) (k0 :: krest)
                      let keyCmp : List (Option α) → List (Option α) → Ordering := fun a b =>
                        cmpKeys (topKOrd.map fun k => (k.2.1, k.2.2))
                          (topKOrd.map fun k => a[k.1]?.join)
                          (topKOrd.map fun k => b[k.1]?.join)
                      have hkeyCmp : TotalPreorder keyCmp :=
                        { swap := fun _ _ => cmpKeys_swap hl _ _ _
                          trans := fun _ _ _ => cmpKeys_trans hl _ _ _ _ (by simp) (by simp) (by simp) }
                      let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
                      let topKItems := (k0 :: krest).zipIdx.map fun (k, i) => (k, "_tk" ++ toString i)
                      let topKSub : Select := .mk false topKItems froms filter (some (k0 :: krest)) topKOrd 0 (some n)
                      have htopK_eval : evalSelect db S topKSub =
                          (sortBy (fun a b => rowCmp topKOrd a b == .lt)
                            ((groupBy keyFn kept).map fun g =>
                              evalItems db (S ++ [g.headD []]) g topKItems)).take n := by
                        unfold evalSelect
                        simp only [topKSub, Bool.false_eq_true, ↓reduceIte, orderRows_eq_sortBy,
                          window, List.drop_zero, List.map_map]
                        rfl
                      have htopK_keys :
                          (evalSelect db S topKSub).map (fun r =>
                            (List.range (k0 :: krest).length).map fun i => lookupCell r ("_tk" ++ toString i)) =
                          (sortBy (fun a b => keyCmp a b == .lt) (dedupFirst (kept.map keyFn))).take n := by
                        rw [htopK_eval, List.map_take]
                        rw [adt_sortBy_map_congr
                          (f := fun g => evalItems db (S ++ [g.headD []]) g topKItems)
                          (lt₁ := fun g₁ g₂ => keyCmp (keyFn (g₁.headD [])) (keyFn (g₂.headD [])) == .lt)
                          (P := fun _ => True) (fun _ _ => trivial)
                          (fun g₁ g₂ _ _ => by
                            dsimp only [keyCmp, keyFn]
                            rw [adt_rowCmp_topKItems_eq db S (k0 :: krest) hnoAgg' topKOrd
                              (g₁.headD [], g₁) (g₂.headD [], g₂)])]
                        rw [List.map_map]
                        rw [← adt_groupBy_map_key_eq_dedupFirst keyFn [] kept]
                        rw [adt_sortBy_map_congr
                          (f := fun (g : List (Level α)) => keyFn (g.headD []))
                          (lt₁ := fun (g₁ g₂ : List (Level α)) => keyCmp (keyFn (g₁.headD [])) (keyFn (g₂.headD [])) == .lt)
                          (P := fun _ => True) (fun _ _ => trivial) (fun _ _ _ _ => rfl)]
                        congr 1
                        apply List.map_congr_left
                        intro g _
                        simp only [Function.comp]
                        have hlen_k : (keyFn (g.headD [])).length = (k0 :: krest).length := by
                          simp [keyFn, evalKeys_map]
                        apply List.ext_getElem
                        · rw [List.length_map, List.length_range, hlen_k]
                        · intro i hi1 hi2
                          simp only [List.getElem_map, List.getElem_range]
                          have hi_k : i < (k0 :: krest).length := by simpa using hi1
                          have hlk := adt_lookupCell_tkRow db (S ++ [g.headD []]) g (k0 :: krest) hnoAgg' hndTk' hi_k
                          rw [hlk]
                          simp only [keyFn, evalKeys_map, List.getElem_map]
                      have hpred_eq : ∀ cur : Level α,
                          isTrue (evalExpr db (S ++ [cur]) [] pred) =
                            decide (keyFn cur ∈
                              (sortBy (fun a b => keyCmp a b == .lt) (dedupFirst (kept.map keyFn))).take n) := by
                        intro cur
                        simp only [pred, adtTopKeyExistsPred, evalExpr, isTrue_ofBool]
                        unfold evalSelect
                        simp only [Bool.false_eq_true, ↓reduceIte, orderRows_nil, window, List.drop_zero,
                          evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
                          List.nil_append, adt_evalSelect_shiftUp]
                        have hisEmpty : ∀ {β γ : Type} (l : List β) (f : β → γ),
                            (l.map f).isEmpty = l.isEmpty := by intro _ _ l _; cases l <;> rfl
                        rw [hisEmpty, hisEmpty, List.filter_map, hisEmpty, List.filter_map, hisEmpty]
                        have hsub_rows : ∀ r ∈ evalSelect db S topKSub,
                            ∃ g ∈ groupBy keyFn kept, r = evalItems db (S ++ [g.headD []]) g topKItems := by
                          intro r hr
                          rw [htopK_eval] at hr
                          have hr' := List.mem_of_mem_take hr
                          rw [mem_sortBy] at hr'
                          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr'
                          exact ⟨g, hg, rfl⟩
                        have hfilt : ((evalSelect db S topKSub).filter fun r =>
                            holdsAll db (S ++ [cur] ++ [[lookupCell r]])
                              ((k0 :: krest).zipIdx.map fun p =>
                                adtIsNotDistinctFrom (.col (S.length + 1) 0 ("_tk" ++ toString p.2)) p.1)) =
                            ((evalSelect db S topKSub).filter fun r =>
                              decide (((List.range (k0 :: krest).length).map fun i =>
                                lookupCell r ("_tk" ++ toString i)) = keyFn cur)) := by
                          apply List.filter_congr
                          intro r hr
                          obtain ⟨g, _, rfl⟩ := hsub_rows r hr
                          have h1 := adt_topKRow_eq_evalKeys db S cur (k0 :: krest)
                            (evalItems db (S ++ [g.headD []]) g topKItems) (S ++ [g.headD []]) g
                            hnoAgg' hle' hndTk' rfl
                          have h2 : ((List.range (k0 :: krest).length).map fun i =>
                              lookupCell (evalItems db (S ++ [g.headD []]) g topKItems) ("_tk" ++ toString i)) =
                              evalKeys db (S ++ [g.headD []]) (k0 :: krest) := by
                            apply List.ext_getElem
                            · simp [evalKeys_map]
                            · intro i hi1 hi2
                              simp only [List.getElem_map, List.getElem_range]
                              have hi_k : i < (k0 :: krest).length := by simpa using hi1
                              have hlk := adt_lookupCell_tkRow db (S ++ [g.headD []]) g (k0 :: krest) hnoAgg' hndTk' hi_k
                              rw [hlk]
                              simp only [evalKeys_map, List.getElem_map]
                          simpa only [List.append_assoc, List.cons_append, List.nil_append,
                            h2, keyFn] using h1
                        have hcomp : (fun r => holdsAll db (S ++ [cur] ++ [[lookupCell r]])
                            ((k0 :: krest).zipIdx.map fun p =>
                              adtIsNotDistinctFrom (.col (S.length + 1) 0 ("_tk" ++ toString p.2)) p.1)) =
                            (((fun lv => holdsAll db (S ++ [cur] ++ [lv])
                              ((k0 :: krest).zipIdx.map fun p =>
                                adtIsNotDistinctFrom (.col (S.length + 1) 0 ("_tk" ++ toString p.2)) p.1)) ∘
                              fun row => [row]) ∘ lookupCell) := rfl
                        change (!(((evalSelect db S topKSub).filter
                            (((fun lv => holdsAll db (S ++ [cur] ++ [lv])
                              ((k0 :: krest).zipIdx.map fun p =>
                                adtIsNotDistinctFrom (.col (S.length + 1) 0 ("_tk" ++ toString p.2)) p.1)) ∘
                              fun row => [row]) ∘ lookupCell)).isEmpty)) = _
                        rw [← hcomp, hfilt, ← htopK_keys]
                        cases hf : ((evalSelect db S topKSub).filter fun r =>
                            decide (((List.range (k0 :: krest).length).map fun i =>
                              lookupCell r ("_tk" ++ toString i)) = keyFn cur)) with
                        | nil =>
                          simp only [List.isEmpty_nil, Bool.not_true]
                          symm
                          apply decide_eq_false
                          intro hmem
                          obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
                          have hrf : r ∈ ((evalSelect db S topKSub).filter fun r =>
                              decide (((List.range (k0 :: krest).length).map fun i =>
                                lookupCell r ("_tk" ++ toString i)) = keyFn cur)) :=
                            List.mem_filter.mpr ⟨hr, decide_eq_true heq⟩
                          rw [hf] at hrf; cases hrf
                        | cons r rs =>
                          simp only [List.isEmpty_cons, Bool.not_false]
                          symm
                          apply decide_eq_true
                          have hrf : r ∈ ((evalSelect db S topKSub).filter fun r =>
                              decide (((List.range (k0 :: krest).length).map fun i =>
                                lookupCell r ("_tk" ++ toString i)) = keyFn cur)) := by
                            rw [hf]; exact List.mem_cons_self ..
                          obtain ⟨hr, heq⟩ := List.mem_filter.mp hrf
                          exact List.mem_map.mpr ⟨r, hr, of_decide_eq_true heq⟩
                      unfold evalSelect
                      simp only [Bool.false_eq_true, ↓reduceIte, orderRows_eq_sortBy, window,
                        List.drop_zero, List.map_map]
                      have hkept' :
                          ((evalFroms db S froms [[]]).filter fun lv =>
                              holdsAll db (S ++ [lv]) (filter ++ [pred])) =
                          topKeyFilter keyFn keyCmp n kept := by
                        unfold topKeyFilter
                        rw [List.filter_filter]
                        apply List.filter_congr
                        intro lv _
                        rw [holdsAll_append, holdsAll_single, hpred_eq, Bool.and_comm]
                        congr 1
                        simp [decide_eq_decide]
                      change (sortBy (fun x y => rowCmp ord x y == .lt)
                          ((groupBy keyFn ((evalFroms db S froms [[]]).filter fun lv =>
                              holdsAll db (S ++ [lv]) (filter ++ [pred]))).map
                            fun g => evalItems db (S ++ [g.headD []]) g items)).take n =
                        (sortBy (fun x y => rowCmp ord x y == .lt)
                          ((groupBy keyFn kept).map
                            fun g => evalItems db (S ++ [g.headD []]) g items)).take n
                      rw [hkept']
                      exact topKeyFilter_groupBy_sortBy_take hkeyCmp keyFn []
                        (fun g => evalItems db (S ++ [g.headD []]) g items) (rowCmp ord)
                        (fun g₁ g₂ _ _ => by
                          exact adt_rowCmp_topK_eq db S items (k0 :: krest) hnoAgg' (hks ▸ hmap)
                            (g₁.headD [], g₁) (g₂.headD [], g₂))
                        n kept
                · simp [hndTk]
              · simp [hallKs]

/-- **`groupByTopKey_sound`**: exact `evalQuery db` preservation for `agg.groupby-top-key`
(`GroupByTopKey`) under `Scalar.OrderLaws`. -/
theorem groupByTopKey_sound (hl : Scalar.OrderLaws α) (db : Tables α) (q : Query) :
    evalQuery db (groupByTopKey q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (adtGroupByTopKeySelect_sound hl db) [] q

end GroupByTopKeySelectSound
end TopKeySoundness

/-! ## Part 3: Limited Distinct (`agg.limited-distinct`) -/

/-- Early-terminating distinct helper with an accumulator of already-seen tuples. -/
def takeDistinctAux {β : Type} [DecidableEq β] (seen : List β) : Nat → List β → List β
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs =>
    if x ∈ seen then takeDistinctAux seen (n + 1) xs
    else x :: takeDistinctAux (x :: seen) n xs

/-- Early-terminating distinct (`PhysicalLimitedDistinct`): stops scanning input as soon
as `n` distinct tuples have been collected. -/
def takeDistinct {β : Type} [DecidableEq β] (n : Nat) (xs : List β) : List β :=
  takeDistinctAux [] n xs

private theorem adt_takeDistinctAux_eq_take_dedupFirstAux {β : Type} [DecidableEq β] :
    ∀ (seen : List β) (n : Nat) (xs : List β),
      takeDistinctAux seen n xs = (dedupFirstAux seen xs).take n
  | _, 0, _ => by simp [takeDistinctAux]
  | _, _ + 1, [] => by simp [takeDistinctAux, dedupFirstAux]
  | seen, n + 1, x :: xs => by
    simp only [takeDistinctAux, dedupFirstAux]
    split
    · exact adt_takeDistinctAux_eq_take_dedupFirstAux seen (n + 1) xs
    · simp only [List.take_succ_cons]
      exact congrArg (x :: ·) (adt_takeDistinctAux_eq_take_dedupFirstAux (x :: seen) n xs)

/-- **`evalLimitedDistinct_eq_take_dedup`**: stopping as soon as `n` distinct tuples are
collected equals deduplicating the full input and taking `n`. -/
theorem evalLimitedDistinct_eq_take_dedup {β : Type} [DecidableEq β] (n : Nat) (xs : List β) :
    takeDistinct n xs = (dedupFirst xs).take n :=
  adt_takeDistinctAux_eq_take_dedupFirstAux [] n xs

theorem takeDistinct_nodup {β : Type} [DecidableEq β] (n : Nat) (xs : List β) :
    (takeDistinct n xs).Nodup := by
  rw [evalLimitedDistinct_eq_take_dedup]
  exact (adt_dedupFirst_nodup xs).take

theorem takeDistinct_length {β : Type} [DecidableEq β] (n : Nat) (xs : List β) :
    (takeDistinct n xs).length = ((uniqueBy id xs).take n).length := by
  rw [evalLimitedDistinct_eq_take_dedup, List.length_take, List.length_take,
    (adt_dedupFirst_perm_uniqueBy xs).length_eq]

theorem takeDistinct_subset {β : Type} [DecidableEq β] {n : Nat} {xs : List β} {x : β}
    (hx : x ∈ takeDistinct n xs) : x ∈ xs := by
  rw [evalLimitedDistinct_eq_take_dedup] at hx
  exact adt_mem_dedupFirst.mp (List.mem_of_mem_take hx)

/-- Physical plan annotation for DuckDB's `PhysicalLimitedDistinct`. -/
inductive LimitedDistinctMode where
  | none
  | distinctLimit (n : Nat)
  | groupByLimit (n : Nat)
  deriving Repr, DecidableEq

/-- Classify whether a `Select` is eligible for `PhysicalLimitedDistinct`:
- `SELECT DISTINCT items FROM ... WHERE ... LIMIT n` (`GROUP BY = none`, `ORDER BY = []`, `OFFSET = 0`)
- `SELECT g FROM ... WHERE ... GROUP BY g LIMIT n` (aggregate-free items whose expressions
  coincide with the `GROUP BY` keys, `ORDER BY = []`, `OFFSET = 0`). -/
def classifyLimitedDistinct : Select → LimitedDistinctMode
  | .mk true _ _ _ none [] 0 (some n) => .distinctLimit n
  | .mk false items _ _ (some ks) [] 0 (some n) =>
    if !ks.isEmpty &&
        items.all (fun p => adtNoAgg p.1 && ks.any (adtExprEq p.1)) &&
        ks.all (fun k => items.any fun p => adtExprEq p.1 k) then
      .groupByLimit n
    else .none
  | _ => .none

/-- Physical evaluator using `takeDistinct` whenever `classifyLimitedDistinct` applies. -/
def evalLimitedDistinctSelect {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (q : Select) : List (OutRow α) :=
  match q, classifyLimitedDistinct q with
  | .mk _ items froms filter _ [] 0 (some n), .distinctLimit _
  | .mk _ items froms filter _ [] 0 (some n), .groupByLimit _ =>
    let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
    takeDistinct n (kept.map fun lv => evalItems db (S ++ [lv]) [lv] items)
  | _, _ => evalSelect db S q

/-- Local `agg.limited-distinct` rewrite: eliminates redundant `DISTINCT` or `GROUP BY`
under `LIMIT 0` (`OFFSET 0`). -/
def adtLimitedDistinctSelect (_lvl : Nat) : Select → Select
  | .mk true items froms filter none ord 0 (some 0) =>
    .mk false items froms filter none ord 0 (some 0)
  | .mk false items froms filter (some _) ord 0 (some 0) =>
    .mk false items froms filter none ord 0 (some 0)
  | q => q

/-- Full `agg.limited-distinct` pass over a SQL query. -/
def limitedDistinct (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) adtLimitedDistinctSelect 0

theorem limitedDistinct_outputNames (q : Query) :
    (limitedDistinct q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => by
    cases s with
    | unionAll _ _ _ => rfl
    | mk d items froms filter grp ord off lim =>
      cases d <;> cases grp <;> cases off <;> cases lim <;> try rfl
      all_goals rename_i n; cases n <;> rfl) 0 q

section LimitedDistinctSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem adt_evalItems_eq_iff_evalKeys (db : Tables α) (S : Stack α)
    (items : List (Expr × String)) (ks : List Expr)
    (hsub : items.all (fun p => adtNoAgg p.1 && ks.any (adtExprEq p.1)) = true)
    (hcov : ks.all (fun k => items.any fun p => adtExprEq p.1 k) = true)
    (lv₁ lv₂ : Level α) :
    evalItems db (S ++ [lv₁]) [lv₁] items = evalItems db (S ++ [lv₂]) [lv₂] items ↔
      evalKeys db (S ++ [lv₁]) ks = evalKeys db (S ++ [lv₂]) ks := by
  constructor
  · intro heq
    rw [evalKeys_map, evalKeys_map]
    apply List.map_congr_left
    intro k hk
    have hany := List.all_eq_true.mp hcov k hk
    obtain ⟨⟨e, nm⟩, hmem, hek⟩ := List.any_eq_true.mp hany
    have heq_ek : e = k := adtExprEq_eq e k hek
    subst heq_ek
    have hna : adtNoAgg e = true :=
      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsub (e, nm) hmem)).1
    have hpair : ∀ {its : List (Expr × String)}, (e, nm) ∈ its →
        evalItems db (S ++ [lv₁]) [lv₁] its = evalItems db (S ++ [lv₂]) [lv₂] its →
        evalExpr db (S ++ [lv₁]) [lv₁] e = evalExpr db (S ++ [lv₂]) [lv₂] e := by
      intro its
      induction its with
      | nil => intro h; cases h
      | cons hd tl ih =>
        intro hmem' heq'
        simp only [evalItems, List.cons.injEq, Prod.mk.injEq] at heq'
        rcases List.mem_cons.mp hmem' with rfl | htl
        · exact heq'.1.2
        · exact ih htl heq'.2
    have h1 := hpair hmem heq
    rw [adt_evalExpr_noAgg db (S ++ [lv₁]) [lv₁] e hna,
      adt_evalExpr_noAgg db (S ++ [lv₂]) [lv₂] e hna] at h1
    exact h1
  · intro heq
    rw [evalItems_eq, evalItems_eq]
    apply List.map_congr_left
    intro p hp
    have hcond := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsub p hp)
    have hna : adtNoAgg p.1 = true := hcond.1
    obtain ⟨k', hk', hpeq⟩ := List.any_eq_true.mp hcond.2
    have hkmem : p.1 ∈ ks := adtExprEq_eq p.1 k' hpeq ▸ hk'
    congr 1
    rw [adt_evalExpr_noAgg db (S ++ [lv₁]) [lv₁] p.1 hna,
      adt_evalExpr_noAgg db (S ++ [lv₂]) [lv₂] p.1 hna]
    exact adt_evalExpr_mem_evalKeys db (S ++ [lv₁]) (S ++ [lv₂]) hkmem heq

private theorem adt_groupBy_congr_equiv {β₁ β₂ γ : Type} [DecidableEq β₁] [DecidableEq β₂]
    (f : γ → β₁) (g : γ → β₂) (heq : ∀ x y, f x = f y ↔ g x = g y) :
    ∀ xs : List γ, groupBy f xs = groupBy g xs := by
  suffices ∀ (n : Nat) (xs : List γ), xs.length ≤ n → groupBy f xs = groupBy g xs by
    intro xs; exact this xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro xs hlen; cases xs with | nil => simp [groupBy] | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons x rest =>
      simp only [groupBy]
      have h1 : rest.filter (fun y => decide (f y = f x)) = rest.filter (fun y => decide (g y = g x)) :=
        List.filter_congr fun y _ => by simp [heq y x]
      have h2 : rest.filter (fun y => !decide (f y = f x)) = rest.filter (fun y => !decide (g y = g x)) :=
        List.filter_congr fun y _ => by simp [heq y x]
      rw [h1, h2]
      exact congrArg (_ :: ·) (ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)))

/-- **`evalLimitedDistinctSelect_groupBy_eq`**: for eligible `GROUP BY g LIMIT n` queries,
early-terminating `evalLimitedDistinctSelect` produces the exact same rows as `evalSelect`. -/
theorem evalLimitedDistinctSelect_groupBy_eq (db : Tables α) (S : Stack α) (q : Select) (n : Nat)
    (hcls : classifyLimitedDistinct q = .groupByLimit n) :
    evalLimitedDistinctSelect db S q = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => simp [classifyLimitedDistinct] at hcls
  | mk d items froms filter grp ord off lim =>
    cases d with
    | true =>
      cases grp <;> cases ord <;> cases off <;> cases lim <;> simp [classifyLimitedDistinct] at hcls
    | false =>
      cases grp with
      | none => simp [classifyLimitedDistinct] at hcls
      | some ks =>
        cases ord with
        | cons _ _ => simp [classifyLimitedDistinct] at hcls
        | nil =>
          cases off with
          | succ _ => simp [classifyLimitedDistinct] at hcls
          | zero =>
            cases lim with
            | none => simp [classifyLimitedDistinct] at hcls
            | some m =>
              simp only [classifyLimitedDistinct] at hcls
              split at hcls
              · rename_i hcond
                cases hcls
                simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hcond
                obtain ⟨⟨hne, hsub⟩, hcov⟩ := hcond
                simp only [evalLimitedDistinctSelect, classifyLimitedDistinct,
                  List.isEmpty_eq_false_iff.mpr hne, Bool.not_false, hsub, hcov, Bool.and_self,
                  ↓reduceIte]
                cases hks : ks with
                | nil => exact absurd hks hne
                | cons k0 krest =>
                  unfold evalSelect
                  simp only [Bool.false_eq_true, ↓reduceIte, orderRows_nil, window, List.drop_zero,
                    List.map_map]
                  rw [evalLimitedDistinct_eq_take_dedup]
                  let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
                  let f : Level α → OutRow α := fun lv => evalItems db (S ++ [lv]) [lv] items
                  have hgb_eq : groupBy (fun lv => evalKeys db (S ++ [lv]) (k0 :: krest)) kept =
                      groupBy f kept :=
                    adt_groupBy_congr_equiv _ f
                      (fun a b => (adt_evalItems_eq_iff_evalKeys db S items (k0 :: krest)
                        (hks ▸ hsub) (hks ▸ hcov) a b).symm) kept
                  rw [hgb_eq]
                  have hmap_eq : ((groupBy f kept).map fun g =>
                      evalItems db (S ++ [g.headD []]) g items) =
                      (groupBy f kept).map fun g => f (g.headD []) := by
                    apply List.map_congr_left
                    intro g _
                    dsimp only [f]
                    rw [evalItems_eq, evalItems_eq]
                    apply List.map_congr_left
                    intro p hp
                    have hna : adtNoAgg p.1 = true :=
                      (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hsub p hp)).1
                    congr 1
                    rw [adt_evalExpr_noAgg db (S ++ [g.headD []]) g p.1 hna,
                      adt_evalExpr_noAgg db (S ++ [g.headD []]) [g.headD []] p.1 hna]
                  change (dedupFirst (kept.map f)).take n = _
                  rw [← adt_groupBy_map_key_eq_dedupFirst f [] kept]
                  congr 1
                  exact hmap_eq.symm
              · simp at hcls

/-- **`evalLimitedDistinctSelect_distinct_observable`**: for eligible
`SELECT DISTINCT ... LIMIT n` queries (with no `ORDER BY` and `OFFSET 0`),
early-terminating `evalLimitedDistinctSelect` satisfies the `Observable` contract,
returns duplicate-free rows, and only emits rows from the unwindowed `DISTINCT` result. -/
theorem evalLimitedDistinctSelect_distinct_observable (db : Tables α) (S : Stack α)
    (items : List (Expr × String)) (froms : List From) (filter : List Expr) (n : Nat) :
    let q : Select := .mk true items froms filter none [] 0 (some n)
    let res := evalLimitedDistinctSelect db S q
    Observable [] 0 (some n) res (evalSelect db S q) ∧
      res.Nodup ∧
      ∀ r ∈ res, r ∈ evalSelect db S (.mk true items froms filter none [] 0 none) := by
  intro q res
  have hres : res = takeDistinct n
      (((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map
        fun lv => evalItems db (S ++ [lv]) [lv] items) := by
    simp [res, q, evalLimitedDistinctSelect, classifyLimitedDistinct]
  have horig : evalSelect db S q =
      (uniqueBy id (((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map
        fun lv => evalItems db (S ++ [lv]) [lv] items)).take n := by
    unfold evalSelect
    simp only [q, ↓reduceIte, orderRows_nil, window, List.drop_zero, List.map_map]
    rfl
  have hfull : evalSelect db S (.mk true items froms filter none [] 0 none) =
      uniqueBy id (((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map
        fun lv => evalItems db (S ++ [lv]) [lv] items) := by
    unfold evalSelect
    simp only [↓reduceIte, orderRows_nil, window, List.drop_zero, List.map_map]
    rfl
  refine ⟨⟨?_, fun _ h => by cases h⟩, ?_, ?_⟩
  · have hlen : res.length = (evalSelect db S q).length := by
      rw [hres, horig]; exact takeDistinct_length n _
    suffices ∀ (xs ys : List (OutRow α)), xs.length = ys.length → Forall2 (Ties []) xs ys from
      this _ _ hlen
    intro xs
    induction xs with
    | nil => intro ys h; cases ys with | nil => exact .nil | cons _ _ => simp at h
    | cons x xs' ih =>
      intro ys h
      cases ys with
      | nil => simp at h
      | cons y ys' => exact .cons rfl (ih ys' (by simpa using h))
  · rw [hres]; exact takeDistinct_nodup n _
  · intro r hr
    rw [hres] at hr
    rw [hfull, mem_uniqueBy_id]
    exact takeDistinct_subset hr

theorem adtLimitedDistinctSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (adtLimitedDistinctSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | true =>
      cases grp with
      | some _ => rfl
      | none =>
        cases off with
        | succ _ => rfl
        | zero =>
          cases lim with
          | none => rfl
          | some n =>
            cases n with
            | succ _ => rfl
            | zero => simp [adtLimitedDistinctSelect, evalSelect, window]
    | false =>
      cases grp with
      | none => rfl
      | some _ =>
        cases off with
        | succ _ => rfl
        | zero =>
          cases lim with
          | none => rfl
          | some n =>
            cases n with
            | succ _ => rfl
            | zero => simp [adtLimitedDistinctSelect, evalSelect, window]

/-- **`limitedDistinct_sound`**: unconditional soundness of `agg.limited-distinct`. -/
theorem limitedDistinct_sound (db : Tables α) (q : Query) :
    evalQuery db (limitedDistinct q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (adtLimitedDistinctSelect_sound db) [] q

end LimitedDistinctSoundness

end CypherLean.Sql
