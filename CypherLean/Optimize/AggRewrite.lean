import CypherLean.Sql.Traverse
import CypherLean.Optimize.ExprSimplify

/-!
# Aggregate Rewrite Passes (`agg.distinct-to-groupby`, `agg.filter-extract`, `agg.reuse`, `agg.function-rewrite`)

Four verified, semantics-preserving SQL IR optimization passes for aggregates:

1. **`distinctToGroupBy` / `groupByToDistinct` (`agg.distinct-to-groupby`):**
   - Converts between `SELECT DISTINCT e₁, ..., eₖ FROM ... WHERE ...` (non-empty
     projection, no aggregates, no `GROUP BY`, no `OFFSET`/`LIMIT`) and
     `SELECT e₁, ..., eₖ FROM ... WHERE ... GROUP BY e₁, ..., eₖ`.
   - Because `uniqueBy` keeps the last occurrence whereas `groupBy` orders groups by
     first appearance, both directions are proved sound up to bag/multiset equivalence
     (`List.Perm`) via `distinctToGroupBy_sound` and `groupByToDistinct_sound`, and
     preserve `outputNames`.

2. **`FilteredAgg` / `aggFilterLower` / `aggFilterToCase` (`agg.filter-extract`):**
   - Defines `FilteredAgg` (`agg(arg) FILTER (WHERE pred)`) and `COUNT(*) FILTER (WHERE pred)`
     with exact group-filtering semantics (`evalFilteredAgg`, `evalFilteredCountStar`),
     lowers them into `CASE WHEN pred THEN arg ELSE NULL END` (`aggFilterLower`,
     `aggFilterCountStarLower`), and proves unconditional soundness (`aggFilterLower_sound`,
     `aggFilterCountStarLower_sound`) for all null-ignoring aggregates (`COUNT`,
     `COUNT DISTINCT`, `SUM`, `AVG`, `MIN`, `MAX`, `COLLECT`, `COLLECT DISTINCT`).
   - Also provides `aggFilterToCase : Query → Query`, a bottom-up SQL IR pass that
     canonicalizes filtered-aggregate `CASE` forms inside `.agg` (merging nested
     `CASE WHEN p₁ THEN CASE WHEN p₂ THEN x ELSE NULL END ELSE NULL END`, simplifying
     `CASE WHEN p THEN NULL ELSE NULL END`, and normalizing filtered `COUNT(nonnull)`
     to `COUNT(CASE WHEN p THEN 1 ELSE NULL END)`), with `aggFilterToCase_sound` and
     `aggFilterToCase_outputNames`.

3. **`aggReuseWithinSelect` (`agg.reuse`):**
   - Eliminates duplicate aggregate expressions within a `SELECT` (both duplicate
     aggregate items and repeated aggregate subexpressions across items) by factoring
     unique aggregate and current-level column atoms into an inner grouped derived table
     computing each unique aggregate once, with an outer projection referencing the
     shared aliases.
   - Proves exact row-for-row soundness (`aggReuseWithinSelect_sound`) and
     `aggReuseWithinSelect_outputNames`.

4. **`aggFunctionRewrite` (`agg.function-rewrite`):**
   - Rewrites derived aggregate functions (`AVG(x)`, `var_pop(COLLECT(x))`,
     `stddev_pop(COLLECT(x))`) into simpler shared aggregate states (`SUM(x)`, `COUNT(x)`,
     `SUM(x * x)`) with empty-group NULL guards under an explicit `AggFuncLaws α`
     hypothesis.
   - Proves exact soundness (`aggFunctionRewrite_sound`) and
     `aggFunctionRewrite_outputNames`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared Helpers -/

private def arNodupStr : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && arNodupStr xs

private theorem arNodupStr_nodup : ∀ {xs : List String}, arNodupStr xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [arNodupStr, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, arNodupStr_nodup h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hx
    rw [hc] at h
    cases h.1

private theorem ar_isTrue_andCell {α : Type} [Scalar α] [DecidableEq α] (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell boolCell truthOf
  cases ha : a.bind Scalar.truth with
  | none =>
    cases hb : b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases hb : b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]

/-! ## Pass 1: `agg.distinct-to-groupby` (`distinctToGroupBy` & `groupByToDistinct`) -/

mutual
/-- Returns `true` iff `e` contains no top-level aggregate (`.countStar` or `.agg`),
ignoring nested subqueries `.exists`/`.sub` which do not read the enclosing group. -/
def arExprHasNoAgg : Expr → Bool
  | .col .. | .lit _ | .exists _ | .sub _ => true
  | .countStar | .agg .. => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    arExprHasNoAgg a && arExprHasNoAgg b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => arExprHasNoAgg a
  | .caseWhen arms d => arArmsHasNoAgg arms && arExprHasNoAgg d
  | .fn _ xs | .array xs => arExprsHasNoAgg xs

def arExprsHasNoAgg : List Expr → Bool
  | [] => true
  | e :: es => arExprHasNoAgg e && arExprsHasNoAgg es

def arArmsHasNoAgg : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => arExprHasNoAgg c && arExprHasNoAgg v && arArmsHasNoAgg rest
end

def arItemsHasNoAgg : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => arExprHasNoAgg e && arItemsHasNoAgg rest

/-- **`distinctToGroupBy`** (`agg.distinct-to-groupby`): rewrites
`SELECT DISTINCT e₁, ..., eₖ FROM ... WHERE ...` (with non-empty projection, no aggregates,
no `GROUP BY`, and no `OFFSET`/`LIMIT`) to
`SELECT e₁, ..., eₖ FROM ... WHERE ... GROUP BY e₁, ..., eₖ`. -/
def distinctToGroupBy : Query → Query
  | q@(.mk true items@(_ :: _) froms filter none ord 0 none) =>
    if arItemsHasNoAgg items then
      .mk false items froms filter (some (items.map Prod.fst)) ord 0 none
    else q
  | q => q

/-- **`groupByToDistinct`** (`agg.distinct-to-groupby` inverse): rewrites
`SELECT e₁, ..., eₖ FROM ... WHERE ... GROUP BY e₁, ..., eₖ` (with non-empty projection,
no aggregates, and no `OFFSET`/`LIMIT`) to
`SELECT DISTINCT e₁, ..., eₖ FROM ... WHERE ...`. -/
def groupByToDistinct : Query → Query
  | q@(.mk false items@(_ :: _) froms filter (some ks) ord 0 none) =>
    if arItemsHasNoAgg items && exprsSynEq ks (items.map Prod.fst) then
      .mk true items froms filter none ord 0 none
    else q
  | q => q

theorem distinctToGroupBy_outputNames (q : Query) :
    (distinctToGroupBy q).outputNames = q.outputNames := by
  unfold distinctToGroupBy
  split
  · split <;> rfl
  · rfl

theorem groupByToDistinct_outputNames (q : Query) :
    (groupByToDistinct q).outputNames = q.outputNames := by
  unfold groupByToDistinct
  split
  · split <;> rfl
  · rfl

section DistinctGroupBySound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem ar_evalExpr_noAgg (db : Tables α) (S : Stack α) (g1 g2 : List (Level α)) :
    ∀ e : Expr, arExprHasNoAgg e = true →
      evalExpr db S g1 e = evalExpr db S g2 e
  | .col .., _ | .lit _, _ | .exists _, _ | .sub _, _ => rfl
  | .countStar, h | .agg .., h => by cases h
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [arExprHasNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, ar_evalExpr_noAgg db S g1 g2 a h.1, ar_evalExpr_noAgg db S g1 g2 b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [arExprHasNoAgg] at h
    simp only [evalExpr, ar_evalExpr_noAgg db S g1 g2 a h]
  | .caseWhen arms d, h => by
    simp only [arExprHasNoAgg, Bool.and_eq_true] at h
    simp only [evalExpr, ar_evalArms_noAgg db S g1 g2 arms h.1, ar_evalExpr_noAgg db S g1 g2 d h.2]
  | .fn _ xs, h | .array xs, h => by
    simp only [arExprHasNoAgg] at h
    simp only [evalExpr, ar_evalValues_noAgg db S g1 g2 xs h]

private theorem ar_evalValues_noAgg (db : Tables α) (S : Stack α) (g1 g2 : List (Level α)) :
    ∀ xs : List Expr, arExprsHasNoAgg xs = true →
      evalValues db S g1 xs = evalValues db S g2 xs
  | [], _ => rfl
  | e :: es, h => by
    simp only [arExprsHasNoAgg, Bool.and_eq_true] at h
    simp only [evalValues, ar_evalExpr_noAgg db S g1 g2 e h.1, ar_evalValues_noAgg db S g1 g2 es h.2]

private theorem ar_evalArms_noAgg (db : Tables α) (S : Stack α) (g1 g2 : List (Level α)) :
    ∀ arms : List (Expr × Expr), arArmsHasNoAgg arms = true →
      evalArms db S g1 arms = evalArms db S g2 arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [arArmsHasNoAgg, Bool.and_eq_true] at h
    simp only [evalArms, ar_evalExpr_noAgg db S g1 g2 c h.1.1,
      ar_evalExpr_noAgg db S g1 g2 v h.1.2, ar_evalArms_noAgg db S g1 g2 rest h.2]
end

private theorem ar_evalItems_noAgg (db : Tables α) (S : Stack α) (g1 g2 : List (Level α)) :
    ∀ items : List (Expr × String), arItemsHasNoAgg items = true →
      evalItems db S g1 items = evalItems db S g2 items
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp only [arItemsHasNoAgg, Bool.and_eq_true] at h
    simp only [evalItems, ar_evalExpr_noAgg db S g1 g2 e h.1, ar_evalItems_noAgg db S g1 g2 rest h.2]

private theorem ar_evalItems_eq_zip_evalKeys (db : Tables α) (S : Stack α) :
    ∀ items : List (Expr × String),
      evalItems db S [] items = (items.map Prod.snd).zip (evalKeys db S (items.map Prod.fst))
  | [] => rfl
  | (e, n) :: rest => by
    simp only [evalItems, List.map_cons, evalKeys, List.zip_cons_cons,
      ar_evalItems_eq_zip_evalKeys db S rest]

private theorem ar_insertBy_perm {β : Type} (lt : β → β → Bool) (x : β) :
    ∀ xs : List β, (insertBy lt x xs).Perm (x :: xs)
  | [] => .refl [x]
  | y :: ys => by
    simp only [insertBy]
    split
    · exact .refl _
    · exact ((ar_insertBy_perm lt x ys).cons y).trans (.swap x y ys)

private theorem ar_foldl_insertBy_perm {β : Type} (lt : β → β → Bool) :
    ∀ (xs acc : List β), (xs.foldl (fun a x => insertBy lt x a) acc).Perm (xs ++ acc)
  | [], acc => .refl acc
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.cons_append]
    have h1 := ar_foldl_insertBy_perm lt xs (insertBy lt x acc)
    have h2 : (xs ++ insertBy lt x acc).Perm (xs ++ (x :: acc)) :=
      (ar_insertBy_perm lt x acc).append_left xs
    exact (h1.trans h2).trans List.perm_middle

private theorem ar_sortBy_perm {β : Type} (lt : β → β → Bool) (xs : List β) :
    (sortBy lt xs).Perm xs := by
  simpa [sortBy] using ar_foldl_insertBy_perm lt xs []

private theorem ar_orderRows_perm (ord : List (Nat × SortDir × NullsOrder)) (rows : List (OutRow α)) :
    (orderRows ord rows).Perm rows :=
  ar_sortBy_perm _ rows

private theorem ar_groupBy_headD_mem {β κ : Type} [DecidableEq κ] (key : β → κ) (dflt : β)
    (xs : List β) (g : List β) (hg : g ∈ groupBy key xs) :
    g.headD dflt ∈ xs := by
  have hne := groupBy_nonempty key xs g hg
  cases g with
  | nil => exact absurd rfl hne
  | cons y ys =>
    exact groupBy_mem_subset key xs (y :: ys) hg y List.mem_cons_self

private theorem ar_groupBy_exists_same_key {β κ : Type} [DecidableEq κ] (key : β → κ) (dflt : β) :
    ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ∀ x ∈ xs, ∃ g ∈ groupBy key xs, key (g.headD dflt) = key x
  | 0, xs, hl, x, hx => by
    cases xs with
    | nil => cases hx
    | cons _ _ => simp at hl
  | m + 1, xs, hl, x, hx => by
    cases xs with
    | nil => cases hx
    | cons y rest =>
      simp only [groupBy]
      by_cases hkeq : key x = key y
      · exact ⟨y :: rest.filter (fun z => decide (key z = key y)), List.mem_cons_self, by simp [hkeq]⟩
      · rcases List.mem_cons.mp hx with rfl | hrest
        · exact absurd rfl hkeq
        · have hx' : x ∈ rest.filter (fun z => !decide (key z = key y)) := by
            simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
            exact ⟨hrest, hkeq⟩
          have hlen' : (rest.filter (fun z => !decide (key z = key y))).length ≤ m :=
            Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
          obtain ⟨g, hg, hgk⟩ := ar_groupBy_exists_same_key key dflt m _ hlen' x hx'
          exact ⟨g, List.mem_cons_of_mem _ hg, hgk⟩

private theorem ar_groupBy_map_nodup {β κ ρ : Type} [DecidableEq κ]
    (key : β → κ) (row : β → ρ) (dflt : β)
    (hinj : ∀ a b, row a = row b → key a = key b) :
    ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ((groupBy key xs).map fun g => row (g.headD dflt)).Nodup
  | 0, xs, hl => by
    cases xs with
    | nil => simp [groupBy]
    | cons _ _ => simp at hl
  | m + 1, xs, hl => by
    cases xs with
    | nil => simp [groupBy]
    | cons y rest =>
      simp only [groupBy, List.map_cons, List.headD_cons, List.nodup_cons]
      have hlen' : (rest.filter (fun z => !decide (key z = key y))).length ≤ m :=
        Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
      refine ⟨?_, ar_groupBy_map_nodup key row dflt hinj m _ hlen'⟩
      intro hmem
      obtain ⟨g, hg, hreq⟩ := List.mem_map.mp hmem
      have hhdMem := ar_groupBy_headD_mem key dflt _ g hg
      have hneq : key (g.headD dflt) ≠ key y := by
        have hf := (List.mem_filter.mp hhdMem).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hf
        exact hf
      exact hneq (hinj _ _ hreq)

private theorem ar_nodup_count {β : Type} [DecidableEq β] (a : β) :
    ∀ {xs : List β}, xs.Nodup → xs.count a = if a ∈ xs then 1 else 0
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.count_cons, List.mem_cons]
    by_cases hax : a = x
    · subst hax
      have hc0 : xs.count a = 0 := List.count_eq_zero.mpr hnd.1
      simp [hc0]
    · have hbeq : (x == a) = false := beq_false_of_ne (Ne.symm hax)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hax, false_or, Nat.add_zero]
      exact ar_nodup_count a hnd.2

private theorem ar_perm_of_nodup_mem_iff {β : Type} [DecidableEq β] {xs ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) :
    xs.Perm ys := by
  rw [List.perm_iff_count]
  intro a
  rw [ar_nodup_count a hx, ar_nodup_count a hy]
  by_cases ha : a ∈ xs
  · simp [ha, (hiff a).mp ha]
  · simp [ha, mt (hiff a).mpr ha]

private theorem ar_groupBy_perm_uniqueBy {β κ ρ : Type} [DecidableEq κ] [DecidableEq ρ]
    (key : β → κ) (row : β → ρ) (dflt : β)
    (hiff : ∀ a b, key a = key b ↔ row a = row b)
    (xs : List β) :
    ((groupBy key xs).map fun g => row (g.headD dflt)).Perm (uniqueBy id (xs.map row)) := by
  have hnd1 : ((groupBy key xs).map fun g => row (g.headD dflt)).Nodup :=
    ar_groupBy_map_nodup key row dflt (fun a b h => (hiff a b).mpr h) xs.length xs (Nat.le_refl _)
  have hnd2 : (uniqueBy id (xs.map row)).Nodup := uniqueBy_id_nodup _
  refine ar_perm_of_nodup_mem_iff hnd1 hnd2 fun r => ?_
  rw [mem_uniqueBy_id]
  constructor
  · intro hr
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact List.mem_map.mpr ⟨g.headD dflt, ar_groupBy_headD_mem key dflt xs g hg, rfl⟩
  · intro hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨g, hg, hgk⟩ := ar_groupBy_exists_same_key key dflt xs.length xs (Nat.le_refl _) x hx
    exact List.mem_map.mpr ⟨g, hg, (hiff _ _).mp hgk⟩

private theorem ar_distinct_groupBy_perm (db : Tables α) (S : Stack α)
    (hd : Expr × String) (tl : List (Expr × String))
    (froms : List From) (filter : List Expr)
    (ord : List (Nat × SortDir × NullsOrder))
    (hnoAgg : arItemsHasNoAgg (hd :: tl) = true) :
    (evalSelect db S (.mk false (hd :: tl) froms filter (some ((hd :: tl).map Prod.fst)) ord 0 none)).Perm
      (evalSelect db S (.mk true (hd :: tl) froms filter none ord 0 none)) := by
  let items := hd :: tl
  let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
  let keyFn : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) (items.map Prod.fst)
  let rowFn : Level α → OutRow α := fun lv => evalItems db (S ++ [lv]) [] items
  have hiff : ∀ lv1 lv2, keyFn lv1 = keyFn lv2 ↔ rowFn lv1 = rowFn lv2 := by
    intro lv1 lv2
    constructor
    · intro h
      change evalItems db (S ++ [lv1]) [] items = evalItems db (S ++ [lv2]) [] items
      rw [ar_evalItems_eq_zip_evalKeys, ar_evalItems_eq_zip_evalKeys]
      exact congrArg (List.zip _) h
    · intro h
      have h1 : (rowFn lv1).map Prod.snd = keyFn lv1 := by
        change (evalItems db (S ++ [lv1]) [] items).map Prod.snd = evalKeys db (S ++ [lv1]) (items.map Prod.fst)
        rw [evalItems_snd, evalKeys_map, List.map_map]
        rfl
      have h2 : (rowFn lv2).map Prod.snd = keyFn lv2 := by
        change (evalItems db (S ++ [lv2]) [] items).map Prod.snd = evalKeys db (S ++ [lv2]) (items.map Prod.fst)
        rw [evalItems_snd, evalKeys_map, List.map_map]
        rfl
      rw [← h1, ← h2, h]
  have hbase : ((groupBy keyFn kept).map fun g => rowFn (g.headD [])).Perm (uniqueBy id (kept.map rowFn)) :=
    ar_groupBy_perm_uniqueBy keyFn rowFn [] hiff kept
  unfold evalSelect
  simp only [window, List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.map_cons,
    List.map_map, Function.comp_def]
  have hlhs :
      (groupBy (fun lv => evalKeys db (S ++ [lv]) (hd.1 :: tl.map Prod.fst)) kept).map
        (fun g => evalItems db (S ++ [g.headD []]) g items) =
      (groupBy keyFn kept).map fun g => rowFn (g.headD []) := by
    apply List.map_congr_left
    intro g _
    exact ar_evalItems_noAgg db (S ++ [g.headD []]) g [] items hnoAgg
  have hrhs :
      kept.map (fun lv => evalItems db (S ++ [lv]) [lv] items) = kept.map rowFn := by
    apply List.map_congr_left
    intro lv _
    exact ar_evalItems_noAgg db (S ++ [lv]) [lv] [] items hnoAgg
  rw [hlhs, hrhs]
  exact ((ar_orderRows_perm ord _).trans hbase).trans (ar_orderRows_perm ord _).symm

/-- **`distinctToGroupBy_sound`**: converting `SELECT DISTINCT` to `GROUP BY` preserves
query results up to bag/multiset equivalence (`List.Perm`). -/
theorem distinctToGroupBy_sound (db : Tables α) (q : Query) :
    (evalQuery db (distinctToGroupBy q)).Perm (evalQuery db q) := by
  unfold evalQuery distinctToGroupBy
  split
  · rename_i hd tl froms filter ord
    split
    · rename_i hnoAgg
      exact ar_distinct_groupBy_perm db [] hd tl froms filter ord hnoAgg
    · exact .refl _
  · exact .refl _

/-- **`groupByToDistinct_sound`**: converting `GROUP BY` (with no aggregates and keys
matching the projection) to `SELECT DISTINCT` preserves query results up to bag/multiset
equivalence (`List.Perm`). -/
theorem groupByToDistinct_sound (db : Tables α) (q : Query) :
    (evalQuery db (groupByToDistinct q)).Perm (evalQuery db q) := by
  unfold evalQuery groupByToDistinct
  split
  · rename_i hd tl froms filter ks ord
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hks : ks = (hd :: tl).map Prod.fst := exprsSynEq_eq ks _ hcond.2
      subst hks
      exact (ar_distinct_groupBy_perm db [] hd tl froms filter ord hcond.1).symm
    · exact .refl _
  · exact .refl _

end DistinctGroupBySound

/-! ## Pass 2: `agg.filter-extract` (`FilteredAgg`, `aggFilterLower`, & `aggFilterToCase`) -/

/-- A filtered aggregate expression `fn(arg) FILTER (WHERE pred)`. -/
structure FilteredAgg where
  fn : AggFn
  arg : Expr
  pred : Expr

/-- Predicate characterizing null-ignoring aggregate functions (all aggregates except
`COUNT(*)` and `collectList`, which observe NULLs). -/
def arAggIgnoresNull : AggFn → Bool
  | .countStar | .collectList => false
  | .count | .countDistinct | .sum | .avg | .min | .max | .collect | .collectDistinct => true

/-- Direct semantics of `fn(arg) FILTER (WHERE pred)` over group `grp`. -/
def evalFilteredAgg {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (fa : FilteredAgg) : Option α :=
  let filtered := grp.filter fun lv => isTrue (evalExpr db (S.dropLast ++ [lv]) [] fa.pred)
  aggCells fa.fn (filtered.map fun lv => evalExpr db (S.dropLast ++ [lv]) [] fa.arg)

/-- Direct semantics of `COUNT(*) FILTER (WHERE pred)` over group `grp`. -/
def evalFilteredCountStar {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (pred : Expr) : Option α :=
  let filtered := grp.filter fun lv => isTrue (evalExpr db (S.dropLast ++ [lv]) [] pred)
  some (Scalar.ofNat filtered.length)

/-- Lower `fn(arg) FILTER (WHERE pred)` into SQL IR `fn(CASE WHEN pred THEN arg ELSE NULL END)`. -/
def aggFilterLower (fa : FilteredAgg) : Expr :=
  .agg fa.fn (.caseWhen [(fa.pred, fa.arg)] (.lit .null))

/-- Lower `COUNT(*) FILTER (WHERE pred)` into SQL IR `COUNT(CASE WHEN pred THEN 1 ELSE NULL END)`. -/
def aggFilterCountStarLower (pred : Expr) : Expr :=
  .agg .count (.caseWhen [(pred, .lit (.int 1))] (.lit .null))

section FilterLowerSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ar_filterMap_ite_none {β : Type} (p : β → Bool) (f : β → Option α) :
    ∀ xs : List β,
      (xs.map fun x => if p x then f x else none).filterMap id =
        ((xs.filter p).map f).filterMap id
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filter_cons]
    cases hp : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, id]
      exact ar_filterMap_ite_none p f xs
    | true =>
      simp only [↓reduceIte, List.map_cons, List.filterMap_cons, id]
      cases f x with
      | none => exact ar_filterMap_ite_none p f xs
      | some v => exact congrArg (v :: ·) (ar_filterMap_ite_none p f xs)

private theorem ar_filterMap_ite_some_length {β : Type} (p : β → Bool) (f : β → Option α)
    (xs : List β) (hsome : ∀ x ∈ xs, (f x).isSome = true) :
    ((xs.map fun x => if p x then f x else none).filterMap id).length =
      (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hsome x List.mem_cons_self
    have ih' := ih fun y hy => hsome y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.filter_cons]
    cases hp : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, id]
      exact ih'
    | true =>
      cases hfx : f x with
      | none => rw [hfx] at hx; cases hx
      | some v =>
        simp only [↓reduceIte, List.filterMap_cons, id, List.length_cons]
        exact congrArg (· + 1) ih'

/-- **`aggFilterLower_sound`**: lowering `fn(arg) FILTER (WHERE pred)` to
`fn(CASE WHEN pred THEN arg ELSE NULL END)` is unconditionally sound for every
null-ignoring aggregate (`COUNT`, `COUNT DISTINCT`, `SUM`, `AVG`, `MIN`, `MAX`,
`COLLECT`, `COLLECT DISTINCT`). -/
theorem aggFilterLower_sound (db : Tables α) (S : Stack α) (grp : List (Level α))
    (fa : FilteredAgg) (hnull : arAggIgnoresNull fa.fn = true) :
    evalExpr db S grp (aggFilterLower fa) = evalFilteredAgg db S grp fa := by
  simp only [aggFilterLower, evalFilteredAgg, evalExpr, evalArms, caseCell, Scalar.ofLit_null]
  have hvals :
      ((grp.map fun lv =>
        if isTrue (evalExpr db (S.dropLast ++ [lv]) [] fa.pred)
        then evalExpr db (S.dropLast ++ [lv]) [] fa.arg
        else none).filterMap id) =
      (((grp.filter fun lv => isTrue (evalExpr db (S.dropLast ++ [lv]) [] fa.pred)).map
        fun lv => evalExpr db (S.dropLast ++ [lv]) [] fa.arg).filterMap id) :=
    ar_filterMap_ite_none _ _ grp
  cases hfn : fa.fn <;> simp only [hfn, arAggIgnoresNull] at hnull <;>
    try cases hnull
  all_goals simp only [aggCells, hvals]

/-- **`aggFilterCountStarLower_sound`**: lowering `COUNT(*) FILTER (WHERE pred)` to
`COUNT(CASE WHEN pred THEN 1 ELSE NULL END)` is unconditionally sound. -/
theorem aggFilterCountStarLower_sound (db : Tables α) (S : Stack α) (grp : List (Level α))
    (pred : Expr) :
    evalExpr db S grp (aggFilterCountStarLower pred) = evalFilteredCountStar db S grp pred := by
  simp only [aggFilterCountStarLower, evalFilteredCountStar, evalExpr, evalArms, caseCell,
    Scalar.ofLit_null, Scalar.ofLit_one, aggCells]
  congr 2
  exact ar_filterMap_ite_some_length
    (fun lv => isTrue (evalExpr db (S.dropLast ++ [lv]) [] pred))
    (fun _ => some (Scalar.ofNat (α := α) 1))
    grp (fun _ _ => rfl)

end FilterLowerSound

/-- Peel nested `CASE WHEN p₂ THEN x ELSE NULL END` layers into a single conjoined predicate. -/
private def arPeelFilter (p : Expr) : Expr → Expr × Expr
  | .caseWhen [(p2, x)] (.lit .null) => arPeelFilter (.and p p2) x
  | x => (p, x)

/-- Canonicalize filtered-aggregate `CASE` patterns directly inside `.agg fn arg`. -/
private def arCanonicalizeFilterArg (fn : AggFn) : Expr → Expr
  | .caseWhen [(p, x)] (.lit .null) =>
    let (p', x') := arPeelFilter p x
    match x' with
    | .lit .null => .lit .null
    | _ =>
      if fn == .count && x'.isAlwaysNonNull then
        .caseWhen [(p', .lit (.int 1))] (.lit .null)
      else
        .caseWhen [(p', x')] (.lit .null)
  | e => e

mutual
/-- Rewrite filtered-aggregate `CASE` patterns throughout an expression (leaving nested
subqueries to `transformBottomUp`). -/
def arFilterToCaseExpr : Expr → Expr
  | .agg fn a =>
    let a' := arFilterToCaseExpr a
    .agg fn (if arAggIgnoresNull fn then arCanonicalizeFilterArg fn a' else a')
  | .cmp op a b => .cmp op (arFilterToCaseExpr a) (arFilterToCaseExpr b)
  | .arith op a b => .arith op (arFilterToCaseExpr a) (arFilterToCaseExpr b)
  | .and a b => .and (arFilterToCaseExpr a) (arFilterToCaseExpr b)
  | .or a b => .or (arFilterToCaseExpr a) (arFilterToCaseExpr b)
  | .not a => .not (arFilterToCaseExpr a)
  | .isNull a => .isNull (arFilterToCaseExpr a)
  | .isNotNull a => .isNotNull (arFilterToCaseExpr a)
  | .caseWhen arms d => .caseWhen (arFilterToCaseArms arms) (arFilterToCaseExpr d)
  | .size a => .size (arFilterToCaseExpr a)
  | .abs a => .abs (arFilterToCaseExpr a)
  | .strPred op a b => .strPred op (arFilterToCaseExpr a) (arFilterToCaseExpr b)
  | .fn name xs => .fn name (arFilterToCaseExprs xs)
  | .array xs => .array (arFilterToCaseExprs xs)
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .exists q => .exists q
  | .sub q => .sub q

def arFilterToCaseExprs : List Expr → List Expr
  | [] => []
  | e :: es => arFilterToCaseExpr e :: arFilterToCaseExprs es

def arFilterToCaseArms : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (arFilterToCaseExpr c, arFilterToCaseExpr v) :: arFilterToCaseArms rest
end

def aggFilterToCaseSelect (_lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (items.map fun (e, n) => (arFilterToCaseExpr e, n)) froms filter grp ord off lim
  | q@(.unionAll ..) => q

/-- **`aggFilterToCase`** (`agg.filter-extract`): bottom-up SQL IR pass canonicalizing
filtered-aggregate `CASE WHEN p THEN x ELSE NULL END` forms inside aggregate arguments. -/
def aggFilterToCase (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) aggFilterToCaseSelect 0

private theorem aggFilterToCaseSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (aggFilterToCaseSelect lvl q).outputNames = q.outputNames
  | .mk .. => by simp [aggFilterToCaseSelect, Select.outputNames, List.map_map]
  | .unionAll .. => rfl

theorem aggFilterToCase_outputNames (q : Query) :
    (aggFilterToCase q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ aggFilterToCaseSelect_outputNames 0 q

section FilterToCaseSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ar_evalExpr_peelFilter (db : Tables α) (S : Stack α) :
    ∀ (x p : Expr),
      evalExpr db S [] (.caseWhen [((arPeelFilter p x).1, (arPeelFilter p x).2)] (.lit .null)) =
        evalExpr db S [] (.caseWhen [(p, x)] (.lit .null))
  | .caseWhen [(p2, x')] (.lit .null), p => by
    simp only [arPeelFilter]
    rw [ar_evalExpr_peelFilter db S x' (.and p p2)]
    simp only [evalExpr, evalArms, caseCell, Scalar.ofLit_null, ar_isTrue_andCell]
    cases isTrue (evalExpr db S [] p) <;> cases isTrue (evalExpr db S [] p2) <;> rfl
  | .caseWhen [] _, _ | .caseWhen (_ :: _ :: _) _, _
  | .caseWhen [_] (.col ..), _ | .caseWhen [_] (.lit (.bool _)), _
  | .caseWhen [_] (.lit (.int _)), _ | .caseWhen [_] (.lit (.float _)), _
  | .caseWhen [_] (.lit (.string _)), _ | .caseWhen [_] (.cmp ..), _
  | .caseWhen [_] (.arith ..), _ | .caseWhen [_] (.and ..), _
  | .caseWhen [_] (.or ..), _ | .caseWhen [_] (.not _), _
  | .caseWhen [_] (.isNull _), _ | .caseWhen [_] (.isNotNull _), _
  | .caseWhen [_] (.caseWhen ..), _ | .caseWhen [_] (.size _), _
  | .caseWhen [_] (.abs _), _ | .caseWhen [_] (.strPred ..), _
  | .caseWhen [_] (.fn ..), _ | .caseWhen [_] .countStar, _
  | .caseWhen [_] (.agg ..), _ | .caseWhen [_] (.exists _), _
  | .caseWhen [_] (.sub _), _ | .caseWhen [_] (.array _), _
  | .col .., _ | .lit _, _ | .cmp .., _ | .arith .., _
  | .and .., _ | .or .., _ | .not _, _ | .isNull _, _
  | .isNotNull _, _ | .size _, _ | .abs _, _ | .strPred .., _
  | .fn .., _ | .countStar, _ | .agg .., _ | .exists _, _
  | .sub _, _ | .array _, _ => rfl

private theorem ar_evalExpr_count_filter_nonnull (db : Tables α) (S : Stack α)
    (grp : List (Level α)) (p x : Expr) (hnn : x.isAlwaysNonNull = true) :
    evalExpr db S grp (.agg .count (.caseWhen [(p, .lit (.int 1))] (.lit .null))) =
      evalExpr db S grp (.agg .count (.caseWhen [(p, x)] (.lit .null))) := by
  simp only [evalExpr, evalArms, caseCell, Scalar.ofLit_null, Scalar.ofLit_one, aggCells]
  congr 2
  have h1 := ar_filterMap_ite_some_length
    (fun lv => isTrue (evalExpr db (S.dropLast ++ [lv]) [] p))
    (fun _ => some (Scalar.ofNat (α := α) 1))
    grp (fun _ _ => rfl)
  have h2 := ar_filterMap_ite_some_length
    (fun lv => isTrue (evalExpr db (S.dropLast ++ [lv]) [] p))
    (fun lv => evalExpr db (S.dropLast ++ [lv]) [] x)
    grp (fun lv _ => evalExpr_isAlwaysNonNull db (S.dropLast ++ [lv]) [] x hnn)
  rw [h1, h2]

private theorem ar_evalExpr_canonicalizeFilterArg (db : Tables α) (S : Stack α)
    (grp : List (Level α)) (fn : AggFn) (a : Expr) :
    evalExpr db S grp (.agg fn (arCanonicalizeFilterArg fn a)) =
      evalExpr db S grp (.agg fn a) := by
  cases a with
  | caseWhen arms d =>
    cases arms with
    | nil => rfl
    | cons arm rest =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        rcases arm with ⟨p, x⟩
        cases d with
        | lit v =>
          cases v with
          | null =>
            simp only [arCanonicalizeFilterArg]
            have hpeel :
                evalExpr db S grp (.agg fn (.caseWhen [((arPeelFilter p x).1, (arPeelFilter p x).2)] (.lit .null))) =
                  evalExpr db S grp (.agg fn (.caseWhen [(p, x)] (.lit .null))) := by
              simp only [evalExpr]
              congr 1
              apply List.map_congr_left
              intro lv _
              exact ar_evalExpr_peelFilter db (S.dropLast ++ [lv]) x p
            rw [← hpeel]
            cases hx' : (arPeelFilter p x).2 with
            | lit w =>
              cases w with
              | null =>
                simp only [evalExpr]
                congr 1
                apply List.map_congr_left
                intro lv _
                simp only [evalExpr, evalArms, caseCell, Scalar.ofLit_null, ite_self]
              | _ =>
                dsimp only
                split
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  obtain ⟨rfl, hnn⟩ := hcond
                  exact ar_evalExpr_count_filter_nonnull db S grp (arPeelFilter p x).1 _ hnn
                · rfl
            | _ =>
              dsimp only
              split
              · rename_i hcond
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨rfl, hnn⟩ := hcond
                exact ar_evalExpr_count_filter_nonnull db S grp (arPeelFilter p x).1 _ hnn
              · rfl
          | _ => rfl
        | _ => rfl
  | _ => rfl

mutual
private theorem ar_evalExpr_filterToCase (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (arFilterToCaseExpr e) = evalExpr db S grp e
  | .agg fn a => by
    simp only [arFilterToCaseExpr]
    have hstep :
        evalExpr db S grp (.agg fn (if arAggIgnoresNull fn then arCanonicalizeFilterArg fn (arFilterToCaseExpr a) else arFilterToCaseExpr a)) =
        evalExpr db S grp (.agg fn (arFilterToCaseExpr a)) := by
      cases hnull : arAggIgnoresNull fn with
      | false => rfl
      | true => exact ar_evalExpr_canonicalizeFilterArg db S grp fn (arFilterToCaseExpr a)
    rw [hstep]
    simp only [evalExpr]
    congr 1
    apply List.map_congr_left
    intro lv _
    exact ar_evalExpr_filterToCase db (S.dropLast ++ [lv]) [] a
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [arFilterToCaseExpr, evalExpr,
      ar_evalExpr_filterToCase db S grp a, ar_evalExpr_filterToCase db S grp b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [arFilterToCaseExpr, evalExpr, ar_evalExpr_filterToCase db S grp a]
  | .caseWhen arms d => by
    simp only [arFilterToCaseExpr, evalExpr,
      ar_evalArms_filterToCase db S grp arms, ar_evalExpr_filterToCase db S grp d]
  | .fn _ xs | .array xs => by
    simp only [arFilterToCaseExpr, evalExpr, ar_evalValues_filterToCase db S grp xs]
  | .col .. | .lit _ | .countStar | .exists _ | .sub _ => rfl

private theorem ar_evalValues_filterToCase (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (arFilterToCaseExprs xs) = evalValues db S grp xs
  | [] => rfl
  | e :: es => by
    simp only [arFilterToCaseExprs, evalValues,
      ar_evalExpr_filterToCase db S grp e, ar_evalValues_filterToCase db S grp es]

private theorem ar_evalArms_filterToCase (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), evalArms db S grp (arFilterToCaseArms arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [arFilterToCaseArms, evalArms,
      ar_evalExpr_filterToCase db S grp c, ar_evalExpr_filterToCase db S grp v,
      ar_evalArms_filterToCase db S grp rest]
end

private theorem ar_evalItems_filterToCase (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ items : List (Expr × String),
      evalItems db S grp (items.map fun (e, n) => (arFilterToCaseExpr e, n)) =
        evalItems db S grp items
  | [] => rfl
  | (e, n) :: rest => by
    simp only [List.map_cons, evalItems,
      ar_evalExpr_filterToCase db S grp e, ar_evalItems_filterToCase db S grp rest]

private theorem aggFilterToCaseSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (aggFilterToCaseSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [aggFilterToCaseSelect]
    unfold evalSelect
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    apply List.map_congr_left
    intro p _
    exact ar_evalItems_filterToCase db (S ++ [p.1]) p.2 items

/-- **`aggFilterToCase_sound`**: canonicalizing filtered-aggregate `CASE` forms preserves
`evalQuery db` unconditionally. -/
theorem aggFilterToCase_sound (db : Tables α) (q : Query) :
    evalQuery db (aggFilterToCase q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (aggFilterToCaseSelect_sound db) [] q

end FilterToCaseSound

/-! ## Pass 3: `agg.reuse` (`aggReuseWithinSelect`) -/

mutual
/-- Check that an expression outside aggregates contains no `.exists`/`.sub` subqueries
and no column references at levels strictly above `lvl`. -/
private def arExprReuseSafe (lvl : Nat) : Expr → Bool
  | .col l _ _ => l ≤ lvl
  | .lit _ | .countStar | .agg .. => true
  | .exists _ | .sub _ => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    arExprReuseSafe lvl a && arExprReuseSafe lvl b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => arExprReuseSafe lvl a
  | .caseWhen arms d => arArmsReuseSafe lvl arms && arExprReuseSafe lvl d
  | .fn _ xs | .array xs => arExprsReuseSafe lvl xs

private def arExprsReuseSafe (lvl : Nat) : List Expr → Bool
  | [] => true
  | e :: es => arExprReuseSafe lvl e && arExprsReuseSafe lvl es

private def arArmsReuseSafe (lvl : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => arExprReuseSafe lvl c && arExprReuseSafe lvl v && arArmsReuseSafe lvl rest
end

private def arItemsReuseSafe (lvl : Nat) : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => arExprReuseSafe lvl e && arItemsReuseSafe lvl rest

/-- Intern an expression `e` into the deduplicated atom table `env : List (Expr × String)`.
If a syntactically equal expression already exists in `env`, reuse its alias; otherwise
append `(e, "__ar_" ++ toString env.length)`. -/
private def arInternAtom (env : List (Expr × String)) (e : Expr) :
    String × List (Expr × String) :=
  match env.find? (fun p => exprSynEq p.1 e) with
  | some (_, nm) => (nm, env)
  | none =>
    let nm := "__ar_" ++ toString env.length
    (nm, env ++ [(e, nm)])

private theorem arInternAtom_prefix (env : List (Expr × String)) (e : Expr) :
    ∃ ext, (arInternAtom env e).2 = env ++ ext := by
  unfold arInternAtom
  cases env.find? (fun p => exprSynEq p.1 e) with
  | some _ => exact ⟨[], by simp⟩
  | none => exact ⟨[(e, "__ar_" ++ toString env.length)], rfl⟩

private theorem arInternAtom_mem (env : List (Expr × String)) (e : Expr) :
    (e, (arInternAtom env e).1) ∈ (arInternAtom env e).2 := by
  unfold arInternAtom
  cases h : env.find? (fun p => exprSynEq p.1 e) with
  | some p =>
    have hmem : p ∈ env := List.mem_of_find?_eq_some h
    have hsyn : exprSynEq p.1 e = true := by
      have h0 := List.find?_some h
      exact h0
    have heq : p.1 = e := exprSynEq_eq p.1 e hsyn
    rcases p with ⟨e0, nm⟩
    dsimp only at heq ⊢
    subst heq
    exact hmem
  | none =>
    simp

mutual
/-- Rewrite expressions by interning every aggregate atom (`.countStar`, `.agg fn a`)
and every current-level column (`.col lvl p c`) into `env`, replacing each with
`.col lvl 0 alias`, while also counting total aggregate occurrences. -/
private def arFactorExpr (lvl : Nat) (env : List (Expr × String)) (aggCnt : Nat) :
    Expr → Expr × List (Expr × String) × Nat
  | e@(.countStar) =>
    let (nm, env') := arInternAtom env e
    (.col lvl 0 nm, env', aggCnt + 1)
  | e@(.agg _ _) =>
    let (nm, env') := arInternAtom env e
    (.col lvl 0 nm, env', aggCnt + 1)
  | e@(.col l _ _) =>
    if l == lvl then
      let (nm, env') := arInternAtom env e
      (.col lvl 0 nm, env', aggCnt)
    else (e, env, aggCnt)
  | .lit v => (.lit v, env, aggCnt)
  | .cmp op a b =>
    let (a', env1, c1) := arFactorExpr lvl env aggCnt a
    let (b', env2, c2) := arFactorExpr lvl env1 c1 b
    (.cmp op a' b', env2, c2)
  | .arith op a b =>
    let (a', env1, c1) := arFactorExpr lvl env aggCnt a
    let (b', env2, c2) := arFactorExpr lvl env1 c1 b
    (.arith op a' b', env2, c2)
  | .and a b =>
    let (a', env1, c1) := arFactorExpr lvl env aggCnt a
    let (b', env2, c2) := arFactorExpr lvl env1 c1 b
    (.and a' b', env2, c2)
  | .or a b =>
    let (a', env1, c1) := arFactorExpr lvl env aggCnt a
    let (b', env2, c2) := arFactorExpr lvl env1 c1 b
    (.or a' b', env2, c2)
  | .strPred op a b =>
    let (a', env1, c1) := arFactorExpr lvl env aggCnt a
    let (b', env2, c2) := arFactorExpr lvl env1 c1 b
    (.strPred op a' b', env2, c2)
  | .not a =>
    let (a', env1, c1) := arFactorExpr lvl env aggCnt a
    (.not a', env1, c1)
  | .isNull a =>
    let (a', env1, c1) := arFactorExpr lvl env aggCnt a
    (.isNull a', env1, c1)
  | .isNotNull a =>
    let (a', env1, c1) := arFactorExpr lvl env aggCnt a
    (.isNotNull a', env1, c1)
  | .size a =>
    let (a', env1, c1) := arFactorExpr lvl env aggCnt a
    (.size a', env1, c1)
  | .abs a =>
    let (a', env1, c1) := arFactorExpr lvl env aggCnt a
    (.abs a', env1, c1)
  | .caseWhen arms d =>
    let (arms', env1, c1) := arFactorArms lvl env aggCnt arms
    let (d', env2, c2) := arFactorExpr lvl env1 c1 d
    (.caseWhen arms' d', env2, c2)
  | .fn name xs =>
    let (xs', env1, c1) := arFactorExprs lvl env aggCnt xs
    (.fn name xs', env1, c1)
  | .array xs =>
    let (xs', env1, c1) := arFactorExprs lvl env aggCnt xs
    (.array xs', env1, c1)
  | .exists q => (.exists q, env, aggCnt)
  | .sub q => (.sub q, env, aggCnt)

private def arFactorExprs (lvl : Nat) (env : List (Expr × String)) (aggCnt : Nat) :
    List Expr → List Expr × List (Expr × String) × Nat
  | [] => ([], env, aggCnt)
  | e :: es =>
    let (e', env1, c1) := arFactorExpr lvl env aggCnt e
    let (es', env2, c2) := arFactorExprs lvl env1 c1 es
    (e' :: es', env2, c2)

private def arFactorArms (lvl : Nat) (env : List (Expr × String)) (aggCnt : Nat) :
    List (Expr × Expr) → List (Expr × Expr) × List (Expr × String) × Nat
  | [] => ([], env, aggCnt)
  | (c, v) :: rest =>
    let (c', env1, c1) := arFactorExpr lvl env aggCnt c
    let (v', env2, c2) := arFactorExpr lvl env1 c1 v
    let (rest', env3, c3) := arFactorArms lvl env2 c2 rest
    ((c', v') :: rest', env3, c3)
end

private def arFactorItems (lvl : Nat) (env : List (Expr × String)) (aggCnt : Nat) :
    List (Expr × String) → List (Expr × String) × List (Expr × String) × Nat
  | [] => ([], env, aggCnt)
  | (e, nm) :: rest =>
    let (e', env1, c1) := arFactorExpr lvl env aggCnt e
    let (rest', env2, c2) := arFactorItems lvl env1 c1 rest
    ((e', nm) :: rest', env2, c2)

private theorem arFactorItems_names (lvl : Nat) :
    ∀ (items env : List (Expr × String)) (aggCnt : Nat),
      (arFactorItems lvl env aggCnt items).1.map Prod.snd = items.map Prod.snd
  | [], _, _ => rfl
  | (e, nm) :: rest, env, aggCnt => by
    simp only [arFactorItems, List.map_cons]
    exact congrArg (nm :: ·) (arFactorItems_names lvl rest _ _)

private def arIsAggAtom : Expr → Bool
  | .countStar | .agg .. => true
  | _ => false

/-- Apply duplicate-aggregate factoring to one `Select` at level `lvl`.
Triggers only when at least one aggregate expression is repeated (`totalAggs > uniqueAggs`). -/
def aggReuseSelect (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter grp ord off lim) =>
    if arItemsReuseSafe lvl items then
      let (outerItems, innerItems, totalAggs) := arFactorItems lvl [] 0 items
      let uniqueAggs := (innerItems.filter fun p => arIsAggAtom p.1).length
      if totalAggs > uniqueAggs && arNodupStr (innerItems.map Prod.snd) then
        let inner := Select.mk false innerItems froms filter grp [] 0 none
        Select.mk d outerItems [.item (.derived inner)] [] none ord off lim
      else q
    else q
  | q@(.unionAll ..) => q

/-- **`aggReuseWithinSelect`** (`agg.reuse`): bottom-up duplicate aggregate elimination
within `SELECT` clauses via an inner grouped derived table. -/
def aggReuseWithinSelect (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) aggReuseSelect 0

private theorem aggReuseSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (aggReuseSelect lvl q).outputNames = q.outputNames
  | .mk d items froms filter grp ord off lim => by
    simp only [aggReuseSelect]
    split
    · split
      · simp [Select.outputNames, arFactorItems_names]
      · rfl
    · rfl
  | .unionAll .. => rfl

theorem aggReuseWithinSelect_outputNames (q : Query) :
    (aggReuseWithinSelect q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ aggReuseSelect_outputNames 0 q

section ReuseSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem arFactorExpr_prefix (lvl : Nat) :
    ∀ (e : Expr) (env : List (Expr × String)) (c : Nat),
      ∃ ext, (arFactorExpr lvl env c e).2.1 = env ++ ext
  | .countStar, env, _ | .agg _ _, env, _ => arInternAtom_prefix env _
  | .col l p col, env, _ => by
    simp only [arFactorExpr]
    split
    · exact arInternAtom_prefix env _
    · exact ⟨[], by simp⟩
  | .lit _, env, _ | .exists _, env, _ | .sub _, env, _ => ⟨[], by simp [arFactorExpr]⟩
  | .cmp _ a b, env, c | .arith _ a b, env, c | .and a b, env, c
  | .or a b, env, c | .strPred _ a b, env, c => by
    simp only [arFactorExpr]
    obtain ⟨ext1, h1⟩ := arFactorExpr_prefix lvl a env c
    obtain ⟨ext2, h2⟩ := arFactorExpr_prefix lvl b (arFactorExpr lvl env c a).2.1 (arFactorExpr lvl env c a).2.2
    exact ⟨ext1 ++ ext2, by rw [h2, h1, List.append_assoc]⟩
  | .not a, env, c | .isNull a, env, c | .isNotNull a, env, c
  | .size a, env, c | .abs a, env, c => arFactorExpr_prefix lvl a env c
  | .caseWhen arms d, env, c => by
    simp only [arFactorExpr]
    obtain ⟨ext1, h1⟩ := arFactorArms_prefix lvl arms env c
    obtain ⟨ext2, h2⟩ := arFactorExpr_prefix lvl d (arFactorArms lvl env c arms).2.1 (arFactorArms lvl env c arms).2.2
    exact ⟨ext1 ++ ext2, by rw [h2, h1, List.append_assoc]⟩
  | .fn _ xs, env, c | .array xs, env, c => arFactorExprs_prefix lvl xs env c

private theorem arFactorExprs_prefix (lvl : Nat) :
    ∀ (xs : List Expr) (env : List (Expr × String)) (c : Nat),
      ∃ ext, (arFactorExprs lvl env c xs).2.1 = env ++ ext
  | [], env, _ => ⟨[], by simp [arFactorExprs]⟩
  | e :: es, env, c => by
    simp only [arFactorExprs]
    obtain ⟨ext1, h1⟩ := arFactorExpr_prefix lvl e env c
    obtain ⟨ext2, h2⟩ := arFactorExprs_prefix lvl es (arFactorExpr lvl env c e).2.1 (arFactorExpr lvl env c e).2.2
    exact ⟨ext1 ++ ext2, by rw [h2, h1, List.append_assoc]⟩

private theorem arFactorArms_prefix (lvl : Nat) :
    ∀ (arms : List (Expr × Expr)) (env : List (Expr × String)) (c : Nat),
      ∃ ext, (arFactorArms lvl env c arms).2.1 = env ++ ext
  | [], env, _ => ⟨[], by simp [arFactorArms]⟩
  | (cond, v) :: rest, env, c => by
    simp only [arFactorArms]
    obtain ⟨ext1, h1⟩ := arFactorExpr_prefix lvl cond env c
    obtain ⟨ext2, h2⟩ := arFactorExpr_prefix lvl v (arFactorExpr lvl env c cond).2.1 (arFactorExpr lvl env c cond).2.2
    obtain ⟨ext3, h3⟩ := arFactorArms_prefix lvl rest
      (arFactorExpr lvl (arFactorExpr lvl env c cond).2.1 (arFactorExpr lvl env c cond).2.2 v).2.1
      (arFactorExpr lvl (arFactorExpr lvl env c cond).2.1 (arFactorExpr lvl env c cond).2.2 v).2.2
    exact ⟨ext1 ++ (ext2 ++ ext3), by rw [h3, h2, h1, List.append_assoc, List.append_assoc]⟩
end

private theorem arFactorItems_prefix (lvl : Nat) :
    ∀ (items env : List (Expr × String)) (c : Nat),
      ∃ ext, (arFactorItems lvl env c items).2.1 = env ++ ext
  | [], env, _ => ⟨[], by simp [arFactorItems]⟩
  | (e, _) :: rest, env, c => by
    simp only [arFactorItems]
    obtain ⟨ext1, h1⟩ := arFactorExpr_prefix lvl e env c
    obtain ⟨ext2, h2⟩ := arFactorItems_prefix lvl rest (arFactorExpr lvl env c e).2.1 (arFactorExpr lvl env c e).2.2
    exact ⟨ext1 ++ ext2, by rw [h2, h1, List.append_assoc]⟩

private theorem ar_eval_atom_lookup (db : Tables α) (S : Stack α)
    (cur : Level α) (grp : List (Level α)) (finalEnv : List (Expr × String))
    (hnd : (finalEnv.map Prod.snd).Nodup)
    (e : Expr) (nm : String) (hmem : (e, nm) ∈ finalEnv) :
    let row := evalItems db (S ++ [cur]) grp finalEnv
    evalExpr db (S ++ [[lookupCell row]]) [[lookupCell row]] (.col S.length 0 nm) =
      evalExpr db (S ++ [cur]) grp e := by
  intro row
  simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero]
  have hndRow : (row.map Prod.fst).Nodup := by
    change ((evalItems db (S ++ [cur]) grp finalEnv).map Prod.fst).Nodup
    rw [evalItems_map_fst]; exact hnd
  have hmemRow : (nm, evalExpr db (S ++ [cur]) grp e) ∈ row := by
    change (nm, evalExpr db (S ++ [cur]) grp e) ∈ evalItems db (S ++ [cur]) grp finalEnv
    rw [evalItems_eq]
    exact List.mem_map.mpr ⟨(e, nm), hmem, rfl⟩
  exact lookupCell_nodup_mem hndRow hmemRow

mutual
private theorem ar_evalExpr_factor (db : Tables α) (S : Stack α)
    (cur : Level α) (grp : List (Level α)) (finalEnv : List (Expr × String))
    (hnd : (finalEnv.map Prod.snd).Nodup) :
    ∀ (e : Expr) (env : List (Expr × String)) (c : Nat),
      arExprReuseSafe S.length e = true →
      (∀ p ∈ (arFactorExpr S.length env c e).2.1, p ∈ finalEnv) →
      let row := evalItems db (S ++ [cur]) grp finalEnv
      evalExpr db (S ++ [[lookupCell row]]) [[lookupCell row]] (arFactorExpr S.length env c e).1 =
        evalExpr db (S ++ [cur]) grp e
  | .countStar, env, _, _, hsub => by
    simp only [arFactorExpr]
    exact ar_eval_atom_lookup db S cur grp finalEnv hnd .countStar _
      (hsub _ (arInternAtom_mem env .countStar))
  | .agg fn a, env, _, _, hsub => by
    simp only [arFactorExpr]
    exact ar_eval_atom_lookup db S cur grp finalEnv hnd (.agg fn a) _
      (hsub _ (arInternAtom_mem env (.agg fn a)))
  | .col l p col, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe, decide_eq_true_eq] at hsafe
    simp only [arFactorExpr] at hsub ⊢
    by_cases heq : l = S.length
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hsub ⊢
      exact ar_eval_atom_lookup db S cur grp finalEnv hnd (.col S.length p col) _
        (hsub _ (arInternAtom_mem env (.col S.length p col)))
    · have hbeq : (l == S.length) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : l < S.length := Nat.lt_of_le_of_ne hsafe heq
      simp only [evalExpr, lookupCol, List.getElem?_append_left hlt]
  | .lit _, _, _, _, _ => rfl
  | .exists _, _, _, hsafe, _ | .sub _, _, _, hsafe, _ => by cases hsafe
  | .cmp op a b, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe, Bool.and_eq_true] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    obtain ⟨ext, hext⟩ := arFactorExpr_prefix S.length b (arFactorExpr S.length env c a).2.1 (arFactorExpr S.length env c a).2.2
    have hsubA : ∀ p ∈ (arFactorExpr S.length env c a).2.1, p ∈ finalEnv :=
      fun p hp => hsub p (hext ▸ List.mem_append_left ext hp)
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd a env c hsafe.1 hsubA,
      ar_evalExpr_factor db S cur grp finalEnv hnd b _ _ hsafe.2 hsub]
  | .arith op a b, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe, Bool.and_eq_true] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    obtain ⟨ext, hext⟩ := arFactorExpr_prefix S.length b (arFactorExpr S.length env c a).2.1 (arFactorExpr S.length env c a).2.2
    have hsubA : ∀ p ∈ (arFactorExpr S.length env c a).2.1, p ∈ finalEnv :=
      fun p hp => hsub p (hext ▸ List.mem_append_left ext hp)
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd a env c hsafe.1 hsubA,
      ar_evalExpr_factor db S cur grp finalEnv hnd b _ _ hsafe.2 hsub]
  | .and a b, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe, Bool.and_eq_true] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    obtain ⟨ext, hext⟩ := arFactorExpr_prefix S.length b (arFactorExpr S.length env c a).2.1 (arFactorExpr S.length env c a).2.2
    have hsubA : ∀ p ∈ (arFactorExpr S.length env c a).2.1, p ∈ finalEnv :=
      fun p hp => hsub p (hext ▸ List.mem_append_left ext hp)
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd a env c hsafe.1 hsubA,
      ar_evalExpr_factor db S cur grp finalEnv hnd b _ _ hsafe.2 hsub]
  | .or a b, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe, Bool.and_eq_true] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    obtain ⟨ext, hext⟩ := arFactorExpr_prefix S.length b (arFactorExpr S.length env c a).2.1 (arFactorExpr S.length env c a).2.2
    have hsubA : ∀ p ∈ (arFactorExpr S.length env c a).2.1, p ∈ finalEnv :=
      fun p hp => hsub p (hext ▸ List.mem_append_left ext hp)
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd a env c hsafe.1 hsubA,
      ar_evalExpr_factor db S cur grp finalEnv hnd b _ _ hsafe.2 hsub]
  | .strPred op a b, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe, Bool.and_eq_true] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    obtain ⟨ext, hext⟩ := arFactorExpr_prefix S.length b (arFactorExpr S.length env c a).2.1 (arFactorExpr S.length env c a).2.2
    have hsubA : ∀ p ∈ (arFactorExpr S.length env c a).2.1, p ∈ finalEnv :=
      fun p hp => hsub p (hext ▸ List.mem_append_left ext hp)
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd a env c hsafe.1 hsubA,
      ar_evalExpr_factor db S cur grp finalEnv hnd b _ _ hsafe.2 hsub]
  | .not a, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd a env c hsafe hsub]
  | .isNull a, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd a env c hsafe hsub]
  | .isNotNull a, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd a env c hsafe hsub]
  | .size a, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd a env c hsafe hsub]
  | .abs a, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd a env c hsafe hsub]
  | .caseWhen arms d, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe, Bool.and_eq_true] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    obtain ⟨ext, hext⟩ := arFactorExpr_prefix S.length d (arFactorArms S.length env c arms).2.1 (arFactorArms S.length env c arms).2.2
    have hsubArms : ∀ p ∈ (arFactorArms S.length env c arms).2.1, p ∈ finalEnv :=
      fun p hp => hsub p (hext ▸ List.mem_append_left ext hp)
    rw [ar_evalArms_factor db S cur grp finalEnv hnd arms env c hsafe.1 hsubArms,
      ar_evalExpr_factor db S cur grp finalEnv hnd d _ _ hsafe.2 hsub]
  | .fn name xs, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    rw [ar_evalValues_factor db S cur grp finalEnv hnd xs env c hsafe hsub]
  | .array xs, env, c, hsafe, hsub => by
    simp only [arExprReuseSafe] at hsafe
    simp only [arFactorExpr, evalExpr] at hsub ⊢
    rw [ar_evalValues_factor db S cur grp finalEnv hnd xs env c hsafe hsub]

private theorem ar_evalValues_factor (db : Tables α) (S : Stack α)
    (cur : Level α) (grp : List (Level α)) (finalEnv : List (Expr × String))
    (hnd : (finalEnv.map Prod.snd).Nodup) :
    ∀ (xs : List Expr) (env : List (Expr × String)) (c : Nat),
      arExprsReuseSafe S.length xs = true →
      (∀ p ∈ (arFactorExprs S.length env c xs).2.1, p ∈ finalEnv) →
      let row := evalItems db (S ++ [cur]) grp finalEnv
      evalValues db (S ++ [[lookupCell row]]) [[lookupCell row]] (arFactorExprs S.length env c xs).1 =
        evalValues db (S ++ [cur]) grp xs
  | [], _, _, _, _ => rfl
  | e :: es, env, c, hsafe, hsub => by
    simp only [arExprsReuseSafe, Bool.and_eq_true] at hsafe
    simp only [arFactorExprs, evalValues] at hsub ⊢
    obtain ⟨ext, hext⟩ := arFactorExprs_prefix S.length es (arFactorExpr S.length env c e).2.1 (arFactorExpr S.length env c e).2.2
    have hsubE : ∀ p ∈ (arFactorExpr S.length env c e).2.1, p ∈ finalEnv :=
      fun p hp => hsub p (hext ▸ List.mem_append_left ext hp)
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd e env c hsafe.1 hsubE,
      ar_evalValues_factor db S cur grp finalEnv hnd es _ _ hsafe.2 hsub]

private theorem ar_evalArms_factor (db : Tables α) (S : Stack α)
    (cur : Level α) (grp : List (Level α)) (finalEnv : List (Expr × String))
    (hnd : (finalEnv.map Prod.snd).Nodup) :
    ∀ (arms : List (Expr × Expr)) (env : List (Expr × String)) (c : Nat),
      arArmsReuseSafe S.length arms = true →
      (∀ p ∈ (arFactorArms S.length env c arms).2.1, p ∈ finalEnv) →
      let row := evalItems db (S ++ [cur]) grp finalEnv
      evalArms db (S ++ [[lookupCell row]]) [[lookupCell row]] (arFactorArms S.length env c arms).1 =
        evalArms db (S ++ [cur]) grp arms
  | [], _, _, _, _ => rfl
  | (cond, v) :: rest, env, c, hsafe, hsub => by
    simp only [arArmsReuseSafe, Bool.and_eq_true] at hsafe
    simp only [arFactorArms, evalArms] at hsub ⊢
    obtain ⟨ext1, h1⟩ := arFactorExpr_prefix S.length v
      (arFactorExpr S.length env c cond).2.1 (arFactorExpr S.length env c cond).2.2
    obtain ⟨ext2, h2⟩ := arFactorArms_prefix S.length rest
      (arFactorExpr S.length (arFactorExpr S.length env c cond).2.1 (arFactorExpr S.length env c cond).2.2 v).2.1
      (arFactorExpr S.length (arFactorExpr S.length env c cond).2.1 (arFactorExpr S.length env c cond).2.2 v).2.2
    have hsubV : ∀ p ∈ (arFactorExpr S.length (arFactorExpr S.length env c cond).2.1 (arFactorExpr S.length env c cond).2.2 v).2.1,
        p ∈ finalEnv :=
      fun p hp => hsub p (h2 ▸ List.mem_append_left ext2 hp)
    have hsubC : ∀ p ∈ (arFactorExpr S.length env c cond).2.1, p ∈ finalEnv :=
      fun p hp => hsubV p (h1 ▸ List.mem_append_left ext1 hp)
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd cond env c hsafe.1.1 hsubC,
      ar_evalExpr_factor db S cur grp finalEnv hnd v _ _ hsafe.1.2 hsubV,
      ar_evalArms_factor db S cur grp finalEnv hnd rest _ _ hsafe.2 hsub]
end

private theorem ar_evalItems_factor (db : Tables α) (S : Stack α)
    (cur : Level α) (grp : List (Level α)) (finalEnv : List (Expr × String))
    (hnd : (finalEnv.map Prod.snd).Nodup) :
    ∀ (items env : List (Expr × String)) (c : Nat),
      arItemsReuseSafe S.length items = true →
      (∀ p ∈ (arFactorItems S.length env c items).2.1, p ∈ finalEnv) →
      let row := evalItems db (S ++ [cur]) grp finalEnv
      evalItems db (S ++ [[lookupCell row]]) [[lookupCell row]] (arFactorItems S.length env c items).1 =
        evalItems db (S ++ [cur]) grp items
  | [], _, _, _, _ => rfl
  | (e, nm) :: rest, env, c, hsafe, hsub => by
    simp only [arItemsReuseSafe, Bool.and_eq_true] at hsafe
    simp only [arFactorItems, evalItems] at hsub ⊢
    obtain ⟨ext, hext⟩ := arFactorItems_prefix S.length rest
      (arFactorExpr S.length env c e).2.1 (arFactorExpr S.length env c e).2.2
    have hsubE : ∀ p ∈ (arFactorExpr S.length env c e).2.1, p ∈ finalEnv :=
      fun p hp => hsub p (hext ▸ List.mem_append_left ext hp)
    rw [ar_evalExpr_factor db S cur grp finalEnv hnd e env c hsafe.1 hsubE,
      ar_evalItems_factor db S cur grp finalEnv hnd rest _ _ hsafe.2 hsub]

private theorem aggReuseSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (aggReuseSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [aggReuseSelect]
    split
    · rename_i hsafe
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        have hnd : ((arFactorItems S.length [] 0 items).2.1.map Prod.snd).Nodup :=
          arNodupStr_nodup hcond.2
        let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
        let groups : List (Level α × List (Level α)) := match grp with
          | none => kept.map fun lv => (lv, [lv])
          | some [] => [(kept.headD [], kept)]
          | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept).map fun g => (g.headD [], g)
        have hinner :
            evalSelect db S (Select.mk false (arFactorItems S.length [] 0 items).2.1 froms filter grp [] 0 none) =
              groups.map fun p => evalItems db (S ++ [p.1]) p.2 (arFactorItems S.length [] 0 items).2.1 := by
          unfold evalSelect
          simp only [orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte]
          rfl
        unfold evalSelect
        apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
        simp only [evalFroms, evalItem, holdsAll, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append, List.map_map, Function.comp_def,
          List.filter_eq_self.mpr (fun _ _ => rfl)]
        rw [hinner, List.map_map]
        apply List.map_congr_left
        intro p _
        exact ar_evalItems_factor db S p.1 p.2 (arFactorItems S.length [] 0 items).2.1 hnd
          items [] 0 hsafe (fun _ h => h)
      · rfl
    · rfl

/-- **`aggReuseWithinSelect_sound`**: factoring duplicate aggregates within a `SELECT`
into a shared inner derived table preserves `evalQuery db` row-for-row. -/
theorem aggReuseWithinSelect_sound (db : Tables α) (q : Query) :
    evalQuery db (aggReuseWithinSelect q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (aggReuseSelect_sound db) [] q

end ReuseSound

/-! ## Pass 4: `agg.function-rewrite` (`aggFunctionRewrite`) -/

/-- Algebraic laws relating derived aggregate functions (`AVG`, `var_pop`, `stddev_pop`)
to simpler shared aggregate states (`SUM`, `COUNT`, `SUM(x * x)`). -/
structure AggFuncLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  ofNat_ne_zero : ∀ n : Nat, n ≠ 0 → (Scalar.ofNat (α := α) n) ≠ Scalar.ofNat 0
  avg_nil : Scalar.avg (α := α) [] = none
  avg_nonempty : ∀ vals : List α, vals ≠ [] →
    Scalar.avg vals = Scalar.arith .div (Scalar.sum vals) (Scalar.ofNat vals.length)
  var_pop_nil : Scalar.evalFn "var_pop" [some (Scalar.mkList (α := α) [])] = none
  var_pop_nonempty : ∀ vals : List α, vals ≠ [] →
    Scalar.evalFn "var_pop" [some (Scalar.mkList vals)] =
      arithCell .sub
        (Scalar.arith .div (Scalar.sum (vals.filterMap fun v => Scalar.arith .mul v v)) (Scalar.ofNat vals.length))
        (arithCell .mul
          (Scalar.arith .div (Scalar.sum vals) (Scalar.ofNat vals.length))
          (Scalar.arith .div (Scalar.sum vals) (Scalar.ofNat vals.length)))
  stddev_pop_eq : ∀ v : Option α,
    Scalar.evalFn "stddev_pop" [v] = Scalar.evalFn "sqrt" [Scalar.evalFn "var_pop" [v]]

/-- Expanded `AVG(x)` expression: `CASE WHEN COUNT(x) = 0 THEN NULL ELSE SUM(x) / COUNT(x) END`. -/
def arAvgExpanded (x : Expr) : Expr :=
  .caseWhen [(.cmp .eq (.agg .count x) (.lit (.int 0)), .lit .null)]
    (.arith .div (.agg .sum x) (.agg .count x))

/-- Expanded `var_pop(COLLECT(x))` expression:
`CASE WHEN COUNT(x) = 0 THEN NULL ELSE (SUM(x * x) / COUNT(x)) - ((SUM(x) / COUNT(x)) * (SUM(x) / COUNT(x))) END`. -/
def arVarPopExpanded (x : Expr) : Expr :=
  let mean := Expr.arith .div (.agg .sum x) (.agg .count x)
  .caseWhen [(.cmp .eq (.agg .count x) (.lit (.int 0)), .lit .null)]
    (.arith .sub (.arith .div (.agg .sum (.arith .mul x x)) (.agg .count x))
      (.arith .mul mean mean))

/-- Local rewrite for derived scalar-over-aggregate functions (`var_pop`, `stddev_pop`). -/
private def arRewriteFn (name : String) (xs : List Expr) : Expr :=
  if name == "var_pop" then
    match xs with
    | [.agg .collect a] => arVarPopExpanded a
    | _ => .fn name xs
  else if name == "stddev_pop" then
    match xs with
    | [.agg .collect a] => .fn "sqrt" [arVarPopExpanded a]
    | _ => .fn name xs
  else .fn name xs

mutual
/-- Rewrite derived aggregate functions throughout an expression (leaving nested subqueries
to `transformBottomUp`). -/
def arFuncRewriteExpr : Expr → Expr
  | .agg .avg a => arAvgExpanded (arFuncRewriteExpr a)
  | .agg fn a => .agg fn (arFuncRewriteExpr a)
  | .fn name xs => arRewriteFn name (arFuncRewriteExprs xs)
  | .cmp op a b => .cmp op (arFuncRewriteExpr a) (arFuncRewriteExpr b)
  | .arith op a b => .arith op (arFuncRewriteExpr a) (arFuncRewriteExpr b)
  | .and a b => .and (arFuncRewriteExpr a) (arFuncRewriteExpr b)
  | .or a b => .or (arFuncRewriteExpr a) (arFuncRewriteExpr b)
  | .not a => .not (arFuncRewriteExpr a)
  | .isNull a => .isNull (arFuncRewriteExpr a)
  | .isNotNull a => .isNotNull (arFuncRewriteExpr a)
  | .caseWhen arms d => .caseWhen (arFuncRewriteArms arms) (arFuncRewriteExpr d)
  | .size a => .size (arFuncRewriteExpr a)
  | .abs a => .abs (arFuncRewriteExpr a)
  | .strPred op a b => .strPred op (arFuncRewriteExpr a) (arFuncRewriteExpr b)
  | .array xs => .array (arFuncRewriteExprs xs)
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .exists q => .exists q
  | .sub q => .sub q

def arFuncRewriteExprs : List Expr → List Expr
  | [] => []
  | e :: es => arFuncRewriteExpr e :: arFuncRewriteExprs es

def arFuncRewriteArms : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (arFuncRewriteExpr c, arFuncRewriteExpr v) :: arFuncRewriteArms rest
end

def aggFunctionRewriteSelect (_lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (items.map fun (e, n) => (arFuncRewriteExpr e, n)) froms filter grp ord off lim
  | q@(.unionAll ..) => q

/-- **`aggFunctionRewrite`** (`agg.function-rewrite`): bottom-up rewrite of derived
aggregate functions (`AVG`, `var_pop`, `stddev_pop`) into simpler shared aggregate states. -/
def aggFunctionRewrite (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) aggFunctionRewriteSelect 0

private theorem aggFunctionRewriteSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (aggFunctionRewriteSelect lvl q).outputNames = q.outputNames
  | .mk .. => by simp [aggFunctionRewriteSelect, Select.outputNames, List.map_map]
  | .unionAll .. => rfl

theorem aggFunctionRewrite_outputNames (q : Query) :
    (aggFunctionRewrite q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ aggFunctionRewriteSelect_outputNames 0 q

section FuncRewriteSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ar_filterMap_mul_self {β : Type} (f : β → Option α) :
    ∀ xs : List β,
      (xs.map fun x => arithCell .mul (f x) (f x)).filterMap id =
        ((xs.map f).filterMap id).filterMap (fun v => Scalar.arith .mul v v)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filterMap_cons, id]
    cases hfx : f x with
    | none =>
      simp only [arithCell, List.filterMap_cons]
      exact ar_filterMap_mul_self f xs
    | some v =>
      simp only [arithCell, List.filterMap_cons]
      cases Scalar.arith .mul v v with
      | none => exact ar_filterMap_mul_self f xs
      | some w => exact congrArg (w :: ·) (ar_filterMap_mul_self f xs)

private theorem ar_eval_avgExpanded (hl : AggFuncLaws α) (db : Tables α) (S : Stack α)
    (grp : List (Level α)) (x : Expr) :
    evalExpr db S grp (arAvgExpanded x) = evalExpr db S grp (.agg .avg x) := by
  have haux : ∀ vals : List α,
      (if decide (Scalar.ofNat (α := α) vals.length = Scalar.ofNat 0) then none
        else Scalar.arith .div (Scalar.sum vals) (Scalar.ofNat vals.length)) =
      Scalar.avg vals := by
    intro vals
    cases vals with
    | nil =>
      simp only [List.length_nil, decide_true, ↓reduceIte, hl.avg_nil]
    | cons v vs =>
      have hne : (v :: vs).length ≠ 0 := by simp
      have hneq : (Scalar.ofNat (α := α) (v :: vs).length) ≠ Scalar.ofNat 0 := hl.ofNat_ne_zero _ hne
      rw [if_neg (by simpa using hneq)]
      exact (hl.avg_nonempty (v :: vs) (List.cons_ne_nil v vs)).symm
  simp only [arAvgExpanded, evalExpr, evalArms, caseCell, aggCells,
    Scalar.ofLit_zero, Scalar.ofLit_null, cmpCell, cmpVal, isTrue_ofBool, arithCell]
  exact haux ((grp.map fun lv => evalExpr db (S.dropLast ++ [lv]) [] x).filterMap id)

private theorem ar_eval_varPopExpanded (hl : AggFuncLaws α) (db : Tables α) (S : Stack α)
    (grp : List (Level α)) (x : Expr) :
    evalExpr db S grp (arVarPopExpanded x) = evalExpr db S grp (.fn "var_pop" [.agg .collect x]) := by
  have haux : ∀ vals : List α,
      (if decide (Scalar.ofNat (α := α) vals.length = Scalar.ofNat 0) then none
        else arithCell .sub
          (Scalar.arith .div (Scalar.sum (vals.filterMap fun v => Scalar.arith .mul v v)) (Scalar.ofNat vals.length))
          (arithCell .mul
            (Scalar.arith .div (Scalar.sum vals) (Scalar.ofNat vals.length))
            (Scalar.arith .div (Scalar.sum vals) (Scalar.ofNat vals.length)))) =
      Scalar.evalFn "var_pop" [some (Scalar.mkList vals)] := by
    intro vals
    cases vals with
    | nil =>
      simp only [List.length_nil, decide_true, ↓reduceIte, hl.var_pop_nil]
    | cons v vs =>
      have hne : (v :: vs).length ≠ 0 := by simp
      have hneq : (Scalar.ofNat (α := α) (v :: vs).length) ≠ Scalar.ofNat 0 := hl.ofNat_ne_zero _ hne
      rw [if_neg (by simpa using hneq)]
      exact (hl.var_pop_nonempty (v :: vs) (List.cons_ne_nil v vs)).symm
  let f : Level α → Option α := fun lv => evalExpr db (S.dropLast ++ [lv]) [] x
  have hsq :
      (grp.map fun lv => arithCell .mul (f lv) (f lv)).filterMap id =
        ((grp.map f).filterMap id).filterMap (fun v => Scalar.arith .mul v v) :=
    ar_filterMap_mul_self f grp
  simp only [arVarPopExpanded, evalExpr, evalArms, evalValues, caseCell, aggCells,
    Scalar.ofLit_zero, Scalar.ofLit_null, cmpCell, cmpVal, isTrue_ofBool]
  change (if decide (Scalar.ofNat ((grp.map f).filterMap id).length = Scalar.ofNat 0) then none
    else arithCell .sub
      (arithCell .div (some (Scalar.sum ((grp.map fun lv => arithCell .mul (f lv) (f lv)).filterMap id)))
        (some (Scalar.ofNat ((grp.map f).filterMap id).length)))
      (arithCell .mul
        (arithCell .div (some (Scalar.sum ((grp.map f).filterMap id))) (some (Scalar.ofNat ((grp.map f).filterMap id).length)))
        (arithCell .div (some (Scalar.sum ((grp.map f).filterMap id))) (some (Scalar.ofNat ((grp.map f).filterMap id).length))))) =
    Scalar.evalFn "var_pop" [some (Scalar.mkList ((grp.map f).filterMap id))]
  rw [hsq]
  exact haux ((grp.map f).filterMap id)

private theorem ar_eval_rewriteFn (hl : AggFuncLaws α) (db : Tables α)
    (S : Stack α) (grp : List (Level α)) (name : String) (xs : List Expr) :
    evalExpr db S grp (arRewriteFn name xs) = evalExpr db S grp (.fn name xs) := by
  unfold arRewriteFn
  split
  · rename_i hvp
    have hname : name = "var_pop" := beq_iff_eq.mp hvp
    subst hname
    cases xs with
    | nil => rfl
    | cons x rest =>
      cases x with
      | agg fn a =>
        cases fn with
        | collect =>
          cases rest with
          | nil => exact ar_eval_varPopExpanded hl db S grp a
          | cons _ _ => rfl
        | _ => rfl
      | _ => rfl
  · split
    · rename_i hsd
      have hname : name = "stddev_pop" := beq_iff_eq.mp hsd
      subst hname
      cases xs with
      | nil => rfl
      | cons x rest =>
        cases x with
        | agg fn a =>
          cases fn with
          | collect =>
            cases rest with
            | nil =>
              simp only [evalExpr, evalValues]
              rw [ar_eval_varPopExpanded hl db S grp a]
              simp only [evalExpr, evalValues]
              exact (hl.stddev_pop_eq _).symm
            | cons _ _ => rfl
          | _ => rfl
        | _ => rfl
    · rfl

mutual
private theorem ar_evalExpr_funcRewrite (hl : AggFuncLaws α) (db : Tables α)
    (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (arFuncRewriteExpr e) = evalExpr db S grp e
  | .agg fn a => by
    cases fn with
    | avg =>
      simp only [arFuncRewriteExpr]
      rw [ar_eval_avgExpanded hl db S grp (arFuncRewriteExpr a)]
      simp only [evalExpr]
      congr 1
      apply List.map_congr_left
      intro lv _
      exact ar_evalExpr_funcRewrite hl db (S.dropLast ++ [lv]) [] a
    | countStar | count | countDistinct | sum | min | max | collect | collectDistinct | collectList =>
      simp only [arFuncRewriteExpr, evalExpr]
      congr 1
      apply List.map_congr_left
      intro lv _
      exact ar_evalExpr_funcRewrite hl db (S.dropLast ++ [lv]) [] a
  | .fn name xs => by
    simp only [arFuncRewriteExpr]
    rw [ar_eval_rewriteFn hl db S grp name (arFuncRewriteExprs xs)]
    simp only [evalExpr, ar_evalValues_funcRewrite hl db S grp xs]
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [arFuncRewriteExpr, evalExpr,
      ar_evalExpr_funcRewrite hl db S grp a, ar_evalExpr_funcRewrite hl db S grp b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [arFuncRewriteExpr, evalExpr, ar_evalExpr_funcRewrite hl db S grp a]
  | .caseWhen arms d => by
    simp only [arFuncRewriteExpr, evalExpr,
      ar_evalArms_funcRewrite hl db S grp arms, ar_evalExpr_funcRewrite hl db S grp d]
  | .array xs => by
    simp only [arFuncRewriteExpr, evalExpr, ar_evalValues_funcRewrite hl db S grp xs]
  | .col .. | .lit _ | .countStar | .exists _ | .sub _ => rfl

private theorem ar_evalValues_funcRewrite (hl : AggFuncLaws α) (db : Tables α)
    (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (arFuncRewriteExprs xs) = evalValues db S grp xs
  | [] => rfl
  | e :: es => by
    simp only [arFuncRewriteExprs, evalValues,
      ar_evalExpr_funcRewrite hl db S grp e, ar_evalValues_funcRewrite hl db S grp es]

private theorem ar_evalArms_funcRewrite (hl : AggFuncLaws α) (db : Tables α)
    (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr), evalArms db S grp (arFuncRewriteArms arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [arFuncRewriteArms, evalArms,
      ar_evalExpr_funcRewrite hl db S grp c, ar_evalExpr_funcRewrite hl db S grp v,
      ar_evalArms_funcRewrite hl db S grp rest]
end

private theorem ar_evalItems_funcRewrite (hl : AggFuncLaws α) (db : Tables α)
    (S : Stack α) (grp : List (Level α)) :
    ∀ items : List (Expr × String),
      evalItems db S grp (items.map fun (e, n) => (arFuncRewriteExpr e, n)) =
        evalItems db S grp items
  | [] => rfl
  | (e, n) :: rest => by
    simp only [List.map_cons, evalItems,
      ar_evalExpr_funcRewrite hl db S grp e, ar_evalItems_funcRewrite hl db S grp rest]

private theorem aggFunctionRewriteSelect_sound (hl : AggFuncLaws α) (db : Tables α)
    (S : Stack α) (q : Select) :
    evalSelect db S (aggFunctionRewriteSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [aggFunctionRewriteSelect]
    unfold evalSelect
    apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
    apply List.map_congr_left
    intro p _
    exact ar_evalItems_funcRewrite hl db (S ++ [p.1]) p.2 items

/-- **`aggFunctionRewrite_sound`**: rewriting derived aggregate functions (`AVG`, `var_pop`,
`stddev_pop`) into simpler aggregate states preserves `evalQuery db` under `AggFuncLaws α`. -/
theorem aggFunctionRewrite_sound (hl : AggFuncLaws α) (db : Tables α) (q : Query) :
    evalQuery db (aggFunctionRewrite q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (aggFunctionRewriteSelect_sound hl db) [] q

end FuncRewriteSound

end CypherLean.Sql
