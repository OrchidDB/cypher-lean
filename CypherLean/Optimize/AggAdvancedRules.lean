import CypherLean.Sql
import CypherLean.Sql.Traverse

/-!
# Advanced Aggregation Optimization Passes

Six verified, semantics-preserving aggregation optimization passes over the SQL IR
and its evaluation primitives:

1. **`groupByReorder` (`agg.groupby-reorder`)**:
   Reorders `GROUP BY` keys so keys appearing in `ORDER BY` come first in `ORDER BY`
   order, preserving the exact grouping partition and `evalQuery` semantics.
2. **`distinctReorder` (`agg.distinct-reorder`)**:
   Reorders `SELECT DISTINCT` deduplication keys to match `ORDER BY`, proving `uniqueBy`
   is invariant under any key permutation.
3. **`casePreAggregate` (`agg.case-preaggregate`)**:
   Pre-aggregates pivoted `SUM(CASE WHEN k = c THEN v ELSE 0 END)` and
   `COUNT(CASE WHEN k = c THEN v END)` over `GROUP BY k` before evaluating the pivot arms.
4. **`fuseAggFunctions` (`agg.fuse-functions`)**:
   Fuses `SUM(x)`, `COUNT(x)`, and `AVG(x)` over the same column into a single pass
   `sumCount`, proving `avg = sum / count` and single-pass equivalence.
5. **`injectiveKeyElim` (`agg.injective-key-elim`)**:
   Strips provably injective affine wrappers (`x + lit c`, `lit c + x`, `x - lit c`)
   from `GROUP BY` keys, preserving grouping partitions and `COUNT(DISTINCT)` cardinality.
6. **`percentileFusion` (`agg.percentile-fusion`)**:
   Computes multiple percentiles/quantiles `(p₁, ..., pₖ)` from a single sort pass,
   proving exact equivalence with independent percentile evaluations.

Also exports the combined AST entry point `aggAdvancedPasses`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared List, Grouping, and Deduplication Helpers -/

section SharedHelpers

private theorem perm_filter_append {β : Type} (p : β → Bool) :
    ∀ xs : List β, (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs
  | [] => .nil
  | x :: xs => by
    have ih := perm_filter_append p xs
    cases hp : p x with
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, List.cons_append]
      exact ih.cons x
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false]
      exact List.perm_middle.trans (ih.cons x)

/-- Reorder `ks` so elements matching each preference in `prefs` come first in `prefs`'s order. -/
def reorderByPrefs {β : Type} (eq : β → β → Bool) : List β → List β → List β
  | [], rem => rem
  | pref :: prefs, rem =>
    rem.filter (fun k => eq k pref) ++
      reorderByPrefs eq prefs (rem.filter (fun k => !eq k pref))

theorem reorderByPrefs_perm {β : Type} (eq : β → β → Bool) :
    ∀ (prefs ks : List β), (reorderByPrefs eq prefs ks).Perm ks
  | [], ks => List.Perm.refl ks
  | pref :: prefs, ks => by
    simp only [reorderByPrefs]
    exact ((reorderByPrefs_perm eq prefs _).append_left _).trans (perm_filter_append _ ks)

theorem perm_map_eq_iff {A B : Type} {l₁ l₂ : List A} (hp : l₁.Perm l₂) (f g : A → B) :
    l₁.map f = l₁.map g ↔ l₂.map f = l₂.map g := by
  simp only [List.map_inj_left]
  exact ⟨fun h a ha => h a (hp.mem_iff.mpr ha), fun h a ha => h a (hp.mem_iff.mp ha)⟩

/-- `groupBy` depends only on the equivalence relation induced by its key function. -/
theorem groupBy_equiv {γ β₁ β₂ : Type} [DecidableEq β₁] [DecidableEq β₂]
    (k₁ : γ → β₁) (k₂ : γ → β₂)
    (heq : ∀ x y, k₁ x = k₁ y ↔ k₂ x = k₂ y) (xs : List γ) :
    groupBy k₁ xs = groupBy k₂ xs := by
  have aux : ∀ (n : Nat) (l : List γ), l.length ≤ n → groupBy k₁ l = groupBy k₂ l := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl
      cases l with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy]
        have hdec : ∀ y, decide (k₁ y = k₁ x) = decide (k₂ y = k₂ x) := by
          intro y
          by_cases h : k₁ y = k₁ x
          · simp [h, (heq y x).mp h]
          · have h' : k₂ y ≠ k₂ x := fun hc => h ((heq y x).mpr hc)
            simp [h, h']
        have hsame : rest.filter (fun y => decide (k₁ y = k₁ x)) =
            rest.filter (fun y => decide (k₂ y = k₂ x)) :=
          List.filter_congr fun y _ => hdec y
        have hdiff : rest.filter (fun y => !decide (k₁ y = k₁ x)) =
            rest.filter (fun y => !decide (k₂ y = k₂ x)) :=
          List.filter_congr fun y _ => congrArg (!·) (hdec y)
        rw [hsame, hdiff]
        have hlt : (rest.filter (fun y => !decide (k₂ y = k₂ x))).length ≤ m := by
          have h1 := List.length_filter_le (fun y => !decide (k₂ y = k₂ x)) rest
          simp only [List.length_cons] at hl
          omega
        exact congrArg (_ :: ·) (ih _ hlt)
  exact aux xs.length xs (Nat.le_refl _)

/-- `uniqueBy` depends only on the equivalence relation induced by its key function on list members. -/
theorem uniqueBy_equiv_mem {γ β₁ β₂ : Type} [DecidableEq β₁] [DecidableEq β₂]
    (f₁ : γ → β₁) (f₂ : γ → β₂) :
    ∀ (xs : List γ), (∀ x ∈ xs, ∀ y ∈ xs, f₁ x = f₁ y ↔ f₂ x = f₂ y) →
      uniqueBy f₁ xs = uniqueBy f₂ xs
  | [], _ => rfl
  | x :: xs, heq => by
    simp only [uniqueBy]
    have hany : xs.any (fun y => decide (f₁ y = f₁ x)) = xs.any (fun y => decide (f₂ y = f₂ x)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨y, hy, h⟩
        exact ⟨y, hy, (heq y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..)).mp h⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨y, hy, (heq y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..)).mpr h⟩
    have htail : uniqueBy f₁ xs = uniqueBy f₂ xs :=
      uniqueBy_equiv_mem f₁ f₂ xs fun a ha b hb =>
        heq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [hany, htail]

theorem uniqueBy_equiv {γ β₁ β₂ : Type} [DecidableEq β₁] [DecidableEq β₂]
    (f₁ : γ → β₁) (f₂ : γ → β₂)
    (heq : ∀ x y, f₁ x = f₁ y ↔ f₂ x = f₂ y) (xs : List γ) :
    uniqueBy f₁ xs = uniqueBy f₂ xs :=
  uniqueBy_equiv_mem f₁ f₂ xs fun x _ y _ => heq x y

end SharedHelpers

/-! ## Pass 1: `groupByReorder` (`agg.groupby-reorder`) -/

mutual
/-- Syntactic equality on subquery-free `Expr`s (used as a matching heuristic for `GROUP BY`
reordering; soundness holds for any boolean matcher). -/
def exprBeq : Expr → Expr → Bool
  | .col l₁ p₁ c₁, .col l₂ p₂ c₂ => l₁ == l₂ && p₁ == p₂ && c₁ == c₂
  | .lit v₁, .lit v₂ => v₁ == v₂
  | .cmp op₁ a₁ b₁, .cmp op₂ a₂ b₂ => op₁ == op₂ && exprBeq a₁ a₂ && exprBeq b₁ b₂
  | .arith op₁ a₁ b₁, .arith op₂ a₂ b₂ => op₁ == op₂ && exprBeq a₁ a₂ && exprBeq b₁ b₂
  | .and a₁ b₁, .and a₂ b₂ => exprBeq a₁ a₂ && exprBeq b₁ b₂
  | .or a₁ b₁, .or a₂ b₂ => exprBeq a₁ a₂ && exprBeq b₁ b₂
  | .not a₁, .not a₂ => exprBeq a₁ a₂
  | .isNull a₁, .isNull a₂ => exprBeq a₁ a₂
  | .isNotNull a₁, .isNotNull a₂ => exprBeq a₁ a₂
  | .caseWhen arms₁ d₁, .caseWhen arms₂ d₂ => armsBeq arms₁ arms₂ && exprBeq d₁ d₂
  | .size a₁, .size a₂ => exprBeq a₁ a₂
  | .abs a₁, .abs a₂ => exprBeq a₁ a₂
  | .strPred op₁ a₁ b₁, .strPred op₂ a₂ b₂ => op₁ == op₂ && exprBeq a₁ a₂ && exprBeq b₁ b₂
  | .fn n₁ xs₁, .fn n₂ xs₂ => n₁ == n₂ && exprsBeq xs₁ xs₂
  | .countStar, .countStar => true
  | .agg f₁ a₁, .agg f₂ a₂ => f₁ == f₂ && exprBeq a₁ a₂
  | .array xs₁, .array xs₂ => exprsBeq xs₁ xs₂
  | _, _ => false

def exprsBeq : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => exprBeq a b && exprsBeq as bs
  | _, _ => false

def armsBeq : List (Expr × Expr) → List (Expr × Expr) → Bool
  | [], [] => true
  | (c₁, v₁) :: as, (c₂, v₂) :: bs => exprBeq c₁ c₂ && exprBeq v₁ v₂ && armsBeq as bs
  | _, _ => false
end

/-- Extract the projected expressions referenced by `ORDER BY` ordinals. -/
def orderByExprs (items : List (Expr × String)) (ord : List (Nat × SortDir × NullsOrder)) :
    List Expr :=
  ord.filterMap fun (idx, _, _) => (items[idx]?).map Prod.fst

/-- Local `agg.groupby-reorder` rewrite on one `Select`. -/
def groupByReorderSelect (_lvl : Nat) : Select → Select
  | .mk d items froms filter (some ks) ord off lim =>
    let prefs := orderByExprs items ord
    let ks' := reorderByPrefs exprBeq prefs ks
    .mk d items froms filter (some ks') ord off lim
  | q => q

/-- **`groupByReorder`** (`agg.groupby-reorder`): bottom-up pass reordering `GROUP BY` keys
to align with `ORDER BY` keys. -/
def groupByReorder (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) groupByReorderSelect 0

theorem groupByReorderSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (groupByReorderSelect lvl q).outputNames = q.outputNames
  | .mk _ _ _ _ none .. => rfl
  | .mk _ _ _ _ (some _) .. => rfl
  | .unionAll .. => rfl

theorem groupByReorder_outputNames (q : Query) :
    (groupByReorder q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ groupByReorderSelect_outputNames 0 q

section GroupByReorderSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalSelect_groupBy_perm (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (froms : List From) (filter : List Expr)
    {ks₁ ks₂ : List Expr} (hperm : ks₁.Perm ks₂)
    (ord : List (Nat × SortDir × NullsOrder)) (off : Nat) (lim : Option Nat) :
    evalSelect db S (.mk d items froms filter (some ks₁) ord off lim) =
      evalSelect db S (.mk d items froms filter (some ks₂) ord off lim) := by
  cases ks₁ with
  | nil =>
    cases ks₂ with
    | nil => rfl
    | cons _ _ => exact absurd (List.Perm.nil_eq hperm) (by simp)
  | cons k₁ rest₁ =>
    cases ks₂ with
    | nil => exact absurd (List.Perm.nil_eq hperm.symm) (by simp)
    | cons k₂ rest₂ =>
      simp only [evalSelect]
      have hgrp :
          groupBy (fun lv => evalKeys db (S ++ [lv]) (k₁ :: rest₁))
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) =
          groupBy (fun lv => evalKeys db (S ++ [lv]) (k₂ :: rest₂))
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
        apply groupBy_equiv
        intro x y
        rw [evalKeys_map, evalKeys_map, evalKeys_map, evalKeys_map]
        exact perm_map_eq_iff hperm (evalExpr db (S ++ [x]) []) (evalExpr db (S ++ [y]) [])
      rw [hgrp]

private theorem groupByReorderSelect_sound (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (groupByReorderSelect S.length q) = evalSelect db S q
  | .mk _ _ _ _ none .. => rfl
  | .mk d items froms filter (some ks) ord off lim =>
    evalSelect_groupBy_perm db S d items froms filter
      (reorderByPrefs_perm exprBeq (orderByExprs items ord) ks) ord off lim
  | .unionAll .. => rfl

theorem groupByReorder_sound (db : Tables α) (q : Query) :
    evalQuery db (groupByReorder q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (groupByReorderSelect_sound db) [] q

end GroupByReorderSound

/-! ## Pass 2: `distinctReorder` (`agg.distinct-reorder`) -/

/-- Reorder the column indices `[0, ..., n-1]` of a `SELECT DISTINCT` so that `ORDER BY`
column ordinals come first. -/
def distinctReorder (ord : List (Nat × SortDir × NullsOrder)) (n : Nat) : List Nat :=
  reorderByPrefs (· == ·) (ord.map Prod.fst) (List.range n)

theorem distinctReorder_perm (ord : List (Nat × SortDir × NullsOrder)) (n : Nat) :
    (distinctReorder ord n).Perm (List.range n) :=
  reorderByPrefs_perm (· == ·) (ord.map Prod.fst) (List.range n)

/-- General permutation invariance of `uniqueBy` over a tuple of key extractors. -/
theorem uniqueBy_perm_keys {γ κ β : Type} [DecidableEq β]
    {cols₁ cols₂ : List κ} (hp : cols₁.Perm cols₂) (extract : γ → κ → β) (rows : List γ) :
    uniqueBy (fun r => cols₁.map (extract r)) rows =
      uniqueBy (fun r => cols₂.map (extract r)) rows :=
  uniqueBy_equiv _ _ (fun x y => perm_map_eq_iff hp (extract x) (extract y)) rows

/-- **`distinctReorder_sound`** (`agg.distinct-reorder`): deduplicating uniform-schema
output rows on the `ORDER BY`-aligned column permutation equals `uniqueBy id`. -/
theorem distinctReorder_sound {α : Type} [DecidableEq α]
    (ord : List (Nat × SortDir × NullsOrder)) (names : List String)
    (rows : List (OutRow α)) (hnames : ∀ r ∈ rows, r.map Prod.fst = names) :
    uniqueBy (fun r => (distinctReorder ord names.length).map (fun i => r[i]?.bind (·.2))) rows =
      uniqueBy id rows := by
  rw [uniqueBy_perm_keys (distinctReorder_perm ord names.length) (fun (r : OutRow α) i => r[i]?.bind (·.2))]
  apply uniqueBy_equiv_mem
  intro r₁ hr₁ r₂ hr₂
  have hn₁ : r₁.map Prod.fst = names := hnames r₁ hr₁
  have hn₂ : r₂.map Prod.fst = names := hnames r₂ hr₂
  have hlen₁ : r₁.length = names.length := by rw [← hn₁, List.length_map]
  have hlen₂ : r₂.length = names.length := by rw [← hn₂, List.length_map]
  constructor
  · intro hmap
    simp only [id_eq]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < names.length
    · have hi₁ : i < r₁.length := hlen₁ ▸ hi
      have hi₂ : i < r₂.length := hlen₂ ▸ hi
      rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂]
      have hfst : r₁[i].1 = r₂[i].1 := by
        have h1 : (r₁.map Prod.fst)[i]? = some r₁[i].1 := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hi₁]; rfl
        have h2 : (r₂.map Prod.fst)[i]? = some r₂[i].1 := by
          rw [List.getElem?_map, List.getElem?_eq_getElem hi₂]; rfl
        rw [hn₁] at h1; rw [hn₂] at h2
        exact Option.some.inj (h1.symm.trans h2)
      have hsnd : r₁[i].2 = r₂[i].2 := by
        have hmem : i ∈ List.range names.length := List.mem_range.mpr hi
        have heq := List.map_inj_left.mp hmap i hmem
        simp only [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, Option.bind_some] at heq
        exact heq
      exact congrArg some (Prod.ext hfst hsnd)
    · have hge₁ : r₁.length ≤ i := by omega
      have hge₂ : r₂.length ≤ i := by omega
      rw [List.getElem?_eq_none hge₁, List.getElem?_eq_none hge₂]
  · intro h
    cases h
    rfl

/-! ## Pass 3: `casePreAggregate` (`agg.case-preaggregate`) -/

/-- Algebraic laws on `Scalar` for pivoted `CASE` pre-aggregation (`agg.case-preaggregate`). -/
structure CasePreAggLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  /-- `SUM` is invariant under list permutation. -/
  sum_perm : ∀ {xs ys : List (Option α)}, xs.Perm ys → aggCells .sum xs = aggCells .sum ys
  /-- Leading `0` does not change `SUM`. -/
  sum_cons_zero : ∀ xs : List (Option α),
    aggCells .sum (some (Scalar.ofNat (α := α) 0) :: xs) = aggCells .sum xs
  /-- Wrapping a single `SUM` cell in `SUM([...])` is the identity. -/
  sum_singleton : ∀ xs : List (Option α), aggCells .sum [aggCells .sum xs] = aggCells .sum xs
  /-- `SUM` of a single count `some (ofNat n)` is `some (ofNat n)`. -/
  sum_ofNat_singleton : ∀ n : Nat,
    aggCells .sum [some (Scalar.ofNat (α := α) n)] = some (Scalar.ofNat (α := α) n)
  /-- `SUM` of an empty list is `some (ofNat 0)`. -/
  sum_nil : aggCells (α := α) .sum [] = some (Scalar.ofNat (α := α) 0)

section CasePreAggregate
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Direct pivoted `SUM(CASE WHEN key r = c THEN val r ELSE 0 END)`. -/
def directPivotSum {γ : Type} (key val : γ → Option α) (c : α) (rows : List γ) : Option α :=
  aggCells .sum (rows.map fun r =>
    caseCell [(cmpCell .eq (key r) (some c), val r)] (some (Scalar.ofNat 0)))

/-- Direct pivoted `COUNT(CASE WHEN key r = c THEN val r ELSE NULL END)`. -/
def directPivotCount {γ : Type} (key val : γ → Option α) (c : α) (rows : List γ) : Option α :=
  aggCells .count (rows.map fun r =>
    caseCell [(cmpCell .eq (key r) (some c), val r)] none)

/-- Pre-aggregated group summary: `(groupKey, partialSum, partialCount)` for each `key`-group. -/
def preAggregateGroups {γ : Type} (key val : γ → Option α) (rows : List γ) :
    List (Option α × Option α × Option α) :=
  (groupBy key rows).map fun g =>
    match g with
    | [] => (none, some (Scalar.ofNat 0), some (Scalar.ofNat 0))
    | r :: _ => (key r, aggCells .sum (g.map val), aggCells .count (g.map val))

/-- Pivoted `SUM` evaluated over the pre-aggregated `(key, partialSum, partialCount)` groups. -/
def casePreAggregateSum {γ : Type} (key val : γ → Option α) (c : α) (rows : List γ) : Option α :=
  aggCells .sum ((preAggregateGroups key val rows).map fun (k, s, _) =>
    caseCell [(cmpCell .eq k (some c), s)] (some (Scalar.ofNat 0)))

/-- Pivoted `COUNT` evaluated over the pre-aggregated `(key, partialSum, partialCount)` groups. -/
def casePreAggregateCount {γ : Type} (key val : γ → Option α) (c : α) (rows : List γ) : Option α :=
  aggCells .sum ((preAggregateGroups key val rows).map fun (k, _, cnt) =>
    caseCell [(cmpCell .eq k (some c), cnt)] (some (Scalar.ofNat 0)))

/-- **`casePreAggregate`** (`agg.case-preaggregate`): pre-aggregates once by `key` and evaluates
all pivoted `(SUM, COUNT)` pairs for pivot constants `cs`. -/
def casePreAggregate {γ : Type} (key val : γ → Option α) (cs : List α) (rows : List γ) :
    List (Option α × Option α) :=
  let pre := preAggregateGroups key val rows
  cs.map fun c =>
    (aggCells .sum (pre.map fun (k, s, _) =>
        caseCell [(cmpCell .eq k (some c), s)] (some (Scalar.ofNat 0))),
     aggCells .sum (pre.map fun (k, _, cnt) =>
        caseCell [(cmpCell .eq k (some c), cnt)] (some (Scalar.ofNat 0))))

private theorem isTrue_cmpCell_eq_some (a : Option α) (c : α) :
    isTrue (cmpCell .eq a (some c)) = decide (a = some c) := by
  apply Bool.eq_iff_iff.mpr
  rw [isTrue_cmpCell_eq_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨x, rfl, h⟩; cases h; rfl
  · rintro rfl; exact ⟨c, rfl, rfl⟩

private theorem aggCells_sum_append_if_zero (h : CasePreAggLaws α) {γ : Type}
    (p : γ → Bool) (f : γ → Option α) :
    ∀ (pre : List (Option α)) (xs : List γ),
      aggCells .sum (pre ++ xs.map fun x => if p x then f x else some (Scalar.ofNat 0)) =
        aggCells .sum (pre ++ (xs.filter p).map f)
  | pre, [] => rfl
  | pre, x :: xs => by
    simp only [List.map_cons, List.filter_cons]
    cases hp : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h.sum_perm List.perm_middle, h.sum_cons_zero]
      exact aggCells_sum_append_if_zero h p f pre xs
    | true =>
      simp only [↓reduceIte, List.map_cons]
      have h1 : pre ++ f x :: xs.map (fun y => if p y then f y else some (Scalar.ofNat 0)) =
          (pre ++ [f x]) ++ xs.map (fun y => if p y then f y else some (Scalar.ofNat 0)) := by simp
      have h2 : pre ++ f x :: (xs.filter p).map f = (pre ++ [f x]) ++ (xs.filter p).map f := by simp
      rw [h1, h2]
      exact aggCells_sum_append_if_zero h p f (pre ++ [f x]) xs

private theorem aggCells_sum_if_zero (h : CasePreAggLaws α) {γ : Type}
    (p : γ → Bool) (f : γ → Option α) (xs : List γ) :
    aggCells .sum (xs.map fun x => if p x then f x else some (Scalar.ofNat 0)) =
      aggCells .sum ((xs.filter p).map f) :=
  aggCells_sum_append_if_zero h p f [] xs

private theorem filterMap_if_none {γ : Type} (p : γ → Bool) (f : γ → Option α) :
    ∀ xs : List γ,
      (xs.map fun x => if p x then f x else none).filterMap id =
        ((xs.filter p).map f).filterMap id
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filter_cons]
    cases hp : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.filterMap_cons, id_eq]
      exact filterMap_if_none p f xs
    | true =>
      simp only [↓reduceIte, List.map_cons, List.filterMap_cons, id_eq]
      cases f x <;> simp [filterMap_if_none p f xs]

/-- Filtering `groupBy key xs` for groups whose representative has key `k` yields `[]`
when no element in `xs` has key `k`, and `[xs.filter (key · = k)]` otherwise. -/
private theorem groupBy_filter_key {γ β : Type} [DecidableEq β]
    (key : γ → β) (k : β) (xs : List γ) :
    (groupBy key xs).filter (fun g => match g with | [] => false | r :: _ => decide (key r = k)) =
      if (xs.filter fun r => decide (key r = k)).isEmpty then []
      else [xs.filter fun r => decide (key r = k)] := by
  have aux : ∀ (n : Nat) (l : List γ), l.length ≤ n →
      (groupBy key l).filter (fun g => match g with | [] => false | r :: _ => decide (key r = k)) =
        if (l.filter fun r => decide (key r = k)).isEmpty then []
        else [l.filter fun r => decide (key r = k)] := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl
      cases l with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy, List.filter_cons]
        have hlt : (rest.filter fun y => !decide (key y = key x)).length ≤ m := by
          have h1 := List.length_filter_le (fun y => !decide (key y = key x)) rest
          simp only [List.length_cons] at hl
          omega
        have hih := ih (rest.filter fun y => !decide (key y = key x)) hlt
        by_cases hkx : key x = k
        · subst hkx
          simp only [decide_true, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
          have hempty : ((rest.filter fun y => !decide (key y = key x)).filter
              fun r => decide (key r = key x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy
            have hmem := (List.mem_filter.mp hy).2
            simp at hmem
            simp [hmem]
          rw [hempty] at hih
          simp only [List.isEmpty_nil, ↓reduceIte] at hih
          rw [hih]
        · have hdec : decide (key x = k) = false := decide_eq_false hkx
          simp only [hdec, Bool.false_eq_true, ↓reduceIte]
          have hfilt : ((rest.filter fun y => !decide (key y = key x)).filter
              fun r => decide (key r = k)) = rest.filter fun r => decide (key r = k) := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro y _
            by_cases hy : key y = k
            · simp [hy, Ne.symm hkx]
            · simp [hy]
          rw [hfilt] at hih
          exact hih
  exact aux xs.length xs (Nat.le_refl _)

theorem casePreAggregateSum_sound (h : CasePreAggLaws α) {γ : Type}
    (key val : γ → Option α) (c : α) (rows : List γ) :
    casePreAggregateSum key val c rows = directPivotSum key val c rows := by
  unfold casePreAggregateSum directPivotSum preAggregateGroups
  simp only [caseCell, isTrue_cmpCell_eq_some, List.map_map, Function.comp_def]
  rw [aggCells_sum_if_zero h (fun r => decide (key r = some c)) val rows]
  have hpre :
      aggCells .sum ((groupBy key rows).map fun g =>
        if (match g with | [] => false | r :: _ => decide (key r = some c)) then
          match g with | [] => some (Scalar.ofNat 0) | _ :: _ => aggCells .sum (g.map val)
        else some (Scalar.ofNat 0)) =
      aggCells .sum ((groupBy key rows).map fun g =>
        let p := match g with
          | [] => (none, some (Scalar.ofNat 0), some (Scalar.ofNat 0))
          | r :: _ => (key r, aggCells .sum (g.map val), aggCells .count (g.map val))
        if decide (p.1 = some c) then p.2.1 else some (Scalar.ofNat 0)) := by
    congr 1
    apply List.map_congr_left
    intro g _
    cases g with
    | nil => simp
    | cons r rs => simp
  dsimp only at hpre ⊢
  rw [← hpre, aggCells_sum_if_zero h _ _ (groupBy key rows), groupBy_filter_key]
  cases hfilt : (rows.filter fun r => decide (key r = some c)) with
  | nil => simp
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
    exact h.sum_singleton ((r :: rs).map val)

theorem casePreAggregateCount_sound (h : CasePreAggLaws α) {γ : Type}
    (key val : γ → Option α) (c : α) (rows : List γ) :
    casePreAggregateCount key val c rows = directPivotCount key val c rows := by
  unfold casePreAggregateCount directPivotCount preAggregateGroups
  simp only [caseCell, isTrue_cmpCell_eq_some, List.map_map, Function.comp_def]
  have hpre :
      aggCells .sum ((groupBy key rows).map fun g =>
        if (match g with | [] => false | r :: _ => decide (key r = some c)) then
          match g with | [] => some (Scalar.ofNat 0) | _ :: _ => aggCells .count (g.map val)
        else some (Scalar.ofNat 0)) =
      aggCells .sum ((groupBy key rows).map fun g =>
        let p := match g with
          | [] => (none, some (Scalar.ofNat 0), some (Scalar.ofNat 0))
          | r :: _ => (key r, aggCells .sum (g.map val), aggCells .count (g.map val))
        if decide (p.1 = some c) then p.2.2 else some (Scalar.ofNat 0)) := by
    congr 1
    apply List.map_congr_left
    intro g _
    cases g with
    | nil => simp
    | cons r rs => simp
  dsimp only at hpre ⊢
  rw [← hpre, aggCells_sum_if_zero h _ _ (groupBy key rows), groupBy_filter_key]
  have hdir : aggCells .count (rows.map fun r => if decide (key r = some c) then val r else none) =
      aggCells .count ((rows.filter fun r => decide (key r = some c)).map val) := by
    simp only [aggCells, filterMap_if_none]
  rw [hdir]
  cases hfilt : (rows.filter fun r => decide (key r = some c)) with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, List.map_nil]
    rw [h.sum_nil]
    simp [aggCells]
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil]
    simp only [aggCells]
    exact h.sum_ofNat_singleton (((r :: rs).map val).filterMap id).length

/-- **`casePreAggregate_sound`** (`agg.case-preaggregate`): computing all pivoted `(SUM, COUNT)`
aggregates from a single `groupBy key rows` pre-aggregation matches direct per-arm evaluation. -/
theorem casePreAggregate_sound (h : CasePreAggLaws α) {γ : Type}
    (key val : γ → Option α) (cs : List α) (rows : List γ) :
    casePreAggregate key val cs rows =
      cs.map fun c => (directPivotSum key val c rows, directPivotCount key val c rows) := by
  unfold casePreAggregate
  apply List.map_congr_left
  intro c _
  exact Prod.ext (casePreAggregateSum_sound h key val c rows)
    (casePreAggregateCount_sound h key val c rows)

end CasePreAggregate

/-! ## Pass 4: `fuseAggFunctions` (`agg.fuse-functions`) -/

/-- Algebraic laws on `Scalar` linking `SUM`, `COUNT`, `AVG`, and `+`/`/` for single-pass
aggregate fusion (`agg.fuse-functions`). -/
structure AggFuseLaws (α : Type) [Scalar α] : Prop where
  /-- Empty sum is `0`. -/
  sum_nil : Scalar.sum ([] : List α) = Scalar.ofNat 0
  /-- Cons step of `Scalar.sum` agrees with `Scalar.arith .add`. -/
  sum_cons : ∀ (x : α) (xs : List α),
    Scalar.arith .add x (Scalar.sum xs) = some (Scalar.sum (x :: xs))
  /-- `AVG(xs)` equals `none` on empty input and `SUM(xs) / COUNT(xs)` otherwise. -/
  avg_eq_div : ∀ xs : List α,
    Scalar.avg xs = if xs.length == 0 then none
                    else Scalar.arith .div (Scalar.sum xs) (Scalar.ofNat xs.length)

section FuseAggFunctions
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Single-pass `(sum, count)` accumulator over nullable cells. -/
def sumCount : List (Option α) → Option α × Nat
  | [] => (some (Scalar.ofNat 0), 0)
  | none :: xs => sumCount xs
  | some v :: xs =>
    let (s, c) := sumCount xs
    (s.bind (Scalar.arith .add v), c + 1)

/-- **`fuseAggFunctions`** (`agg.fuse-functions`): computes `(SUM(x), COUNT(x), AVG(x))`
in a single pass over `cells` via `sumCount`. -/
def fuseAggFunctions (cells : List (Option α)) : Option α × Option α × Option α :=
  let (s, c) := sumCount cells
  let avgVal := if c == 0 then none else s.bind fun sv => Scalar.arith .div sv (Scalar.ofNat c)
  (s, some (Scalar.ofNat c), avgVal)

theorem sumCount_spec (h : AggFuseLaws α) :
    ∀ cells : List (Option α),
      sumCount cells = (some (Scalar.sum (cells.filterMap id)), (cells.filterMap id).length)
  | [] => by simp [sumCount, h.sum_nil]
  | none :: xs => by
    simp only [sumCount, List.filterMap_cons, id_eq]
    exact sumCount_spec h xs
  | some v :: xs => by
    simp only [sumCount, List.filterMap_cons, id_eq, List.length_cons]
    rw [sumCount_spec h xs]
    simp [h.sum_cons]

/-- `AVG(x) = SUM(x) / COUNT(x)` when `COUNT(x) > 0`, and `NULL` when `COUNT(x) = 0`. -/
theorem fuseAggFunctions_avg_eq_div (h : AggFuseLaws α) (cells : List (Option α)) :
    aggCells .avg cells =
      if (sumCount cells).2 == 0 then none
      else (sumCount cells).1.bind fun sv => Scalar.arith .div sv (Scalar.ofNat (sumCount cells).2) := by
  rw [sumCount_spec h cells]
  simp only [aggCells, Option.bind_some]
  exact h.avg_eq_div (cells.filterMap id)

/-- **`fuseAggFunctions_sound`** (`agg.fuse-functions`): single-pass `fuseAggFunctions` equals
independent `(aggCells .sum, aggCells .count, aggCells .avg)`. -/
theorem fuseAggFunctions_sound (h : AggFuseLaws α) (cells : List (Option α)) :
    fuseAggFunctions cells = (aggCells .sum cells, aggCells .count cells, aggCells .avg cells) := by
  unfold fuseAggFunctions
  rw [sumCount_spec h cells]
  simp only [aggCells, Option.bind_some, h.avg_eq_div]
  rfl

end FuseAggFunctions

/-! ## Pass 5: `injectiveKeyElim` (`agg.injective-key-elim`) -/

/-- Algebraic laws stating that integer-literal affine translations (`x + c`, `c + x`, `x - c`)
are total and injective on non-NULL scalars. -/
structure AffineInjLaws (α : Type) [Scalar α] : Prop where
  add_right_total : ∀ (x : α) (c : Int) (cv : α),
    Scalar.ofLit (.int c) = some cv → (Scalar.arith .add x cv).isSome = true
  add_right_inj : ∀ (x y : α) (c : Int) (cv : α),
    Scalar.ofLit (.int c) = some cv → Scalar.arith .add x cv = Scalar.arith .add y cv → x = y
  add_left_total : ∀ (x : α) (c : Int) (cv : α),
    Scalar.ofLit (.int c) = some cv → (Scalar.arith .add cv x).isSome = true
  add_left_inj : ∀ (x y : α) (c : Int) (cv : α),
    Scalar.ofLit (.int c) = some cv → Scalar.arith .add cv x = Scalar.arith .add cv y → x = y
  sub_right_total : ∀ (x : α) (c : Int) (cv : α),
    Scalar.ofLit (.int c) = some cv → (Scalar.arith .sub x cv).isSome = true
  sub_right_inj : ∀ (x y : α) (c : Int) (cv : α),
    Scalar.ofLit (.int c) = some cv → Scalar.arith .sub x cv = Scalar.arith .sub y cv → x = y

/-- Recursively strip provably injective integer-literal affine wrappers
(`x + lit c`, `lit c + x`, `x - lit c`). -/
def stripInjectiveKey : Expr → Expr
  | .arith .add x (.lit (.int _)) => stripInjectiveKey x
  | .arith .add (.lit (.int _)) x => stripInjectiveKey x
  | .arith .sub x (.lit (.int _)) => stripInjectiveKey x
  | e => e

/-- Local `agg.injective-key-elim` rewrite on one `Select`: strips injective affine wrappers
from `GROUP BY` keys. -/
def injectiveKeyElimSelect (_lvl : Nat) : Select → Select
  | .mk d items froms filter (some ks) ord off lim =>
    .mk d items froms filter (some (ks.map stripInjectiveKey)) ord off lim
  | q => q

/-- **`injectiveKeyElim`** (`agg.injective-key-elim`): bottom-up pass stripping injective
affine wrappers from `GROUP BY` keys. -/
def injectiveKeyElim (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) injectiveKeyElimSelect 0

theorem injectiveKeyElimSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (injectiveKeyElimSelect lvl q).outputNames = q.outputNames
  | .mk _ _ _ _ none .. => rfl
  | .mk _ _ _ _ (some _) .. => rfl
  | .unionAll .. => rfl

theorem injectiveKeyElim_outputNames (q : Query) :
    (injectiveKeyElim q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ injectiveKeyElimSelect_outputNames 0 q

section InjectiveKeyElimSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem arithCell_add_right_iff (h : AffineInjLaws α) (c : Int) (cv : α)
    (hcv : Scalar.ofLit (.int c) = some cv) (a b : Option α) :
    arithCell .add a (some cv) = arithCell .add b (some cv) ↔ a = b := by
  cases a with
  | none =>
    cases b with
    | none => simp [arithCell]
    | some y =>
      simp only [arithCell, reduceCtorEq, iff_false]
      intro heq
      have hsome := h.add_right_total y c cv hcv
      rw [← heq] at hsome
      simp at hsome
  | some x =>
    cases b with
    | none =>
      simp only [arithCell, reduceCtorEq, iff_false]
      intro heq
      have hsome := h.add_right_total x c cv hcv
      rw [heq] at hsome
      simp at hsome
    | some y =>
      simp only [arithCell, Option.some.injEq]
      exact ⟨h.add_right_inj x y c cv hcv, fun heq => heq ▸ rfl⟩

private theorem arithCell_add_left_iff (h : AffineInjLaws α) (c : Int) (cv : α)
    (hcv : Scalar.ofLit (.int c) = some cv) (a b : Option α) :
    arithCell .add (some cv) a = arithCell .add (some cv) b ↔ a = b := by
  cases a with
  | none =>
    cases b with
    | none => simp [arithCell]
    | some y =>
      simp only [arithCell, reduceCtorEq, iff_false]
      intro heq
      have hsome := h.add_left_total y c cv hcv
      rw [← heq] at hsome
      simp at hsome
  | some x =>
    cases b with
    | none =>
      simp only [arithCell, reduceCtorEq, iff_false]
      intro heq
      have hsome := h.add_left_total x c cv hcv
      rw [heq] at hsome
      simp at hsome
    | some y =>
      simp only [arithCell, Option.some.injEq]
      exact ⟨h.add_left_inj x y c cv hcv, fun heq => heq ▸ rfl⟩

private theorem arithCell_sub_right_iff (h : AffineInjLaws α) (c : Int) (cv : α)
    (hcv : Scalar.ofLit (.int c) = some cv) (a b : Option α) :
    arithCell .sub a (some cv) = arithCell .sub b (some cv) ↔ a = b := by
  cases a with
  | none =>
    cases b with
    | none => simp [arithCell]
    | some y =>
      simp only [arithCell, reduceCtorEq, iff_false]
      intro heq
      have hsome := h.sub_right_total y c cv hcv
      rw [← heq] at hsome
      simp at hsome
  | some x =>
    cases b with
    | none =>
      simp only [arithCell, reduceCtorEq, iff_false]
      intro heq
      have hsome := h.sub_right_total x c cv hcv
      rw [heq] at hsome
      simp at hsome
    | some y =>
      simp only [arithCell, Option.some.injEq]
      exact ⟨h.sub_right_inj x y c cv hcv, fun heq => heq ▸ rfl⟩

/-- Stripping injective affine wrappers preserves equality of evaluated expressions across
any two stacks `S₁, S₂`. -/
theorem evalExpr_stripInjectiveKey_eq_iff (h : AffineInjLaws α) (db : Tables α)
    (S₁ S₂ : Stack α) (e : Expr) :
    evalExpr db S₁ [] (stripInjectiveKey e) = evalExpr db S₂ [] (stripInjectiveKey e) ↔
      evalExpr db S₁ [] e = evalExpr db S₂ [] e := by
  unfold stripInjectiveKey
  split
  · rename_i x c
    obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (Scalar.ofLit_int_isSome (α := α) c)
    rw [evalExpr_stripInjectiveKey_eq_iff h db S₁ S₂ x]
    simp only [evalExpr, hcv]
    exact (arithCell_add_right_iff h c cv hcv _ _).symm
  · rename_i c x _
    obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (Scalar.ofLit_int_isSome (α := α) c)
    rw [evalExpr_stripInjectiveKey_eq_iff h db S₁ S₂ x]
    simp only [evalExpr, hcv]
    exact (arithCell_add_left_iff h c cv hcv _ _).symm
  · rename_i x c
    obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (Scalar.ofLit_int_isSome (α := α) c)
    rw [evalExpr_stripInjectiveKey_eq_iff h db S₁ S₂ x]
    simp only [evalExpr, hcv]
    exact (arithCell_sub_right_iff h c cv hcv _ _).symm
  · exact Iff.rfl

/-- `stripInjectiveKey` preserves `isNone` (NULL-ness) on every stack. -/
theorem evalExpr_stripInjectiveKey_isSome (h : AffineInjLaws α) (db : Tables α)
    (S : Stack α) (e : Expr) :
    (evalExpr db S [] (stripInjectiveKey e)).isSome = (evalExpr db S [] e).isSome := by
  unfold stripInjectiveKey
  split
  · rename_i x c
    obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (Scalar.ofLit_int_isSome (α := α) c)
    rw [evalExpr_stripInjectiveKey_isSome h db S x]
    simp only [evalExpr, hcv]
    cases evalExpr db S [] x with
    | none => simp [arithCell]
    | some v => simp [arithCell, h.add_right_total v c cv hcv]
  · rename_i c x _
    obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (Scalar.ofLit_int_isSome (α := α) c)
    rw [evalExpr_stripInjectiveKey_isSome h db S x]
    simp only [evalExpr, hcv]
    cases evalExpr db S [] x with
    | none => simp [arithCell]
    | some v => simp [arithCell, h.add_left_total v c cv hcv]
  · rename_i x c
    obtain ⟨cv, hcv⟩ := Option.isSome_iff_exists.mp (Scalar.ofLit_int_isSome (α := α) c)
    rw [evalExpr_stripInjectiveKey_isSome h db S x]
    simp only [evalExpr, hcv]
    cases evalExpr db S [] x with
    | none => simp [arithCell]
    | some v => simp [arithCell, h.sub_right_total v c cv hcv]
  · rfl

private theorem evalKeys_stripInjectiveKey_eq_iff (h : AffineInjLaws α) (db : Tables α)
    (S₁ S₂ : Stack α) :
    ∀ ks : List Expr,
      evalKeys db S₁ (ks.map stripInjectiveKey) = evalKeys db S₂ (ks.map stripInjectiveKey) ↔
        evalKeys db S₁ ks = evalKeys db S₂ ks
  | [] => Iff.rfl
  | k :: ks => by
    simp only [List.map_cons, evalKeys, List.cons.injEq]
    exact and_congr (evalExpr_stripInjectiveKey_eq_iff h db S₁ S₂ k)
      (evalKeys_stripInjectiveKey_eq_iff h db S₁ S₂ ks)

private theorem injectiveKeyElimSelect_sound (h : AffineInjLaws α) (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (injectiveKeyElimSelect S.length q) = evalSelect db S q
  | .mk d items froms filter none ord off lim => rfl
  | .mk d items froms filter (some []) ord off lim => rfl
  | .mk d items froms filter (some (k :: ks)) ord off lim => by
    simp only [injectiveKeyElimSelect, evalSelect, List.map_cons]
    have hgrp :
        groupBy (fun lv => evalKeys db (S ++ [lv]) (stripInjectiveKey k :: ks.map stripInjectiveKey))
          ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) =
        groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks))
          ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply groupBy_equiv
      intro x y
      exact evalKeys_stripInjectiveKey_eq_iff h db (S ++ [x]) (S ++ [y]) (k :: ks)
    rw [hgrp]
  | .unionAll .. => rfl

/-- **`injectiveKeyElim_sound`** (`agg.injective-key-elim`): stripping injective affine wrappers
from `GROUP BY` keys preserves `evalQuery`. -/
theorem injectiveKeyElim_sound (h : AffineInjLaws α) (db : Tables α) (q : Query) :
    evalQuery db (injectiveKeyElim q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (injectiveKeyElimSelect_sound h db) [] q

private theorem uniqueBy_id_map_length {γ : Type}
    (f : γ → Option α) :
    ∀ xs : List γ,
      (uniqueBy id ((xs.map f).filterMap id)).length =
        (uniqueBy f (xs.filter fun x => (f x).isSome)).length
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filterMap_cons, id_eq, List.filter_cons]
    cases hfx : f x with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact uniqueBy_id_map_length f xs
    | some v =>
      simp only [Option.isSome_some, ↓reduceIte, uniqueBy, id_eq]
      have hany :
          ((xs.map f).filterMap id).any (fun y => decide (y = v)) =
            (xs.filter fun z => (f z).isSome).any (fun y => decide (f y = f x)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, decide_eq_true_eq, List.mem_filterMap, List.mem_map,
          List.mem_filter, id_eq, hfx]
        constructor
        · rintro ⟨w, ⟨_, ⟨y, hy, rfl⟩, hw⟩, rfl⟩
          exact ⟨y, ⟨hy, by rw [hw]; rfl⟩, hw⟩
        · rintro ⟨y, ⟨hy, _⟩, hfy⟩
          exact ⟨v, ⟨some v, ⟨y, hy, hfy⟩, rfl⟩, rfl⟩
      simp only [hany]
      split
      · exact uniqueBy_id_map_length f xs
      · simp only [List.length_cons, uniqueBy_id_map_length f xs]

/-- **`countDistinct_stripInjectiveKey`**: `COUNT(DISTINCT e)` has the exact same cardinality
as `COUNT(DISTINCT (stripInjectiveKey e))` under `AffineInjLaws α`. -/
theorem countDistinct_stripInjectiveKey (h : AffineInjLaws α) (db : Tables α)
    (S : Stack α) (grp : List (Level α)) (e : Expr) :
    aggCells .countDistinct (grp.map fun lv => evalExpr db (S ++ [lv]) [] (stripInjectiveKey e)) =
      aggCells .countDistinct (grp.map fun lv => evalExpr db (S ++ [lv]) [] e) := by
  simp only [aggCells]
  congr 2
  rw [uniqueBy_id_map_length, uniqueBy_id_map_length]
  have hfilt :
      (grp.filter fun lv => (evalExpr db (S ++ [lv]) [] (stripInjectiveKey e)).isSome) =
        (grp.filter fun lv => (evalExpr db (S ++ [lv]) [] e).isSome) :=
    List.filter_congr fun lv _ => evalExpr_stripInjectiveKey_isSome h db (S ++ [lv]) e
  rw [hfilt]
  congr 1
  exact uniqueBy_equiv _ _ (fun x y => evalExpr_stripInjectiveKey_eq_iff h db (S ++ [x]) (S ++ [y]) e) _

end InjectiveKeyElimSound

/-! ## Pass 6: `percentileFusion` (`agg.percentile-fusion`) -/

section PercentileFusion

/-- Nearest-rank index for percentile `p` (0..100) over `n` sorted elements. -/
def nearestRankIdx (p : Nat) (n : Nat) : Nat :=
  (p * (n - 1)) / 100

/-- Evaluate a single percentile/quantile given comparator `lt` and rank function `rankFn`. -/
def evalPercentile {α : Type} (lt : α → α → Bool) (rankFn : Nat → Nat) (xs : List α) : Option α :=
  let sorted := sortBy lt xs
  sorted[rankFn sorted.length]?

/-- **`percentileFusion`** (`agg.percentile-fusion`): sorts `xs` once and extracts all
requested percentiles `rankFns` from the single sorted pass. -/
def percentileFusion {α : Type} (lt : α → α → Bool) (rankFns : List (Nat → Nat)) (xs : List α) :
    List (Option α) :=
  let sorted := sortBy lt xs
  rankFns.map fun r => sorted[r sorted.length]?

/-- Evaluate a single percentile over nullable SQL cells (ignoring `NULL`s, ordered by
`Scalar.order`). -/
def evalPercentileNullable {α : Type} [Scalar α] (rankFn : Nat → Nat) (cells : List (Option α)) :
    Option α :=
  evalPercentile (fun a b => Scalar.order a b == .lt) rankFn (cells.filterMap id)

/-- Fused multi-percentile evaluation over nullable SQL cells in a single sort pass. -/
def percentileFusionNullable {α : Type} [Scalar α] (rankFns : List (Nat → Nat))
    (cells : List (Option α)) : List (Option α) :=
  percentileFusion (fun a b => Scalar.order a b == .lt) rankFns (cells.filterMap id)

theorem percentileFusion_length {α : Type} (lt : α → α → Bool)
    (rankFns : List (Nat → Nat)) (xs : List α) :
    (percentileFusion lt rankFns xs).length = rankFns.length := by
  simp [percentileFusion]

/-- **`percentileFusion_sound`** (`agg.percentile-fusion`): computing multiple percentiles
in one sort pass equals computing each percentile independently. -/
theorem percentileFusion_sound {α : Type} (lt : α → α → Bool)
    (rankFns : List (Nat → Nat)) (xs : List α) :
    percentileFusion lt rankFns xs = rankFns.map fun r => evalPercentile lt r xs := by
  rfl

/-- **`percentileFusionNullable_sound`**: nullable-cell specialization of `percentileFusion_sound`. -/
theorem percentileFusionNullable_sound {α : Type} [Scalar α]
    (rankFns : List (Nat → Nat)) (cells : List (Option α)) :
    percentileFusionNullable rankFns cells =
      rankFns.map fun r => evalPercentileNullable r cells := by
  rfl

end PercentileFusion

/-! ## Combined AST Entry Point (`aggAdvancedPasses`) -/

/-- **`aggAdvancedPasses`**: combined AST optimization entry point applying
`injectiveKeyElim` (`agg.injective-key-elim`) followed by `groupByReorder` (`agg.groupby-reorder`)
on `Sql.Select`. -/
def aggAdvancedPasses (q : Query) : Query :=
  groupByReorder (injectiveKeyElim q)

theorem aggAdvancedPasses_outputNames (q : Query) :
    (aggAdvancedPasses q).outputNames = q.outputNames := by
  simp [aggAdvancedPasses, groupByReorder_outputNames, injectiveKeyElim_outputNames]

theorem aggAdvancedPasses_sound {α : Type} [Scalar α] [DecidableEq α]
    (h : AffineInjLaws α) (db : Tables α) (q : Query) :
    evalQuery db (aggAdvancedPasses q) = evalQuery db q := by
  rw [aggAdvancedPasses, groupByReorder_sound, injectiveKeyElim_sound h]

end CypherLean.Sql
