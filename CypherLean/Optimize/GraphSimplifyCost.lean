import CypherLean.Statistics
import CypherLean.Optimize.JoinOrder

/-!
# Join-Graph Simplification and Extended-Statistics Cardinality Estimation

This module implements and formally verifies two optimizer components:

1. **`order.graph-simplify` (Neumann 2009 Hypergraph / Join-Graph Simplification)**:
   - `JoinGraph`: undirected join graph over base relations `0 .. numNodes - 1` with
     per-node cardinality weights and per-edge join selectivities.
   - `simplifyJoinGraph`: iteratively merges/locks the lowest-cost neighboring join pair
     into a supernode until at most `max 1 maxSubgraphs` supernodes remain.
   - `simplifyJoinGraph_perm`: proves that the flattened node ordering is always a valid
     permutation of `List.range g.numNodes`, regardless of the heuristic cost weights.
   - `simplifiedJoinChooser` / `simplifiedJoinChooserExtended`: plugs directly into
     `JoinChooser`, `joinOrderExists`, `joinOrderTop`, and `joinOrderCount`, inheriting
     `joinOrderExists_sound`, `joinOrderTop_answers`, and `joinOrderCount_sound`.

2. **`cost.extended-stats` & `order.cardinality`**:
   - `MultiColStat` and `ExtendedStats`: multi-column NDV and functional-dependency
     statistics layered on top of `Statistics`.
   - `estimateConjunctSelectivity`: uses correlated `1 / ndv` when a `MultiColStat`
     covers a subset of equality-filtered columns instead of the naive independence
     product `∏ (1 / ndv_i)`.
   - `estimateJoinCard`: estimates equi-join output cardinality using multi-column NDV
     when available.
   - Exact rational/denominator counterparts (`RatSel`, `estimateConjunctDenom`,
     `estimateConjunctSelectivityRat`, `estimateJoinCardDenom`) with zero-`sorry` proofs
     of selectivity bounds `(0, 1]`, monotonicity, and `correlated ≥ independence`
     whenever `multiCol.ndv ≤ ∏ single.ndv`.
-/

namespace CypherLean.Sql

open CypherLean

/-! ## Part 1: Extended Statistics & Correlated Cardinality Estimation -/

/-- Multi-column correlation / functional-dependency statistic for a table.
`ndv` is the joint number of distinct value tuples across `cols`.
`fdStrength` (in `[0.0, 1.0]`) records functional-dependency strength when `ndv = 0`. -/
structure MultiColStat where
  table : String
  cols : List String
  ndv : Nat
  fdStrength : Float := 0.0
  deriving Repr, Inhabited

/-- Table and relationship statistics extended with multi-column correlation statistics. -/
structure ExtendedStats where
  base : Statistics
  multiCol : List MultiColStat := []
  deriving Repr

/-- Exact positive rational selectivity `num / den` representing a value in `(0, 1]`. -/
structure RatSel where
  num : Nat
  den : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Exact rational comparison `a ≤ b` for positive-denominator `RatSel` values:
`a.num / a.den ≤ b.num / b.den ↔ a.num * b.den ≤ b.num * a.den`. -/
def RatSel.le (a b : RatSel) : Prop :=
  a.num * b.den ≤ b.num * a.den

/-- Single-column NDV lookup from `Statistics`, defaulting to `10` (matching the
`0.1` default equality selectivity in `ColumnStats.selectivityEq`) and clamped to `≥ 1`. -/
def gscSingleColNdv (st : Statistics) (table col : String) : Nat :=
  match (st.table? table).bind (·.column? col) |>.bind (·.distinct) with
  | some d => max 1 d
  | none => 10

theorem gscSingleColNdv_pos (st : Statistics) (table col : String) :
    1 ≤ gscSingleColNdv st table col := by
  unfold gscSingleColNdv
  cases (st.table? table).bind (·.column? col) |>.bind (·.distinct) with
  | none => decide
  | some d => exact Nat.le_max_left 1 d

/-- Independence-assumption denominator `∏_{c ∈ cols} ndv(table.c)` for equality conjuncts. -/
def indepConjunctDenom (st : Statistics) (table : String) : List String → Nat
  | [] => 1
  | c :: cs => gscSingleColNdv st table c * indepConjunctDenom st table cs

theorem indepConjunctDenom_pos (st : Statistics) (table : String) :
    ∀ cols : List String, 1 ≤ indepConjunctDenom st table cols
  | [] => Nat.le_refl 1
  | c :: cs => by
    simp only [indepConjunctDenom]
    have h1 := gscSingleColNdv_pos st table c
    have h2 := indepConjunctDenom_pos st table cs
    exact Nat.mul_le_mul h1 h2

theorem indepConjunctDenom_append (st : Statistics) (table : String) :
    ∀ xs ys : List String,
      indepConjunctDenom st table (xs ++ ys) =
        indepConjunctDenom st table xs * indepConjunctDenom st table ys
  | [], ys => by simp [indepConjunctDenom]
  | x :: xs, ys => by
    simp only [List.cons_append, indepConjunctDenom, indepConjunctDenom_append st table xs ys,
      Nat.mul_assoc]

theorem indepConjunctDenom_perm (st : Statistics) (table : String) {xs ys : List String}
    (h : xs.Perm ys) :
    indepConjunctDenom st table xs = indepConjunctDenom st table ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [indepConjunctDenom, ih]
  | swap x y l =>
    simp only [indepConjunctDenom]
    rw [← Nat.mul_assoc, Nat.mul_comm (gscSingleColNdv st table y), Nat.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem indepConjunctDenom_mono (st : Statistics) (table : String) (c : String)
    (cols : List String) :
    indepConjunctDenom st table cols ≤ indepConjunctDenom st table (c :: cols) := by
  simp only [indepConjunctDenom]
  have h1 := gscSingleColNdv_pos st table c
  simpa [Nat.one_mul] using Nat.mul_le_mul_right (indepConjunctDenom st table cols) h1

private theorem gscPerm_filter_partition {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.Perm (xs.filter p ++ xs.filter (fun x => !p x))
  | [] => .nil
  | x :: xs => by
    have ih := gscPerm_filter_partition p xs
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons x).trans (List.perm_middle.symm)
    · simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons x

/-- Predicate checking whether a `MultiColStat` entry applies to `(table, eqCols)` with a
positive joint NDV and covers at least one column in `eqCols`. -/
def gscCoversMultiCol (table : String) (eqCols : List String) (m : MultiColStat) : Bool :=
  m.table == table && !m.cols.isEmpty && m.ndv > 0 && m.cols.all (eqCols.contains ·)

/-- Pick the best covering `MultiColStat` for `(table, eqCols)`, preferring the entry
that covers the largest number of columns in `eqCols` (breaking ties by smaller `ndv`). -/
private def gscBestMultiCol? (es : ExtendedStats) (table : String) (eqCols : List String) :
    Option MultiColStat :=
  let cands := es.multiCol.filter (gscCoversMultiCol table eqCols)
  cands.foldl (fun best m =>
    match best with
    | none => some m
    | some b =>
      let covM := (eqCols.filter (fun c => m.cols.contains c)).length
      let covB := (eqCols.filter (fun c => b.cols.contains c)).length
      if covM > covB || (covM == covB && m.ndv < b.ndv) then some m else some b) none

private theorem gscBestMultiCol?_mem_and_covers (es : ExtendedStats) (table : String)
    (eqCols : List String) (m : MultiColStat)
    (h : gscBestMultiCol? es table eqCols = some m) :
    m ∈ es.multiCol ∧ gscCoversMultiCol table eqCols m = true := by
  unfold gscBestMultiCol? at h
  have hfold : ∀ (xs : List MultiColStat) (acc : Option MultiColStat),
      (∀ b, acc = some b → b ∈ es.multiCol ∧ gscCoversMultiCol table eqCols b = true) →
      (∀ x ∈ xs, x ∈ es.multiCol ∧ gscCoversMultiCol table eqCols x = true) →
      ∀ r, xs.foldl (fun best m =>
        match best with
        | none => some m
        | some b =>
          let covM := (eqCols.filter (fun c => m.cols.contains c)).length
          let covB := (eqCols.filter (fun c => b.cols.contains c)).length
          if covM > covB || (covM == covB && m.ndv < b.ndv) then some m else some b) acc = some r →
      r ∈ es.multiCol ∧ gscCoversMultiCol table eqCols r = true := by
    intro xs
    induction xs with
    | nil =>
      intro acc hacc _ r hr
      exact hacc r hr
    | cons x xs ih =>
      intro acc hacc hxs r hr
      simp only [List.foldl_cons] at hr
      apply ih _ _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) r hr
      intro b hb
      cases acc with
      | none =>
        simp only [Option.some.injEq] at hb
        subst hb
        exact hxs x (List.mem_cons_self ..)
      | some a =>
        simp only at hb
        split at hb
        · simp only [Option.some.injEq] at hb
          subst hb
          exact hxs x (List.mem_cons_self ..)
        · simp only [Option.some.injEq] at hb
          subst hb
          exact hacc a rfl
  exact hfold (es.multiCol.filter (gscCoversMultiCol table eqCols)) none
    (fun _ hc => by cases hc)
    (fun x hx => List.mem_filter.mp hx)
    m h

/-- Exact effective denominator for equality conjuncts `eqCols` on `table`.
When a `MultiColStat` entry covers a subset of `eqCols`, uses its joint `ndv` for the
covered columns and multiplies by the single-column NDVs of the uncovered columns. -/
def estimateConjunctDenom (es : ExtendedStats) (table : String) (eqCols : List String) : Nat :=
  match gscBestMultiCol? es table eqCols with
  | some m =>
    let uncovered := eqCols.filter (fun c => !m.cols.contains c)
    max 1 m.ndv * indepConjunctDenom es.base table uncovered
  | none =>
    indepConjunctDenom es.base table eqCols

theorem estimateConjunctDenom_pos (es : ExtendedStats) (table : String) (eqCols : List String) :
    1 ≤ estimateConjunctDenom es table eqCols := by
  unfold estimateConjunctDenom
  cases gscBestMultiCol? es table eqCols with
  | none => exact indepConjunctDenom_pos es.base table eqCols
  | some m =>
    have h1 : 1 ≤ max 1 m.ndv := Nat.le_max_left 1 m.ndv
    have h2 := indepConjunctDenom_pos es.base table (eqCols.filter (fun c => !m.cols.contains c))
    exact Nat.mul_le_mul h1 h2

/-- Exact rational selectivity `1 / estimateConjunctDenom`. -/
def estimateConjunctSelectivityRat (es : ExtendedStats) (table : String)
    (eqCols : List String) : RatSel :=
  ⟨1, estimateConjunctDenom es table eqCols⟩

/-- Exact rational independence selectivity `1 / indepConjunctDenom`. -/
def indepConjunctSelectivityRat (st : Statistics) (table : String)
    (eqCols : List String) : RatSel :=
  ⟨1, indepConjunctDenom st table eqCols⟩

/-- **Selectivity bounds**: the rational selectivity estimate is strictly in `(0, 1]`,
i.e., `0 < num` and `num ≤ den`. -/
theorem estimateSelectivity_bounds (es : ExtendedStats) (table : String) (eqCols : List String) :
    0 < (estimateConjunctSelectivityRat es table eqCols).num ∧
    (estimateConjunctSelectivityRat es table eqCols).num ≤
      (estimateConjunctSelectivityRat es table eqCols).den :=
  ⟨Nat.zero_lt_one, estimateConjunctDenom_pos es table eqCols⟩

/-- When every covering `MultiColStat` entry has `m.ndv` bounded above by the independence
product of single-column NDVs on the covered columns, the correlated denominator is at most
the independence denominator. -/
theorem estimateConjunctDenom_le_indep (es : ExtendedStats) (table : String)
    (eqCols : List String)
    (hCorr : ∀ m ∈ es.multiCol, gscCoversMultiCol table eqCols m = true →
      m.ndv ≤ indepConjunctDenom es.base table (eqCols.filter (fun c => m.cols.contains c))) :
    estimateConjunctDenom es table eqCols ≤ indepConjunctDenom es.base table eqCols := by
  unfold estimateConjunctDenom
  cases hbest : gscBestMultiCol? es table eqCols with
  | none => exact Nat.le_refl _
  | some m =>
    obtain ⟨hmem, hcov⟩ := gscBestMultiCol?_mem_and_covers es table eqCols m hbest
    have hndv := hCorr m hmem hcov
    have hcov_pos := indepConjunctDenom_pos es.base table (eqCols.filter (fun c => m.cols.contains c))
    have hmax : max 1 m.ndv ≤ indepConjunctDenom es.base table (eqCols.filter (fun c => m.cols.contains c)) :=
      Nat.max_le.mpr ⟨hcov_pos, hndv⟩
    have hpart := gscPerm_filter_partition (fun c => m.cols.contains c) eqCols
    have hsplit : indepConjunctDenom es.base table eqCols =
        indepConjunctDenom es.base table (eqCols.filter (fun c => m.cols.contains c)) *
        indepConjunctDenom es.base table (eqCols.filter (fun c => !m.cols.contains c)) := by
      rw [indepConjunctDenom_perm es.base table hpart, indepConjunctDenom_append]
    rw [hsplit]
    exact Nat.mul_le_mul_right _ hmax

/-- **Correlated ≥ Independence**: whenever covering `MultiColStat` entries satisfy
`multiCol.ndv ≤ ∏ single.ndv`, the correlated selectivity estimate is at least the naive
independence product (preventing severe under-estimation on correlated columns). -/
theorem estimateSelectivity_correlated_ge_indep (es : ExtendedStats) (table : String)
    (eqCols : List String)
    (hCorr : ∀ m ∈ es.multiCol, gscCoversMultiCol table eqCols m = true →
      m.ndv ≤ indepConjunctDenom es.base table (eqCols.filter (fun c => m.cols.contains c))) :
    RatSel.le (indepConjunctSelectivityRat es.base table eqCols)
              (estimateConjunctSelectivityRat es table eqCols) := by
  simp only [RatSel.le, indepConjunctSelectivityRat, estimateConjunctSelectivityRat, Nat.one_mul]
  exact estimateConjunctDenom_le_indep es table eqCols hCorr

/-- Floating-point equality conjunct selectivity `estimateConjunctSelectivity` in `(0, 1]`.
Uses `1.0 / estimateConjunctDenom` when a multi-column NDV covers a subset of `eqCols`
(or no FD-only entry applies); if only an FD-strength entry (`ndv = 0`, `fdStrength > 0`)
covers a subset of `eqCols`, interpolates between the strongest single-column selectivity
and the independence product using `fdStrength`. -/
def estimateConjunctSelectivity (es : ExtendedStats) (table : String)
    (eqCols : List String) : Float :=
  match gscBestMultiCol? es table eqCols with
  | some _ =>
    1.0 / (estimateConjunctDenom es table eqCols).toFloat
  | none =>
    let fdEntry? := es.multiCol.find? fun m =>
      m.table == table && m.cols.length >= 2 && m.ndv == 0 && m.fdStrength > 0.0 &&
        m.cols.all (eqCols.contains ·)
    match fdEntry? with
    | some m =>
      let covered := eqCols.filter (fun c => m.cols.contains c)
      let uncovered := eqCols.filter (fun c => !m.cols.contains c)
      let maxNdv := covered.foldl (fun acc c => max acc (gscSingleColNdv es.base table c)) 1
      let indepCov := indepConjunctDenom es.base table covered
      let f := min 1.0 (max 0.0 m.fdStrength)
      let selCov := f * (1.0 / maxNdv.toFloat) + (1.0 - f) * (1.0 / indepCov.toFloat)
      let selUncov := 1.0 / (indepConjunctDenom es.base table uncovered).toFloat
      min 1.0 (max 0.0 (selCov * selUncov))
    | none =>
      1.0 / (estimateConjunctDenom es table eqCols).toFloat

/-- Exact effective join-key denominator for an equi-join on `joinCols`:
`max (estimateConjunctDenom left) (estimateConjunctDenom right)` (Selinger containment
assumption generalized to multi-column correlated keys). -/
def estimateJoinCardDenom (es : ExtendedStats) (leftTable rightTable : String)
    (joinCols : List (String × String)) : Nat :=
  match joinCols with
  | [] => 1
  | _ =>
    let leftNdv := estimateConjunctDenom es leftTable (joinCols.map Prod.fst)
    let rightNdv := estimateConjunctDenom es rightTable (joinCols.map Prod.snd)
    max leftNdv rightNdv

/-- Independence join-key denominator without multi-column statistics. -/
def indepJoinCardDenom (st : Statistics) (leftTable rightTable : String)
    (joinCols : List (String × String)) : Nat :=
  match joinCols with
  | [] => 1
  | _ =>
    let leftNdv := indepConjunctDenom st leftTable (joinCols.map Prod.fst)
    let rightNdv := indepConjunctDenom st rightTable (joinCols.map Prod.snd)
    max leftNdv rightNdv

theorem estimateJoinCardDenom_pos (es : ExtendedStats) (leftTable rightTable : String)
    (joinCols : List (String × String)) :
    1 ≤ estimateJoinCardDenom es leftTable rightTable joinCols := by
  unfold estimateJoinCardDenom
  cases joinCols with
  | nil => exact Nat.le_refl 1
  | cons p ps =>
    exact Nat.le_trans (estimateConjunctDenom_pos es leftTable ((p :: ps).map Prod.fst))
      (Nat.le_max_left _ _)

theorem estimateJoinCardDenom_ge_left (es : ExtendedStats) (leftTable rightTable : String)
    (joinCols : List (String × String)) :
    estimateConjunctDenom es leftTable (joinCols.map Prod.fst) ≤
      estimateJoinCardDenom es leftTable rightTable joinCols := by
  cases joinCols with
  | nil =>
    have h : estimateConjunctDenom es leftTable [] = 1 := by
      unfold estimateConjunctDenom gscBestMultiCol?
      have hnil : es.multiCol.filter (gscCoversMultiCol leftTable []) = [] := by
        induction es.multiCol with
        | nil => rfl
        | cons m ms ih =>
          have hf : gscCoversMultiCol leftTable [] m = false := by
            unfold gscCoversMultiCol
            cases hm : m.cols with
            | nil => simp
            | cons c cs => simp
          simp [List.filter_cons, hf, ih]
      simp [hnil, indepConjunctDenom]
    simp [estimateJoinCardDenom, h]
  | cons p ps =>
    exact Nat.le_max_left _ _

theorem estimateJoinCardDenom_ge_right (es : ExtendedStats) (leftTable rightTable : String)
    (joinCols : List (String × String)) :
    estimateConjunctDenom es rightTable (joinCols.map Prod.snd) ≤
      estimateJoinCardDenom es leftTable rightTable joinCols := by
  cases joinCols with
  | nil =>
    have h : estimateConjunctDenom es rightTable [] = 1 := by
      unfold estimateConjunctDenom gscBestMultiCol?
      have hnil : es.multiCol.filter (gscCoversMultiCol rightTable []) = [] := by
        induction es.multiCol with
        | nil => rfl
        | cons m ms ih =>
          have hf : gscCoversMultiCol rightTable [] m = false := by
            unfold gscCoversMultiCol
            cases hm : m.cols with
            | nil => simp
            | cons c cs => simp
          simp [List.filter_cons, hf, ih]
      simp [hnil, indepConjunctDenom]
    simp [estimateJoinCardDenom, h]
  | cons p ps =>
    exact Nat.le_max_right _ _

/-- When multi-column NDVs on both sides are bounded by the independence products of their
single-column NDVs, the correlated join denominator is `≤` the independence join denominator
(so the correlated join cardinality estimate is `≥` the independence estimate). -/
theorem estimateJoinCardDenom_le_indep (es : ExtendedStats) (leftTable rightTable : String)
    (joinCols : List (String × String))
    (hLeft : ∀ m ∈ es.multiCol, gscCoversMultiCol leftTable (joinCols.map Prod.fst) m = true →
      m.ndv ≤ indepConjunctDenom es.base leftTable
        ((joinCols.map Prod.fst).filter (fun c => m.cols.contains c)))
    (hRight : ∀ m ∈ es.multiCol, gscCoversMultiCol rightTable (joinCols.map Prod.snd) m = true →
      m.ndv ≤ indepConjunctDenom es.base rightTable
        ((joinCols.map Prod.snd).filter (fun c => m.cols.contains c))) :
    estimateJoinCardDenom es leftTable rightTable joinCols ≤
      indepJoinCardDenom es.base leftTable rightTable joinCols := by
  cases joinCols with
  | nil => exact Nat.le_refl 1
  | cons p ps =>
    simp only [estimateJoinCardDenom, indepJoinCardDenom]
    have hl := estimateConjunctDenom_le_indep es leftTable ((p :: ps).map Prod.fst) hLeft
    have hr := estimateConjunctDenom_le_indep es rightTable ((p :: ps).map Prod.snd) hRight
    exact Nat.max_le.mpr ⟨Nat.le_trans hl (Nat.le_max_left _ _),
      Nat.le_trans hr (Nat.le_max_right _ _)⟩

/-- Estimate output cardinality of an equi-join between `leftTable` and `rightTable` on
`joinCols`, using multi-column NDV statistics from `es` when available. -/
def estimateJoinCard (es : ExtendedStats) (leftRows rightRows : Float)
    (leftTable rightTable : String) (joinCols : List (String × String)) : Float :=
  if leftRows <= 0.0 || rightRows <= 0.0 then
    0.0
  else
    let denom := estimateJoinCardDenom es leftTable rightTable joinCols
    (leftRows * rightRows) / denom.toFloat

/-! ## Part 2: Neumann 2009 Join-Graph Simplification (`order.graph-simplify`) -/

/-- An undirected join graph over `numNodes` base relations (`0 .. numNodes - 1`).
- `weights[i]` gives the estimated row count of relation `i` (defaulting to `1000`).
- `edges` lists join predicates `(u, v, sel)` between nodes `u` and `v` with estimated
  selectivity `sel ∈ (0, 1]`. -/
structure JoinGraph where
  numNodes : Nat
  weights : List Nat
  edges : List (Nat × Nat × Float)
  deriving Repr, Inhabited

/-- Internal supernode tracking its locked node order and estimated intermediate cardinality. -/
private structure GscSupernode where
  nodes : List Nat
  estRows : Float

private def gscRemoveAt {α : Type} : Nat → List α → Option (α × List α)
  | _, [] => none
  | 0, x :: xs => some (x, xs)
  | k + 1, x :: xs =>
    match gscRemoveAt k xs with
    | some (y, rest) => some (y, x :: rest)
    | none => none

private theorem gscRemoveAt_perm {α : Type} :
    ∀ (k : Nat) (xs : List α) (y : α) (rest : List α),
      gscRemoveAt k xs = some (y, rest) → xs.Perm (y :: rest)
  | _, [], _, _, h => by simp [gscRemoveAt] at h
  | 0, x :: xs, y, rest, h => by
    simp only [gscRemoveAt, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact List.Perm.refl _
  | k + 1, x :: xs, y, rest, h => by
    simp only [gscRemoveAt] at h
    cases hr : gscRemoveAt k xs with
    | none => simp [hr] at h
    | some p =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := gscRemoveAt_perm k xs p.1 p.2 hr
      exact (ih.cons x).trans (List.Perm.swap p.1 x p.2)

private theorem gscRemoveAt_length {α : Type} (k : Nat) (xs : List α) (y : α) (rest : List α)
    (h : gscRemoveAt k xs = some (y, rest)) : rest.length + 1 = xs.length := by
  have hp := (gscRemoveAt_perm k xs y rest h).length_eq
  simpa using hp.symm

private theorem gscPerm_flatten {α : Type} {l₁ l₂ : List (List α)} (h : l₁.Perm l₂) :
    l₁.flatten.Perm l₂.flatten := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
    simp only [List.flatten_cons]
    exact ih.append_left x
  | swap x y l =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right l.flatten
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem gscFlatten_map_singleton {α : Type} :
    ∀ l : List α, (l.map fun x => [x]).flatten = l
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.flatten_cons, List.singleton_append,
      gscFlatten_map_singleton xs]

/-- Combined selectivity of all join edges crossing between supernodes `a` and `b`,
or `none` if no edge connects them. -/
private def gscCrossingSel (edges : List (Nat × Nat × Float)) (a b : List Nat) : Option Float :=
  let sels := edges.filterMap fun (u, v, sel) =>
    if (a.contains u && b.contains v) || (a.contains v && b.contains u) then
      some (if sel > 0.0 && sel <= 1.0 then sel else 0.1)
    else
      none
  match sels with
  | [] => none
  | s :: ss => some (ss.foldl (· * ·) s)

/-- Find the best pair of supernode indices `(i, j)` with `i < j < sns.length` to merge,
returning `some (i, j, mergedRows)`. Prefers connected pairs with lowest merged cardinality;
falls back to the cheapest disconnected pair if no crossing edges exist. -/
private def gscBestMergePair (edges : List (Nat × Nat × Float)) (sns : List GscSupernode) :
    Option (Nat × Nat × Float) :=
  let n := sns.length
  let rec loopI (i : Nat) (bestConn bestDisc : Option (Nat × Nat × Float)) :
      Option (Nat × Nat × Float) :=
    if i >= n then
      match bestConn with
      | some c => some c
      | none => bestDisc
    else
      let rec loopJ (j : Nat) (bConn bDisc : Option (Nat × Nat × Float)) :
          Option (Nat × Nat × Float) × Option (Nat × Nat × Float) :=
        if j >= n then
          (bConn, bDisc)
        else
          let (bConn', bDisc') :=
            match sns[i]?, sns[j]? with
            | some a, some b =>
              match gscCrossingSel edges a.nodes b.nodes with
              | some sel =>
                let cost := max 1.0 (a.estRows * b.estRows * sel)
                let bConn' := match bConn with
                  | none => some (i, j, cost)
                  | some (_, _, bestCost) => if cost < bestCost then some (i, j, cost) else bConn
                (bConn', bDisc)
              | none =>
                let cost := max 1.0 (a.estRows * b.estRows)
                let bDisc' := match bDisc with
                  | none => some (i, j, cost)
                  | some (_, _, bestCost) => if cost < bestCost then some (i, j, cost) else bDisc
                (bConn, bDisc')
            | _, _ => (bConn, bDisc)
          loopJ (j + 1) bConn' bDisc'
      termination_by n - j
      let (bConn', bDisc') := loopJ (i + 1) bestConn bestDisc
      loopI (i + 1) bConn' bDisc'
  termination_by n - i
  loopI 0 none none

/-- Merge supernodes at indices `i < j` into a single supernode with cardinality `mergedRows`. -/
private def gscMergeAt (i j : Nat) (mergedRows : Float) (sns : List GscSupernode) :
    Option (List GscSupernode) :=
  if i < j then
    match gscRemoveAt j sns with
    | some (b, sns1) =>
      match gscRemoveAt i sns1 with
      | some (a, sns2) =>
        let nodes := if a.estRows <= b.estRows then a.nodes ++ b.nodes else b.nodes ++ a.nodes
        some ({ nodes := nodes, estRows := max 1.0 mergedRows } :: sns2)
      | none => none
    | none => none
  else none

private theorem gscMergeAt_length (i j : Nat) (mr : Float) (sns sns' : List GscSupernode)
    (h : gscMergeAt i j mr sns = some sns') : sns'.length < sns.length := by
  unfold gscMergeAt at h
  split at h
  · cases hrj : gscRemoveAt j sns with
    | none => simp [hrj] at h
    | some pb =>
      simp only [hrj] at h
      cases hri : gscRemoveAt i pb.2 with
      | none => simp [hri] at h
      | some pa =>
        simp only [hri, Option.some.injEq] at h
        subst h
        have hlen1 := gscRemoveAt_length j sns pb.1 pb.2 hrj
        have hlen2 := gscRemoveAt_length i pb.2 pa.1 pa.2 hri
        simp only [List.length_cons]
        omega
  · simp at h

private theorem gscMergeAt_perm (i j : Nat) (mr : Float) (sns sns' : List GscSupernode)
    (h : gscMergeAt i j mr sns = some sns') :
    (sns'.map (·.nodes)).flatten.Perm (sns.map (·.nodes)).flatten := by
  unfold gscMergeAt at h
  split at h
  · cases hrj : gscRemoveAt j sns with
    | none => simp [hrj] at h
    | some pb =>
      simp only [hrj] at h
      cases hri : gscRemoveAt i pb.2 with
      | none => simp [hri] at h
      | some pa =>
        simp only [hri, Option.some.injEq] at h
        subst h
        have hpj : sns.Perm (pb.1 :: pb.2) := gscRemoveAt_perm j sns pb.1 pb.2 hrj
        have hpi : pb.2.Perm (pa.1 :: pa.2) := gscRemoveAt_perm i pb.2 pa.1 pa.2 hri
        have hperm : sns.Perm (pb.1 :: pa.1 :: pa.2) := hpj.trans (hpi.cons pb.1)
        have hflat : (sns.map (·.nodes)).flatten.Perm
            (pb.1.nodes ++ pa.1.nodes ++ (pa.2.map (·.nodes)).flatten) := by
          have := gscPerm_flatten (hperm.map (·.nodes))
          simpa [List.flatten_cons, List.append_assoc] using this
        refine ?_
        simp only [List.map_cons, List.flatten_cons]
        split
        · exact (List.perm_append_comm.append_right _).trans hflat.symm
        · exact hflat.symm
  · simp at h

/-- Perform one simplification step merging two supernodes. -/
private def gscStepMerge (edges : List (Nat × Nat × Float)) (sns : List GscSupernode) :
    List GscSupernode :=
  match gscBestMergePair edges sns with
  | some (i, j, mergedRows) =>
    match gscMergeAt i j mergedRows sns with
    | some sns' => sns'
    | none =>
      match sns with
      | a :: b :: rest =>
        let nodes := if a.estRows <= b.estRows then a.nodes ++ b.nodes else b.nodes ++ a.nodes
        { nodes := nodes, estRows := max 1.0 (a.estRows * b.estRows) } :: rest
      | _ => sns
  | none =>
    match sns with
    | a :: b :: rest =>
      let nodes := if a.estRows <= b.estRows then a.nodes ++ b.nodes else b.nodes ++ a.nodes
      { nodes := nodes, estRows := max 1.0 (a.estRows * b.estRows) } :: rest
    | _ => sns

private theorem gscStepMerge_length (edges : List (Nat × Nat × Float)) (sns : List GscSupernode)
    (h : 2 ≤ sns.length) : (gscStepMerge edges sns).length < sns.length := by
  unfold gscStepMerge
  cases gscBestMergePair edges sns with
  | none =>
    cases sns with
    | nil => simp at h
    | cons a rest =>
      cases rest with
      | nil => simp at h
      | cons b rest' => simp
  | some p =>
    rcases p with ⟨i, j, mr⟩
    simp only
    cases hm : gscMergeAt i j mr sns with
    | some sns' => exact gscMergeAt_length i j mr sns sns' hm
    | none =>
      cases sns with
      | nil => simp at h
      | cons a rest =>
        cases rest with
        | nil => simp at h
        | cons b rest' => simp

private theorem gscStepMerge_perm (edges : List (Nat × Nat × Float)) (sns : List GscSupernode) :
    ((gscStepMerge edges sns).map (·.nodes)).flatten.Perm (sns.map (·.nodes)).flatten := by
  have hfallback : ∀ s : List GscSupernode,
      ((match s with
        | a :: b :: rest =>
          let nodes := if a.estRows <= b.estRows then a.nodes ++ b.nodes else b.nodes ++ a.nodes
          GscSupernode.mk nodes (max 1.0 (a.estRows * b.estRows)) :: rest
        | _ => s).map GscSupernode.nodes).flatten.Perm (s.map GscSupernode.nodes).flatten := by
    intro s
    cases s with
    | nil => exact .nil
    | cons a rest =>
      cases rest with
      | nil => exact .refl _
      | cons b rest' =>
        simp only [List.map_cons, List.flatten_cons]
        split
        · rw [List.append_assoc]
        · rw [← List.append_assoc]
          exact List.perm_append_comm.append_right _
  unfold gscStepMerge
  cases gscBestMergePair edges sns with
  | none => exact hfallback sns
  | some p =>
    rcases p with ⟨i, j, mr⟩
    simp only
    cases hm : gscMergeAt i j mr sns with
    | some sns' => exact gscMergeAt_perm i j mr sns sns' hm
    | none => exact hfallback sns

private def gscSimplifyLoop (maxSubgraphs : Nat) (edges : List (Nat × Nat × Float))
    (sns : List GscSupernode) : List GscSupernode :=
  if _h : sns.length > max 1 maxSubgraphs then
    gscSimplifyLoop maxSubgraphs edges (gscStepMerge edges sns)
  else
    sns
termination_by sns.length
decreasing_by
  simp_wf
  exact gscStepMerge_length edges sns (by omega)

private theorem gscSimplifyLoop_perm (maxSubgraphs : Nat) (edges : List (Nat × Nat × Float))
    (sns : List GscSupernode) :
    ((gscSimplifyLoop maxSubgraphs edges sns).map (·.nodes)).flatten.Perm
      (sns.map (·.nodes)).flatten := by
  unfold gscSimplifyLoop
  split
  · rename_i h
    have ih := gscSimplifyLoop_perm maxSubgraphs edges (gscStepMerge edges sns)
    exact ih.trans (gscStepMerge_perm edges sns)
  · exact .refl _
termination_by sns.length
decreasing_by
  simp_wf
  exact gscStepMerge_length edges sns (by omega)

private theorem gscSimplifyLoop_length_le (maxSubgraphs : Nat) (edges : List (Nat × Nat × Float))
    (sns : List GscSupernode) :
    (gscSimplifyLoop maxSubgraphs edges sns).length ≤ max 1 maxSubgraphs := by
  unfold gscSimplifyLoop
  split
  · rename_i h
    exact gscSimplifyLoop_length_le maxSubgraphs edges (gscStepMerge edges sns)
  · omega
termination_by sns.length
decreasing_by
  simp_wf
  exact gscStepMerge_length edges sns (by omega)

private def gscInitSupernodes (g : JoinGraph) : List GscSupernode :=
  (List.range g.numNodes).map fun i =>
    let w := match g.weights[i]? with
      | some n => max 1 n
      | none => 1000
    { nodes := [i], estRows := w.toFloat }

private theorem gscInitSupernodes_flatten (g : JoinGraph) :
    ((gscInitSupernodes g).map (·.nodes)).flatten = List.range g.numNodes := by
  simp only [gscInitSupernodes, List.map_map, Function.comp_def]
  exact gscFlatten_map_singleton (List.range g.numNodes)

/-- **Neumann 2009 Join-Graph Simplification (`order.graph-simplify`)**:
iteratively merges/locks the lowest-cost neighboring join pair `(u, v)` into a supernode
whenever the number of active supernodes exceeds `max 1 maxSubgraphs`, returning the
simplified list of supernodes (each a locked join order of base relation indices). -/
def simplifyJoinGraph (maxSubgraphs : Nat) (g : JoinGraph) : List (List Nat) :=
  (gscSimplifyLoop maxSubgraphs g.edges (gscInitSupernodes g)).map (·.nodes)

/-- The flattened node order produced by `simplifyJoinGraph` is always a valid permutation
of `List.range g.numNodes`. -/
theorem simplifyJoinGraph_perm (maxSubgraphs : Nat) (g : JoinGraph) :
    (simplifyJoinGraph maxSubgraphs g).flatten.Perm (List.range g.numNodes) := by
  unfold simplifyJoinGraph
  have h := gscSimplifyLoop_perm maxSubgraphs g.edges (gscInitSupernodes g)
  rw [gscInitSupernodes_flatten] at h
  exact h

/-- `simplifyJoinGraph` reduces the join graph to at most `max 1 maxSubgraphs` supernodes. -/
theorem simplifyJoinGraph_length_le (maxSubgraphs : Nat) (g : JoinGraph) :
    (simplifyJoinGraph maxSubgraphs g).length ≤ max 1 maxSubgraphs := by
  simp only [simplifyJoinGraph, List.length_map]
  exact gscSimplifyLoop_length_le maxSubgraphs g.edges (gscInitSupernodes g)

/-! ## Part 3: Integration with `JoinChooser` -/

/-- Flatten top-level `AND` conjuncts from a `WHERE` filter list. -/
private def gscFlatConjuncts : Expr → List Expr
  | .and a b => gscFlatConjuncts a ++ gscFlatConjuncts b
  | e => [e]

/-- Extract single-table equality filter columns `(tablePos, colName)` at level `lvl`. -/
private def gscSingleTableEqs (lvl numTables : Nat) (filter : List Expr) : List (Nat × String) :=
  (filter.flatMap gscFlatConjuncts).filterMap fun
    | .cmp .eq (.col l p c) (.lit _) => if l == lvl && p < numTables then some (p, c) else none
    | .cmp .eq (.lit _) (.col l p c) => if l == lvl && p < numTables then some (p, c) else none
    | _ => none

/-- Extract two-table equi-join predicates `(p1, p2, c1, c2)` with `p1 < p2` at level `lvl`. -/
private def gscJoinEqs (lvl numTables : Nat) (filter : List Expr) :
    List (Nat × Nat × String × String) :=
  (filter.flatMap gscFlatConjuncts).filterMap fun
    | .cmp .eq (.col l1 p1 c1) (.col l2 p2 c2) =>
      if l1 == lvl && l2 == lvl && p1 < numTables && p2 < numTables && p1 != p2 then
        if p1 < p2 then some (p1, p2, c1, c2) else some (p2, p1, c2, c1)
      else none
    | _ => none

/-- Build a `JoinGraph` from a `JoinSite` and `ExtendedStats`, using multi-column NDV
statistics for both single-table equality conjuncts and multi-column join keys. -/
def gscBuildJoinGraph (es : ExtendedStats) (site : JoinSite) : JoinGraph :=
  let n := site.tables.length
  let singleEqs := gscSingleTableEqs site.lvl n site.filter
  let weights : List Nat := (List.range n).map fun i =>
    let tbl := site.tables[i]?.getD ""
    let baseRows := ((es.base.table? tbl).bind (·.rows)).getD 1000
    let eqCols := singleEqs.filterMap fun (p, c) => if p == i then some c else none
    let denom := estimateConjunctDenom es tbl eqCols
    max 1 (baseRows / max 1 denom)
  let rawJoins := gscJoinEqs site.lvl n site.filter
  -- Group multi-column join predicates by `(p1, p2)` pair so `estimateJoinCardDenom`
  -- can exploit `MultiColStat` on composite join keys.
  let pairs := rawJoins.foldl (fun acc (p1, p2, _, _) =>
    if acc.any (fun (a, b) => a == p1 && b == p2) then acc else (p1, p2) :: acc) []
  let edges : List (Nat × Nat × Float) := pairs.map fun (p1, p2) =>
    let t1 := site.tables[p1]?.getD ""
    let t2 := site.tables[p2]?.getD ""
    let cols := rawJoins.filterMap fun (a, b, c1, c2) =>
      if a == p1 && b == p2 then some (c1, c2) else none
    let denom := estimateJoinCardDenom es t1 t2 cols
    (p1, p2, 1.0 / denom.toFloat)
  { numNodes := n, weights := weights, edges := edges }

/-- Attach estimated cardinalities to simplified supernodes for final ordering. -/
private def gscAttachWeights (g : JoinGraph) (groups : List (List Nat)) : List GscSupernode :=
  groups.map fun ns =>
    let est := ns.foldl (fun acc idx =>
      let w := match g.weights[idx]? with
        | some n => max 1 n
        | none => 1000
      acc + w.toFloat) 1.0
    { nodes := ns, estRows := est }

private theorem gscAttachWeights_nodes (g : JoinGraph) (groups : List (List Nat)) :
    (gscAttachWeights g groups).map (·.nodes) = groups := by
  simp [gscAttachWeights, List.map_map, Function.comp_def]

/-- Extended-statistics join chooser powered by Neumann 2009 join-graph simplification:
first simplifies the join graph to at most `max 1 threshold` supernodes, then finishes
ordering the remaining supernodes and flattens to a base-table permutation. -/
def simplifiedJoinChooserExtended (threshold : Nat) (es : ExtendedStats) : JoinChooser :=
  fun site =>
    let g := gscBuildJoinGraph es site
    let simplified := simplifyJoinGraph threshold g
    let finalGroups := gscSimplifyLoop 1 g.edges (gscAttachWeights g simplified)
    (finalGroups.map (·.nodes)).flatten

/-- Join chooser powered by Neumann 2009 join-graph simplification using base `Statistics`. -/
def simplifiedJoinChooser (threshold : Nat) (st : Statistics) : JoinChooser :=
  simplifiedJoinChooserExtended threshold { base := st, multiCol := [] }

theorem simplifiedJoinChooserExtended_perm (threshold : Nat) (es : ExtendedStats)
    (site : JoinSite) :
    (simplifiedJoinChooserExtended threshold es site).Perm (List.range site.tables.length) := by
  unfold simplifiedJoinChooserExtended
  have h1 := gscSimplifyLoop_perm 1 (gscBuildJoinGraph es site).edges
    (gscAttachWeights (gscBuildJoinGraph es site)
      (simplifyJoinGraph threshold (gscBuildJoinGraph es site)))
  rw [gscAttachWeights_nodes] at h1
  have h2 := simplifyJoinGraph_perm threshold (gscBuildJoinGraph es site)
  exact h1.trans (by simpa [gscBuildJoinGraph] using h2)

theorem simplifiedJoinChooser_perm (threshold : Nat) (st : Statistics) (site : JoinSite) :
    (simplifiedJoinChooser threshold st site).Perm (List.range site.tables.length) :=
  simplifiedJoinChooserExtended_perm threshold { base := st, multiCol := [] } site

/-! ## Soundness Corollaries via `JoinOrder` -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

theorem simplifiedJoinChooser_exists_sound (db : Tables α) (threshold : Nat)
    (st : Statistics) (q : Query) :
    evalQuery db (joinOrderExists (simplifiedJoinChooser threshold st) q) = evalQuery db q :=
  joinOrderExists_sound db (simplifiedJoinChooser threshold st) q

theorem simplifiedJoinChooser_count_sound (db : Tables α) (threshold : Nat)
    (st : Statistics) (q : Query) :
    evalQuery db (joinOrderCount (simplifiedJoinChooser threshold st) q) = evalQuery db q :=
  joinOrderCount_sound db (simplifiedJoinChooser threshold st) q

theorem simplifiedJoinChooser_top_answers (db : Tables α) (threshold : Nat)
    (st : Statistics) (q : Query) :
    ∃ rows, rows.Perm (preRows db [] q) ∧
      evalQuery db (joinOrderTop (simplifiedJoinChooser threshold st) q) = finishRows q rows :=
  joinOrderTop_answers db (simplifiedJoinChooser threshold st) q

end Soundness

end CypherLean.Sql
