import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Optimize.OrderContract

/-!
# Verified Interesting Orders, Subquery Sort Drop, Top-N Pushdown & Ordered Append

Four formally verified optimization components over the SQL IR, with zero `sorry`
and zero warnings:

1. **`sort.interesting-orders-fsm` & `graph.ordered`**:
   - Neumann/Moerkotte-style interesting-orders & functional-dependency (FD)
     state machine (`OrderSpec`, `FD`, `OrderFsm`, `orderImplies`,
     `preserveOrderFilter`, `preserveOrderProject`, `eliminateSatisfiedSort`).
   - `orderImplies_sound`: if rows are sorted by `o1` and satisfy FDs `fds`,
     and `orderImplies fds o1 o2 = true`, then the rows are already sorted by
     `o2` (so `orderRows o2 rows = rows`).
   - `graphOrderedAgg_sound`: when input rows are already ordered / key-contiguous
     by the grouping keys `ks`, streaming ordered grouping (`streamGroupBy`)
     produces the exact same groups as hash grouping (`groupBy`).

2. **`sort.subquery-drop`** (`dropSubqueryOrderBy`):
   - Drops redundant `ORDER BY` inside `EXISTS` (including through `UNION ALL`
     and nested unwindowed derived tables), inside `LIMIT 0` queries, and inside
     unwindowed (`offset = 0 ∧ limit = none`) derived tables beneath order-insensitive
     global aggregates (`GROUP BY ()` with count/countDistinct/constant expressions).
   - `dropSubqueryOrderBy_sound`: exact `evalQuery` equality for all safe contexts.
   - `dropSubqueryOrderBy_perm`: multiset (`List.Perm`) equality for dropping
     `ORDER BY` on general unwindowed derived tables.
   - `dropSubqueryOrderBy_outputNames`: preserves output column names.

3. **`sort.topn`** (`TopNPlan`, `classifyTopN`, `topNPushdown`):
   - Recognizes SQL `ORDER BY ... LIMIT k` Top-N shapes and pushes
     `ORDER BY ... LIMIT (offset + k)` into `UNION ALL` branches when safe.
   - `topNPushdown_sound`: exact `evalQuery` equality under `Scalar.OrderLaws α`.
   - `topNPushdown_outputNames`: preserves output column names.

4. **`sort.ordered-append`** (`mergeSorted`, `mergeSortedMany`, `orderedAppendMerge`):
   - Stable 2-way and k-way merge of pre-sorted `UNION ALL` branches.
   - `mergeSorted_eq_sortBy_append` & `orderedAppend_sound`: exact equality with
     `sortBy` / `orderRows` over the concatenated branches whenever each branch
     is already sorted (under `TotalPreorder` / `Scalar.OrderLaws α`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-- An `ORDER BY` specification over output column ordinals. -/
abbrev OrderSpec := List (Nat × SortDir × NullsOrder)

/-! ## Part 0 & 4: Sorting Foundations & `sort.ordered-append` (`mergeSorted`) -/

section MergeSorted

/-- Stable 2-way merge of two lists sorted by `cmp`. On ties (`cmp y x = .eq`),
elements from the left list precede elements from the right list, matching
`sortBy (fun a b => cmp a b == .lt) (xs ++ ys)`. -/
def mergeSorted {γ : Type} (cmp : γ → γ → Ordering) : List γ → List γ → List γ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if cmp y x == .lt then y :: mergeSorted cmp (x :: xs) ys
    else x :: mergeSorted cmp xs (y :: ys)

/-- Stable k-way merge of pre-sorted lists (`UNION ALL` branches). -/
def mergeSortedMany {γ : Type} (cmp : γ → γ → Ordering) : List (List γ) → List γ
  | [] => []
  | [xs] => xs
  | xs :: rest => mergeSorted cmp xs (mergeSortedMany cmp rest)

/-- Ordered append merge of pre-sorted SQL `UNION ALL` branches. -/
def orderedAppendMerge {α : Type} [Scalar α] (ord : OrderSpec)
    (branches : List (List (OutRow α))) : List (OutRow α) :=
  mergeSortedMany (rowCmp ord) branches

private theorem ioInsertBy_append_of_not_lt {γ : Type} {lt : γ → γ → Bool} {x : γ} :
    ∀ (l : List γ), (∀ a ∈ l, lt x a = false) → insertBy lt x l = l ++ [x]
  | [], _ => rfl
  | y :: ys, h => by
    simp only [insertBy, h y (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte,
      List.cons_append]
    exact congrArg (y :: ·) (ioInsertBy_append_of_not_lt ys fun z hz =>
      h z (List.mem_cons_of_mem _ hz))

/-- A list already satisfying `SortedBy cmp l` is a fixed point of stable insertion sort. -/
theorem sortBy_eq_of_sortedBy {γ : Type} {cmp : γ → γ → Ordering} {l : List γ}
    (hs : SortedBy cmp l) : sortBy (fun a b => cmp a b == .lt) l = l := by
  let lt : γ → γ → Bool := fun a b => cmp a b == .lt
  suffices ∀ (xs acc : List γ),
      (∀ a ∈ acc, ∀ x ∈ xs, lt x a = false) →
      SortedBy cmp xs →
      xs.foldl (fun a x => insertBy lt x a) acc = acc ++ xs by
    simpa [sortBy] using this l [] (fun _ h => by cases h) hs
  intro xs
  induction xs with
  | nil => intro acc _ _; simp
  | cons x rest ih =>
    intro acc hax hxs
    simp only [SortedBy, List.pairwise_cons] at hxs
    rw [List.foldl_cons]
    have hins : insertBy lt x acc = acc ++ [x] :=
      ioInsertBy_append_of_not_lt acc (fun a ha => hax a ha x (List.mem_cons_self ..))
    rw [hins]
    have hnext : ∀ a ∈ acc ++ [x], ∀ y ∈ rest, lt y a = false := by
      intro a ha y hy
      rcases List.mem_append.mp ha with ha | ha
      · exact hax a ha y (List.mem_cons_of_mem _ hy)
      · simp only [List.mem_singleton] at ha
        subst ha
        simpa [lt] using hxs.1 y hy
    rw [ih (acc ++ [x]) hnext hxs.2]
    simp

/-- `orderRows ord rows = rows` whenever `rows` is already `SortedBy (rowCmp ord)`. -/
theorem orderRows_eq_of_sortedBy {α : Type} [Scalar α] [DecidableEq α]
    (ord : OrderSpec) (rows : List (OutRow α)) (hs : SortedBy (rowCmp ord) rows) :
    orderRows ord rows = rows :=
  sortBy_eq_of_sortedBy hs

private theorem ioFoldl_insertBy_cons_of_not_lt {γ : Type} {lt : γ → γ → Bool} (h : γ) :
    ∀ (ys acc : List γ),
      (∀ y ∈ ys, lt y h = false) →
      ys.foldl (fun a y => insertBy lt y a) (h :: acc) =
        h :: ys.foldl (fun a y => insertBy lt y a) acc
  | [], _, _ => rfl
  | y :: ys, acc, hall => by
    simp only [List.foldl_cons, insertBy, hall y (List.mem_cons_self ..),
      Bool.false_eq_true, ↓reduceIte]
    exact ioFoldl_insertBy_cons_of_not_lt h ys (insertBy lt y acc)
      (fun z hz => hall z (List.mem_cons_of_mem _ hz))

private theorem ioFoldl_insertBy_eq_mergeSorted {γ : Type} {cmp : γ → γ → Ordering}
    (htp : TotalPreorder cmp) :
    ∀ (xs ys : List γ), SortedBy cmp xs → SortedBy cmp ys →
      ys.foldl (fun a y => insertBy (fun a b => cmp a b == .lt) y a) xs = mergeSorted cmp xs ys
  | [], ys, _, hys => by
    simp only [mergeSorted]
    exact sortBy_eq_of_sortedBy hys
  | x :: xs, [], _, _ => by
    simp only [List.foldl_nil, mergeSorted]
  | x :: xs, y :: ys, hxs, hys => by
    simp only [SortedBy, List.pairwise_cons] at hxs hys
    simp only [mergeSorted]
    by_cases hlt : (cmp y x == .lt) = true
    · simp only [hlt, ↓reduceIte, List.foldl_cons, insertBy]
      rw [ioFoldl_insertBy_cons_of_not_lt y ys (x :: xs) (fun z hz => by
        simpa using hys.1 z hz)]
      exact congrArg (y :: ·)
        (ioFoldl_insertBy_eq_mergeSorted htp (x :: xs) ys
          (by simp only [SortedBy, List.pairwise_cons]; exact hxs) hys.2)
    · have hlt_f : (cmp y x == .lt) = false := Bool.eq_false_iff.mpr hlt
      simp only [hlt_f, Bool.false_eq_true, ↓reduceIte]
      have hyx_ne : cmp y x ≠ .lt := by simpa using hlt_f
      have hxy_ne_gt : cmp x y ≠ .gt := by
        intro hgt; exact hyx_ne ((htp.gt_iff_lt x y).mp hgt)
      have hall : ∀ z ∈ y :: ys, (cmp z x == .lt) = false := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hlt_f
        · have hzy : cmp z y ≠ .lt := hys.1 z hz
          have hyz : cmp y z ≠ .gt := fun hgt => hzy ((htp.gt_iff_lt y z).mp hgt)
          have hxz : cmp x z ≠ .gt := htp.trans x y z hxy_ne_gt hyz
          have hzx : cmp z x ≠ .lt := fun h => hxz ((htp.gt_iff_lt x z).mpr h)
          simpa using hzx
      rw [ioFoldl_insertBy_cons_of_not_lt x (y :: ys) xs hall]
      exact congrArg (x :: ·)
        (ioFoldl_insertBy_eq_mergeSorted htp xs (y :: ys) hxs.2
          (by simp only [SortedBy, List.pairwise_cons]; exact hys))

/-- **`mergeSorted_eq_sortBy_append`**: merging two pre-sorted lists equals
stable-sorting their concatenation. -/
theorem mergeSorted_eq_sortBy_append {γ : Type} {cmp : γ → γ → Ordering}
    (htp : TotalPreorder cmp) {xs ys : List γ}
    (hxs : SortedBy cmp xs) (hys : SortedBy cmp ys) :
    mergeSorted cmp xs ys = sortBy (fun a b => cmp a b == .lt) (xs ++ ys) := by
  unfold sortBy
  rw [List.foldl_append]
  have h1 : xs.foldl (fun acc x => insertBy (fun a b => cmp a b == .lt) x acc) [] = xs :=
    sortBy_eq_of_sortedBy hxs
  rw [h1]
  exact (ioFoldl_insertBy_eq_mergeSorted htp xs ys hxs hys).symm

/-- `mergeSorted` of two sorted lists is sorted. -/
theorem mergeSorted_sorted {γ : Type} {cmp : γ → γ → Ordering}
    (htp : TotalPreorder cmp) {xs ys : List γ}
    (hxs : SortedBy cmp xs) (hys : SortedBy cmp ys) :
    SortedBy cmp (mergeSorted cmp xs ys) := by
  rw [mergeSorted_eq_sortBy_append htp hxs hys]
  exact sorted_sortBy htp (xs ++ ys)

/-- `mergeSorted` of two sorted lists is a permutation of `xs ++ ys`. -/
theorem mergeSorted_perm {γ : Type} {cmp : γ → γ → Ordering}
    (htp : TotalPreorder cmp) {xs ys : List γ}
    (hxs : SortedBy cmp xs) (hys : SortedBy cmp ys) :
    (mergeSorted cmp xs ys).Perm (xs ++ ys) := by
  rw [mergeSorted_eq_sortBy_append htp hxs hys]
  exact perm_sortBy _ _

private theorem ioInsertBy_comm_of_lt {γ : Type} {cmp : γ → γ → Ordering}
    (htp : TotalPreorder cmp) {y z : γ} (hyz : cmp y z = .lt) :
    ∀ acc : List γ,
      insertBy (fun a b => cmp a b == .lt) z (insertBy (fun a b => cmp a b == .lt) y acc) =
      insertBy (fun a b => cmp a b == .lt) y (insertBy (fun a b => cmp a b == .lt) z acc)
  | [] => by
    have hzy : cmp z y ≠ .lt := by
      rw [htp.swap, hyz]; simp [Ordering.swap]
    simp [insertBy, hyz, hzy]
  | a :: as => by
    simp only [insertBy]
    by_cases hya : (cmp y a == .lt) = true <;> by_cases hza : (cmp z a == .lt) = true
    · simp only [hya, hza, ↓reduceIte, insertBy]
      have hzy : (cmp z y == .lt) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        rw [htp.swap, hyz]; simp [Ordering.swap]
      simp [hzy, hya, hza, hyz]
    · have hza_f : (cmp z a == .lt) = false := Bool.eq_false_iff.mpr hza
      have hzy : (cmp z y == .lt) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        rw [htp.swap, hyz]; simp [Ordering.swap]
      simp [hya, hza_f, insertBy, hzy]
    · exfalso
      simp only [beq_iff_eq] at hza
      have : cmp y a = .lt := htp.lt_of_lt_of_le hyz (by simp [hza])
      exact hya (by simp [this])
    · have hya_f : (cmp y a == .lt) = false := Bool.eq_false_iff.mpr hya
      have hza_f : (cmp z a == .lt) = false := Bool.eq_false_iff.mpr hza
      simp only [hya_f, hza_f, Bool.false_eq_true, ↓reduceIte, insertBy]
      exact congrArg (a :: ·) (ioInsertBy_comm_of_lt htp hyz as)

private theorem ioFoldl_insertBy_comm_of_all_lt {γ : Type} {cmp : γ → γ → Ordering}
    (htp : TotalPreorder cmp) {y : γ} :
    ∀ (ws acc : List γ),
      (∀ w ∈ ws, cmp y w = .lt) →
      ws.foldl (fun a x => insertBy (fun a b => cmp a b == .lt) x a)
        (insertBy (fun a b => cmp a b == .lt) y acc) =
      insertBy (fun a b => cmp a b == .lt) y
        (ws.foldl (fun a x => insertBy (fun a b => cmp a b == .lt) x a) acc)
  | [], _, _ => rfl
  | w :: ws, acc, hw => by
    simp only [List.foldl_cons]
    rw [ioInsertBy_comm_of_lt htp (hw w (List.mem_cons_self ..)) acc]
    exact ioFoldl_insertBy_comm_of_all_lt htp ws _ fun u hu => hw u (List.mem_cons_of_mem _ hu)

private theorem ioFoldl_insertBy_insertBy {γ : Type} {cmp : γ → γ → Ordering}
    (htp : TotalPreorder cmp) (y : γ) :
    ∀ (l acc : List γ), SortedBy cmp l →
      (insertBy (fun a b => cmp a b == .lt) y l).foldl
        (fun a x => insertBy (fun a b => cmp a b == .lt) x a) acc =
      insertBy (fun a b => cmp a b == .lt) y
        (l.foldl (fun a x => insertBy (fun a b => cmp a b == .lt) x a) acc)
  | [], acc, _ => rfl
  | z :: zs, acc, hl => by
    simp only [SortedBy, List.pairwise_cons] at hl
    simp only [insertBy]
    by_cases hyz : (cmp y z == .lt) = true
    · simp only [hyz, ↓reduceIte, List.foldl_cons]
      have hyz' : cmp y z = .lt := by simpa using hyz
      rw [ioInsertBy_comm_of_lt htp hyz' acc]
      exact ioFoldl_insertBy_comm_of_all_lt htp zs _ fun w hw => by
        have hwz : cmp w z ≠ .lt := hl.1 w hw
        have hzw : cmp z w ≠ .gt := fun hgt => hwz ((htp.gt_iff_lt z w).mp hgt)
        exact htp.lt_of_lt_of_le hyz' hzw
    · have hyz_f : (cmp y z == .lt) = false := Bool.eq_false_iff.mpr hyz
      simp only [hyz_f, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
      exact ioFoldl_insertBy_insertBy htp y zs _ hl.2

private theorem ioFoldl_insertBy_sortBy_aux {γ : Type} {cmp : γ → γ → Ordering}
    (htp : TotalPreorder cmp) :
    ∀ (ys l acc : List γ), SortedBy cmp l →
      (ys.foldl (fun a x => insertBy (fun a b => cmp a b == .lt) x a) l).foldl
        (fun a x => insertBy (fun a b => cmp a b == .lt) x a) acc =
      ys.foldl (fun a x => insertBy (fun a b => cmp a b == .lt) x a)
        (l.foldl (fun a x => insertBy (fun a b => cmp a b == .lt) x a) acc)
  | [], _, _, _ => rfl
  | y :: ys, l, acc, hl => by
    simp only [List.foldl_cons]
    rw [ioFoldl_insertBy_sortBy_aux htp ys (insertBy (fun a b => cmp a b == .lt) y l) acc
      (sorted_insertBy htp y l hl)]
    rw [ioFoldl_insertBy_insertBy htp y l acc hl]

/-- Stable sorting of a concatenation equals stably merging the sorted halves. -/
theorem sortBy_append_eq_mergeSorted {γ : Type} {cmp : γ → γ → Ordering}
    (htp : TotalPreorder cmp) (xs ys : List γ) :
    sortBy (fun a b => cmp a b == .lt) (xs ++ ys) =
      mergeSorted cmp (sortBy (fun a b => cmp a b == .lt) xs)
        (sortBy (fun a b => cmp a b == .lt) ys) := by
  rw [← ioFoldl_insertBy_eq_mergeSorted htp _ _ (sorted_sortBy htp xs) (sorted_sortBy htp ys)]
  have h := ioFoldl_insertBy_sortBy_aux htp ys [] (sortBy (fun a b => cmp a b == .lt) xs)
    List.Pairwise.nil
  simp only [List.foldl_nil] at h
  unfold sortBy at h ⊢
  rw [List.foldl_append, h]

private theorem ioTake_mergeSorted_gen {γ : Type} (cmp : γ → γ → Ordering) :
    ∀ (m n₁ n₂ : Nat) (xs ys : List γ), m ≤ n₁ → m ≤ n₂ →
      (mergeSorted cmp (xs.take n₁) (ys.take n₂)).take m = (mergeSorted cmp xs ys).take m
  | 0, _, _, _, _, _, _ => by simp
  | m + 1, n₁, n₂, xs, ys, h1, h2 => by
    cases n₁ with
    | zero => omega
    | succ k₁ =>
      cases n₂ with
      | zero => omega
      | succ k₂ =>
        cases xs with
        | nil =>
          simp only [List.take_nil, mergeSorted, List.take_take]
          rw [Nat.min_eq_left h2]
        | cons x xs' =>
          cases ys with
          | nil =>
            simp only [List.take_nil, mergeSorted, List.take_succ_cons, List.take_take]
            have hmin : min m k₁ = m := Nat.min_eq_left (by omega)
            rw [hmin]
          | cons y ys' =>
            simp only [List.take_succ_cons, mergeSorted]
            split
            · simp only [List.take_succ_cons]
              congr 1
              have hrec := ioTake_mergeSorted_gen cmp m (k₁ + 1) k₂ (x :: xs') ys'
                (by omega) (by omega)
              simpa [List.take_succ_cons] using hrec
            · simp only [List.take_succ_cons]
              congr 1
              have hrec := ioTake_mergeSorted_gen cmp m k₁ (k₂ + 1) xs' (y :: ys')
                (by omega) (by omega)
              simpa [List.take_succ_cons] using hrec

/-- Taking the first `m` elements of a merge depends only on the first `m` elements
of each sorted input list. -/
theorem take_mergeSorted {γ : Type} (cmp : γ → γ → Ordering)
    (m : Nat) (xs ys : List γ) :
    (mergeSorted cmp (xs.take m) (ys.take m)).take m = (mergeSorted cmp xs ys).take m :=
  ioTake_mergeSorted_gen cmp m m m xs ys (Nat.le_refl _) (Nat.le_refl _)

theorem mergeSortedMany_eq_sortBy_flatten {γ : Type} {cmp : γ → γ → Ordering}
    (htp : TotalPreorder cmp) :
    ∀ (xss : List (List γ)), (∀ xs ∈ xss, SortedBy cmp xs) →
      mergeSortedMany cmp xss = sortBy (fun a b => cmp a b == .lt) xss.flatten
  | [], _ => rfl
  | [xs], h => by
    simp only [mergeSortedMany, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (sortBy_eq_of_sortedBy (h xs (List.mem_cons_self ..))).symm
  | xs :: y :: rest, h => by
    have hxs : SortedBy cmp xs := h xs (List.mem_cons_self ..)
    have hrest : ∀ zs ∈ y :: rest, SortedBy cmp zs :=
      fun zs hz => h zs (List.mem_cons_of_mem _ hz)
    have ih := mergeSortedMany_eq_sortBy_flatten htp (y :: rest) hrest
    rw [mergeSortedMany, List.flatten_cons, ih,
      sortBy_append_eq_mergeSorted htp xs (y :: rest).flatten, sortBy_eq_of_sortedBy hxs]
    intro hnil; cases hnil

/-- **`orderedAppend_sound`**: k-way merge of pre-sorted `UNION ALL` branches equals
`orderRows ord` over the concatenated branches. -/
theorem orderedAppend_sound {α : Type} [Scalar α] [DecidableEq α]
    (hl : Scalar.OrderLaws α) (ord : OrderSpec) (branches : List (List (OutRow α)))
    (hsorted : ∀ b ∈ branches, SortedBy (rowCmp ord) b) :
    orderedAppendMerge ord branches = orderRows ord branches.flatten :=
  mergeSortedMany_eq_sortBy_flatten (rowCmp_totalPreorder hl ord) branches hsorted

end MergeSorted

/-! ## Part 1: `sort.interesting-orders-fsm` & `graph.ordered` -/

section InterestingOrdersFsm

/-- A functional dependency `lhs → rhs` over output column ordinals. -/
structure FD where
  lhs : List Nat
  rhs : Nat
  deriving DecidableEq, Repr

/-- Two nullable cells are equivalent under the scalar preorder. -/
def ioCellEquiv {α : Type} [Scalar α] (a b : Option α) : Prop :=
  cmpKey .asc .first a b = .eq

/-- A row list satisfies functional dependency `fd` when any two rows with
preorder-equivalent `fd.lhs` columns also have preorder-equivalent `fd.rhs`. -/
def SatisfiesFD {α : Type} [Scalar α] (fd : FD) (rows : List (OutRow α)) : Prop :=
  ∀ x ∈ rows, ∀ y ∈ rows,
    (∀ c ∈ fd.lhs, ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2))) →
    ioCellEquiv (x[fd.rhs]?.bind (·.2)) (y[fd.rhs]?.bind (·.2))

/-- A row list satisfies all functional dependencies in `fds`. -/
def SatisfiesFDs {α : Type} [Scalar α] (fds : List FD) (rows : List (OutRow α)) : Prop :=
  ∀ fd ∈ fds, SatisfiesFD fd rows

/-- One forward-chaining step of functional-dependency closure. -/
private def ioFdStep (fds : List FD) (det : List Nat) : List Nat :=
  fds.foldl (fun acc fd =>
    if fd.lhs.all (fun c => acc.contains c) && !acc.contains fd.rhs then
      fd.rhs :: acc
    else acc) det

private def ioFdClosureAux (fds : List FD) : Nat → List Nat → List Nat
  | 0, det => det
  | n + 1, det => ioFdClosureAux fds n (ioFdStep fds det)

/-- Fixed-point closure of determined column ordinals under `fds`. -/
def ioFdClosure (fds : List FD) (det : List Nat) : List Nat :=
  ioFdClosureAux fds fds.length det

/-- Auxiliary decision procedure for `orderImplies fds o1 o2`. -/
private def ioOrderImpliesAux (fds : List FD) (det : List Nat) :
    OrderSpec → OrderSpec → Bool
  | _, [] => true
  | o1, (c2, d2, n2) :: rest2 =>
    let det' := ioFdClosure fds det
    if det'.contains c2 then
      ioOrderImpliesAux fds det' o1 rest2
    else
      match o1 with
      | [] => false
      | (c1, d1, n1) :: rest1 =>
        if det'.contains c1 then
          ioOrderImpliesAux fds det' rest1 ((c2, d2, n2) :: rest2)
        else if c1 == c2 && d1 == d2 && n1 == n2 then
          ioOrderImpliesAux fds (c1 :: det') rest1 rest2
        else
          false
termination_by o1 o2 => o1.length + o2.length

/-- Neumann/Moerkotte-style order implication under functional dependencies:
returns `true` if every list sorted by `o1` and satisfying `fds` is already
sorted by `o2`. -/
def orderImplies (fds : List FD) (o1 o2 : OrderSpec) : Bool :=
  ioOrderImpliesAux fds [] o1 o2

/-- Interesting-orders & functional-dependency state machine node. -/
structure OrderFsm where
  /-- Currently guaranteed physical ordering. -/
  current : OrderSpec
  /-- Active functional dependencies on the current tuple stream. -/
  fds : List FD
  /-- Interesting orderings requested by downstream operators. -/
  interesting : List OrderSpec
  deriving Repr

def OrderFsm.empty (interesting : List OrderSpec := []) : OrderFsm :=
  { current := [], fds := [], interesting := interesting }

def OrderFsm.satisfies (fsm : OrderFsm) (req : OrderSpec) : Bool :=
  orderImplies fsm.fds fsm.current req

def OrderFsm.addFD (fsm : OrderFsm) (fd : FD) : OrderFsm :=
  { fsm with fds := fd :: fsm.fds }

def OrderFsm.enforceOrder (fsm : OrderFsm) (req : OrderSpec) : OrderFsm :=
  if fsm.satisfies req then fsm else { fsm with current := req }

/-- Filter transition: preserves current physical order and existing FDs, and
attaches any additional FDs induced by filter equalities (`extraFds`). -/
def preserveOrderFilter (fsm : OrderFsm) (extraFds : List FD := []) : OrderFsm :=
  { fsm with fds := extraFds ++ fsm.fds }

private def ioFindColInMap (colMap : List (Option Nat)) (oldIdx : Nat) : Option Nat :=
  let rec go (idx : Nat) : List (Option Nat) → Option Nat
    | [] => none
    | some c :: rest => if c == oldIdx then some idx else go (idx + 1) rest
    | none :: rest => go (idx + 1) rest
  go 0 colMap

private def ioProjectOrderPrefix (colMap : List (Option Nat)) : OrderSpec → OrderSpec
  | [] => []
  | (c, d, n) :: rest =>
    match ioFindColInMap colMap c with
    | some c' => (c', d, n) :: ioProjectOrderPrefix colMap rest
    | none => []

private def ioProjectFD (colMap : List (Option Nat)) (fd : FD) : Option FD :=
  match ioFindColInMap colMap fd.rhs with
  | none => none
  | some rhs' =>
    let lhs' := fd.lhs.filterMap (ioFindColInMap colMap)
    if lhs'.length == fd.lhs.length then some { lhs := lhs', rhs := rhs' } else none

/-- Projection transition: keeps the longest prefix of `fsm.current` whose columns
are directly projected in `colMap`, and remaps FDs whose columns all survive. -/
def preserveOrderProject (fsm : OrderFsm) (colMap : List (Option Nat)) : OrderFsm :=
  { current := ioProjectOrderPrefix colMap fsm.current
    fds := fsm.fds.filterMap (ioProjectFD colMap)
    interesting := fsm.interesting }

/-- Eliminate `ORDER BY` on a `Select` when `fsm` already satisfies its `OrderSpec`. -/
def eliminateSatisfiedSort (fsm : OrderFsm) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    if fsm.satisfies ord then .mk d items froms filter grp [] off lim
    else .mk d items froms filter grp ord off lim
  | .unionAll names a b => .unionAll names a b

section OrderImpliesProof
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ioCmpKey_eq_iff_cellEquiv (hl : Scalar.OrderLaws α)
    (d : SortDir) (n : NullsOrder) (a b : Option α) :
    cmpKey d n a b = .eq ↔ ioCellEquiv a b := by
  unfold ioCellEquiv
  cases a <;> cases b <;> cases d <;> cases n <;> simp [cmpKey]
  all_goals
    constructor
    · intro h; rw [hl.swap, h]; rfl
    · intro h; rw [hl.swap, h]; rfl

private theorem ioFdStep_sound {fds : List FD} {rows : List (OutRow α)}
    (hfd : SatisfiesFDs fds rows) {x y : OutRow α} (hx : x ∈ rows) (hy : y ∈ rows)
    {det : List Nat}
    (hdet : ∀ c ∈ det, ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2))) :
    ∀ c ∈ ioFdStep fds det, ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2)) := by
  unfold ioFdStep
  suffices ∀ (fs : List FD) (acc : List Nat),
      (∀ fd ∈ fs, SatisfiesFD fd rows) →
      (∀ c ∈ acc, ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2))) →
      ∀ c ∈ fs.foldl (fun acc fd =>
        if fd.lhs.all (fun c => acc.contains c) && !acc.contains fd.rhs then
          fd.rhs :: acc
        else acc) acc,
        ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2)) by
    exact this fds det hfd hdet
  intro fs
  induction fs with
  | nil => intro acc _ hacc; exact hacc
  | cons fd rest ih =>
    intro acc hfs hacc
    simp only [List.foldl_cons]
    apply ih _ (fun f hf => hfs f (List.mem_cons_of_mem _ hf))
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, List.all_eq_true] at hcond
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · apply hfs fd (List.mem_cons_self ..) x hx y hy
        intro l hl
        exact hacc l (by simpa using hcond.1 l hl)
      · exact hacc c hc'
    · exact hacc

private theorem ioFdClosureAux_sound {fds : List FD} {rows : List (OutRow α)}
    (hfd : SatisfiesFDs fds rows) {x y : OutRow α} (hx : x ∈ rows) (hy : y ∈ rows) :
    ∀ (n : Nat) (det : List Nat),
      (∀ c ∈ det, ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2))) →
      ∀ c ∈ ioFdClosureAux fds n det, ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2))
  | 0, _, hdet => hdet
  | n + 1, det, hdet =>
    ioFdClosureAux_sound hfd hx hy n (ioFdStep fds det) (ioFdStep_sound hfd hx hy hdet)

private theorem ioFdClosure_sound {fds : List FD} {rows : List (OutRow α)}
    (hfd : SatisfiesFDs fds rows) {x y : OutRow α} (hx : x ∈ rows) (hy : y ∈ rows)
    {det : List Nat}
    (hdet : ∀ c ∈ det, ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2))) :
    ∀ c ∈ ioFdClosure fds det, ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2)) :=
  ioFdClosureAux_sound hfd hx hy fds.length det hdet

private theorem ioOrderImpliesAux_pair (hl : Scalar.OrderLaws α) {fds : List FD}
    {rows : List (OutRow α)} (hfd : SatisfiesFDs fds rows)
    {x y : OutRow α} (hx : x ∈ rows) (hy : y ∈ rows) :
    ∀ (o1 o2 : OrderSpec) (det : List Nat),
      (∀ c ∈ det, ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2))) →
      rowCmp o1 y x ≠ .lt →
      ioOrderImpliesAux fds det o1 o2 = true →
      rowCmp o2 y x ≠ .lt
  | _, [], _, _, _, _ => by simp [rowCmp, cmpKeys]
  | o1, (c2, d2, n2) :: rest2, det, hdet, h1, himp => by
    unfold ioOrderImpliesAux at himp
    have hdet' : ∀ c ∈ ioFdClosure fds det,
        ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2)) :=
      ioFdClosure_sound hfd hx hy hdet
    by_cases hc2 : (ioFdClosure fds det).contains c2 = true
    · simp only [hc2, ↓reduceIte] at himp
      have heq2 : cmpKey d2 n2 (y[c2]?.bind (·.2)) (x[c2]?.bind (·.2)) = .eq := by
        have hxy : ioCellEquiv (x[c2]?.bind (·.2)) (y[c2]?.bind (·.2)) :=
          hdet' c2 (by simpa using hc2)
        have h1' : cmpKey d2 n2 (x[c2]?.bind (·.2)) (y[c2]?.bind (·.2)) = .eq :=
          (ioCmpKey_eq_iff_cellEquiv hl d2 n2 _ _).mpr hxy
        rw [(cmpKey_totalPreorder hl d2 n2).swap, h1']; rfl
      simp only [rowCmp, List.map_cons, cmpKeys, heq2]
      exact ioOrderImpliesAux_pair hl hfd hx hy o1 rest2 (ioFdClosure fds det) hdet' h1 himp
    · have hc2_f : (ioFdClosure fds det).contains c2 = false := Bool.eq_false_iff.mpr hc2
      simp only [hc2_f, Bool.false_eq_true, ↓reduceIte] at himp
      cases o1 with
      | nil => simp at himp
      | cons k1 rest1 =>
        rcases k1 with ⟨c1, d1, n1⟩
        by_cases hc1 : (ioFdClosure fds det).contains c1 = true
        · simp only [hc1, ↓reduceIte] at himp
          have heq1 : cmpKey d1 n1 (y[c1]?.bind (·.2)) (x[c1]?.bind (·.2)) = .eq := by
            have hxy : ioCellEquiv (x[c1]?.bind (·.2)) (y[c1]?.bind (·.2)) :=
              hdet' c1 (by simpa using hc1)
            have h1' : cmpKey d1 n1 (x[c1]?.bind (·.2)) (y[c1]?.bind (·.2)) = .eq :=
              (ioCmpKey_eq_iff_cellEquiv hl d1 n1 _ _).mpr hxy
            rw [(cmpKey_totalPreorder hl d1 n1).swap, h1']; rfl
          simp only [rowCmp, List.map_cons, cmpKeys, heq1] at h1
          exact ioOrderImpliesAux_pair hl hfd hx hy rest1 ((c2, d2, n2) :: rest2)
            (ioFdClosure fds det) hdet' h1 himp
        · have hc1_f : (ioFdClosure fds det).contains c1 = false := Bool.eq_false_iff.mpr hc1
          simp only [hc1_f, Bool.false_eq_true, ↓reduceIte] at himp
          split at himp
          · rename_i hmatch
            simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmatch
            simp only [rowCmp, List.map_cons, cmpKeys] at h1 ⊢
            cases hk : cmpKey d1 n1 (y[c1]?.bind (·.2)) (x[c1]?.bind (·.2)) with
            | lt => simp [hk] at h1
            | gt => simp
            | eq =>
              simp only [hk] at h1
              have hxy1 : ioCellEquiv (x[c1]?.bind (·.2)) (y[c1]?.bind (·.2)) := by
                have hsw : cmpKey d1 n1 (x[c1]?.bind (·.2)) (y[c1]?.bind (·.2)) = .eq := by
                  rw [(cmpKey_totalPreorder hl d1 n1).swap, hk]; rfl
                exact (ioCmpKey_eq_iff_cellEquiv hl d1 n1 _ _).mp hsw
              have hdet'' : ∀ c ∈ c1 :: ioFdClosure fds det,
                  ioCellEquiv (x[c]?.bind (·.2)) (y[c]?.bind (·.2)) := by
                intro c hc
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact hxy1
                · exact hdet' c hc'
              exact ioOrderImpliesAux_pair hl hfd hx hy rest1 rest2
                (c1 :: ioFdClosure fds det) hdet'' h1 himp
          · simp at himp
termination_by o1 o2 => o1.length + o2.length

/-- **`orderImplies_sound`**: if `rows` is sorted by `o1` and satisfies `fds`,
and `orderImplies fds o1 o2 = true`, then `rows` is already sorted by `o2`
and `orderRows o2 rows = rows`. -/
theorem orderImplies_sound (hl : Scalar.OrderLaws α) (fds : List FD)
    (o1 o2 : OrderSpec) (rows : List (OutRow α))
    (hs : SortedBy (rowCmp o1) rows) (hfd : SatisfiesFDs fds rows)
    (himp : orderImplies fds o1 o2 = true) :
    SortedBy (rowCmp o2) rows ∧ orderRows o2 rows = rows := by
  have hs2 : SortedBy (rowCmp o2) rows := by
    suffices ∀ (l : List (OutRow α)), (∀ r ∈ l, r ∈ rows) →
        SortedBy (rowCmp o1) l → SortedBy (rowCmp o2) l by
      exact this rows (fun _ h => h) hs
    intro l
    induction l with
    | nil => intro _ _; exact List.Pairwise.nil
    | cons x rest ih =>
      intro hsub hord
      simp only [SortedBy, List.pairwise_cons] at hord ⊢
      refine ⟨fun y hy => ?_, ih (fun r hr => hsub r (List.mem_cons_of_mem _ hr)) hord.2⟩
      exact ioOrderImpliesAux_pair hl hfd
        (hsub x (List.mem_cons_self ..)) (hsub y (List.mem_cons_of_mem _ hy))
        o1 o2 [] (fun _ h => by cases h) (hord.1 y hy) himp
  exact ⟨hs2, orderRows_eq_of_sortedBy o2 rows hs2⟩

/-- Filtering preserves `SortedBy` and all satisfied FDs. -/
theorem preserveOrderFilter_sound (fsm : OrderFsm) (p : OutRow α → Bool)
    (rows : List (OutRow α))
    (hs : SortedBy (rowCmp fsm.current) rows) (hfd : SatisfiesFDs fsm.fds rows) :
    SortedBy (rowCmp (preserveOrderFilter fsm []).current) (rows.filter p) ∧
    SatisfiesFDs (preserveOrderFilter fsm []).fds (rows.filter p) := by
  refine ⟨?_, ?_⟩
  · exact List.Pairwise.filter p hs
  · intro fd hmem x hx y hy hpre
    exact hfd fd hmem x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hpre

private theorem ioFindColInMap_spec (colMap : List (Option Nat)) (oldIdx newIdx : Nat) :
    ioFindColInMap colMap oldIdx = some newIdx → colMap[newIdx]? = some (some oldIdx) := by
  unfold ioFindColInMap
  suffices ∀ (idx : Nat) (l : List (Option Nat)),
      ioFindColInMap.go oldIdx idx l = some newIdx →
      idx ≤ newIdx ∧ l[newIdx - idx]? = some (some oldIdx) by
    intro h
    have ⟨_, hget⟩ := this 0 colMap h
    simpa using hget
  intro idx l
  induction l generalizing idx with
  | nil => intro h; simp [ioFindColInMap.go] at h
  | cons opt rest ih =>
    intro h
    cases opt with
    | none =>
      simp only [ioFindColInMap.go] at h
      obtain ⟨hle, hget⟩ := ih (idx + 1) h
      refine ⟨by omega, ?_⟩
      have hsub : newIdx - idx = (newIdx - (idx + 1)) + 1 := by omega
      rw [hsub]
      simpa using hget
    | some c =>
      simp only [ioFindColInMap.go] at h
      split at h
      · rename_i heq
        simp only [Option.some.injEq] at h
        subst h
        have hc : c = oldIdx := by simpa using heq
        subst hc
        simp
      · obtain ⟨hle, hget⟩ := ih (idx + 1) h
        refine ⟨by omega, ?_⟩
        have hsub : newIdx - idx = (newIdx - (idx + 1)) + 1 := by omega
        rw [hsub]
        simpa using hget

private theorem ioProjectOrderPrefix_cmp (hl : Scalar.OrderLaws α)
    (colMap : List (Option Nat)) (f : OutRow α → OutRow α)
    (hf : ∀ (r : OutRow α) (j oldIdx : Nat), colMap[j]? = some (some oldIdx) →
      (f r)[j]?.bind (·.2) = r[oldIdx]?.bind (·.2))
    (x y : OutRow α) :
    ∀ ord : OrderSpec,
      rowCmp ord y x ≠ .lt →
      rowCmp (ioProjectOrderPrefix colMap ord) (f y) (f x) ≠ .lt
  | [], _ => by simp [ioProjectOrderPrefix, rowCmp, cmpKeys]
  | (c, d, n) :: rest, h => by
    simp only [ioProjectOrderPrefix]
    cases hfind : ioFindColInMap colMap c with
    | none => simp [rowCmp, cmpKeys]
    | some c' =>
      have hget := ioFindColInMap_spec colMap c c' hfind
      simp only [rowCmp, List.map_cons, cmpKeys, hf y c' c hget, hf x c' c hget] at h ⊢
      cases hk : cmpKey d n (y[c]?.bind (·.2)) (x[c]?.bind (·.2)) with
      | lt => simp [hk] at h
      | gt => simp
      | eq =>
        simp only [hk] at h
        exact ioProjectOrderPrefix_cmp hl colMap f hf x y rest h

/-- Projection along `colMap` preserves the mapped `OrderSpec` prefix. -/
theorem preserveOrderProject_sound (hl : Scalar.OrderLaws α) (fsm : OrderFsm)
    (colMap : List (Option Nat)) (f : OutRow α → OutRow α)
    (hf : ∀ (r : OutRow α) (j oldIdx : Nat), colMap[j]? = some (some oldIdx) →
      (f r)[j]?.bind (·.2) = r[oldIdx]?.bind (·.2))
    (rows : List (OutRow α)) (hs : SortedBy (rowCmp fsm.current) rows) :
    SortedBy (rowCmp (preserveOrderProject fsm colMap).current) (rows.map f) := by
  simp only [preserveOrderProject, SortedBy, List.pairwise_map]
  exact hs.imp fun {x y} hxy => ioProjectOrderPrefix_cmp hl colMap f hf x y fsm.current hxy

/-- **`eliminateSatisfiedSort_sound`**: eliminating a `Select`'s `ORDER BY` when
`fsm` satisfies it preserves `evalSelect` row-for-row. -/
theorem eliminateSatisfiedSort_sound (hl : Scalar.OrderLaws α) (db : Tables α) (S : Stack α)
    (fsm : OrderFsm) (d : Bool) (items : List (Expr × String)) (froms : List From)
    (filter : List Expr) (grp : Option (List Expr)) (ord : OrderSpec)
    (off : Nat) (lim : Option Nat)
    (hs : let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
          let groups : List (Level α × List (Level α)) := match grp with
            | none => kept.map fun lv => (lv, [lv])
            | some [] => [(kept.headD [], kept)]
            | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept).map fun g => (g.headD [], g)
          let out := groups.map fun p => evalItems db (S ++ [p.1]) p.2 items
          let out := if d then uniqueBy id out else out
          SortedBy (rowCmp fsm.current) out ∧ SatisfiesFDs fsm.fds out) :
    evalSelect db S (eliminateSatisfiedSort fsm (.mk d items froms filter grp ord off lim)) =
    evalSelect db S (.mk d items froms filter grp ord off lim) := by
  simp only [eliminateSatisfiedSort]
  split
  · rename_i hsat
    dsimp only at hs
    have heq := (orderImplies_sound hl fsm.fds fsm.current ord _ hs.1 hs.2 hsat).2
    unfold evalSelect
    dsimp only
    rw [orderRows_nil]
    exact congrArg (window off lim) heq.symm
  · rfl

end OrderImpliesProof

/-! ### `graph.ordered`: Streaming / Ordered Aggregation (`streamGroupBy`) -/

section GraphOrderedAgg

private theorem ioLength_dropWhile_le {γ : Type} (p : γ → Bool) :
    ∀ (l : List γ), (l.dropWhile p).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.dropWhile_cons]
    split
    · exact Nat.le_trans (ioLength_dropWhile_le p xs) (Nat.le_succ _)
    · exact Nat.le_refl _

private theorem ioSpan_loop_eq {γ : Type} (p : γ → Bool) :
    ∀ (l acc : List γ),
      List.span.loop p l acc = (acc.reverse ++ l.takeWhile p, l.dropWhile p)
  | [], acc => by simp [List.span.loop]
  | x :: xs, acc => by
    simp only [List.span.loop, List.takeWhile_cons, List.dropWhile_cons]
    cases hpx : p x with
    | true =>
      simp only [↓reduceIte]
      rw [ioSpan_loop_eq p xs (x :: acc)]
      simp [List.reverse_cons]
    | false =>
      simp

private theorem ioSpan_eq {γ : Type} (p : γ → Bool) (l : List γ) :
    l.span p = (l.takeWhile p, l.dropWhile p) := by
  simpa [List.span] using ioSpan_loop_eq p l []

private theorem ioHead_dropWhile_false {γ : Type} (p : γ → Bool) :
    ∀ {l : List γ} {d : γ} {ds : List γ},
      l.dropWhile p = d :: ds → p d = false
  | [], _, _, h => by simp at h
  | x :: xs, d, ds, h => by
    simp only [List.dropWhile_cons] at h
    cases hpx : p x with
    | true =>
      simp only [hpx, ↓reduceIte] at h
      exact ioHead_dropWhile_false p h
    | false =>
      simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
      rw [← h.1]; exact hpx

/-- Streaming single-pass grouping for key-ordered input rows: collects each
maximal contiguous run of equal keys using `List.span`. -/
def streamGroupBy {γ β : Type} [DecidableEq β] (key : γ → β) : List γ → List (List γ)
  | [] => []
  | x :: xs =>
    let sr := xs.span (fun y => decide (key y = key x))
    (x :: sr.1) :: streamGroupBy key sr.2
termination_by l => l.length
decreasing_by
  simp_wf
  have hspan := ioSpan_eq (fun y => decide (key y = key x)) xs
  have hlen : sr.2.length ≤ xs.length := by
    simp only [sr, hspan]
    exact ioLength_dropWhile_le _ _
  exact Nat.lt_succ_of_le hlen

/-- A list is key-contiguous under `key` when equal keys never reappear after a
different key has been seen. -/
def KeysContiguous {γ β : Type} [DecidableEq β] (key : γ → β) : List γ → Prop
  | [] => True
  | x :: xs =>
    (∀ y ∈ xs.dropWhile (fun z => decide (key z = key x)), key y ≠ key x) ∧
    KeysContiguous key (xs.dropWhile (fun z => decide (key z = key x)))
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (ioLength_dropWhile_le _ _)

private theorem ioFilter_eq_takeWhile_of_none_after {γ : Type} (p : γ → Bool) :
    ∀ (l : List γ),
      (∀ y ∈ l.dropWhile p, p y = false) →
      l.filter p = l.takeWhile p
  | [], _ => rfl
  | x :: xs, h => by
    cases hpx : p x with
    | true =>
      simp only [List.filter_cons, List.takeWhile_cons, hpx, ↓reduceIte]
      have h' : ∀ y ∈ xs.dropWhile p, p y = false := by
        simpa [List.dropWhile_cons, hpx] using h
      exact congrArg (x :: ·) (ioFilter_eq_takeWhile_of_none_after p xs h')
    | false =>
      simp only [List.filter_cons, List.takeWhile_cons, hpx, Bool.false_eq_true, ↓reduceIte]
      have hall : ∀ y ∈ x :: xs, p y = false := by
        simpa [List.dropWhile_cons, hpx] using h
      rw [List.filter_eq_nil_iff]
      intro y hy
      simp [hall y (List.mem_cons_of_mem _ hy)]

private theorem ioFilter_not_eq_dropWhile_of_none_after {γ : Type} (p : γ → Bool) :
    ∀ (l : List γ),
      (∀ y ∈ l.dropWhile p, p y = false) →
      l.filter (fun y => !p y) = l.dropWhile p
  | [], _ => rfl
  | x :: xs, h => by
    cases hpx : p x with
    | true =>
      simp only [List.filter_cons, List.dropWhile_cons, hpx, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      have h' : ∀ y ∈ xs.dropWhile p, p y = false := by
        simpa [List.dropWhile_cons, hpx] using h
      exact ioFilter_not_eq_dropWhile_of_none_after p xs h'
    | false =>
      simp only [List.filter_cons, List.dropWhile_cons, hpx, Bool.not_false, ↓reduceIte]
      have hall : ∀ y ∈ x :: xs, p y = false := by
        simpa [List.dropWhile_cons, hpx] using h
      congr 1
      rw [List.filter_eq_self]
      intro y hy
      simp [hall y (List.mem_cons_of_mem _ hy)]

/-- **`streamGroupBy_eq_groupBy`**: on any key-contiguous list, streaming ordered
grouping produces the exact same list of groups as `groupBy`. -/
theorem streamGroupBy_eq_groupBy {γ β : Type} [DecidableEq β] (key : γ → β) :
    ∀ (l : List γ), KeysContiguous key l → streamGroupBy key l = groupBy key l
  | [], _ => by simp [streamGroupBy, groupBy]
  | x :: xs, hc => by
    unfold KeysContiguous at hc
    obtain ⟨hnone, hrest⟩ := hc
    have hnone_b : ∀ y ∈ xs.dropWhile (fun z => decide (key z = key x)),
        decide (key y = key x) = false :=
      fun y hy => decide_eq_false (hnone y hy)
    have hf1 := ioFilter_eq_takeWhile_of_none_after (fun z => decide (key z = key x)) xs hnone_b
    have hf2 := ioFilter_not_eq_dropWhile_of_none_after (fun z => decide (key z = key x)) xs hnone_b
    unfold streamGroupBy groupBy
    rw [ioSpan_eq]
    dsimp only
    rw [hf1, hf2]
    exact congrArg ((x :: xs.takeWhile (fun z => decide (key z = key x))) :: ·)
      (streamGroupBy_eq_groupBy key (xs.dropWhile (fun z => decide (key z = key x))) hrest)
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (ioLength_dropWhile_le _ _)

private theorem ioPairwise_dropWhile {γ : Type} {R : γ → γ → Prop} (p : γ → Bool) :
    ∀ {l : List γ}, l.Pairwise R → (l.dropWhile p).Pairwise R
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    simp only [List.dropWhile_cons]
    split
    · exact ioPairwise_dropWhile p (List.pairwise_cons.mp h).2
    · exact h

private theorem ioMem_of_mem_dropWhile {γ : Type} (p : γ → Bool) :
    ∀ {l : List γ} {a : γ}, a ∈ l.dropWhile p → a ∈ l
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    simp only [List.dropWhile_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (ioMem_of_mem_dropWhile p h)
    · exact h

/-- Any list sorted by a `TotalPreorder` that distinguishes distinct keys is
automatically `KeysContiguous`. -/
theorem keysContiguous_of_sortedBy {γ β : Type} [DecidableEq β]
    {cmp : γ → γ → Ordering} (htp : TotalPreorder cmp) (key : γ → β)
    (hkey : ∀ a b, cmp a b = .eq ↔ key a = key b) :
    ∀ (l : List γ), SortedBy cmp l → KeysContiguous key l
  | [], _ => by simp [KeysContiguous]
  | x :: xs, hs => by
    unfold KeysContiguous
    simp only [SortedBy, List.pairwise_cons] at hs
    have hdrop_sorted : SortedBy cmp (xs.dropWhile (fun z => decide (key z = key x))) :=
      ioPairwise_dropWhile _ hs.2
    refine ⟨?_, keysContiguous_of_sortedBy htp key hkey _ hdrop_sorted⟩
    intro y hy heq
    cases hd : xs.dropWhile (fun z => decide (key z = key x)) with
    | nil => rw [hd] at hy; cases hy
    | cons d ds =>
      rw [hd] at hy hdrop_sorted
      have hdn : decide (key d = key x) = false :=
        ioHead_dropWhile_false (fun z => decide (key z = key x)) hd
      have hne_dx : key d ≠ key x := of_decide_eq_false hdn
      have hd_mem : d ∈ xs := by
        have hmem_drop : d ∈ xs.dropWhile (fun z => decide (key z = key x)) := by
          rw [hd]; exact List.mem_cons_self ..
        exact ioMem_of_mem_dropWhile _ hmem_drop
      rcases List.mem_cons.mp hy with rfl | hyds
      · exact hne_dx heq
      · simp only [SortedBy, List.pairwise_cons] at hdrop_sorted
        have hdx : cmp d x ≠ .lt := hs.1 d hd_mem
        have hyd : cmp y d ≠ .lt := hdrop_sorted.1 y hyds
        have hdy : cmp d y ≠ .gt := fun h => hyd ((htp.gt_iff_lt d y).mp h)
        have hxy : cmp x y = .eq := (hkey x y).mpr heq.symm
        have hyx : cmp y x = .eq := by rw [htp.swap, hxy]; rfl
        have hdx_ne_gt : cmp d x ≠ .gt :=
          htp.trans d y x hdy (by simp [hyx])
        have hdx_eq : cmp d x = .eq := by
          cases hc : cmp d x with
          | lt => exact absurd hc hdx
          | gt => exact absurd hc hdx_ne_gt
          | eq => rfl
        exact hne_dx ((hkey d x).mp hdx_eq)
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (ioLength_dropWhile_le _ _)

/-- **`graphOrderedAgg_sound`**: when SQL `GROUP BY ks` receives input rows
already ordered/key-contiguous by `ks` (e.g. from Cypher `ORDER BY` or an
indexed scan), streaming ordered grouping produces the exact same groups as
hash grouping `groupBy`. -/
theorem graphOrderedAgg_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (ks : List Expr) (kept : List (Level α))
    (hord : KeysContiguous (fun lv => evalKeys db (S ++ [lv]) ks) kept) :
    streamGroupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept =
      groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept :=
  streamGroupBy_eq_groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept hord

end GraphOrderedAgg

end InterestingOrdersFsm

/-! ## Part 2: `sort.subquery-drop` (`dropSubqueryOrderBy`) -/

section SubqueryOrderDrop

/-- Drop `ORDER BY` from an unwindowed (`offset = 0 ∧ limit = none`) `Select`,
recursing through `UNION ALL`. -/
def ioDropOrderUnwindowed : Select → Select
  | .mk d items froms filter grp _ 0 none => .mk d items froms filter grp [] 0 none
  | .unionAll names a b => .unionAll names (ioDropOrderUnwindowed a) (ioDropOrderUnwindowed b)
  | q => q

/-- Drop `ORDER BY` on all unwindowed `.derived` tables inside a `List Item`. -/
def ioDropDerivedItems : List Item → List Item
  | [] => []
  | .derived q :: rest => .derived (ioDropOrderUnwindowed q) :: ioDropDerivedItems rest
  | it :: rest => it :: ioDropDerivedItems rest

/-- Drop `ORDER BY` on all unwindowed `.derived` tables inside a `List From`. -/
def ioDropDerivedFroms : List From → List From
  | [] => []
  | .item (.derived q) :: rest => .item (.derived (ioDropOrderUnwindowed q)) :: ioDropDerivedFroms rest
  | .item it :: rest => .item it :: ioDropDerivedFroms rest
  | .leftJoin is on :: rest => .leftJoin (ioDropDerivedItems is) on :: ioDropDerivedFroms rest

/-- Drop `ORDER BY` inside a subquery whose result is only tested for emptiness (`EXISTS`),
also dropping `ORDER BY` inside unwindowed derived tables when `grp = none`. -/
def ioDropOrderForExists : Select → Select
  | .mk d items froms filter none _ 0 lim =>
    .mk d items (ioDropDerivedFroms froms) filter none [] 0 lim
  | .mk d items froms filter grp _ 0 lim =>
    .mk d items froms filter grp [] 0 lim
  | .unionAll names a b => .unionAll names (ioDropOrderForExists a) (ioDropOrderForExists b)
  | q => q

mutual
/-- Whether `e` evaluated in a global aggregate (`GROUP BY ()`) at level `lvl`
is invariant under permutations of the group rows and independent of `kept.headD []`. -/
def ioExprOrderInsensitive (lvl : Nat) : Expr → Bool
  | .col l _ _ => l < lvl
  | .lit _ | .countStar => true
  | .agg .count _ | .agg .countDistinct _ => true
  | .agg _ _ => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    ioExprOrderInsensitive lvl a && ioExprOrderInsensitive lvl b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a =>
    ioExprOrderInsensitive lvl a
  | .caseWhen arms e => ioArmsOrderInsensitive lvl arms && ioExprOrderInsensitive lvl e
  | .array xs | .fn _ xs => ioExprsOrderInsensitive lvl xs
  | .exists _ | .sub _ => false

def ioArmsOrderInsensitive (lvl : Nat) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest =>
    ioExprOrderInsensitive lvl c && ioExprOrderInsensitive lvl v &&
      ioArmsOrderInsensitive lvl rest

def ioExprsOrderInsensitive (lvl : Nat) : List Expr → Bool
  | [] => true
  | e :: rest => ioExprOrderInsensitive lvl e && ioExprsOrderInsensitive lvl rest
end

def ioItemsOrderInsensitive (lvl : Nat) (items : List (Expr × String)) : Bool :=
  items.all fun (e, _) => ioExprOrderInsensitive lvl e

/-- Local rewrite for `dropSubqueryOrderBy` at query depth `lvl`. -/
def ioDropSubquerySelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    if lim == some 0 then
      .mk d items (ioDropDerivedFroms froms) filter grp [] off lim
    else
      match grp with
      | some [] =>
        if ioItemsOrderInsensitive lvl items then
          .mk d items (ioDropDerivedFroms froms) filter (some []) [] off lim
        else
          .mk d items froms filter (some []) [] off lim
      | _ =>
        .mk d items froms filter grp ord off lim
  | .unionAll names a b => .unionAll names a b

mutual
private def ioDropExistsExpr : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (ioDropExistsExpr a) (ioDropExistsExpr b)
  | .arith op a b => .arith op (ioDropExistsExpr a) (ioDropExistsExpr b)
  | .and a b => .and (ioDropExistsExpr a) (ioDropExistsExpr b)
  | .or a b => .or (ioDropExistsExpr a) (ioDropExistsExpr b)
  | .strPred op a b => .strPred op (ioDropExistsExpr a) (ioDropExistsExpr b)
  | .not a => .not (ioDropExistsExpr a)
  | .isNull a => .isNull (ioDropExistsExpr a)
  | .isNotNull a => .isNotNull (ioDropExistsExpr a)
  | .size a => .size (ioDropExistsExpr a)
  | .abs a => .abs (ioDropExistsExpr a)
  | .agg fn a => .agg fn (ioDropExistsExpr a)
  | .caseWhen arms e => .caseWhen (ioDropExistsArms arms) (ioDropExistsExpr e)
  | .array xs => .array (ioDropExistsExprs xs)
  | .fn n xs => .fn n (ioDropExistsExprs xs)
  | .exists q => .exists (ioDropOrderForExists (ioDropExistsSelect q))
  | .sub q => .sub (ioDropExistsSelect q)

private def ioDropExistsArms : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (ioDropExistsExpr c, ioDropExistsExpr v) :: ioDropExistsArms rest

private def ioDropExistsExprs : List Expr → List Expr
  | [] => []
  | e :: rest => ioDropExistsExpr e :: ioDropExistsExprs rest

private def ioDropExistsExprLists : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => ioDropExistsExprs xs :: ioDropExistsExprLists rest

private def ioDropExistsNamedExprs : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, ioDropExistsExpr e) :: ioDropExistsNamedExprs rest

private def ioDropExistsKeyFilters : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, ioDropExistsExpr e) :: ioDropExistsKeyFilters rest

private def ioDropExistsItems : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (ioDropExistsExpr e, n) :: ioDropExistsItems rest

private def ioDropExistsItem : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => .derived (ioDropExistsSelect q)
  | .lateral q => .lateral (ioDropExistsSelect q)
  | .unnest e => .unnest (ioDropExistsExpr e)
  | .reach et near far tt tk sk => .reach et near far tt tk (ioDropExistsExprs sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (ioDropExistsExprs sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (ioDropExistsExprs sk) (ioDropExistsNamedExprs sc)
      (ioDropExistsExprLists prior) (ioDropExistsKeyFilters kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail (ioDropExistsSelect seed) et near far eid tt tk tc md
      (ioDropExistsKeyFilters kf)

private def ioDropExistsItemList : List Item → List Item
  | [] => []
  | i :: rest => ioDropExistsItem i :: ioDropExistsItemList rest

private def ioDropExistsFroms : List From → List From
  | [] => []
  | .item i :: rest => .item (ioDropExistsItem i) :: ioDropExistsFroms rest
  | .leftJoin is on :: rest =>
    .leftJoin (ioDropExistsItemList is) (ioDropExistsExpr on) :: ioDropExistsFroms rest

private def ioDropExistsOptExprs : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (ioDropExistsExprs ks)

private def ioDropExistsSelect : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (ioDropExistsItems items) (ioDropExistsFroms froms)
      (ioDropExistsExprs filter) (ioDropExistsOptExprs grp) ord off lim
  | .unionAll names a b =>
    .unionAll names (ioDropExistsSelect a) (ioDropExistsSelect b)
end

/-- **`dropSubqueryOrderBy`** (`sort.subquery-drop`): drops redundant `ORDER BY`
inside `EXISTS` (including unwindowed derived tables inside `EXISTS`), inside
`LIMIT 0` queries, and inside unwindowed derived tables beneath order-insensitive
global aggregates. -/
def dropSubqueryOrderBy (q : Query) : Query :=
  (ioDropExistsSelect q).transformBottomUp (fun _ it => it) ioDropSubquerySelect 0

private theorem ioDropExistsItems_names :
    ∀ its : List (Expr × String), (ioDropExistsItems its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [ioDropExistsItems, ioDropExistsItems_names rest]

private theorem ioDropExistsSelect_outputNames :
    ∀ q : Select, (ioDropExistsSelect q).outputNames = q.outputNames
  | .mk .. => by simp [ioDropExistsSelect, Select.outputNames, ioDropExistsItems_names]
  | .unionAll .. => rfl

private theorem ioDropSubquerySelect_outputNames (lvl : Nat) :
    ∀ q : Select, (ioDropSubquerySelect lvl q).outputNames = q.outputNames
  | .mk d items froms filter grp ord off lim => by
    simp only [ioDropSubquerySelect]
    split
    · rfl
    · cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil =>
          dsimp only
          split <;> rfl
        | cons _ _ => rfl
  | .unionAll .. => rfl

theorem dropSubqueryOrderBy_outputNames (q : Query) :
    (dropSubqueryOrderBy q).outputNames = q.outputNames := by
  unfold dropSubqueryOrderBy
  rw [Select.transformBottomUp_outputNames _ _ ioDropSubquerySelect_outputNames 0,
    ioDropExistsSelect_outputNames]

section SubqueryDropSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ioPerm_flatMap {β γ : Type} {xs ys : List β} {f g : β → List γ}
    (hp : xs.Perm ys) (hfg : ∀ x, (f x).Perm (g x)) :
    (xs.flatMap f).Perm (ys.flatMap g) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih =>
    simp only [List.flatMap_cons]
    exact (hfg x).append ih
  | swap x y l =>
    simp only [List.flatMap_cons]
    have h1 : (f y ++ (f x ++ l.flatMap f)).Perm (f x ++ (f y ++ l.flatMap f)) := by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    have h2 : (f x ++ (f y ++ l.flatMap f)).Perm (g x ++ (g y ++ l.flatMap g)) :=
      (hfg x).append ((hfg y).append (by
        clear h1
        induction l with
        | nil => exact .nil
        | cons z zs ihz =>
          simp only [List.flatMap_cons]
          exact (hfg z).append ihz))
    exact h1.trans h2
  | trans _ _ ih1 ih2 =>
    have hrefl : ∀ l : List β, (l.flatMap g).Perm (l.flatMap f) := fun l => by
      induction l with
      | nil => exact .nil
      | cons z zs ih => simp only [List.flatMap_cons]; exact (hfg z).symm.append ih
    exact ih1.trans ((hrefl _).trans ih2)

private theorem ioEvalSelect_dropOrderUnwindowed_perm (db : Tables α) (S : Stack α) :
    ∀ q : Select, (evalSelect db S (ioDropOrderUnwindowed q)).Perm (evalSelect db S q)
  | .mk d items froms filter grp ord off lim => by
    cases off with
    | succ _ => exact .refl _
    | zero =>
      cases lim with
      | some _ => exact .refl _
      | none =>
        dsimp only [ioDropOrderUnwindowed]
        unfold evalSelect
        dsimp only [window]
        rw [List.drop_zero, List.drop_zero, orderRows_nil]
        exact (orderRows_perm ord _).symm
  | .unionAll names a b => by
    simp only [ioDropOrderUnwindowed, evalSelect]
    exact ((ioEvalSelect_dropOrderUnwindowed_perm db S a).map _).append
      ((ioEvalSelect_dropOrderUnwindowed_perm db S b).map _)

private theorem ioDropDerivedItems_map_nullRow :
    ∀ is : List Item,
      (ioDropDerivedItems is).map (fun _ => nullRow (α := α)) =
        is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | .derived _ :: rest => by simp [ioDropDerivedItems, ioDropDerivedItems_map_nullRow rest]
  | .table _ :: rest | .lateral _ :: rest | .unnest _ :: rest
  | .recTrail .. :: rest | .magicRecTrail .. :: rest
  | .reach .. :: rest | .minDepthReach .. :: rest | .windowAgg .. :: rest => by
    simp [ioDropDerivedItems, ioDropDerivedItems_map_nullRow rest]

private theorem ioCrossItems_dropDerived_perm (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc₁ acc₂ : List (Level α)),
      acc₁.Perm acc₂ →
      (crossItems db S (ioDropDerivedItems is) acc₁).Perm (crossItems db S is acc₂)
  | [], _, _, hp => hp
  | i :: rest, acc₁, acc₂, hp => by
    cases i with
    | derived q =>
      simp only [ioDropDerivedItems, crossItems]
      apply ioCrossItems_dropDerived_perm db S rest
      exact ioPerm_flatMap hp fun lv =>
        ((ioEvalSelect_dropOrderUnwindowed_perm db S q).map lookupCell).map _
    | table _ | lateral _ | unnest _
    | recTrail _ _ _ _ _ _ _ _ _ _ _ _ | magicRecTrail _ _ _ _ _ _ _ _ _ _
    | reach _ _ _ _ _ _ | minDepthReach _ _ _ _ _ _ | windowAgg _ _ _ _ =>
      simp only [ioDropDerivedItems, crossItems]
      apply ioCrossItems_dropDerived_perm db S rest
      exact ioPerm_flatMap hp fun _ => .refl _

private theorem ioPerm_isEmpty {γ : Type} {xs ys : List γ} (hp : xs.Perm ys) :
    xs.isEmpty = ys.isEmpty := by
  cases xs with
  | nil => cases ys with | nil => rfl | cons _ _ => exact absurd hp.length_eq (by simp)
  | cons _ _ => cases ys with | nil => exact absurd hp.length_eq (by simp) | cons _ _ => rfl

private theorem ioEvalFroms_dropDerived_perm (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc₁ acc₂ : List (Level α)),
      acc₁.Perm acc₂ →
      (evalFroms db S (ioDropDerivedFroms fs) acc₁).Perm (evalFroms db S fs acc₂)
  | [], _, _, hp => hp
  | .item i :: rest, acc₁, acc₂, hp => by
    cases i with
    | derived q =>
      simp only [ioDropDerivedFroms, evalFroms]
      apply ioEvalFroms_dropDerived_perm db S rest
      exact ioPerm_flatMap hp fun lv =>
        ((ioEvalSelect_dropOrderUnwindowed_perm db S q).map lookupCell).map _
    | table _ | lateral _ | unnest _
    | recTrail _ _ _ _ _ _ _ _ _ _ _ _ | magicRecTrail _ _ _ _ _ _ _ _ _ _
    | reach _ _ _ _ _ _ | minDepthReach _ _ _ _ _ _ | windowAgg _ _ _ _ =>
      simp only [ioDropDerivedFroms, evalFroms]
      apply ioEvalFroms_dropDerived_perm db S rest
      exact ioPerm_flatMap hp fun _ => .refl _
  | .leftJoin is on :: rest, acc₁, acc₂, hp => by
    simp only [ioDropDerivedFroms, evalFroms]
    apply ioEvalFroms_dropDerived_perm db S rest
    refine ioPerm_flatMap hp fun lv => ?_
    have hms : ((crossItems db S (ioDropDerivedItems is) [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on)).Perm
        ((crossItems db S is [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on)) :=
      (ioCrossItems_dropDerived_perm db S is [lv] [lv] (.refl _)).filter _
    rw [ioPerm_isEmpty hms, ioDropDerivedItems_map_nullRow]
    split
    · exact .refl _
    · exact hms

private theorem ioPerm_of_nodup_mem {γ : Type} [DecidableEq γ] :
    ∀ {xs ys : List γ}, xs.Nodup → ys.Nodup → (∀ z, z ∈ xs ↔ z ∈ ys) → xs.Perm ys
  | [], ys, _, _, hmem => by
    cases ys with
    | nil => exact .nil
    | cons y _ => exact absurd ((hmem y).mpr (List.mem_cons_self ..)) (by simp)
  | x :: xs, ys, hnx, hny, hmem => by
    obtain ⟨hx_not, hnx'⟩ := List.nodup_cons.mp hnx
    have hx_in : x ∈ ys := (hmem x).mp (List.mem_cons_self ..)
    obtain ⟨ys₁, ys₂, rfl⟩ := List.append_of_mem hx_in
    have hny_split : (x :: (ys₁ ++ ys₂)).Nodup :=
      (List.perm_middle.nodup_iff).mp hny
    obtain ⟨hx_not_y, hny'⟩ := List.nodup_cons.mp hny_split
    have hsub : ∀ z, z ∈ xs ↔ z ∈ ys₁ ++ ys₂ := by
      intro z
      have hz := hmem z
      simp only [List.mem_cons, List.mem_append] at hz ⊢
      constructor
      · intro hzx
        have hne : z ≠ x := fun heq => hx_not (heq ▸ hzx)
        rcases hz.mp (Or.inr hzx) with h1 | h2 | h3
        · exact Or.inl h1
        · exact absurd h2 hne
        · exact Or.inr h3
      · intro hzy
        have hne : z ≠ x := fun heq => hx_not_y (by simpa [heq] using hzy)
        have hzy' : z ∈ ys₁ ∨ z = x ∨ z ∈ ys₂ := by
          rcases hzy with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        rcases hz.mpr hzy' with rfl | hzx
        · exact absurd rfl hne
        · exact hzx
    exact ((ioPerm_of_nodup_mem hnx' hny' hsub).cons x).trans List.perm_middle.symm

private theorem ioPerm_uniqueBy_id {γ : Type} [DecidableEq γ] {xs ys : List γ}
    (hp : xs.Perm ys) : (uniqueBy id xs).Perm (uniqueBy id ys) := by
  have hnodup : ∀ l : List γ, (uniqueBy id l).Nodup := fun l => by
    induction l with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      simp only [uniqueBy]
      split
      · exact ih
      · rename_i hnot
        rw [List.nodup_cons]
        refine ⟨fun hmem => ?_, ih⟩
        have hmem' : a ∈ as := mem_uniqueBy_id.mp hmem
        exact hnot (List.any_eq_true.mpr ⟨a, hmem', by simp⟩)
  exact ioPerm_of_nodup_mem (hnodup xs) (hnodup ys) fun z => by
    simp only [mem_uniqueBy_id]
    exact hp.mem_iff

/-- **`dropSubqueryOrderBy_perm`**: dropping `ORDER BY` on all unwindowed derived
tables of a `SELECT` (with `grp = none`, `offset = 0`, `limit = none`) preserves
the result multiset (`List.Perm`). -/
theorem dropSubqueryOrderBy_perm (db : Tables α) (d : Bool) (items : List (Expr × String))
    (froms : List From) (filter : List Expr) (ord : OrderSpec) :
    (evalQuery db (.mk d items (ioDropDerivedFroms froms) filter none ord 0 none)).Perm
      (evalQuery db (.mk d items froms filter none ord 0 none)) := by
  simp only [evalQuery, evalSelect, window, List.drop_zero]
  have hkept : ((evalFroms db [] (ioDropDerivedFroms froms) [[]]).filter fun lv =>
        holdsAll db ([] ++ [lv]) filter).Perm
      ((evalFroms db [] froms [[]]).filter fun lv => holdsAll db ([] ++ [lv]) filter) :=
    (ioEvalFroms_dropDerived_perm db [] froms [[]] [[]] (.refl _)).filter _
  have hout :
      (((evalFroms db [] (ioDropDerivedFroms froms) [[]]).filter fun lv =>
            holdsAll db ([] ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
          fun p => evalItems db ([] ++ [p.1]) p.2 items).Perm
      (((evalFroms db [] froms [[]]).filter fun lv =>
            holdsAll db ([] ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
          fun p => evalItems db ([] ++ [p.1]) p.2 items) :=
    (hkept.map _).map _
  have hd :
      (if d then uniqueBy id (((evalFroms db [] (ioDropDerivedFroms froms) [[]]).filter fun lv =>
            holdsAll db ([] ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
          fun p => evalItems db ([] ++ [p.1]) p.2 items)
        else (((evalFroms db [] (ioDropDerivedFroms froms) [[]]).filter fun lv =>
            holdsAll db ([] ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
          fun p => evalItems db ([] ++ [p.1]) p.2 items)).Perm
      (if d then uniqueBy id (((evalFroms db [] froms [[]]).filter fun lv =>
            holdsAll db ([] ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
          fun p => evalItems db ([] ++ [p.1]) p.2 items)
        else (((evalFroms db [] froms [[]]).filter fun lv =>
            holdsAll db ([] ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
          fun p => evalItems db ([] ++ [p.1]) p.2 items)) := by
    cases d
    · exact hout
    · exact ioPerm_uniqueBy_id hout
  exact ((orderRows_perm ord _).trans hd).trans (orderRows_perm ord _).symm

private theorem ioSortBy_isEmpty {γ : Type} (lt : γ → γ → Bool) (l : List γ) :
    (sortBy lt l).isEmpty = l.isEmpty := by
  cases l with
  | nil => rfl
  | cons x xs =>
    have hmem : x ∈ sortBy lt (x :: xs) := mem_sortBy.mpr (List.mem_cons_self ..)
    cases hs : sortBy lt (x :: xs) with
    | nil => rw [hs] at hmem; cases hmem
    | cons _ _ => rfl

private theorem ioWindow_zero_isEmpty (lim : Option Nat) (ord : OrderSpec)
    (rows : List (OutRow α)) :
    (window 0 lim (orderRows [] rows)).isEmpty = (window 0 lim (orderRows ord rows)).isEmpty := by
  cases lim with
  | none => simp only [window, List.drop_zero, orderRows_nil, orderRows, ioSortBy_isEmpty]
  | some n =>
    cases n with
    | zero => simp [window]
    | succ m =>
      have htake : ∀ l : List (OutRow α), (l.take (m + 1)).isEmpty = l.isEmpty := by
        intro l; cases l <;> rfl
      simp only [window, List.drop_zero, orderRows_nil, htake, orderRows, ioSortBy_isEmpty]

private theorem ioWindow_zero_perm_isEmpty (lim : Option Nat) {r₁ r₂ : List (OutRow α)}
    (hp : r₁.Perm r₂) :
    (window 0 lim r₁).isEmpty = (window 0 lim r₂).isEmpty := by
  cases lim with
  | none => simpa [window] using ioPerm_isEmpty hp
  | some n =>
    cases n with
    | zero => simp [window]
    | succ m =>
      have htake : ∀ l : List (OutRow α), (l.take (m + 1)).isEmpty = l.isEmpty := by
        intro l; cases l <;> rfl
      simp only [window, List.drop_zero, htake]
      exact ioPerm_isEmpty hp

private theorem ioEvalSelect_dropOrderForExists_isEmpty (db : Tables α) (S : Stack α) :
    ∀ q : Select, (evalSelect db S (ioDropOrderForExists q)).isEmpty = (evalSelect db S q).isEmpty
  | .mk d items froms filter grp ord off lim => by
    cases off with
    | succ _ => cases grp <;> rfl
    | zero =>
      cases grp with
      | none =>
        simp only [ioDropOrderForExists, evalSelect]
        have hkept : ((evalFroms db S (ioDropDerivedFroms froms) [[]]).filter fun lv =>
              holdsAll db (S ++ [lv]) filter).Perm
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) :=
          (ioEvalFroms_dropDerived_perm db S froms [[]] [[]] (.refl _)).filter _
        have hout :
            (((evalFroms db S (ioDropDerivedFroms froms) [[]]).filter fun lv =>
                  holdsAll db (S ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
                fun p => evalItems db (S ++ [p.1]) p.2 items).Perm
            (((evalFroms db S froms [[]]).filter fun lv =>
                  holdsAll db (S ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
                fun p => evalItems db (S ++ [p.1]) p.2 items) :=
          (hkept.map _).map _
        have hd :
            (if d then uniqueBy id (((evalFroms db S (ioDropDerivedFroms froms) [[]]).filter fun lv =>
                  holdsAll db (S ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
                fun p => evalItems db (S ++ [p.1]) p.2 items)
              else (((evalFroms db S (ioDropDerivedFroms froms) [[]]).filter fun lv =>
                  holdsAll db (S ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
                fun p => evalItems db (S ++ [p.1]) p.2 items)).Perm
            (if d then uniqueBy id (((evalFroms db S froms [[]]).filter fun lv =>
                  holdsAll db (S ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
                fun p => evalItems db (S ++ [p.1]) p.2 items)
              else (((evalFroms db S froms [[]]).filter fun lv =>
                  holdsAll db (S ++ [lv]) filter).map (fun lv => (lv, [lv])) |>.map
                fun p => evalItems db (S ++ [p.1]) p.2 items)) := by
          cases d
          · exact hout
          · exact ioPerm_uniqueBy_id hout
        have hord : (orderRows [] _).Perm (orderRows ord _) :=
          ((orderRows_perm [] _).trans hd).trans (orderRows_perm ord _).symm
        exact ioWindow_zero_perm_isEmpty lim hord
      | some ks =>
        dsimp only [ioDropOrderForExists]
        unfold evalSelect
        exact ioWindow_zero_isEmpty lim ord _
  | .unionAll names a b => by
    have happ : ∀ (xs ys : List (OutRow α)), (xs ++ ys).isEmpty = (xs.isEmpty && ys.isEmpty) := by
      intro xs ys; cases xs <;> rfl
    have hmap : ∀ (f : OutRow α → OutRow α) (xs : List (OutRow α)), (xs.map f).isEmpty = xs.isEmpty := by
      intro f xs; cases xs <;> rfl
    simp only [ioDropOrderForExists, evalSelect, happ, hmap,
      ioEvalSelect_dropOrderForExists_isEmpty db S a,
      ioEvalSelect_dropOrderForExists_isEmpty db S b]

private theorem ioLookupCol_lt (S : Stack α) (lv₁ lv₂ : Level α) {l p : Nat} {c : String}
    (hlt : l < S.length) :
    lookupCol (S ++ [lv₁]) l p c = lookupCol (S ++ [lv₂]) l p c := by
  simp only [lookupCol, List.getElem?_append_left hlt]

private theorem ioPerm_filterMap {β γ : Type} (f : β → Option γ) {xs ys : List β}
    (hp : xs.Perm ys) : (xs.filterMap f).Perm (ys.filterMap f) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih =>
    simp only [List.filterMap_cons]
    cases f x
    · exact ih
    · exact ih.cons _
  | swap x y l =>
    simp only [List.filterMap_cons]
    cases f x <;> cases f y
    · exact .refl _
    · exact .refl _
    · exact .refl _
    · exact .swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem ioDropLast_append_singleton {γ : Type} (xs : List γ) (x : γ) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      simp only [List.cons_append, List.dropLast] at ih ⊢
      exact congrArg (a :: ·) ih

mutual
private theorem ioEvalExpr_orderInsensitive (db : Tables α) (S : Stack α)
    (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)} (hgp : g₁.Perm g₂) :
    ∀ e : Expr, ioExprOrderInsensitive S.length e = true →
      evalExpr db (S ++ [lv₁]) g₁ e = evalExpr db (S ++ [lv₂]) g₂ e
  | .col l p c, h => by
    simp only [ioExprOrderInsensitive, decide_eq_true_eq] at h
    simp only [evalExpr, ioLookupCol_lt S lv₁ lv₂ h]
  | .lit _, _ => rfl
  | .countStar, _ => by
    simp only [evalExpr, hgp.length_eq]
  | .agg .count a, _ => by
    simp only [evalExpr, aggCells, ioDropLast_append_singleton]
    have hp := ioPerm_filterMap id (hgp.map fun lv => evalExpr db (S ++ [lv]) [] a)
    rw [hp.length_eq]
  | .agg .countDistinct a, _ => by
    simp only [evalExpr, aggCells, ioDropLast_append_singleton]
    have hp := ioPerm_uniqueBy_id (ioPerm_filterMap id (hgp.map fun lv => evalExpr db (S ++ [lv]) [] a))
    rw [hp.length_eq]
  | .agg .sum _, h | .agg .avg _, h | .agg .min _, h | .agg .max _, h
  | .agg .collect _, h | .agg .collectList _, h | .agg .collectDistinct _, h => by
    simp [ioExprOrderInsensitive] at h
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [ioExprOrderInsensitive, Bool.and_eq_true] at h
    simp only [evalExpr, ioEvalExpr_orderInsensitive db S lv₁ lv₂ hgp a h.1,
      ioEvalExpr_orderInsensitive db S lv₁ lv₂ hgp b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [ioExprOrderInsensitive] at h
    simp only [evalExpr, ioEvalExpr_orderInsensitive db S lv₁ lv₂ hgp a h]
  | .caseWhen arms e, h => by
    simp only [ioExprOrderInsensitive, Bool.and_eq_true] at h
    simp only [evalExpr, ioEvalArms_orderInsensitive db S lv₁ lv₂ hgp arms h.1,
      ioEvalExpr_orderInsensitive db S lv₁ lv₂ hgp e h.2]
  | .array xs, h | .fn _ xs, h => by
    simp only [ioExprOrderInsensitive] at h
    simp only [evalExpr, ioEvalValues_orderInsensitive db S lv₁ lv₂ hgp xs h]
  | .exists _, h | .sub _, h => by simp [ioExprOrderInsensitive] at h

private theorem ioEvalArms_orderInsensitive (db : Tables α) (S : Stack α)
    (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)} (hgp : g₁.Perm g₂) :
    ∀ arms : List (Expr × Expr), ioArmsOrderInsensitive S.length arms = true →
      evalArms db (S ++ [lv₁]) g₁ arms = evalArms db (S ++ [lv₂]) g₂ arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [ioArmsOrderInsensitive, Bool.and_eq_true] at h
    simp only [evalArms,
      ioEvalExpr_orderInsensitive db S lv₁ lv₂ hgp c h.1.1,
      ioEvalExpr_orderInsensitive db S lv₁ lv₂ hgp v h.1.2,
      ioEvalArms_orderInsensitive db S lv₁ lv₂ hgp rest h.2]

private theorem ioEvalValues_orderInsensitive (db : Tables α) (S : Stack α)
    (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)} (hgp : g₁.Perm g₂) :
    ∀ xs : List Expr, ioExprsOrderInsensitive S.length xs = true →
      evalValues db (S ++ [lv₁]) g₁ xs = evalValues db (S ++ [lv₂]) g₂ xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [ioExprsOrderInsensitive, Bool.and_eq_true] at h
    simp only [evalValues,
      ioEvalExpr_orderInsensitive db S lv₁ lv₂ hgp e h.1,
      ioEvalValues_orderInsensitive db S lv₁ lv₂ hgp rest h.2]
end

private theorem ioEvalItems_orderInsensitive (db : Tables α) (S : Stack α)
    (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)} (hgp : g₁.Perm g₂) :
    ∀ items : List (Expr × String), ioItemsOrderInsensitive S.length items = true →
      evalItems db (S ++ [lv₁]) g₁ items = evalItems db (S ++ [lv₂]) g₂ items
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp only [ioItemsOrderInsensitive, List.all_cons, Bool.and_eq_true] at h
    simp only [evalItems, ioEvalExpr_orderInsensitive db S lv₁ lv₂ hgp e h.1,
      ioEvalItems_orderInsensitive db S lv₁ lv₂ hgp rest h.2]

private theorem ioDropSubquerySelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (ioDropSubquerySelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [ioDropSubquerySelect]
    split
    · rename_i hlim
      have hlim' : lim = some 0 := by simpa using hlim
      subst hlim'
      simp [evalSelect, window]
    · cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil =>
          dsimp only
          split
          · rename_i hins
            simp only [evalSelect]
            have hkept : ((evalFroms db S (ioDropDerivedFroms froms) [[]]).filter fun lv =>
                  holdsAll db (S ++ [lv]) filter).Perm
                ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) :=
              (ioEvalFroms_dropDerived_perm db S froms [[]] [[]] (.refl _)).filter _
            have hitem := ioEvalItems_orderInsensitive db S
              (((evalFroms db S (ioDropDerivedFroms froms) [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) filter).headD [])
              (((evalFroms db S froms [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) filter).headD [])
              hkept items hins
            simp only [List.map_cons, List.map_nil, hitem]
            cases d <;> rfl
          · simp only [evalSelect]
            cases d <;> rfl
        | cons _ _ => rfl

private theorem ioDropExistsItemList_map_nullRow :
    ∀ is : List Item,
      (ioDropExistsItemList is).map (fun _ => nullRow (α := α)) =
        is.map (fun _ => nullRow (α := α))
  | [] => rfl
  | _ :: rest => by simp [ioDropExistsItemList, ioDropExistsItemList_map_nullRow rest]

mutual
private theorem ioEvalExpr_dropExists (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (ioDropExistsExpr e) = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [ioDropExistsExpr, evalExpr,
      ioEvalExpr_dropExists db S grp a, ioEvalExpr_dropExists db S grp b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [ioDropExistsExpr, evalExpr, ioEvalExpr_dropExists db S grp a]
  | .caseWhen arms e => by
    simp only [ioDropExistsExpr, evalExpr,
      ioEvalArms_dropExists db S grp arms, ioEvalExpr_dropExists db S grp e]
  | .array xs | .fn _ xs => by
    simp only [ioDropExistsExpr, evalExpr, ioEvalValues_dropExists db S grp xs]
  | .agg fn a => by
    simp only [ioDropExistsExpr, evalExpr]
    congr 1
    exact List.map_congr_left fun lv _ => ioEvalExpr_dropExists db (S.dropLast ++ [lv]) [] a
  | .exists q => by
    simp only [ioDropExistsExpr, evalExpr,
      ioEvalSelect_dropOrderForExists_isEmpty db S (ioDropExistsSelect q),
      ioEvalSelect_dropExists db S q]
  | .sub q => by
    simp only [ioDropExistsExpr, evalExpr, ioEvalSelect_dropExists db S q]

private theorem ioEvalArms_dropExists (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ arms : List (Expr × Expr),
      evalArms db S grp (ioDropExistsArms arms) = evalArms db S grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [ioDropExistsArms, evalArms,
      ioEvalExpr_dropExists db S grp c, ioEvalExpr_dropExists db S grp v,
      ioEvalArms_dropExists db S grp rest]

private theorem ioEvalValues_dropExists (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (ioDropExistsExprs xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [ioDropExistsExprs, evalValues,
      ioEvalExpr_dropExists db S grp e, ioEvalValues_dropExists db S grp rest]

private theorem ioEvalValueLists_dropExists (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr),
      evalValueLists db S grp (ioDropExistsExprLists xss) = evalValueLists db S grp xss
  | [] => rfl
  | xs :: rest => by
    simp only [ioDropExistsExprLists, evalValueLists,
      ioEvalValues_dropExists db S grp xs, ioEvalValueLists_dropExists db S grp rest]

private theorem ioEvalNamedExprs_dropExists (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S grp (ioDropExistsNamedExprs xs) = evalNamedExprs db S grp xs
  | [] => rfl
  | (_, e) :: rest => by
    simp only [ioDropExistsNamedExprs, evalNamedExprs,
      ioEvalExpr_dropExists db S grp e, ioEvalNamedExprs_dropExists db S grp rest]

private theorem ioEvalKeyFilters_dropExists (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S grp (ioDropExistsKeyFilters kf) = evalKeyFilters db S grp kf
  | [] => rfl
  | (_, e) :: rest => by
    simp only [ioDropExistsKeyFilters, evalKeyFilters,
      ioEvalExpr_dropExists db S grp e, ioEvalKeyFilters_dropExists db S grp rest]

private theorem ioEvalItems_dropExists (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ its : List (Expr × String),
      evalItems db S grp (ioDropExistsItems its) = evalItems db S grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [ioDropExistsItems, evalItems,
      ioEvalExpr_dropExists db S grp e, ioEvalItems_dropExists db S grp rest]

private theorem ioEvalItem_dropExists (db : Tables α) (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur (ioDropExistsItem it) = evalItem db S cur it
  | .table _ | .windowAgg .. => rfl
  | .derived q => by simp only [ioDropExistsItem, evalItem, ioEvalSelect_dropExists db S q]
  | .lateral q => by simp only [ioDropExistsItem, evalItem, ioEvalSelect_dropExists db (S ++ [cur]) q]
  | .unnest e => by simp only [ioDropExistsItem, evalItem, ioEvalExpr_dropExists db (S ++ [cur]) [] e]
  | .reach .. => by simp only [ioDropExistsItem, evalItem, ioEvalValues_dropExists db (S ++ [cur]) [] _]
  | .minDepthReach .. => by simp only [ioDropExistsItem, evalItem, ioEvalValues_dropExists db (S ++ [cur]) [] _]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp only [ioDropExistsItem, evalItem,
      ioEvalValues_dropExists db (S ++ [cur]) [] sk,
      ioEvalNamedExprs_dropExists db (S ++ [cur]) [] sc,
      ioEvalValueLists_dropExists db (S ++ [cur]) [] prior,
      ioEvalKeyFilters_dropExists db (S ++ [cur]) [] kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp only [ioDropExistsItem, evalItem,
      ioEvalSelect_dropExists db S seed,
      ioEvalKeyFilters_dropExists db S [] kf]

private theorem ioCrossItems_dropExists (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (ioDropExistsItemList is) acc = crossItems db S is acc
  | [], _ => rfl
  | i :: rest, acc => by
    simp only [ioDropExistsItemList, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (ioDropExistsItem i)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [ioEvalItem_dropExists db S lv i]
    rw [hstep]
    exact ioCrossItems_dropExists db S rest _

private theorem ioEvalFroms_dropExists (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (ioDropExistsFroms fs) acc = evalFroms db S fs acc
  | [], _ => rfl
  | .item i :: rest, acc => by
    simp only [ioDropExistsFroms, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (ioDropExistsItem i)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [ioEvalItem_dropExists db S lv i]
    rw [hstep]
    exact ioEvalFroms_dropExists db S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [ioDropExistsFroms, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S (ioDropExistsItemList is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (ioDropExistsExpr on))
          if ms.isEmpty then [lv ++ (ioDropExistsItemList is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [ioCrossItems_dropExists db S is [lv], ioDropExistsItemList_map_nullRow]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (ioDropExistsExpr on))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => congrArg isTrue (ioEvalExpr_dropExists db (S ++ [lv']) [] on)
      rw [hfilt]
    rw [hstep]
    exact ioEvalFroms_dropExists db S rest _

private theorem ioEvalSelect_dropExists (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (ioDropExistsSelect q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [ioEvalFroms_dropExists db S froms [[]]]
      apply List.filter_congr; intro cur _
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues, ioEvalValues_dropExists db (S ++ [cur]) [] filter]
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [ioDropExistsOptExprs, ioDropExistsExprs]
          have hkeys : (fun cur => evalKeys db (S ++ [cur]) (ioDropExistsExpr k :: ioDropExistsExprs ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact ioEvalValues_dropExists db (S ++ [cur]) [] (k :: ks')
          rw [hkeys]
    · intro pr
      exact ioEvalItems_dropExists db (S ++ [pr.1]) pr.2 items
  | .unionAll names a b => by
    simp only [ioDropExistsSelect, evalSelect,
      ioEvalSelect_dropExists db S a, ioEvalSelect_dropExists db S b]
end

/-- **`dropSubqueryOrderBy_sound`**: exact `evalQuery` preservation for
`dropSubqueryOrderBy` (unconditional over all `[Scalar α] [DecidableEq α]`). -/
theorem dropSubqueryOrderBy_sound (db : Tables α) (q : Query) :
    evalQuery db (dropSubqueryOrderBy q) = evalQuery db q := by
  unfold dropSubqueryOrderBy evalQuery
  have h1 := evalSelect_transformBottomUp (db := db) (onItem := fun _ it => it)
    (onSelect := ioDropSubquerySelect) (fun _ _ _ => rfl)
    (fun S s => ioDropSubquerySelect_sound db S s) [] (ioDropExistsSelect q)
  exact h1.trans (ioEvalSelect_dropExists db [] q)

end SubqueryDropSound

end SubqueryOrderDrop

/-! ## Part 3: `sort.topn` (`TopNPlan`, `classifyTopN`, `topNPushdown`) -/

section TopNPushdown

/-- Classification of Top-N query shapes. -/
inductive TopNPlan where
  | none
  | topN (ord : OrderSpec) (offset : Nat) (limit : Nat)
  | topNUnionAll (ord : OrderSpec) (offset : Nat) (limit : Nat) (branchLimit : Nat)
  deriving DecidableEq, Repr

/-- First index of `c` in `names`, if present. -/
private def ioIndexOf (c : String) : List String → Option Nat
  | [] => none
  | nm :: rest => if nm == c then some 0 else (ioIndexOf c rest).map (· + 1)

/-- Whether every `UNION ALL` branch inside `q` has matching output width. -/
private def ioSelectRowLenOk : Select → Bool
  | .mk .. => true
  | .unionAll names a b =>
    a.outputNames.length == names.length && b.outputNames.length == names.length &&
      ioSelectRowLenOk a && ioSelectRowLenOk b

/-- Map an outer `ORDER BY` spec through `items` to column ordinals of `UNION ALL`
with output names `names` at query level `lvl`. -/
private def ioMapOrderToUnion (lvl : Nat) (items : List (Expr × String))
    (names : List String) : OrderSpec → Option OrderSpec
  | [] => some []
  | (idx, dir, nulls) :: rest =>
    match items[idx]? with
    | some (.col l 0 c, _) =>
      if l == lvl then
        match ioIndexOf c names, ioMapOrderToUnion lvl items names rest with
        | some j, some rest' => some ((j, dir, nulls) :: rest')
        | _, _ => none
      else none
    | _ => none

/-- Push `ORDER BY innerOrd LIMIT m` into unwindowed branches of a `UNION ALL`. -/
private def ioPushTopNBranch (innerOrd : OrderSpec) (m : Nat) : Select → Select
  | .mk d items froms filter grp [] 0 none =>
    .mk d items froms filter grp innerOrd 0 (some m)
  | .unionAll names a b =>
    .unionAll names (ioPushTopNBranch innerOrd m a) (ioPushTopNBranch innerOrd m b)
  | q => q

/-- Classify a top-level query into a `TopNPlan`. -/
def classifyTopN : Query → TopNPlan
  | .mk false items [.item (.derived (.unionAll names a b))] [] none ord off (some k) =>
    if !ord.isEmpty && ioSelectRowLenOk (.unionAll names a b) then
      match ioMapOrderToUnion 0 items names ord with
      | some _ => .topNUnionAll ord off k (off + k)
      | none => .topN ord off k
    else if !ord.isEmpty then .topN ord off k
    else .none
  | .mk _ _ _ _ _ ord off (some k) =>
    if !ord.isEmpty then .topN ord off k else .none
  | _ => .none

/-- Local `sort.topn` rewrite at depth `lvl`: pushes `ORDER BY ... LIMIT (off + k)`
into unwindowed `UNION ALL` branches beneath an outer Top-N `SELECT`. -/
def topNPushdownSelect (lvl : Nat) : Select → Select
  | .mk false items [.item (.derived (.unionAll names a b))] [] none ord off (some k) =>
    if !ord.isEmpty && ioSelectRowLenOk (.unionAll names a b) then
      match ioMapOrderToUnion lvl items names ord with
      | some innerOrd =>
        let m := off + k
        .mk false items
          [.item (.derived (.unionAll names (ioPushTopNBranch innerOrd m a)
            (ioPushTopNBranch innerOrd m b)))]
          [] none ord off (some k)
      | none =>
        .mk false items [.item (.derived (.unionAll names a b))] [] none ord off (some k)
    else
      .mk false items [.item (.derived (.unionAll names a b))] [] none ord off (some k)
  | q => q

/-- **`topNPushdown`** (`sort.topn`): bottom-up Top-N pushdown into `UNION ALL` branches. -/
def topNPushdown (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) topNPushdownSelect 0

private theorem topNPushdownSelect_outputNames (lvl : Nat) (q : Select) :
    (topNPushdownSelect lvl q).outputNames = q.outputNames := by
  unfold topNPushdownSelect
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem topNPushdown_outputNames (q : Query) :
    (topNPushdown q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ topNPushdownSelect_outputNames 0 q

section TopNSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ioLookupCell_of_map_fst (c : String) :
    ∀ (row : OutRow α) (j : Nat),
      ioIndexOf c (row.map Prod.fst) = some j →
      lookupCell row c = row[j]?.bind (·.2)
  | [], _, h => by simp [ioIndexOf] at h
  | (k, v) :: rest, j, h => by
    simp only [List.map_cons, ioIndexOf] at h
    by_cases hk : (k == c) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at h
      subst h
      unfold lookupCell
      rw [List.find?_cons]
      dsimp only
      rw [hk]
      rfl
    · have hk_f : (k == c) = false := Bool.eq_false_iff.mpr hk
      simp only [hk_f, Bool.false_eq_true, ↓reduceIte] at h
      cases hidx : ioIndexOf c (rest.map Prod.fst) with
      | none => rw [hidx] at h; simp at h
      | some j' =>
        rw [hidx] at h
        simp only [Option.map, Option.some.injEq] at h
        subst h
        simp only [lookupCell, List.find?_cons, hk_f]
        exact ioLookupCell_of_map_fst c rest j' hidx

private theorem ioMem_window_orderRows {rows : List (OutRow α)} {ord : OrderSpec}
    {off : Nat} {lim : Option Nat} {r : OutRow α}
    (hr : r ∈ window off lim (orderRows ord rows)) : r ∈ rows := by
  have h1 : r ∈ orderRows ord rows := by
    cases lim with
    | none => exact List.mem_of_mem_drop hr
    | some n => exact List.mem_of_mem_drop (List.mem_of_mem_take hr)
  exact (orderRows_perm ord rows).mem_iff.mp h1

private theorem ioEvalSelect_row_fst (db : Tables α) (S : Stack α) :
    ∀ (q : Select), ioSelectRowLenOk q = true →
      ∀ r ∈ evalSelect db S q, r.map Prod.fst = q.outputNames
  | .mk d items froms filter grp ord off lim, _, r, hr => by
    unfold evalSelect at hr
    dsimp only at hr
    have hmem_ord := ioMem_window_orderRows hr
    have hmem_out : r ∈ (match grp with
        | none => ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])
        | some [] => [(((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
            (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)]
        | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks)
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map fun (g : List (Level α)) => (g.headD [], g)).map
        fun (p : Level α × List (Level α)) => evalItems db (S ++ [p.1]) p.2 items := by
      cases d with
      | false => exact hmem_ord
      | true => exact mem_uniqueBy_id.mp hmem_ord
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hmem_out
    simp [evalItems_eq, Select.outputNames]
  | .unionAll names a b, hok, r, hr => by
    simp only [ioSelectRowLenOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨ha_len, hb_len⟩, ha_ok⟩, hb_ok⟩ := hok
    simp only [evalSelect, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨ra, hra, rfl⟩ | ⟨rb, hrb, rfl⟩
    · have hlen : (ra.map (·.2)).length = names.length := by
        have hf := ioEvalSelect_row_fst db S a ha_ok ra hra
        have : ra.length = a.outputNames.length := by
          simpa using congrArg List.length hf
        simp [this, ha_len]
      simp [Select.outputNames, List.map_fst_zip (by omega : names.length ≤ (ra.map (·.2)).length)]
    · have hlen : (rb.map (·.2)).length = names.length := by
        have hf := ioEvalSelect_row_fst db S b hb_ok rb hrb
        have : rb.length = b.outputNames.length := by
          simpa using congrArg List.length hf
        simp [this, hb_len]
      simp [Select.outputNames, List.map_fst_zip (by omega : names.length ≤ (rb.map (·.2)).length)]

private theorem ioEvalSelect_row_len (db : Tables α) (S : Stack α)
    (q : Select) (hok : ioSelectRowLenOk q = true)
    (r : OutRow α) (hr : r ∈ evalSelect db S q) : r.length = q.outputNames.length := by
  have hf := ioEvalSelect_row_fst db S q hok r hr
  simpa using congrArg List.length hf

private theorem ioPushTopNBranch_outputNames (innerOrd : OrderSpec) (m : Nat) :
    ∀ q : Select, (ioPushTopNBranch innerOrd m q).outputNames = q.outputNames
  | .mk _ _ _ _ _ [] 0 none => rfl
  | .mk _ _ _ _ _ [] 0 (some _) => rfl
  | .mk _ _ _ _ _ [] (_ + 1) _ => rfl
  | .mk _ _ _ _ _ (_ :: _) _ _ => rfl
  | .unionAll .. => rfl

private theorem ioPushTopNBranch_rowLenOk (innerOrd : OrderSpec) (m : Nat) :
    ∀ q : Select, ioSelectRowLenOk q = true → ioSelectRowLenOk (ioPushTopNBranch innerOrd m q) = true
  | .mk _ _ _ _ _ [] 0 none, _ => rfl
  | .mk _ _ _ _ _ [] 0 (some _), _ => rfl
  | .mk _ _ _ _ _ [] (_ + 1) _, _ => rfl
  | .mk _ _ _ _ _ (_ :: _) _ _, _ => rfl
  | .unionAll names a b, hok => by
    simp only [ioPushTopNBranch, ioSelectRowLenOk, Bool.and_eq_true, beq_iff_eq,
      ioPushTopNBranch_outputNames] at hok ⊢
    exact ⟨⟨⟨hok.1.1.1, hok.1.1.2⟩, ioPushTopNBranch_rowLenOk innerOrd m a hok.1.2⟩,
      ioPushTopNBranch_rowLenOk innerOrd m b hok.2⟩

private theorem ioInsertBy_map {γ δ : Type} {lt₁ : γ → γ → Bool} {lt₂ : δ → δ → Bool}
    (f : γ → δ) (x : γ) :
    ∀ (l : List γ),
      (∀ y ∈ l, lt₂ (f x) (f y) = lt₁ x y) →
      insertBy lt₂ (f x) (l.map f) = (insertBy lt₁ x l).map f
  | [], _ => rfl
  | y :: ys, h => by
    simp only [List.map_cons, insertBy, h y (List.mem_cons_self ..)]
    split
    · rfl
    · simp only [List.map_cons]
      exact congrArg (f y :: ·) (ioInsertBy_map f x ys fun z hz => h z (List.mem_cons_of_mem _ hz))

private theorem ioSortBy_map {γ δ : Type} {lt₁ : γ → γ → Bool} {lt₂ : δ → δ → Bool}
    (f : γ → δ) (l : List γ) (h : ∀ x ∈ l, ∀ y ∈ l, lt₂ (f x) (f y) = lt₁ x y) :
    sortBy lt₂ (l.map f) = (sortBy lt₁ l).map f := by
  suffices ∀ (xs acc : List γ),
      (∀ x ∈ xs, ∀ y ∈ acc, lt₂ (f x) (f y) = lt₁ x y) →
      (∀ x ∈ xs, ∀ y ∈ xs, lt₂ (f x) (f y) = lt₁ x y) →
      (xs.map f).foldl (fun a y => insertBy lt₂ y a) (acc.map f) =
        (xs.foldl (fun a x => insertBy lt₁ x a) acc).map f by
    simpa [sortBy] using this l [] (fun _ _ _ hy => by cases hy) h
  intro xs
  induction xs with
  | nil => intro acc _ _; rfl
  | cons x rest ih =>
    intro acc hxa hxx
    simp only [List.map_cons, List.foldl_cons]
    rw [ioInsertBy_map f x acc (fun y hy => hxa x (List.mem_cons_self ..) y hy)]
    apply ih
    · intro a ha b hb
      rcases mem_insertBy.mp hb with rfl | hb'
      · exact hxx a (List.mem_cons_of_mem _ ha) b (List.mem_cons_self ..)
      · exact hxa a (List.mem_cons_of_mem _ ha) b hb'
    · intro a ha b hb
      exact hxx a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

private theorem ioRowCmp_map_union (db : Tables α) (S : Stack α)
    (items : List (Expr × String)) (names : List String)
    (r₁ r₂ : OutRow α) (hr₁ : r₁.map Prod.fst = names) (hr₂ : r₂.map Prod.fst = names) :
    ∀ (ord innerOrd : OrderSpec),
      ioMapOrderToUnion S.length items names ord = some innerOrd →
      rowCmp ord
        (evalItems db (S ++ [[lookupCell r₁]]) [[lookupCell r₁]] items)
        (evalItems db (S ++ [[lookupCell r₂]]) [[lookupCell r₂]] items) =
      rowCmp innerOrd r₁ r₂
  | [], innerOrd, h => by
    simp only [ioMapOrderToUnion, Option.some.injEq] at h
    subst h; rfl
  | (idx, dir, nulls) :: rest, innerOrd, h => by
    simp only [ioMapOrderToUnion] at h
    cases hget : items[idx]? with
    | none => rw [hget] at h; cases h
    | some p =>
      rw [hget] at h
      rcases p with ⟨e, nm⟩
      cases e with
      | col l pos c =>
        cases pos with
        | succ _ => simp at h
        | zero =>
          simp only at h
          split at h
          · rename_i hlvl
            have hlvl' : l = S.length := by simpa using hlvl
            subst hlvl'
            cases hidx : ioIndexOf c names with
            | none => rw [hidx] at h; simp at h
            | some j =>
              rw [hidx] at h
              cases hrest : ioMapOrderToUnion S.length items names rest with
              | none => rw [hrest] at h; simp at h
              | some rest' =>
                rw [hrest] at h
                simp only [Option.some.injEq] at h
                subst h
                have hcell1 : (evalItems db (S ++ [[lookupCell r₁]])
                    [[lookupCell r₁]] items)[idx]?.bind (·.2) =
                    r₁[j]?.bind (·.2) := by
                  rw [evalItems_eq, List.getElem?_map, hget]
                  simp [evalExpr, lookupCol]
                  exact ioLookupCell_of_map_fst c r₁ j (hr₁.symm ▸ hidx)
                have hcell2 : (evalItems db (S ++ [[lookupCell r₂]])
                    [[lookupCell r₂]] items)[idx]?.bind (·.2) =
                    r₂[j]?.bind (·.2) := by
                  rw [evalItems_eq, List.getElem?_map, hget]
                  simp [evalExpr, lookupCol]
                  exact ioLookupCell_of_map_fst c r₂ j (hr₂.symm ▸ hidx)
                simp only [rowCmp, List.map_cons, cmpKeys, hcell1, hcell2]
                cases cmpKey dir nulls (r₁[j]?.bind (·.2)) (r₂[j]?.bind (·.2)) with
                | lt => rfl
                | gt => rfl
                | eq =>
                  exact ioRowCmp_map_union db S items names r₁ r₂ hr₁ hr₂ rest rest' hrest
          · simp at h
      | _ => simp at h

private theorem ioRowCmp_zip_names (names : List String) (innerOrd : OrderSpec)
    (r₁ r₂ : OutRow α) (hr₁ : r₁.length = names.length) (hr₂ : r₂.length = names.length) :
    rowCmp innerOrd (names.zip (r₁.map (·.2))) (names.zip (r₂.map (·.2))) = rowCmp innerOrd r₁ r₂ := by
  have hcell : ∀ (r : OutRow α) (k : Nat), r.length = names.length →
      (names.zip (r.map (·.2)))[k]?.bind (·.2) = r[k]?.bind (·.2) := by
    intro r k hlen
    by_cases hk : k < names.length
    · have hk' : k < r.length := by omega
      have hkz : k < (names.zip (r.map (·.2))).length := by simp [hlen, hk]
      rw [List.getElem?_eq_getElem hkz, List.getElem?_eq_getElem hk']
      simp
    · have hk' : ¬ k < r.length := by omega
      have hlenz : (names.zip (r.map (·.2))).length = names.length := by simp [hlen]
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  unfold rowCmp
  congr 1
  · apply List.map_congr_left; intro k _; exact hcell r₁ k.1 hr₁
  · apply List.map_congr_left; intro k _; exact hcell r₂ k.1 hr₂

private theorem ioTake_orderRows_take (hl : Scalar.OrderLaws α) (ord : OrderSpec) (m : Nat)
    (rows : List (OutRow α)) :
    (orderRows ord ((orderRows ord rows).take m)).take m = (orderRows ord rows).take m := by
  have hs : SortedBy (rowCmp ord) ((orderRows ord rows).take m) :=
    (sorted_sortBy (rowCmp_totalPreorder hl ord) rows).take
  rw [orderRows_eq_of_sortedBy ord _ hs, List.take_take, Nat.min_self]

private theorem ioTake_orderRows_pushTopNBranch (hl : Scalar.OrderLaws α) (db : Tables α)
    (S : Stack α) (innerOrd : OrderSpec) (m : Nat) :
    ∀ q : Select, ioSelectRowLenOk q = true →
      (orderRows innerOrd (evalSelect db S (ioPushTopNBranch innerOrd m q))).take m =
        (orderRows innerOrd (evalSelect db S q)).take m
  | .mk d items froms filter grp [] 0 none, _ => by
    dsimp only [ioPushTopNBranch]
    unfold evalSelect
    dsimp only [window]
    rw [List.drop_zero, List.drop_zero, orderRows_nil]
    exact ioTake_orderRows_take hl innerOrd m _
  | .mk _ _ _ _ _ [] 0 (some _), _ => rfl
  | .mk _ _ _ _ _ [] (_ + 1) _, _ => rfl
  | .mk _ _ _ _ _ (_ :: _) _ _, _ => rfl
  | .unionAll names a b, hok => by
    have htp := rowCmp_totalPreorder hl innerOrd
    simp only [ioSelectRowLenOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨ha_len, hb_len⟩, ha_ok⟩, hb_ok⟩ := hok
    have iha := ioTake_orderRows_pushTopNBranch hl db S innerOrd m a ha_ok
    have ihb := ioTake_orderRows_pushTopNBranch hl db S innerOrd m b hb_ok
    let wrap : OutRow α → OutRow α := fun row => names.zip (row.map (·.2))
    have hmap_a : orderRows innerOrd ((evalSelect db S a).map wrap) =
        (orderRows innerOrd (evalSelect db S a)).map wrap := by
      rw [orderRows_eq_sortBy, orderRows_eq_sortBy]
      exact ioSortBy_map wrap _ fun x hx y hy => congrArg (· == .lt)
        (ioRowCmp_zip_names names innerOrd x y
          ((ioEvalSelect_row_len db S a ha_ok x hx).trans ha_len)
          ((ioEvalSelect_row_len db S a ha_ok y hy).trans ha_len))
    have hmap_b : orderRows innerOrd ((evalSelect db S b).map wrap) =
        (orderRows innerOrd (evalSelect db S b)).map wrap := by
      rw [orderRows_eq_sortBy, orderRows_eq_sortBy]
      exact ioSortBy_map wrap _ fun x hx y hy => congrArg (· == .lt)
        (ioRowCmp_zip_names names innerOrd x y
          ((ioEvalSelect_row_len db S b hb_ok x hx).trans hb_len)
          ((ioEvalSelect_row_len db S b hb_ok y hy).trans hb_len))
    have hmap_a' : orderRows innerOrd ((evalSelect db S (ioPushTopNBranch innerOrd m a)).map wrap) =
        (orderRows innerOrd (evalSelect db S (ioPushTopNBranch innerOrd m a))).map wrap := by
      rw [orderRows_eq_sortBy, orderRows_eq_sortBy]
      have ha_ok' := ioPushTopNBranch_rowLenOk innerOrd m a ha_ok
      have ha_len' : (ioPushTopNBranch innerOrd m a).outputNames.length = names.length := by
        rw [ioPushTopNBranch_outputNames]; exact ha_len
      exact ioSortBy_map wrap _ fun x hx y hy => congrArg (· == .lt)
        (ioRowCmp_zip_names names innerOrd x y
          ((ioEvalSelect_row_len db S _ ha_ok' x hx).trans ha_len')
          ((ioEvalSelect_row_len db S _ ha_ok' y hy).trans ha_len'))
    have hmap_b' : orderRows innerOrd ((evalSelect db S (ioPushTopNBranch innerOrd m b)).map wrap) =
        (orderRows innerOrd (evalSelect db S (ioPushTopNBranch innerOrd m b))).map wrap := by
      rw [orderRows_eq_sortBy, orderRows_eq_sortBy]
      have hb_ok' := ioPushTopNBranch_rowLenOk innerOrd m b hb_ok
      have hb_len' : (ioPushTopNBranch innerOrd m b).outputNames.length = names.length := by
        rw [ioPushTopNBranch_outputNames]; exact hb_len
      exact ioSortBy_map wrap _ fun x hx y hy => congrArg (· == .lt)
        (ioRowCmp_zip_names names innerOrd x y
          ((ioEvalSelect_row_len db S _ hb_ok' x hx).trans hb_len')
          ((ioEvalSelect_row_len db S _ hb_ok' y hy).trans hb_len'))
    simp only [ioPushTopNBranch, evalSelect]
    have hlhs : sortBy (fun x y => rowCmp innerOrd x y == .lt)
        ((evalSelect db S (ioPushTopNBranch innerOrd m a)).map wrap) =
        (orderRows innerOrd (evalSelect db S (ioPushTopNBranch innerOrd m a))).map wrap := hmap_a'
    have hrhs : sortBy (fun x y => rowCmp innerOrd x y == .lt)
        ((evalSelect db S (ioPushTopNBranch innerOrd m b)).map wrap) =
        (orderRows innerOrd (evalSelect db S (ioPushTopNBranch innerOrd m b))).map wrap := hmap_b'
    have hlhs0 : sortBy (fun x y => rowCmp innerOrd x y == .lt)
        ((evalSelect db S a).map wrap) =
        (orderRows innerOrd (evalSelect db S a)).map wrap := hmap_a
    have hrhs0 : sortBy (fun x y => rowCmp innerOrd x y == .lt)
        ((evalSelect db S b).map wrap) =
        (orderRows innerOrd (evalSelect db S b)).map wrap := hmap_b
    rw [orderRows_eq_sortBy, orderRows_eq_sortBy,
      sortBy_append_eq_mergeSorted htp, sortBy_append_eq_mergeSorted htp,
      hlhs, hrhs, hlhs0, hrhs0]
    rw [← take_mergeSorted (rowCmp innerOrd) m
      ((orderRows innerOrd (evalSelect db S (ioPushTopNBranch innerOrd m a))).map wrap)
      ((orderRows innerOrd (evalSelect db S (ioPushTopNBranch innerOrd m b))).map wrap)]
    rw [← take_mergeSorted (rowCmp innerOrd) m
      ((orderRows innerOrd (evalSelect db S a)).map wrap)
      ((orderRows innerOrd (evalSelect db S b)).map wrap)]
    rw [← List.map_take, ← List.map_take, ← List.map_take, ← List.map_take, iha, ihb]

private theorem topNPushdownSelect_sound (hl : Scalar.OrderLaws α) (db : Tables α) (S : Stack α)
    (q : Select) :
    evalSelect db S (topNPushdownSelect S.length q) = evalSelect db S q := by
  unfold topNPushdownSelect
  split
  · rename_i items names a b ord off k
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      cases hmap : ioMapOrderToUnion S.length items names ord with
      | none => rfl
      | some innerOrd =>
        dsimp only
        have hok : ioSelectRowLenOk (.unionAll names a b) = true := hcond.2
        have hok' : ioSelectRowLenOk (.unionAll names
            (ioPushTopNBranch innerOrd (off + k) a)
            (ioPushTopNBranch innerOrd (off + k) b)) = true :=
          ioPushTopNBranch_rowLenOk innerOrd (off + k) (.unionAll names a b) hok
        let proj : OutRow α → OutRow α := fun row =>
          evalItems db (S ++ [[lookupCell row]]) [[lookupCell row]] items
        have heval_shape : ∀ u' : Select,
            evalSelect db S (.mk false items [.item (.derived u')] [] none ord off (some k)) =
            window off (some k) (orderRows ord ((evalSelect db S u').map proj)) := by
          intro u'
          simp only [evalSelect, evalFroms, evalItem, holdsAll, List.flatMap_cons,
            List.flatMap_nil, List.append_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
          rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.map_map, List.map_map, List.map_map]
          rfl
        rw [heval_shape, heval_shape]
        have hproj_cmp : ∀ (u' : Select),
            ioSelectRowLenOk u' = true → u'.outputNames = names →
            orderRows ord ((evalSelect db S u').map proj) =
            (orderRows innerOrd (evalSelect db S u')).map proj := by
          intro u' hu_ok hu_names
          unfold orderRows
          refine ioSortBy_map proj (evalSelect db S u') fun x hx y hy => ?_
          have hx_fst : x.map Prod.fst = names := by
            rw [ioEvalSelect_row_fst db S u' hu_ok x hx, hu_names]
          have hy_fst : y.map Prod.fst = names := by
            rw [ioEvalSelect_row_fst db S u' hu_ok y hy, hu_names]
          exact congrArg (· == .lt)
            (ioRowCmp_map_union db S items names x y hx_fst hy_fst ord innerOrd hmap)
        rw [hproj_cmp _ hok' rfl, hproj_cmp _ hok rfl]
        have hwin : ∀ (l : List (OutRow α)),
            window off (some k) (l.map proj) =
              ((l.take (off + k)).drop off).map proj := by
          intro l
          simp only [window, ← List.map_drop, ← List.map_take, List.drop_take]
          have hsub : off + k - off = k := by omega
          rw [hsub]
        rw [hwin, hwin]
        have htake := ioTake_orderRows_pushTopNBranch hl db S innerOrd (off + k)
          (.unionAll names a b) hok
        simp only [ioPushTopNBranch] at htake
        rw [htake]
    · rfl
  · rfl

/-- **`topNPushdown_sound`** (`sort.topn`): pushing `ORDER BY ... LIMIT (offset + k)`
into `UNION ALL` branches preserves `evalQuery` row-for-row under `Scalar.OrderLaws α`. -/
theorem topNPushdown_sound (hl : Scalar.OrderLaws α) (db : Tables α) (q : Query) :
    evalQuery db (topNPushdown q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S s => topNPushdownSelect_sound hl db S s) [] q

end TopNSound

end TopNPushdown

end CypherLean.Sql
