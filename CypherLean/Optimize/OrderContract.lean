import CypherLean.Optimize.JoinOrder
import CypherLean.Proof.Lists

/-!
# Which result orders a client can observe

`ORDER BY` sorts with a stable insertion sort (`sortBy`). When the comparison is a
total preorder, sorting two permutations of the same rows gives lists that agree
position by position up to ties: at every position the two rows have equal sort
keys (`orderRows_perm_ties`). `OFFSET` and `LIMIT` keep that agreement
(`window_ties`). So a client sees:

- the same rows with the same duplicate counts when there is no `LIMIT` and no
  `OFFSET` (`List.Perm`);
- the same sequence of sort keys in every case, so ties are the only freedom;
- the same rows in the same order whenever equal sort keys force equal rows,
  for example when the keys include a unique column (`orderRows_perm_eq`).

`Scalar.OrderLaws` states the comparison laws `ORDER BY` needs of
`Scalar.order`; from them `rowCmp_totalPreorder` lifts the laws to the
lexicographic comparison of rows with directions and `NULLS FIRST/LAST`.
-/

namespace CypherLean

open GraphIR
open Sql (OutRow)

set_option linter.unusedSectionVars false

/-- A three-way comparison that is a total preorder. -/
structure TotalPreorder {γ : Type} (cmp : γ → γ → Ordering) : Prop where
  swap : ∀ a b, cmp b a = (cmp a b).swap
  trans : ∀ a b c, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt

namespace TotalPreorder
variable {γ : Type} {cmp : γ → γ → Ordering} (h : TotalPreorder cmp)
include h

theorem refl (a : γ) : cmp a a = .eq := by
  have := h.swap a a
  cases hc : cmp a a <;> simp_all [Ordering.swap]

theorem gt_iff_lt (a b : γ) : cmp a b = .gt ↔ cmp b a = .lt := by
  rw [h.swap a b]; cases cmp a b <;> simp [Ordering.swap]

theorem lt_of_lt_of_le {a b c : γ} (hab : cmp a b = .lt) (hbc : cmp b c ≠ .gt) : cmp a c = .lt := by
  have hac := h.trans a b c (by simp [hab]) hbc
  cases hc : cmp a c with
  | lt => rfl
  | gt => exact absurd hc hac
  | eq =>
    have hca : cmp c a ≠ .gt := by rw [h.swap, hc]; simp [Ordering.swap]
    have := h.trans b c a hbc hca
    rw [h.swap, hab] at this
    simp [Ordering.swap] at this

theorem lt_of_le_of_lt {a b c : γ} (hab : cmp a b ≠ .gt) (hbc : cmp b c = .lt) : cmp a c = .lt := by
  have hac := h.trans a b c hab (by simp [hbc])
  cases hc : cmp a c with
  | lt => rfl
  | gt => exact absurd hc hac
  | eq =>
    have hca : cmp c a ≠ .gt := by rw [h.swap, hc]; simp [Ordering.swap]
    have := h.trans c a b hca hab
    rw [h.swap, hbc] at this
    simp [Ordering.swap] at this

theorem eq_trans {a b c : γ} (hab : cmp a b = .eq) (hbc : cmp b c = .eq) : cmp a c = .eq := by
  have h1 := h.trans a b c (by simp [hab]) (by simp [hbc])
  have h2 := h.trans c b a (by rw [h.swap, hbc]; simp [Ordering.swap])
    (by rw [h.swap, hab]; simp [Ordering.swap])
  rw [h.swap a c] at h2
  cases hc : cmp a c <;> simp_all [Ordering.swap]

/-- Negative transitivity of the strict order. -/
theorem lt_of_lt_not_lt {x y z : γ} (hxy : cmp x y = .lt) (hxz : cmp x z ≠ .lt) : cmp z y = .lt :=
  h.lt_of_le_of_lt (a := z) (b := x) (by rw [h.swap]; cases hc : cmp x z <;> simp_all [Ordering.swap]) hxy

end TotalPreorder

/-! ## Insertion sort sorts -/

section Sorting
variable {γ : Type} {cmp : γ → γ → Ordering}

/-- `l` is sorted: no element is strictly below one before it. -/
def SortedBy (cmp : γ → γ → Ordering) (l : List γ) : Prop := l.Pairwise fun a b => cmp b a ≠ .lt

theorem perm_insertBy (lt : γ → γ → Bool) (x : γ) : ∀ l : List γ, (insertBy lt x l).Perm (x :: l)
  | [] => .refl _
  | y :: ys => by
    simp only [insertBy]
    split
    · exact .refl _
    · exact ((perm_insertBy lt x ys).cons y).trans (.swap x y ys)

theorem perm_sortBy (lt : γ → γ → Bool) (l : List γ) : (sortBy lt l).Perm l := by
  suffices ∀ acc, (l.foldl (fun acc x => insertBy lt x acc) acc).Perm (acc ++ l) by
    simpa [sortBy] using this []
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    rw [List.foldl_cons]
    refine (ih _).trans ?_
    have := ((perm_insertBy lt x acc).trans (List.perm_append_comm (l₁ := [x]))).append_right xs
    simpa using this

theorem sorted_insertBy (h : TotalPreorder cmp) (x : γ) :
    ∀ l : List γ, SortedBy cmp l → SortedBy cmp (insertBy (fun a b => cmp a b == .lt) x l)
  | [], _ => by simp [SortedBy, insertBy]
  | y :: ys, hs => by
    simp only [SortedBy, List.pairwise_cons] at hs
    obtain ⟨hy, hys⟩ := hs
    simp only [insertBy, beq_iff_eq]
    split
    · rename_i hxy
      simp only [SortedBy, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      refine ⟨⟨?_, fun z hz hzx => hy z hz (h.lt_of_lt_of_le hzx (by simp [hxy]))⟩, hy, hys⟩
      rw [h.swap, hxy]; simp [Ordering.swap]
    · rename_i hxy
      have ih := sorted_insertBy h x ys hys
      simp only [SortedBy, List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih⟩
      rcases mem_insertBy.mp hz with rfl | hz
      · exact hxy
      · exact hy z hz

theorem sorted_sortBy (h : TotalPreorder cmp) (l : List γ) :
    SortedBy cmp (sortBy (fun a b => cmp a b == .lt) l) := by
  suffices ∀ acc, SortedBy cmp acc →
      SortedBy cmp (l.foldl (fun acc x => insertBy (fun a b => cmp a b == .lt) x acc) acc) by
    exact this [] List.Pairwise.nil
  induction l with
  | nil => intro acc h; exact h
  | cons x xs ih => intro acc hacc; exact ih _ (sorted_insertBy h x acc hacc)

private theorem countP_split (h : TotalPreorder cmp) {pre post : List γ} {x : γ}
    (hs : SortedBy cmp (pre ++ x :: post)) :
    (pre ++ x :: post).countP (fun z => cmp z x == .lt) ≤ pre.length ∧
      pre.length < (pre ++ x :: post).countP (fun z => cmp x z != .lt) := by
  rw [SortedBy, List.pairwise_append, List.pairwise_cons] at hs
  obtain ⟨_, ⟨hpost, _⟩, hcross⟩ := hs
  have hdrop : post.countP (fun z => cmp z x == .lt) = 0 := by
    rw [List.countP_eq_zero]
    intro z hz; simpa using hpost z hz
  have htake : pre.countP (fun z => cmp x z != .lt) = pre.length := by
    rw [List.countP_eq_length]
    intro z hz
    simpa using hcross z hz x (List.mem_cons_self ..)
  rw [List.countP_append, List.countP_cons, hdrop, List.countP_append, List.countP_cons, htake]
  simp only [h.refl]
  have := List.countP_le_length (p := fun z => cmp z x == .lt) (l := pre)
  simp
  omega

private theorem countP_at (h : TotalPreorder cmp) {l : List γ} (hs : SortedBy cmp l) (i : Nat)
    (hi : i < l.length) :
    l.countP (fun z => cmp z l[i] == .lt) ≤ i ∧ i < l.countP (fun z => cmp l[i] z != .lt) := by
  have hsplit : l.take i ++ l[i] :: l.drop (i + 1) = l := by
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hlen : (l.take i).length = i := by simp; omega
  have := countP_split h (pre := l.take i) (post := l.drop (i + 1)) (x := l[i]) (hsplit ▸ hs)
  rw [hsplit, hlen] at this
  exact this

/-- Two sorted permutations agree position by position up to ties. -/
theorem sorted_perm_ties (h : TotalPreorder cmp) {l₁ l₂ : List γ} (h₁ : SortedBy cmp l₁)
    (h₂ : SortedBy cmp l₂) (hp : l₁.Perm l₂) : Forall2 (fun a b => cmp a b = .eq) l₁ l₂ := by
  have hlen := hp.length_eq
  have key : ∀ {l₁ l₂ : List γ}, SortedBy cmp l₁ → SortedBy cmp l₂ → l₁.Perm l₂ →
      ∀ i (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), cmp l₁[i] l₂[i] ≠ .lt := by
    intro l₁ l₂ h₁ h₂ hp i hi₁ hi₂ hlt
    have hmono : l₁.countP (fun z => cmp l₁[i] z != .lt) ≤ l₁.countP (fun z => cmp z l₂[i] == .lt) :=
      List.countP_mono_left fun z _ hz => by
        simp only [bne_iff_ne, ne_eq] at hz
        simpa using h.lt_of_lt_not_lt hlt hz
    have h5 : l₁.countP (fun z => cmp z l₂[i] == .lt) = l₂.countP (fun z => cmp z l₂[i] == .lt) :=
      hp.countP_eq _
    have h3 := (countP_at h h₁ i hi₁).2
    have h4 := (countP_at h h₂ i hi₂).1
    omega
  suffices ∀ (l₁ l₂ : List γ), l₁.length = l₂.length →
      (∀ i (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), cmp l₁[i] l₂[i] = .eq) →
      Forall2 (fun a b => cmp a b = .eq) l₁ l₂ by
    refine this l₁ l₂ hlen fun i hi₁ hi₂ => ?_
    have a := key h₁ h₂ hp i hi₁ hi₂
    have b := key h₂ h₁ hp.symm i hi₂ hi₁
    rw [h.swap] at b
    cases hc : cmp l₁[i] l₂[i] <;> simp_all [Ordering.swap]
  intro l₁ l₂ hl hi
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => exact .nil | cons => simp at hl
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hl
    | cons y ys =>
      refine .cons (hi 0 (by simp) (by simp)) (ih ys (by simpa using hl) fun i h1 h2 => ?_)
      exact hi (i + 1) (by simpa using h1) (by simpa using h2)

/-- Ties that force equality give equal lists. -/
theorem Forall2.eq_of_ties {l₁ l₂ : List γ}
    (hk : ∀ a ∈ l₁, ∀ b ∈ l₂, cmp a b = .eq → a = b) :
    Forall2 (fun a b => cmp a b = .eq) l₁ l₂ → l₁ = l₂
  | .nil => rfl
  | .cons hxy hrest => by
    rename_i x y xs ys
    rw [hk x (List.mem_cons_self ..) y (List.mem_cons_self ..) hxy,
      Forall2.eq_of_ties (fun a ha b hb => hk a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hrest]

end Sorting

theorem window_ties {β : Type} {R : β → β → Prop} (off : Nat) (lim : Option Nat) {l₁ l₂ : List β}
    (h : Forall2 R l₁ l₂) : Forall2 R (Sql.window off lim l₁) (Sql.window off lim l₂) := by
  cases lim with
  | none => exact h.drop off
  | some n => exact (h.drop off).take n

/-! ## Comparing rows by `ORDER BY` keys -/

/-- What `ORDER BY` needs of `Scalar.order`: it is a total preorder. -/
def Scalar.OrderLaws (α : Type) [Scalar α] : Prop := TotalPreorder (Scalar.order (α := α))

section Rows
variable {α : Type} [Scalar α]

theorem cmpKey_totalPreorder (hl : Scalar.OrderLaws α) (d : SortDir) (n : NullsOrder) :
    TotalPreorder (cmpKey (α := α) d n) where
  swap := by
    intro a b
    cases a <;> cases b <;> cases d <;> cases n <;> simp [cmpKey, Ordering.swap] <;> exact hl.swap _ _
  trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> cases d <;> cases n <;>
      simp_all [cmpKey] <;> first
        | exact hl.trans _ _ _ hab hbc
        | exact hl.trans _ _ _ hbc hab

theorem cmpKeys_swap (hl : Scalar.OrderLaws α) :
    ∀ (ks : List (SortDir × NullsOrder)) (xs ys : List (Option α)),
      cmpKeys ks ys xs = (cmpKeys ks xs ys).swap
  | [], _, _ => by simp [cmpKeys, Ordering.swap]
  | _ :: _, [], _ => by cases ‹List (Option α)› <;> simp [cmpKeys, Ordering.swap]
  | _ :: _, _ :: _, [] => by simp [cmpKeys, Ordering.swap]
  | (d, n) :: ks, x :: xs, y :: ys => by
    simp only [cmpKeys]
    rw [(cmpKey_totalPreorder hl d n).swap x y, cmpKeys_swap hl ks xs ys]
    cases cmpKey d n x y <;> rfl

theorem cmpKeys_trans (hl : Scalar.OrderLaws α) :
    ∀ (ks : List (SortDir × NullsOrder)) (xs ys zs : List (Option α)),
      xs.length = ks.length → ys.length = ks.length → zs.length = ks.length →
      cmpKeys ks xs ys ≠ .gt → cmpKeys ks ys zs ≠ .gt → cmpKeys ks xs zs ≠ .gt
  | [], _, _, _, _, _, _, _, _ => by simp [cmpKeys]
  | _ :: _, [], _, _, h, _, _, _, _ | _ :: _, _ :: _, [], _, _, h, _, _, _
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _, _ => by simp at h
  | (d, n) :: ks, x :: xs, y :: ys, z :: zs, hx, hy, hz, hxy, hyz => by
    have hk := cmpKey_totalPreorder hl d n
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hx hy hz
    simp only [cmpKeys] at hxy hyz ⊢
    cases h1 : cmpKey d n x y <;> cases h2 : cmpKey d n y z <;> simp only [h1, h2] at hxy hyz
    · rw [hk.lt_of_lt_of_le h1 (by simp [h2])]; simp
    · rw [hk.lt_of_lt_of_le h1 (by simp [h2])]; simp
    · simp at hyz
    · rw [hk.lt_of_le_of_lt (by simp [h1]) h2]; simp
    · rw [hk.eq_trans h1 h2]
      exact cmpKeys_trans hl ks xs ys zs hx hy hz hxy hyz
    · simp at hyz
    · simp at hxy
    · simp at hxy
    · simp at hxy

/-- The comparison `ORDER BY keys` sorts rows by. -/
def rowCmp (keys : List (Nat × SortDir × NullsOrder)) (x y : OutRow α) : Ordering :=
  cmpKeys (keys.map fun k => (k.2.1, k.2.2)) (keys.map fun k => (x[k.1]?.bind (·.2)))
    (keys.map fun k => (y[k.1]?.bind (·.2)))

theorem rowCmp_totalPreorder (hl : Scalar.OrderLaws α) (keys : List (Nat × SortDir × NullsOrder)) :
    TotalPreorder (rowCmp (α := α) keys) where
  swap := fun _ _ => cmpKeys_swap hl _ _ _
  trans := fun _ _ _ => cmpKeys_trans hl _ _ _ _ (by simp) (by simp) (by simp)

theorem orderRows_eq_sortBy (keys : List (Nat × SortDir × NullsOrder)) (rows : List (OutRow α)) :
    Sql.orderRows keys rows = sortBy (fun x y => rowCmp keys x y == .lt) rows := rfl

/-- Rows with equal `ORDER BY` keys. -/
def Ties (keys : List (Nat × SortDir × NullsOrder)) (x y : OutRow α) : Prop := rowCmp keys x y = .eq

/-- **`orderRows_perm_ties`**: sorting two permutations of the same rows gives the
same sort keys at every position. -/
theorem orderRows_perm_ties (hl : Scalar.OrderLaws α) (keys : List (Nat × SortDir × NullsOrder))
    {r₁ r₂ : List (OutRow α)} (hp : r₁.Perm r₂) :
    Forall2 (Ties keys) (Sql.orderRows keys r₁) (Sql.orderRows keys r₂) := by
  have h := rowCmp_totalPreorder hl keys
  rw [orderRows_eq_sortBy, orderRows_eq_sortBy]
  exact sorted_perm_ties h (sorted_sortBy h _) (sorted_sortBy h _)
    (((perm_sortBy _ _).trans hp).trans (perm_sortBy _ _).symm)

/-- **`orderRows_perm_eq`**: when equal sort keys force equal rows, sorting
permutations gives the same list. -/
theorem orderRows_perm_eq (hl : Scalar.OrderLaws α) (keys : List (Nat × SortDir × NullsOrder))
    {r₁ r₂ : List (OutRow α)} (hp : r₁.Perm r₂)
    (hk : ∀ x ∈ r₁, ∀ y ∈ r₁, Ties keys x y → x = y) :
    Sql.orderRows keys r₁ = Sql.orderRows keys r₂ := by
  refine Forall2.eq_of_ties (cmp := rowCmp keys) (fun a ha b hb hab => hk a ?_ b ?_ hab)
    (orderRows_perm_ties hl keys hp)
  · rw [orderRows_eq_sortBy] at ha; exact (perm_sortBy _ _).mem_iff.mp ha
  · rw [orderRows_eq_sortBy] at hb; exact hp.mem_iff.mpr ((perm_sortBy _ _).mem_iff.mp hb)

theorem orderRows_perm (keys : List (Nat × SortDir × NullsOrder)) (rows : List (OutRow α)) :
    (Sql.orderRows keys rows).Perm rows := perm_sortBy _ _

/-! ## What a client observes -/

/-- Two results a client cannot tell apart under `ORDER BY keys`, `OFFSET off`
and `LIMIT lim`: they hold rows with the same sort keys at every position, and
when the whole sorted result is returned they hold the same rows with the same
duplicate counts. -/
def Observable (keys : List (Nat × SortDir × NullsOrder)) (off : Nat) (lim : Option Nat)
    (a b : List (OutRow α)) : Prop :=
  Forall2 (Ties keys) a b ∧ (off = 0 → lim = none → a.Perm b)

/-- **`window_orderRows_observable`**: windows of sorted permutations are
observably the same. -/
theorem window_orderRows_observable (hl : Scalar.OrderLaws α) (keys : List (Nat × SortDir × NullsOrder))
    (off : Nat) (lim : Option Nat) {r₁ r₂ : List (OutRow α)} (hp : r₁.Perm r₂) :
    Observable keys off lim (Sql.window off lim (Sql.orderRows keys r₁))
      (Sql.window off lim (Sql.orderRows keys r₂)) := by
  refine ⟨window_ties off lim (orderRows_perm_ties hl keys hp), fun h0 hn => ?_⟩
  subst h0 hn
  simp only [Sql.window, List.drop_zero]
  exact ((orderRows_perm keys r₁).trans hp).trans (orderRows_perm keys r₂).symm

/-- With unique sort keys, the windows are equal. -/
theorem window_orderRows_eq (hl : Scalar.OrderLaws α) (keys : List (Nat × SortDir × NullsOrder))
    (off : Nat) (lim : Option Nat) {r₁ r₂ : List (OutRow α)} (hp : r₁.Perm r₂)
    (hk : ∀ x ∈ r₁, ∀ y ∈ r₁, Ties keys x y → x = y) :
    Sql.window off lim (Sql.orderRows keys r₁) = Sql.window off lim (Sql.orderRows keys r₂) := by
  rw [orderRows_perm_eq hl keys hp hk]

end Rows

namespace Sql
variable {α : Type} [Scalar α] [DecidableEq α]

/-- **`joinOrderTop_observable`**: the query with its outermost joins reordered is
observably the same as the original, and equal to it when equal sort keys force
equal rows. A grouped query or a `UNION ALL` is never reordered. -/
theorem joinOrderTop_observable (hl : Scalar.OrderLaws α) (db : Tables α) (choose : JoinChooser)
    (d : Bool) (items : List (Expr × String)) (froms : List From) (filter : List Expr)
    (ord : List (Nat × SortDir × NullsOrder)) (off : Nat) (lim : Option Nat) :
    let q : Query := .mk d items froms filter none ord off lim
    Observable ord off lim (evalQuery db (joinOrderTop choose q)) (evalQuery db q) ∧
      ((∀ x ∈ preRows db [] q, ∀ y ∈ preRows db [] q, Ties ord x y → x = y) →
        evalQuery db (joinOrderTop choose q) = evalQuery db q) := by
  intro q
  obtain ⟨rows, hp, he⟩ := joinOrderTop_answers db choose q
  have horig : evalQuery db q = finishRows q (preRows db [] q) := (finishRows_preRows db [] q).symm
  rw [he, horig]
  refine ⟨window_orderRows_observable hl ord off lim hp, fun hk => ?_⟩
  exact window_orderRows_eq hl ord off lim hp
    (fun x hx y hy => hk x (hp.mem_iff.mp hx) y (hp.mem_iff.mp hy))

/-- What a client can tell apart in the results of `q`: for an ungrouped
`SELECT`, the observable contract of its `ORDER BY`, `OFFSET` and `LIMIT`;
otherwise the exact list. -/
def Observes (q : Query) (a b : List (OutRow α)) : Prop :=
  match q with
  | .mk _ _ _ _ none ord off lim => Observable ord off lim a b
  | _ => a = b

theorem Forall2.refl_ties (hl : Scalar.OrderLaws α) (keys : List (Nat × SortDir × NullsOrder)) :
    ∀ l : List (OutRow α), Forall2 (Ties keys) l l
  | [] => .nil
  | x :: xs => .cons ((rowCmp_totalPreorder hl keys).refl x) (Forall2.refl_ties hl keys xs)

theorem Observes.refl (hl : Scalar.OrderLaws α) (q : Query) (a : List (OutRow α)) : Observes q a a := by
  unfold Observes
  split
  · exact ⟨Forall2.refl_ties hl _ a, fun _ _ => .refl a⟩
  · rfl

/-- **`joinOrderTop_observes`**: reordering the outermost joins changes nothing a
client can observe, for every chooser. -/
theorem joinOrderTop_observes (hl : Scalar.OrderLaws α) (db : Tables α) (choose : JoinChooser)
    (q : Query) : Observes q (evalQuery db (joinOrderTop choose q)) (evalQuery db q) := by
  cases q with
  | unionAll names a b =>
    show evalQuery db (swapsSelect 0 _ _) = _
    rw [swapsSelect_unionAll]
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some ks =>
      show evalQuery db (swapsSelect 0 _ _) = _
      rw [swapsSelect_grouped]
    | none => exact (joinOrderTop_observable hl db choose d items froms filter ord off lim).1

end Sql

end CypherLean
