import CypherLean.Optimize.OuterToInner
import CypherLean.Optimize.JoinOrder
import CypherLean.Optimize.RangeTransitiveOuter

/-!
# Formally Verified Join & Subquery Optimization Passes

Four formally verified SQL optimization passes with zero `sorry`:

1. **`dupInsensitiveJoinToSemi` (`join.duplicate-insensitive`)**:
   Under `SELECT DISTINCT` (or inside `EXISTS`), when a trailing inner join to base
   table `R` on `a = R.k` contributes no output columns (duplicate-insensitive), converts
   the join into a correlated `EXISTS` semi-join, preserving exact distinct rows and
   order (`dupInsensitiveJoinToSemi_sound`, `dupInsensitiveJoinToSemi_outputNames`,
   `dupInsensitiveExists_sound`).

2. **`starSchemaJoinOrder` (`order.star-schema`)**:
   Detects a star schema (a central fact table with FK equi-join edges to `≥ 2`
   dimension tables and no dimension-to-dimension edges) and produces a `JoinChooser`
   (`starSchemaJoinChooser`) placing the fact table first followed by dimensions ordered
   by estimated selectivity. Proves it always yields a valid permutation
   (`starSchemaJoinChooser_perm`) and therefore preserves bag answers via `JoinOrder`
   (`starSchemaJoinOrder_answers`, `starSchemaJoinOrder_outputNames`).

3. **`fullOuterToLeftOrInner` (`join.full-to-left`)**:
   Over `evalFullOuterJoin`, proves:
   - `fullOuterToLeft_sound`: when a post-join filter rejects NULL-padded `L`, `FULL OUTER JOIN`
     reduces identically to `LEFT OUTER JOIN`.
   - `fullOuterToRight_sound`: when a post-join filter rejects NULL-padded `R`, `FULL OUTER JOIN`
     reduces identically to `RIGHT OUTER JOIN`.
   - `fullOuterToInner_sound`: when post-join filters reject NULL on both `L` and `R`,
     `FULL OUTER JOIN` reduces identically to `INNER JOIN`.
   - `fullOuterToLeftOrInner` + `fullOuterToLeftOrInner_sound`: syntactic SQL `WHERE` pass
     bridging `OuterToInner.rejectsNullAt` directly to `evalFullOuterJoin`.

4. **`corrInToLateralSemi` (`subq.corr-in-lateral`)**:
   Proves unconditionally (with exact 3-valued SQL NULL semantics via `evalIn`, for
   arbitrary multi-row subqueries) that a correlated `x IN (SELECT r.v FROM r WHERE r.k = outer.k AND p_r)`
   predicate is exact to `EXISTS (SELECT 1 FROM r WHERE r.k = outer.k AND r.v = x AND p_r)`
   (`corrInToLateralSemi_sound`), and defines the concrete `Sql.Select` pass
   `corrInToLateralSemi` ready for pipeline use (`corrInToLateralSemi_outputNames`).
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## 1. `dupInsensitiveJoinToSemi` (`join.duplicate-insensitive`) -/

/-- Total number of `FROM` positions occupied by `fs`. -/
def jsdiFromsWidth (fs : List From) : Nat :=
  fs.foldl (fun acc f => acc + f.width) 0

/-- Split a `FROM` list ending in a bare base table `.item (.table tbl)`. -/
def jsdiSplitTrailingTable : List From → Option (List From × String)
  | [] => none
  | [.item (.table tbl)] => some ([], tbl)
  | f :: rest =>
    match jsdiSplitTrailingTable rest with
    | some (pre, tbl) => some (f :: pre, tbl)
    | none => none

/-- Column guard: never references `(lvl, pos)`. -/
private def dupNotAtPos (lvl pos : Nat) (l p : Nat) (_ : String) : Bool :=
  l != lvl || p != pos

/-- Column guard for predicates moved into the semi-join `EXISTS`: references only
levels `≤ lvl`, and at level `lvl` only positions `≤ pos`. -/
private def dupInnerOk (lvl pos : Nat) (l p : Nat) (_ : String) : Bool :=
  l ≤ lvl && (l != lvl || p ≤ pos)

/-- Remap `(lvl, pos)` to `(lvl + 1, 0)` when lifting predicates from the outer `WHERE`
into `EXISTS (SELECT 1 FROM tbl WHERE ...)`. -/
private def dupLiftPos (lvl pos : Nat) (l p : Nat) (c : String) : Expr :=
  if l == lvl && p == pos then .col (lvl + 1) 0 c else .col l p c

/-- True when `e` is an equi-join predicate `a = R.k` or `R.k = a` where `R` sits at
`(lvl, pos)` and `a` does not reference `(lvl, pos)`. -/
def hasJoinEqAt (lvl pos : Nat) : Expr → Bool
  | .cmp .eq (.col l p _) rhs =>
    l == lvl && p == pos && rhs.allCols none (dupNotAtPos lvl pos) 0
  | .cmp .eq lhs (.col l p _) =>
    l == lvl && p == pos && lhs.allCols none (dupNotAtPos lvl pos) 0
  | _ => false

/-- Convert a trailing duplicate-insensitive inner join to table `R` under `SELECT DISTINCT`
(ungrouped) into a correlated `EXISTS` semi-join. -/
def dupInsensitiveJoinToSemiSelect (lvl : Nat) : Select → Select
  | q@(.mk true items froms filter none ord off lim) =>
    match jsdiSplitTrailingTable froms with
    | some (pre, tbl) =>
      let pos := jsdiFromsWidth pre
      let (outerF, innerF) := filter.partition (fun e => e.allCols none (dupNotAtPos lvl pos) 0)
      if itemsAllCols none (dupNotAtPos lvl pos) 0 items &&
         innerF.any (hasJoinEqAt lvl pos) &&
         exprsAllCols none (dupInnerOk lvl pos) 0 innerF then
        let semi := Expr.exists
          (.mk false [(.lit (.int 1), "_")] [.item (.table tbl)]
            (exprsMapCols none (dupLiftPos lvl pos) 0 innerF) none [] 0 none)
        .mk true items pre (outerF ++ [semi]) none ord off lim
      else q
    | none => q
  | q => q

/-- Bottom-up `join.duplicate-insensitive` pass across the entire query. -/
def dupInsensitiveJoinToSemi (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) dupInsensitiveJoinToSemiSelect 0

theorem dupInsensitiveJoinToSemiSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (dupInsensitiveJoinToSemiSelect lvl q).outputNames = q.outputNames
  | .mk true items froms filter none ord off lim => by
    simp only [dupInsensitiveJoinToSemiSelect]
    cases jsdiSplitTrailingTable froms with
    | none => rfl
    | some p =>
      dsimp only
      split <;> rfl
  | .mk false .. | .mk true _ _ _ (some _) .. | .unionAll .. => rfl

/-- **`dupInsensitiveJoinToSemi_outputNames`**: output column names are preserved. -/
theorem dupInsensitiveJoinToSemi_outputNames (q : Query) :
    (dupInsensitiveJoinToSemi q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ dupInsensitiveJoinToSemiSelect_outputNames 0 q

section DupInsensitiveSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem jsdiSplitTrailingTable_spec :
    ∀ {froms pre : List From} {tbl : String},
      jsdiSplitTrailingTable froms = some (pre, tbl) → froms = pre ++ [.item (.table tbl)]
  | [], _, _, h => by simp [jsdiSplitTrailingTable] at h
  | [.item (.table t)], pre, tbl, h => by
    simp only [jsdiSplitTrailingTable, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | f :: g :: rest, pre, tbl, h => by
    simp only [jsdiSplitTrailingTable] at h
    cases hrec : jsdiSplitTrailingTable (g :: rest) with
    | none => simp [hrec] at h
    | some p =>
      simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [jsdiSplitTrailingTable_spec hrec]

private theorem crossItems_length (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)) (n : Nat),
      (∀ lv ∈ acc, lv.length = n) →
      ∀ lv ∈ crossItems db S is acc, lv.length = n + is.length
  | [], acc, n, hacc, lv, hlv => by
    simp only [crossItems, List.length_nil, Nat.add_zero] at hlv ⊢
    exact hacc lv hlv
  | i :: is, acc, n, hacc, lv, hlv => by
    simp only [crossItems, List.length_cons] at hlv ⊢
    have hstep : ∀ lv' ∈ acc.flatMap (fun lv => (evalItem db S lv i).map fun row => lv ++ [row]),
        lv'.length = n + 1 := by
      intro lv' hlv'
      simp only [List.mem_flatMap, List.mem_map] at hlv'
      obtain ⟨lv0, hlv0, row, _, rfl⟩ := hlv'
      simp [hacc lv0 hlv0]
    have h := crossItems_length db S is _ (n + 1) hstep lv hlv
    omega

private theorem evalFroms_length_aux (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)) (n : Nat),
      (∀ lv ∈ acc, lv.length = n) →
      ∀ lv ∈ evalFroms db S fs acc, lv.length = fs.foldl (fun a f => a + f.width) n
  | [], acc, n, hacc, lv, hlv => hacc lv hlv
  | .item i :: rest, acc, n, hacc, lv, hlv => by
    simp only [evalFroms, List.foldl_cons, From.width] at hlv ⊢
    apply evalFroms_length_aux db S rest _ (n + 1) _ lv hlv
    intro lv' hlv'
    simp only [List.mem_flatMap, List.mem_map] at hlv'
    obtain ⟨lv0, hlv0, row, _, rfl⟩ := hlv'
    simp [hacc lv0 hlv0]
  | .leftJoin is on :: rest, acc, n, hacc, lv, hlv => by
    simp only [evalFroms, List.foldl_cons, From.width] at hlv ⊢
    apply evalFroms_length_aux db S rest _ (n + is.length) _ lv hlv
    intro lv' hlv'
    simp only [List.mem_flatMap] at hlv'
    obtain ⟨lv0, hlv0, hmem⟩ := hlv'
    split at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      simp [hacc lv0 hlv0]
    · simp only [List.mem_filter] at hmem
      exact crossItems_length db S is [lv0] n (by simp [hacc lv0 hlv0]) lv' hmem.1

private theorem evalFroms_length (db : Tables α) (S : Stack α) (fs : List From) :
    ∀ lv ∈ evalFroms db S fs [[]], lv.length = jsdiFromsWidth fs :=
  evalFroms_length_aux db S fs [[]] 0 (by simp)

/-- Stack relation for framing expressions that do not reference `(lvl, pos)`:
`S₁` has `lv ++ [r]` at `lvl` while `S₂` has `lv` at `lvl` (where `lv.length = pos`). -/
private def DupDropRel (lvl pos : Nat) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  (∀ p, p ≠ pos → (S₁[lvl]?.bind fun lv => lv[p]?) = (S₂[lvl]?.bind fun lv => lv[p]?))

private theorem dupDropRel_spec (db : Tables α) (lvl pos : Nat) :
    MapColsSpec db none (dupNotAtPos lvl pos) Expr.col (DupDropRel (α := α) lvl pos) where
  push := fun _ S₁ S₂ lv ⟨hlen, hne, hpos⟩ _ => by
    refine ⟨by simp [hlen], fun l hl => ?_, fun p hp => ?_⟩
    · by_cases hlt : l < S₁.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left (hlen ▸ hlt)]
        exact hne l hl
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
    · by_cases hlt : lvl < S₁.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left (hlen ▸ hlt)]
        exact hpos p hp
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun _ S₁ S₂ _ _ l p c ⟨_, hne, hpos⟩ _ hok => by
    simp only [dupNotAtPos, Bool.or_eq_true, bne_iff_ne] at hok
    simp only [evalExpr, lookupCol]
    rcases hok with hl | hp
    · rw [hne l hl]
    · by_cases hl : l = lvl
      · subst hl
        have h := hpos p hp
        cases h1 : S₁[l]? <;> cases h2 : S₂[l]? <;> simp only [h1, h2, Option.bind] at h ⊢
        · rw [← h]
        · rw [h]
        · rw [h]
      · rw [hne l hl]

private theorem dupDropRel_base (S : Stack α) (lv : Level α) (r : Row α) :
    DupDropRel S.length lv.length 0 (S ++ [lv ++ [r]]) (S ++ [lv]) := by
  refine ⟨by simp, fun l hl => ?_, fun p hp => ?_⟩
  · by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have hge : l - S.length ≥ 1 := by omega
      rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
    dsimp only [Option.bind]
    by_cases hlt : p < lv.length
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- Stack relation for lifting predicates from `(S ++ [lv ++ [r]])` to `(S ++ [lv] ++ [[r]])`,
remapping `(lvl, pos)` to `(lvl + 1, 0)`. -/
private def DupLiftRel (lvl pos : Nat) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  lvl < S₁.length ∧ lvl + 1 < S₂.length ∧
  (∀ l, l < lvl → S₁[l]? = S₂[l]?) ∧
  (∀ p, p < pos → (S₁[lvl]?.bind fun lv => lv[p]?) = (S₂[lvl]?.bind fun lv => lv[p]?)) ∧
  ((S₁[lvl]?.bind fun lv => lv[pos]?) = (S₂[lvl + 1]?.bind fun lv => lv[0]?))

private theorem dupLiftRel_spec (db : Tables α) (lvl pos : Nat) :
    MapColsSpec db none (dupInnerOk lvl pos) (dupLiftPos lvl pos) (DupLiftRel (α := α) lvl pos) where
  push := fun _ S₁ S₂ lv ⟨h1, h2, hlt, hp, hpos⟩ _ => by
    refine ⟨by simp; omega, by simp; omega, fun l hl => ?_, fun p hpp => ?_, ?_⟩
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact hlt l hl
    · rw [List.getElem?_append_left h1, List.getElem?_append_left (by omega)]
      exact hp p hpp
    · rw [List.getElem?_append_left h1, List.getElem?_append_left h2]
      exact hpos
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun _ S₁ S₂ _ _ l p c ⟨_, _, hlt, hp, hpos⟩ _ hok => by
    simp only [dupInnerOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at hok
    obtain ⟨hlle, hlp⟩ := hok
    unfold dupLiftPos
    by_cases hcond : l = lvl ∧ p = pos
    · rcases hcond with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, evalExpr, lookupCol]
      cases h1 : S₁[l]? <;> cases h2 : S₂[l + 1]? <;> simp_all
    · have hfalse : (l == lvl && p == pos) = false := by
        cases hl : (l == lvl) <;> cases hp' : (p == pos) <;> simp_all
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol]
      by_cases hl : l = lvl
      · subst hl
        have hpne : p ≠ pos := fun h => hcond ⟨rfl, h⟩
        have hplt : p < pos := by rcases hlp with h | h; exact absurd rfl h; omega
        have h := hp p hplt
        cases h1 : S₁[l]? <;> cases h2 : S₂[l]? <;> simp only [h1, h2, Option.bind] at h ⊢
        · rw [← h]
        · rw [h]
        · rw [h]
      · rw [hlt l (by omega)]

private theorem dupLiftRel_base (S : Stack α) (lv : Level α) (r : Row α) :
    DupLiftRel S.length lv.length 0 (S ++ [lv ++ [r]]) ((S ++ [lv]) ++ [[r]]) := by
  refine ⟨by simp, by simp, fun l hl => ?_, fun p hp => ?_, ?_⟩
  · rw [List.getElem?_append_left hl, List.getElem?_append_left (by simp; omega),
      List.getElem?_append_left hl]
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
    rw [List.getElem?_append_left (by simp), List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero]
    dsimp only [Option.bind]
    rw [List.getElem?_append_left hp]
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero]
    have hidx : (S ++ [lv]).length = S.length + 1 := by simp
    rw [List.getElem?_append_right (by omega)]
    simp [hidx]

private theorem holdsAll_filter_split (db : Tables α) (S : Stack α) (p : Expr → Bool) :
    ∀ fs : List Expr,
      holdsAll db S fs = (holdsAll db S (fs.filter p) && holdsAll db S (fs.filter (fun x => !(p x))))
  | [] => rfl
  | x :: xs => by
    have ih := holdsAll_filter_split db S p xs
    cases hp : p x
    · simp only [holdsAll, List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte,
        Bool.not_false, ih, Bool.and_assoc, Bool.and_left_comm]
    · simp only [holdsAll, List.filter_cons, hp, ↓reduceIte, Bool.not_true,
        Bool.false_eq_true, ih, Bool.and_assoc]

private theorem holdsAll_partition (db : Tables α) (S : Stack α) (p : Expr → Bool) (fs : List Expr) :
    holdsAll db S fs = (holdsAll db S (fs.partition p).1 && holdsAll db S (fs.partition p).2) := by
  rw [List.partition_eq_filter_filter]
  exact holdsAll_filter_split db S p fs

private theorem exprsAllCols_filter (p : Nat → Nat → String → Bool) :
    ∀ fs : List Expr,
      exprsAllCols none p 0 (fs.filter (fun e => e.allCols none p 0)) = true
  | [] => rfl
  | x :: xs => by
    have ih := exprsAllCols_filter p xs
    cases hx : x.allCols none p 0
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [List.filter_cons, hx, ↓reduceIte, exprsAllCols, ih, Bool.and_self]

private theorem exprsAllCols_of_partition_fst (p : Nat → Nat → String → Bool) (fs : List Expr) :
    exprsAllCols none p 0 (fs.partition (fun e => e.allCols none p 0)).1 = true := by
  rw [List.partition_eq_filter_filter]
  exact exprsAllCols_filter p fs

private theorem uniqueBy_id_cons_congr {β : Type} [DecidableEq β] (x : β) {xs ys : List β}
    (h : uniqueBy id xs = uniqueBy id ys) :
    uniqueBy id (x :: xs) = uniqueBy id (x :: ys) := by
  simp only [uniqueBy]
  have hany : xs.any (fun y => decide (id y = id x)) = ys.any (fun y => decide (id y = id x)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, id, decide_eq_true_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_uniqueBy_id.mp (h ▸ mem_uniqueBy_id.mpr hz), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, mem_uniqueBy_id.mp (h.symm ▸ mem_uniqueBy_id.mpr hz), rfl⟩
  rw [hany, h]

private theorem uniqueBy_id_const_map_append {β γ : Type} [DecidableEq β] (x : β)
    (tail : List β) :
    ∀ (r : γ) (rs : List γ),
      uniqueBy id ((r :: rs).map (fun _ => x) ++ tail) = uniqueBy id (x :: tail)
  | _, [] => rfl
  | r, r' :: rs => by
    simp only [List.map_cons, List.cons_append, uniqueBy]
    have hany : (x :: (rs.map (fun _ => x) ++ tail)).any (fun y => decide (id y = id x)) = true := by
      simp [List.any_cons]
    rw [hany]
    exact uniqueBy_id_const_map_append x tail r' rs

private theorem uniqueBy_id_flatMap_const {β γ δ : Type} [DecidableEq β]
    (f : γ → β) (g : γ → List δ) :
    ∀ xs : List γ,
      uniqueBy id (xs.flatMap fun lv => (g lv).map fun _ => f lv) =
      uniqueBy id ((xs.filter fun lv => !(g lv).isEmpty).map f)
  | [] => rfl
  | lv :: rest => by
    simp only [List.flatMap_cons, List.filter_cons]
    cases hg : g lv with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.isEmpty_nil, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact uniqueBy_id_flatMap_const f g rest
    | cons r rs =>
      simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      rw [uniqueBy_id_const_map_append (f lv) _ r rs, List.map_cons]
      exact uniqueBy_id_cons_congr (f lv) (uniqueBy_id_flatMap_const f g rest)

private theorem evalSelect_dupInsensitiveJoinToSemiSelect (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (dupInsensitiveJoinToSemiSelect S.length q) = evalSelect db S q
  | .mk true items froms filter none ord off lim => by
    simp only [dupInsensitiveJoinToSemiSelect]
    cases hsplit : jsdiSplitTrailingTable froms with
    | none => rfl
    | some p =>
      rcases p with ⟨pre, tbl⟩
      dsimp only
      let pos := jsdiFromsWidth pre
      let part := filter.partition (fun e => e.allCols none (dupNotAtPos S.length pos) 0)
      let outerF := part.1
      let innerF := part.2
      by_cases hcond :
          (itemsAllCols none (dupNotAtPos S.length pos) 0 items &&
           innerF.any (hasJoinEqAt S.length pos) &&
           exprsAllCols none (dupInnerOk S.length pos) 0 innerF) = true
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨hitems, _⟩, hinner⟩ := hcond
        have hfroms := jsdiSplitTrailingTable_spec hsplit
        have houter : exprsAllCols none (dupNotAtPos S.length pos) 0 outerF = true :=
          exprsAllCols_of_partition_fst (dupNotAtPos S.length pos) filter
        let semiSub : Select :=
          .mk false [(.lit (.int 1), "_")] [.item (.table tbl)]
            (exprsMapCols none (dupLiftPos S.length pos) 0 innerF) none [] 0 none
        -- Unfold evalSelect on both sides and compare `uniqueBy id out`
        unfold evalSelect
        simp only [hfroms, evalFroms_append, evalFroms, evalItem, List.flatMap_singleton,
          List.nil_append, List.map_map, ↓reduceIte]
        apply congrArg (fun out => window off lim (orderRows ord out))
        rw [List.filter_flatMap, List.map_flatMap]
        -- For each `lv ∈ evalFroms db S pre [[]]`, rewrite the inner filtered list
        have hflat :
            (evalFroms db S pre [[]]).flatMap (fun lv =>
              (((db tbl).map fun row => lv ++ [row]).filter fun lv' =>
                holdsAll db (S ++ [lv']) filter).map fun lv' =>
                  evalItems db (S ++ [lv']) [lv'] items) =
            (evalFroms db S pre [[]]).flatMap (fun lv =>
              (if holdsAll db (S ++ [lv]) outerF then
                (db tbl).filter fun r =>
                  holdsAll db ((S ++ [lv]) ++ [[r]]) (exprsMapCols none (dupLiftPos S.length pos) 0 innerF)
              else []).map fun _ => evalItems db (S ++ [lv]) [lv] items) := by
          apply congrArg List.flatten
          apply List.map_congr_left
          intro lv hlv
          have hlen : lv.length = pos := evalFroms_length db S pre lv hlv
          rw [List.filter_map, List.map_map]
          have hfilt_eq :
              (db tbl).filter (fun r => holdsAll db (S ++ [lv ++ [r]]) filter) =
              if holdsAll db (S ++ [lv]) outerF then
                (db tbl).filter fun r =>
                  holdsAll db ((S ++ [lv]) ++ [[r]]) (exprsMapCols none (dupLiftPos S.length pos) 0 innerF)
              else [] := by
            have hpred : ∀ r : Row α,
                holdsAll db (S ++ [lv ++ [r]]) filter =
                (holdsAll db (S ++ [lv]) outerF &&
                 holdsAll db ((S ++ [lv]) ++ [[r]]) (exprsMapCols none (dupLiftPos S.length pos) 0 innerF)) := by
              intro r
              have hp := holdsAll_partition db (S ++ [lv ++ [r]])
                (fun e => e.allCols none (dupNotAtPos S.length pos) 0) filter
              rw [hp]
              have hdrop := dupDropRel_base S lv r
              rw [hlen] at hdrop
              have hout_eq : holdsAll db (S ++ [lv ++ [r]]) outerF = holdsAll db (S ++ [lv]) outerF := by
                rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
                have h := evalValues_mapCols (dupDropRel_spec db S.length pos) hdrop .nil outerF houter
                rw [exprsMapCols_id] at h
                exact congrArg (List.all · isTrue) h.symm
              have hlift := dupLiftRel_base S lv r
              rw [hlen] at hlift
              have hin_eq :
                  holdsAll db ((S ++ [lv]) ++ [[r]]) (exprsMapCols none (dupLiftPos S.length pos) 0 innerF) =
                  holdsAll db (S ++ [lv ++ [r]]) innerF := by
                rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
                have h := evalValues_mapCols (dupLiftRel_spec db S.length pos) hlift .nil innerF hinner
                exact congrArg (List.all · isTrue) h
              rw [hout_eq, hin_eq]
            cases hout : holdsAll db (S ++ [lv]) outerF
            · simp only [Bool.false_eq_true, ↓reduceIte]
              apply List.filter_eq_nil_iff.mpr
              intro r _
              rw [hpred r, hout]; simp
            · simp only [↓reduceIte]
              apply List.filter_congr
              intro r _
              rw [hpred r, hout, Bool.true_and]
          rw [show (fun x => holdsAll db (S ++ [x]) filter) ∘ (fun row => lv ++ [row]) =
              (fun r => holdsAll db (S ++ [lv ++ [r]]) filter) from rfl, hfilt_eq]
          cases holdsAll db (S ++ [lv]) outerF
          · rfl
          · apply List.map_congr_left
            intro r _
            simp only [Function.comp_apply]
            have hdrop := dupDropRel_base S lv r
            rw [hlen] at hdrop
            have hgrp : Forall2 (fun l1 l2 => DupDropRel S.length pos 0
                ((S ++ [lv ++ [r]]).dropLast ++ [l1]) ((S ++ [lv]).dropLast ++ [l2]))
                [lv ++ [r]] [lv] :=
              Forall2.cons (by simpa [List.dropLast_append_of_ne_nil] using hdrop) .nil
            have h := evalItems_mapCols (dupDropRel_spec db S.length pos) hdrop hgrp items hitems
            rw [itemsMapCols_id] at h
            exact h.symm
        have hcomp : ((fun p : Level α × List (Level α) => evalItems db (S ++ [p.1]) p.2 items) ∘
            fun lv => (lv, [lv])) = fun lv => evalItems db (S ++ [lv]) [lv] items := rfl
        rw [hcomp, hflat, uniqueBy_id_flatMap_const]
        -- Now match the filter on `evalFroms db S pre [[]]`
        congr 1; congr 1
        apply List.filter_congr
        intro lv _
        rw [holdsAll_append]
        simp only [holdsAll, Bool.and_true, evalExpr, isTrue_ofBool, semiSub, evalSelect,
          evalFroms, evalItem, List.flatMap_singleton, List.nil_append, List.map_map,
          window, orderRows_nil, List.drop_zero]
        cases holdsAll db (S ++ [lv]) outerF
        · simp
        · simp only [Bool.true_and, ↓reduceIte, Bool.false_eq_true, List.filter_map,
            List.map_map]
          have hpredEq :
              ((fun lv_1 => holdsAll db (S ++ [lv] ++ [lv_1])
                (exprsMapCols none (dupLiftPos S.length pos) 0 innerF)) ∘ fun row => [row]) =
              (fun r => holdsAll db (S ++ [lv] ++ [[r]])
                (exprsMapCols none (dupLiftPos S.length pos) 0 innerF)) := rfl
          rw [hpredEq]
          cases ((db tbl).filter fun r =>
            holdsAll db (S ++ [lv] ++ [[r]])
              (exprsMapCols none (dupLiftPos S.length pos) 0 innerF)) <;> rfl
      · rw [if_neg hcond]
  | .mk false .. | .mk true _ _ _ (some _) .. | .unionAll .. => rfl

/-- **`dupInsensitiveJoinToSemi_sound`**: converting a duplicate-insensitive trailing inner
join under `SELECT DISTINCT` into a correlated `EXISTS` semi-join preserves `evalQuery db`
identically (exact rows and order). -/
theorem dupInsensitiveJoinToSemi_sound (db : Tables α) (q : Query) :
    evalQuery db (dupInsensitiveJoinToSemi q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (evalSelect_dupInsensitiveJoinToSemiSelect db) [] q

/-- **`dupInsensitiveExists_sound`**: inside `EXISTS`, even without `DISTINCT` (`d = false`),
converting a duplicate-insensitive trailing inner join to a correlated `EXISTS` semi-join
preserves exact `EXISTS` truth value. -/
theorem dupInsensitiveExists_sound (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (froms : List From) (filter : List Expr)
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (lim : Option Nat)
    (hlim : lim ≠ some 0) :
    evalExpr db S [] (.exists (dupInsensitiveJoinToSemiSelect S.length
      (.mk true items froms filter none [] 0 none))) =
    evalExpr db S [] (.exists (.mk d items froms filter none ord 0 lim)) := by
  simp only [evalExpr, evalSelect_dupInsensitiveJoinToSemiSelect]
  have h1 := evalSelect_isEmpty_simplifyExistsSub db S (.mk true items froms filter none [] 0 none)
  have h2 := evalSelect_isEmpty_simplifyExistsSub db S (.mk d items froms filter none ord 0 lim)
  have hsimp : simplifyExistsSub (.mk d items froms filter none ord 0 lim) =
      simplifyExistsSub (.mk true items froms filter none [] 0 none) := by
    cases lim with
    | none => rfl
    | some k =>
      cases k with
      | zero => exact absurd rfl hlim
      | succ _ => rfl
  rw [← h1, ← h2, hsimp]

end DupInsensitiveSound

/-! ## 2. `starSchemaJoinOrder` (`order.star-schema`) -/

/-- Extract equi-join edges `(p₁, p₂)` between distinct base-table positions `< n` at level `lvl`. -/
def extractJoinEdges (lvl n : Nat) : List Expr → List (Nat × Nat)
  | [] => []
  | .cmp .eq (.col l₁ p₁ _) (.col l₂ p₂ _) :: rest =>
    if l₁ == lvl && l₂ == lvl && p₁ != p₂ && p₁ < n && p₂ < n then
      (p₁, p₂) :: extractJoinEdges lvl n rest
    else
      extractJoinEdges lvl n rest
  | _ :: rest => extractJoinEdges lvl n rest

/-- Whether positions `u` and `v` share an undirected join edge in `edges`. -/
def isAdjacent (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.any fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u)

/-- Estimated selectivity score for table position `p` at level `lvl` (lower = more selective).
Equality to a literal reduces score most strongly, followed by range/string predicates and
`IS NOT NULL`. -/
def dimSelectivityScore (lvl p : Nat) (filter : List Expr) : Nat :=
  filter.foldl (fun score e =>
    match e with
    | .cmp .eq (.col l pos _) (.lit _) | .cmp .eq (.lit _) (.col l pos _) =>
      if l == lvl && pos == p then score - 100 else score
    | .cmp _ (.col l pos _) (.lit _) | .cmp _ (.lit _) (.col l pos _) =>
      if l == lvl && pos == p then score - 30 else score
    | .strPred _ (.col l pos _) (.lit _) =>
      if l == lvl && pos == p then score - 30 else score
    | .isNotNull (.col l pos _) =>
      if l == lvl && pos == p then score - 10 else score
    | _ => score) 1000

/-- Insert `x` into a list sorted ascending by `key`. -/
def insertByKey {β : Type} (key : β → Nat) (x : β) : List β → List β
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertByKey key x ys

/-- Stable insertion sort ascending by `key`. -/
def insertSortBy {β : Type} (key : β → Nat) : List β → List β
  | [] => []
  | x :: xs => insertByKey key x (insertSortBy key xs)

/-- Detect a star-schema center (fact table) in `site`: a table position `f < n` connected
to `≥ 2` distinct dimension tables with no dimension-to-dimension join edges among them.
Among qualifying centers, picks the one with the highest neighbor count. -/
def detectStarCenter (site : JoinSite) : Option Nat :=
  let n := site.tables.length
  let edges := extractJoinEdges site.lvl n site.filter
  let candidates := (List.range n).filter fun f =>
    let dims := ((List.range n).filter (· != f)).filter (isAdjacent edges f)
    dims.length ≥ 2 &&
      dims.all fun d₁ => dims.all fun d₂ => d₁ == d₂ || !(isAdjacent edges d₁ d₂)
  candidates.foldl (fun best f =>
    let degF := (((List.range n).filter (· != f)).filter (isAdjacent edges f)).length
    match best with
    | none => some f
    | some b =>
      let degB := (((List.range n).filter (· != b)).filter (isAdjacent edges b)).length
      if degF > degB then some f else some b) none

/-- **`starSchemaJoinChooser`**: a `JoinChooser` that detects a star schema, placing the
central fact table first, followed by its dimension tables ordered by estimated selectivity
(most selective first), followed by any remaining tables. Falls back to the identity order
`List.range n` when no star center is detected. -/
def starSchemaJoinChooser : JoinChooser := fun site =>
  let n := site.tables.length
  match detectStarCenter site with
  | some f =>
    if f < n then
      let edges := extractJoinEdges site.lvl n site.filter
      let others := (List.range n).filter (· != f)
      let (dims, rest) := others.partition (isAdjacent edges f)
      let sortedDims := insertSortBy (fun d => dimSelectivityScore site.lvl d site.filter) dims
      f :: (sortedDims ++ rest)
    else
      List.range n
  | none => List.range n

/-- **`starSchemaJoinOrder`**: reorders outermost joins (or top derived-table wrapper)
using `starSchemaJoinChooser`. -/
def starSchemaJoinOrder (q : Query) : Query :=
  joinOrderTop starSchemaJoinChooser q

/-- Reorders joins inside `EXISTS` subqueries using `starSchemaJoinChooser`. -/
def starSchemaJoinOrderExists (q : Query) : Query :=
  joinOrderExists starSchemaJoinChooser q

/-- Reorders joins under global `COUNT` aggregates using `starSchemaJoinChooser`. -/
def starSchemaJoinOrderCount (q : Query) : Query :=
  joinOrderCount starSchemaJoinChooser q

section StarSchemaProofs

private theorem insertByKey_perm {β : Type} (key : β → Nat) (x : β) :
    ∀ ys : List β, (insertByKey key x ys).Perm (x :: ys)
  | [] => .refl _
  | y :: ys => by
    simp only [insertByKey]
    split
    · exact .refl _
    · exact ((insertByKey_perm key x ys).cons y).trans (.swap x y ys)

private theorem insertSortBy_perm {β : Type} (key : β → Nat) :
    ∀ xs : List β, (insertSortBy key xs).Perm xs
  | [] => .nil
  | x :: xs => (insertByKey_perm key x _).trans ((insertSortBy_perm key xs).cons x)

private theorem filter_append_filter_not_perm {β : Type} (p : β → Bool) :
    ∀ xs : List β, (xs.filter p ++ xs.filter (fun x => !(p x))).Perm xs
  | [] => .nil
  | x :: xs => by
    have ih := filter_append_filter_not_perm p xs
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle (l₁ := xs.filter p) (a := x) (l₂ := xs.filter (fun y => !(p y)))).trans (ih.cons x)
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons x

private theorem partition_perm {β : Type} (p : β → Bool) (xs : List β) :
    ((xs.partition p).1 ++ (xs.partition p).2).Perm xs := by
  rw [List.partition_eq_filter_filter]
  exact filter_append_filter_not_perm p xs

private theorem cons_filter_ne_perm {β : Type} [DecidableEq β] (x : β) :
    ∀ {xs : List β}, xs.Nodup → x ∈ xs → (x :: xs.filter (· != x)).Perm xs
  | [], _, hmem => by simp at hmem
  | y :: ys, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hfilt : ys.filter (· != x) = ys :=
        List.filter_eq_self.mpr fun z hz => bne_iff_ne.mpr fun h => hnd.1 (h ▸ hz)
      simp [List.filter_cons, hfilt]
    · have hne : y ≠ x := fun h => hnd.1 (h ▸ hmem')
      simp only [List.filter_cons, bne_iff_ne.mpr hne, ↓reduceIte]
      exact (List.Perm.swap y x _).trans ((cons_filter_ne_perm x hnd.2 hmem').cons y)

/-- **`starSchemaJoinChooser_perm`**: `starSchemaJoinChooser` always returns a valid
permutation of `List.range site.tables.length`. -/
theorem starSchemaJoinChooser_perm (site : JoinSite) :
    (starSchemaJoinChooser site).Perm (List.range site.tables.length) := by
  unfold starSchemaJoinChooser
  cases hdet : detectStarCenter site with
  | none => exact List.Perm.refl _
  | some f =>
    dsimp only
    split
    · rename_i hlt
      let n := site.tables.length
      let edges := extractJoinEdges site.lvl n site.filter
      let others := (List.range n).filter (· != f)
      let part := others.partition (isAdjacent edges f)
      have hsort : (insertSortBy (fun d => dimSelectivityScore site.lvl d site.filter) part.1).Perm part.1 :=
        insertSortBy_perm _ part.1
      have hpart : (part.1 ++ part.2).Perm others := partition_perm (isAdjacent edges f) others
      have hcons : (f :: others).Perm (List.range n) :=
        cons_filter_ne_perm f List.nodup_range (List.mem_range.mpr hlt)
      exact (((hsort.append_right part.2).trans hpart).cons f).trans hcons
    · exact List.Perm.refl _

/-- **`starSchemaJoinOrder_outputNames`**: output column names are preserved. -/
theorem starSchemaJoinOrder_outputNames (q : Query) :
    (starSchemaJoinOrder q).outputNames = q.outputNames :=
  joinOrderTop_outputNames starSchemaJoinChooser q

/-- **`starSchemaJoinOrder_answers`**: star-schema join reordering preserves bag answers
(exact row multiplicities up to a permutation of unsorted rows) via `JoinOrder`. -/
theorem starSchemaJoinOrder_answers {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (q : Query) :
    ∃ rows, rows.Perm (preRows db [] q) ∧ evalQuery db (starSchemaJoinOrder q) = finishRows q rows :=
  joinOrderTop_answers db starSchemaJoinChooser q

/-- **`starSchemaJoinOrderExists_sound`**: star-schema join reordering inside `EXISTS`
preserves `evalQuery db` identically. -/
theorem starSchemaJoinOrderExists_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (q : Query) :
    evalQuery db (starSchemaJoinOrderExists q) = evalQuery db q :=
  joinOrderExists_sound db starSchemaJoinChooser q

/-- **`starSchemaJoinOrderCount_sound`**: star-schema join reordering under global `COUNT`
aggregates preserves `evalQuery db` identically. -/
theorem starSchemaJoinOrderCount_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (q : Query) :
    evalQuery db (starSchemaJoinOrderCount q) = evalQuery db q :=
  joinOrderCount_sound db starSchemaJoinChooser q

end StarSchemaProofs

/-! ## 3. `fullOuterToLeftOrInner` (`join.full-to-left`) -/

/-- Syntactic SQL `WHERE` pass deciding whether a `FULL OUTER JOIN` over `(L, R)` at
positions `0` and `1` of level `lvl` simplifies to `INNER`, `LEFT`, `RIGHT`, or stays `FULL`.
Uses `OuterToInner.rejectsNullAt`:
- `rejectsNullAt lvl 0 1` rejects NULL-padded `L` rows `(nullRow, r)` (eliminates unmatched `R`),
- `rejectsNullAt lvl 1 2` rejects NULL-padded `R` rows `(l, nullRow)` (eliminates unmatched `L`). -/
def fullOuterToLeftOrInner (lvl : Nat) (filter : List Expr) : JoinKind :=
  simplifyFullOuterJoin
    (filter.any (rejectsNullAt lvl 0 1))
    (filter.any (rejectsNullAt lvl 1 2))

section FullOuterProofs
variable {α : Type} [Scalar α] [DecidableEq α]

/-- **`fullOuterToLeft_sound`**: when a post-join filter rejects NULL-padded `L` rows
(`∀ r, p (nullRow, r) = false`), `FULL OUTER JOIN` reduces identically to `LEFT OUTER JOIN`. -/
theorem fullOuterToLeft_sound (L R : List (Row α))
    (onPred : Row α → Row α → Bool) (p : Row α × Row α → Bool)
    (hRejectLeftNull : ∀ r : Row α, p (nullRow, r) = false) :
    (evalFullOuterJoin L R onPred).filter p = (evalLeftOuterJoin L R onPred).filter p :=
  fullToLeft_sound L R onPred p hRejectLeftNull

/-- **`fullOuterToRight_sound`**: when a post-join filter rejects NULL-padded `R` rows
(`∀ l, p (l, nullRow) = false`), `FULL OUTER JOIN` reduces identically to `RIGHT OUTER JOIN`. -/
theorem fullOuterToRight_sound (L R : List (Row α))
    (onPred : Row α → Row α → Bool) (p : Row α × Row α → Bool)
    (hRejectRightNull : ∀ l : Row α, p (l, nullRow) = false) :
    (evalFullOuterJoin L R onPred).filter p = (evalRightOuterJoin L R onPred).filter p :=
  fullToRight_sound L R onPred p hRejectRightNull

/-- **`fullOuterToInner_sound`**: when post-join filters reject NULL-padded rows on both
`L` and `R`, `FULL OUTER JOIN` reduces identically to `INNER JOIN`. -/
theorem fullOuterToInner_sound (L R : List (Row α))
    (onPred : Row α → Row α → Bool) (p : Row α × Row α → Bool)
    (hRejectLeftNull : ∀ r : Row α, p (nullRow, r) = false)
    (hRejectRightNull : ∀ l : Row α, p (l, nullRow) = false) :
    (evalFullOuterJoin L R onPred).filter p = (evalInnerJoin L R onPred).filter p :=
  fullToInner_sound L R onPred p hRejectLeftNull hRejectRightNull

private theorem evalExpr_isNullAt_pair (db : Tables α) (S : Stack α) (lv : Level α)
    (lo hi : Nat) (hnull : ∀ p, lo ≤ p → p < hi → lv[p]? = some nullRow) :
    ∀ e : Expr, isNullAt S.length lo hi e = true →
      evalExpr db (S ++ [lv]) [] e = none
  | .col l p c, h => by
    simp only [isNullAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hlo⟩, hhi⟩ := h
    simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, hnull p hlo hhi, nullRow]
  | .arith _ a b, h | .cmp _ a b, h | .strPred _ a b, h => by
    simp only [isNullAt, Bool.or_eq_true] at h
    simp only [evalExpr]
    rcases h with ha | hb
    · rw [evalExpr_isNullAt_pair db S lv lo hi hnull a ha]; rfl
    · rw [evalExpr_isNullAt_pair db S lv lo hi hnull b hb]
      cases evalExpr db (S ++ [lv]) [] a <;> rfl
  | .abs a, h | .size a, h | .not a, h => by
    simp only [isNullAt] at h
    rw [evalExpr, evalExpr_isNullAt_pair db S lv lo hi hnull a h]; rfl
  | .lit _, h | .and _ _, h | .or _ _, h | .isNull _, h | .isNotNull _, h
  | .caseWhen _ _, h | .fn _ _, h | .countStar, h | .agg _ _, h
  | .exists _, h | .sub _, h | .array _, h => by simp [isNullAt] at h

private theorem isTrue_andCell_pair (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  simp only [andCell, isTrue, truthOf, boolCell]
  cases ha : a.bind Scalar.truth <;> cases hb : b.bind Scalar.truth
  · rfl
  · rename_i bb; cases bb <;> simp [and3, Scalar.truth_ofBool]
  · rename_i ba; cases ba <;> simp [and3, Scalar.truth_ofBool]
  · rename_i ba bb; cases ba <;> cases bb <;> simp [and3, Scalar.truth_ofBool]

private theorem isTrue_orCell_pair (a b : Option α) :
    isTrue (orCell a b) = (isTrue a || isTrue b) := by
  simp only [orCell, isTrue, truthOf, boolCell]
  cases ha : a.bind Scalar.truth <;> cases hb : b.bind Scalar.truth
  · rfl
  · rename_i bb; cases bb <;> simp [or3, Scalar.truth_ofBool]
  · rename_i ba; cases ba <;> simp [or3, Scalar.truth_ofBool]
  · rename_i ba bb; cases ba <;> cases bb <;> simp [or3, Scalar.truth_ofBool]

private theorem evalExpr_rejectsNullAt_pair (db : Tables α) (S : Stack α) (lv : Level α)
    (lo hi : Nat) (hnull : ∀ p, lo ≤ p → p < hi → lv[p]? = some nullRow) :
    ∀ e : Expr, rejectsNullAt S.length lo hi e = true →
      isTrue (evalExpr db (S ++ [lv]) [] e) = false
  | .isNotNull a, h => by
    simp only [rejectsNullAt] at h
    rw [evalExpr, evalExpr_isNullAt_pair db S lv lo hi hnull a h]
    simp [isTrue, truthOf, Scalar.truth_ofBool]
  | .cmp op a b, h => by
    simp only [rejectsNullAt, Bool.or_eq_true] at h
    have hnone : evalExpr db (S ++ [lv]) [] (.cmp op a b) = none := by
      simp only [evalExpr]
      rcases h with ha | hb
      · rw [evalExpr_isNullAt_pair db S lv lo hi hnull a ha]; rfl
      · rw [evalExpr_isNullAt_pair db S lv lo hi hnull b hb]
        cases evalExpr db (S ++ [lv]) [] a <;> rfl
    rw [hnone]; rfl
  | .strPred op a b, h => by
    simp only [rejectsNullAt, Bool.or_eq_true] at h
    have hnone : evalExpr db (S ++ [lv]) [] (.strPred op a b) = none := by
      simp only [evalExpr]
      rcases h with ha | hb
      · rw [evalExpr_isNullAt_pair db S lv lo hi hnull a ha]; rfl
      · rw [evalExpr_isNullAt_pair db S lv lo hi hnull b hb]
        cases evalExpr db (S ++ [lv]) [] a <;> rfl
    rw [hnone]; rfl
  | .and a b, h => by
    simp only [rejectsNullAt, Bool.or_eq_true] at h
    rw [evalExpr, isTrue_andCell_pair]
    rcases h with ha | hb
    · rw [evalExpr_rejectsNullAt_pair db S lv lo hi hnull a ha]; rfl
    · rw [evalExpr_rejectsNullAt_pair db S lv lo hi hnull b hb]; simp
  | .or a b, h => by
    simp only [rejectsNullAt, Bool.and_eq_true] at h
    rw [evalExpr, isTrue_orCell_pair,
      evalExpr_rejectsNullAt_pair db S lv lo hi hnull a h.1,
      evalExpr_rejectsNullAt_pair db S lv lo hi hnull b h.2]
    rfl
  | .col _ _ _, h | .lit _, h | .arith _ _ _, h | .not _, h | .isNull _, h
  | .caseWhen _ _, h | .size _, h | .abs _, h | .fn _ _, h | .countStar, h
  | .agg _ _, h | .exists _, h | .sub _, h | .array _, h => by simp [rejectsNullAt] at h

private theorem holdsAll_rejectsNullAt_pair (db : Tables α) (S : Stack α) (lv : Level α)
    (lo hi : Nat) (hnull : ∀ p, lo ≤ p → p < hi → lv[p]? = some nullRow) :
    ∀ filter : List Expr, filter.any (rejectsNullAt S.length lo hi) = true →
      holdsAll db (S ++ [lv]) filter = false
  | [], h => by simp at h
  | e :: rest, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [holdsAll]
    rcases h with he | hrest
    · rw [evalExpr_rejectsNullAt_pair db S lv lo hi hnull e he]; rfl
    · rw [holdsAll_rejectsNullAt_pair db S lv lo hi hnull rest hrest]; simp

/-- **`fullOuterToLeftOrInner_sound`**: syntactic `WHERE`-filter simplification of
`FULL OUTER JOIN` via `rejectsNullAt` preserves exact filtered join rows identically. -/
theorem fullOuterToLeftOrInner_sound (db : Tables α) (S : Stack α)
    (L R : List (Row α)) (onPred : Row α → Row α → Bool) (filter : List Expr) :
    (evalJoin (fullOuterToLeftOrInner S.length filter) L R onPred).filter
      (fun pair => holdsAll db (S ++ [[pair.1, pair.2]]) filter) =
    (evalFullOuterJoin L R onPred).filter
      (fun pair => holdsAll db (S ++ [[pair.1, pair.2]]) filter) := by
  apply simplifyFullOuterJoin_sound
  · intro hleft r
    exact holdsAll_rejectsNullAt_pair db S [nullRow, r] 0 1
      (fun p h0 h1 => by have hp : p = 0 := (by omega); subst hp; rfl) filter hleft
  · intro hright l
    exact holdsAll_rejectsNullAt_pair db S [l, nullRow] 1 2
      (fun p h1 h2 => by have hp : p = 1 := (by omega); subst hp; rfl) filter hright

end FullOuterProofs

/-! ## 4. `corrInToLateralSemi` (`subq.corr-in-lateral`) -/

/-- Build the correlated `EXISTS` semi-join expression equivalent to
`x IN (SELECT r.v FROM r WHERE r.k = outer.k AND p_r)`:
`EXISTS (SELECT 1 FROM r WHERE r.k = outer.k AND r.v = x AND p_r)`. -/
def corrInToExistsExpr (lvl : Nat) (x : Expr) (rTbl vCol : String)
    (corrEq : Expr) (p_r : List Expr) : Expr :=
  .exists (.mk false [(.lit (.int 1), "_")] [.item (.table rTbl)]
    (corrEq :: .cmp .eq (.col lvl 0 vCol) x :: p_r) none [] 0 none)

/-- Concrete `Expr` rewrite for correlated `IN` predicates encoded as
`.fn "__corr_in" [x, .sub (SELECT r.v FROM r WHERE corrEq AND p_r)]` at stack depth `lvl`. -/
def corrInToLateralSemiExpr (lvl : Nat) : Expr → Expr
  | .fn "__corr_in" [x, .sub (.mk false [(.col l 0 vCol, _)] [.item (.table rTbl)] (corrEq :: p_r) none [] 0 none)] =>
    if l == lvl && x.allCols none (fun l' _ _ => l' < lvl) 0 then
      corrInToExistsExpr lvl x rTbl vCol corrEq p_r
    else
      .fn "__corr_in" [x, .sub (.mk false [(.col l 0 vCol, vCol)] [.item (.table rTbl)] (corrEq :: p_r) none [] 0 none)]
  | .and a b => .and (corrInToLateralSemiExpr lvl a) (corrInToLateralSemiExpr lvl b)
  | e => e

/-- Apply `corrInToLateralSemiExpr` to `WHERE` predicates of one `Select` at query level `lvl`. -/
def corrInToLateralSemiSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter.map (corrInToLateralSemiExpr (lvl + 1))) grp ord off lim
  | q@(.unionAll ..) => q

/-- Concrete `Sql.Select` pass for `subq.corr-in-lateral`, ready for pipeline use. -/
def corrInToLateralSemi (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) corrInToLateralSemiSelect 0

theorem corrInToLateralSemiSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (corrInToLateralSemiSelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

/-- **`corrInToLateralSemi_outputNames`**: output column names are preserved. -/
theorem corrInToLateralSemi_outputNames (q : Query) :
    (corrInToLateralSemi q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ corrInToLateralSemiSelect_outputNames 0 q

section CorrInSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem or3_eq_some_true {a b : Option Bool} :
    or3 a b = some true ↔ a = some true ∨ b = some true := by
  cases a with
  | none =>
    cases b with
    | none => simp [or3]
    | some bb => cases bb <;> simp [or3]
  | some ba =>
    cases ba <;> cases b with
    | none => simp [or3]
    | some bb => cases bb <;> simp [or3]

private theorem isTrue_cmpCell_eq_iff (a b : Option α) :
    isTrue (cmpCell .eq a b) = true ↔ ∃ v : α, a = some v ∧ b = some v := by
  cases a with
  | none => simp [cmpCell, isTrue, truthOf]
  | some va =>
    cases b with
    | none => simp [cmpCell, isTrue, truthOf]
    | some vb =>
      simp only [cmpCell, cmpVal, isTrue_ofBool, decide_eq_true_eq, Option.some.injEq]
      constructor
      · intro h; exact ⟨va, rfl, h.symm⟩
      · rintro ⟨v, rfl, rfl⟩; rfl

private theorem evalIn_eq_some_true_iff (x : Option α) :
    ∀ ys : List (Option α),
      evalIn x ys = some true ↔ ∃ y ∈ ys, isTrue (cmpCell .eq y x) = true
  | [] => by simp [evalIn]
  | y :: ys => by
    simp only [evalIn, or3_eq_some_true, evalIn_eq_some_true_iff x ys, List.mem_cons]
    have hhead :
        (match x, y with | some vx, some vy => some (decide (vx = vy)) | _, _ => none) = some true ↔
        isTrue (cmpCell .eq y x) = true := by
      rw [isTrue_cmpCell_eq_iff]
      cases x with
      | none => simp
      | some vx =>
        cases y with
        | none => simp
        | some vy =>
          simp only [Option.some.injEq, decide_eq_true_eq]
          constructor
          · intro h; exact ⟨vx, h.symm, rfl⟩
          · rintro ⟨v, rfl, rfl⟩; rfl
    constructor
    · rintro (h | ⟨z, hz, hzx⟩)
      · exact ⟨y, .inl rfl, hhead.mp h⟩
      · exact ⟨z, .inr hz, hzx⟩
    · rintro ⟨z, rfl | hz, hzx⟩
      · exact .inl (hhead.mpr hzx)
      · exact .inr ⟨z, hz, hzx⟩

/-- Stack relation for pushing one inner level `[[r]]` on top of `S` when `e` only references
levels `< S.length`. -/
private def PushLevelRel (n : Nat) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  n ≤ S₁.length ∧ n ≤ S₂.length ∧ ∀ l, l < n → S₁[l]? = S₂[l]?

private theorem pushLevelRel_spec (db : Tables α) (n : Nat) :
    MapColsSpec db none (fun l _ _ => l < n) Expr.col (PushLevelRel (α := α) n) where
  push := fun _ S₁ S₂ lv ⟨h1, h2, hlt⟩ _ => by
    refine ⟨by simp; omega, by simp; omega, fun l hl => ?_⟩
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact hlt l hl
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun _ S₁ S₂ _ _ l p c ⟨_, _, hlt⟩ _ hok => by
    simp only [decide_eq_true_eq] at hok
    simp only [evalExpr, lookupCol, hlt l hok]

private theorem evalExpr_push_level (db : Tables α) (S : Stack α) (lv : Level α) (x : Expr)
    (hx : x.allCols none (fun l _ _ => l < S.length) 0 = true) :
    evalExpr db (S ++ [lv]) [] x = evalExpr db S [] x := by
  have hR : PushLevelRel S.length 0 S (S ++ [lv]) :=
    ⟨Nat.le_refl _, by simp, fun l hl => (List.getElem?_append_left hl).symm⟩
  have h := evalExpr_mapCols (pushLevelRel_spec db S.length) hR .nil x hx
  rw [Expr.mapCols_id] at h
  exact h

/-- **`corrInToLateralSemi_sound`**: unconditionally (for arbitrary multi-row correlated
subqueries and exact 3-valued SQL NULL semantics), `x IN (SELECT r.v FROM r WHERE corrEq AND p_r)`
evaluates to `TRUE` iff `EXISTS (SELECT 1 FROM r WHERE corrEq AND r.v = x AND p_r)` evaluates
to `TRUE`. -/
theorem corrInToLateralSemi_sound (db : Tables α) (S : Stack α)
    (x : Expr) (rTbl vCol : String) (corrEq : Expr) (p_r : List Expr)
    (hx : x.allCols none (fun l _ _ => l < S.length) 0 = true) :
    decide (evalIn (evalExpr db S [] x)
      ((evalSelect db S
        (.mk false [(.col S.length 0 vCol, vCol)] [.item (.table rTbl)]
          (corrEq :: p_r) none [] 0 none)).map fun row => (row.head?).bind (·.2)) = some true) =
    isTrue (evalExpr db S [] (corrInToExistsExpr S.length x rTbl vCol corrEq p_r)) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, evalIn_eq_some_true_iff]
  simp only [corrInToExistsExpr, evalExpr, isTrue_ofBool, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, evalSelect, evalFroms, evalItem, List.flatMap_singleton,
    List.nil_append, List.map_map, window, orderRows_nil, List.drop_zero,
    Bool.false_eq_true, ↓reduceIte, List.filter_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [List.mem_map] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    rw [List.mem_filter] at hr
    obtain ⟨hrMem, hholds⟩ := hr
    simp only [Function.comp_apply, evalItems, evalExpr, lookupCol,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      List.head?_cons, Option.bind_some] at hyx
    intro hnil
    have hmem : [("_", Scalar.ofLit (.int 1))] ∈
        List.map ((fun p => evalItems db (S ++ [p.1]) p.2 [(.lit (.int 1), "_")]) ∘
          (fun lv => (lv, [lv])) ∘ fun row => [row])
          ((db rTbl).filter ((fun lv => holdsAll db (S ++ [lv])
            (corrEq :: .cmp .eq (.col S.length 0 vCol) x :: p_r)) ∘ fun row => [row])) := by
      rw [List.mem_map]
      refine ⟨r, List.mem_filter.mpr ⟨hrMem, ?_⟩, rfl⟩
      simp only [Function.comp_apply, holdsAll, Bool.and_eq_true] at hholds ⊢
      refine ⟨hholds.1, ?_, hholds.2⟩
      simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, evalExpr_push_level db S [r] x hx]
      exact hyx
    rw [hnil] at hmem
    exact List.not_mem_nil hmem
  · intro hne
    obtain ⟨outRow, hmem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_map] at hmem
    obtain ⟨r, hr, _⟩ := hmem
    rw [List.mem_filter] at hr
    obtain ⟨hrMem, hholds⟩ := hr
    simp only [Function.comp_apply, holdsAll, Bool.and_eq_true] at hholds
    obtain ⟨hcorr, heq, hpr⟩ := hholds
    simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, evalExpr_push_level db S [r] x hx] at heq
    refine ⟨r vCol, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hrMem, ?_⟩, ?_⟩, heq⟩
    · simp only [Function.comp_apply, holdsAll, Bool.and_eq_true]
      exact ⟨hcorr, hpr⟩
    · simp [Function.comp_apply, evalItems, evalExpr, lookupCol,
        List.getElem?_append_right (Nat.le_refl _)]

end CorrInSound

end CypherLean.Sql
