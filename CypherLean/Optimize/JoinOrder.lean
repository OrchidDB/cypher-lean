import CypherLean.Optimize.ExistsSemijoin

/-!
# Join order

A `SELECT` whose `FROM` lists only base tables joins them in list order: the
evaluator enumerates the product left to right. Reordering the tables changes
the order of the joined rows but not which rows there are, as long as every
column reference follows its table to its new position.

`swapSelect lvl i q` swaps the tables at positions `i` and `i + 1` of a `SELECT`
at query level `lvl` and rewrites every reference `(lvl, i)` to `(lvl, i + 1)`
and back, including references from nested subqueries. Any join order is a
sequence of such swaps (`swapsSelect`).

What a reorder preserves depends on where the `SELECT` sits:

- `preRows_swapsSelect`: for an ungrouped `SELECT`, the rows before `ORDER BY`,
  `OFFSET` and `LIMIT` are a permutation of the original rows, with the same
  duplicate counts.
- `evalSelect_isEmpty_swapsSelect`: so an `EXISTS` subquery has a row exactly when
  the original does. `joinOrderExists` reorders inside `EXISTS` and preserves
  `evalQuery` exactly (`joinOrderExists_sound`).
- `joinOrderTop_answers`: at the top of a query, the reordered query returns
  what the original query returns from some permutation of its unsorted rows.
  That is the openCypher contract: without `ORDER BY` the row order is not
  specified, and with `ORDER BY` ties may come in any order.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Swapping two adjacent positions -/

/-- Swap the elements at `i` and `i + 1`. -/
def swapAt {β : Type} (i : Nat) (l : List β) : List β :=
  match l.drop i with
  | a :: b :: rest => l.take i ++ b :: a :: rest
  | _ => l

/-- Where position `p` moves when positions `i` and `i + 1` swap. -/
def swapIdx (i p : Nat) : Nat := if p == i then i + 1 else if p == i + 1 then i else p

theorem swapAt_cons {β : Type} (i : Nat) (x : β) (l : List β) :
    swapAt (i + 1) (x :: l) = x :: swapAt i l := by
  simp only [swapAt, List.drop_succ_cons, List.take_succ_cons]
  split <;> rfl

theorem swapAt_zero {β : Type} (a b : β) (l : List β) : swapAt 0 (a :: b :: l) = b :: a :: l := rfl

theorem length_swapAt {β : Type} : ∀ (i : Nat) (l : List β), (swapAt i l).length = l.length
  | 0, [] | 0, [_] => rfl
  | 0, _ :: _ :: _ => by simp [swapAt]
  | _ + 1, [] => rfl
  | i + 1, x :: l => by rw [swapAt_cons]; simp [length_swapAt i l]

theorem getElem?_swapAt {β : Type} :
    ∀ (i : Nat) (l : List β), i + 1 < l.length → ∀ p, (swapAt i l)[swapIdx i p]? = l[p]?
  | 0, [], h, _ | 0, [_], h, _ => by simp at h
  | 0, a :: b :: l, _, p => by
    rw [swapAt_zero]
    match p with
    | 0 => rfl
    | 1 => rfl
    | p + 2 => simp [swapIdx]
  | _ + 1, [], h, _ => by simp at h
  | i + 1, x :: l, h, p => by
    rw [swapAt_cons]
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    match p with
    | 0 => simp [swapIdx]
    | p + 1 =>
      have := getElem?_swapAt i l h p
      have hidx : swapIdx (i + 1) (p + 1) = swapIdx i p + 1 := by
        unfold swapIdx
        by_cases h1 : p = i <;> by_cases h2 : p = i + 1 <;> simp [h1, h2] <;> omega
      rw [hidx, List.getElem?_cons_succ, List.getElem?_cons_succ, this]

/-! ## Column references follow their table -/

/-- Rewrite a reference at level `lvl` to the swapped position. -/
def swapCol (lvl i : Nat) : Nat → Nat → String → Expr :=
  fun l p c => .col l (if l == lvl then swapIdx i p else p) c

/-- `S₂` is `S₁` with positions `i` and `i + 1` of level `lvl` swapped. -/
def SwapRel {α : Type} (lvl i : Nat) (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧ lvl < S₁.length ∧ (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
    ∀ lv, S₁[lvl]? = some lv → S₂[lvl]? = some (swapAt i lv) ∧ i + 1 < lv.length

section Spec
variable {α : Type} [Scalar α] [DecidableEq α]

theorem swapRel_spec (db : Tables α) (lvl i : Nat) :
    MapColsSpec db none (fun _ _ _ => true) (swapCol lvl i) (SwapRel lvl i) where
  push := fun d S₁ S₂ lv ⟨hlen, hlt, hne, hlv⟩ _ => by
    refine ⟨by simp [hlen], by simp; omega, fun l hl => ?_, fun lv' h1 => ?_⟩
    · by_cases hlt : l < S₁.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left (hlen ▸ hlt)]
        exact hne l hl
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
    · rw [List.getElem?_append_left hlt] at h1
      obtain ⟨h2, hi⟩ := hlv lv' h1
      exact ⟨by rw [List.getElem?_append_left (hlen ▸ hlt)]; exact h2, hi⟩
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun d S₁ S₂ _ _ l p c ⟨hlen, _, hne, hlv⟩ _ _ => by
    simp only [swapCol, evalExpr]
    unfold lookupCol
    by_cases hl : l = lvl
    · subst hl
      simp only [beq_self_eq_true, ↓reduceIte]
      cases h1 : S₁[l]? with
      | none =>
        have : S₂[l]? = none := List.getElem?_eq_none (by
          have := List.getElem?_eq_none_iff.mp h1; omega)
        rw [this]
      | some lv =>
        obtain ⟨h2, hi⟩ := hlv lv h1
        rw [h2]
        simp only
        rw [getElem?_swapAt i lv hi p]
    · have : (l == lvl) = false := by simpa using hl
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      rw [hne l hl]

end Spec

/-! ## The rewrite -/

def allTrue : Nat → Nat → String → Bool := fun _ _ _ => true

/-- The table names of a `FROM` that lists only base tables. -/
def baseTables : List From → Option (List String)
  | [] => some []
  | .item (.table t) :: rest => (baseTables rest).map (t :: ·)
  | _ => none

def tableFroms (ts : List String) : List From := ts.map fun t => .item (.table t)

theorem baseTables_spec : ∀ {froms : List From} {ts : List String},
    baseTables froms = some ts → froms = tableFroms ts
  | [], ts, h => by simp [baseTables] at h; subst h; rfl
  | .item (.table t) :: rest, ts, h => by
    simp only [baseTables] at h
    cases hr : baseTables rest with
    | none => simp [hr] at h
    | some ts' =>
      simp [hr] at h
      subst h
      rw [baseTables_spec hr]; rfl
  | .item (.derived _) :: _, _, h | .item (.lateral _) :: _, _, h | .item (.unnest _) :: _, _, h
  | .item (.recTrail ..) :: _, _, h | .item (.magicRecTrail ..) :: _, _, h
  | .item (.reach ..) :: _, _, h | .item (.minDepthReach ..) :: _, _, h | .item (.windowAgg ..) :: _, _, h | .leftJoin _ _ :: _, _, h => by simp [baseTables] at h

/-- True when `.col l p c` appears verbatim in `ks`. -/
def colInKeys (l p : Nat) (c : String) : List Expr → Bool
  | [] => false
  | .col l' p' c' :: rest => (l == l' && p == p' && c == c') || colInKeys l p c rest
  | _ :: rest => colInKeys l p c rest

mutual
/-- True when an expression under `GROUP BY ks` depends on its group only through
the grouping key columns `ks` and multiset-invariant counts (`COUNT(*)`, `COUNT(e)`,
`COUNT(DISTINCT e)`). -/
def Expr.permSafeGrouped (ks : List Expr) : Expr → Bool
  | .col l p c => colInKeys l p c ks
  | .lit _ | .countStar => true
  | .agg .count a | .agg .countDistinct a => a.noAgg && a.allCols none allTrue 0
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.permSafeGrouped ks && b.permSafeGrouped ks
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => a.permSafeGrouped ks
  | .caseWhen arms d => armsPermSafeGrouped ks arms && d.permSafeGrouped ks
  | .fn _ args | .array args => exprsPermSafeGrouped ks args
  | _ => false

def armsPermSafeGrouped (ks : List Expr) : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.permSafeGrouped ks && v.permSafeGrouped ks && armsPermSafeGrouped ks rest

def exprsPermSafeGrouped (ks : List Expr) : List Expr → Bool
  | [] => true
  | e :: rest => e.permSafeGrouped ks && exprsPermSafeGrouped ks rest
end

def itemsPermSafeGrouped (ks : List Expr) : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => e.permSafeGrouped ks && itemsPermSafeGrouped ks rest

/-- Swap tables `i` and `i + 1` of an ungrouped `SELECT`, or a `GROUP BY ks`
`SELECT` whose projections depend only on `ks` and `COUNT` aggregates, over base
tables at level `lvl`. Anything else is left alone. -/
def swapSelect (lvl i : Nat) : Select → Select
  | q@(.mk d items froms filter none ord off lim) =>
    match baseTables froms with
    | some ts =>
      if i + 1 < ts.length && itemsAllCols none allTrue 0 items && exprsAllCols none allTrue 0 filter then
        .mk d (itemsMapCols none (swapCol lvl i) 0 items) (tableFroms (swapAt i ts))
          (exprsMapCols none (swapCol lvl i) 0 filter) none ord off lim
      else q
    | none => q
  | q@(.mk d items froms filter (some (k :: ks)) ord off lim) =>
    match baseTables froms with
    | some ts =>
      if i + 1 < ts.length && itemsPermSafeGrouped (k :: ks) items &&
          itemsAllCols none allTrue 0 items && exprsAllCols none allTrue 0 filter &&
          exprsAllCols none allTrue 0 (k :: ks) then
        .mk d (itemsMapCols none (swapCol lvl i) 0 items) (tableFroms (swapAt i ts))
          (exprsMapCols none (swapCol lvl i) 0 filter)
          (some (exprsMapCols none (swapCol lvl i) 0 (k :: ks))) ord off lim
      else q
    | none => q
  | q => q

def swapsSelect (lvl : Nat) : List Nat → Select → Select
  | [], q => q
  | i :: is, q => swapsSelect lvl is (swapSelect lvl i q)

/-! ## Rows before ordering -/

section Rows
variable {α : Type} [Scalar α] [DecidableEq α]

/-- The rows of a `SELECT` before `ORDER BY`, `OFFSET` and `LIMIT`. -/
def preRows (db : Tables α) (S : Stack α) : Select → List (OutRow α)
  | .mk d items froms filter grp _ _ _ =>
    let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
    let groups : List (Level α × List (Level α)) := match grp with
      | none => kept.map fun lv => (lv, [lv])
      | some [] => [(kept.headD [], kept)]
      | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks) kept).map fun g => (g.headD [], g)
    let out := groups.map fun p => evalItems db (S ++ [p.1]) p.2 items
    if d then uniqueBy id out else out
  | q => evalSelect db S q

/-- What a `SELECT` returns from rows that stand in for its unsorted rows. -/
def finishRows : Select → List (OutRow α) → List (OutRow α)
  | .mk _ _ _ _ _ ord off lim, rows => window off lim (orderRows ord rows)
  | _, rows => rows

theorem finishRows_preRows (db : Tables α) (S : Stack α) (q : Select) :
    finishRows q (preRows db S q) = evalSelect db S q := by
  cases q with
  | unionAll => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | none => simp only [finishRows, preRows, evalSelect]
    | some ks => cases ks <;> simp only [finishRows, preRows, evalSelect]

/-- The product of the rows of `ts`, left to right. -/
def tableProduct (db : Tables α) : List String → List (Level α)
  | [] => [[]]
  | t :: ts => (db t).flatMap fun r => (tableProduct db ts).map (r :: ·)

theorem evalFroms_tableFroms (db : Tables α) (S : Stack α) :
    ∀ (ts : List String) (acc : List (Level α)),
      evalFroms db S (tableFroms ts) acc = acc.flatMap fun lv => (tableProduct db ts).map (lv ++ ·)
  | [], acc => by simp [tableFroms, evalFroms, tableProduct]
  | t :: ts, acc => by
    simp only [tableFroms, List.map_cons, evalFroms, evalItem] at *
    rw [show (ts.map fun t => From.item (.table t)) = tableFroms ts from rfl,
      evalFroms_tableFroms db S ts, List.flatMap_assoc]
    simp only [tableProduct, List.flatMap_map, List.map_flatMap, List.map_map]
    congr 1; funext lv
    congr 1; funext r
    congr 1; funext u
    simp

theorem length_of_mem_tableProduct (db : Tables α) :
    ∀ (ts : List String) (lv : Level α), lv ∈ tableProduct db ts → lv.length = ts.length
  | [], lv, h => by simp [tableProduct] at h; subst h; rfl
  | t :: ts, lv, h => by
    simp only [tableProduct, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, u, hu, rfl⟩ := h
    simp [length_of_mem_tableProduct db ts u hu]

private theorem perm_flatMap_congr {β γ : Type} {f g : β → List γ} :
    ∀ (l : List β), (∀ x ∈ l, (f x).Perm (g x)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .nil
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact (h x (List.mem_cons_self ..)).append
      (perm_flatMap_congr xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem perm_flatMap_append {β γ : Type} (f g : β → List γ) :
    ∀ l : List β, (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .nil
  | x :: xs => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine ((List.Perm.append_left _ (perm_flatMap_append f g xs)).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

private theorem perm_flatMap_comm {β γ δ : Type} (f : β → γ → List δ) :
    ∀ (xs : List β) (ys : List γ),
      (xs.flatMap fun x => ys.flatMap fun y => f x y).Perm
        (ys.flatMap fun y => xs.flatMap fun x => f x y)
  | [], ys => by simp
  | x :: xs, ys => by
    simp only [List.flatMap_cons]
    refine (List.Perm.append_left _ (perm_flatMap_comm f xs ys)).trans ?_
    exact (perm_flatMap_append (fun y => f x y) (fun y => xs.flatMap fun x => f x y) ys).symm

theorem tableProduct_swapAt (db : Tables α) :
    ∀ (i : Nat) (ts : List String), i + 1 < ts.length →
      (tableProduct db (swapAt i ts)).Perm ((tableProduct db ts).map (swapAt i))
  | 0, [], h | 0, [_], h => by simp at h
  | 0, a :: b :: rest, _ => by
    rw [swapAt_zero]
    simp only [tableProduct, List.map_flatMap, List.map_map]
    have : ∀ (ra rb : Row α),
        ((tableProduct db rest).map ((swapAt 0) ∘ (ra :: ·) ∘ (rb :: ·))) =
          (tableProduct db rest).map ((rb :: ·) ∘ (ra :: ·)) := by
      intro ra rb; congr 1
    simp only [Function.comp_def, swapAt_zero] at this ⊢
    exact perm_flatMap_comm (fun rb ra => (tableProduct db rest).map fun u => rb :: ra :: u) (db b) (db a)
  | _ + 1, [], h => by simp at h
  | i + 1, t :: ts, h => by
    rw [swapAt_cons]
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at h
    simp only [tableProduct, List.map_flatMap, List.map_map]
    apply perm_flatMap_congr
    intro r _
    have := (tableProduct_swapAt db i ts h).map (r :: ·)
    simp only [List.map_map] at this
    refine this.trans ?_
    simp only [Function.comp_def, swapAt_cons]
    exact List.Perm.refl _

theorem count_uniqueBy_id {β : Type} [DecidableEq β] (a : β) :
    ∀ l : List β, (uniqueBy id l).count a = if a ∈ l then 1 else 0
  | [] => by simp [uniqueBy]
  | x :: xs => by
    simp only [uniqueBy, id]
    split
    · rename_i hx
      rw [count_uniqueBy_id a xs]
      have hxs : x ∈ xs := by
        obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hx
        simpa [← of_decide_eq_true he] using hy
      by_cases ha : a = x
      · subst ha; simp [hxs]
      · simp [ha]
    · rw [List.count_cons, count_uniqueBy_id a xs]
      rename_i hx
      have hxs : x ∉ xs := fun hm => hx (List.any_eq_true.mpr ⟨x, hm, by simp⟩)
      by_cases ha : a = x
      · subst ha; simp [hxs]
      · simp [ha, Ne.symm ha]

theorem uniqueBy_id_perm {β : Type} [DecidableEq β] {l₁ l₂ : List β} (h : l₁.Perm l₂) :
    (uniqueBy id l₁).Perm (uniqueBy id l₂) := by
  rw [List.perm_iff_count]
  intro a
  rw [count_uniqueBy_id, count_uniqueBy_id]
  simp [h.mem_iff]

private theorem perm_filterMap_rows {β γ : Type} (f : β → Option γ) {l₁ l₂ : List β}
    (h : l₁.Perm l₂) : (l₁.filterMap f).Perm (l₂.filterMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
    simp only [List.filterMap_cons]
    cases f x with
    | none => exact ih
    | some y => exact ih.cons y
  | swap x y l =>
    simp only [List.filterMap_cons]
    cases f x <;> cases f y
    · exact .refl _
    · exact .refl _
    · exact .refl _
    · exact .swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def firstKeys [DecidableEq β] (key : γ → β) : List γ → List β
  | [] => []
  | x :: xs => key x :: firstKeys key (xs.filter fun y => !decide (key y = key x))
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (by simp))

private theorem groupBy_eq_firstKeys_map [DecidableEq β] (key : γ → β) :
    ∀ l : List γ,
      groupBy key l = (firstKeys key l).map fun k => l.filter fun y => decide (key y = k) := by
  intro l
  have aux : ∀ (n : Nat) (l : List γ), l.length ≤ n →
      groupBy key l = (firstKeys key l).map fun k => l.filter fun y => decide (key y = k) := by
    intro n
    induction n with
    | zero =>
      intro l hl
      cases l with
      | nil => simp [groupBy, firstKeys]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl
      cases l with
      | nil => simp [groupBy, firstKeys]
      | cons x xs =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hl
        rw [groupBy, firstKeys, List.map_cons]
        congr 1
        · simp [List.filter_cons]
        · have hlen : (xs.filter fun y => !decide (key y = key x)).length ≤ m :=
            Nat.le_trans (List.length_filter_le _ _) hl
          rw [ih _ hlen]
          apply List.map_congr_left
          intro k hk
          have hkx : k ≠ key x := by
            have hmem : ∀ (n' : Nat) (ys : List γ), ys.length ≤ n' →
                ∀ k' ∈ firstKeys key ys, ∃ y ∈ ys, key y = k' := by
              intro n'; induction n' with
              | zero =>
                intro ys hys k' hk'
                cases ys with
                | nil => simp [firstKeys] at hk'
                | cons _ _ => simp at hys
              | succ r ihr =>
                intro ys hys k' hk'
                cases ys with
                | nil => simp [firstKeys] at hk'
                | cons a as =>
                  simp only [List.length_cons, Nat.add_le_add_iff_right] at hys
                  rw [firstKeys, List.mem_cons] at hk'
                  rcases hk' with rfl | hk'
                  · exact ⟨a, List.mem_cons_self .., rfl⟩
                  · obtain ⟨y, hy, rfl⟩ := ihr _ (Nat.le_trans (List.length_filter_le _ _) hys) k' hk'
                    exact ⟨y, List.mem_cons_of_mem _ (List.mem_filter.mp hy).1, rfl⟩
            obtain ⟨y, hy, rfl⟩ := hmem m _ hlen k hk
            have := (List.mem_filter.mp hy).2
            simpa using this
          simp only [List.filter_cons, decide_eq_false (Ne.symm hkx), Bool.false_eq_true, ↓reduceIte]
          rw [List.filter_filter]
          apply List.filter_congr
          intro y _
          by_cases hy : key y = k
          · subst hy; simp [hkx]
          · simp [hy]
  exact aux l.length l (Nat.le_refl _)

private theorem mem_firstKeys_iff [DecidableEq β] (key : γ → β) (l : List γ) (k : β) :
    k ∈ firstKeys key l ↔ ∃ x ∈ l, key x = k := by
  have aux : ∀ (n : Nat) (l : List γ), l.length ≤ n →
      (k ∈ firstKeys key l ↔ ∃ x ∈ l, key x = k) := by
    intro n
    induction n with
    | zero =>
      intro l hl; cases l with
      | nil => simp [firstKeys]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl; cases l with
      | nil => simp [firstKeys]
      | cons a as =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hl
        rw [firstKeys, List.mem_cons, ih _ (Nat.le_trans (List.length_filter_le _ _) hl)]
        constructor
        · rintro (rfl | ⟨y, hy, rfl⟩)
          · exact ⟨a, List.mem_cons_self .., rfl⟩
          · exact ⟨y, List.mem_cons_of_mem _ (List.mem_filter.mp hy).1, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inl rfl
          · by_cases hka : key y = key a
            · exact Or.inl hka
            · exact Or.inr ⟨y, List.mem_filter.mpr ⟨hy, by simp [hka]⟩, rfl⟩
  exact aux l.length l (Nat.le_refl _)

private theorem nodup_firstKeys [DecidableEq β] (key : γ → β) (l : List γ) :
    (firstKeys key l).Nodup := by
  have aux : ∀ (n : Nat) (l : List γ), l.length ≤ n → (firstKeys key l).Nodup := by
    intro n
    induction n with
    | zero =>
      intro l hl; cases l with
      | nil => simp [firstKeys]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro l hl; cases l with
      | nil => simp [firstKeys]
      | cons a as =>
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hl
        rw [firstKeys, List.nodup_cons]
        refine ⟨?_, ih _ (Nat.le_trans (List.length_filter_le _ _) hl)⟩
        intro hm
        obtain ⟨y, hy, hky⟩ := (mem_firstKeys_iff key _ _).mp hm
        have := (List.mem_filter.mp hy).2
        simp [hky] at this
  exact aux l.length l (Nat.le_refl _)

private theorem colInKeys_eval_eq {db : Tables α} {S : Stack α} {i : Nat}
    {lv₁ lv₂ : Level α} {l p : Nat} {c : String} :
    ∀ ks : List Expr,
      colInKeys l p c ks = true →
      evalKeys db (S ++ [lv₁]) (exprsMapCols none (swapCol S.length i) 0 ks) =
        evalKeys db (S ++ [lv₂]) ks →
      evalExpr db (S ++ [lv₁]) [] (swapCol S.length i l p c) =
        evalExpr db (S ++ [lv₂]) [] (.col l p c)
  | [], h, _ => by simp [colInKeys] at h
  | e :: rest, h, heq => by
    simp only [exprsMapCols, evalKeys, List.cons.injEq] at heq
    cases e with
    | col l' p' c' =>
      simp only [colInKeys, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | hrest
      · exact heq.1
      · exact colInKeys_eval_eq rest hrest heq.2
    | _ =>
      simp only [colInKeys] at h
      exact colInKeys_eval_eq rest h heq.2

mutual
private theorem evalExpr_permSafeGrouped (db : Tables α) {S : Stack α} {i : Nat}
    {ks : List Expr} (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)}
    (hkeys : evalKeys db (S ++ [lv₁]) (exprsMapCols none (swapCol S.length i) 0 ks) =
      evalKeys db (S ++ [lv₂]) ks)
    (hperm : g₁.Perm (g₂.map (swapAt i)))
    (hrel : ∀ lv ∈ g₂, SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv])) :
    ∀ e : Expr, e.permSafeGrouped ks = true →
      evalExpr db (S ++ [lv₁]) g₁ (e.mapCols none (swapCol S.length i) 0) =
      evalExpr db (S ++ [lv₂]) g₂ e
  | .col l p c, h => by
    have he := colInKeys_eval_eq (db := db) (S := S) (i := i) ks h hkeys
    simpa [Expr.mapCols, swapCol, evalExpr] using he
  | .lit _, _ => rfl
  | .countStar, _ => by
    simp only [Expr.mapCols, evalExpr, hperm.length_eq, List.length_map]
  | .agg fn a, h => by
    cases fn with
    | count =>
      simp only [Expr.permSafeGrouped, Bool.and_eq_true] at h
      simp only [Expr.mapCols, evalExpr, List.dropLast_concat]
      have hcells : (g₁.map fun r => evalExpr db (S ++ [r]) [] (a.mapCols none (swapCol S.length i) 0)).Perm
          (g₂.map fun r => evalExpr db (S ++ [r]) [] a) := by
        refine (hperm.map _).trans ?_
        rw [List.map_map]
        have heq : List.map ((fun r => evalExpr db (S ++ [r]) [] (a.mapCols none (swapCol S.length i) 0)) ∘ swapAt i) g₂ =
            List.map (fun r => evalExpr db (S ++ [r]) [] a) g₂ :=
          List.map_congr_left (fun r hr => by
            simp only [Function.comp_apply]
            exact evalExpr_mapCols (swapRel_spec db S.length i) (hrel r hr) .nil a h.2)
        rw [heq]
      simp only [aggCells, (perm_filterMap_rows id hcells).length_eq]
    | countDistinct =>
      simp only [Expr.permSafeGrouped, Bool.and_eq_true] at h
      simp only [Expr.mapCols, evalExpr, List.dropLast_concat]
      have hcells : (g₁.map fun r => evalExpr db (S ++ [r]) [] (a.mapCols none (swapCol S.length i) 0)).Perm
          (g₂.map fun r => evalExpr db (S ++ [r]) [] a) := by
        refine (hperm.map _).trans ?_
        rw [List.map_map]
        have heq : List.map ((fun r => evalExpr db (S ++ [r]) [] (a.mapCols none (swapCol S.length i) 0)) ∘ swapAt i) g₂ =
            List.map (fun r => evalExpr db (S ++ [r]) [] a) g₂ :=
          List.map_congr_left (fun r hr => by
            simp only [Function.comp_apply]
            exact evalExpr_mapCols (swapRel_spec db S.length i) (hrel r hr) .nil a h.2)
        rw [heq]
      simp only [aggCells, (uniqueBy_id_perm (perm_filterMap_rows id hcells)).length_eq]
    | countStar | sum | avg | min | max | collect | collectDistinct | collectList =>
      simp [Expr.permSafeGrouped] at h
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [Expr.permSafeGrouped, Bool.and_eq_true] at h
    have ha := evalExpr_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel a h.1
    have hb := evalExpr_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel b h.2
    simp [Expr.mapCols, evalExpr, ha, hb]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [Expr.permSafeGrouped] at h
    have ha := evalExpr_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel a h
    simp [Expr.mapCols, evalExpr, ha]
  | .caseWhen arms d, h => by
    simp only [Expr.permSafeGrouped, Bool.and_eq_true] at h
    have ha := evalArms_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel arms h.1
    have hd := evalExpr_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel d h.2
    simp [Expr.mapCols, evalExpr, ha, hd]
  | .fn _ args, h | .array args, h => by
    simp only [Expr.permSafeGrouped] at h
    have ha := evalValues_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel args h
    simp [Expr.mapCols, evalExpr, ha]
  | .exists _, h | .sub _, h => by simp [Expr.permSafeGrouped] at h

private theorem evalArms_permSafeGrouped (db : Tables α) {S : Stack α} {i : Nat}
    {ks : List Expr} (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)}
    (hkeys : evalKeys db (S ++ [lv₁]) (exprsMapCols none (swapCol S.length i) 0 ks) =
      evalKeys db (S ++ [lv₂]) ks)
    (hperm : g₁.Perm (g₂.map (swapAt i)))
    (hrel : ∀ lv ∈ g₂, SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv])) :
    ∀ arms : List (Expr × Expr), armsPermSafeGrouped ks arms = true →
      evalArms db (S ++ [lv₁]) g₁ (armsMapCols none (swapCol S.length i) 0 arms) =
      evalArms db (S ++ [lv₂]) g₂ arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [armsPermSafeGrouped, Bool.and_eq_true] at h
    have hc := evalExpr_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel c h.1.1
    have hv := evalExpr_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel v h.1.2
    have hr := evalArms_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel rest h.2
    simp [armsMapCols, evalArms, hc, hv, hr]

private theorem evalValues_permSafeGrouped (db : Tables α) {S : Stack α} {i : Nat}
    {ks : List Expr} (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)}
    (hkeys : evalKeys db (S ++ [lv₁]) (exprsMapCols none (swapCol S.length i) 0 ks) =
      evalKeys db (S ++ [lv₂]) ks)
    (hperm : g₁.Perm (g₂.map (swapAt i)))
    (hrel : ∀ lv ∈ g₂, SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv])) :
    ∀ xs : List Expr, exprsPermSafeGrouped ks xs = true →
      evalValues db (S ++ [lv₁]) g₁ (exprsMapCols none (swapCol S.length i) 0 xs) =
      evalValues db (S ++ [lv₂]) g₂ xs
  | [], _ => rfl
  | x :: rest, h => by
    simp only [exprsPermSafeGrouped, Bool.and_eq_true] at h
    have hx := evalExpr_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel x h.1
    have hr := evalValues_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel rest h.2
    simp [exprsMapCols, evalValues, hx, hr]
end

private theorem evalItems_permSafeGrouped (db : Tables α) {S : Stack α} {i : Nat}
    {ks : List Expr} (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)}
    (hkeys : evalKeys db (S ++ [lv₁]) (exprsMapCols none (swapCol S.length i) 0 ks) =
      evalKeys db (S ++ [lv₂]) ks)
    (hperm : g₁.Perm (g₂.map (swapAt i)))
    (hrel : ∀ lv ∈ g₂, SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv])) :
    ∀ items : List (Expr × String), itemsPermSafeGrouped ks items = true →
      evalItems db (S ++ [lv₁]) g₁ (itemsMapCols none (swapCol S.length i) 0 items) =
      evalItems db (S ++ [lv₂]) g₂ items
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp only [itemsPermSafeGrouped, Bool.and_eq_true] at h
    have he := evalExpr_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel e h.1
    have hr := evalItems_permSafeGrouped db lv₁ lv₂ hkeys hperm hrel rest h.2
    simp [itemsMapCols, evalItems, he, hr]

/-- **One swap**: the unsorted rows of the swapped `SELECT` (ungrouped or `GROUP BY`
with count-only aggregates) are a permutation of the original's. -/
theorem preRows_swapSelect (db : Tables α) (S : Stack α) (i : Nat) (q : Select) :
    (preRows db S (swapSelect S.length i q)).Perm (preRows db S q) := by
  unfold swapSelect
  split
  · rename_i d items froms filter ord off lim
    split
    · rename_i ts hts
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨hi, hitems⟩, hfilter⟩ := hcond
        rw [baseTables_spec hts]
        simp only [preRows, evalFroms_tableFroms, List.flatMap_singleton, List.nil_append,
          List.map_id', List.map_map]
        have hrel : ∀ lv ∈ tableProduct db ts,
            SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv]) := by
          intro lv hlv
          have hlen := length_of_mem_tableProduct db ts lv hlv
          refine ⟨by simp, by simp, fun l hl => ?_, fun lv' h1 => ?_⟩
          · by_cases hlt : l < S.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
              have : l - S.length ≠ 0 := by omega
              cases hk : l - S.length with
              | zero => omega
              | succ k => simp
          · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at h1 ⊢
            subst h1
            exact ⟨rfl, by omega⟩
        have hgrp : ∀ lv ∈ tableProduct db ts,
            Forall2 (fun l1 l2 => SwapRel S.length i 0 ((S ++ [lv]).dropLast ++ [l1])
              ((S ++ [swapAt i lv]).dropLast ++ [l2])) [lv] [swapAt i lv] := by
          intro lv hlv
          simp only [List.dropLast_concat]
          exact .cons (hrel lv hlv) .nil
        have hfilt : ∀ lv ∈ tableProduct db ts,
            holdsAll db (S ++ [swapAt i lv]) (exprsMapCols none (swapCol S.length i) 0 filter) =
              holdsAll db (S ++ [lv]) filter := by
          intro lv hlv
          rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
            evalValues_mapCols (swapRel_spec db S.length i) (hrel lv hlv) .nil filter hfilter]
        have hitem : ∀ lv ∈ tableProduct db ts,
            evalItems db (S ++ [swapAt i lv]) [swapAt i lv]
                (itemsMapCols none (swapCol S.length i) 0 items) =
              evalItems db (S ++ [lv]) [lv] items := by
          intro lv hlv
          exact evalItems_mapCols (swapRel_spec db S.length i) (hrel lv hlv) (hgrp lv hlv) items hitems
        have hrows := tableProduct_swapAt db i ts hi
        have hkept := hrows.filter (fun lv => holdsAll db (S ++ [lv])
          (exprsMapCols none (swapCol S.length i) 0 filter))
        rw [List.filter_map] at hkept
        have hout := hkept.map (fun lv => evalItems db (S ++ [lv]) [lv]
          (itemsMapCols none (swapCol S.length i) 0 items))
        rw [List.map_map] at hout
        have heq : (List.map ((fun lv => evalItems db (S ++ [lv]) [lv]
              (itemsMapCols none (swapCol S.length i) 0 items)) ∘ swapAt i)
            (List.filter ((fun lv => holdsAll db (S ++ [lv])
              (exprsMapCols none (swapCol S.length i) 0 filter)) ∘ swapAt i) (tableProduct db ts))) =
            (List.filter (fun lv => holdsAll db (S ++ [lv]) filter) (tableProduct db ts)).map
              fun lv => evalItems db (S ++ [lv]) [lv] items := by
          rw [List.filter_congr (fun lv hlv => by simp only [Function.comp_apply]; exact hfilt lv hlv)]
          apply List.map_congr_left
          intro lv hlv
          exact hitem lv (List.mem_filter.mp hlv).1
        rw [heq] at hout
        cases d
        · exact hout
        · exact uniqueBy_id_perm hout
      · exact List.Perm.refl _
    · exact List.Perm.refl _
  · rename_i d items froms filter k ks ord off lim
    split
    · rename_i ts hts
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨⟨hi, hsafe⟩, _⟩, hfilter⟩, hks_all⟩ := hcond
        rw [baseTables_spec hts]
        let ks0 := k :: ks
        let ks1 := exprsMapCols none (swapCol S.length i) 0 ks0
        have hrel : ∀ lv ∈ tableProduct db ts,
            SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv]) := by
          intro lv hlv
          have hlen := length_of_mem_tableProduct db ts lv hlv
          refine ⟨by simp, by simp, fun l hl => ?_, fun lv' h1 => ?_⟩
          · by_cases hlt : l < S.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
              have : l - S.length ≠ 0 := by omega
              cases hk : l - S.length with
              | zero => omega
              | succ k' => simp
          · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at h1 ⊢
            subst h1
            exact ⟨rfl, by omega⟩
        have hfilt : ∀ lv ∈ tableProduct db ts,
            holdsAll db (S ++ [swapAt i lv]) (exprsMapCols none (swapCol S.length i) 0 filter) =
              holdsAll db (S ++ [lv]) filter := by
          intro lv hlv
          rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
            evalValues_mapCols (swapRel_spec db S.length i) (hrel lv hlv) .nil filter hfilter]
        have hkey_swap : ∀ lv ∈ tableProduct db ts,
            evalKeys db (S ++ [swapAt i lv]) ks1 = evalKeys db (S ++ [lv]) ks0 := by
          intro lv hlv
          rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
          exact evalValues_mapCols (swapRel_spec db S.length i) (hrel lv hlv) .nil ks0 hks_all
        let kept2 := (tableProduct db ts).filter fun lv => holdsAll db (S ++ [lv]) filter
        let kept1 := (tableProduct db (swapAt i ts)).filter fun lv =>
          holdsAll db (S ++ [lv]) (exprsMapCols none (swapCol S.length i) 0 filter)
        have hkept_perm : kept1.Perm (kept2.map (swapAt i)) := by
          have hrows := tableProduct_swapAt db i ts hi
          have h1 := hrows.filter (fun lv => holdsAll db (S ++ [lv])
            (exprsMapCols none (swapCol S.length i) 0 filter))
          rw [List.filter_map] at h1
          have hfilt_eq :
              List.filter ((fun lv => holdsAll db (S ++ [lv])
                (exprsMapCols none (swapCol S.length i) 0 filter)) ∘ swapAt i) (tableProduct db ts) = kept2 :=
            List.filter_congr (fun lv hlv => by simp only [Function.comp_apply]; exact hfilt lv hlv)
          rw [hfilt_eq] at h1
          exact h1
        let key1 : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) ks1
        let key2 : Level α → List (Option α) := fun lv => evalKeys db (S ++ [lv]) ks0
        have hkeys_perm : (firstKeys key1 kept1).Perm (firstKeys key2 kept2) := by
          have hcount_nodup : ∀ {β : Type} [DecidableEq β] {l : List β} (hl : l.Nodup) (a : β),
              l.count a = if a ∈ l then 1 else 0 := by
            intro β _ l hl a
            induction l with
            | nil => simp
            | cons x xs ih =>
              rw [List.nodup_cons] at hl
              rw [List.count_cons, ih hl.2]
              by_cases hax : a = x
              · subst hax; simp [hl.1]
              · simp [hax, Ne.symm hax]
          rw [List.perm_iff_count]
          intro kv
          rw [hcount_nodup (nodup_firstKeys key1 kept1), hcount_nodup (nodup_firstKeys key2 kept2)]
          have hiff : kv ∈ firstKeys key1 kept1 ↔ kv ∈ firstKeys key2 kept2 := by
            rw [mem_firstKeys_iff, mem_firstKeys_iff]
            constructor
            · rintro ⟨lv, hlv, rfl⟩
              have hmem := hkept_perm.mem_iff.mp hlv
              obtain ⟨lv0, hlv0, rfl⟩ := List.mem_map.mp hmem
              exact ⟨lv0, hlv0, (hkey_swap lv0 (List.mem_filter.mp hlv0).1).symm⟩
            · rintro ⟨lv0, hlv0, rfl⟩
              exact ⟨swapAt i lv0, hkept_perm.mem_iff.mpr (List.mem_map_of_mem hlv0),
                hkey_swap lv0 (List.mem_filter.mp hlv0).1⟩
          simp [hiff]
        have hgroup_eq : ∀ kv ∈ firstKeys key2 kept2,
            let g1 := kept1.filter fun lv => decide (key1 lv = kv)
            let g2 := kept2.filter fun lv => decide (key2 lv = kv)
            evalItems db (S ++ [g1.headD []]) g1 (itemsMapCols none (swapCol S.length i) 0 items) =
            evalItems db (S ++ [g2.headD []]) g2 items := by
          intro kv hkv
          dsimp only
          have hgperm : (kept1.filter fun lv => decide (key1 lv = kv)).Perm
              ((kept2.filter fun lv => decide (key2 lv = kv)).map (swapAt i)) := by
            have h1 := hkept_perm.filter (fun lv => decide (key1 lv = kv))
            rw [List.filter_map] at h1
            have heq : List.filter ((fun lv => decide (key1 lv = kv)) ∘ swapAt i) kept2 =
                kept2.filter (fun lv => decide (key2 lv = kv)) :=
              List.filter_congr (fun lv hlv => by
                simp only [Function.comp_apply, key1, key2, hkey_swap lv (List.mem_filter.mp hlv).1])
            rw [heq] at h1
            exact h1
          obtain ⟨lv0, hlv0, hkv0⟩ := (mem_firstKeys_iff key2 kept2 kv).mp hkv
          have hg2_ne : (kept2.filter fun lv => decide (key2 lv = kv)) ≠ [] := by
            intro he
            have hmem : lv0 ∈ kept2.filter (fun lv => decide (key2 lv = kv)) :=
              List.mem_filter.mpr ⟨hlv0, by simp [hkv0]⟩
            rw [he] at hmem; cases hmem
          have hg1_ne : (kept1.filter fun lv => decide (key1 lv = kv)) ≠ [] := by
            intro he
            have := hgperm.length_eq
            rw [he, List.length_nil, List.length_map] at this
            exact hg2_ne (List.eq_nil_of_length_eq_zero this.symm)
          have hhead1 : key1 ((kept1.filter fun lv => decide (key1 lv = kv)).headD []) = kv := by
            cases h1 : kept1.filter (fun lv => decide (key1 lv = kv)) with
            | nil => exact absurd h1 hg1_ne
            | cons a _ =>
              have ha : a ∈ kept1.filter (fun lv => decide (key1 lv = kv)) := by rw [h1]; exact List.mem_cons_self ..
              simpa using (List.mem_filter.mp ha).2
          have hhead2 : key2 ((kept2.filter fun lv => decide (key2 lv = kv)).headD []) = kv := by
            cases h2 : kept2.filter (fun lv => decide (key2 lv = kv)) with
            | nil => exact absurd h2 hg2_ne
            | cons b _ =>
              have hb : b ∈ kept2.filter (fun lv => decide (key2 lv = kv)) := by rw [h2]; exact List.mem_cons_self ..
              simpa using (List.mem_filter.mp hb).2
          have hrel_g2 : ∀ lv ∈ kept2.filter (fun lv => decide (key2 lv = kv)),
              SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv]) :=
            fun lv hlv => hrel lv (List.mem_filter.mp (List.mem_filter.mp hlv).1).1
          exact evalItems_permSafeGrouped db _ _ (hhead1.trans hhead2.symm) hgperm hrel_g2 items hsafe
        have hout :
            ((groupBy key1 kept1).map fun g =>
              evalItems db (S ++ [g.headD []]) g (itemsMapCols none (swapCol S.length i) 0 items)).Perm
            ((groupBy key2 kept2).map fun g => evalItems db (S ++ [g.headD []]) g items) := by
          rw [groupBy_eq_firstKeys_map key1 kept1, groupBy_eq_firstKeys_map key2 kept2,
            List.map_map, List.map_map]
          have hpm := hkeys_perm.map (fun kv =>
            let g1 := kept1.filter fun lv => decide (key1 lv = kv)
            evalItems db (S ++ [g1.headD []]) g1 (itemsMapCols none (swapCol S.length i) 0 items))
          refine hpm.trans ?_
          rw [List.map_congr_left (fun kv hkv => hgroup_eq kv hkv)]
          exact .refl _
        simp only [preRows, evalFroms_tableFroms, List.flatMap_singleton, List.nil_append,
          List.map_id', List.map_map]
        have hout' :
            (List.map (fun g => evalItems db (S ++ [g.headD []]) g (itemsMapCols none (swapCol S.length i) 0 items))
              (groupBy key1 kept1)).Perm
            (List.map (fun g => evalItems db (S ++ [g.headD []]) g items) (groupBy key2 kept2)) := hout
        cases d
        · simpa only [kept1, kept2, key1, key2, ks1, ks0, Function.comp_def, exprsMapCols,
            List.map_map, Bool.false_eq_true, ↓reduceIte] using hout'
        · simpa only [kept1, kept2, key1, key2, ks1, ks0, Function.comp_def, exprsMapCols,
            List.map_map, ↓reduceIte] using uniqueBy_id_perm hout'
      · exact List.Perm.refl _
    · exact List.Perm.refl _
  · exact List.Perm.refl _

theorem preRows_swapsSelect (db : Tables α) (S : Stack α) :
    ∀ (is : List Nat) (q : Select), (preRows db S (swapsSelect S.length is q)).Perm (preRows db S q)
  | [], _ => List.Perm.refl _
  | i :: is, q => (preRows_swapsSelect db S is (swapSelect S.length i q)).trans
      (preRows_swapSelect db S i q)

theorem finishRows_swapSelect (i lvl : Nat) (q : Select) (rows : List (OutRow α)) :
    finishRows (swapSelect lvl i q) rows = finishRows q rows := by
  unfold swapSelect
  split
  · split
    · split <;> rfl
    · rfl
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem finishRows_swapsSelect (lvl : Nat) :
    ∀ (is : List Nat) (q : Select) (rows : List (OutRow α)),
      finishRows (swapsSelect lvl is q) rows = finishRows q rows
  | [], _, _ => rfl
  | i :: is, q, rows => by
    rw [swapsSelect, finishRows_swapsSelect lvl is, finishRows_swapSelect]

theorem length_insertBy {β : Type} (lt : β → β → Bool) (x : β) :
    ∀ l : List β, (insertBy lt x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by simp only [insertBy]; split <;> simp [length_insertBy lt x ys]

theorem length_sortBy {β : Type} (lt : β → β → Bool) (l : List β) : (sortBy lt l).length = l.length := by
  suffices ∀ acc, (l.foldl (fun acc x => insertBy lt x acc) acc).length = acc.length + l.length by
    simpa [sortBy] using this []
  induction l with
  | nil => simp
  | cons x xs ih => intro acc; rw [List.foldl_cons, ih, length_insertBy]; simp; omega

theorem isEmpty_window {β : Type} (off : Nat) (lim : Option Nat) (l : List β) :
    (window off lim l).isEmpty = (decide (l.length ≤ off) || lim == some 0) := by
  cases lim with
  | none =>
    apply Bool.eq_iff_iff.mpr
    simp [window, List.isEmpty_iff, List.drop_eq_nil_iff]
  | some n =>
    cases n with
    | zero => simp [window]
    | succ n =>
      apply Bool.eq_iff_iff.mpr
      simp [window, List.isEmpty_iff, List.drop_eq_nil_iff]

theorem swapsSelect_unionAll (lvl : Nat) (names : List String) (a b : Select) :
    ∀ is : List Nat, swapsSelect lvl is (.unionAll names a b) = .unionAll names a b
  | [] => rfl
  | _ :: is => swapsSelect_unionAll lvl names a b is

theorem swapsSelect_emptyGrouped (lvl : Nat) (d : Bool) (items : List (Expr × String)) (froms : List From)
    (filter : List Expr) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat) :
    ∀ is : List Nat, swapsSelect lvl is (.mk d items froms filter (some []) ord off lim) =
      .mk d items froms filter (some []) ord off lim
  | [] => rfl
  | _ :: is => swapsSelect_emptyGrouped lvl d items froms filter ord off lim is

/-- **Join order inside `EXISTS`**: a reordered subquery has a row exactly when
the original does. -/
theorem evalSelect_isEmpty_swapsSelect (db : Tables α) (S : Stack α) (is : List Nat) (q : Select) :
    (evalSelect db S (swapsSelect S.length is q)).isEmpty = (evalSelect db S q).isEmpty := by
  rw [← finishRows_preRows db S (swapsSelect S.length is q), ← finishRows_preRows db S q,
    finishRows_swapsSelect]
  have hp := preRows_swapsSelect db S is q
  cases q with
  | unionAll names a b => rw [swapsSelect_unionAll]
  | mk d items froms filter grp ord off lim =>
    simp only [finishRows, isEmpty_window, orderRows, length_sortBy, hp.length_eq]

end Rows

/-! ## Exact join reordering under order-independent global `COUNT` aggregates -/

mutual
/-- True when an aggregate-level expression depends on its group only as a multiset:
constants, `COUNT(*)`, `COUNT(e)`, `COUNT(DISTINCT e)` over flat `e`, and scalar
combinations of them (with no bare columns or order-sensitive aggregates). -/
def Expr.permSafeAgg : Expr → Bool
  | .lit _ | .countStar => true
  | .agg .count a | .agg .countDistinct a => a.noAgg && a.allCols none allTrue 0
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    a.permSafeAgg && b.permSafeAgg
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => a.permSafeAgg
  | .caseWhen arms d => armsPermSafeAgg arms && d.permSafeAgg
  | .fn _ args | .array args => exprsPermSafeAgg args
  | _ => false

def armsPermSafeAgg : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.permSafeAgg && v.permSafeAgg && armsPermSafeAgg rest

def exprsPermSafeAgg : List Expr → Bool
  | [] => true
  | e :: rest => e.permSafeAgg && exprsPermSafeAgg rest
end

def itemsPermSafeAgg : List (Expr × String) → Bool
  | [] => true
  | (e, _) :: rest => e.permSafeAgg && itemsPermSafeAgg rest

/-- Swap tables `i` and `i + 1` of an ungrouped global `COUNT` `SELECT` over base tables. -/
def swapCountSelect (lvl i : Nat) : Select → Select
  | q@(.mk d items froms filter (some []) ord off lim) =>
    match baseTables froms with
    | some ts =>
      if i + 1 < ts.length && itemsPermSafeAgg items && itemsAllCols none allTrue 0 items &&
          exprsAllCols none allTrue 0 filter then
        .mk d (itemsMapCols none (swapCol lvl i) 0 items) (tableFroms (swapAt i ts))
          (exprsMapCols none (swapCol lvl i) 0 filter) (some []) ord off lim
      else q
    | none => q
  | q => q

def swapsCountSelect (lvl : Nat) : List Nat → Select → Select
  | [], q => q
  | i :: is, q => swapsCountSelect lvl is (swapCountSelect lvl i q)

theorem swapCountSelect_outputNames (lvl i : Nat) (q : Select) :
    (swapCountSelect lvl i q).outputNames = q.outputNames := by
  unfold swapCountSelect
  split
  · split
    · split
      · simp [Select.outputNames, itemsMapCols_names]
      · rfl
    · rfl
  · rfl

theorem swapsCountSelect_outputNames (lvl : Nat) :
    ∀ (is : List Nat) (q : Select), (swapsCountSelect lvl is q).outputNames = q.outputNames
  | [], _ => rfl
  | i :: is, q => by rw [swapsCountSelect, swapsCountSelect_outputNames lvl is, swapCountSelect_outputNames]

section CountRows
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem perm_filterMap {β γ : Type} (f : β → Option γ) {l₁ l₂ : List β}
    (h : l₁.Perm l₂) : (l₁.filterMap f).Perm (l₂.filterMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
    simp only [List.filterMap_cons]
    cases f x with
    | none => exact ih
    | some y => exact ih.cons y
  | swap x y l =>
    simp only [List.filterMap_cons]
    cases f x <;> cases f y
    · exact .refl _
    · exact .refl _
    · exact .refl _
    · exact .swap _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem filterMap_map_eq {β γ δ : Type} (f : γ → Option δ) (g : β → γ) :
    ∀ l : List β, (l.map g).filterMap f = l.filterMap (fun x => f (g x))
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filterMap_cons]
    cases f (g x) <;> simp [filterMap_map_eq f g xs]

private theorem filterMap_congr' {β γ : Type} {f g : β → Option γ} :
    ∀ {l : List β}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filterMap_cons, h x (List.mem_cons_self ..)]
    cases g x <;> simp [filterMap_congr' (fun y hy => h y (List.mem_cons_of_mem _ hy))]

mutual
private theorem evalExpr_permSafeAgg (db : Tables α) {S : Stack α} {i : Nat}
    (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)}
    (hperm : g₁.Perm (g₂.map (swapAt i)))
    (hrel : ∀ lv ∈ g₂, SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv])) :
    ∀ e : Expr, e.permSafeAgg = true →
      evalExpr db (S ++ [lv₁]) g₁ (e.mapCols none (swapCol S.length i) 0) =
      evalExpr db (S ++ [lv₂]) g₂ e
  | .lit _, _ => rfl
  | .countStar, _ => by
    simp only [Expr.mapCols, evalExpr, hperm.length_eq, List.length_map]
  | .agg fn a, h => by
    cases fn with
    | count =>
      simp only [Expr.permSafeAgg, Bool.and_eq_true] at h
      simp only [Expr.mapCols, evalExpr, List.dropLast_concat]
      have hcells : (g₁.map fun r => evalExpr db (S ++ [r]) [] (a.mapCols none (swapCol S.length i) 0)).Perm
          (g₂.map fun r => evalExpr db (S ++ [r]) [] a) := by
        refine (hperm.map _).trans ?_
        rw [List.map_map]
        have heq : List.map ((fun r => evalExpr db (S ++ [r]) [] (a.mapCols none (swapCol S.length i) 0)) ∘ swapAt i) g₂ =
            List.map (fun r => evalExpr db (S ++ [r]) [] a) g₂ :=
          List.map_congr_left (fun r hr => by
            simp only [Function.comp_apply]
            exact evalExpr_mapCols (swapRel_spec db S.length i) (hrel r hr) .nil a h.2)
        rw [heq]
      simp only [aggCells, (perm_filterMap id hcells).length_eq]
    | countDistinct =>
      simp only [Expr.permSafeAgg, Bool.and_eq_true] at h
      simp only [Expr.mapCols, evalExpr, List.dropLast_concat]
      have hcells : (g₁.map fun r => evalExpr db (S ++ [r]) [] (a.mapCols none (swapCol S.length i) 0)).Perm
          (g₂.map fun r => evalExpr db (S ++ [r]) [] a) := by
        refine (hperm.map _).trans ?_
        rw [List.map_map]
        have heq : List.map ((fun r => evalExpr db (S ++ [r]) [] (a.mapCols none (swapCol S.length i) 0)) ∘ swapAt i) g₂ =
            List.map (fun r => evalExpr db (S ++ [r]) [] a) g₂ :=
          List.map_congr_left (fun r hr => by
            simp only [Function.comp_apply]
            exact evalExpr_mapCols (swapRel_spec db S.length i) (hrel r hr) .nil a h.2)
        rw [heq]
      simp only [aggCells, (uniqueBy_id_perm (perm_filterMap id hcells)).length_eq]
    | countStar | sum | avg | min | max | collect | collectDistinct | collectList =>
      simp [Expr.permSafeAgg] at h
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [Expr.permSafeAgg, Bool.and_eq_true] at h
    have ha := evalExpr_permSafeAgg db lv₁ lv₂ hperm hrel a h.1
    have hb := evalExpr_permSafeAgg db lv₁ lv₂ hperm hrel b h.2
    simp [Expr.mapCols, evalExpr, ha, hb]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [Expr.permSafeAgg] at h
    have ha := evalExpr_permSafeAgg db lv₁ lv₂ hperm hrel a h
    simp [Expr.mapCols, evalExpr, ha]
  | .caseWhen arms d, h => by
    simp only [Expr.permSafeAgg, Bool.and_eq_true] at h
    have ha := evalArms_permSafeAgg db lv₁ lv₂ hperm hrel arms h.1
    have hd := evalExpr_permSafeAgg db lv₁ lv₂ hperm hrel d h.2
    simp [Expr.mapCols, evalExpr, ha, hd]
  | .fn _ args, h | .array args, h => by
    simp only [Expr.permSafeAgg] at h
    have ha := evalValues_permSafeAgg db lv₁ lv₂ hperm hrel args h
    simp [Expr.mapCols, evalExpr, ha]
  | .col _ _ _, h | .exists _, h | .sub _, h => by simp [Expr.permSafeAgg] at h

private theorem evalArms_permSafeAgg (db : Tables α) {S : Stack α} {i : Nat}
    (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)}
    (hperm : g₁.Perm (g₂.map (swapAt i)))
    (hrel : ∀ lv ∈ g₂, SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv])) :
    ∀ arms : List (Expr × Expr), armsPermSafeAgg arms = true →
      evalArms db (S ++ [lv₁]) g₁ (armsMapCols none (swapCol S.length i) 0 arms) =
      evalArms db (S ++ [lv₂]) g₂ arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [armsPermSafeAgg, Bool.and_eq_true] at h
    have hc := evalExpr_permSafeAgg db lv₁ lv₂ hperm hrel c h.1.1
    have hv := evalExpr_permSafeAgg db lv₁ lv₂ hperm hrel v h.1.2
    have hr := evalArms_permSafeAgg db lv₁ lv₂ hperm hrel rest h.2
    simp [armsMapCols, evalArms, hc, hv, hr]

private theorem evalValues_permSafeAgg (db : Tables α) {S : Stack α} {i : Nat}
    (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)}
    (hperm : g₁.Perm (g₂.map (swapAt i)))
    (hrel : ∀ lv ∈ g₂, SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv])) :
    ∀ xs : List Expr, exprsPermSafeAgg xs = true →
      evalValues db (S ++ [lv₁]) g₁ (exprsMapCols none (swapCol S.length i) 0 xs) =
      evalValues db (S ++ [lv₂]) g₂ xs
  | [], _ => rfl
  | x :: rest, h => by
    simp only [exprsPermSafeAgg, Bool.and_eq_true] at h
    have hx := evalExpr_permSafeAgg db lv₁ lv₂ hperm hrel x h.1
    have hr := evalValues_permSafeAgg db lv₁ lv₂ hperm hrel rest h.2
    simp [exprsMapCols, evalValues, hx, hr]
end

private theorem evalItems_permSafeAgg (db : Tables α) {S : Stack α} {i : Nat}
    (lv₁ lv₂ : Level α) {g₁ g₂ : List (Level α)}
    (hperm : g₁.Perm (g₂.map (swapAt i)))
    (hrel : ∀ lv ∈ g₂, SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv])) :
    ∀ items : List (Expr × String), itemsPermSafeAgg items = true →
      evalItems db (S ++ [lv₁]) g₁ (itemsMapCols none (swapCol S.length i) 0 items) =
      evalItems db (S ++ [lv₂]) g₂ items
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp only [itemsPermSafeAgg, Bool.and_eq_true] at h
    have he := evalExpr_permSafeAgg db lv₁ lv₂ hperm hrel e h.1
    have hr := evalItems_permSafeAgg db lv₁ lv₂ hperm hrel rest h.2
    simp [itemsMapCols, evalItems, he, hr]

/-- **Exact join reordering under global `COUNT` aggregates**: swapping base tables
under `GROUP BY ()` with order-independent count projections preserves `evalSelect` identically. -/
theorem evalSelect_swapCountSelect (db : Tables α) (S : Stack α) (i : Nat) (q : Select) :
    evalSelect db S (swapCountSelect S.length i q) = evalSelect db S q := by
  unfold swapCountSelect
  split
  · rename_i d items froms filter ord off lim
    split
    · rename_i ts hts
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hi, hsafe⟩, _⟩, hfilter⟩ := hcond
        rw [baseTables_spec hts]
        have hrel : ∀ lv ∈ tableProduct db ts,
            SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv]) := by
          intro lv hlv
          have hlen := length_of_mem_tableProduct db ts lv hlv
          refine ⟨by simp, by simp, fun l hl => ?_, fun lv' h1 => ?_⟩
          · by_cases hlt : l < S.length
            · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
            · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
              have : l - S.length ≠ 0 := by omega
              cases hk : l - S.length with
              | zero => omega
              | succ k => simp
          · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq] at h1 ⊢
            subst h1
            exact ⟨rfl, by omega⟩
        have hfilt : ∀ lv ∈ tableProduct db ts,
            holdsAll db (S ++ [swapAt i lv]) (exprsMapCols none (swapCol S.length i) 0 filter) =
              holdsAll db (S ++ [lv]) filter := by
          intro lv hlv
          rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
            evalValues_mapCols (swapRel_spec db S.length i) (hrel lv hlv) .nil filter hfilter]
        have hrows := tableProduct_swapAt db i ts hi
        have hkept := hrows.filter (fun lv => holdsAll db (S ++ [lv])
          (exprsMapCols none (swapCol S.length i) 0 filter))
        rw [List.filter_map] at hkept
        have hfilt_eq :
            List.filter ((fun lv => holdsAll db (S ++ [lv])
              (exprsMapCols none (swapCol S.length i) 0 filter)) ∘ swapAt i) (tableProduct db ts) =
            List.filter (fun lv => holdsAll db (S ++ [lv]) filter) (tableProduct db ts) :=
          List.filter_congr (fun lv hlv => by simp only [Function.comp_apply]; exact hfilt lv hlv)
        rw [hfilt_eq] at hkept
        unfold evalSelect
        simp only [evalFroms_tableFroms, List.flatMap_singleton, List.nil_append, List.map_id',
          List.map_cons, List.map_nil]
        have hrel_kept : ∀ lv ∈ (tableProduct db ts).filter (fun lv => holdsAll db (S ++ [lv]) filter),
            SwapRel S.length i 0 (S ++ [lv]) (S ++ [swapAt i lv]) :=
          fun lv hlv => hrel lv (List.mem_filter.mp hlv).1
        rw [evalItems_permSafeAgg db _ _ hkept hrel_kept items hsafe]
      · rfl
    · rfl
  · rfl

theorem evalSelect_swapsCountSelect (db : Tables α) (S : Stack α) :
    ∀ (is : List Nat) (q : Select),
      evalSelect db S (swapsCountSelect S.length is q) = evalSelect db S q
  | [], _ => rfl
  | i :: is, q => by
    rw [swapsCountSelect, evalSelect_swapsCountSelect db S is, evalSelect_swapCountSelect]

end CountRows

/-! ## Where reordering applies -/

/-- What a join order choice sees: a `SELECT` at level `lvl` over base tables
`tables` with `WHERE` conjuncts `filter`. It returns the table positions in the
order to join them; anything that is not a permutation leaves the order alone. -/
structure JoinSite where
  lvl : Nat
  tables : List String
  filter : List Expr

abbrev JoinChooser := JoinSite → List Nat

/-- Adjacent swaps that turn positions `0 … n-1` into `target`. -/
def swapsFor (target : List Nat) : List Nat :=
  let rec go (cur : List Nat) (k : Nat) : List Nat → List Nat
    | [] => []
    | t :: ts =>
      match cur.idxOf? t with
      | some j =>
        if j < k then go cur (k + 1) ts else
        let moves := (List.range (j - k)).map fun s => j - 1 - s
        let cur' := moves.foldl (fun c i => swapAt i c) cur
        moves ++ go cur' (k + 1) ts
      | none => go cur (k + 1) ts
  go (List.range target.length) 0 target

/-- The swaps a chooser asks for at this `SELECT` (ungrouped or `GROUP BY` with
count-only aggregates). -/
def joinSwaps (choose : JoinChooser) (lvl : Nat) : Select → List Nat
  | .mk _ _ froms filter none _ _ _ =>
    match baseTables froms with
    | some ts =>
      let target := choose ⟨lvl, ts, filter⟩
      if target.length == ts.length && (List.range ts.length).all target.contains then
        swapsFor target else []
    | none => []
  | .mk _ items froms filter (some (k :: ks)) _ _ _ =>
    if itemsPermSafeGrouped (k :: ks) items then
      match baseTables froms with
      | some ts =>
        let target := choose ⟨lvl, ts, filter⟩
        if target.length == ts.length && (List.range ts.length).all target.contains then
          swapsFor target else []
      | none => []
    else []
  | _ => []

def joinOrderSelect (choose : JoinChooser) (lvl : Nat) (q : Select) : Select :=
  swapsSelect lvl (joinSwaps choose lvl q) q

/-- Reorder the joins of `EXISTS` subqueries in a predicate at level `lvl`. -/
def joinOrderExpr (choose : JoinChooser) (lvl : Nat) : Expr → Expr
  | .exists q => .exists (joinOrderSelect choose lvl q)
  | .and a b => .and (joinOrderExpr choose lvl a) (joinOrderExpr choose lvl b)
  | .or a b => .or (joinOrderExpr choose lvl a) (joinOrderExpr choose lvl b)
  | .not a => .not (joinOrderExpr choose lvl a)
  | e => e

def joinOrderWhere (choose : JoinChooser) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter.map (joinOrderExpr choose (lvl + 1))) grp ord off lim
  | q => q

/-- The swaps a chooser asks for on a global `COUNT` `SELECT`. -/
def joinCountSwaps (choose : JoinChooser) (lvl : Nat) : Select → List Nat
  | .mk _ items froms filter (some []) _ _ _ =>
    if itemsPermSafeAgg items then
      match baseTables froms with
      | some ts =>
        let target := choose ⟨lvl, ts, filter⟩
        if target.length == ts.length && (List.range ts.length).all target.contains then
          swapsFor target else []
      | none => []
    else []
  | _ => []

def joinOrderCountSelect (choose : JoinChooser) (lvl : Nat) (q : Select) : Select :=
  swapsCountSelect lvl (joinCountSwaps choose lvl q) q

/-- **Join order under global `COUNT` aggregates**, everywhere in a query. -/
def joinOrderCount (choose : JoinChooser) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (joinOrderCountSelect choose) 0

/-- **Join order inside `EXISTS`**, everywhere in a query. -/
def joinOrderExists (choose : JoinChooser) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (joinOrderWhere choose) 0

/-- Join order of the outermost `SELECT`, or of an unsorted derived subquery
(ungrouped or `GROUP BY` with count-only aggregates) wrapped directly in an outer
projection (as in mapped whole-node returns and `graphAggregate` returns). -/
def joinOrderTop (choose : JoinChooser) : Query → Query
  | q@(.mk d items [.item (.derived inner)] filter none ord off lim) =>
    match inner with
    | .mk _ _ _ _ _ [] 0 none =>
      .mk d items [.item (.derived (joinOrderSelect choose 0 inner))] filter none ord off lim
    | _ => q
  | q => joinOrderSelect choose 0 q

theorem swapSelect_outputNames (lvl i : Nat) (q : Select) :
    (swapSelect lvl i q).outputNames = q.outputNames := by
  unfold swapSelect
  split
  · split
    · split
      · simp [Select.outputNames, itemsMapCols_names]
      · rfl
    · rfl
  · split
    · split
      · simp [Select.outputNames, itemsMapCols_names]
      · rfl
    · rfl
  · rfl

theorem swapsSelect_outputNames (lvl : Nat) :
    ∀ (is : List Nat) (q : Select), (swapsSelect lvl is q).outputNames = q.outputNames
  | [], _ => rfl
  | i :: is, q => by rw [swapsSelect, swapsSelect_outputNames lvl is, swapSelect_outputNames]

theorem joinOrderCount_outputNames (choose : JoinChooser) (q : Query) :
    (joinOrderCount choose q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl q => swapsCountSelect_outputNames lvl _ q) 0 q

theorem joinOrderExists_outputNames (choose : JoinChooser) (q : Query) :
    (joinOrderExists choose q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ q => by cases q <;> rfl) 0 q

theorem joinOrderTop_outputNames (choose : JoinChooser) (q : Query) :
    (joinOrderTop choose q).outputNames = q.outputNames := by
  unfold joinOrderTop
  split
  · split <;> rfl
  · exact swapsSelect_outputNames 0 _ _

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

theorem evalExpr_joinOrderExpr (db : Tables α) (choose : JoinChooser) (S : Stack α) :
    ∀ e : Expr, evalExpr db S [] (joinOrderExpr choose S.length e) = evalExpr db S [] e
  | .exists q => by
    simp only [joinOrderExpr, evalExpr, joinOrderSelect, evalSelect_isEmpty_swapsSelect]
  | .and a b => by
    simp only [joinOrderExpr, evalExpr, evalExpr_joinOrderExpr db choose S a,
      evalExpr_joinOrderExpr db choose S b]
  | .or a b => by
    simp only [joinOrderExpr, evalExpr, evalExpr_joinOrderExpr db choose S a,
      evalExpr_joinOrderExpr db choose S b]
  | .not a => by simp only [joinOrderExpr, evalExpr, evalExpr_joinOrderExpr db choose S a]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .isNull _ | .isNotNull _
  | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _ | .fn _ _ | .countStar
  | .agg _ _ | .sub _ | .array _ => rfl

private theorem holdsAll_joinOrder (db : Tables α) (choose : JoinChooser) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (fs.map (joinOrderExpr choose S.length)) = holdsAll db S fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll, evalExpr_joinOrderExpr, holdsAll_joinOrder db choose S rest]

theorem evalSelect_joinOrderWhere (db : Tables α) (choose : JoinChooser) (S : Stack α) :
    ∀ q : Select, evalSelect db S (joinOrderWhere choose S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [joinOrderWhere]
    unfold evalSelect
    have hfilt : (evalFroms db S froms [[]]).filter
          (fun lv => holdsAll db (S ++ [lv]) (filter.map (joinOrderExpr choose (S.length + 1)))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv _
      have hlen : S.length + 1 = (S ++ [lv]).length := by simp
      rw [hlen]
      exact holdsAll_joinOrder db choose (S ++ [lv]) filter
    rw [hfilt]
  | .unionAll _ _ _ => rfl

/-- **`joinOrderCount_sound`**: reordering joins under global `COUNT` aggregates
preserves `evalQuery` identically, for every chooser. -/
theorem joinOrderCount_sound (db : Tables α) (choose : JoinChooser) (q : Query) :
    evalQuery db (joinOrderCount choose q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => evalSelect_swapsCountSelect db S _ q) [] q

/-- **`joinOrderExists_sound`**: reordering joins inside `EXISTS` subqueries
preserves `evalQuery` exactly, for every chooser. -/
theorem joinOrderExists_sound (db : Tables α) (choose : JoinChooser) (q : Query) :
    evalQuery db (joinOrderExists choose q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => evalSelect_joinOrderWhere db choose S q) [] q

private theorem preRows_derived_perm (db : Tables α)
    (d : Bool) (items : List (Expr × String)) (filter : List Expr)
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat)
    {inner₁ inner₂ : Select}
    (hp : (evalSelect db [] inner₁).Perm (evalSelect db [] inner₂)) :
    (preRows db [] (.mk d items [.item (.derived inner₁)] filter none ord off lim)).Perm
      (preRows db [] (.mk d items [.item (.derived inner₂)] filter none ord off lim)) := by
  simp only [preRows, evalFroms, evalItem, List.flatMap_singleton, List.nil_append, List.map_map]
  have hf : (evalSelect db [] inner₁).map (fun r => [lookupCell r]) |>.Perm
      ((evalSelect db [] inner₂).map (fun r => [lookupCell r])) := hp.map _
  have hkept := hf.filter (fun lv => holdsAll db [lv] filter)
  have hout := hkept.map (fun lv => evalItems db [lv] [lv] items)
  cases d
  · exact hout
  · exact uniqueBy_id_perm hout

/-- **`joinOrderTop_answers`**: the query with its outermost joins reordered
(directly or inside an outer derived-table projection wrapper) returns what the
original returns from a permutation of its unsorted rows, for every chooser. -/
theorem joinOrderTop_answers (db : Tables α) (choose : JoinChooser) (q : Query) :
    ∃ rows, rows.Perm (preRows db [] q) ∧ evalQuery db (joinOrderTop choose q) = finishRows q rows := by
  have hdirect : ∀ q' : Query,
      ∃ rows, rows.Perm (preRows db [] q') ∧ evalQuery db (joinOrderSelect choose 0 q') = finishRows q' rows :=
    fun q' => ⟨preRows db [] (joinOrderSelect choose 0 q'), preRows_swapsSelect db [] _ q', by
      rw [evalQuery, ← finishRows_preRows db [] (joinOrderSelect choose 0 q')]
      exact finishRows_swapsSelect 0 _ q' _⟩
  unfold joinOrderTop
  split
  · rename_i d items inner filter ord off lim
    split
    · rename_i id iitems ifroms ifilter igrp _
      let inner0 : Select := .mk id iitems ifroms ifilter igrp [] 0 none
      let inner1 : Select := joinOrderSelect choose 0 inner0
      have hinner : (evalSelect db [] inner1).Perm (evalSelect db [] inner0) := by
        rw [← finishRows_preRows db [] inner1, ← finishRows_preRows db [] inner0]
        simp only [inner1, joinOrderSelect, finishRows_swapsSelect]
        simp only [inner0, finishRows, window, List.drop_zero, orderRows_nil]
        exact preRows_swapsSelect db [] (joinSwaps choose 0 inner0) inner0
      refine ⟨preRows db [] (.mk d items [.item (.derived inner1)] filter none ord off lim),
        preRows_derived_perm db d items filter ord off lim hinner, ?_⟩
      exact (finishRows_preRows db []
        (.mk d items [.item (.derived inner1)] filter none ord off lim)).symm
    · exact ⟨_, .refl _, (finishRows_preRows db [] _).symm⟩
  · exact hdirect _

end Soundness

end CypherLean.Sql
