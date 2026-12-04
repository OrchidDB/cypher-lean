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
  | .item (.reach ..) :: _, _, h | .leftJoin _ _ :: _, _, h => by simp [baseTables] at h

/-- Swap tables `i` and `i + 1` of an ungrouped `SELECT` over base tables at
level `lvl`. Anything else is left alone. -/
def swapSelect (lvl i : Nat) : Select → Select
  | q@(.mk d items froms filter none ord off lim) =>
    match baseTables froms with
    | some ts =>
      if i + 1 < ts.length && itemsAllCols none allTrue 0 items && exprsAllCols none allTrue 0 filter then
        .mk d (itemsMapCols none (swapCol lvl i) 0 items) (tableFroms (swapAt i ts))
          (exprsMapCols none (swapCol lvl i) 0 filter) none ord off lim
      else q
    | none => q
  | q => q

def swapsSelect (lvl : Nat) : List Nat → Select → Select
  | [], q => q
  | i :: is, q => swapsSelect lvl is (swapSelect lvl i q)

/-! ## Rows before ordering -/

section Rows
variable {α : Type} [Scalar α] [DecidableEq α]

/-- The rows of an ungrouped `SELECT` before `ORDER BY`, `OFFSET` and `LIMIT`. -/
def preRows (db : Tables α) (S : Stack α) : Select → List (OutRow α)
  | .mk d items froms filter none _ _ _ =>
    let kept := (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter
    let out := kept.map fun lv => evalItems db (S ++ [lv]) [lv] items
    if d then uniqueBy id out else out
  | q => evalSelect db S q

/-- What a `SELECT` returns from rows that stand in for its unsorted rows. -/
def finishRows : Select → List (OutRow α) → List (OutRow α)
  | .mk _ _ _ _ none ord off lim, rows => window off lim (orderRows ord rows)
  | _, rows => rows

theorem finishRows_preRows (db : Tables α) (S : Stack α) (q : Select) :
    finishRows q (preRows db S q) = evalSelect db S q := by
  cases q with
  | unionAll => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none => simp only [finishRows, preRows, evalSelect, List.map_map]; rfl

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

/-- **One swap**: the unsorted rows of the swapped `SELECT` are a permutation of
the original's. -/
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
          List.map_id']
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

theorem swapsSelect_grouped (lvl : Nat) (d : Bool) (items : List (Expr × String)) (froms : List From)
    (filter ks : List Expr) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat) :
    ∀ is : List Nat, swapsSelect lvl is (.mk d items froms filter (some ks) ord off lim) =
      .mk d items froms filter (some ks) ord off lim
  | [] => rfl
  | _ :: is => swapsSelect_grouped lvl d items froms filter ks ord off lim is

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
    cases grp with
    | some ks => rw [swapsSelect_grouped]
    | none =>
      simp only [finishRows, isEmpty_window, orderRows, length_sortBy, hp.length_eq]

end Rows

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

/-- The swaps a chooser asks for at this `SELECT`. -/
def joinSwaps (choose : JoinChooser) (lvl : Nat) : Select → List Nat
  | .mk _ _ froms filter none _ _ _ =>
    match baseTables froms with
    | some ts =>
      let target := choose ⟨lvl, ts, filter⟩
      if target.length == ts.length && (List.range ts.length).all target.contains then
        swapsFor target else []
    | none => []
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

/-- **Join order inside `EXISTS`**, everywhere in a query. -/
def joinOrderExists (choose : JoinChooser) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (joinOrderWhere choose) 0

/-- Join order of the outermost `SELECT`. -/
def joinOrderTop (choose : JoinChooser) (q : Query) : Query :=
  joinOrderSelect choose 0 q

theorem swapSelect_outputNames (lvl i : Nat) (q : Select) :
    (swapSelect lvl i q).outputNames = q.outputNames := by
  unfold swapSelect
  split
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

theorem joinOrderExists_outputNames (choose : JoinChooser) (q : Query) :
    (joinOrderExists choose q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ q => by cases q <;> rfl) 0 q

theorem joinOrderTop_outputNames (choose : JoinChooser) (q : Query) :
    (joinOrderTop choose q).outputNames = q.outputNames :=
  swapsSelect_outputNames 0 _ q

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

/-- **`joinOrderExists_sound`**: reordering joins inside `EXISTS` subqueries
preserves `evalQuery` exactly, for every chooser. -/
theorem joinOrderExists_sound (db : Tables α) (choose : JoinChooser) (q : Query) :
    evalQuery db (joinOrderExists choose q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => evalSelect_joinOrderWhere db choose S q) [] q

/-- **`joinOrderTop_answers`**: the query with its outermost joins reordered
returns what the original returns from a permutation of its unsorted rows, for
every chooser. With no reordering, `rows` are those unsorted rows themselves
(`finishRows_preRows`). -/
theorem joinOrderTop_answers (db : Tables α) (choose : JoinChooser) (q : Query) :
    ∃ rows, rows.Perm (preRows db [] q) ∧ evalQuery db (joinOrderTop choose q) = finishRows q rows := by
  refine ⟨preRows db [] (joinOrderTop choose q), preRows_swapsSelect db [] _ q, ?_⟩
  rw [evalQuery, ← finishRows_preRows db [] (joinOrderTop choose q)]
  exact finishRows_swapsSelect 0 _ q _

end Soundness

end CypherLean.Sql
