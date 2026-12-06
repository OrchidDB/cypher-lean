import CypherLean.Optimize.JoinOrder

/-!
# Outer-join / inner-table reordering (`order.outer-reorder`)

Commutes an independent base table `.item (.table tbl)` past a preceding
`.leftJoin rItems on` when `filter` has a selective predicate on `tbl` that does
not reference the nullable side of the `LEFT JOIN`.

Because `evalItem db S lv (.table tbl) = db tbl` is independent of `lv`,
commuting `× (db tbl)` with `LEFT JOIN rItems ON on` produces the exact same
multiset (`List.Perm`) of joined `Level α` rows after remapping column positions
at query level `lvl`:

- `p < ljPos` → `p`
- `ljPos ≤ p < ljPos + ljW` → `p + 1`
- `p == ljPos + ljW` → `ljPos`
- `p > ljPos + ljW` → `p`

We expose:
- `outerReorderFroms`: rewrites a `FROM` list by commuting an eligible inner table
  past a preceding `LEFT JOIN`.
- `outerReorderExists`: reorders inside `EXISTS` subqueries everywhere,
  preserving `evalQuery` identically (`outerReorderExists_sound`).
- `outerReorderTop`: reorders the outermost `SELECT` (or an unsorted derived
  subquery wrapped directly in an outer projection), preserving `preRows` up to
  `List.Perm` (`outerReorderTop_preRows`).
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Position remapping and row-level permutations -/

/-- Where position `p` moves when the table at `ljPos + ljW` commutes left past
the `LEFT JOIN` spanning `[ljPos, ljPos + ljW)`. -/
def outerRemapIdx (ljPos ljW p : Nat) : Nat :=
  if p < ljPos then p
  else if p < ljPos + ljW then p + 1
  else if p == ljPos + ljW then ljPos
  else p

/-- Rewrite column references at level `lvl` using `outerRemapIdx ljPos ljW`. -/
def outerRemapCol (lvl ljPos ljW : Nat) : Nat → Nat → String → Expr :=
  fun l p c => .col l (if l == lvl then outerRemapIdx ljPos ljW p else p) c

/-- Column predicate requiring that references at `lvl` stay below `ljPos + ljW`. -/
def ljScopePred (lvl ljPos ljW : Nat) : Nat → Nat → String → Bool :=
  fun l p _ => l != lvl || p < ljPos + ljW

/-- Insert `row` at index `ljPos` of `l`. -/
def insertAt {β : Type} (ljPos : Nat) (row : β) (l : List β) : List β :=
  l.take ljPos ++ row :: l.drop ljPos

/-- Move element at `ljPos + ljW` left to index `ljPos`, shifting `[ljPos, ljPos + ljW)`
right by 1. -/
def moveLeft {β : Type} (ljPos ljW : Nat) (l : List β) : List β :=
  let pre := l.take ljPos
  let rest := l.drop ljPos
  let rhs := rest.take ljW
  match rest.drop ljW with
  | row :: tail => pre ++ (row :: (rhs ++ tail))
  | [] => l

private theorem flatMap_congr_left {β γ : Type} {f g : β → List γ} :
    ∀ {l : List β}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      flatMap_congr_left (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem isEmpty_map' {β γ : Type} (f : β → γ) :
    ∀ l : List β, (l.map f).isEmpty = l.isEmpty
  | [] => rfl
  | _ :: _ => rfl

private theorem flatMap_singleton_eq_map {β γ : Type} (f : β → γ) :
    ∀ l : List β, (l.flatMap fun x => [f x]) = l.map f
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, flatMap_singleton_eq_map f xs]

theorem insertAt_eq_append {β : Type} (ljPos : Nat) (row : β) (l : List β) (h : l.length = ljPos) :
    insertAt ljPos row l = l ++ [row] := by
  simp [insertAt, List.take_of_length_le (Nat.le_of_eq h), List.drop_of_length_le (Nat.le_of_eq h)]

theorem insertAt_append {β : Type} (ljPos : Nat) (row : β) (l ext : List β) (h : ljPos ≤ l.length) :
    insertAt ljPos row (l ++ ext) = insertAt ljPos row l ++ ext := by
  simp [insertAt, List.take_append_of_le_length h, List.drop_append_of_le_length h, List.append_assoc]

theorem getElem?_insertAt {β : Type} (ljPos ljW : Nat) (row : β) (l : List β)
    (hlo : ljPos ≤ l.length) (p : Nat) (hp : p < ljPos + ljW) :
    (insertAt ljPos row l)[outerRemapIdx ljPos ljW p]? = l[p]? := by
  unfold insertAt outerRemapIdx
  have htake_len : (l.take ljPos).length = ljPos := by simp [List.length_take, Nat.min_eq_left hlo]
  by_cases h1 : p < ljPos
  · simp only [h1, ↓reduceIte]
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
  · simp only [h1, ↓reduceIte, hp]
    rw [List.getElem?_append_right (by omega), htake_len]
    have hsub : p + 1 - ljPos = (p - ljPos) + 1 := by omega
    rw [hsub, List.getElem?_cons_succ, List.getElem?_drop]
    congr 1; omega

theorem moveLeft_eq_insertAt {β : Type} (ljPos ljW : Nat) (u : List β) (row : β)
    (h : u.length = ljPos + ljW) :
    moveLeft ljPos ljW (u ++ [row]) = insertAt ljPos row u := by
  unfold moveLeft insertAt
  dsimp only
  have hle : ljPos ≤ u.length := by omega
  rw [List.take_append_of_le_length hle, List.drop_append_of_le_length hle]
  have hdrop_len : (u.drop ljPos).length = ljW := by simp [h]; omega
  rw [List.take_append_of_le_length (Nat.le_of_eq hdrop_len.symm),
    List.take_of_length_le (Nat.le_of_eq hdrop_len),
    List.drop_append_of_le_length (Nat.le_of_eq hdrop_len.symm),
    List.drop_of_length_le (Nat.le_of_eq hdrop_len)]
  simp

theorem moveLeft_append {β : Type} (ljPos ljW : Nat) (l ext : List β) (h : ljPos + ljW < l.length) :
    moveLeft ljPos ljW (l ++ ext) = moveLeft ljPos ljW l ++ ext := by
  unfold moveLeft
  dsimp only
  have hle1 : ljPos ≤ l.length := by omega
  rw [List.take_append_of_le_length hle1, List.drop_append_of_le_length hle1]
  have hle2 : ljW ≤ (l.drop ljPos).length := by simp; omega
  rw [List.take_append_of_le_length hle2, List.drop_append_of_le_length hle2]
  cases hdrop : (l.drop ljPos).drop ljW with
  | nil =>
    have hlen : ((l.drop ljPos).drop ljW).length = 0 := by rw [hdrop]; rfl
    simp at hlen; omega
  | cons row tail =>
    simp [List.append_assoc]

theorem getElem?_moveLeft {β : Type} (ljPos ljW : Nat) (l : List β) (h : ljPos + ljW < l.length) (p : Nat) :
    (moveLeft ljPos ljW l)[outerRemapIdx ljPos ljW p]? = l[p]? := by
  unfold moveLeft outerRemapIdx
  dsimp only
  have hle1 : ljPos ≤ l.length := by omega
  have htake_len : (l.take ljPos).length = ljPos := by simp [List.length_take, Nat.min_eq_left hle1]
  have hrhs_len : ((l.drop ljPos).take ljW).length = ljW := by
    simp [List.length_take]; omega
  cases hdrop : (l.drop ljPos).drop ljW with
  | nil =>
    have hlen : ((l.drop ljPos).drop ljW).length = 0 := by rw [hdrop]; rfl
    simp at hlen; omega
  | cons row tail =>
    have hrow : l[ljPos + ljW]? = some row := by
      have h1 : ((l.drop ljPos).drop ljW)[0]? = some row := by rw [hdrop]; rfl
      rw [List.getElem?_drop, List.getElem?_drop] at h1
      simpa using h1
    have htail : ∀ k, tail[k]? = l[ljPos + ljW + 1 + k]? := by
      intro k
      have h1 : ((l.drop ljPos).drop ljW)[k + 1]? = tail[k]? := by rw [hdrop]; rfl
      rw [List.getElem?_drop, List.getElem?_drop] at h1
      rw [← h1]; congr 1; omega
    dsimp only
    by_cases h1 : p < ljPos
    · simp only [h1, ↓reduceIte]
      rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt h1]
    · by_cases h2 : p < ljPos + ljW
      · simp only [h1, h2, ↓reduceIte]
        rw [List.getElem?_append_right (by omega), htake_len]
        have hsub : p + 1 - ljPos = (p - ljPos) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ, List.getElem?_append_left (by omega),
          List.getElem?_take_of_lt (by omega), List.getElem?_drop]
        congr 1; omega
      · by_cases h3 : p = ljPos + ljW
        · subst h3
          simp only [h1, h2, beq_self_eq_true, ↓reduceIte]
          rw [List.getElem?_append_right (by omega), htake_len, Nat.sub_self,
            List.getElem?_cons_zero, hrow]
        · have hne : (p == ljPos + ljW) = false := by simpa using h3
          simp only [h1, h2, hne, Bool.false_eq_true, ↓reduceIte]
          rw [List.getElem?_append_right (by omega), htake_len]
          have hsub : p - ljPos = (p - ljPos - 1) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ, List.getElem?_append_right (by omega), hrhs_len, htail]
          congr 1; omega

/-! ## `MapColsSpec` instances with `stop := some lvl` -/

section Specs
variable {α : Type} [Scalar α] [DecidableEq α]

/-- At `d = lvl` both stacks equal the enclosing stack `S` (of length `lvl`).
At `d > lvl`, `S₂` is `S₁` with `row` inserted at position `ljPos` of level `lvl`. -/
def InsertAtRel (lvl ljPos : Nat) (row : Row α) (d : Nat) (S₁ S₂ : Stack α) : Prop :=
  (d = lvl ∧ S₁ = S₂ ∧ S₁.length = lvl) ∨
  (d > lvl ∧ S₁.length = S₂.length ∧ lvl < S₁.length ∧ (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
    ∀ lv, S₁[lvl]? = some lv → S₂[lvl]? = some (insertAt ljPos row lv) ∧ ljPos ≤ lv.length)

theorem insertAtRel_spec (db : Tables α) (lvl ljPos ljW : Nat) (row : Row α) :
    MapColsSpec db (some lvl) (ljScopePred lvl ljPos ljW) (outerRemapCol lvl ljPos ljW)
      (InsertAtRel lvl ljPos row) where
  push := fun d S₁ S₂ lv hR hns => by
    rcases hR with ⟨rfl, _, _⟩ | ⟨hd, hlen, hlt, hne, hlv⟩
    · simp at hns
    · right
      refine ⟨by simp [nextDepth]; omega, by simp [hlen], by simp; omega, fun l hl => ?_, fun lv' h1 => ?_⟩
      · by_cases hlt' : l < S₁.length
        · rw [List.getElem?_append_left hlt', List.getElem?_append_left (hlen ▸ hlt')]
          exact hne l hl
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      · rw [List.getElem?_append_left hlt] at h1
        obtain ⟨h2, hi⟩ := hlv lv' h1
        exact ⟨by rw [List.getElem?_append_left (hlen ▸ hlt)]; exact h2, hi⟩
  onStop := fun d S₁ S₂ hR hst => by
    have hd : lvl = d := by simpa using hst
    rcases hR with ⟨_, hEq, _⟩ | ⟨hgt, _⟩
    · exact hEq
    · omega
  onCol := fun d S₁ S₂ _ _ l p c hR _ hpred => by
    simp only [outerRemapCol, evalExpr]
    unfold lookupCol
    rcases hR with ⟨_, rfl, hlen⟩ | ⟨_, hlen, _, hne, hlv⟩
    · by_cases hl : l = lvl
      · subst hl
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [List.getElem?_eq_none (by omega)]
      · have : (l == lvl) = false := by simpa using hl
        simp only [this, Bool.false_eq_true, ↓reduceIte]
    · by_cases hl : l = lvl
      · subst hl
        simp only [ljScopePred, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at hpred
        simp only [beq_self_eq_true, ↓reduceIte]
        cases h1 : S₁[l]? with
        | none =>
          have : S₂[l]? = none := List.getElem?_eq_none (by
            have := List.getElem?_eq_none_iff.mp h1; omega)
          rw [this]
        | some lv =>
          obtain ⟨h2, hlo⟩ := hlv lv h1
          rw [h2]
          simp only
          rw [getElem?_insertAt ljPos ljW row lv hlo p hpred]
      · have : (l == lvl) = false := by simpa using hl
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        rw [hne l hl]

/-- At `d = lvl` both stacks equal the enclosing stack `S` (of length `lvl`).
At `d > lvl`, `S₂` is `S₁` with position `ljPos + ljW` moved left to `ljPos` at level `lvl`. -/
def MoveLeftRel (lvl ljPos ljW : Nat) (d : Nat) (S₁ S₂ : Stack α) : Prop :=
  (d = lvl ∧ S₁ = S₂ ∧ S₁.length = lvl) ∨
  (d > lvl ∧ S₁.length = S₂.length ∧ lvl < S₁.length ∧ (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
    ∀ lv, S₁[lvl]? = some lv → S₂[lvl]? = some (moveLeft ljPos ljW lv) ∧ ljPos + ljW < lv.length)

theorem moveLeftRel_spec (db : Tables α) (lvl ljPos ljW : Nat) :
    MapColsSpec db (some lvl) allTrue (outerRemapCol lvl ljPos ljW)
      (MoveLeftRel lvl ljPos ljW) where
  push := fun d S₁ S₂ lv hR hns => by
    rcases hR with ⟨rfl, _, _⟩ | ⟨hd, hlen, hlt, hne, hlv⟩
    · simp at hns
    · right
      refine ⟨by simp [nextDepth]; omega, by simp [hlen], by simp; omega, fun l hl => ?_, fun lv' h1 => ?_⟩
      · by_cases hlt' : l < S₁.length
        · rw [List.getElem?_append_left hlt', List.getElem?_append_left (hlen ▸ hlt')]
          exact hne l hl
        · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      · rw [List.getElem?_append_left hlt] at h1
        obtain ⟨h2, hi⟩ := hlv lv' h1
        exact ⟨by rw [List.getElem?_append_left (hlen ▸ hlt)]; exact h2, hi⟩
  onStop := fun d S₁ S₂ hR hst => by
    have hd : lvl = d := by simpa using hst
    rcases hR with ⟨_, hEq, _⟩ | ⟨hgt, _⟩
    · exact hEq
    · omega
  onCol := fun d S₁ S₂ _ _ l p c hR _ _ => by
    simp only [outerRemapCol, evalExpr]
    unfold lookupCol
    rcases hR with ⟨_, rfl, hlen⟩ | ⟨_, hlen, _, hne, hlv⟩
    · by_cases hl : l = lvl
      · subst hl
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [List.getElem?_eq_none (by omega)]
      · have : (l == lvl) = false := by simpa using hl
        simp only [this, Bool.false_eq_true, ↓reduceIte]
    · by_cases hl : l = lvl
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
          rw [getElem?_moveLeft ljPos ljW lv hi p]
      · have : (l == lvl) = false := by simpa using hl
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        rw [hne l hl]

private theorem insertAtRel_base (S : Stack α) (ljPos : Nat) (row : Row α) :
    InsertAtRel S.length ljPos row S.length S S :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem insertAtRel_top (S : Stack α) (ljPos : Nat) (row : Row α) (lv : Level α)
    (hlo : ljPos ≤ lv.length) :
    InsertAtRel S.length ljPos row (S.length + 1) (S ++ [lv]) (S ++ [insertAt ljPos row lv]) := by
  right
  refine ⟨by omega, by simp, by simp, fun l hl => ?_, fun lv' h1 => ?_⟩
  · by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      cases hk : l - S.length with
      | zero => omega
      | succ k => simp
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at h1 ⊢
    subst h1
    exact ⟨rfl, hlo⟩

private theorem moveLeftRel_base (S : Stack α) (ljPos ljW : Nat) :
    MoveLeftRel S.length ljPos ljW S.length S S :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem moveLeftRel_top (S : Stack α) (ljPos ljW : Nat) (lv : Level α)
    (h : ljPos + ljW < lv.length) :
    MoveLeftRel S.length ljPos ljW (S.length + 1) (S ++ [lv]) (S ++ [moveLeft ljPos ljW lv]) := by
  right
  refine ⟨by omega, by simp, by simp, fun l hl => ?_, fun lv' h1 => ?_⟩
  · by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      cases hk : l - S.length with
      | zero => omega
      | succ k => simp
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at h1 ⊢
    subst h1
    exact ⟨rfl, h⟩

/-! ## `crossItems` and `evalFroms` commutation lemmas -/

private theorem perm_flatMap_congr' {β γ : Type} {f g : β → List γ} :
    ∀ (l : List β), (∀ x ∈ l, (f x).Perm (g x)) → (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .nil
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact (h x (List.mem_cons_self ..)).append
      (perm_flatMap_congr' xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem perm_flatMap_append' {β γ : Type} (f g : β → List γ) :
    ∀ l : List β, (l.flatMap fun x => f x ++ g x).Perm (l.flatMap f ++ l.flatMap g)
  | [] => .nil
  | x :: xs => by
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine ((List.Perm.append_left _ (perm_flatMap_append' f g xs)).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

private theorem perm_flatMap_comm' {β γ δ : Type} (f : β → γ → List δ) :
    ∀ (xs : List β) (ys : List γ),
      (xs.flatMap fun x => ys.flatMap fun y => f x y).Perm
        (ys.flatMap fun y => xs.flatMap fun x => f x y)
  | [], ys => by simp
  | x :: xs, ys => by
    simp only [List.flatMap_cons]
    refine (List.Perm.append_left _ (perm_flatMap_comm' f xs ys)).trans ?_
    exact (perm_flatMap_append' (fun y => f x y) (fun y => xs.flatMap fun x => f x y) ys).symm

private theorem perm_flatMap_left {β γ : Type} (f : β → List γ) {l₁ l₂ : List β}
    (h : l₁.Perm l₂) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left _
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem evalFroms_perm (db : Tables α) (S : Stack α) (fs : List From)
    {acc₁ acc₂ : List (Level α)} (hp : acc₁.Perm acc₂) :
    (evalFroms db S fs acc₁).Perm (evalFroms db S fs acc₂) := by
  rw [evalFroms_flatMap db S fs acc₁, evalFroms_flatMap db S fs acc₂]
  exact perm_flatMap_left (fun lv => evalFroms db S fs [lv]) hp

private theorem crossItems_insertAt (db : Tables α) (S : Stack α) (ljPos ljW : Nat) (row : Row α) :
    ∀ (is : List Item) (acc : List (Level α)),
      itemListAllCols (some S.length) (ljScopePred S.length ljPos ljW) S.length is = true →
      (∀ lv ∈ acc, ljPos ≤ lv.length) →
      crossItems db S (itemListMapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length is)
        (acc.map (insertAt ljPos row)) =
      (crossItems db S is acc).map (insertAt ljPos row)
  | [], _, _, _ => rfl
  | i :: rest, acc, h, hlen => by
    simp only [itemListAllCols, Bool.and_eq_true] at h
    simp only [itemListMapCols, crossItems]
    have hstep :
        ((acc.map (insertAt ljPos row)).flatMap fun lv =>
          (evalItem db S lv (i.mapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length)).map
            fun r => lv ++ [r]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun r => lv ++ [r]).map (insertAt ljPos row) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply flatMap_congr_left
      intro lv hmem
      have hlo := hlen lv hmem
      have hev : evalItem db S (insertAt ljPos row lv)
            (i.mapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length) =
          evalItem db S lv i :=
        evalItem_mapCols (insertAtRel_spec db S.length ljPos ljW row)
          (insertAtRel_base S ljPos row) (insertAtRel_top S ljPos row lv hlo) i h.1
      rw [hev, List.map_map]
      apply List.map_congr_left
      intro r _
      simp only [Function.comp_apply, insertAt_append ljPos row lv [r] hlo]
    rw [hstep]
    refine crossItems_insertAt db S ljPos ljW row rest _ h.2 fun lv' hlv' => ?_
    obtain ⟨lv, hlv, hmem⟩ := List.mem_flatMap.mp hlv'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
    have := hlen lv hlv
    simp; omega

private theorem crossItems_moveLeft (db : Tables α) (S : Stack α) (ljPos ljW : Nat) :
    ∀ (is : List Item) (acc : List (Level α)),
      itemListAllCols (some S.length) allTrue S.length is = true →
      (∀ lv ∈ acc, ljPos + ljW < lv.length) →
      crossItems db S (itemListMapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length is)
        (acc.map (moveLeft ljPos ljW)) =
      (crossItems db S is acc).map (moveLeft ljPos ljW)
  | [], _, _, _ => rfl
  | i :: rest, acc, h, hlen => by
    simp only [itemListAllCols, Bool.and_eq_true] at h
    simp only [itemListMapCols, crossItems]
    have hstep :
        ((acc.map (moveLeft ljPos ljW)).flatMap fun lv =>
          (evalItem db S lv (i.mapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length)).map
            fun r => lv ++ [r]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun r => lv ++ [r]).map (moveLeft ljPos ljW) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply flatMap_congr_left
      intro lv hmem
      have hlo := hlen lv hmem
      have hev : evalItem db S (moveLeft ljPos ljW lv)
            (i.mapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length) =
          evalItem db S lv i :=
        evalItem_mapCols (moveLeftRel_spec db S.length ljPos ljW)
          (moveLeftRel_base S ljPos ljW) (moveLeftRel_top S ljPos ljW lv hlo) i h.1
      rw [hev, List.map_map]
      apply List.map_congr_left
      intro r _
      simp only [Function.comp_apply, moveLeft_append ljPos ljW lv [r] hlo]
    rw [hstep]
    refine crossItems_moveLeft db S ljPos ljW rest _ h.2 fun lv' hlv' => ?_
    obtain ⟨lv, hlv, hmem⟩ := List.mem_flatMap.mp hlv'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
    have := hlen lv hlv
    simp; omega

private theorem evalFroms_moveLeft (db : Tables α) (S : Stack α) (ljPos ljW : Nat) :
    ∀ (fs : List From) (acc : List (Level α)),
      fromsAllCols (some S.length) allTrue S.length fs = true →
      (∀ lv ∈ acc, ljPos + ljW < lv.length) →
      evalFroms db S (fromsMapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length fs)
        (acc.map (moveLeft ljPos ljW)) =
      (evalFroms db S fs acc).map (moveLeft ljPos ljW)
  | [], _, _, _ => rfl
  | .item i :: rest, acc, h, hlen => by
    simp only [fromsAllCols, Bool.and_eq_true] at h
    simp only [fromsMapCols, evalFroms]
    have hstep :
        ((acc.map (moveLeft ljPos ljW)).flatMap fun lv =>
          (evalItem db S lv (i.mapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length)).map
            fun r => lv ++ [r]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun r => lv ++ [r]).map (moveLeft ljPos ljW) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply flatMap_congr_left
      intro lv hmem
      have hlo := hlen lv hmem
      have hev : evalItem db S (moveLeft ljPos ljW lv)
            (i.mapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length) =
          evalItem db S lv i :=
        evalItem_mapCols (moveLeftRel_spec db S.length ljPos ljW)
          (moveLeftRel_base S ljPos ljW) (moveLeftRel_top S ljPos ljW lv hlo) i h.1
      rw [hev, List.map_map]
      apply List.map_congr_left
      intro r _
      simp only [Function.comp_apply, moveLeft_append ljPos ljW lv [r] hlo]
    rw [hstep]
    refine evalFroms_moveLeft db S ljPos ljW rest _ h.2 fun lv' hlv' => ?_
    obtain ⟨lv, hlv, hmem⟩ := List.mem_flatMap.mp hlv'
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
    have := hlen lv hlv
    simp; omega
  | .leftJoin is on :: rest, acc, h, hlen => by
    simp only [fromsAllCols, Bool.and_eq_true] at h
    simp only [fromsMapCols, evalFroms]
    have hstep :
        ((acc.map (moveLeft ljPos ljW)).flatMap fun lv =>
          let ms := (crossItems db S (itemListMapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (on.mapCols (some S.length) (outerRemapCol S.length ljPos ljW) (S.length + 1)))
          if ms.isEmpty then [lv ++ (itemListMapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms).map (moveLeft ljPos ljW) := by
      rw [List.flatMap_map, List.map_flatMap]
      apply flatMap_congr_left
      intro lv hmem
      have hlo := hlen lv hmem
      have hcross : crossItems db S (itemListMapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length is)
            [moveLeft ljPos ljW lv] =
          (crossItems db S is [lv]).map (moveLeft ljPos ljW) :=
        crossItems_moveLeft db S ljPos ljW is [lv] h.1.1 (by simp [hlo])
      dsimp only
      rw [hcross, List.filter_map, itemListMapCols_map_nullRow]
      have hfilt :
          (crossItems db S is [lv]).filter
            ((fun lv' => isTrue (evalExpr db (S ++ [lv']) []
              (on.mapCols (some S.length) (outerRemapCol S.length ljPos ljW) (S.length + 1)))) ∘
              moveLeft ljPos ljW) =
          (crossItems db S is [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) := by
        apply List.filter_congr
        intro lv' hlv'
        obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S is lv lv' hlv'
        have hlo' : ljPos + ljW < (lv ++ ext).length := by simp; omega
        simp only [Function.comp_apply]
        exact congrArg isTrue (evalExpr_mapCols (moveLeftRel_spec db S.length ljPos ljW)
          (moveLeftRel_top S ljPos ljW (lv ++ ext) hlo') .nil on h.1.2)
      rw [hfilt, isEmpty_map']
      by_cases hemp : ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty = true
      · simp only [hemp, ↓reduceIte, List.map_cons, List.map_nil, moveLeft_append ljPos ljW lv _ hlo]
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [hstep]
    refine evalFroms_moveLeft db S ljPos ljW rest _ h.2 fun lv' hlv' => ?_
    obtain ⟨lv, hlv, hmem⟩ := List.mem_flatMap.mp hlv'
    have hlo := hlen lv hlv
    dsimp only at hmem
    by_cases hemp : ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty = true
    · simp only [hemp, ↓reduceIte, List.mem_singleton] at hmem
      subst hmem; simp; omega
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hmem
      obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S is lv lv' (List.mem_filter.mp hmem).1
      simp; omega

/-- Core commutation theorem: commuting `.item (.table tbl)` left past `.leftJoin rItems on`
yields a `List.Perm` of the `moveLeft`-remapped rows of `evalFroms`. -/
theorem evalFroms_commute_lj_table (db : Tables α) (S : Stack α)
    (pre post : List From) (rItems : List Item) (on : Expr) (tbl : String)
    (hrItems : itemListAllCols (some S.length) (ljScopePred S.length (width pre) rItems.length) S.length rItems = true)
    (hon : on.allCols (some S.length) (ljScopePred S.length (width pre) rItems.length) (S.length + 1) = true)
    (hpost : fromsAllCols (some S.length) allTrue S.length post = true) :
    let ljPos := width pre
    let ljW := rItems.length
    let rItems' := itemListMapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length rItems
    let on' := on.mapCols (some S.length) (outerRemapCol S.length ljPos ljW) (S.length + 1)
    let post' := fromsMapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length post
    (evalFroms db S (pre ++ [.item (.table tbl), .leftJoin rItems' on'] ++ post') [[]]).Perm
      ((evalFroms db S (pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post) [[]]).map
        (moveLeft ljPos ljW)) := by
  intro ljPos ljW rItems' on' post'
  rw [evalFroms_append, evalFroms_append, evalFroms_append, evalFroms_append]
  let accPre := evalFroms db S pre [[]]
  have haccPre_len : ∀ lv ∈ accPre, lv.length = ljPos := fun lv hlv => by
    have := evalFroms_width_eq db S pre 0 [[]] (by simp) lv hlv
    simpa [ljPos] using this
  let ljOrig (lv : Level α) : List (Level α) :=
    let ms := (crossItems db S rItems [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
    if ms.isEmpty then [lv ++ rItems.map fun _ => nullRow] else ms
  let ljSwap (lv : Level α) : List (Level α) :=
    let ms := (crossItems db S rItems' [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')
    if ms.isEmpty then [lv ++ rItems'.map fun _ => nullRow] else ms
  have hljOrig_len : ∀ lv ∈ accPre, ∀ u ∈ ljOrig lv, u.length = ljPos + ljW := by
    intro lv hlv u hu
    have hlv_len := haccPre_len lv hlv
    dsimp only [ljOrig] at hu
    by_cases hemp : ((crossItems db S rItems [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty = true
    · simp only [hemp, ↓reduceIte, List.mem_singleton] at hu
      subst hu; simp [hlv_len, ljW]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hu
      obtain ⟨ext, rfl, hext⟩ := crossItems_prefix db S rItems lv u (List.mem_filter.mp hu).1
      simp [hlv_len, hext, ljW]
  have hljSwap_eq : ∀ lv ∈ accPre, ∀ row : Row α,
      ljSwap (lv ++ [row]) = (ljOrig lv).map (insertAt ljPos row) := by
    intro lv hlv row
    have hlv_len := haccPre_len lv hlv
    have hlo : ljPos ≤ lv.length := Nat.le_of_eq hlv_len.symm
    dsimp only [ljSwap, ljOrig]
    rw [← insertAt_eq_append ljPos row lv hlv_len]
    have hcross : crossItems db S rItems' [insertAt ljPos row lv] =
        (crossItems db S rItems [lv]).map (insertAt ljPos row) :=
      crossItems_insertAt db S ljPos ljW row rItems [lv] hrItems (by simp [hlo])
    rw [hcross, List.filter_map, itemListMapCols_map_nullRow]
    have hfilt :
        (crossItems db S rItems [lv]).filter
          ((fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')) ∘ insertAt ljPos row) =
        (crossItems db S rItems [lv]).filter (fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) := by
      apply List.filter_congr
      intro lv' hlv'
      obtain ⟨ext, rfl, _⟩ := crossItems_prefix db S rItems lv lv' hlv'
      have hlo' : ljPos ≤ (lv ++ ext).length := by simp; omega
      simp only [Function.comp_apply]
      exact congrArg isTrue (evalExpr_mapCols (insertAtRel_spec db S.length ljPos ljW row)
        (insertAtRel_top S ljPos row (lv ++ ext) hlo') .nil on hon)
    rw [hfilt, isEmpty_map']
    by_cases hemp : ((crossItems db S rItems [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)).isEmpty = true
    · simp only [hemp, ↓reduceIte, List.map_cons, List.map_nil, insertAt_append ljPos row lv _ hlo]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
  have hmid :
      (evalFroms db S [.item (.table tbl), .leftJoin rItems' on'] accPre).Perm
        ((evalFroms db S [.leftJoin rItems on, .item (.table tbl)] accPre).map (moveLeft ljPos ljW)) := by
    simp only [evalFroms, evalItem]
    rw [List.flatMap_assoc, List.flatMap_assoc, List.map_flatMap]
    apply perm_flatMap_congr'
    intro lv hlv
    rw [List.flatMap_map, List.map_flatMap]
    have hlhs :
        ((db tbl).flatMap fun row =>
          let ms := (crossItems db S rItems' [lv ++ [row]]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on')
          if ms.isEmpty then [lv ++ [row] ++ rItems'.map fun _ => nullRow] else ms) =
        (db tbl).flatMap fun row => (ljOrig lv).flatMap fun u => [insertAt ljPos row u] := by
      apply flatMap_congr_left
      intro row _
      rw [flatMap_singleton_eq_map]
      exact hljSwap_eq lv hlv row
    have hrhs :
        ((ljOrig lv).flatMap fun u => ((db tbl).map fun row => u ++ [row]).map (moveLeft ljPos ljW)) =
        (ljOrig lv).flatMap fun u => (db tbl).flatMap fun row => [insertAt ljPos row u] := by
      apply flatMap_congr_left
      intro u hu
      have hu_len := hljOrig_len lv hlv u hu
      rw [List.map_map, flatMap_singleton_eq_map]
      apply List.map_congr_left
      intro row _
      simp only [Function.comp_apply, moveLeft_eq_insertAt ljPos ljW u row hu_len]
    rw [hlhs, hrhs]
    exact perm_flatMap_comm' (fun row u => [insertAt ljPos row u]) (db tbl) (ljOrig lv)
  have hmid_len : ∀ lv ∈ evalFroms db S [.leftJoin rItems on, .item (.table tbl)] accPre,
      ljPos + ljW < lv.length := by
    intro lv hlv
    have := evalFroms_width_eq db S [.leftJoin rItems on, .item (.table tbl)] ljPos accPre haccPre_len lv hlv
    simp [width, From.width, ljW] at this
    omega
  refine (evalFroms_perm db S post' hmid).trans ?_
  rw [evalFroms_moveLeft db S ljPos ljW post _ hpost hmid_len]

end Specs

/-! ## Heuristic trigger and rewrite passes -/

private def flattenAndPred : Expr → List Expr
  | .and a b => flattenAndPred a ++ flattenAndPred b
  | e => [e]

/-- True when `filter` contains a selective predicate on `tPos = ljPos + ljW` at `lvl`
(equality/comparison with a literal/parameter/`= ANY`, `IS NOT NULL`, or an equi-join
to a position `< ljPos` or an outer level) that does not reference the `LEFT JOIN`'s
nullable side `[ljPos, ljPos + ljW)`. -/
def hasSelectiveTablePred (lvl ljPos ljW : Nat) (filter : List Expr) : Bool :=
  let tPos := ljPos + ljW
  (filter.flatMap flattenAndPred).any fun
    | .cmp _ (.col l p _) (.lit _) | .cmp _ (.lit _) (.col l p _) => l == lvl && p == tPos
    | .cmp .eq (.col l p _) (.fn "__pg_param" _) | .cmp .eq (.fn "__pg_param" _) (.col l p _) =>
      l == lvl && p == tPos
    | .fn "__pg_quant" [.col l p _, _, .lit (.string "= ANY")] => l == lvl && p == tPos
    | .isNotNull (.col l p _) => l == lvl && p == tPos
    | .cmp .eq (.col l₁ p₁ _) (.col l₂ p₂ _) =>
      (l₁ == lvl && p₁ == tPos && (l₂ != lvl || p₂ < ljPos)) ||
      (l₂ == lvl && p₂ == tPos && (l₁ != lvl || p₁ < ljPos))
    | _ => false

/-- Search `froms` for the first adjacent `.leftJoin rItems on, .item (.table tbl)` pair
where `rItems`/`on` are scoped below `ljPos + ljW` and `filter` has a selective predicate
on `tbl` that does not reference the `LEFT JOIN`. -/
def findOuterReorderSplit (lvl : Nat) (froms : List From) (filter : List Expr) :
    Option (List From × List Item × Expr × String × List From) :=
  let rec go (preRev : List From) (ljPos : Nat) :
      List From → Option (List From × List Item × Expr × String × List From)
    | [] => none
    | f :: rest =>
      match f, rest with
      | .leftJoin rItems on, .item (.table tbl) :: post =>
        let ljW := rItems.length
        if itemListAllCols (some lvl) (ljScopePred lvl ljPos ljW) lvl rItems &&
           on.allCols (some lvl) (ljScopePred lvl ljPos ljW) (lvl + 1) &&
           fromsAllCols (some lvl) allTrue lvl post &&
           hasSelectiveTablePred lvl ljPos ljW filter then
          some (preRev.reverse, rItems, on, tbl, post)
        else
          go (f :: preRev) (ljPos + f.width) rest
      | _, _ =>
        go (f :: preRev) (ljPos + f.width) rest
  go [] 0 froms

private theorem width_reverse_cons (f : From) (preRev : List From) (ljPos : Nat)
    (hw : width preRev.reverse = ljPos) :
    width (f :: preRev).reverse = ljPos + f.width := by
  rw [List.reverse_cons, width_append, hw]
  simp [width]

private theorem findOuterReorderSplit_go_spec (lvl : Nat) (filter : List Expr) :
    ∀ (fs preRev : List From) (ljPos : Nat)
      (pre : List From) (rItems : List Item) (on : Expr) (tbl : String) (post : List From),
      width preRev.reverse = ljPos →
      findOuterReorderSplit.go lvl filter preRev ljPos fs = some (pre, rItems, on, tbl, post) →
      preRev.reverse ++ fs = pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post ∧
      itemListAllCols (some lvl) (ljScopePred lvl (width pre) rItems.length) lvl rItems = true ∧
      on.allCols (some lvl) (ljScopePred lvl (width pre) rItems.length) (lvl + 1) = true ∧
      fromsAllCols (some lvl) allTrue lvl post = true
  | [], _, _, _, _, _, _, _, _, h => by simp [findOuterReorderSplit.go] at h
  | f :: rest, preRev, ljPos, pre, rItems, on, tbl, post, hw, h => by
    simp only [findOuterReorderSplit.go] at h
    have hrec : findOuterReorderSplit.go lvl filter (f :: preRev) (ljPos + f.width) rest =
        some (pre, rItems, on, tbl, post) →
        preRev.reverse ++ f :: rest = pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post ∧
        itemListAllCols (some lvl) (ljScopePred lvl (width pre) rItems.length) lvl rItems = true ∧
        on.allCols (some lvl) (ljScopePred lvl (width pre) rItems.length) (lvl + 1) = true ∧
        fromsAllCols (some lvl) allTrue lvl post = true := fun h' => by
      have hw' := width_reverse_cons f preRev ljPos hw
      have ih := findOuterReorderSplit_go_spec lvl filter rest (f :: preRev) (ljPos + f.width)
        pre rItems on tbl post hw' h'
      simpa [List.reverse_cons, List.append_assoc] using ih
    split at h
    · rename_i rItems0 on0 tbl0 post0
      split at h
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true] at hcond
        rw [hw]
        exact ⟨by simp, hcond.1.1.1, hcond.1.1.2, hcond.1.2⟩
      · exact hrec h
    · exact hrec h

theorem findOuterReorderSplit_spec (lvl : Nat) (froms : List From) (filter : List Expr)
    {pre : List From} {rItems : List Item} {on : Expr} {tbl : String} {post : List From}
    (h : findOuterReorderSplit lvl froms filter = some (pre, rItems, on, tbl, post)) :
    froms = pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post ∧
    itemListAllCols (some lvl) (ljScopePred lvl (width pre) rItems.length) lvl rItems = true ∧
    on.allCols (some lvl) (ljScopePred lvl (width pre) rItems.length) (lvl + 1) = true ∧
    fromsAllCols (some lvl) allTrue lvl post = true := by
  simpa using findOuterReorderSplit_go_spec lvl filter froms [] 0 pre rItems on tbl post (by simp [width]) h

/-- Rewrite a `FROM` list by commuting the first eligible inner base table past a preceding `LEFT JOIN`. -/
def outerReorderFroms (lvl : Nat) (froms : List From) (filter : List Expr) : List From :=
  match findOuterReorderSplit lvl froms filter with
  | some (pre, rItems, on, tbl, post) =>
    let ljPos := width pre
    let ljW := rItems.length
    let rItems' := itemListMapCols (some lvl) (outerRemapCol lvl ljPos ljW) lvl rItems
    let on' := on.mapCols (some lvl) (outerRemapCol lvl ljPos ljW) (lvl + 1)
    let post' := fromsMapCols (some lvl) (outerRemapCol lvl ljPos ljW) lvl post
    pre ++ [.item (.table tbl), .leftJoin rItems' on'] ++ post'
  | none => froms

/-- Perform one outer-join / inner-table commutation step on an ungrouped `SELECT` at `lvl`. -/
def outerReorderStep (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter none ord off lim) =>
    match findOuterReorderSplit lvl froms filter with
    | some (pre, rItems, on, tbl, post) =>
      if itemsAllCols (some lvl) allTrue (lvl + 1) items &&
         exprsAllCols (some lvl) allTrue (lvl + 1) filter then
        let ljPos := width pre
        let ljW := rItems.length
        let rItems' := itemListMapCols (some lvl) (outerRemapCol lvl ljPos ljW) lvl rItems
        let on' := on.mapCols (some lvl) (outerRemapCol lvl ljPos ljW) (lvl + 1)
        let post' := fromsMapCols (some lvl) (outerRemapCol lvl ljPos ljW) lvl post
        .mk d
          (itemsMapCols (some lvl) (outerRemapCol lvl ljPos ljW) (lvl + 1) items)
          (pre ++ [.item (.table tbl), .leftJoin rItems' on'] ++ post')
          (exprsMapCols (some lvl) (outerRemapCol lvl ljPos ljW) (lvl + 1) filter)
          none ord off lim
      else q
    | none => q
  | q => q

/-- Iterate `outerReorderStep` up to `fuel` times. -/
def outerReorderLoop (lvl : Nat) : Nat → Select → Select
  | 0, q => q
  | fuel + 1, q =>
    match q with
    | .mk _ _ froms filter none _ _ _ =>
      match findOuterReorderSplit lvl froms filter with
      | some _ => outerReorderLoop lvl fuel (outerReorderStep lvl q)
      | none => q
    | _ => q

/-- Reorder eligible inner tables past preceding `LEFT JOIN`s in a `SELECT` at `lvl`. -/
def outerReorderSelect (lvl : Nat) : Select → Select
  | q@(.mk _ _ froms _ none _ _ _) => outerReorderLoop lvl (froms.length * froms.length) q
  | q => q

/-- Apply `outerReorderSelect` to `EXISTS` subqueries in a predicate at `lvl`. -/
def outerReorderExpr (lvl : Nat) : Expr → Expr
  | .exists q => .exists (outerReorderSelect lvl q)
  | .and a b => .and (outerReorderExpr lvl a) (outerReorderExpr lvl b)
  | .or a b => .or (outerReorderExpr lvl a) (outerReorderExpr lvl b)
  | .not a => .not (outerReorderExpr lvl a)
  | e => e

def outerReorderWhere (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter.map (outerReorderExpr (lvl + 1))) grp ord off lim
  | q => q

/-- **`outerReorderExists`**: commute independent inner tables past `LEFT JOIN`s
inside `EXISTS` subqueries everywhere in a query. -/
def outerReorderExists (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) outerReorderWhere 0

/-- **`outerReorderTop`**: commute independent inner tables past `LEFT JOIN`s
at the top-level `SELECT`, or inside an unsorted derived subquery wrapped directly
in an outer projection. -/
def outerReorderTop : Query → Query
  | q@(.mk d items [.item (.derived inner)] filter none ord off lim) =>
    match inner with
    | .mk _ _ _ _ _ [] 0 none =>
      .mk d items [.item (.derived (outerReorderSelect 0 inner))] filter none ord off lim
    | _ => q
  | q => outerReorderSelect 0 q

/-! ## Output names preservation -/

theorem outerReorderStep_outputNames (lvl : Nat) (q : Select) :
    (outerReorderStep lvl q).outputNames = q.outputNames := by
  unfold outerReorderStep
  split
  · split
    · split
      · simp [Select.outputNames, itemsMapCols_names]
      · rfl
    · rfl
  · rfl

theorem outerReorderLoop_outputNames (lvl : Nat) :
    ∀ (fuel : Nat) (q : Select), (outerReorderLoop lvl fuel q).outputNames = q.outputNames
  | 0, _ => rfl
  | fuel + 1, q => by
    unfold outerReorderLoop
    split
    · split
      · rw [outerReorderLoop_outputNames lvl fuel, outerReorderStep_outputNames]
      · rfl
    · rfl

theorem outerReorderSelect_outputNames (lvl : Nat) (q : Select) :
    (outerReorderSelect lvl q).outputNames = q.outputNames := by
  unfold outerReorderSelect
  split
  · exact outerReorderLoop_outputNames lvl _ _
  · rfl

theorem outerReorderExists_outputNames (q : Query) :
    (outerReorderExists q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ q => by cases q <;> rfl) 0 q

theorem outerReorderTop_outputNames (q : Query) :
    (outerReorderTop q).outputNames = q.outputNames := by
  unfold outerReorderTop
  split
  · split <;> rfl
  · exact outerReorderSelect_outputNames 0 _

/-! ## Soundness proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

theorem preRows_outerReorderStep (db : Tables α) (S : Stack α) (q : Select) :
    (preRows db S (outerReorderStep S.length q)).Perm (preRows db S q) := by
  unfold outerReorderStep
  split
  · rename_i d items froms filter ord off lim
    split
    · rename_i pre rItems on tbl post hsplit
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨hitems, hfilter⟩ := hcond
        obtain ⟨hfroms, hrItems, hon, hpost⟩ := findOuterReorderSplit_spec S.length froms filter hsplit
        subst hfroms
        dsimp only
        let ljPos := width pre
        let ljW := rItems.length
        let rItems' := itemListMapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length rItems
        let on' := on.mapCols (some S.length) (outerRemapCol S.length ljPos ljW) (S.length + 1)
        let post' := fromsMapCols (some S.length) (outerRemapCol S.length ljPos ljW) S.length post
        have hrows := evalFroms_commute_lj_table db S pre post rItems on tbl hrItems hon hpost
        have hlen : ∀ lv ∈ evalFroms db S (pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post) [[]],
            ljPos + ljW < lv.length := by
          intro lv hlv
          have hw := evalFroms_width_eq db S (pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post)
            0 [[]] (by simp) lv hlv
          rw [width_append, width_append] at hw
          have hmidw : width [.leftJoin rItems on, .item (.table tbl)] = ljW + 1 := by
            simp [width, From.width, ljW]
          rw [hmidw] at hw
          change lv.length = 0 + (ljPos + (ljW + 1) + width post) at hw
          omega
        have hrel : ∀ lv ∈ evalFroms db S (pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post) [[]],
            MoveLeftRel S.length ljPos ljW (S.length + 1) (S ++ [lv]) (S ++ [moveLeft ljPos ljW lv]) :=
          fun lv hlv => moveLeftRel_top S ljPos ljW lv (hlen lv hlv)
        have hfilt : ∀ lv ∈ evalFroms db S (pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post) [[]],
            holdsAll db (S ++ [moveLeft ljPos ljW lv])
              (exprsMapCols (some S.length) (outerRemapCol S.length ljPos ljW) (S.length + 1) filter) =
            holdsAll db (S ++ [lv]) filter := by
          intro lv hlv
          rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
            evalValues_mapCols (moveLeftRel_spec db S.length ljPos ljW) (hrel lv hlv) .nil filter hfilter]
        have hkept := hrows.filter (fun lv => holdsAll db (S ++ [lv])
          (exprsMapCols (some S.length) (outerRemapCol S.length ljPos ljW) (S.length + 1) filter))
        rw [List.filter_map] at hkept
        have hfilt_eq :
            List.filter ((fun lv => holdsAll db (S ++ [lv])
              (exprsMapCols (some S.length) (outerRemapCol S.length ljPos ljW) (S.length + 1) filter)) ∘
              moveLeft ljPos ljW)
              (evalFroms db S (pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post) [[]]) =
            List.filter (fun lv => holdsAll db (S ++ [lv]) filter)
              (evalFroms db S (pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post) [[]]) :=
          List.filter_congr (fun lv hlv => by simp only [Function.comp_apply]; exact hfilt lv hlv)
        rw [hfilt_eq] at hkept
        have hout :
            ((List.filter (fun lv => holdsAll db (S ++ [lv])
              (exprsMapCols (some S.length) (outerRemapCol S.length ljPos ljW) (S.length + 1) filter))
              (evalFroms db S (pre ++ [.item (.table tbl), .leftJoin rItems' on'] ++ post') [[]])).map
              fun lv => evalItems db (S ++ [lv]) [lv]
                (itemsMapCols (some S.length) (outerRemapCol S.length ljPos ljW) (S.length + 1) items)).Perm
            ((List.filter (fun lv => holdsAll db (S ++ [lv]) filter)
              (evalFroms db S (pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post) [[]])).map
              fun lv => evalItems db (S ++ [lv]) [lv] items) := by
          refine (hkept.map _).trans ?_
          rw [List.map_map]
          have heq :
              List.map ((fun lv => evalItems db (S ++ [lv]) [lv]
                (itemsMapCols (some S.length) (outerRemapCol S.length ljPos ljW) (S.length + 1) items)) ∘
                moveLeft ljPos ljW)
                (List.filter (fun lv => holdsAll db (S ++ [lv]) filter)
                  (evalFroms db S (pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post) [[]])) =
              List.map (fun lv => evalItems db (S ++ [lv]) [lv] items)
                (List.filter (fun lv => holdsAll db (S ++ [lv]) filter)
                  (evalFroms db S (pre ++ [.leftJoin rItems on, .item (.table tbl)] ++ post) [[]])) := by
            apply List.map_congr_left
            intro lv hlv
            simp only [Function.comp_apply]
            have hR := hrel lv (List.mem_filter.mp hlv).1
            have hgrp : Forall2 (fun l1 l2 => MoveLeftRel S.length ljPos ljW (S.length + 1)
                ((S ++ [lv]).dropLast ++ [l1]) ((S ++ [moveLeft ljPos ljW lv]).dropLast ++ [l2]))
                [lv] [moveLeft ljPos ljW lv] :=
              .cons (by simpa [List.dropLast_concat] using hR) .nil
            exact evalItems_mapCols (moveLeftRel_spec db S.length ljPos ljW) hR hgrp items hitems
          rw [heq]
        simp only [preRows, List.map_map]
        cases d
        · simpa only [Bool.false_eq_true, ↓reduceIte, Function.comp_def] using hout
        · simpa only [↓reduceIte, Function.comp_def] using uniqueBy_id_perm hout
      · exact .refl _
    · exact .refl _
  · exact .refl _

theorem preRows_outerReorderLoop (db : Tables α) (S : Stack α) :
    ∀ (fuel : Nat) (q : Select), (preRows db S (outerReorderLoop S.length fuel q)).Perm (preRows db S q)
  | 0, _ => .refl _
  | fuel + 1, q => by
    unfold outerReorderLoop
    split
    · split
      · exact (preRows_outerReorderLoop db S fuel (outerReorderStep S.length _)).trans
          (preRows_outerReorderStep db S _)
      · exact .refl _
    · exact .refl _

theorem preRows_outerReorderSelect (db : Tables α) (S : Stack α) (q : Select) :
    (preRows db S (outerReorderSelect S.length q)).Perm (preRows db S q) := by
  unfold outerReorderSelect
  split
  · exact preRows_outerReorderLoop db S _ _
  · exact .refl _

theorem finishRows_outerReorderStep (lvl : Nat) (q : Select) (rows : List (OutRow α)) :
    finishRows (outerReorderStep lvl q) rows = finishRows q rows := by
  unfold outerReorderStep
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem finishRows_outerReorderLoop (lvl : Nat) :
    ∀ (fuel : Nat) (q : Select) (rows : List (OutRow α)),
      finishRows (outerReorderLoop lvl fuel q) rows = finishRows q rows
  | 0, _, _ => rfl
  | fuel + 1, q, rows => by
    unfold outerReorderLoop
    split
    · split
      · rw [finishRows_outerReorderLoop lvl fuel, finishRows_outerReorderStep]
      · rfl
    · rfl

theorem finishRows_outerReorderSelect (lvl : Nat) (q : Select) (rows : List (OutRow α)) :
    finishRows (outerReorderSelect lvl q) rows = finishRows q rows := by
  unfold outerReorderSelect
  split
  · exact finishRows_outerReorderLoop lvl _ _ _
  · rfl

theorem evalSelect_isEmpty_outerReorderSelect (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (outerReorderSelect S.length q)).isEmpty = (evalSelect db S q).isEmpty := by
  rw [← finishRows_preRows db S (outerReorderSelect S.length q), ← finishRows_preRows db S q,
    finishRows_outerReorderSelect]
  have hp := preRows_outerReorderSelect db S q
  cases q with
  | unionAll names a b => simp [outerReorderSelect]
  | mk d items froms filter grp ord off lim =>
    simp only [finishRows, isEmpty_window, orderRows, length_sortBy, hp.length_eq]

theorem evalExpr_outerReorderExpr (db : Tables α) (S : Stack α) :
    ∀ e : Expr, evalExpr db S [] (outerReorderExpr S.length e) = evalExpr db S [] e
  | .exists q => by
    simp only [outerReorderExpr, evalExpr, evalSelect_isEmpty_outerReorderSelect]
  | .and a b => by
    simp only [outerReorderExpr, evalExpr, evalExpr_outerReorderExpr db S a,
      evalExpr_outerReorderExpr db S b]
  | .or a b => by
    simp only [outerReorderExpr, evalExpr, evalExpr_outerReorderExpr db S a,
      evalExpr_outerReorderExpr db S b]
  | .not a => by simp only [outerReorderExpr, evalExpr, evalExpr_outerReorderExpr db S a]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .isNull _ | .isNotNull _
  | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _ | .fn _ _ | .countStar
  | .agg _ _ | .sub _ | .array _ => rfl

private theorem holdsAll_outerReorder (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (fs.map (outerReorderExpr S.length)) = holdsAll db S fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll, evalExpr_outerReorderExpr, holdsAll_outerReorder db S rest]

theorem evalSelect_outerReorderWhere (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (outerReorderWhere S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [outerReorderWhere]
    unfold evalSelect
    have hfilt : (evalFroms db S froms [[]]).filter
          (fun lv => holdsAll db (S ++ [lv]) (filter.map (outerReorderExpr (S.length + 1)))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv _
      have hlen : S.length + 1 = (S ++ [lv]).length := by simp
      rw [hlen]
      exact holdsAll_outerReorder db (S ++ [lv]) filter
    rw [hfilt]
  | .unionAll _ _ _ => rfl

/-- **`outerReorderExists_sound`**: commuting independent inner tables past `LEFT JOIN`s
inside `EXISTS` subqueries preserves `evalQuery` identically. -/
theorem outerReorderExists_sound (db : Tables α) (q : Query) :
    evalQuery db (outerReorderExists q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => evalSelect_outerReorderWhere db S q) [] q

private theorem preRows_derived_perm' (db : Tables α)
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

/-- **`outerReorderTop_preRows`**: commuting independent inner tables past `LEFT JOIN`s
at the top level preserves `preRows` up to `List.Perm`. -/
theorem outerReorderTop_preRows (db : Tables α) (q : Query) :
    List.Perm (preRows db [] (outerReorderTop q)) (preRows db [] q) := by
  unfold outerReorderTop
  split
  · rename_i d items inner filter ord off lim
    split
    · rename_i id iitems ifroms ifilter igrp _
      let inner0 : Select := .mk id iitems ifroms ifilter igrp [] 0 none
      let inner1 : Select := outerReorderSelect 0 inner0
      have hinner : (evalSelect db [] inner1).Perm (evalSelect db [] inner0) := by
        rw [← finishRows_preRows db [] inner1, ← finishRows_preRows db [] inner0]
        simp only [inner1, finishRows_outerReorderSelect]
        simp only [inner0, finishRows, window, List.drop_zero, orderRows_nil]
        exact preRows_outerReorderSelect db [] inner0
      exact preRows_derived_perm' db d items filter ord off lim hinner
    · exact .refl _
  · exact preRows_outerReorderSelect db [] _

end Soundness

end CypherLean.Sql
