import CypherLean.Sql.Traverse

/-!
# Certified Subquery Decorrelation: Semi-Join, Anti-Join, Mark-Join, Table-to-Derived, and Unnest

Five formally verified SQL subquery decorrelation and normalization passes with zero `sorry`:

1. **`subq.exists-semijoin` (`existsToSemiJoin`)**:
   Unconditionally decorrelates a correlated `EXISTS (SELECT ... FROM r WHERE r.k = outer.k AND p_r)`
   into an `INNER JOIN (SELECT DISTINCT r.k AS __sj_k FROM r WHERE p_r) d` with
   `outer.k = d.__sj_k`. Preserves outer row multiplicity unconditionally because `d` is
   deduplicated on `r.k` and SQL `=` rejects NULLs.

2. **`subq.notexists-antijoin` (`notExistsToAntiJoin`)**:
   Unconditionally decorrelates a correlated `NOT EXISTS (SELECT ... FROM r WHERE r.k = outer.k AND p_r)`
   into a `LEFT JOIN (SELECT DISTINCT r.k AS __aj_k, 1 AS __present FROM r WHERE p_r) d ON outer.k = d.__aj_k`
   with `d.__present IS NULL`. Because the marker `1` is always non-NULL, soundness holds
   unconditionally without requiring `NotNullDb` on `r.k`.

3. **`subq.mark-join` (`markJoinDecorrelate`)**:
   Calcite `LEFT MARK` join decorrelation: rewrites a correlated
   `EXISTS (SELECT ... FROM r WHERE r.k = outer.k AND p_r)` appearing inside `OR` or `CASE WHEN`
   (where ordinary semi-join fails) into a
   `LEFT JOIN (SELECT DISTINCT r.k AS __mark_k, TRUE AS __mark FROM r WHERE p_r) d ON outer.k = d.__mark_k`
   replacing the `EXISTS` predicate with `d.__mark IS NOT NULL`. Sound unconditionally.

4. **`subq.table-to-derived` (`subqTableToDerived`)**:
   Normalizes `EXISTS` / `NOT EXISTS` over a bare base table with multiple filters (local
   uncorrelated filters plus correlated filters) into a uniform derived-table semi-join shape
   `EXISTS (SELECT 1 AS _ FROM (SELECT <needed cols> FROM tbl WHERE <local>) d WHERE <corr>)`.

5. **`subq.unnest-uncollect` (`unnestCorrelateDecorrelate`)**:
   Flattens correlated `LATERAL (SELECT u.value [AS alias] FROM UNNEST(outer.arr) AS u)`
   derived tables directly into `Item.unnest outer.arr` in the enclosing `SELECT`.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Shared Helpers for Correlated `EXISTS` / `NOT EXISTS` / `MARK` Decorrelation -/

/-- Outer scope guard: references at level `lvl` stay strictly below `newPos`. -/
private def samOuterPosOk (lvl newPos : Nat) (l p : Nat) (_ : String) : Bool :=
  l != lvl || p < newPos

/-- Guard for an outer key expression inside a correlated subquery at level `lvl + 1`:
references only levels `≤ lvl`, and at level `lvl` only positions `< newPos`. -/
private def samOuterExprOk (lvl newPos : Nat) (l p : Nat) (_ : String) : Bool :=
  l ≤ lvl && (l != lvl || p < newPos)

/-- Guard for uncorrelated inner filters of a single-table subquery at level `lvl + 1`:
never references level `lvl`, and at level `lvl + 1` only references position `0`. -/
private def samInnerFilterOk (lvl : Nat) (l p : Nat) (_ : String) : Bool :=
  l != lvl && (l != lvl + 1 || p == 0)

/-- Shift levels `> lvl` down by 1 when lifting an uncorrelated inner filter from
level `lvl + 1` (inside `EXISTS`) to level `lvl` (inside a `.derived` FROM item). -/
private def samShiftDown (lvl : Nat) (l p : Nat) (c : String) : Expr :=
  if l > lvl then .col (l - 1) p c else .col l p c

/-- A matched correlated single-table `EXISTS` subquery. -/
private structure SamExistsMatch where
  tbl : String
  innerKey : String
  outerKey : Expr
  innerFilter : List Expr

/-- Match `r.k = outerKey` or `outerKey = r.k` where `r` is at `(lvl + 1, 0)` and
`outerKey` references only outer levels `≤ lvl` with positions `< newPos` at `lvl`. -/
private def samMatchCorrEq (lvl newPos : Nat) : Expr → Option (String × Expr)
  | .cmp .eq (.col l 0 k) rhs =>
    if l == lvl + 1 && rhs.allCols none (samOuterExprOk lvl newPos) 0 then
      some (k, rhs)
    else none
  | .cmp .eq lhs (.col l 0 k) =>
    if l == lvl + 1 && lhs.allCols none (samOuterExprOk lvl newPos) 0 then
      some (k, lhs)
    else none
  | _ => none

/-- Extract the first correlation equality from a subquery's `WHERE` conjuncts. -/
private def samExtractCorrEq (lvl newPos : Nat) : List Expr → Option (String × Expr × List Expr)
  | [] => none
  | e :: rest =>
    match samMatchCorrEq lvl newPos e with
    | some (k, ok) => some (k, ok, rest)
    | none =>
      match samExtractCorrEq lvl newPos rest with
      | some (k, ok, rest') => some (k, ok, e :: rest')
      | none => none

/-- Match a decorrelatable single-table `EXISTS` expression at outer level `lvl`,
width `newPos`. -/
private def samMatchCorrelatedExists (lvl newPos : Nat) : Expr → Option SamExistsMatch
  | .exists (.mk _ _ [.item (.table tbl)] subFilter none _ 0 lim') =>
    if lim' == some 0 then none
    else
      match samExtractCorrEq lvl newPos subFilter with
      | some (innerKey, outerKey, innerFilter) =>
        if exprsAllCols none (samInnerFilterOk lvl) 0 innerFilter then
          some { tbl, innerKey, outerKey, innerFilter }
        else none
      | none => none
  | _ => none

section SharedSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem sam_isEmpty_map {β γ : Type} (f : β → γ) :
    ∀ (xs : List β), (xs.map f).isEmpty = xs.isEmpty
  | [] => rfl
  | _ :: _ => rfl

private theorem sam_uniqueBy_isEmpty {β γ : Type} [DecidableEq β] (f : γ → β) :
    ∀ (xs : List γ), (uniqueBy f xs).isEmpty = xs.isEmpty
  | [] => rfl
  | x :: xs => by
    simp only [uniqueBy, List.isEmpty_cons]
    split
    · rename_i hany
      cases xs with
      | nil => simp at hany
      | cons y ys =>
        rw [sam_uniqueBy_isEmpty f (y :: ys)]
        rfl
    · rfl

private theorem sam_insertBy_isEmpty {β : Type} (cmp : β → β → Bool) (x : β) :
    ∀ (ys : List β), (insertBy cmp x ys).isEmpty = false
  | [] => rfl
  | _ :: _ => by simp only [insertBy]; split <;> rfl

private theorem sam_foldl_insertBy_isEmpty {β : Type} (cmp : β → β → Bool) :
    ∀ (xs acc : List β),
      (xs.foldl (fun acc x => insertBy cmp x acc) acc).isEmpty = (acc.isEmpty && xs.isEmpty)
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, sam_foldl_insertBy_isEmpty cmp xs, sam_insertBy_isEmpty]
    simp

private theorem sam_sortBy_isEmpty {β : Type} (cmp : β → β → Bool) (xs : List β) :
    (sortBy cmp xs).isEmpty = xs.isEmpty := by
  unfold sortBy
  rw [sam_foldl_insertBy_isEmpty]
  simp

private theorem sam_window_zero_isEmpty {β : Type} (lim : Option Nat) (rows : List β) :
    (window 0 lim rows).isEmpty = (lim == some 0 || rows.isEmpty) := by
  unfold window
  cases lim with
  | none => simp
  | some n =>
    cases n with
    | zero => simp
    | succ _ =>
      cases rows with
      | nil => simp
      | cons _ _ => simp

private theorem sam_evalSelect_singleTable_isEmpty (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (tbl : String) (subFilter : List Expr)
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (lim : Option Nat)
    (hlim : lim ≠ some 0) :
    (evalSelect db S (.mk d items [.item (.table tbl)] subFilter none ord 0 lim)).isEmpty =
      ((db tbl).filter fun r => holdsAll db (S ++ [[r]]) subFilter).isEmpty := by
  unfold evalSelect
  rw [sam_window_zero_isEmpty]
  have hlimF : (lim == some 0) = false := beq_false_of_ne hlim
  rw [hlimF, Bool.false_or]
  unfold orderRows
  rw [sam_sortBy_isEmpty]
  have hdis : (if d then uniqueBy id ((List.map (fun lv => (lv, [lv]))
      ((evalFroms db S [.item (.table tbl)] [[]]).filter fun lv => holdsAll db (S ++ [lv]) subFilter)).map
      fun p => evalItems db (S ++ [p.1]) p.2 items)
      else ((List.map (fun lv => (lv, [lv]))
      ((evalFroms db S [.item (.table tbl)] [[]]).filter fun lv => holdsAll db (S ++ [lv]) subFilter)).map
      fun p => evalItems db (S ++ [p.1]) p.2 items)).isEmpty =
      ((evalFroms db S [.item (.table tbl)] [[]]).filter fun lv => holdsAll db (S ++ [lv]) subFilter).isEmpty := by
    cases d <;> simp only [↓reduceIte, Bool.false_eq_true, sam_uniqueBy_isEmpty, sam_isEmpty_map]
  rw [hdis]
  simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.filter_map, sam_isEmpty_map]
  rfl

private theorem sam_filter_length_le_one_of_nodup {β : Type} (P : β → Bool) :
    ∀ (xs : List β), xs.Nodup →
      (∀ a ∈ xs, ∀ b ∈ xs, P a = true → P b = true → a = b) →
      (xs.filter P).length ≤ 1
  | [], _, _ => by simp
  | x :: xs, hnd, hsame => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hPx : P x with
    | false =>
      exact sam_filter_length_le_one_of_nodup P xs hnd.2
        (fun a ha b hb hPa hPb => hsame a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hPa hPb)
    | true =>
      have hnil : xs.filter P = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy hPy
        exact hnd.1 (hsame x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) hPx hPy ▸ hy)
      simp [hnil]

private theorem sam_list_filter_eq_flatMap {β : Type} (xs : List β) (p : β → Bool) :
    xs.filter p = xs.flatMap fun x => if p x then [x] else [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.flatMap_cons, ih]
    split <;> simp

private theorem samOuterPosOkSpec (db : Tables α) (lvl newPos : Nat)
    (S : Stack α) (lv : Level α) (r : Row α)
    (hS : S.length = lvl) (hlv : lv.length = newPos) :
    MapColsSpec db none (samOuterPosOk lvl newPos) Expr.col
      (fun _ S1 S2 => ∃ ext : Stack α,
        S1 = S ++ (lv :: ext) ∧ S2 = S ++ ((lv ++ [r]) :: ext)) :=
  MapColsSpec.of_col
    (fun _ _ _ lv' ⟨ext, h1, h2⟩ _ =>
      ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
    (fun _ _ _ _ h => by simp at h)
    (fun _ S1 S2 l pos c ⟨ext, h1, h2⟩ hp => by
      subst h1; subst h2
      simp only [samOuterPosOk, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hp
      simp only [lookupCol]
      by_cases hlt : l < S.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · have hle : S.length ≤ l := by omega
        rw [List.getElem?_append_right hle, List.getElem?_append_right hle]
        by_cases heq : l = lvl
        · subst heq
          have hpos : pos < newPos := by rcases hp with h | h; exact absurd rfl h; exact h
          simp only [hS, Nat.sub_self, List.getElem?_cons_zero]
          rw [List.getElem?_append_left (by omega)]
        · have hsub : l - S.length = (l - S.length - 1) + 1 := by omega
          rw [hsub]
          simp)

private theorem samOuterExpr_eq_at_sub (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α)
    (e : Expr) (he : e.allCols none (samOuterExprOk S.length lv.length) 0 = true) :
    evalExpr db (S ++ [lv, [r]]) [] e = evalExpr db (S ++ [lv]) [] e := by
  refine evalExpr_allCols_congr
    (R := fun _ T1 T2 => ∃ ext : Stack α, T1 = S ++ [lv] ++ ext ∧ T2 = S ++ [lv, [r]] ++ ext)
    (fun _ _ _ lv' ⟨ext, h1, h2⟩ =>
      ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
    (fun _ _ _ _ h => by simp at h)
    (fun _ T1 T2 l pos c ⟨ext, h1, h2⟩ hp => by
      subst h1; subst h2
      simp only [samOuterExprOk, Bool.and_eq_true, decide_eq_true_eq] at hp
      simp only [lookupCol]
      by_cases hlt : l < S.length
      · rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · have heq : l = S.length := by omega
        subst heq
        rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
        simp)
    ⟨[], by simp, by simp⟩ .nil e he

private theorem samOuterExpr_eq_at_ext (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α)
    (e : Expr) (he : e.allCols none (samOuterExprOk S.length lv.length) 0 = true) :
    evalExpr db (S ++ [lv ++ [r]]) [] e = evalExpr db (S ++ [lv]) [] e := by
  have hpos : e.allCols none (samOuterPosOk S.length lv.length) 0 = true := by
    exact samOuterExprOk_imp_outerPosOk e he
  simpa only [e.mapCols_id none 0] using
    evalExpr_mapCols (samOuterPosOkSpec db S.length lv.length S lv r rfl rfl)
      ⟨[], rfl, rfl⟩ .nil e hpos
where
  samOuterExprOk_imp_outerPosOk : ∀ e : Expr,
      e.allCols none (samOuterExprOk S.length lv.length) 0 = true →
      e.allCols none (samOuterPosOk S.length lv.length) 0 = true := by
    intro e he
    refine sam_allCols_mono (fun l p c h => by
      simp only [samOuterExprOk, Bool.and_eq_true] at h; exact h.2) e he
  sam_allCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ e : Expr, e.allCols none p 0 = true → e.allCols none q 0 = true
    | .col l pos c, h => himp l pos c h
    | .lit _, _ | .countStar, _ => rfl
    | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
      simp only [Expr.allCols, Bool.and_eq_true] at h ⊢
      exact ⟨sam_allCols_mono himp a h.1, sam_allCols_mono himp b h.2⟩
    | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h | .agg _ a, h =>
      sam_allCols_mono himp a h
    | .caseWhen arms d, h => by
      simp only [Expr.allCols, Bool.and_eq_true] at h ⊢
      exact ⟨sam_armsAllCols_mono himp arms h.1, sam_allCols_mono himp d h.2⟩
    | .array xs, h | .fn _ xs, h => sam_exprsAllCols_mono himp xs h
    | .exists s, h | .sub s, h => sam_selectAllCols_mono himp s h
  sam_armsAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ arms : List (Expr × Expr), armsAllCols none p 0 arms = true → armsAllCols none q 0 arms = true
    | [], _ => rfl
    | (c, v) :: rest, h => by
      simp only [armsAllCols, Bool.and_eq_true] at h ⊢
      exact ⟨⟨sam_allCols_mono himp c h.1.1, sam_allCols_mono himp v h.1.2⟩,
        sam_armsAllCols_mono himp rest h.2⟩
  sam_exprsAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ xs : List Expr, exprsAllCols none p 0 xs = true → exprsAllCols none q 0 xs = true
    | [], _ => rfl
    | e :: rest, h => by
      simp only [exprsAllCols, Bool.and_eq_true] at h ⊢
      exact ⟨sam_allCols_mono himp e h.1, sam_exprsAllCols_mono himp rest h.2⟩
  sam_exprListsAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ xss : List (List Expr), exprListsAllCols none p 0 xss = true → exprListsAllCols none q 0 xss = true
    | [], _ => rfl
    | xs :: rest, h => by
      simp only [exprListsAllCols, Bool.and_eq_true] at h ⊢
      exact ⟨sam_exprsAllCols_mono himp xs h.1, sam_exprListsAllCols_mono himp rest h.2⟩
  sam_namedExprsAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ xs : List (String × Expr), namedExprsAllCols none p 0 xs = true → namedExprsAllCols none q 0 xs = true
    | [], _ => rfl
    | (_, e) :: rest, h => by
      simp only [namedExprsAllCols, Bool.and_eq_true] at h ⊢
      exact ⟨sam_allCols_mono himp e h.1, sam_namedExprsAllCols_mono himp rest h.2⟩
  sam_keyFiltersAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ kf : List (Nat × Expr), keyFiltersAllCols none p 0 kf = true → keyFiltersAllCols none q 0 kf = true
    | [], _ => rfl
    | (_, e) :: rest, h => by
      simp only [keyFiltersAllCols, Bool.and_eq_true] at h ⊢
      exact ⟨sam_allCols_mono himp e h.1, sam_keyFiltersAllCols_mono himp rest h.2⟩
  sam_itemsAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ its : List (Expr × String), itemsAllCols none p 0 its = true → itemsAllCols none q 0 its = true
    | [], _ => rfl
    | (e, _) :: rest, h => by
      simp only [itemsAllCols, Bool.and_eq_true] at h ⊢
      exact ⟨sam_allCols_mono himp e h.1, sam_itemsAllCols_mono himp rest h.2⟩
  sam_itemAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ it : Item, it.allCols none p 0 = true → it.allCols none q 0 = true
    | .table _, _ | .windowAgg .., _ => rfl
    | .derived s, h => by
      simp only [Item.allCols, Bool.false_or] at h ⊢
      exact sam_selectAllCols_mono himp s h
    | .lateral s, h => sam_selectAllCols_mono himp s h
    | .unnest e, h => sam_allCols_mono himp e h
    | .reach _ _ _ _ _ sk, h | .minDepthReach _ _ _ _ _ sk, h => sam_exprsAllCols_mono himp sk h
    | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf, h => by
      simp only [Item.allCols, nextDepth, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨sam_exprsAllCols_mono himp sk h.1.1.1, sam_namedExprsAllCols_mono himp sc h.1.1.2⟩,
        sam_exprListsAllCols_mono himp prior h.1.2⟩, sam_keyFiltersAllCols_mono himp kf h.2⟩
    | .magicRecTrail seed _ _ _ _ _ _ _ _ kf, h => by
      simp [Item.allCols] at h ⊢
      exact ⟨sam_selectAllCols_mono himp seed h.1, sam_keyFiltersAllCols_mono himp kf h.2⟩
  sam_itemListAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ is : List Item, itemListAllCols none p 0 is = true → itemListAllCols none q 0 is = true
    | [], _ => rfl
    | i :: rest, h => by
      simp only [itemListAllCols, Bool.and_eq_true] at h ⊢
      exact ⟨sam_itemAllCols_mono himp i h.1, sam_itemListAllCols_mono himp rest h.2⟩
  sam_fromsAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ fs : List From, fromsAllCols none p 0 fs = true → fromsAllCols none q 0 fs = true
    | [], _ => rfl
    | .item i :: rest, h => by
      simp only [fromsAllCols, Bool.and_eq_true] at h ⊢
      exact ⟨sam_itemAllCols_mono himp i h.1, sam_fromsAllCols_mono himp rest h.2⟩
    | .leftJoin is on :: rest, h => by
      simp only [fromsAllCols, nextDepth, Bool.and_eq_true] at h ⊢
      exact ⟨⟨sam_itemListAllCols_mono himp is h.1.1, sam_allCols_mono himp on h.1.2⟩,
        sam_fromsAllCols_mono himp rest h.2⟩
  sam_optExprsAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ opt : Option (List Expr), optExprsAllCols none p 0 opt = true → optExprsAllCols none q 0 opt = true
    | none, _ => rfl
    | some ks, h => sam_exprsAllCols_mono himp ks h
  sam_selectAllCols_mono {p q : Nat → Nat → String → Bool}
      (himp : ∀ l pos c, p l pos c = true → q l pos c = true) :
      ∀ s : Select, s.allCols none p 0 = true → s.allCols none q 0 = true
    | .mk _ items froms filter grp _ _ _, h => by
      simp [Select.allCols, nextDepth] at h ⊢
      exact ⟨⟨⟨sam_itemsAllCols_mono himp items h.1.1.1, sam_fromsAllCols_mono himp froms h.1.1.2⟩,
        sam_exprsAllCols_mono himp filter h.1.2⟩, sam_optExprsAllCols_mono himp grp h.2⟩
    | .unionAll _ a b, h => by
      simp only [Select.allCols, Bool.and_eq_true] at h ⊢
      exact ⟨sam_selectAllCols_mono himp a h.1, sam_selectAllCols_mono himp b h.2⟩

/-- Soundness of `samShiftDown`: maps stack `S ++ (lv :: [r] :: ext)` to `S ++ ([r] :: ext)`. -/
private theorem samShiftDownSpec (db : Tables α) (lvl : Nat)
    (S : Stack α) (lv : Level α) (r : Row α) (hS : S.length = lvl) :
    MapColsSpec db none (samInnerFilterOk lvl) (samShiftDown lvl)
      (fun _ S1 S2 => ∃ ext : Stack α,
        S1 = S ++ (lv :: [r] :: ext) ∧ S2 = S ++ ([r] :: ext)) where
  push _ _ _ lv' hR _ := by
    rcases hR with ⟨ext, h1, h2⟩
    exact ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩
  onStop _ _ _ _ h := by simp at h
  onCol _ S1 S2 _ _ l pos c hR _ hp := by
    rcases hR with ⟨ext, h1, h2⟩
    subst h1; subst h2
    simp only [samInnerFilterOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
    simp only [samShiftDown]
    by_cases hgt : l > lvl
    · rw [if_pos hgt]
      simp only [evalExpr, lookupCol]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have hsub : l - S.length = (l - 1 - S.length) + 1 := by omega
      rw [hsub]
      simp
    · rw [if_neg hgt]
      have hlt : l < S.length := by have := hp.1; omega
      simp only [evalExpr, lookupCol]
      rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]

private theorem samMatchCorrEq_spec (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α)
    (e : Expr) (k : String) (ok : Expr)
    (hm : samMatchCorrEq S.length lv.length e = some (k, ok)) :
    ok.allCols none (samOuterExprOk S.length lv.length) 0 = true ∧
    isTrue (evalExpr db (S ++ [lv, [r]]) [] e) =
      isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] ok) (r k)) := by
  have hlookup : ∀ c : String, evalExpr db (S ++ [lv, [r]]) [] (.col (S.length + 1) 0 c) = r c := by
    intro c
    simp only [evalExpr, lookupCol]
    rw [List.getElem?_append_right (by omega)]
    have hsub : S.length + 1 - S.length = 1 := by omega
    rw [hsub]
    simp
  cases e with
  | cmp op a b =>
    cases op with
    | eq =>
      cases a with
      | col l1 p1 c1 =>
        cases p1 with
        | zero =>
          cases b with
          | col l2 p2 c2 =>
            cases p2 with
            | zero =>
              simp only [samMatchCorrEq] at hm
              split at hm
              · rename_i hcond
                cases hm
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨rfl, hok⟩ := hcond
                refine ⟨hok, ?_⟩
                change isTrue (cmpCell .eq (evalExpr db (S ++ [lv, [r]]) [] (.col (S.length + 1) 0 k)) (evalExpr db (S ++ [lv, [r]]) [] _)) = _; rw [hlookup k, samOuterExpr_eq_at_sub db S lv r _ hok, cmpCell_eq_comm]
              · cases hm
            | succ p2' =>
              simp only [samMatchCorrEq] at hm
              split at hm
              · rename_i hcond
                cases hm
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨rfl, hok⟩ := hcond
                refine ⟨hok, ?_⟩
                change isTrue (cmpCell .eq (evalExpr db (S ++ [lv, [r]]) [] (.col (S.length + 1) 0 k)) (evalExpr db (S ++ [lv, [r]]) [] _)) = _; rw [hlookup k, samOuterExpr_eq_at_sub db S lv r _ hok, cmpCell_eq_comm]
              · cases hm
          | _ =>
            simp only [samMatchCorrEq] at hm
            split at hm
            · rename_i hcond
              cases hm
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨rfl, hok⟩ := hcond
              refine ⟨hok, ?_⟩
              change isTrue (cmpCell .eq (evalExpr db (S ++ [lv, [r]]) [] (.col (S.length + 1) 0 k)) (evalExpr db (S ++ [lv, [r]]) [] _)) = _; rw [hlookup k, samOuterExpr_eq_at_sub db S lv r _ hok, cmpCell_eq_comm]
            · cases hm
        | succ p1' =>
          cases b with
          | col l2 p2 c2 =>
            cases p2 with
            | zero =>
              simp only [samMatchCorrEq] at hm
              split at hm
              · rename_i hcond
                cases hm
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                obtain ⟨rfl, hok⟩ := hcond
                refine ⟨hok, ?_⟩
                change isTrue (cmpCell .eq (evalExpr db (S ++ [lv, [r]]) [] _) (evalExpr db (S ++ [lv, [r]]) [] (.col (S.length + 1) 0 k))) = _; rw [hlookup k, samOuterExpr_eq_at_sub db S lv r _ hok]
              · cases hm
            | succ _ => simp [samMatchCorrEq] at hm
          | _ => simp [samMatchCorrEq] at hm
      | _ =>
        cases b with
        | col l2 p2 c2 =>
          cases p2 with
          | zero =>
            simp only [samMatchCorrEq] at hm
            split at hm
            · rename_i hcond
              cases hm
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              obtain ⟨rfl, hok⟩ := hcond
              refine ⟨hok, ?_⟩
              change isTrue (cmpCell .eq (evalExpr db (S ++ [lv, [r]]) [] _) (evalExpr db (S ++ [lv, [r]]) [] (.col (S.length + 1) 0 k))) = _; rw [hlookup k, samOuterExpr_eq_at_sub db S lv r _ hok]
            · cases hm
          | succ _ => simp [samMatchCorrEq] at hm
        | _ => simp [samMatchCorrEq] at hm
    | ne | lt | le | gt | ge => simp [samMatchCorrEq] at hm
  | _ => simp [samMatchCorrEq] at hm

private theorem samExtractCorrEq_spec (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α) :
    ∀ (subFilter : List Expr) (k : String) (ok : Expr) (innerFilter : List Expr),
      samExtractCorrEq S.length lv.length subFilter = some (k, ok, innerFilter) →
      ok.allCols none (samOuterExprOk S.length lv.length) 0 = true ∧
      holdsAll db (S ++ [lv, [r]]) subFilter =
        (isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] ok) (r k)) &&
         holdsAll db (S ++ [lv, [r]]) innerFilter)
  | [], _, _, _, h => by simp [samExtractCorrEq] at h
  | e :: rest, k, ok, innerFilter, h => by
    simp only [samExtractCorrEq] at h
    cases hm : samMatchCorrEq S.length lv.length e with
    | some p =>
      rw [hm] at h
      rcases p with ⟨k', ok'⟩
      cases h
      obtain ⟨hok, heq⟩ := samMatchCorrEq_spec db S lv r e k ok hm
      exact ⟨hok, by simp [holdsAll, heq]⟩
    | none =>
      rw [hm] at h
      cases he : samExtractCorrEq S.length lv.length rest with
      | none => rw [he] at h; cases h
      | some res =>
        rw [he] at h
        rcases res with ⟨k', ok', rf'⟩
        cases h
        obtain ⟨hok, hhold⟩ := samExtractCorrEq_spec db S lv r rest k ok rf' he
        refine ⟨hok, ?_⟩
        simp only [holdsAll, hhold]
        cases isTrue (evalExpr db (S ++ [lv, [r]]) [] e) <;>
          cases isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] ok) (r k)) <;> rfl

/-- Core semantic characterization of a matched correlated `EXISTS`:
`isTrue (evalExpr db (S ++ [lv]) [] e)` is true iff there exists a row `r ∈ db m.tbl`
satisfying the shifted inner filter `innerFilter'` at `S ++ [[r]]` whose key `r m.innerKey`
equals `evalExpr db (S ++ [lv]) [] m.outerKey` (with SQL non-null equality). -/
private theorem samMatchCorrelatedExists_spec (db : Tables α) (S : Stack α) (lv : Level α)
    (e : Expr) (m : SamExistsMatch)
    (hm : samMatchCorrelatedExists S.length lv.length e = some m) :
    m.outerKey.allCols none (samOuterExprOk S.length lv.length) 0 = true ∧
    exprsAllCols none (samInnerFilterOk S.length) 0 m.innerFilter = true ∧
    evalExpr db (S ++ [lv]) [] e =
      some (Scalar.ofBool
        (((db m.tbl).filter fun r =>
          isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (r m.innerKey)) &&
          holdsAll db (S ++ [[r]]) (exprsMapCols none (samShiftDown S.length) 0 m.innerFilter)).isEmpty == false)) := by
  unfold samMatchCorrelatedExists at hm
  split at hm
  · rename_i d' subItems tbl subFilter subOrd lim'
    by_cases hlim0 : lim' = some 0
    · simp [hlim0] at hm
    · have hlim0F : (lim' == some 0) = false := beq_false_of_ne hlim0
      simp only [hlim0F, Bool.false_eq_true, ↓reduceIte] at hm
      cases hex : samExtractCorrEq S.length lv.length subFilter with
      | none => rw [hex] at hm; cases hm
      | some res =>
        rw [hex] at hm
        rcases res with ⟨innerKey, outerKey, innerFilter⟩
        dsimp only at hm
        split at hm
        · rename_i hInnerOk
          cases hm
          have hok : outerKey.allCols none (samOuterExprOk S.length lv.length) 0 = true :=
            (samExtractCorrEq_spec db S lv nullRow subFilter innerKey outerKey innerFilter hex).1
          refine ⟨hok, hInnerOk, ?_⟩
          simp only [evalExpr]
          congr 1; congr 1
          rw [sam_evalSelect_singleTable_isEmpty db (S ++ [lv]) d' subItems tbl subFilter subOrd lim' hlim0]
          have hfilt : ((db tbl).filter fun r => holdsAll db ((S ++ [lv]) ++ [[r]]) subFilter) =
              ((db tbl).filter fun r =>
                isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] outerKey) (r innerKey)) &&
                holdsAll db (S ++ [[r]]) (exprsMapCols none (samShiftDown S.length) 0 innerFilter)) := by
            apply List.filter_congr
            intro r _
            have h1 := (samExtractCorrEq_spec db S lv r subFilter innerKey outerKey innerFilter hex).2
            rw [List.append_assoc]
            change holdsAll db (S ++ [lv, [r]]) subFilter = _
            rw [h1]
            congr 1
            rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
            have hshift : evalValues db (S ++ [[r]]) [] (exprsMapCols none (samShiftDown S.length) 0 innerFilter) =
                evalValues db (S ++ [lv, [r]]) [] innerFilter :=
              evalValues_mapCols (samShiftDownSpec db S.length S lv r rfl) ⟨[], rfl, rfl⟩ .nil innerFilter hInnerOk
            rw [hshift]
          rw [hfilt]
          cases ((db tbl).filter fun r =>
            isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] outerKey) (r innerKey)) &&
            holdsAll db (S ++ [[r]]) (exprsMapCols none (samShiftDown S.length) 0 innerFilter)).isEmpty <;> rfl
        · cases hm
  · cases hm

end SharedSound

/-! ## Component 1: `subq.exists-semijoin` (`existsToSemiJoin`) -/

/-- Extract the first decorrelatable `EXISTS` conjunct from `filter`. -/
private def samExtractExists (lvl newPos : Nat) : List Expr → Option (SamExistsMatch × List Expr)
  | [] => none
  | e :: rest =>
    match samMatchCorrelatedExists lvl newPos e with
    | some m => some (m, rest)
    | none =>
      match samExtractExists lvl newPos rest with
      | some (m, rest') => some (m, e :: rest')
      | none => none

/-- Decorrelate one `EXISTS` conjunct in a `Select` into an `INNER JOIN` against a
`SELECT DISTINCT` derived table. -/
private def samExistsToSemiJoinSelect (lvl : Nat) : Select → Select
  | q@(.mk dis items froms filter none ord off lim) =>
    let newPos := width froms
    match samExtractExists lvl newPos filter with
    | some (m, restFilter) =>
      if itemsAllCols none (samOuterPosOk lvl newPos) 0 items &&
         exprsAllCols none (samOuterPosOk lvl newPos) 0 restFilter then
        let innerFilter' := exprsMapCols none (samShiftDown lvl) 0 m.innerFilter
        let derivedSub : Select :=
          .mk true [(.col lvl 0 m.innerKey, "__sj_k")] [.item (.table m.tbl)]
            innerFilter' none [] 0 none
        let froms' := froms ++ [.item (.derived derivedSub)]
        let filter' := restFilter ++ [.cmp .eq m.outerKey (.col lvl newPos "__sj_k")]
        .mk dis items froms' filter' none ord off lim
      else q
    | none => q
  | q => q

/-- **`subq.exists-semijoin`**: Certified decorrelation of correlated `EXISTS` into an
`INNER JOIN` against a `SELECT DISTINCT` derived table. -/
def existsToSemiJoin (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) samExistsToSemiJoinSelect 0

private theorem samExistsToSemiJoinSelect_outputNames (lvl : Nat) (q : Select) :
    (samExistsToSemiJoinSelect lvl q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk dis items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      simp only [samExistsToSemiJoinSelect]
      cases samExtractExists lvl (width froms) filter with
      | none => rfl
      | some res =>
        rcases res with ⟨m, restFilter⟩
        dsimp only
        split <;> rfl

theorem existsToSemiJoin_outputNames (q : Query) :
    (existsToSemiJoin q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ samExistsToSemiJoinSelect_outputNames 0 q

section ExistsToSemiJoinSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem samExtractExists_holdsAll (lvl newPos : Nat)
    (db : Tables α) (T : Stack α) :
    ∀ (filter : List Expr) (m : SamExistsMatch) (restFilter : List Expr),
      samExtractExists lvl newPos filter = some (m, restFilter) →
      ∃ e, samMatchCorrelatedExists lvl newPos e = some m ∧
        holdsAll db T filter = (holdsAll db T restFilter && isTrue (evalExpr db T [] e))
  | [], _, _, h => by simp [samExtractExists] at h
  | e :: rest, m, restFilter, h => by
    simp only [samExtractExists] at h
    cases hm : samMatchCorrelatedExists lvl newPos e with
    | some m' =>
      rw [hm] at h
      cases h
      exact ⟨e, hm, by simp [holdsAll, Bool.and_comm]⟩
    | none =>
      rw [hm] at h
      cases he : samExtractExists lvl newPos rest with
      | none => rw [he] at h; cases h
      | some res =>
        rw [he] at h
        rcases res with ⟨m', rf'⟩
        cases h
        obtain ⟨e0, hm0, hhold⟩ := samExtractExists_holdsAll lvl newPos db T rest m rf' he
        exact ⟨e0, hm0, by simp only [holdsAll, hhold, Bool.and_assoc]⟩

private theorem samExistsToSemiJoinSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (samExistsToSemiJoinSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk dis items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      simp only [samExistsToSemiJoinSelect]
      cases hex : samExtractExists S.length (width froms) filter with
      | none => rfl
      | some res =>
        rcases res with ⟨m, restFilter⟩
        dsimp only
        split
        · rename_i hguard
          simp only [Bool.and_eq_true] at hguard
          obtain ⟨hItemsOk, hRestOk⟩ := hguard
          let innerFilter' := exprsMapCols none (samShiftDown S.length) 0 m.innerFilter
          let derivedSub : Select :=
            .mk true [(.col S.length 0 m.innerKey, "__sj_k")] [.item (.table m.tbl)]
              innerFilter' none [] 0 none
          unfold evalSelect
          apply congrArg (fun out => window off lim (orderRows ord (if dis then uniqueBy id out else out)))
          rw [evalFroms_append]
          simp only [evalFroms, evalItem]
          have hFromLen : ∀ lv ∈ evalFroms db S froms [[]], lv.length = width froms := by
            intro lv hlv
            have := evalFroms_width_eq db S froms 0 [[]] (fun _ h => by simp at h; simp [h]) lv hlv
            simpa using this
          have hDerivedRows :
              evalSelect db S derivedSub =
                uniqueBy id (((db m.tbl).filter fun r => holdsAll db (S ++ [[r]]) innerFilter').map
                  fun r => [("__sj_k", r m.innerKey)]) := by
            change evalSelect db S (.mk true [(.col S.length 0 m.innerKey, "__sj_k")]
              [.item (.table m.tbl)] innerFilter' none [] 0 none) = _
            unfold evalSelect
            simp only [window, List.drop_zero, orderRows_nil, ↓reduceIte,
              evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.nil_append, List.filter_map, List.map_map]
            congr 1
            apply List.map_congr_left
            intro r _
            simp only [Function.comp, evalItems, evalExpr, lookupCol]
            rw [List.getElem?_append_right (Nat.le_refl _)]
            simp
          have hKept : Forall2
              (fun lv2 lv1 => ∃ r, lv2 = lv1 ++ [r] ∧ lv1.length = width froms)
              (((evalFroms db S froms [[]]).flatMap fun lv =>
                  ((evalSelect db S derivedSub).map lookupCell).map fun r => lv ++ [r]).filter
                fun lv' => holdsAll db (S ++ [lv'])
                  (restFilter ++ [.cmp .eq m.outerKey (.col S.length (width froms) "__sj_k")]))
              ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
            rw [List.filter_flatMap, sam_list_filter_eq_flatMap]
            refine Forall2.flatMap_same fun lv hlv => ?_
            have hlvLen : lv.length = width froms := hFromLen lv hlv
            obtain ⟨e0, hMatch0, hHoldsLv⟩ :=
              samExtractExists_holdsAll S.length (width froms) db (S ++ [lv]) filter m restFilter hex
            obtain ⟨hok, _, hExVal⟩ :=
              samMatchCorrelatedExists_spec db S lv e0 m (hlvLen ▸ hMatch0)
            have hExTrue : isTrue (evalExpr db (S ++ [lv]) [] e0) =
                !((db m.tbl).filter fun r =>
                  isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (r m.innerKey)) &&
                  holdsAll db (S ++ [[r]]) innerFilter').isEmpty := by
              rw [hExVal, isTrue_ofBool]
              cases ((db m.tbl).filter fun r =>
                isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (r m.innerKey)) &&
                holdsAll db (S ++ [[r]]) innerFilter').isEmpty <;> rfl
            rw [hHoldsLv, hExTrue, List.map_map, List.filter_map]
            have hPredEq : ∀ row ∈ evalSelect db S derivedSub,
                holdsAll db (S ++ [lv ++ [lookupCell row]])
                  (restFilter ++ [.cmp .eq m.outerKey (.col S.length (width froms) "__sj_k")]) =
                (holdsAll db (S ++ [lv]) restFilter &&
                 isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (lookupCell row "__sj_k"))) := by
              intro row _
              rw [holdsAll_append, holdsAll_single, holdsAll_eq_evalValues, holdsAll_eq_evalValues]
              have hRestEq : evalValues db (S ++ [lv ++ [lookupCell row]]) [] restFilter =
                  evalValues db (S ++ [lv]) [] restFilter := by
                simpa only [exprsMapCols_id none 0 restFilter] using
                  evalValues_mapCols (samOuterPosOkSpec db S.length (width froms) S lv (lookupCell row) rfl hlvLen)
                    ⟨[], rfl, rfl⟩ .nil restFilter hRestOk
              have hOkEq : evalExpr db (S ++ [lv ++ [lookupCell row]]) [] m.outerKey =
                  evalExpr db (S ++ [lv]) [] m.outerKey :=
                samOuterExpr_eq_at_ext db S lv (lookupCell row) m.outerKey hok
              have hColEq : evalExpr db (S ++ [lv ++ [lookupCell row]]) [] (.col S.length (width froms) "__sj_k") =
                  lookupCell row "__sj_k" := by
                simp only [evalExpr, lookupCol]
                rw [List.getElem?_append_right (Nat.le_refl _)]
                simp only [Nat.sub_self, List.getElem?_cons_zero]
                rw [List.getElem?_append_right (by omega)]
                simp [hlvLen]
              rw [hRestEq, evalExpr, hOkEq, hColEq]
            have hFiltEq : ((evalSelect db S derivedSub).filter
                ((fun lv' => holdsAll db (S ++ [lv'])
                  (restFilter ++ [.cmp .eq m.outerKey (.col S.length (width froms) "__sj_k")])) ∘
                  ((fun r => lv ++ [r]) ∘ lookupCell))) =
                ((evalSelect db S derivedSub).filter fun row =>
                  holdsAll db (S ++ [lv]) restFilter &&
                  isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (lookupCell row "__sj_k"))) :=
              List.filter_congr fun row hrow => hPredEq row hrow
            rw [hFiltEq]
            cases hRest : holdsAll db (S ++ [lv]) restFilter with
            | false =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have hnil : ((evalSelect db S derivedSub).filter fun _ => false) = [] := by
                apply List.filter_eq_nil_iff.mpr; intro _ _; simp
              rw [hnil]; exact .nil
            | true =>
              simp only [Bool.true_and]
              let P := fun row : OutRow α =>
                isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (lookupCell row "__sj_k"))
              have hNodup : (evalSelect db S derivedSub).Nodup := by
                rw [hDerivedRows]; exact uniqueBy_id_nodup _
              have hForm : ∀ row ∈ evalSelect db S derivedSub, ∃ v, row = [("__sj_k", v)] := by
                intro row hrow
                rw [hDerivedRows, mem_uniqueBy_id, List.mem_map] at hrow
                obtain ⟨r, _, rfl⟩ := hrow
                exact ⟨r m.innerKey, rfl⟩
              have hLenLe1 : ((evalSelect db S derivedSub).filter P).length ≤ 1 := by
                refine sam_filter_length_le_one_of_nodup P (evalSelect db S derivedSub) hNodup ?_
                intro a ha b hb hPa hPb
                obtain ⟨va, rfl⟩ := hForm a ha
                obtain ⟨vb, rfl⟩ := hForm b hb
                simp only [P, lookupCell, beq_self_eq_true, List.find?_cons_of_pos] at hPa hPb
                obtain ⟨xa, hova, hva⟩ := (isTrue_cmpCell_eq_iff _ _).mp hPa
                obtain ⟨xb, hovb, hvb⟩ := (isTrue_cmpCell_eq_iff _ _).mp hPb
                rw [hva, hvb, ← hova, ← hovb]
              have hEmptyIff :
                  ((evalSelect db S derivedSub).filter P).isEmpty =
                  ((db m.tbl).filter fun r =>
                    isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (r m.innerKey)) &&
                    holdsAll db (S ++ [[r]]) innerFilter').isEmpty := by
                apply Bool.eq_iff_iff.mpr
                simp only [List.isEmpty_iff, List.filter_eq_nil_iff]
                constructor
                · intro h r hr hcond
                  simp only [Bool.and_eq_true] at hcond
                  have hmem : [("__sj_k", r m.innerKey)] ∈ evalSelect db S derivedSub := by
                    rw [hDerivedRows, mem_uniqueBy_id, List.mem_map]
                    exact ⟨r, List.mem_filter.mpr ⟨hr, hcond.2⟩, rfl⟩
                  have hPfalse := h _ hmem
                  simp only [P, lookupCell, beq_self_eq_true, List.find?_cons_of_pos] at hPfalse
                  exact hPfalse hcond.1
                · intro h row hrow hProw
                  rw [hDerivedRows, mem_uniqueBy_id, List.mem_map] at hrow
                  obtain ⟨r, hr, rfl⟩ := hrow
                  rw [List.mem_filter] at hr
                  simp only [P, lookupCell, beq_self_eq_true, List.find?_cons_of_pos] at hProw
                  exact h r hr.1 (by simp [hProw, hr.2])
              have hNonEmptyIff :
                  (!((evalSelect db S derivedSub).filter P).isEmpty) =
                  (!((db m.tbl).filter fun r =>
                    isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (r m.innerKey)) &&
                    holdsAll db (S ++ [[r]]) innerFilter').isEmpty) := congrArg (!·) hEmptyIff
              cases hms : (evalSelect db S derivedSub).filter P with
              | nil =>
                rw [hms] at hNonEmptyIff
                simp only [List.isEmpty_nil, Bool.not_true] at hNonEmptyIff
                rw [← hNonEmptyIff]
                simp only [List.map_nil, Bool.false_eq_true, ↓reduceIte]
                exact .nil
              | cons row0 rs =>
                rw [hms] at hLenLe1 hNonEmptyIff
                cases rs with
                | cons _ _ => simp at hLenLe1
                | nil =>
                  simp only [List.isEmpty_cons, Bool.not_false] at hNonEmptyIff
                  rw [← hNonEmptyIff]
                  simp only [↓reduceIte, List.map_cons, List.map_nil, Function.comp]
                  exact .cons ⟨lookupCell row0, rfl, hlvLen⟩ .nil
          rw [List.map_map, List.map_map]
          refine Forall2.map_eq (fun lv2 lv1 hrel => ?_) hKept
          obtain ⟨r, rfl, hlvLen⟩ := hrel
          simp only [Function.comp]
          exact evalItems_allCols_congr
            (R := fun _ S1 S2 => ∃ ext : Stack α,
              S1 = S ++ (lv1 :: ext) ∧ S2 = S ++ ((lv1 ++ [r]) :: ext))
            (fun _ _ _ lv' ⟨ext, h1, h2⟩ =>
              ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
            (fun _ _ _ _ h => by simp at h)
            (fun _ S1 S2 l pos c hR hp =>
              (samOuterPosOkSpec db S.length (width froms) S lv1 r rfl hlvLen).onCol 0 S1 S2 [] [] l pos c hR .nil hp)
            ⟨[], rfl, rfl⟩
            (.cons ⟨[], by simp only [List.dropLast_concat], by simp only [List.dropLast_concat]⟩ .nil)
            items hItemsOk
        · rfl

/-- **`existsToSemiJoin_sound`**: unconditionally preserves `evalQuery db` (exact rows,
multiplicities, and order). -/
theorem existsToSemiJoin_sound (db : Tables α) (q : Query) :
    evalQuery db (existsToSemiJoin q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (samExistsToSemiJoinSelect_sound db) [] q

end ExistsToSemiJoinSound

/-! ## Component 2: `subq.notexists-antijoin` (`notExistsToAntiJoin`) -/

/-- Match a decorrelatable `NOT EXISTS` expression at outer level `lvl`, width `newPos`. -/
private def samMatchCorrelatedNotExists (lvl newPos : Nat) : Expr → Option SamExistsMatch
  | .not e => samMatchCorrelatedExists lvl newPos e
  | _ => none

/-- Extract the first decorrelatable `NOT EXISTS` conjunct from `filter`. -/
private def samExtractNotExists (lvl newPos : Nat) : List Expr → Option (SamExistsMatch × List Expr)
  | [] => none
  | e :: rest =>
    match samMatchCorrelatedNotExists lvl newPos e with
    | some m => some (m, rest)
    | none =>
      match samExtractNotExists lvl newPos rest with
      | some (m, rest') => some (m, e :: rest')
      | none => none

/-- Decorrelate one `NOT EXISTS` conjunct in a `Select` into a `LEFT JOIN` against a
`SELECT DISTINCT r.k AS __aj_k, 1 AS __present` derived table plus `d.__present IS NULL`. -/
private def samNotExistsToAntiJoinSelect (lvl : Nat) : Select → Select
  | q@(.mk dis items froms filter none ord off lim) =>
    let newPos := width froms
    match samExtractNotExists lvl newPos filter with
    | some (m, restFilter) =>
      if itemsAllCols none (samOuterPosOk lvl newPos) 0 items &&
         exprsAllCols none (samOuterPosOk lvl newPos) 0 restFilter then
        let innerFilter' := exprsMapCols none (samShiftDown lvl) 0 m.innerFilter
        let derivedSub : Select :=
          .mk true [(.col lvl 0 m.innerKey, "__aj_k"), (.lit (.int 1), "__present")]
            [.item (.table m.tbl)] innerFilter' none [] 0 none
        let onCond : Expr := .cmp .eq m.outerKey (.col lvl newPos "__aj_k")
        let froms' := froms ++ [.leftJoin [.derived derivedSub] onCond]
        let filter' := restFilter ++ [.isNull (.col lvl newPos "__present")]
        .mk dis items froms' filter' none ord off lim
      else q
    | none => q
  | q => q

/-- **`subq.notexists-antijoin`**: Certified decorrelation of correlated `NOT EXISTS` into a
`LEFT JOIN` anti-join with a non-NULL presence marker `1 AS __present`. -/
def notExistsToAntiJoin (_m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) samNotExistsToAntiJoinSelect 0

private theorem samNotExistsToAntiJoinSelect_outputNames (lvl : Nat) (q : Select) :
    (samNotExistsToAntiJoinSelect lvl q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk dis items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      simp only [samNotExistsToAntiJoinSelect]
      cases samExtractNotExists lvl (width froms) filter with
      | none => rfl
      | some res =>
        rcases res with ⟨m, restFilter⟩
        dsimp only
        split <;> rfl

theorem notExistsToAntiJoin_outputNames (m : Mapping) (q : Query) :
    (notExistsToAntiJoin m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ samNotExistsToAntiJoinSelect_outputNames 0 q

section NotExistsToAntiJoinSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem samExtractNotExists_holdsAll (lvl newPos : Nat)
    (db : Tables α) (T : Stack α) :
    ∀ (filter : List Expr) (m : SamExistsMatch) (restFilter : List Expr),
      samExtractNotExists lvl newPos filter = some (m, restFilter) →
      ∃ e, samMatchCorrelatedExists lvl newPos e = some m ∧
        holdsAll db T filter = (holdsAll db T restFilter && isTrue (notCell (evalExpr db T [] e)))
  | [], _, _, h => by simp [samExtractNotExists] at h
  | e :: rest, m, restFilter, h => by
    simp only [samExtractNotExists] at h
    cases e with
    | not e' =>
      simp only [samMatchCorrelatedNotExists] at h
      cases hm : samMatchCorrelatedExists lvl newPos e' with
      | some m' =>
        rw [hm] at h
        cases h
        exact ⟨e', hm, by simp [holdsAll, evalExpr, Bool.and_comm]⟩
      | none =>
        rw [hm] at h
        cases he : samExtractNotExists lvl newPos rest with
        | none => rw [he] at h; cases h
        | some res =>
          rw [he] at h
          rcases res with ⟨m', rf'⟩
          cases h
          obtain ⟨e0, hm0, hhold⟩ := samExtractNotExists_holdsAll lvl newPos db T rest m rf' he
          exact ⟨e0, hm0, by simp only [holdsAll, hhold, Bool.and_assoc]⟩
    | _ =>
      simp only [samMatchCorrelatedNotExists] at h
      cases he : samExtractNotExists lvl newPos rest with
      | none => rw [he] at h; cases h
      | some res =>
        rw [he] at h
        rcases res with ⟨m', rf'⟩
        cases h
        obtain ⟨e0, hm0, hhold⟩ := samExtractNotExists_holdsAll lvl newPos db T rest m rf' he
        exact ⟨e0, hm0, by simp only [holdsAll, hhold, Bool.and_assoc]⟩

private theorem samNotExistsToAntiJoinSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (samNotExistsToAntiJoinSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk dis items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      simp only [samNotExistsToAntiJoinSelect]
      cases hex : samExtractNotExists S.length (width froms) filter with
      | none => rfl
      | some res =>
        rcases res with ⟨m, restFilter⟩
        dsimp only
        split
        · rename_i hguard
          simp only [Bool.and_eq_true] at hguard
          obtain ⟨hItemsOk, hRestOk⟩ := hguard
          let innerFilter' := exprsMapCols none (samShiftDown S.length) 0 m.innerFilter
          let derivedSub : Select :=
            .mk true [(.col S.length 0 m.innerKey, "__aj_k"), (.lit (.int 1), "__present")]
              [.item (.table m.tbl)] innerFilter' none [] 0 none
          let onCond : Expr := .cmp .eq m.outerKey (.col S.length (width froms) "__aj_k")
          unfold evalSelect
          apply congrArg (fun out => window off lim (orderRows ord (if dis then uniqueBy id out else out)))
          rw [evalFroms_append]
          simp only [evalFroms, crossItems, evalItem, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.map_cons, List.map_nil]
          have hFromLen : ∀ lv ∈ evalFroms db S froms [[]], lv.length = width froms := by
            intro lv hlv
            have := evalFroms_width_eq db S froms 0 [[]] (fun _ h => by simp at h; simp [h]) lv hlv
            simpa using this
          have hDerivedRows :
              evalSelect db S derivedSub =
                uniqueBy id (((db m.tbl).filter fun r => holdsAll db (S ++ [[r]]) innerFilter').map
                  fun r => [("__aj_k", r m.innerKey), ("__present", Scalar.ofLit (.int 1))]) := by
            change evalSelect db S (.mk true [(.col S.length 0 m.innerKey, "__aj_k"),
              (.lit (.int 1), "__present")] [.item (.table m.tbl)] innerFilter' none [] 0 none) = _
            unfold evalSelect
            simp only [window, List.drop_zero, orderRows_nil, ↓reduceIte,
              evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.nil_append, List.filter_map, List.map_map]
            congr 1
            apply List.map_congr_left
            intro r _
            simp only [Function.comp, evalItems, evalExpr, lookupCol]
            rw [List.getElem?_append_right (Nat.le_refl _)]
            simp
          have hKept : Forall2
              (fun lv2 lv1 => ∃ r, lv2 = lv1 ++ [r] ∧ lv1.length = width froms)
              (((evalFroms db S froms [[]]).flatMap fun lv =>
                  let ms := (((evalSelect db S derivedSub).map lookupCell).map fun row => lv ++ [row]).filter
                    fun lv' => isTrue (evalExpr db (S ++ [lv']) [] onCond)
                  if ms.isEmpty then [lv ++ [nullRow]] else ms).filter
                fun lv' => holdsAll db (S ++ [lv']) (restFilter ++ [.isNull (.col S.length (width froms) "__present")]))
              ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
            rw [List.filter_flatMap, sam_list_filter_eq_flatMap]
            refine Forall2.flatMap_same fun lv hlv => ?_
            have hlvLen : lv.length = width froms := hFromLen lv hlv
            obtain ⟨e0, hMatch0, hHoldsLv⟩ :=
              samExtractNotExists_holdsAll S.length (width froms) db (S ++ [lv]) filter m restFilter hex
            obtain ⟨hok, _, hExVal⟩ :=
              samMatchCorrelatedExists_spec db S lv e0 m (hlvLen ▸ hMatch0)
            have hNotExTrue : isTrue (notCell (evalExpr db (S ++ [lv]) [] e0)) =
                ((db m.tbl).filter fun r =>
                  isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (r m.innerKey)) &&
                  holdsAll db (S ++ [[r]]) innerFilter').isEmpty := by
              have hNotBool : ∀ b : Bool, isTrue (notCell (some (Scalar.ofBool b : α))) = !b := fun b => by
                cases b <;> simp [notCell, boolCell, truthOf, isTrue, not3, Scalar.truth_ofBool]
              rw [hExVal, hNotBool]
              cases ((db m.tbl).filter fun r =>
                isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (r m.innerKey)) &&
                holdsAll db (S ++ [[r]]) innerFilter').isEmpty <;> rfl
            rw [hHoldsLv, hNotExTrue]
            let P := fun row : OutRow α =>
              isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (lookupCell row "__aj_k"))
            have hMsEq : ((((evalSelect db S derivedSub).map lookupCell).map fun row => lv ++ [row]).filter
                fun lv' => isTrue (evalExpr db (S ++ [lv']) [] onCond)) =
                (((evalSelect db S derivedSub).filter P).map fun row => lv ++ [lookupCell row]) := by
              rw [List.map_map, List.filter_map]
              congr 1
              apply List.filter_congr
              intro row _
              simp only [Function.comp, onCond, evalExpr]
              have hOkEq := samOuterExpr_eq_at_ext db S lv (lookupCell row) m.outerKey hok
              have hColEq : lookupCol (S ++ [lv ++ [lookupCell row]]) S.length (width froms) "__aj_k" =
                  lookupCell row "__aj_k" := by
                simp only [lookupCol]
                rw [List.getElem?_append_right (Nat.le_refl _)]
                simp only [Nat.sub_self, List.getElem?_cons_zero]
                rw [List.getElem?_append_right (by omega)]
                simp [hlvLen]
              rw [hOkEq, hColEq]
            have hEmptyIff :
                ((evalSelect db S derivedSub).filter P).isEmpty =
                ((db m.tbl).filter fun r =>
                  isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (r m.innerKey)) &&
                  holdsAll db (S ++ [[r]]) innerFilter').isEmpty := by
              apply Bool.eq_iff_iff.mpr
              simp only [List.isEmpty_iff, List.filter_eq_nil_iff]
              constructor
              · intro h r hr hcond
                simp only [Bool.and_eq_true] at hcond
                have hmem : [("__aj_k", r m.innerKey), ("__present", Scalar.ofLit (.int 1))] ∈
                    evalSelect db S derivedSub := by
                  rw [hDerivedRows, mem_uniqueBy_id, List.mem_map]
                  exact ⟨r, List.mem_filter.mpr ⟨hr, hcond.2⟩, rfl⟩
                have hPfalse := h _ hmem
                simp only [P, lookupCell, beq_self_eq_true, List.find?_cons_of_pos] at hPfalse
                exact hPfalse hcond.1
              · intro h row hrow hProw
                rw [hDerivedRows, mem_uniqueBy_id, List.mem_map] at hrow
                obtain ⟨r, hr, rfl⟩ := hrow
                rw [List.mem_filter] at hr
                simp only [P, lookupCell, beq_self_eq_true, List.find?_cons_of_pos] at hProw
                exact h r hr.1 (by simp [hProw, hr.2])
            have hFilterOnRow : ∀ (r_ext : Row α),
                holdsAll db (S ++ [lv ++ [r_ext]])
                  (restFilter ++ [.isNull (.col S.length (width froms) "__present")]) =
                (holdsAll db (S ++ [lv]) restFilter && (r_ext "__present").isNone) := by
              intro r_ext
              rw [holdsAll_append, holdsAll_single, holdsAll_eq_evalValues, holdsAll_eq_evalValues]
              have hRestEq : evalValues db (S ++ [lv ++ [r_ext]]) [] restFilter =
                  evalValues db (S ++ [lv]) [] restFilter := by
                simpa only [exprsMapCols_id none 0 restFilter] using
                  evalValues_mapCols (samOuterPosOkSpec db S.length (width froms) S lv r_ext rfl hlvLen)
                    ⟨[], rfl, rfl⟩ .nil restFilter hRestOk
              have hColEq : evalExpr db (S ++ [lv ++ [r_ext]]) [] (.col S.length (width froms) "__present") =
                  r_ext "__present" := by
                simp only [evalExpr, lookupCol]
                rw [List.getElem?_append_right (Nat.le_refl _)]
                simp only [Nat.sub_self, List.getElem?_cons_zero]
                rw [List.getElem?_append_right (by omega)]
                simp [hlvLen]
              rw [hRestEq, evalExpr, hColEq, isTrue_ofBool]
            dsimp only
            rw [hMsEq, ← hEmptyIff]
            cases hms : (evalSelect db S derivedSub).filter P with
            | nil =>
              simp only [List.map_nil, List.isEmpty_nil, ↓reduceIte, Bool.and_true,
                List.filter_cons, List.filter_nil, hFilterOnRow, nullRow, Option.isNone_none]
              cases holdsAll db (S ++ [lv]) restFilter with
              | false =>
                simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                exact .nil
              | true =>
                simp only [Bool.true_and, ↓reduceIte]
                exact .cons ⟨nullRow, rfl, hlvLen⟩ .nil
            | cons row0 rs =>
              have hNonEmpty : ((row0 :: rs).map fun row => lv ++ [lookupCell row]).isEmpty = false := rfl
              simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
              have hnil : (((row0 :: rs).map fun row => lv ++ [lookupCell row]).filter fun lv' =>
                  holdsAll db (S ++ [lv']) (restFilter ++ [.isNull (.col S.length (width froms) "__present")])) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro lv' hlv'
                rw [List.mem_map] at hlv'
                obtain ⟨row, hrow, rfl⟩ := hlv'
                have hrowIn : row ∈ evalSelect db S derivedSub := by
                  have : row ∈ (evalSelect db S derivedSub).filter P := by rw [hms]; exact hrow
                  exact (List.mem_filter.mp this).1
                rw [hDerivedRows, mem_uniqueBy_id, List.mem_map] at hrowIn
                obtain ⟨r, _, rfl⟩ := hrowIn
                rw [hFilterOnRow]
                have hPres : lookupCell [("__aj_k", r m.innerKey), ("__present", Scalar.ofLit (.int 1))] "__present" =
                    some (Scalar.ofNat 1) := by
                  simp [lookupCell, Scalar.ofLit_one]
                rw [hPres]
                simp
              rw [hnil]
              simp only [List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              exact .nil
          rw [List.map_map, List.map_map]
          refine Forall2.map_eq (fun lv2 lv1 hrel => ?_) hKept
          obtain ⟨r, rfl, hlvLen⟩ := hrel
          simp only [Function.comp]
          exact evalItems_allCols_congr
            (R := fun _ S1 S2 => ∃ ext : Stack α,
              S1 = S ++ (lv1 :: ext) ∧ S2 = S ++ ((lv1 ++ [r]) :: ext))
            (fun _ _ _ lv' ⟨ext, h1, h2⟩ =>
              ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
            (fun _ _ _ _ h => by simp at h)
            (fun _ S1 S2 l pos c hR hp =>
              (samOuterPosOkSpec db S.length (width froms) S lv1 r rfl hlvLen).onCol 0 S1 S2 [] [] l pos c hR .nil hp)
            ⟨[], rfl, rfl⟩
            (.cons ⟨[], by simp only [List.dropLast_concat], by simp only [List.dropLast_concat]⟩ .nil)
            items hItemsOk
        · rfl

/-- **`notExistsToAntiJoin_sound`**: unconditionally preserves `evalQuery db` (exact rows,
multiplicities, and order). -/
theorem notExistsToAntiJoin_sound (m : Mapping) (db : Tables α) (q : Query) :
    evalQuery db (notExistsToAntiJoin m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (samNotExistsToAntiJoinSelect_sound db) [] q

end NotExistsToAntiJoinSound

/-! ## Component 3: `subq.mark-join` (`markJoinDecorrelate`) -/

mutual
/-- Find and replace the first decorrelatable `EXISTS` occurring inside `OR` or `CASE WHEN`
with `(.isNotNull (.col lvl newPos "__mark"))`. -/
private def samMarkRewriteExpr (lvl newPos : Nat) (inOrOrCase : Bool) :
    Expr → Option (SamExistsMatch × Expr)
  | e@(.exists _) =>
    if inOrOrCase then
      match samMatchCorrelatedExists lvl newPos e with
      | some m => some (m, .isNotNull (.col lvl newPos "__mark"))
      | none => none
    else none
  | .or a b =>
    match samMarkRewriteExpr lvl newPos true a with
    | some (m, a') => some (m, .or a' b)
    | none =>
      match samMarkRewriteExpr lvl newPos true b with
      | some (m, b') => some (m, .or a b')
      | none => none
  | .caseWhen arms d =>
    match samMarkRewriteArms lvl newPos arms with
    | some (m, arms') => some (m, .caseWhen arms' d)
    | none =>
      match samMarkRewriteExpr lvl newPos true d with
      | some (m, d') => some (m, .caseWhen arms d')
      | none => none
  | .and a b =>
    match samMarkRewriteExpr lvl newPos inOrOrCase a with
    | some (m, a') => some (m, .and a' b)
    | none =>
      match samMarkRewriteExpr lvl newPos inOrOrCase b with
      | some (m, b') => some (m, .and a b')
      | none => none
  | .not a =>
    match samMarkRewriteExpr lvl newPos inOrOrCase a with
    | some (m, a') => some (m, .not a')
    | none => none
  | _ => none

private def samMarkRewriteArms (lvl newPos : Nat) :
    List (Expr × Expr) → Option (SamExistsMatch × List (Expr × Expr))
  | [] => none
  | (c, v) :: rest =>
    match samMarkRewriteExpr lvl newPos true c with
    | some (m, c') => some (m, (c', v) :: rest)
    | none =>
      match samMarkRewriteExpr lvl newPos true v with
      | some (m, v') => some (m, (c, v') :: rest)
      | none =>
        match samMarkRewriteArms lvl newPos rest with
        | some (m, rest') => some (m, (c, v) :: rest')
        | none => none
end

private def samMarkRewriteList (lvl newPos : Nat) :
    List Expr → Option (SamExistsMatch × List Expr)
  | [] => none
  | e :: rest =>
    match samMarkRewriteExpr lvl newPos false e with
    | some (m, e') => some (m, e' :: rest)
    | none =>
      match samMarkRewriteList lvl newPos rest with
      | some (m, rest') => some (m, e :: rest')
      | none => none

private def samMarkRewriteItems (lvl newPos : Nat) :
    List (Expr × String) → Option (SamExistsMatch × List (Expr × String))
  | [] => none
  | (e, nm) :: rest =>
    match samMarkRewriteExpr lvl newPos false e with
    | some (m, e') => some (m, (e', nm) :: rest)
    | none =>
      match samMarkRewriteItems lvl newPos rest with
      | some (m, rest') => some (m, (e, nm) :: rest')
      | none => none

/-- Decorrelate one `EXISTS` inside `OR` or `CASE WHEN` (in `WHERE` or `SELECT`) into a
`LEFT JOIN (SELECT DISTINCT r.k AS __mark_k, TRUE AS __mark FROM r WHERE p_r) d ON outer.k = d.__mark_k`
replacing `EXISTS` with `d.__mark IS NOT NULL`. -/
private def samMarkJoinSelect (lvl : Nat) : Select → Select
  | q@(.mk dis items froms filter none ord off lim) =>
    let newPos := width froms
    if itemsAllCols none (samOuterPosOk lvl newPos) 0 items &&
       exprsAllCols none (samOuterPosOk lvl newPos) 0 filter then
      match samMarkRewriteList lvl newPos filter with
      | some (m, filter') =>
        let innerFilter' := exprsMapCols none (samShiftDown lvl) 0 m.innerFilter
        let derivedSub : Select :=
          .mk true [(.col lvl 0 m.innerKey, "__mark_k"), (.lit (.bool true), "__mark")]
            [.item (.table m.tbl)] innerFilter' none [] 0 none
        let onCond : Expr := .cmp .eq m.outerKey (.col lvl newPos "__mark_k")
        let froms' := froms ++ [.leftJoin [.derived derivedSub] onCond]
        .mk dis items froms' filter' none ord off lim
      | none =>
        match samMarkRewriteItems lvl newPos items with
        | some (m, items') =>
          let innerFilter' := exprsMapCols none (samShiftDown lvl) 0 m.innerFilter
          let derivedSub : Select :=
            .mk true [(.col lvl 0 m.innerKey, "__mark_k"), (.lit (.bool true), "__mark")]
              [.item (.table m.tbl)] innerFilter' none [] 0 none
          let onCond : Expr := .cmp .eq m.outerKey (.col lvl newPos "__mark_k")
          let froms' := froms ++ [.leftJoin [.derived derivedSub] onCond]
          .mk dis items' froms' filter none ord off lim
        | none => q
    else q
  | q => q

/-- **`subq.mark-join`**: Certified Calcite `LEFT MARK` join decorrelation for `EXISTS`
appearing inside `OR` or `CASE WHEN`. -/
def markJoinDecorrelate (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) samMarkJoinSelect 0

private theorem samMarkRewriteItems_names (lvl newPos : Nat) :
    ∀ (its : List (Expr × String)) (m : SamExistsMatch) (its' : List (Expr × String)),
      samMarkRewriteItems lvl newPos its = some (m, its') →
      its'.map Prod.snd = its.map Prod.snd
  | [], _, _, h => by simp [samMarkRewriteItems] at h
  | (e, nm) :: rest, m, its', h => by
    simp only [samMarkRewriteItems] at h
    cases hr : samMarkRewriteExpr lvl newPos false e with
    | some p =>
      rw [hr] at h
      rcases p with ⟨m', e'⟩
      cases h
      rfl
    | none =>
      rw [hr] at h
      cases hrest : samMarkRewriteItems lvl newPos rest with
      | none => rw [hrest] at h; cases h
      | some p =>
        rw [hrest] at h
        rcases p with ⟨m', rest'⟩
        cases h
        simp [samMarkRewriteItems_names lvl newPos rest m rest' hrest]

private theorem samMarkJoinSelect_outputNames (lvl : Nat) (q : Select) :
    (samMarkJoinSelect lvl q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk dis items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      simp only [samMarkJoinSelect]
      split
      · cases samMarkRewriteList lvl (width froms) filter with
        | some _ => rfl
        | none =>
          cases hmi : samMarkRewriteItems lvl (width froms) items with
          | none => rfl
          | some p =>
            rcases p with ⟨m, items'⟩
            simp only [Select.outputNames]
            exact samMarkRewriteItems_names lvl (width froms) items m items' hmi
      · rfl

theorem markJoinDecorrelate_outputNames (q : Query) :
    (markJoinDecorrelate q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ samMarkJoinSelect_outputNames 0 q

section MarkJoinSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem sam_evalExpr_outerPosOk (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α)
    (grp1 grp2 : List (Level α))
    (hgrp : Forall2 (fun l1 l2 => ∃ ext : Stack α,
      S ++ [l1] = S ++ (lv :: ext) ∧ S ++ [l2] = S ++ ((lv ++ [r]) :: ext)) grp1 grp2)
    (e : Expr) (he : e.allCols none (samOuterPosOk S.length lv.length) 0 = true) :
    evalExpr db (S ++ [lv ++ [r]]) grp2 e = evalExpr db (S ++ [lv]) grp1 e := by
  simpa only [e.mapCols_id none 0] using
    evalExpr_mapCols (samOuterPosOkSpec db S.length lv.length S lv r rfl rfl)
      ⟨[], rfl, rfl⟩
      (by
        refine Forall2.imp ?_ hgrp
        intro l1 l2 h
        simpa only [List.dropLast_concat] using h)
      e he
where
  Forall2.imp {β γ : Type} {R Q : β → γ → Prop} (himp : ∀ a b, R a b → Q a b) :
      ∀ {xs ys}, Forall2 R xs ys → Forall2 Q xs ys
    | _, _, .nil => .nil
    | _, _, .cons h hs => .cons (himp _ _ h) (Forall2.imp himp hs)

private theorem sam_evalArms_outerPosOk (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α)
    (grp1 grp2 : List (Level α))
    (hgrp : Forall2 (fun l1 l2 => ∃ ext : Stack α,
      S ++ [l1] = S ++ (lv :: ext) ∧ S ++ [l2] = S ++ ((lv ++ [r]) :: ext)) grp1 grp2) :
    ∀ (arms : List (Expr × Expr)),
      armsAllCols none (samOuterPosOk S.length lv.length) 0 arms = true →
      evalArms db (S ++ [lv ++ [r]]) grp2 arms = evalArms db (S ++ [lv]) grp1 arms
  | [], _ => rfl
  | (c, v) :: rest, hok => by
    simp only [armsAllCols, Bool.and_eq_true] at hok
    simp only [evalArms,
      sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp c hok.1.1,
      sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp v hok.1.2,
      sam_evalArms_outerPosOk db S lv r grp1 grp2 hgrp rest hok.2]

mutual
private theorem samMarkRewriteExpr_eval (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α)
    (grp1 grp2 : List (Level α))
    (hgrp : Forall2 (fun l1 l2 => ∃ ext : Stack α,
      S ++ [l1] = S ++ (lv :: ext) ∧ S ++ [l2] = S ++ ((lv ++ [r]) :: ext)) grp1 grp2)
    (m : SamExistsMatch)
    (hMarkVal : ∀ eEx, samMatchCorrelatedExists S.length lv.length eEx = some m →
      evalExpr db (S ++ [lv ++ [r]]) grp2 (.isNotNull (.col S.length lv.length "__mark")) =
        evalExpr db (S ++ [lv]) grp1 eEx) :
    ∀ (inOrOrCase : Bool) (e e' : Expr),
      samMarkRewriteExpr S.length lv.length inOrOrCase e = some (m, e') →
      e.allCols none (samOuterPosOk S.length lv.length) 0 = true →
      evalExpr db (S ++ [lv ++ [r]]) grp2 e' = evalExpr db (S ++ [lv]) grp1 e
  | inOrOrCase, .exists q, e', hr, _ => by
    simp only [samMarkRewriteExpr] at hr
    split at hr
    · cases hm : samMatchCorrelatedExists S.length lv.length (.exists q) with
      | none => rw [hm] at hr; cases hr
      | some m' =>
        rw [hm] at hr
        cases hr
        exact hMarkVal (.exists q) hm
    · cases hr
  | _, .or a b, e', hr, hok => by
    simp only [Expr.allCols, Bool.and_eq_true] at hok
    simp only [samMarkRewriteExpr] at hr
    cases ha : samMarkRewriteExpr S.length lv.length true a with
    | some p =>
      rw [ha] at hr; rcases p with ⟨m', a'⟩; cases hr
      simp only [evalExpr, samMarkRewriteExpr_eval db S lv r grp1 grp2 hgrp m hMarkVal true a a' ha hok.1,
        sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp b hok.2]
    | none =>
      rw [ha] at hr
      cases hb : samMarkRewriteExpr S.length lv.length true b with
      | none => rw [hb] at hr; cases hr
      | some p =>
        rw [hb] at hr; rcases p with ⟨m', b'⟩; cases hr
        simp only [evalExpr, sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp a hok.1,
          samMarkRewriteExpr_eval db S lv r grp1 grp2 hgrp m hMarkVal true b b' hb hok.2]
  | _, .caseWhen arms d, e', hr, hok => by
    simp only [Expr.allCols, Bool.and_eq_true] at hok
    simp only [samMarkRewriteExpr] at hr
    cases har : samMarkRewriteArms S.length lv.length arms with
    | some p =>
      rw [har] at hr; rcases p with ⟨m', arms'⟩; cases hr
      simp only [evalExpr, samMarkRewriteArms_eval db S lv r grp1 grp2 hgrp m hMarkVal arms arms' har hok.1,
        sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp d hok.2]
    | none =>
      rw [har] at hr
      cases hd : samMarkRewriteExpr S.length lv.length true d with
      | none => rw [hd] at hr; cases hr
      | some p =>
        rw [hd] at hr; rcases p with ⟨m', d'⟩; cases hr
        have hArmsEq : evalArms db (S ++ [lv ++ [r]]) grp2 arms = evalArms db (S ++ [lv]) grp1 arms :=
          sam_evalArms_outerPosOk db S lv r grp1 grp2 hgrp arms hok.1
        simp only [evalExpr, hArmsEq,
          samMarkRewriteExpr_eval db S lv r grp1 grp2 hgrp m hMarkVal true d d' hd hok.2]
  | inOrOrCase, .and a b, e', hr, hok => by
    simp only [Expr.allCols, Bool.and_eq_true] at hok
    simp only [samMarkRewriteExpr] at hr
    cases ha : samMarkRewriteExpr S.length lv.length inOrOrCase a with
    | some p =>
      rw [ha] at hr; rcases p with ⟨m', a'⟩; cases hr
      simp only [evalExpr, samMarkRewriteExpr_eval db S lv r grp1 grp2 hgrp m hMarkVal inOrOrCase a a' ha hok.1,
        sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp b hok.2]
    | none =>
      rw [ha] at hr
      cases hb : samMarkRewriteExpr S.length lv.length inOrOrCase b with
      | none => rw [hb] at hr; cases hr
      | some p =>
        rw [hb] at hr; rcases p with ⟨m', b'⟩; cases hr
        simp only [evalExpr, sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp a hok.1,
          samMarkRewriteExpr_eval db S lv r grp1 grp2 hgrp m hMarkVal inOrOrCase b b' hb hok.2]
  | inOrOrCase, .not a, e', hr, hok => by
    simp only [Expr.allCols] at hok
    simp only [samMarkRewriteExpr] at hr
    cases ha : samMarkRewriteExpr S.length lv.length inOrOrCase a with
    | none => rw [ha] at hr; cases hr
    | some p =>
      rw [ha] at hr; rcases p with ⟨m', a'⟩; cases hr
      simp only [evalExpr, samMarkRewriteExpr_eval db S lv r grp1 grp2 hgrp m hMarkVal inOrOrCase a a' ha hok]
  | _, .col .., _, hr, _ | _, .lit _, _, hr, _ | _, .cmp .., _, hr, _
  | _, .arith .., _, hr, _ | _, .isNull _, _, hr, _ | _, .isNotNull _, _, hr, _
  | _, .size _, _, hr, _ | _, .abs _, _, hr, _ | _, .strPred .., _, hr, _
  | _, .fn .., _, hr, _ | _, .countStar, _, hr, _ | _, .agg .., _, hr, _
  | _, .sub _, _, hr, _ | _, .array _, _, hr, _ => by simp [samMarkRewriteExpr] at hr

private theorem samMarkRewriteArms_eval (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α)
    (grp1 grp2 : List (Level α))
    (hgrp : Forall2 (fun l1 l2 => ∃ ext : Stack α,
      S ++ [l1] = S ++ (lv :: ext) ∧ S ++ [l2] = S ++ ((lv ++ [r]) :: ext)) grp1 grp2)
    (m : SamExistsMatch)
    (hMarkVal : ∀ eEx, samMatchCorrelatedExists S.length lv.length eEx = some m →
      evalExpr db (S ++ [lv ++ [r]]) grp2 (.isNotNull (.col S.length lv.length "__mark")) =
        evalExpr db (S ++ [lv]) grp1 eEx) :
    ∀ (arms arms' : List (Expr × Expr)),
      samMarkRewriteArms S.length lv.length arms = some (m, arms') →
      armsAllCols none (samOuterPosOk S.length lv.length) 0 arms = true →
      evalArms db (S ++ [lv ++ [r]]) grp2 arms' = evalArms db (S ++ [lv]) grp1 arms
  | [], _, hr, _ => by simp [samMarkRewriteArms] at hr
  | (c, v) :: rest, arms', hr, hok => by
    simp only [armsAllCols, Bool.and_eq_true] at hok
    simp only [samMarkRewriteArms] at hr
    cases hc : samMarkRewriteExpr S.length lv.length true c with
    | some p =>
      rw [hc] at hr; rcases p with ⟨m', c'⟩; cases hr
      simp only [evalArms,
        samMarkRewriteExpr_eval db S lv r grp1 grp2 hgrp m hMarkVal true c c' hc hok.1.1,
        sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp v hok.1.2,
        sam_evalArms_outerPosOk db S lv r grp1 grp2 hgrp rest hok.2]
    | none =>
      rw [hc] at hr
      cases hv : samMarkRewriteExpr S.length lv.length true v with
      | some p =>
        rw [hv] at hr; rcases p with ⟨m', v'⟩; cases hr
        simp only [evalArms,
          sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp c hok.1.1,
          samMarkRewriteExpr_eval db S lv r grp1 grp2 hgrp m hMarkVal true v v' hv hok.1.2,
          sam_evalArms_outerPosOk db S lv r grp1 grp2 hgrp rest hok.2]
      | none =>
        rw [hv] at hr
        cases hrest : samMarkRewriteArms S.length lv.length rest with
        | none => rw [hrest] at hr; cases hr
        | some p =>
          rw [hrest] at hr; rcases p with ⟨m', rest'⟩; cases hr
          simp only [evalArms,
            sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp c hok.1.1,
            sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp v hok.1.2,
            samMarkRewriteArms_eval db S lv r grp1 grp2 hgrp m hMarkVal rest rest' hrest hok.2]
end

private theorem samMarkRewriteExpr_exists_match (lvl newPos : Nat) :
    ∀ (inOrOrCase : Bool) (e e' : Expr) (m : SamExistsMatch),
      samMarkRewriteExpr lvl newPos inOrOrCase e = some (m, e') →
      ∃ eEx, samMatchCorrelatedExists lvl newPos eEx = some m
  | _, .exists q, _, m, hr => by
    simp only [samMarkRewriteExpr] at hr
    split at hr
    · cases hm : samMatchCorrelatedExists lvl newPos (.exists q) with
      | none => rw [hm] at hr; cases hr
      | some m' => rw [hm] at hr; cases hr; exact ⟨.exists q, hm⟩
    · cases hr
  | _, .or a b, _, m, hr => by
    simp only [samMarkRewriteExpr] at hr
    cases ha : samMarkRewriteExpr lvl newPos true a with
    | some p => rw [ha] at hr; rcases p with ⟨m', a'⟩; cases hr; exact samMarkRewriteExpr_exists_match lvl newPos true a a' m ha
    | none =>
      rw [ha] at hr
      cases hb : samMarkRewriteExpr lvl newPos true b with
      | none => rw [hb] at hr; cases hr
      | some p => rw [hb] at hr; rcases p with ⟨m', b'⟩; cases hr; exact samMarkRewriteExpr_exists_match lvl newPos true b b' m hb
  | _, .caseWhen arms d, _, m, hr => by
    simp only [samMarkRewriteExpr] at hr
    cases har : samMarkRewriteArms lvl newPos arms with
    | some p => rw [har] at hr; rcases p with ⟨m', arms'⟩; cases hr; exact samMarkRewriteArms_exists_match lvl newPos arms arms' m har
    | none =>
      rw [har] at hr
      cases hd : samMarkRewriteExpr lvl newPos true d with
      | none => rw [hd] at hr; cases hr
      | some p => rw [hd] at hr; rcases p with ⟨m', d'⟩; cases hr; exact samMarkRewriteExpr_exists_match lvl newPos true d d' m hd
  | inOrOrCase, .and a b, _, m, hr => by
    simp only [samMarkRewriteExpr] at hr
    cases ha : samMarkRewriteExpr lvl newPos inOrOrCase a with
    | some p => rw [ha] at hr; rcases p with ⟨m', a'⟩; cases hr; exact samMarkRewriteExpr_exists_match lvl newPos inOrOrCase a a' m ha
    | none =>
      rw [ha] at hr
      cases hb : samMarkRewriteExpr lvl newPos inOrOrCase b with
      | none => rw [hb] at hr; cases hr
      | some p => rw [hb] at hr; rcases p with ⟨m', b'⟩; cases hr; exact samMarkRewriteExpr_exists_match lvl newPos inOrOrCase b b' m hb
  | inOrOrCase, .not a, _, m, hr => by
    simp only [samMarkRewriteExpr] at hr
    cases ha : samMarkRewriteExpr lvl newPos inOrOrCase a with
    | none => rw [ha] at hr; cases hr
    | some p => rw [ha] at hr; rcases p with ⟨m', a'⟩; cases hr; exact samMarkRewriteExpr_exists_match lvl newPos inOrOrCase a a' m ha
  | _, .col .., _, _, hr | _, .lit _, _, _, hr | _, .cmp .., _, _, hr
  | _, .arith .., _, _, hr | _, .isNull _, _, _, hr | _, .isNotNull _, _, _, hr
  | _, .size _, _, _, hr | _, .abs _, _, _, hr | _, .strPred .., _, _, hr
  | _, .fn .., _, _, hr | _, .countStar, _, _, hr | _, .agg .., _, _, hr
  | _, .sub _, _, _, hr | _, .array _, _, _, hr => by simp [samMarkRewriteExpr] at hr
where
  samMarkRewriteArms_exists_match (lvl newPos : Nat) :
      ∀ (arms arms' : List (Expr × Expr)) (m : SamExistsMatch),
        samMarkRewriteArms lvl newPos arms = some (m, arms') →
        ∃ eEx, samMatchCorrelatedExists lvl newPos eEx = some m
    | [], _, _, hr => by simp [samMarkRewriteArms] at hr
    | (c, v) :: rest, _, m, hr => by
      simp only [samMarkRewriteArms] at hr
      cases hc : samMarkRewriteExpr lvl newPos true c with
      | some p => rw [hc] at hr; rcases p with ⟨m', c'⟩; cases hr; exact samMarkRewriteExpr_exists_match lvl newPos true c c' m hc
      | none =>
        rw [hc] at hr
        cases hv : samMarkRewriteExpr lvl newPos true v with
        | some p => rw [hv] at hr; rcases p with ⟨m', v'⟩; cases hr; exact samMarkRewriteExpr_exists_match lvl newPos true v v' m hv
        | none =>
          rw [hv] at hr
          cases hrest : samMarkRewriteArms lvl newPos rest with
          | none => rw [hrest] at hr; cases hr
          | some p => rw [hrest] at hr; rcases p with ⟨m', rest'⟩; cases hr; exact samMarkRewriteArms_exists_match lvl newPos rest rest' m hrest

private theorem samMarkRewriteList_exists_match (lvl newPos : Nat) :
    ∀ (fs fs' : List Expr) (m : SamExistsMatch),
      samMarkRewriteList lvl newPos fs = some (m, fs') →
      ∃ eEx, samMatchCorrelatedExists lvl newPos eEx = some m
  | [], _, _, hr => by simp [samMarkRewriteList] at hr
  | e :: rest, _, m, hr => by
    simp only [samMarkRewriteList] at hr
    cases he : samMarkRewriteExpr lvl newPos false e with
    | some p => rw [he] at hr; rcases p with ⟨m', e'⟩; cases hr; exact samMarkRewriteExpr_exists_match lvl newPos false e e' m he
    | none =>
      rw [he] at hr
      cases hrest : samMarkRewriteList lvl newPos rest with
      | none => rw [hrest] at hr; cases hr
      | some p => rw [hrest] at hr; rcases p with ⟨m', rest'⟩; cases hr; exact samMarkRewriteList_exists_match lvl newPos rest rest' m hrest

private theorem samMarkRewriteItems_exists_match (lvl newPos : Nat) :
    ∀ (its its' : List (Expr × String)) (m : SamExistsMatch),
      samMarkRewriteItems lvl newPos its = some (m, its') →
      ∃ eEx, samMatchCorrelatedExists lvl newPos eEx = some m
  | [], _, _, hr => by simp [samMarkRewriteItems] at hr
  | (e, _) :: rest, _, m, hr => by
    simp only [samMarkRewriteItems] at hr
    cases he : samMarkRewriteExpr lvl newPos false e with
    | some p => rw [he] at hr; rcases p with ⟨m', e'⟩; cases hr; exact samMarkRewriteExpr_exists_match lvl newPos false e e' m he
    | none =>
      rw [he] at hr
      cases hrest : samMarkRewriteItems lvl newPos rest with
      | none => rw [hrest] at hr; cases hr
      | some p => rw [hrest] at hr; rcases p with ⟨m', rest'⟩; cases hr; exact samMarkRewriteItems_exists_match lvl newPos rest rest' m hrest

private theorem samMarkRewriteList_holdsAll (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α)
    (m : SamExistsMatch)
    (hMarkVal : ∀ eEx, samMatchCorrelatedExists S.length lv.length eEx = some m →
      evalExpr db (S ++ [lv ++ [r]]) [] (.isNotNull (.col S.length lv.length "__mark")) =
        evalExpr db (S ++ [lv]) [] eEx) :
    ∀ (fs fs' : List Expr),
      samMarkRewriteList S.length lv.length fs = some (m, fs') →
      exprsAllCols none (samOuterPosOk S.length lv.length) 0 fs = true →
      holdsAll db (S ++ [lv ++ [r]]) fs' = holdsAll db (S ++ [lv]) fs
  | [], _, hr, _ => by simp [samMarkRewriteList] at hr
  | e :: rest, fs', hr, hok => by
    simp only [exprsAllCols, Bool.and_eq_true] at hok
    simp only [samMarkRewriteList] at hr
    cases he : samMarkRewriteExpr S.length lv.length false e with
    | some p =>
      rw [he] at hr; rcases p with ⟨m', e'⟩; cases hr
      have hRestEq : holdsAll db (S ++ [lv ++ [r]]) rest = holdsAll db (S ++ [lv]) rest := by
        rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
        have := evalValues_mapCols (samOuterPosOkSpec db S.length lv.length S lv r rfl rfl)
          ⟨[], rfl, rfl⟩ .nil rest hok.2
        simpa only [exprsMapCols_id none 0 rest] using congrArg (List.all · isTrue) this
      simp only [holdsAll, samMarkRewriteExpr_eval db S lv r [] [] .nil m hMarkVal false e e' he hok.1, hRestEq]
    | none =>
      rw [he] at hr
      cases hrest : samMarkRewriteList S.length lv.length rest with
      | none => rw [hrest] at hr; cases hr
      | some p =>
        rw [hrest] at hr; rcases p with ⟨m', rest'⟩; cases hr
        simp only [holdsAll, sam_evalExpr_outerPosOk db S lv r [] [] .nil e hok.1,
          samMarkRewriteList_holdsAll db S lv r m hMarkVal rest rest' hrest hok.2]

private theorem samMarkRewriteItems_evalItems (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α)
    (grp1 grp2 : List (Level α))
    (hgrp : Forall2 (fun l1 l2 => ∃ ext : Stack α,
      S ++ [l1] = S ++ (lv :: ext) ∧ S ++ [l2] = S ++ ((lv ++ [r]) :: ext)) grp1 grp2)
    (m : SamExistsMatch)
    (hMarkVal : ∀ eEx, samMatchCorrelatedExists S.length lv.length eEx = some m →
      evalExpr db (S ++ [lv ++ [r]]) grp2 (.isNotNull (.col S.length lv.length "__mark")) =
        evalExpr db (S ++ [lv]) grp1 eEx) :
    ∀ (its its' : List (Expr × String)),
      samMarkRewriteItems S.length lv.length its = some (m, its') →
      itemsAllCols none (samOuterPosOk S.length lv.length) 0 its = true →
      evalItems db (S ++ [lv ++ [r]]) grp2 its' = evalItems db (S ++ [lv]) grp1 its
  | [], _, hr, _ => by simp [samMarkRewriteItems] at hr
  | (e, nm) :: rest, its', hr, hok => by
    simp only [itemsAllCols, Bool.and_eq_true] at hok
    simp only [samMarkRewriteItems] at hr
    cases he : samMarkRewriteExpr S.length lv.length false e with
    | some p =>
      rw [he] at hr; rcases p with ⟨m', e'⟩; cases hr
      have hRestEq : evalItems db (S ++ [lv ++ [r]]) grp2 rest = evalItems db (S ++ [lv]) grp1 rest :=
        sam_evalItems_outerPosOk db S lv r grp1 grp2 hgrp rest hok.2
      simp only [evalItems, samMarkRewriteExpr_eval db S lv r grp1 grp2 hgrp m hMarkVal false e e' he hok.1, hRestEq]
    | none =>
      rw [he] at hr
      cases hrest : samMarkRewriteItems S.length lv.length rest with
      | none => rw [hrest] at hr; cases hr
      | some p =>
        rw [hrest] at hr; rcases p with ⟨m', rest'⟩; cases hr
        simp only [evalItems, sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp e hok.1,
          samMarkRewriteItems_evalItems db S lv r grp1 grp2 hgrp m hMarkVal rest rest' hrest hok.2]
where
  sam_evalItems_outerPosOk (db : Tables α) (S : Stack α) (lv : Level α) (r : Row α)
      (grp1 grp2 : List (Level α))
      (hgrp : Forall2 (fun l1 l2 => ∃ ext : Stack α,
        S ++ [l1] = S ++ (lv :: ext) ∧ S ++ [l2] = S ++ ((lv ++ [r]) :: ext)) grp1 grp2) :
      ∀ (its : List (Expr × String)),
        itemsAllCols none (samOuterPosOk S.length lv.length) 0 its = true →
        evalItems db (S ++ [lv ++ [r]]) grp2 its = evalItems db (S ++ [lv]) grp1 its
    | [], _ => rfl
    | (e, nm) :: rest, hok => by
      simp only [itemsAllCols, Bool.and_eq_true] at hok
      simp only [evalItems,
        sam_evalExpr_outerPosOk db S lv r grp1 grp2 hgrp e hok.1,
        sam_evalItems_outerPosOk db S lv r grp1 grp2 hgrp rest hok.2]

/-- Core `LEFT MARK` join lemma: appending `.leftJoin [.derived derivedSub] onCond` extends
each outer row `lv` with **exactly one** row `r_m` such that `(.isNotNull (.col lvl newPos "__mark"))`
evaluates identically to every `EXISTS` matching `m`. -/
private theorem samMarkLeftJoin_exact_one (db : Tables α) (S : Stack α) (lv : Level α)
    (m : SamExistsMatch)
    (hok : m.outerKey.allCols none (samOuterExprOk S.length lv.length) 0 = true) :
    let innerFilter' := exprsMapCols none (samShiftDown S.length) 0 m.innerFilter
    let derivedSub : Select :=
      .mk true [(.col S.length 0 m.innerKey, "__mark_k"), (.lit (.bool true), "__mark")]
        [.item (.table m.tbl)] innerFilter' none [] 0 none
    let onCond : Expr := .cmp .eq m.outerKey (.col S.length lv.length "__mark_k")
    ∃ r_m : Row α,
      evalFroms db S [.leftJoin [.derived derivedSub] onCond] [lv] = [lv ++ [r_m]] ∧
      ∀ (grp1 grp2 : List (Level α)) (eEx : Expr),
        samMatchCorrelatedExists S.length lv.length eEx = some m →
        evalExpr db (S ++ [lv ++ [r_m]]) grp2 (.isNotNull (.col S.length lv.length "__mark")) =
          evalExpr db (S ++ [lv]) grp1 eEx := by
  intro innerFilter' derivedSub onCond
  have hDerivedRows :
      evalSelect db S derivedSub =
        uniqueBy id (((db m.tbl).filter fun r => holdsAll db (S ++ [[r]]) innerFilter').map
          fun r => [("__mark_k", r m.innerKey), ("__mark", Scalar.ofLit (.bool true))]) := by
    change evalSelect db S (.mk true [(.col S.length 0 m.innerKey, "__mark_k"),
      (.lit (.bool true), "__mark")] [.item (.table m.tbl)] innerFilter' none [] 0 none) = _
    unfold evalSelect
    simp only [window, List.drop_zero, orderRows_nil, ↓reduceIte,
      evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.nil_append, List.filter_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp, evalItems, evalExpr, lookupCol]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  let P := fun row : OutRow α =>
    isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (lookupCell row "__mark_k"))
  have hMsEq :
      (evalFroms db S [.leftJoin [.derived derivedSub] onCond] [lv]) =
        (let ms := ((evalSelect db S derivedSub).filter P).map fun row => lv ++ [lookupCell row]
         if ms.isEmpty then [lv ++ [nullRow]] else ms) := by
    simp only [evalFroms, crossItems, evalItem, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_nil, List.map_map, List.filter_map]
    have hfilt : ((evalSelect db S derivedSub).filter
        ((fun lv' => isTrue (evalExpr db (S ++ [lv']) [] onCond)) ∘ ((fun row => lv ++ [row]) ∘ lookupCell))) =
        ((evalSelect db S derivedSub).filter P) := by
      apply List.filter_congr
      intro row _
      simp only [Function.comp, onCond, evalExpr]
      have hOkEq := samOuterExpr_eq_at_ext db S lv (lookupCell row) m.outerKey hok
      have hColEq : lookupCol (S ++ [lv ++ [lookupCell row]]) S.length lv.length "__mark_k" =
          lookupCell row "__mark_k" := by
        simp only [lookupCol]
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_cons_zero]
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      rw [hOkEq, hColEq]
    rw [hfilt]
    rfl
  have hNodup : (evalSelect db S derivedSub).Nodup := by
    rw [hDerivedRows]; exact uniqueBy_id_nodup _
  have hForm : ∀ row ∈ evalSelect db S derivedSub,
      ∃ v, row = [("__mark_k", v), ("__mark", Scalar.ofLit (.bool true))] := by
    intro row hrow
    rw [hDerivedRows, mem_uniqueBy_id, List.mem_map] at hrow
    obtain ⟨r, _, rfl⟩ := hrow
    exact ⟨r m.innerKey, rfl⟩
  have hLenLe1 : ((evalSelect db S derivedSub).filter P).length ≤ 1 := by
    refine sam_filter_length_le_one_of_nodup P (evalSelect db S derivedSub) hNodup ?_
    intro a ha b hb hPa hPb
    obtain ⟨va, rfl⟩ := hForm a ha
    obtain ⟨vb, rfl⟩ := hForm b hb
    simp only [P, lookupCell, beq_self_eq_true, List.find?_cons_of_pos] at hPa hPb
    obtain ⟨xa, hova, hva⟩ := (isTrue_cmpCell_eq_iff _ _).mp hPa
    obtain ⟨xb, hovb, hvb⟩ := (isTrue_cmpCell_eq_iff _ _).mp hPb
    rw [hva, hvb, ← hova, ← hovb]
  have hEmptyIff :
      ((evalSelect db S derivedSub).filter P).isEmpty =
      ((db m.tbl).filter fun r =>
        isTrue (cmpCell .eq (evalExpr db (S ++ [lv]) [] m.outerKey) (r m.innerKey)) &&
        holdsAll db (S ++ [[r]]) innerFilter').isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff]
    constructor
    · intro h r hr hcond
      simp only [Bool.and_eq_true] at hcond
      have hmem : [("__mark_k", r m.innerKey), ("__mark", Scalar.ofLit (.bool true))] ∈
          evalSelect db S derivedSub := by
        rw [hDerivedRows, mem_uniqueBy_id, List.mem_map]
        exact ⟨r, List.mem_filter.mpr ⟨hr, hcond.2⟩, rfl⟩
      have hPfalse := h _ hmem
      simp only [P, lookupCell, beq_self_eq_true, List.find?_cons_of_pos] at hPfalse
      exact hPfalse hcond.1
    · intro h row hrow hProw
      rw [hDerivedRows, mem_uniqueBy_id, List.mem_map] at hrow
      obtain ⟨r, hr, rfl⟩ := hrow
      rw [List.mem_filter] at hr
      simp only [P, lookupCell, beq_self_eq_true, List.find?_cons_of_pos] at hProw
      exact h r hr.1 (by simp [hProw, hr.2])
  have hIsNotNull : ∀ (r_m : Row α) (grp2 : List (Level α)),
      evalExpr db (S ++ [lv ++ [r_m]]) grp2 (.isNotNull (.col S.length lv.length "__mark")) =
        some (Scalar.ofBool (r_m "__mark").isSome) := by
    intro r_m grp2
    simp only [evalExpr, lookupCol]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  cases hms : (evalSelect db S derivedSub).filter P with
  | nil =>
    refine ⟨nullRow, ?_, ?_⟩
    · rw [hMsEq, hms]; rfl
    · intro grp1 grp2 eEx hMatch
      obtain ⟨_, _, hExVal⟩ := samMatchCorrelatedExists_spec db S lv eEx m hMatch
      have hExGrp : evalExpr db (S ++ [lv]) grp1 eEx = evalExpr db (S ++ [lv]) [] eEx := by
        cases eEx <;> try (simp [samMatchCorrelatedExists] at hMatch)
        rfl
      rw [hExGrp, hExVal, hIsNotNull]
      rw [hms] at hEmptyIff
      simp only [List.isEmpty_nil] at hEmptyIff
      rw [← hEmptyIff]
      rfl
  | cons row0 rs =>
    rw [hms] at hLenLe1 hEmptyIff
    cases rs with
    | cons _ _ => simp at hLenLe1
    | nil =>
      refine ⟨lookupCell row0, ?_, ?_⟩
      · rw [hMsEq, hms]; rfl
      · intro grp1 grp2 eEx hMatch
        obtain ⟨_, _, hExVal⟩ := samMatchCorrelatedExists_spec db S lv eEx m hMatch
        have hExGrp : evalExpr db (S ++ [lv]) grp1 eEx = evalExpr db (S ++ [lv]) [] eEx := by
          cases eEx <;> try (simp [samMatchCorrelatedExists] at hMatch)
          rfl
        rw [hExGrp, hExVal, hIsNotNull]
        have hrow0Mem : row0 ∈ evalSelect db S derivedSub := by
          have : row0 ∈ (evalSelect db S derivedSub).filter P := by rw [hms]; exact List.mem_cons_self ..
          exact (List.mem_filter.mp this).1
        obtain ⟨v0, rfl⟩ := hForm row0 hrow0Mem
        have hMarkTrue : lookupCell [("__mark_k", v0), ("__mark", Scalar.ofLit (.bool true))] "__mark" =
            some (Scalar.ofBool true) := by
          simp [lookupCell, Scalar.ofLit_bool]
        rw [hMarkTrue]
        simp only [Option.isSome_some]
        simp only [List.isEmpty_cons] at hEmptyIff
        rw [← hEmptyIff]
        rfl

private theorem samMarkJoinSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (samMarkJoinSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk dis items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      simp only [samMarkJoinSelect]
      split
      · rename_i hguard
        simp only [Bool.and_eq_true] at hguard
        obtain ⟨hItemsOk, hFilterOk⟩ := hguard
        have hFromLen : ∀ lv ∈ evalFroms db S froms [[]], lv.length = width froms := by
          intro lv hlv
          have := evalFroms_width_eq db S froms 0 [[]] (fun _ h => by simp at h; simp [h]) lv hlv
          simpa using this
        cases hfl : samMarkRewriteList S.length (width froms) filter with
        | some res =>
          rcases res with ⟨m, filter'⟩
          dsimp only
          let innerFilter' := exprsMapCols none (samShiftDown S.length) 0 m.innerFilter
          let derivedSub : Select :=
            .mk true [(.col S.length 0 m.innerKey, "__mark_k"), (.lit (.bool true), "__mark")]
              [.item (.table m.tbl)] innerFilter' none [] 0 none
          let onCond : Expr := .cmp .eq m.outerKey (.col S.length (width froms) "__mark_k")
          unfold evalSelect
          apply congrArg (fun out => window off lim (orderRows ord (if dis then uniqueBy id out else out)))
          rw [evalFroms_append, evalFroms_flatMap]
          have hKept : Forall2
              (fun lv2 lv1 => ∃ r, lv2 = lv1 ++ [r] ∧ lv1.length = width froms)
              (((evalFroms db S froms [[]]).flatMap fun lv =>
                  evalFroms db S [.leftJoin [.derived derivedSub] onCond] [lv]).filter
                fun lv' => holdsAll db (S ++ [lv']) filter')
              ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
            rw [List.filter_flatMap, sam_list_filter_eq_flatMap]
            refine Forall2.flatMap_same fun lv hlv => ?_
            have hlvLen : lv.length = width froms := hFromLen lv hlv
            obtain ⟨eEx0, hEx0⟩ := samMarkRewriteList_exists_match S.length (width froms) filter filter' m hfl
            have hok : m.outerKey.allCols none (samOuterExprOk S.length lv.length) 0 = true :=
              (samMatchCorrelatedExists_spec db S lv eEx0 m (hlvLen ▸ hEx0)).1
            obtain ⟨r_m, hStep, hMarkVal⟩ := samMarkLeftJoin_exact_one db S lv m hok
            have hStep' : evalFroms db S [.leftJoin [.derived derivedSub] onCond] [lv] = [lv ++ [r_m]] := by
              simpa only [hlvLen] using hStep
            rw [hStep']
            have hHoldsEq : holdsAll db (S ++ [lv ++ [r_m]]) filter' = holdsAll db (S ++ [lv]) filter :=
              samMarkRewriteList_holdsAll db S lv r_m m (fun eEx h => hMarkVal [] [] eEx h)
                filter filter' (hlvLen ▸ hfl) (hlvLen ▸ hFilterOk)
            simp only [List.filter_cons, List.filter_nil, hHoldsEq]
            cases holdsAll db (S ++ [lv]) filter with
            | false => exact .nil
            | true => exact .cons ⟨r_m, rfl, hlvLen⟩ .nil
          simp only [List.map_map]
          refine Forall2.map_eq (fun lv2 lv1 hrel => ?_) hKept
          obtain ⟨r, rfl, hlvLen⟩ := hrel
          simp only [Function.comp]
          exact evalItems_allCols_congr
            (R := fun _ S1 S2 => ∃ ext : Stack α,
              S1 = S ++ (lv1 :: ext) ∧ S2 = S ++ ((lv1 ++ [r]) :: ext))
            (fun _ _ _ lv' ⟨ext, h1, h2⟩ =>
              ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
            (fun _ _ _ _ h => by simp at h)
            (fun _ S1 S2 l pos c hR hp =>
              (samOuterPosOkSpec db S.length (width froms) S lv1 r rfl hlvLen).onCol 0 S1 S2 [] [] l pos c hR .nil hp)
            ⟨[], rfl, rfl⟩
            (.cons ⟨[], by simp only [List.dropLast_concat], by simp only [List.dropLast_concat]⟩ .nil)
            items hItemsOk
        | none =>
          cases hit : samMarkRewriteItems S.length (width froms) items with
          | none => rfl
          | some res =>
            rcases res with ⟨m, items'⟩
            dsimp only
            let innerFilter' := exprsMapCols none (samShiftDown S.length) 0 m.innerFilter
            let derivedSub : Select :=
              .mk true [(.col S.length 0 m.innerKey, "__mark_k"), (.lit (.bool true), "__mark")]
                [.item (.table m.tbl)] innerFilter' none [] 0 none
            let onCond : Expr := .cmp .eq m.outerKey (.col S.length (width froms) "__mark_k")
            unfold evalSelect
            apply congrArg (fun out => window off lim (orderRows ord (if dis then uniqueBy id out else out)))
            rw [evalFroms_append, evalFroms_flatMap]
            have hKept : Forall2
                (fun lv2 lv1 => ∃ r, lv2 = lv1 ++ [r] ∧ lv1.length = width froms ∧
                  ∀ (grp1 grp2 : List (Level α)) (eEx : Expr),
                    samMatchCorrelatedExists S.length lv1.length eEx = some m →
                    evalExpr db (S ++ [lv1 ++ [r]]) grp2 (.isNotNull (.col S.length lv1.length "__mark")) =
                      evalExpr db (S ++ [lv1]) grp1 eEx)
                (((evalFroms db S froms [[]]).flatMap fun lv =>
                    evalFroms db S [.leftJoin [.derived derivedSub] onCond] [lv]).filter
                  fun lv' => holdsAll db (S ++ [lv']) filter)
                ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
              rw [List.filter_flatMap, sam_list_filter_eq_flatMap]
              refine Forall2.flatMap_same fun lv hlv => ?_
              have hlvLen : lv.length = width froms := hFromLen lv hlv
              obtain ⟨eEx0, hEx0⟩ := samMarkRewriteItems_exists_match S.length (width froms) items items' m hit
              have hok : m.outerKey.allCols none (samOuterExprOk S.length lv.length) 0 = true :=
                (samMatchCorrelatedExists_spec db S lv eEx0 m (hlvLen ▸ hEx0)).1
              obtain ⟨r_m, hStep, hMarkVal⟩ := samMarkLeftJoin_exact_one db S lv m hok
              have hStep' : evalFroms db S [.leftJoin [.derived derivedSub] onCond] [lv] = [lv ++ [r_m]] := by
                simpa only [hlvLen] using hStep
              rw [hStep']
              have hHoldsEq : holdsAll db (S ++ [lv ++ [r_m]]) filter = holdsAll db (S ++ [lv]) filter := by
                rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
                have := evalValues_mapCols (samOuterPosOkSpec db S.length (width froms) S lv r_m rfl hlvLen)
                  ⟨[], rfl, rfl⟩ .nil filter hFilterOk
                simpa only [exprsMapCols_id none 0 filter] using congrArg (List.all · isTrue) this
              simp only [List.filter_cons, List.filter_nil, hHoldsEq]
              cases holdsAll db (S ++ [lv]) filter with
              | false => exact .nil
              | true => exact .cons ⟨r_m, rfl, hlvLen, hMarkVal⟩ .nil
            simp only [List.map_map]
            refine Forall2.map_eq (fun lv2 lv1 hrel => ?_) hKept
            obtain ⟨r, rfl, hlvLen, hMarkVal⟩ := hrel
            simp only [Function.comp]
            exact samMarkRewriteItems_evalItems db S lv1 r [lv1] [lv1 ++ [r]]
              (.cons ⟨[], rfl, rfl⟩ .nil) m (hMarkVal [lv1] [lv1 ++ [r]])
              items items' (hlvLen ▸ hit) (hlvLen ▸ hItemsOk)
      · rfl

/-- **`markJoinDecorrelate_sound`**: unconditionally preserves `evalQuery db` (exact rows,
multiplicities, and order). -/
theorem markJoinDecorrelate_sound (db : Tables α) (q : Query) :
    evalQuery db (markJoinDecorrelate q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (samMarkJoinSelect_sound db) [] q

end MarkJoinSound

/-! ## Component 4: `subq.table-to-derived` (`subqTableToDerived`) -/

/-- Collect all column names referenced at `(targetLvl, 0, c)` inside an `Expr`. -/
private def samCollectColAt (targetLvl : Nat) (e : Expr) : List String :=
  e.flatCollect (fun l p c => if l == targetLvl && p == 0 then [c] else [])

private def samCollectColsAt (targetLvl : Nat) (es : List Expr) : List String :=
  exprsFlatCollect (fun l p c => if l == targetLvl && p == 0 then [c] else []) es

/-- Normalize an `EXISTS` subquery over a bare base table with multiple filters (local
uncorrelated filters plus correlated filters) into a uniform derived-table semi-join shape. -/
private def samTableToDerivedSub (lvl : Nat) : Select → Select
  | q@(.mk _ _ [.item (.table tbl)] subFilter none _ 0 lim') =>
    if lim' == some 0 then q
    else
      let isLocal : Expr → Bool := fun e => e.allCols none (samInnerFilterOk lvl) 0
      let innerFs := subFilter.filter isLocal
      let corrFs := subFilter.filter fun e => !isLocal e
      if !innerFs.isEmpty && !corrFs.isEmpty &&
         exprsFlatAll .recurse (fun l p _ => l != lvl + 1 || p == 0) corrFs then
        let neededCols := uniqueBy id (samCollectColsAt (lvl + 1) corrFs)
        let projItems := neededCols.map fun c => (.col (lvl + 1) 0 c, c)
        let derivedTbl : Select :=
          .mk false projItems [.item (.table tbl)] innerFs none [] 0 none
        .mk false [(.lit (.int 1), "_")] [.item (.derived derivedTbl)] corrFs none [] 0 none
      else q
  | q => q

/-- Normalize `EXISTS` and `NOT EXISTS` predicates inside an `Expr` at outer level `lvl`. -/
private def samTableToDerivedExpr (lvl : Nat) : Expr → Expr
  | .exists q => .exists (samTableToDerivedSub lvl q)
  | .and a b => .and (samTableToDerivedExpr lvl a) (samTableToDerivedExpr lvl b)
  | .or a b => .or (samTableToDerivedExpr lvl a) (samTableToDerivedExpr lvl b)
  | .not a => .not (samTableToDerivedExpr lvl a)
  | e => e

private def samTableToDerivedSelect (lvl : Nat) : Select → Select
  | .mk dis items froms filter grp ord off lim =>
    .mk dis items froms (filter.map (samTableToDerivedExpr lvl)) grp ord off lim
  | q => q

/-- **`subq.table-to-derived`**: Normalizes `EXISTS` / `NOT EXISTS` over a bare base table
with multiple filters into a uniform derived-table semi-join shape. -/
def subqTableToDerived (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) samTableToDerivedSelect 0

private theorem samTableToDerivedSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (samTableToDerivedSelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem subqTableToDerived_outputNames (q : Query) :
    (subqTableToDerived q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ samTableToDerivedSelect_outputNames 0 q

section TableToDerivedSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem sam_holdsAll_partition (db : Tables α) (T : Stack α) (p : Expr → Bool) :
    ∀ (fs : List Expr),
      holdsAll db T fs = (holdsAll db T (fs.filter p) && holdsAll db T (fs.filter fun e => !p e))
  | [] => rfl
  | e :: rest => by
    simp only [List.filter_cons]
    cases hp : p e with
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, holdsAll, Bool.and_assoc]
      rw [sam_holdsAll_partition db T p rest]
    | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, holdsAll]
      rw [sam_holdsAll_partition db T p rest]
      cases isTrue (evalExpr db T [] e) <;> cases holdsAll db T (rest.filter p) <;> rfl

private theorem sam_evalSelect_tableToDerivedSub_isEmpty (db : Tables α) (S : Stack α) (lv : Level α)
    (q : Select) :
    (evalSelect db (S ++ [lv]) (samTableToDerivedSub S.length q)).isEmpty =
      (evalSelect db (S ++ [lv]) q).isEmpty := by
  unfold samTableToDerivedSub
  split
  · rename_i dis items tbl subFilter ord lim'
    by_cases hlim0 : lim' = some 0
    · simp [hlim0]
    · have hlim0F : (lim' == some 0) = false := beq_false_of_ne hlim0
      simp only [hlim0F, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨_, _⟩, hFlatOk⟩ := hcond
        let isLocal : Expr → Bool := fun e => e.allCols none (samInnerFilterOk S.length) 0
        let innerFs := subFilter.filter isLocal
        let corrFs := subFilter.filter fun e => !isLocal e
        let neededCols := uniqueBy id (samCollectColsAt (S.length + 1) corrFs)
        let projItems : List (Expr × String) := neededCols.map fun c => (Expr.col (S.length + 1) 0 c, c)
        let derivedTbl : Select :=
          .mk false projItems [.item (.table tbl)] innerFs none [] 0 none
        rw [sam_evalSelect_singleTable_isEmpty db (S ++ [lv]) dis items tbl subFilter ord lim' hlim0]
        have hLhs : (evalSelect db (S ++ [lv])
            (.mk false [(.lit (.int 1), "_")] [.item (.derived derivedTbl)] corrFs none [] 0 none)).isEmpty =
            (((db tbl).filter fun r => holdsAll db ((S ++ [lv]) ++ [[r]]) innerFs).filter fun r =>
              holdsAll db ((S ++ [lv]) ++ [[lookupCell (neededCols.map fun c => (c, r c))]]) corrFs).isEmpty := by
          unfold evalSelect
          simp only [window, List.drop_zero, orderRows_nil, Bool.false_eq_true, ↓reduceIte,
            sam_isEmpty_map, evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.nil_append, List.filter_map, List.map_map]
          have hDer : evalSelect db (S ++ [lv]) derivedTbl =
              ((db tbl).filter fun r => holdsAll db ((S ++ [lv]) ++ [[r]]) innerFs).map
                fun r => neededCols.map fun c => (c, r c) := by
            change evalSelect db (S ++ [lv]) (.mk false projItems [.item (.table tbl)] innerFs none [] 0 none) = _
            unfold evalSelect
            simp only [window, List.drop_zero, orderRows_nil, Bool.false_eq_true, ↓reduceIte,
              evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              List.nil_append, List.filter_map, List.map_map]
            apply List.map_congr_left
            intro r _
            simp only [Function.comp, evalItems_eq, projItems, List.map_map]
            apply List.map_congr_left
            intro c _
            simp only [Function.comp, evalExpr, lookupCol]
            rw [List.getElem?_append_right (by simp)]
            have hsub : S.length + 1 - (S ++ [lv]).length = 0 := by simp
            rw [hsub]
            simp
          rw [hDer, List.filter_map, sam_isEmpty_map]
          rfl
        rw [hLhs]
        have hCorrEq : ∀ r : Row α,
            holdsAll db ((S ++ [lv]) ++ [[lookupCell (neededCols.map fun c => (c, r c))]]) corrFs =
            holdsAll db ((S ++ [lv]) ++ [[r]]) corrFs := by
          intro r
          rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
          have hNodupCols : neededCols.Nodup := uniqueBy_id_nodup _
          have hVals : evalValues db ((S ++ [lv]) ++ [[lookupCell (neededCols.map fun c => (c, r c))]]) []
              (exprsFlatMapCols Expr.col corrFs) =
              evalValues db ((S ++ [lv]) ++ [[r]]) [] corrFs := by
            refine evalValues_flatMapCols
              (db := db) (agg := .recurse)
              (p := fun l p _ => l != S.length + 1 || p == 0)
              (f := Expr.col)
              (R := fun S1 S2 => S1 = (S ++ [lv]) ++ [[r]] ∧
                S2 = (S ++ [lv]) ++ [[lookupCell (neededCols.map fun c => (c, r c))]])
              (Q := fun l p c => l = S.length + 1 → p = 0 → c ∈ neededCols)
              ?_ ⟨rfl, rfl⟩ .nil (by intro h; cases h) corrFs hFlatOk ?_
            · intro S1 S2 _ l p c ⟨h1, h2⟩ hp hQ
              subst h1; subst h2
              simp only [evalExpr, lookupCol]
              have hlen : (S ++ [lv]).length = S.length + 1 := by simp
              by_cases hl : l < (S ++ [lv]).length
              · rw [List.getElem?_append_left hl, List.getElem?_append_left hl]
              · by_cases heq : l = S.length + 1
                · subst heq
                  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hp
                  subst hp
                  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
                  have hsub : S.length + 1 - (S ++ [lv]).length = 0 := by omega
                  rw [hsub]
                  simp only [List.getElem?_cons_zero]
                  have hcMem : c ∈ neededCols := hQ rfl rfl
                  have hMapFst : (neededCols.map fun c => (c, r c)).map Prod.fst = neededCols := by
                    induction neededCols with
                    | nil => rfl
                    | cons x xs ih => simp [ih]
                  exact lookupCell_nodup_mem (hMapFst.symm ▸ hNodupCols)
                    (List.mem_map.mpr ⟨c, hcMem, rfl⟩)
                · have hgt : (S ++ [lv]).length + 1 ≤ l := by omega
                  rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
            · intro l p c hmem hl hp
              subst hl; subst hp
              have hIn : c ∈ samCollectColsAt (S.length + 1) corrFs :=
                mem_exprsFlatCollect_of_mem_exprsFlatCols corrFs hmem (by simp)
              exact mem_uniqueBy_id.mpr hIn
          simpa only [exprsFlatMapCols_id corrFs] using congrArg (List.all · isTrue) hVals
        have hFilterEq : (((db tbl).filter fun r => holdsAll db ((S ++ [lv]) ++ [[r]]) innerFs).filter fun r =>
            holdsAll db ((S ++ [lv]) ++ [[lookupCell (neededCols.map fun c => (c, r c))]]) corrFs) =
            ((db tbl).filter fun r => holdsAll db ((S ++ [lv]) ++ [[r]]) subFilter) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro r _
          rw [hCorrEq r, sam_holdsAll_partition db ((S ++ [lv]) ++ [[r]]) isLocal subFilter, Bool.and_comm]
        rw [hFilterEq]
      · rfl
  · rfl

private theorem samTableToDerivedExpr_eval (db : Tables α) (S : Stack α) (lv : Level α) :
    ∀ e : Expr, evalExpr db (S ++ [lv]) [] (samTableToDerivedExpr S.length e) = evalExpr db (S ++ [lv]) [] e
  | .exists q => by
    simp only [samTableToDerivedExpr, evalExpr, sam_evalSelect_tableToDerivedSub_isEmpty]
  | .and a b => by
    simp only [samTableToDerivedExpr, evalExpr,
      samTableToDerivedExpr_eval db S lv a, samTableToDerivedExpr_eval db S lv b]
  | .or a b => by
    simp only [samTableToDerivedExpr, evalExpr,
      samTableToDerivedExpr_eval db S lv a, samTableToDerivedExpr_eval db S lv b]
  | .not a => by
    simp only [samTableToDerivedExpr, evalExpr, samTableToDerivedExpr_eval db S lv a]
  | .col .. | .lit _ | .cmp .. | .arith .. | .isNull _ | .isNotNull _
  | .caseWhen .. | .size _ | .abs _ | .strPred .. | .fn .. | .countStar
  | .agg .. | .sub _ | .array _ => rfl

private theorem samTableToDerivedSelect_sound (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (samTableToDerivedSelect S.length q) = evalSelect db S q
  | .mk dis items froms filter grp ord off lim => by
    simp only [samTableToDerivedSelect]
    refine evalSelect_mk_congr db S S dis items items froms froms
      (filter.map (samTableToDerivedExpr S.length)) filter grp grp ord off lim ?_ (fun _ => rfl) (fun _ => rfl)
    apply List.filter_congr
    intro lv _
    induction filter with
    | nil => rfl
    | cons f rest ih =>
      simp only [List.map_cons, holdsAll, samTableToDerivedExpr_eval db S lv f, ih]
  | .unionAll _ _ _ => rfl

/-- **`subqTableToDerived_sound`**: unconditionally preserves `evalQuery db` (exact rows,
multiplicities, and order). -/
theorem subqTableToDerived_sound (db : Tables α) (q : Query) :
    evalQuery db (subqTableToDerived q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (samTableToDerivedSelect_sound db) [] q

end TableToDerivedSound

/-! ## Component 5: `subq.unnest-uncollect` (`unnestCorrelateDecorrelate`) -/

/-- Flatten `LATERAL (SELECT u.value AS value FROM UNNEST(arr) AS u)` directly into
`Item.unnest arr` whenever `arr` references only outer levels `≤ lvl`. -/
private def samUnnestItem (lvl : Nat) : Item → Item
  | .lateral (.mk false [(.col l 0 "value", "value")] [.item (.unnest arr)] [] none [] 0 none) =>
    if l == lvl + 1 && arr.allCols none (fun l' _ _ => l' ≤ lvl) 0 then
      .unnest arr
    else
      .lateral (.mk false [(.col l 0 "value", "value")] [.item (.unnest arr)] [] none [] 0 none)
  | it => it

/-- Match `LATERAL (SELECT u.value AS colName FROM UNNEST(arr) AS u)` for arbitrary `colName`. -/
private def samMatchLateralUnnest (lvl : Nat) : Item → Option (Expr × String)
  | .lateral (.mk false [(.col l 0 "value", colName)] [.item (.unnest arr)] [] none [] 0 none) =>
    if l == lvl + 1 && arr.allCols none (fun l' _ _ => l' ≤ lvl) 0 then
      some (arr, colName)
    else none
  | _ => none

/-- Find the first `From.item (.lateral (SELECT u.value AS colName FROM UNNEST(arr)))`
in `froms`, returning `(pre, arr, colName, post)`. -/
private def samSplitLateralUnnest (lvl : Nat) :
    List From → Option (List From × Expr × String × List From)
  | [] => none
  | .item it :: rest =>
    match samMatchLateralUnnest lvl it with
    | some (arr, colName) => some ([], arr, colName, rest)
    | none =>
      match samSplitLateralUnnest lvl rest with
      | some (pre, arr, colName, post) => some (.item it :: pre, arr, colName, post)
      | none => none
  | f :: rest =>
    match samSplitLateralUnnest lvl rest with
    | some (pre, arr, colName, post) => some (f :: pre, arr, colName, post)
    | none => none

/-- Column guard when renaming `(lvl, pos, colName)` to `(lvl, pos, "value")`:
every reference at `(lvl, pos, c)` must name `colName`. -/
private def samUnnestAliasOk (lvl pos : Nat) (colName : String) (l p : Nat) (c : String) : Bool :=
  l != lvl || p != pos || c == colName

/-- Rename `(lvl, pos, colName)` to `(lvl, pos, "value")`. -/
private def samUnnestAliasRemap (lvl pos : Nat) (colName : String) (l p : Nat) (c : String) : Expr :=
  if l == lvl && p == pos && c == colName then .col lvl pos "value" else .col l p c

/-- Flatten a `LATERAL (SELECT u.value AS colName FROM UNNEST(arr))` with arbitrary alias
`colName` into `From.item (.unnest arr)` and remap references from `colName` to `"value"`. -/
private def samUnnestSelect (lvl : Nat) : Select → Select
  | q@(.mk dis items froms filter grp ord off lim) =>
    match samSplitLateralUnnest lvl froms with
    | some (pre, arr, colName, post) =>
      let pos := width pre
      let ok := samUnnestAliasOk lvl pos colName
      if fromsAllCols (some 0) ok 0 post &&
         exprsAllCols (some 0) ok 1 filter &&
         itemsAllCols (some 0) ok 1 items &&
         optExprsAllCols (some 0) ok 1 grp then
        let remap := samUnnestAliasRemap lvl pos colName
        let post' := fromsMapCols (some 0) remap 0 post
        let filter' := exprsMapCols (some 0) remap 1 filter
        let items' := itemsMapCols (some 0) remap 1 items
        let grp' := optExprsMapCols (some 0) remap 1 grp
        .mk dis items' (pre ++ [.item (.unnest arr)] ++ post') filter' grp' ord off lim
      else q
    | none => q
  | q => q

/-- **`subq.unnest-uncollect`**: Flattens correlated
`LATERAL (SELECT u.value [AS alias] FROM UNNEST(outer.arr) AS u)` directly into
`Item.unnest outer.arr` in the enclosing `SELECT`. -/
def unnestCorrelateDecorrelate (q : Query) : Query :=
  q.transformBottomUp samUnnestItem samUnnestSelect 0

private theorem samUnnestSelect_outputNames (lvl : Nat) (q : Select) :
    (samUnnestSelect lvl q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk dis items froms filter grp ord off lim =>
    simp only [samUnnestSelect]
    cases samSplitLateralUnnest lvl froms with
    | none => rfl
    | some res =>
      rcases res with ⟨pre, arr, colName, post⟩
      dsimp only
      split
      · simp [Select.outputNames, itemsMapCols_names]
      · rfl

theorem unnestCorrelateDecorrelate_outputNames (q : Query) :
    (unnestCorrelateDecorrelate q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ samUnnestSelect_outputNames 0 q

section UnnestSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem sam_evalExpr_arrAtSub (db : Tables α) (S : Stack α) (lv : Level α)
    (arr : Expr) (harr : arr.allCols none (fun l _ _ => l ≤ S.length) 0 = true) :
    evalExpr db (S ++ [lv, []]) [] arr = evalExpr db (S ++ [lv]) [] arr := by
  refine evalExpr_allCols_congr
    (R := fun _ T1 T2 => ∃ ext : Stack α, T1 = S ++ [lv] ++ ext ∧ T2 = S ++ [lv, []] ++ ext)
    (fun _ _ _ lv' ⟨ext, h1, h2⟩ =>
      ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
    (fun _ _ _ _ h => by simp at h)
    (fun _ T1 T2 l pos c ⟨ext, h1, h2⟩ hp => by
      subst h1; subst h2
      simp only [decide_eq_true_eq] at hp
      simp only [lookupCol]
      by_cases hlt : l < S.length
      · rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · have heq : l = S.length := by omega
        subst heq
        rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
        simp)
    ⟨[], by simp, by simp⟩ .nil arr harr

private theorem sam_evalItem_lateralUnnest (db : Tables α) (S : Stack α) (lv : Level α)
    (arr : Expr) (colName : String)
    (harr : arr.allCols none (fun l _ _ => l ≤ S.length) 0 = true) :
    evalItem db S lv (.lateral (.mk false [(.col (S.length + 1) 0 "value", colName)]
        [.item (.unnest arr)] [] none [] 0 none)) =
      ((evalExpr db (S ++ [lv]) [] arr).toList.flatMap Scalar.elements).map
        (fun v c => if c = colName then v else none) := by
  simp only [evalItem]
  unfold evalSelect
  simp only [window, List.drop_zero, orderRows_nil, Bool.false_eq_true, ↓reduceIte,
    evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
    List.filter_map, List.map_map, holdsAll]
  have hArrEq : evalExpr db ((S ++ [lv]) ++ [[]]) [] arr = evalExpr db (S ++ [lv]) [] arr := by
    rw [List.append_assoc]
    exact sam_evalExpr_arrAtSub db S lv arr harr
  rw [hArrEq]
  have hFiltAll : (((evalExpr db (S ++ [lv]) [] arr).toList.flatMap Scalar.elements).filter
      (fun _ => true)) =
      ((evalExpr db (S ++ [lv]) [] arr).toList.flatMap Scalar.elements) :=
    List.filter_eq_self.mpr fun _ _ => rfl
  change ((((evalExpr db (S ++ [lv]) [] arr).toList.flatMap Scalar.elements).filter (fun _ => true)).map _) = _
  rw [hFiltAll]
  apply List.map_congr_left
  intro v _
  funext c
  simp only [Function.comp, evalItems, evalExpr, lookupCol]
  rw [List.getElem?_append_right (by simp)]
  have hsub : S.length + 1 - (S ++ [lv]).length = 0 := by simp
  rw [hsub]
  simp only [List.getElem?_cons_zero, ↓reduceIte, lookupCell, List.find?_cons]
  by_cases hc : c = colName
  · subst hc; simp
  · have hne : (colName == c) = false := beq_false_of_ne (Ne.symm hc)
    simp [hne, hc]

private theorem samUnnestItem_sound (db : Tables α) (S : Stack α) (lv : Level α) (it : Item) :
    evalItem db S lv (samUnnestItem S.length it) = evalItem db S lv it := by
  unfold samUnnestItem
  split
  · rename_i l arr
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, harr⟩ := hcond
      rw [sam_evalItem_lateralUnnest db S lv arr "value" harr]
      rfl
    · rfl
  · rfl

private theorem samSplitLateralUnnest_spec (lvl : Nat) :
    ∀ (froms pre post : List From) (arr : Expr) (colName : String),
      samSplitLateralUnnest lvl froms = some (pre, arr, colName, post) →
      arr.allCols none (fun l _ _ => l ≤ lvl) 0 = true ∧
      froms = pre ++ [.item (.lateral (.mk false [(.col (lvl + 1) 0 "value", colName)]
        [.item (.unnest arr)] [] none [] 0 none))] ++ post
  | [], _, _, _, _, h => by simp [samSplitLateralUnnest] at h
  | .item it :: rest, pre, post, arr, colName, h => by
    simp only [samSplitLateralUnnest] at h
    cases hm : samMatchLateralUnnest lvl it with
    | some p =>
      rw [hm] at h
      rcases p with ⟨arr', cn'⟩
      cases h
      unfold samMatchLateralUnnest at hm
      split at hm
      · rename_i l arr0 cn0
        split at hm
        · rename_i hcond
          cases hm
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨rfl, harr⟩ := hcond
          exact ⟨harr, rfl⟩
        · cases hm
      · cases hm
    | none =>
      rw [hm] at h
      cases hs : samSplitLateralUnnest lvl rest with
      | none => rw [hs] at h; cases h
      | some res =>
        rw [hs] at h
        rcases res with ⟨pre', arr', cn', post'⟩
        cases h
        obtain ⟨harr, hEq⟩ := samSplitLateralUnnest_spec lvl rest pre' post arr colName hs
        exact ⟨harr, by simp [hEq]⟩
  | .leftJoin is on :: rest, pre, post, arr, colName, h => by
    simp only [samSplitLateralUnnest] at h
    cases hs : samSplitLateralUnnest lvl rest with
    | none => rw [hs] at h; cases h
    | some res =>
      rw [hs] at h
      rcases res with ⟨pre', arr', cn', post'⟩
      cases h
      obtain ⟨harr, hEq⟩ := samSplitLateralUnnest_spec lvl rest pre' post arr colName hs
      exact ⟨harr, by simp [hEq]⟩

private def SamUnnestLvRel (pos : Nat) (colName : String) (lv1 lv2 : Level α) : Prop :=
  (∃ (pLv : Level α) (v : Option α) (suf : Level α),
    pLv.length = pos ∧
    lv1 = pLv ++ [(fun c => if c = colName then v else none)] ++ suf ∧
    lv2 = pLv ++ [(fun c => if c = "value" then v else none)] ++ suf) ∨
  (lv1 = [] ∧ lv2 = [])

private theorem samUnnestAliasSpec (db : Tables α) (lvl pos : Nat) (colName : String) (S : Stack α)
    (hS : S.length = lvl) :
    MapColsSpec db (some 0) (samUnnestAliasOk lvl pos colName) (samUnnestAliasRemap lvl pos colName)
      (fun d S1 S2 => d ≥ 1 ∧ ∃ (lv1 lv2 : Level α) (ext : Stack α),
        SamUnnestLvRel pos colName lv1 lv2 ∧
        S1 = S ++ (lv1 :: ext) ∧ S2 = S ++ (lv2 :: ext)) where
  push d _ _ lv' hR _ := by
    rcases hR with ⟨hd, lv1, lv2, ext, hlv, h1, h2⟩
    exact ⟨by simp [nextDepth], lv1, lv2, ext ++ [lv'], hlv,
      by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩
  onStop d _ _ hR hstop := by
    rcases hR with ⟨hd, _⟩
    simp only [beq_iff_eq, Option.some.injEq] at hstop
    omega
  onCol d S1 S2 _ _ l p c hR _ hp := by
    rcases hR with ⟨_, lv1, lv2, ext, hlv, h1, h2⟩
    subst h1; subst h2
    simp only [samUnnestAliasOk, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp
    simp only [samUnnestAliasRemap]
    rcases hlv with ⟨pre, v, suf, hpre, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hmatch : l = lvl ∧ p = pos
      · rcases hmatch with ⟨rfl, rfl⟩
        have hc : c = colName := by
          rcases hp with (h | h) | h
          · exact absurd rfl h
          · exact absurd rfl h
          · exact h
        subst hc
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, evalExpr, lookupCol]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        simp only [hS, Nat.sub_self, List.getElem?_cons_zero]
        simp [List.append_assoc, hpre]
      · have hf : (l == lvl && p == pos && c == colName) = false := by
          cases hl : (l == lvl) <;> cases hp' : (p == pos) <;> simp_all
        rw [hf]
        simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol]
        by_cases hlt : l < S.length
        · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
        · by_cases heq : l = lvl
          · subst heq
            have hpne : p ≠ pos := fun h => hmatch ⟨rfl, h⟩
            rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
            simp only [hS, Nat.sub_self, List.getElem?_cons_zero]
            rw [getElem?_mid_ne pre suf _ _ p (by omega)]
          · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
            have hsub : l - S.length = (l - S.length - 1) + 1 := by omega
            rw [hsub]
            simp
    · by_cases hmatch : l = lvl ∧ p = pos ∧ c = colName
      · rcases hmatch with ⟨rfl, rfl, rfl⟩
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, evalExpr, lookupCol]
        simp [hS]
      · have hf : (l == lvl && p == pos && c == colName) = false := by
          cases hl : (l == lvl) <;> cases hp' : (p == pos) <;> cases hc : (c == colName) <;> simp_all
        rw [hf]
        simp only [Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol]

private theorem sam_evalItem_unnestAlias (db : Tables α) (S : Stack α) (pos : Nat) (colName : String)
    (lv1 lv2 : Level α) (hlv : SamUnnestLvRel pos colName lv1 lv2) (it : Item)
    (hit : it.allCols (some 0) (samUnnestAliasOk S.length pos colName) 0 = true) :
    evalItem db S lv2 (it.mapCols (some 0) (samUnnestAliasRemap S.length pos colName) 0) =
      evalItem db S lv1 it := by
  have hSpec := samUnnestAliasSpec db S.length pos colName S rfl
  have hR1 : 1 ≥ 1 ∧ ∃ (a b : Level α) (ext : Stack α),
      SamUnnestLvRel pos colName a b ∧ S ++ [lv1] = S ++ (a :: ext) ∧ S ++ [lv2] = S ++ (b :: ext) :=
    ⟨Nat.le_refl 1, lv1, lv2, [], hlv, rfl, rfl⟩
  cases it with
  | table _ => simp [Item.mapCols, evalItem]
  | windowAgg _ _ _ _ => simp [Item.mapCols, evalItem]
  | derived _ => simp [Item.mapCols, evalItem]
  | magicRecTrail _ _ _ _ _ _ _ _ _ _ => simp [Item.mapCols, evalItem]
  | lateral q =>
    simp only [Item.allCols, nextDepth] at hit
    simp only [Item.mapCols, nextDepth, evalItem]
    rw [evalSelect_mapCols hSpec hR1 q hit]
  | unnest e =>
    simp only [Item.allCols, nextDepth] at hit
    simp only [Item.mapCols, nextDepth, evalItem]
    rw [evalExpr_mapCols hSpec hR1 .nil e hit]
  | reach et near far tt tk sk =>
    simp only [Item.allCols, nextDepth] at hit
    simp only [Item.mapCols, nextDepth, evalItem]
    rw [evalValues_mapCols hSpec hR1 .nil sk hit]
  | minDepthReach et near far tt tk sk =>
    simp only [Item.allCols, nextDepth] at hit
    simp only [Item.mapCols, nextDepth, evalItem]
    rw [evalValues_mapCols hSpec hR1 .nil sk hit]
  | recTrail et near far eid tt tk tc md sk sc prior kf =>
    simp only [Item.allCols, nextDepth, Bool.and_eq_true] at hit
    simp only [Item.mapCols, nextDepth, evalItem]
    rw [evalValues_mapCols hSpec hR1 .nil sk hit.1.1.1,
      evalNamedExprs_mapCols hSpec hR1 .nil sc hit.1.1.2,
      evalValueLists_mapCols hSpec hR1 .nil prior hit.1.2,
      evalKeyFilters_mapCols hSpec hR1 .nil kf hit.2]

private theorem sam_lvRel_append_row {pos : Nat} {colName : String} {lv1 lv2 : Level α}
    (hlv : SamUnnestLvRel pos colName lv1 lv2) (hpos : lv1 ≠ [] ∨ lv2 ≠ []) (r : Row α) :
    SamUnnestLvRel pos colName (lv1 ++ [r]) (lv2 ++ [r]) := by
  rcases hlv with ⟨pLv, v, suf, hpLv, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨pLv, v, suf ++ [r], hpLv, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  · simp at hpos

private theorem sam_crossItems_unnestAlias (db : Tables α) (S : Stack α) (pos : Nat) (colName : String) :
    ∀ (is : List Item) (lv1 lv2 : Level α),
      (∃ pLv v suf, pLv.length = pos ∧
        lv1 = pLv ++ [fun c => if c = colName then v else none] ++ suf ∧
        lv2 = pLv ++ [fun c => if c = "value" then v else none] ++ suf) →
      itemListAllCols (some 0) (samUnnestAliasOk S.length pos colName) 0 is = true →
      Forall2 (fun a b => ∃ pLv v suf, pLv.length = pos ∧
          a = pLv ++ [fun c => if c = colName then v else none] ++ suf ∧
          b = pLv ++ [fun c => if c = "value" then v else none] ++ suf)
        (crossItems db S is [lv1])
        (crossItems db S (itemListMapCols (some 0) (samUnnestAliasRemap S.length pos colName) 0 is) [lv2])
  | [], lv1, lv2, hrel, _ => .cons hrel .nil
  | it :: rest, lv1, lv2, hrel, hok => by
    simp only [itemListAllCols, Bool.and_eq_true] at hok
    simp only [itemListMapCols, crossItems, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [crossItems_flatMap, crossItems_flatMap]
    rw [sam_evalItem_unnestAlias db S pos colName lv1 lv2 (Or.inl hrel) it hok.1]
    rcases hrel with ⟨pLv, v, suf, hpLv, rfl, rfl⟩
    have hstep : ∀ r ∈ evalItem db S (pLv ++ [fun c => if c = colName then v else none] ++ suf) it,
        Forall2 (fun a b => ∃ pLv' v' suf', pLv'.length = pos ∧
            a = pLv' ++ [fun c => if c = colName then v' else none] ++ suf' ∧
            b = pLv' ++ [fun c => if c = "value" then v' else none] ++ suf')
          (crossItems db S rest [(pLv ++ [fun c => if c = colName then v else none] ++ suf) ++ [r]])
          (crossItems db S (itemListMapCols (some 0) (samUnnestAliasRemap S.length pos colName) 0 rest)
            [(pLv ++ [fun c => if c = "value" then v else none] ++ suf) ++ [r]]) := by
      intro r _
      exact sam_crossItems_unnestAlias db S pos colName rest _ _
        ⟨pLv, v, suf ++ [r], hpLv, by simp [List.append_assoc], by simp [List.append_assoc]⟩ hok.2
    rw [List.flatMap_map, List.flatMap_map]
    exact Forall2.flatMap_same hstep

private theorem sam_evalFroms_unnestAlias (db : Tables α) (S : Stack α) (pos : Nat) (colName : String) :
    ∀ (fs : List From) (lv1 lv2 : Level α),
      (∃ pLv v suf, pLv.length = pos ∧
        lv1 = pLv ++ [fun c => if c = colName then v else none] ++ suf ∧
        lv2 = pLv ++ [fun c => if c = "value" then v else none] ++ suf) →
      fromsAllCols (some 0) (samUnnestAliasOk S.length pos colName) 0 fs = true →
      Forall2 (fun a b => ∃ pLv v suf, pLv.length = pos ∧
          a = pLv ++ [fun c => if c = colName then v else none] ++ suf ∧
          b = pLv ++ [fun c => if c = "value" then v else none] ++ suf)
        (evalFroms db S fs [lv1])
        (evalFroms db S (fromsMapCols (some 0) (samUnnestAliasRemap S.length pos colName) 0 fs) [lv2])
  | [], lv1, lv2, hrel, _ => .cons hrel .nil
  | .item it :: rest, lv1, lv2, hrel, hok => by
    simp only [fromsAllCols, Bool.and_eq_true] at hok
    simp only [fromsMapCols, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [evalFroms_flatMap, evalFroms_flatMap]
    rw [sam_evalItem_unnestAlias db S pos colName lv1 lv2 (Or.inl hrel) it hok.1]
    rcases hrel with ⟨pLv, v, suf, hpLv, rfl, rfl⟩
    rw [List.flatMap_map, List.flatMap_map]
    refine Forall2.flatMap_same fun r _ => ?_
    exact sam_evalFroms_unnestAlias db S pos colName rest _ _
      ⟨pLv, v, suf ++ [r], hpLv, by simp [List.append_assoc], by simp [List.append_assoc]⟩ hok.2
  | .leftJoin is on :: rest, lv1, lv2, hrel, hok => by
    simp only [fromsAllCols, nextDepth, Bool.and_eq_true] at hok
    simp only [fromsMapCols, nextDepth, evalFroms, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [evalFroms_flatMap, evalFroms_flatMap]
    have hCross := sam_crossItems_unnestAlias db S pos colName is lv1 lv2 hrel hok.1.1
    have hSpec := samUnnestAliasSpec db S.length pos colName S rfl
    have hMs : Forall2 (fun a b => ∃ pLv v suf, pLv.length = pos ∧
          a = pLv ++ [fun c => if c = colName then v else none] ++ suf ∧
          b = pLv ++ [fun c => if c = "value" then v else none] ++ suf)
        ((crossItems db S is [lv1]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
        ((crossItems db S (itemListMapCols (some 0) (samUnnestAliasRemap S.length pos colName) 0 is) [lv2]).filter
          fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (on.mapCols (some 0) (samUnnestAliasRemap S.length pos colName) 1))) := by
      refine Forall2.filter (fun a b hab => ?_) hCross
      have heq := evalExpr_mapCols hSpec (d := 1) ⟨Nat.le_refl 1, a, b, [], Or.inl hab, rfl, rfl⟩ .nil on hok.1.2
      rw [heq]
    have hStep : Forall2 (fun a b => ∃ pLv v suf, pLv.length = pos ∧
          a = pLv ++ [fun c => if c = colName then v else none] ++ suf ∧
          b = pLv ++ [fun c => if c = "value" then v else none] ++ suf)
        (let ms := (crossItems db S is [lv1]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
         if ms.isEmpty then [lv1 ++ is.map fun _ => nullRow] else ms)
        (let ms := (crossItems db S (itemListMapCols (some 0) (samUnnestAliasRemap S.length pos colName) 0 is) [lv2]).filter
           fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (on.mapCols (some 0) (samUnnestAliasRemap S.length pos colName) 1))
         if ms.isEmpty then [lv2 ++ (itemListMapCols (some 0) (samUnnestAliasRemap S.length pos colName) 0 is).map fun _ => nullRow] else ms) := by
      dsimp only
      generalize hms1 : ((crossItems db S is [lv1]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) = ms1 at hMs ⊢
      generalize hms2 : ((crossItems db S (itemListMapCols (some 0) (samUnnestAliasRemap S.length pos colName) 0 is) [lv2]).filter
        fun lv' => isTrue (evalExpr db (S ++ [lv']) [] (on.mapCols (some 0) (samUnnestAliasRemap S.length pos colName) 1))) = ms2 at hMs ⊢
      cases hMs with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, itemListMapCols_map_nullRow]
        rcases hrel with ⟨pLv, v, suf, hpLv, rfl, rfl⟩
        exact .cons ⟨pLv, v, suf ++ is.map (fun _ => nullRow), hpLv,
          by simp [List.append_assoc], by simp [List.append_assoc]⟩ .nil
      | cons h0 hs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        exact .cons h0 hs
    exact sam_forall2_flatMap (fun a b hab => sam_evalFroms_unnestAlias db S pos colName rest a b hab hok.2) hStep
where
  sam_forall2_flatMap {β γ δ ε : Type} {R : β → γ → Prop} {Q : δ → ε → Prop}
      {f : β → List δ} {g : γ → List ε} (hfg : ∀ x y, R x y → Forall2 Q (f x) (g y)) :
      ∀ {xs ys}, Forall2 R xs ys → Forall2 Q (xs.flatMap f) (ys.flatMap g)
    | _, _, .nil => .nil
    | _, _, .cons h hs => Forall2.append (hfg _ _ h) (sam_forall2_flatMap hfg hs)

private theorem samUnnestSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (samUnnestSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk dis items froms filter grp ord off lim =>
    simp only [samUnnestSelect]
    cases hs : samSplitLateralUnnest S.length froms with
    | none => rfl
    | some res =>
      rcases res with ⟨pre, arr, colName, post⟩
      dsimp only
      split
      · rename_i hguard
        simp only [Bool.and_eq_true] at hguard
        obtain ⟨⟨⟨hPostOk, hFiltOk⟩, hItemsOk⟩, hGrpOk⟩ := hguard
        obtain ⟨harr, hFromsEq⟩ := samSplitLateralUnnest_spec S.length froms pre post arr colName hs
        let pos := width pre
        let remap := samUnnestAliasRemap S.length pos colName
        have hPreLen : ∀ lv ∈ evalFroms db S pre [[]], lv.length = pos := by
          intro lv hlv
          have := evalFroms_width_eq db S pre 0 [[]] (fun _ h => by simp at h; simp [h]) lv hlv
          simpa using this
        let LvRel : Level α → Level α → Prop := fun lv1 lv2 =>
          ∃ (pLv : Level α) (v : Option α) (suf : Level α),
            pLv.length = pos ∧
            lv1 = pLv ++ [(fun c => if c = colName then v else none)] ++ suf ∧
            lv2 = pLv ++ [(fun c => if c = "value" then v else none)] ++ suf
        have hMid : Forall2 LvRel
            (evalFroms db S (pre ++ [.item (.lateral (.mk false [(.col (S.length + 1) 0 "value", colName)]
              [.item (.unnest arr)] [] none [] 0 none))]) [[]])
            (evalFroms db S (pre ++ [.item (.unnest arr)]) [[]]) := by
          rw [evalFroms_append, evalFroms_append]
          simp only [evalFroms]
          refine Forall2.flatMap_same fun lv hlv => ?_
          have hlvLen : lv.length = pos := hPreLen lv hlv
          rw [sam_evalItem_lateralUnnest db S lv arr colName harr]
          simp only [evalItem, List.map_map]
          refine Forall2.of_map fun v _ => ?_
          exact ⟨lv, v, [], hlvLen, by simp, by simp⟩
        have hSpec := samUnnestAliasSpec db S.length pos colName S rfl
        have hPost : Forall2 LvRel
            (evalFroms db S post (evalFroms db S (pre ++ [.item (.lateral (.mk false [(.col (S.length + 1) 0 "value", colName)]
              [.item (.unnest arr)] [] none [] 0 none))]) [[]]))
            (evalFroms db S (fromsMapCols (some 0) remap 0 post) (evalFroms db S (pre ++ [.item (.unnest arr)]) [[]])) := by
          rw [evalFroms_flatMap db S post, evalFroms_flatMap db S (fromsMapCols (some 0) remap 0 post)]
          exact sam_forall2_flatMap (fun lv1 lv2 hrel =>
            sam_evalFroms_unnestAlias db S pos colName post lv1 lv2 hrel hPostOk) hMid
        have hKept : Forall2 LvRel
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
            ((evalFroms db S (pre ++ [.item (.unnest arr)] ++ fromsMapCols (some 0) remap 0 post) [[]]).filter
              fun lv => holdsAll db (S ++ [lv]) (exprsMapCols (some 0) remap 1 filter)) := by
          rw [hFromsEq, evalFroms_append db S (pre ++ [_]) post, evalFroms_append db S (pre ++ [_]) (fromsMapCols (some 0) remap 0 post)]
          refine Forall2.filter (fun lv1 lv2 hrel => ?_) hPost
          rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
          have hVals := evalValues_mapCols hSpec (d := 1) ⟨Nat.le_refl 1, lv1, lv2, [], Or.inl hrel, rfl, rfl⟩ .nil filter hFiltOk
          rw [hVals]
        unfold evalSelect
        apply congrArg (fun out => window off lim (orderRows ord (if dis then uniqueBy id out else out)))
        have hOutEq : ∀ (gs1 gs2 : List (Level α × List (Level α))),
            Forall2 (fun p1 p2 => SamUnnestLvRel pos colName p1.1 p2.1 ∧
              Forall2 (SamUnnestLvRel pos colName) p1.2 p2.2) gs1 gs2 →
            gs2.map (fun p => evalItems db (S ++ [p.1]) p.2 (itemsMapCols (some 0) remap 1 items)) =
            gs1.map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
          intro gs1 gs2 hgs
          exact (Forall2.map_eq (fun p1 p2 ⟨hp1, hp2⟩ => by
            have hGrpR : Forall2 (fun l1 l2 => 1 ≥ 1 ∧ ∃ (a b : Level α) (ext : Stack α),
                SamUnnestLvRel pos colName a b ∧
                (S ++ [p1.1]).dropLast ++ [l1] = S ++ (a :: ext) ∧
                (S ++ [p2.1]).dropLast ++ [l2] = S ++ (b :: ext)) p1.2 p2.2 := by
              refine sam_forall2_imp (fun l1 l2 hl => ?_) hp2
              exact ⟨Nat.le_refl 1, l1, l2, [], hl, by simp, by simp⟩
            exact (evalItems_mapCols hSpec (d := 1) ⟨Nat.le_refl 1, p1.1, p2.1, [], hp1, rfl, rfl⟩
              hGrpR items hItemsOk).symm) hgs).symm
        cases grp with
        | none =>
          refine hOutEq _ _ ?_
          exact sam_forall2_map (fun l1 l2 h => ⟨Or.inl h, .cons (Or.inl h) .nil⟩) hKept
        | some ks =>
          cases ks with
          | nil =>
            refine hOutEq _ _ ?_
            generalize hk1 : ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) = k1 at hKept ⊢
            generalize hk2 : ((evalFroms db S (pre ++ [.item (.unnest arr)] ++ fromsMapCols (some 0) remap 0 post) [[]]).filter
              fun lv => holdsAll db (S ++ [lv]) (exprsMapCols (some 0) remap 1 filter)) = k2 at hKept ⊢
            cases hKept with
            | nil =>
              exact .cons ⟨Or.inr ⟨rfl, rfl⟩, .nil⟩ .nil
            | cons h0 hs =>
              exact .cons ⟨Or.inl h0, .cons (Or.inl h0) (sam_forall2_imp (fun _ _ h => Or.inl h) hs)⟩ .nil
          | cons k ks' =>
            simp only [optExprsAllCols] at hGrpOk
            simp only [optExprsMapCols, exprsMapCols]
            have hGrpRel : Forall2 (Forall2 LvRel)
                (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                  ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter))
                (groupBy (fun lv => evalKeys db (S ++ [lv]) (exprsMapCols (some 0) remap 1 (k :: ks')))
                  ((evalFroms db S (pre ++ [.item (.unnest arr)] ++ fromsMapCols (some 0) remap 0 post) [[]]).filter
                    fun lv => holdsAll db (S ++ [lv]) (exprsMapCols (some 0) remap 1 filter))) := by
              refine Forall2.groupBy_eq hKept fun l1 l2 hl => ?_
              rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
              exact (evalValues_mapCols hSpec (d := 1) ⟨Nat.le_refl 1, l1, l2, [], Or.inl hl, rfl, rfl⟩ .nil (k :: ks') hGrpOk).symm
            refine hOutEq _ _ ?_
            refine sam_forall2_map (fun g1 g2 hg => ?_) hGrpRel
            cases hg with
            | nil => exact ⟨Or.inr ⟨rfl, rfl⟩, .nil⟩
            | cons h0 hs =>
              exact ⟨Or.inl h0, .cons (Or.inl h0) (sam_forall2_imp (fun _ _ h => Or.inl h) hs)⟩
      · rfl
where
  sam_forall2_imp {β γ : Type} {R Q : β → γ → Prop} (himp : ∀ a b, R a b → Q a b) :
      ∀ {xs ys}, Forall2 R xs ys → Forall2 Q xs ys
    | _, _, .nil => .nil
    | _, _, .cons h hs => .cons (himp _ _ h) (sam_forall2_imp himp hs)
  sam_forall2_flatMap {β γ δ ε : Type} {R : β → γ → Prop} {Q : δ → ε → Prop}
      {f : β → List δ} {g : γ → List ε} (hfg : ∀ x y, R x y → Forall2 Q (f x) (g y)) :
      ∀ {xs ys}, Forall2 R xs ys → Forall2 Q (xs.flatMap f) (ys.flatMap g)
    | _, _, .nil => .nil
    | _, _, .cons h hs => Forall2.append (hfg _ _ h) (sam_forall2_flatMap hfg hs)
  sam_forall2_map {β γ δ ε : Type} {R : β → γ → Prop} {Q : δ → ε → Prop}
      {f : β → δ} {g : γ → ε} (hfg : ∀ x y, R x y → Q (f x) (g y)) :
      ∀ {xs ys}, Forall2 R xs ys → Forall2 Q (xs.map f) (ys.map g)
    | _, _, .nil => .nil
    | _, _, .cons h hs => .cons (hfg _ _ h) (sam_forall2_map hfg hs)

/-- **`unnestCorrelateDecorrelate_sound`**: unconditionally preserves `evalQuery db` (exact rows,
multiplicities, and order). -/
theorem unnestCorrelateDecorrelate_sound (db : Tables α) (q : Query) :
    evalQuery db (unnestCorrelateDecorrelate q) = evalQuery db q :=
  evalSelect_transformBottomUp (samUnnestItem_sound db) (samUnnestSelect_sound db) [] q

end UnnestSound

end CypherLean.Sql
