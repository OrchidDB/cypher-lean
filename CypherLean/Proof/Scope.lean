import CypherLean.Sql

/-!
# Appending FROM items preserves scoped expressions

`Ext k ext T T'`: stack `T'` is `T` with level `k` extended by `ext`.
An expression scoped below the old width of level `k` evaluates the same on
both stacks. This is what lets the lowerer append FROM items to a fragment
without changing the meaning of the conditions and values it already holds.
-/

namespace CypherLean.Sql

set_option linter.unusedSectionVars false

variable {α : Type} [Scalar α] [DecidableEq α]

def Ext (k : Nat) (ext : Level α) (T T' : Stack α) : Prop :=
  T.length = T'.length ∧ ∀ i, T'[i]? = if i = k then (T[i]?).map (· ++ ext) else T[i]?

/-- Level `k` of `T` has at least `w` positions (when present). -/
def Wide (k w : Nat) (T : Stack α) : Prop := ∀ lv, T[k]? = some lv → w ≤ lv.length

theorem Ext.short {k : Nat} {ext : Level α} {T T' : Stack α} (h : Ext k ext T T') (hl : T.length ≤ k) :
    T = T' := by
  apply List.ext_getElem?
  intro i
  rw [h.2 i]
  by_cases hi : i = k
  · subst hi; simp [List.getElem?_eq_none hl]
  · simp [hi]

theorem Ext.snoc {k : Nat} {ext : Level α} {T T' : Stack α} (h : Ext k ext T T') (hl : k < T.length)
    (lv : Level α) : Ext k ext (T ++ [lv]) (T' ++ [lv]) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  by_cases hi : i < T.length
  · have hi' : i < T'.length := h.1 ▸ hi
    rw [List.getElem?_append_left hi, List.getElem?_append_left hi', h.2 i]
  · have hk : i ≠ k := by omega
    have e1 : (T ++ [lv])[i]? = [lv][i - T.length]? := List.getElem?_append_right (by omega)
    have e2 : (T' ++ [lv])[i]? = [lv][i - T'.length]? :=
      List.getElem?_append_right (by have := h.1; omega)
    rw [e1, e2, if_neg hk, h.1]

theorem Ext.dropLast {k : Nat} {ext : Level α} {T T' : Stack α} (h : Ext k ext T T') (hl : k + 1 < T.length) :
    Ext k ext T.dropLast T'.dropLast := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  by_cases hi : i < T.length - 1
  · have hi' : i < T'.length - 1 := by have := h.1; omega
    rw [List.getElem?_dropLast, List.getElem?_dropLast, h.2 i]
    simp only [hi, hi', if_true]
  · have hk : i ≠ k := by omega
    have e1 : T.dropLast.length = T.length - 1 := by simp
    have e2 : T'.dropLast.length = T.length - 1 := by simp [h.1]
    rw [List.getElem?_eq_none (l := T.dropLast) (by rw [e1]; omega),
      List.getElem?_eq_none (l := T'.dropLast) (by rw [e2]; omega), if_neg hk]

theorem Wide.snoc {k w : Nat} {T : Stack α} (h : Wide k w T) (hl : k < T.length) (lv : Level α) :
    Wide k w (T ++ [lv]) := by
  intro x hx
  rw [List.getElem?_append_left hl] at hx
  exact h x hx

theorem Wide.dropLast {k w : Nat} {T : Stack α} (h : Wide k w T) (_hl : k + 1 < T.length) :
    Wide k w T.dropLast := by
  intro x hx
  rw [List.getElem?_dropLast] at hx
  split at hx
  · exact h x hx
  · cases hx

theorem lookupCol_ext {k w : Nat} {ext : Level α} {T T' : Stack α} (h : Ext k ext T T') (hw : Wide k w T)
    (l p : Nat) (c : String) (hs : (l != k || decide (p < w)) = true) :
    lookupCol T' l p c = lookupCol T l p c := by
  unfold lookupCol
  rw [h.2 l]
  by_cases hlk : l = k
  · subst hlk
    simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at hs
    simp only [if_true]
    cases hT : T[l]? with
    | none => simp
    | some lv =>
      have := hw lv hT
      simp [List.getElem?_append_left (show p < lv.length by omega)]
  · simp [hlk]

/-- The group levels of an aggregate are extended exactly when the current
level is the extended one. -/
def GrpExt (k : Nat) (ext : Level α) (T : Stack α) (grp grp' : List (Level α)) : Prop :=
  grp' = if T.length = k + 1 then grp.map (· ++ ext) else grp

def GrpWide (k w : Nat) (T : Stack α) (grp : List (Level α)) : Prop :=
  T.length = k + 1 → ∀ lv ∈ grp, w ≤ lv.length

theorem Ext.snoc_ext {k : Nat} {ext : Level α} {T T' : Stack α} (h : Ext k ext T T') (hl : T.length = k + 1)
    (lv : Level α) : Ext k ext (T.dropLast ++ [lv]) (T'.dropLast ++ [lv ++ ext]) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  have hl' : T'.length = k + 1 := h.1 ▸ hl
  by_cases hi : i < k
  · have e1 : (T.dropLast ++ [lv])[i]? = T[i]? := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_dropLast]; simp [show i < T.length - 1 by omega]
    have e2 : (T'.dropLast ++ [lv ++ ext])[i]? = T'[i]? := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_dropLast]; simp [show i < T'.length - 1 by omega]
    rw [e1, e2, if_neg (show i ≠ k by omega), h.2 i, if_neg (show i ≠ k by omega)]
  · by_cases hk : i = k
    · subst hk
      have e1 : (T.dropLast ++ [lv])[i]? = some lv := by
        rw [List.getElem?_append_right (by simp; omega)]; simp [show i - (T.length - 1) = 0 by omega]
      have e2 : (T'.dropLast ++ [lv ++ ext])[i]? = some (lv ++ ext) := by
        rw [List.getElem?_append_right (by simp; omega)]; simp [show i - (T'.length - 1) = 0 by omega]
      simp [e1, e2]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega), if_neg hk]

theorem Wide.snoc_last {k w : Nat} {T : Stack α} (hl : T.length = k + 1) (lv : Level α) (hw : w ≤ lv.length) :
    Wide k w (T.dropLast ++ [lv]) := by
  intro x hx
  rw [List.getElem?_append_right (by simp; omega)] at hx
  simp [show k - (T.length - 1) = 0 by omega] at hx
  subst hx; exact hw

theorem flatMap_congr' {l : List β} {f g : β → List γ} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

mutual
theorem evalExpr_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (e : Expr) (T T' : Stack α) (grp grp' : List (Level α)), Ext k ext T T' → Wide k w T →
      GrpExt k ext T grp grp' → GrpWide k w T grp → k < T.length →
      e.scoped k w (T.length - 1) = true → evalExpr db T' grp' e = evalExpr db T grp e
  | .col l p c, T, T', grp, grp', h, hw, _, _, _, hs => by
    simp only [evalExpr]; exact lookupCol_ext h hw l p c (by simpa [Expr.scoped] using hs)
  | .lit _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .countStar, T, T', grp, grp', _, _, hg, _, _, _ => by
    simp only [GrpExt] at hg; subst hg
    simp only [evalExpr]; by_cases hl : T.length = k + 1 <;> simp [hl]
  | .cmp op a b, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped, Bool.and_eq_true] at hs
    simp only [evalExpr, evalExpr_ext db k w ext a T T' grp grp' h hw hg hgw hk hs.1,
      evalExpr_ext db k w ext b T T' grp grp' h hw hg hgw hk hs.2]
  | .arith op a b, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped, Bool.and_eq_true] at hs
    simp only [evalExpr, evalExpr_ext db k w ext a T T' grp grp' h hw hg hgw hk hs.1,
      evalExpr_ext db k w ext b T T' grp grp' h hw hg hgw hk hs.2]
  | .and a b, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped, Bool.and_eq_true] at hs
    simp only [evalExpr, evalExpr_ext db k w ext a T T' grp grp' h hw hg hgw hk hs.1,
      evalExpr_ext db k w ext b T T' grp grp' h hw hg hgw hk hs.2]
  | .or a b, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped, Bool.and_eq_true] at hs
    simp only [evalExpr, evalExpr_ext db k w ext a T T' grp grp' h hw hg hgw hk hs.1,
      evalExpr_ext db k w ext b T T' grp grp' h hw hg hgw hk hs.2]
  | .not a, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped] at hs
    simp only [evalExpr, evalExpr_ext db k w ext a T T' grp grp' h hw hg hgw hk hs]
  | .isNull a, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped] at hs
    simp only [evalExpr, evalExpr_ext db k w ext a T T' grp grp' h hw hg hgw hk hs]
  | .isNotNull a, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped] at hs
    simp only [evalExpr, evalExpr_ext db k w ext a T T' grp grp' h hw hg hgw hk hs]
  | .size a, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped] at hs
    simp only [evalExpr, evalExpr_ext db k w ext a T T' grp grp' h hw hg hgw hk hs]
  | .abs a, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped] at hs
    simp only [evalExpr, evalExpr_ext db k w ext a T T' grp grp' h hw hg hgw hk hs]
  | .strPred _ a b, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped, Bool.and_eq_true] at hs
    simp only [evalExpr, evalExpr_ext db k w ext a T T' grp grp' h hw hg hgw hk hs.1,
      evalExpr_ext db k w ext b T T' grp grp' h hw hg hgw hk hs.2]
  | .fn _ xs, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped] at hs
    simp only [evalExpr, evalValues_ext db k w ext xs T T' grp grp' h hw hg hgw hk hs]
  | .caseWhen arms d, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped, Bool.and_eq_true] at hs
    simp only [evalExpr, evalArms_ext db k w ext arms T T' grp grp' h hw hg hgw hk hs.1,
      evalExpr_ext db k w ext d T T' grp grp' h hw hg hgw hk hs.2]
  | .agg fn a, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [Expr.scoped] at hs
    simp only [GrpExt] at hg
    simp only [evalExpr]
    congr 1
    by_cases hl : T.length = k + 1
    · rw [hg, if_pos hl, List.map_map]
      apply List.map_congr_left
      intro lv hlv
      have h1 := Ext.snoc_ext h hl lv
      have hw1 := Wide.snoc_last hl lv (hgw hl lv hlv)
      exact evalExpr_ext db k w ext a _ _ [] [] h1 hw1 (by simp [GrpExt]) (by simp [GrpWide])
        (by simp; omega) (by simpa [hl] using hs)
    · rw [hg, if_neg hl]
      apply List.map_congr_left
      intro lv _
      have hk' : k + 1 < T.length := by omega
      have h1 := (Ext.dropLast h hk').snoc (by simp; omega) lv
      have hw1 := Wide.snoc (Wide.dropLast hw hk') (by simp; omega) lv
      exact evalExpr_ext db k w ext a _ _ [] [] h1 hw1 (by simp [GrpExt]) (by simp [GrpWide])
        (by simp; omega) (by simpa [show T.length - 1 + 1 - 1 = T.length - 1 by omega] using hs)
  | .exists q, T, T', grp, grp', h, hw, _, _, hk, hs => by
    simp only [Expr.scoped] at hs
    simp only [evalExpr, evalSelect_ext db k w ext q T T' h hw (by simpa [show T.length - 1 + 1 = T.length by omega] using hs)]
  | .sub q, T, T', grp, grp', h, hw, _, _, hk, hs => by
    simp only [Expr.scoped] at hs
    simp only [evalExpr, evalSelect_ext db k w ext q T T' h hw (by simpa [show T.length - 1 + 1 = T.length by omega] using hs)]

  | .array xs, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [evalExpr, evalValues_ext db k w ext xs _ _ _ _ h hw hg hgw hk hs]

theorem evalValues_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (xs : List Expr) (T T' : Stack α) (grp grp' : List (Level α)),
      Ext k ext T T' → Wide k w T → GrpExt k ext T grp grp' → GrpWide k w T grp →
      k < T.length → exprsScoped k w (T.length - 1) xs = true →
      evalValues db T' grp' xs = evalValues db T grp xs
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | e :: es, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [exprsScoped, Bool.and_eq_true] at hs
    simp only [evalValues, evalExpr_ext db k w ext e T T' grp grp' h hw hg hgw hk hs.1,
      evalValues_ext db k w ext es T T' grp grp' h hw hg hgw hk hs.2]

theorem evalValueLists_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (xs : List (List Expr)) (T T' : Stack α) (grp grp' : List (Level α)),
      Ext k ext T T' → Wide k w T → GrpExt k ext T grp grp' → GrpWide k w T grp →
      k < T.length → exprListsScoped k w (T.length - 1) xs = true →
      evalValueLists db T' grp' xs = evalValueLists db T grp xs
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | x :: xs, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [exprListsScoped, Bool.and_eq_true] at hs
    simp only [evalValueLists, evalValues_ext db k w ext x T T' grp grp' h hw hg hgw hk hs.1,
      evalValueLists_ext db k w ext xs T T' grp grp' h hw hg hgw hk hs.2]

theorem evalNamedExprs_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (xs : List (String × Expr)) (T T' : Stack α) (grp grp' : List (Level α)),
      Ext k ext T T' → Wide k w T → GrpExt k ext T grp grp' → GrpWide k w T grp →
      k < T.length → namedExprsScoped k w (T.length - 1) xs = true →
      evalNamedExprs db T' grp' xs = evalNamedExprs db T grp xs
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, e) :: xs, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [namedExprsScoped, Bool.and_eq_true] at hs
    simp only [evalNamedExprs, evalExpr_ext db k w ext e T T' grp grp' h hw hg hgw hk hs.1,
      evalNamedExprs_ext db k w ext xs T T' grp grp' h hw hg hgw hk hs.2]

theorem evalArms_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (arms : List (Expr × Expr)) (T T' : Stack α) (grp grp' : List (Level α)), Ext k ext T T' → Wide k w T →
      GrpExt k ext T grp grp' → GrpWide k w T grp → k < T.length →
      armsScoped k w (T.length - 1) arms = true → evalArms db T' grp' arms = evalArms db T grp arms
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | (c, v) :: rest, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [armsScoped, Bool.and_eq_true] at hs
    simp only [evalArms, evalExpr_ext db k w ext c T T' grp grp' h hw hg hgw hk hs.1.1,
      evalExpr_ext db k w ext v T T' grp grp' h hw hg hgw hk hs.1.2,
      evalArms_ext db k w ext rest T T' grp grp' h hw hg hgw hk hs.2]

theorem evalItems_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (items : List (Expr × String)) (T T' : Stack α) (grp grp' : List (Level α)), Ext k ext T T' → Wide k w T →
      GrpExt k ext T grp grp' → GrpWide k w T grp → k < T.length →
      itemsScoped k w (T.length - 1) items = true → evalItems db T' grp' items = evalItems db T grp items
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | (e, n) :: rest, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [itemsScoped, Bool.and_eq_true] at hs
    simp only [evalItems, evalExpr_ext db k w ext e T T' grp grp' h hw hg hgw hk hs.1,
      evalItems_ext db k w ext rest T T' grp grp' h hw hg hgw hk hs.2]

theorem evalKeys_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (es : List Expr) (T T' : Stack α), Ext k ext T T' → Wide k w T → T.length ≠ k + 1 → k < T.length →
      exprsScoped k w (T.length - 1) es = true → evalKeys db T' es = evalKeys db T es
  | [], _, _, _, _, _, _, _ => rfl
  | e :: rest, T, T', h, hw, hne, hk, hs => by
    simp only [exprsScoped, Bool.and_eq_true] at hs
    simp only [evalKeys, evalExpr_ext db k w ext e T T' [] [] h hw (by simp [GrpExt]) (by simp [GrpWide]) hk hs.1,
      evalKeys_ext db k w ext rest T T' h hw hne hk hs.2]

theorem holdsAll_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (es : List Expr) (T T' : Stack α), Ext k ext T T' → Wide k w T → k < T.length →
      exprsScoped k w (T.length - 1) es = true → holdsAll db T' es = holdsAll db T es
  | [], _, _, _, _, _, _ => rfl
  | e :: rest, T, T', h, hw, hk, hs => by
    simp only [exprsScoped, Bool.and_eq_true] at hs
    simp only [holdsAll, evalExpr_ext db k w ext e T T' [] [] h hw (by simp [GrpExt]) (by simp [GrpWide]) hk hs.1,
      holdsAll_ext db k w ext rest T T' h hw hk hs.2]

theorem evalKeyFilters_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (es : List (Nat × Expr)) (T T' : Stack α) (grp grp' : List (Level α)), Ext k ext T T' → Wide k w T →
      GrpExt k ext T grp grp' → GrpWide k w T grp → k < T.length →
      keyFiltersScoped k w (T.length - 1) es = true → evalKeyFilters db T' grp' es = evalKeyFilters db T grp es
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | (idx, e) :: rest, T, T', grp, grp', h, hw, hg, hgw, hk, hs => by
    simp only [keyFiltersScoped, Bool.and_eq_true] at hs
    simp only [evalKeyFilters, evalExpr_ext db k w ext e T T' grp grp' h hw hg hgw hk hs.1,
      evalKeyFilters_ext db k w ext rest T T' grp grp' h hw hg hgw hk hs.2]

theorem evalItem_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (i : Item) (S S' : Stack α) (lv : Level α), Ext k ext S S' → Wide k w S → k < S.length →
      i.scoped k w S.length = true → evalItem db S' lv i = evalItem db S lv i
  | .table _, _, _, _, _, _, _, _ => rfl
  | .derived q, S, S', lv, h, hw, hk, hs => by
    simp only [Item.scoped, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with hs | hs
    · omega
    · simp only [evalItem, evalSelect_ext db k w ext q S S' h hw hs]
  | .unnest e, S, S', lv, h, hw, hk, hs => by
    simp only [evalItem, evalExpr_ext db k w ext e (S ++ [lv]) (S' ++ [lv]) [] []
      (h.snoc hk lv) (hw.snoc hk lv) (by simp [GrpExt]) (by simp [GrpWide])
      (by simp; omega) (by simpa [Item.scoped] using hs)]
  | .lateral q, S, S', lv, h, hw, hk, hs => by
    simp only [Item.scoped] at hs
    simp only [evalItem, evalSelect_ext db k w ext q (S ++ [lv]) (S' ++ [lv]) (h.snoc hk lv) (hw.snoc hk lv)
      (by simpa using hs)]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf, S, S', lv, h, hw, hk, hs => by
    simp only [Item.scoped, Bool.and_eq_true] at hs
    have hsk := evalValues_ext db k w ext sk (S ++ [lv]) (S' ++ [lv]) [] []
      (h.snoc hk lv) (hw.snoc hk lv) (by simp [GrpExt]) (by simp [GrpWide]) (by simp; omega) (by simpa using hs.1.1.1)
    have hsc := evalNamedExprs_ext db k w ext sc (S ++ [lv]) (S' ++ [lv]) [] []
      (h.snoc hk lv) (hw.snoc hk lv) (by simp [GrpExt]) (by simp [GrpWide]) (by simp; omega) (by simpa using hs.1.1.2)
    have hp := evalValueLists_ext db k w ext prior (S ++ [lv]) (S' ++ [lv]) [] []
      (h.snoc hk lv) (hw.snoc hk lv) (by simp [GrpExt]) (by simp [GrpWide]) (by simp; omega) (by simpa using hs.1.2)
    have hkf := evalKeyFilters_ext db k w ext kf (S ++ [lv]) (S' ++ [lv]) [] []
      (h.snoc hk lv) (hw.snoc hk lv) (by simp [GrpExt]) (by simp [GrpWide]) (by simp; omega) (by simpa using hs.2)
    simp only [evalItem, hsk, hsc, hp, hkf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf, S, S', lv, h, hw, hk, hs => by
    simp only [Item.scoped, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hs
    rcases hs with hs | ⟨hs1, hs2⟩
    · omega
    · have hseed := evalSelect_ext db k w ext seed S S' h hw hs1
      have hkf := evalKeyFilters_ext db k w ext kf S S' [] [] h hw (by simp [GrpExt]) (by simp [GrpWide]) hk hs2
      simp only [evalItem, hseed, hkf]

theorem crossItems_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (is : List Item) (S S' : Stack α) (acc : List (Level α)), Ext k ext S S' → Wide k w S → k < S.length →
      itemListScoped k w S.length is = true → crossItems db S' is acc = crossItems db S is acc
  | [], _, _, _, _, _, _, _ => rfl
  | i :: rest, S, S', acc, h, hw, hk, hs => by
    simp only [itemListScoped, Bool.and_eq_true] at hs
    simp only [crossItems]
    have : (acc.flatMap fun lv => (evalItem db S' lv i).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      apply flatMap_congr'; intro lv _; rw [evalItem_ext db k w ext i S S' lv h hw hk hs.1]
    rw [this]; exact crossItems_ext db k w ext rest S S' _ h hw hk hs.2

theorem evalFroms_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (fs : List From) (S S' : Stack α) (acc : List (Level α)), Ext k ext S S' → Wide k w S → k < S.length →
      fromsScoped k w S.length fs = true → evalFroms db S' fs acc = evalFroms db S fs acc
  | [], _, _, _, _, _, _, _ => rfl
  | .item i :: rest, S, S', acc, h, hw, hk, hs => by
    simp only [fromsScoped, Bool.and_eq_true] at hs
    simp only [evalFroms]
    have : (acc.flatMap fun lv => (evalItem db S' lv i).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      apply flatMap_congr'; intro lv _; rw [evalItem_ext db k w ext i S S' lv h hw hk hs.1]
    rw [this]; exact evalFroms_ext db k w ext rest S S' _ h hw hk hs.2
  | .leftJoin is on :: rest, S, S', acc, h, hw, hk, hs => by
    simp only [fromsScoped, Bool.and_eq_true] at hs
    simp only [evalFroms]
    have : ∀ lv : Level α, ((crossItems db S' is [lv]).filter fun lv' => isTrue (evalExpr db (S' ++ [lv']) [] on)) =
        ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) := by
      intro lv
      rw [crossItems_ext db k w ext is S S' [lv] h hw hk hs.1.1]
      congr 1; funext lv'
      rw [evalExpr_ext db k w ext on (S ++ [lv']) (S' ++ [lv']) [] [] (h.snoc hk lv') (hw.snoc hk lv')
        (by simp [GrpExt]) (by simp [GrpWide]) (by simp; omega) (by simpa using hs.1.2)]
    simp only [this]
    exact evalFroms_ext db k w ext rest S S' _ h hw hk hs.2

theorem evalSelect_ext (db : Tables α) (k w : Nat) (ext : Level α) :
    ∀ (q : Select) (S S' : Stack α), Ext k ext S S' → Wide k w S → q.scoped k w S.length = true →
      evalSelect db S' q = evalSelect db S q
  | .unionAll names a b, S, S', h, hw, hs => by
    simp only [Select.scoped, Bool.and_eq_true] at hs
    simp only [evalSelect, evalSelect_ext db k w ext a S S' h hw hs.1, evalSelect_ext db k w ext b S S' h hw hs.2]
  | .mk d items froms filter none ord off lim, S, S', h, hw, hs => by
    by_cases hk : k < S.length
    · simp only [Select.scoped, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hs
      rcases hs with hs | ⟨⟨⟨hi, hf⟩, hfl⟩, _⟩
      · omega
      simp only [evalSelect, evalFroms_ext db k w ext froms S S' [[]] h hw hk hf]
      have hkeep : ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S' ++ [lv]) filter) =
          ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
        congr 1; funext lv
        exact holdsAll_ext db k w ext filter _ _ (h.snoc hk lv) (hw.snoc hk lv) (by simp; omega) (by simpa using hfl)
      rw [hkeep]
      have hitems : ∀ (lv : Level α) (g : List (Level α)),
          evalItems db (S' ++ [lv]) g items = evalItems db (S ++ [lv]) g items := fun lv g =>
        evalItems_ext db k w ext items _ _ g g (h.snoc hk lv) (hw.snoc hk lv)
          (by simp [GrpExt, show S.length ≠ k by omega]) (by intro hl; simp at hl; omega) (by simp; omega)
          (by simpa using hi)
      simp only [hitems]
    · rw [h.short (by omega)]
  | .mk d items froms filter (some []) ord off lim, S, S', h, hw, hs => by
    by_cases hk : k < S.length
    · simp only [Select.scoped, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hs
      rcases hs with hs | ⟨⟨⟨hi, hf⟩, hfl⟩, hg⟩
      · omega
      simp only [evalSelect, evalFroms_ext db k w ext froms S S' [[]] h hw hk hf]
      have hkeep : ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S' ++ [lv]) filter) =
          ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
        congr 1; funext lv
        exact holdsAll_ext db k w ext filter _ _ (h.snoc hk lv) (hw.snoc hk lv) (by simp; omega) (by simpa using hfl)
      rw [hkeep]
      have hitems : ∀ (lv : Level α) (g : List (Level α)),
          evalItems db (S' ++ [lv]) g items = evalItems db (S ++ [lv]) g items := fun lv g =>
        evalItems_ext db k w ext items _ _ g g (h.snoc hk lv) (hw.snoc hk lv)
          (by simp [GrpExt, show S.length ≠ k by omega]) (by intro hl; simp at hl; omega) (by simp; omega)
          (by simpa using hi)
      simp only [hitems]
    · rw [h.short (by omega)]
  | .mk d items froms filter (some (k0 :: ks)) ord off lim, S, S', h, hw, hs => by
    by_cases hk : k < S.length
    · simp only [Select.scoped, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hs
      rcases hs with hs | ⟨⟨⟨hi, hf⟩, hfl⟩, hg⟩
      · omega
      simp only [evalSelect, evalFroms_ext db k w ext froms S S' [[]] h hw hk hf]
      have hkeep : ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S' ++ [lv]) filter) =
          ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
        congr 1; funext lv
        exact holdsAll_ext db k w ext filter _ _ (h.snoc hk lv) (hw.snoc hk lv) (by simp; omega) (by simpa using hfl)
      rw [hkeep]
      have hitems : ∀ (lv : Level α) (g : List (Level α)),
          evalItems db (S' ++ [lv]) g items = evalItems db (S ++ [lv]) g items := fun lv g =>
        evalItems_ext db k w ext items _ _ g g (h.snoc hk lv) (hw.snoc hk lv)
          (by simp [GrpExt, show S.length ≠ k by omega]) (by intro hl; simp at hl; omega) (by simp; omega)
          (by simpa using hi)
      have hkeys : (fun lv => evalKeys db (S' ++ [lv]) (k0 :: ks)) = (fun lv => evalKeys db (S ++ [lv]) (k0 :: ks)) :=
        funext fun lv => evalKeys_ext db k w ext (k0 :: ks) _ _ (h.snoc hk lv) (hw.snoc hk lv) (by simp; omega)
          (by simp; omega) (by simpa using hg)
      simp only [hitems, hkeys]
    · rw [h.short (by omega)]

end

end CypherLean.Sql
