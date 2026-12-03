import CypherLean.Sql
import CypherLean.Sql.Traverse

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

private def ExtRel (k w : Nat) (ext : Level α) (d : Nat) (T T' : Stack α) : Prop :=
  T.length = d ∧ Ext k ext T T' ∧ Wide k w T

private theorem ext_spec (db : Tables α) (k w : Nat) (ext : Level α) :
    MapColsSpec db (some k) (scopedPred k w) Expr.col (ExtRel k w ext) :=
  MapColsSpec.of_col
    (fun d T T' lv ⟨hlen, h, hw⟩ hns => by
      dsimp only [nextDepth]
      have hne : d ≠ k := by intro he; subst he; simp at hns
      by_cases hlt : k < d
      · exact ⟨by simp [hlen], h.snoc (by omega) lv, hw.snoc (by omega) lv⟩
      · have heq : T = T' := h.short (by omega)
        subst heq
        refine ⟨by simp [hlen], ⟨rfl, fun i => ?_⟩, fun x hx => ?_⟩
        · by_cases hi : i = k
          · subst hi; rw [if_pos rfl, List.getElem?_eq_none (by simp [hlen]; omega)]; rfl
          · simp [hi]
        · rw [List.getElem?_eq_none (by simp [hlen]; omega)] at hx; cases hx)
    (fun d T T' ⟨hlen, h, _⟩ hst => by
      have hd : d = k := ((by simpa using hst : k = d)).symm
      exact h.short (by omega))
    (fun _ _ _ l p c ⟨_, h, hw⟩ hp => lookupCol_ext h hw l p c hp)

private theorem ext_grp_rel {k w : Nat} {ext : Level α} {T T' : Stack α} {grp grp' : List (Level α)}
    (h : Ext k ext T T') (hw : Wide k w T) (hg : GrpExt k ext T grp grp') (hgw : GrpWide k w T grp)
    (hk : k < T.length) :
    Forall2 (fun l1 l2 => ExtRel k w ext T.length (T.dropLast ++ [l1]) (T'.dropLast ++ [l2])) grp grp' := by
  simp only [GrpExt] at hg
  by_cases hl : T.length = k + 1
  · rw [hg, if_pos hl]
    have hgo : ∀ l : List (Level α), (∀ lv ∈ l, w ≤ lv.length) →
        Forall2 (fun l1 l2 => ExtRel k w ext T.length (T.dropLast ++ [l1]) (T'.dropLast ++ [l2])) l (l.map (· ++ ext)) := by
      intro l hl'
      induction l with
      | nil => exact .nil
      | cons lv rest ih =>
        refine .cons ⟨by simp; omega, Ext.snoc_ext h hl lv, Wide.snoc_last hl lv (hl' lv (List.mem_cons_self ..))⟩
          (ih fun x hx => hl' x (List.mem_cons_of_mem _ hx))
    exact hgo grp (hgw hl)
  · rw [hg, if_neg hl]
    have hk' : k + 1 < T.length := by omega
    have hgo : ∀ l : List (Level α),
        Forall2 (fun l1 l2 => ExtRel k w ext T.length (T.dropLast ++ [l1]) (T'.dropLast ++ [l2])) l l := by
      intro l
      induction l with
      | nil => exact .nil
      | cons lv rest ih =>
        refine .cons ⟨by simp; omega, (h.dropLast hk').snoc (by simp; omega) lv,
          (hw.dropLast hk').snoc (by simp; omega) lv⟩ ih
    exact hgo grp

theorem evalExpr_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (e : Expr) (T T' : Stack α) (grp grp' : List (Level α)) (h : Ext k ext T T') (hw : Wide k w T)
    (hg : GrpExt k ext T grp grp') (hgw : GrpWide k w T grp) (hk : k < T.length)
    (hs : e.scoped k w (T.length - 1) = true) : evalExpr db T' grp' e = evalExpr db T grp e := by
  have hs' : e.allCols (some k) (scopedPred k w) T.length = true := by
    simpa [Expr.scoped, show T.length - 1 + 1 = T.length by omega] using hs
  simpa only [e.mapCols_id (some k) T.length] using
    evalExpr_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ (ext_grp_rel h hw hg hgw hk) e hs'

theorem evalValues_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (xs : List Expr) (T T' : Stack α) (grp grp' : List (Level α)) (h : Ext k ext T T') (hw : Wide k w T)
    (hg : GrpExt k ext T grp grp') (hgw : GrpWide k w T grp) (hk : k < T.length)
    (hs : exprsScoped k w (T.length - 1) xs = true) : evalValues db T' grp' xs = evalValues db T grp xs := by
  have hs' : exprsAllCols (some k) (scopedPred k w) T.length xs = true := by
    simpa [exprsScoped, show T.length - 1 + 1 = T.length by omega] using hs
  simpa only [exprsMapCols_id (some k) T.length xs] using
    evalValues_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ (ext_grp_rel h hw hg hgw hk) xs hs'

theorem evalValueLists_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (xs : List (List Expr)) (T T' : Stack α) (grp grp' : List (Level α)) (h : Ext k ext T T') (hw : Wide k w T)
    (hg : GrpExt k ext T grp grp') (hgw : GrpWide k w T grp) (hk : k < T.length)
    (hs : exprListsScoped k w (T.length - 1) xs = true) : evalValueLists db T' grp' xs = evalValueLists db T grp xs := by
  have hs' : exprListsAllCols (some k) (scopedPred k w) T.length xs = true := by
    simpa [exprListsScoped, show T.length - 1 + 1 = T.length by omega] using hs
  simpa only [exprListsMapCols_id (some k) T.length xs] using
    evalValueLists_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ (ext_grp_rel h hw hg hgw hk) xs hs'

theorem evalNamedExprs_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (xs : List (String × Expr)) (T T' : Stack α) (grp grp' : List (Level α)) (h : Ext k ext T T') (hw : Wide k w T)
    (hg : GrpExt k ext T grp grp') (hgw : GrpWide k w T grp) (hk : k < T.length)
    (hs : namedExprsScoped k w (T.length - 1) xs = true) : evalNamedExprs db T' grp' xs = evalNamedExprs db T grp xs := by
  have hs' : namedExprsAllCols (some k) (scopedPred k w) T.length xs = true := by
    simpa [namedExprsScoped, show T.length - 1 + 1 = T.length by omega] using hs
  simpa only [namedExprsMapCols_id (some k) T.length xs] using
    evalNamedExprs_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ (ext_grp_rel h hw hg hgw hk) xs hs'

theorem evalArms_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (arms : List (Expr × Expr)) (T T' : Stack α) (grp grp' : List (Level α)) (h : Ext k ext T T') (hw : Wide k w T)
    (hg : GrpExt k ext T grp grp') (hgw : GrpWide k w T grp) (hk : k < T.length)
    (hs : armsScoped k w (T.length - 1) arms = true) : evalArms db T' grp' arms = evalArms db T grp arms := by
  have hs' : armsAllCols (some k) (scopedPred k w) T.length arms = true := by
    simpa [armsScoped, show T.length - 1 + 1 = T.length by omega] using hs
  simpa only [armsMapCols_id (some k) T.length arms] using
    evalArms_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ (ext_grp_rel h hw hg hgw hk) arms hs'

theorem evalItems_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (items : List (Expr × String)) (T T' : Stack α) (grp grp' : List (Level α)) (h : Ext k ext T T') (hw : Wide k w T)
    (hg : GrpExt k ext T grp grp') (hgw : GrpWide k w T grp) (hk : k < T.length)
    (hs : itemsScoped k w (T.length - 1) items = true) : evalItems db T' grp' items = evalItems db T grp items := by
  have hs' : itemsAllCols (some k) (scopedPred k w) T.length items = true := by
    simpa [itemsScoped, show T.length - 1 + 1 = T.length by omega] using hs
  simpa only [itemsMapCols_id (some k) T.length items] using
    evalItems_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ (ext_grp_rel h hw hg hgw hk) items hs'

theorem evalKeys_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (es : List Expr) (T T' : Stack α) (h : Ext k ext T T') (hw : Wide k w T) (_hne : T.length ≠ k + 1) (hk : k < T.length)
    (hs : exprsScoped k w (T.length - 1) es = true) : evalKeys db T' es = evalKeys db T es := by
  rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
  exact evalValues_ext db k w ext es T T' [] [] h hw (by simp [GrpExt]) (by simp [GrpWide]) hk hs

theorem holdsAll_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (es : List Expr) (T T' : Stack α) (h : Ext k ext T T') (hw : Wide k w T) (hk : k < T.length)
    (hs : exprsScoped k w (T.length - 1) es = true) : holdsAll db T' es = holdsAll db T es := by
  rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
  exact congrArg (List.all · isTrue)
    (evalValues_ext db k w ext es T T' [] [] h hw (by simp [GrpExt]) (by simp [GrpWide]) hk hs)

theorem evalKeyFilters_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (es : List (Nat × Expr)) (T T' : Stack α) (grp grp' : List (Level α)) (h : Ext k ext T T') (hw : Wide k w T)
    (hg : GrpExt k ext T grp grp') (hgw : GrpWide k w T grp) (hk : k < T.length)
    (hs : keyFiltersScoped k w (T.length - 1) es = true) : evalKeyFilters db T' grp' es = evalKeyFilters db T grp es := by
  have hs' : keyFiltersAllCols (some k) (scopedPred k w) T.length es = true := by
    simpa [keyFiltersScoped, show T.length - 1 + 1 = T.length by omega] using hs
  simpa only [keyFiltersMapCols_id (some k) T.length es] using
    evalKeyFilters_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ (ext_grp_rel h hw hg hgw hk) es hs'

theorem evalItem_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (i : Item) (S S' : Stack α) (lv : Level α) (h : Ext k ext S S') (hw : Wide k w S) (hk : k < S.length)
    (hs : i.scoped k w S.length = true) : evalItem db S' lv i = evalItem db S lv i := by
  have hSlv : ExtRel k w ext (nextDepth (some k) S.length) (S ++ [lv]) (S' ++ [lv]) :=
    ⟨by simp [nextDepth], h.snoc hk lv, hw.snoc hk lv⟩
  simpa only [i.mapCols_id (some k) S.length] using
    evalItem_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ hSlv i hs

theorem crossItems_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (is : List Item) (S S' : Stack α) (acc : List (Level α)) (h : Ext k ext S S') (hw : Wide k w S) (hk : k < S.length)
    (hs : itemListScoped k w S.length is = true) : crossItems db S' is acc = crossItems db S is acc := by
  have hns : (some k == some S.length) ≠ true := by simp; omega
  simpa only [itemListMapCols_id (some k) S.length is] using
    crossItems_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ hns is acc hs

theorem evalFroms_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (fs : List From) (S S' : Stack α) (acc : List (Level α)) (h : Ext k ext S S') (hw : Wide k w S) (hk : k < S.length)
    (hs : fromsScoped k w S.length fs = true) : evalFroms db S' fs acc = evalFroms db S fs acc := by
  have hns : (some k == some S.length) ≠ true := by simp; omega
  simpa only [fromsMapCols_id (some k) S.length fs] using
    evalFroms_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ hns fs acc hs

theorem evalSelect_ext (db : Tables α) (k w : Nat) (ext : Level α)
    (q : Select) (S S' : Stack α) (h : Ext k ext S S') (hw : Wide k w S)
    (hs : q.scoped k w S.length = true) : evalSelect db S' q = evalSelect db S q := by
  simpa only [q.mapCols_id (some k) S.length] using
    evalSelect_mapCols (ext_spec db k w ext) ⟨rfl, h, hw⟩ q hs

end CypherLean.Sql
