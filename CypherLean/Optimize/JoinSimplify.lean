import CypherLean.Sql.Traverse
import CypherLean.Optimize.DerivedFlatten

/-!
# Join Simplification Passes

Three verified SQL-IR join optimizations:

1. **`singleRowValuesInline`** (`join.single-row-values`):
   Inlines a constant/outer-scoped single-row derived table
   `SELECT e₁ AS c₁, ...` (no `DISTINCT`, empty `FROM`, empty `WHERE`, no `GROUP BY`,
   no `ORDER BY`/`OFFSET`/`LIMIT`, `Nodup` output names, pure expressions referencing
   only outer levels `< lvl`) out of `FROM`, substituting `(lvl, pos, c)` with its
   defining expression and shifting positions `> pos` down by 1.
   Preserves `evalQuery db` row-for-row (`singleRowValuesInline_sound`).

2. **`constTableDistinctElim`** (`join.const-table` & `join.inner-unique`):
   Eliminates redundant `DISTINCT` on `GROUP BY`-free queries when:
   (a) a single mapped table is constrained to a constant primary key (`isConstTableAt`),
   (b) a two-table join has a constant-PK left table and a PK-equijoin right table
       (`isInnerUniqueRight`), or
   (c) a two-table join projects the full PK of the left table and has a PK-equijoin
       right table (`isInnerUniqueRight`).
   Preserves `evalQuery db` row-for-row on valid databases (`constTableDistinctElim_sound`).

3. **`selfJoinToAggregate`** (`join.self-join-to-aggregate`):
   Rewrites a `SELECT DISTINCT t0.k FROM t t0, t t1 WHERE t0.k = t1.k AND p1(t0) AND p2(t1)`
   self-join into a single-scan grouped aggregate with conditional counts `> 0`.
   Preserves `evalQuery db` up to permutation (`selfJoinToAggregate_perm`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared local helpers -/

private def jsNodup : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && jsNodup xs

/-! ## Pass 1: `join.single-row-values` (`singleRowValuesInline`) -/

private def jsInnerPureOuter (lvl : Nat) (innerItems : List (Expr × String)) : Bool :=
  innerItems.all fun it =>
    exprPure it.1 && Expr.allCols none (fun l _ _ => l < lvl) 0 it.1

private def jsSingleRowColOk (lvl pos : Nat) (innerItems : List (Expr × String)) :
    Nat → Nat → String → Bool :=
  fun l p c => if l == lvl && p == pos then (lookupItemExpr innerItems c).isSome else true

private def jsSubstSingleRow (lvl pos : Nat) (innerItems : List (Expr × String)) :
    Nat → Nat → String → Expr :=
  fun l p c =>
    if l == lvl then
      if p == pos then
        match lookupItemExpr innerItems c with
        | some e => e
        | none => .lit .null
      else if p > pos then .col l (p - 1) c
      else .col l p c
    else .col l p c

private def jsFindSingleRow (lvl : Nat) (acc : List From) :
    List From → Option (List From × List (Expr × String) × List From)
  | [] => none
  | f :: rest =>
    match f with
    | .item (.derived (.mk false innerItems [] [] none [] 0 none)) =>
      if jsNodup (innerItems.map Prod.snd) && jsInnerPureOuter lvl innerItems then
        some (acc, innerItems, rest)
      else
        jsFindSingleRow lvl (acc ++ [f]) rest
    | _ => jsFindSingleRow lvl (acc ++ [f]) rest

private theorem jsFindSingleRow_spec (lvl : Nat) :
    ∀ (acc fs pre post : List From) (innerItems : List (Expr × String)),
      jsFindSingleRow lvl acc fs = some (pre, innerItems, post) →
      acc ++ fs = pre ++ [.item (.derived (.mk false innerItems [] [] none [] 0 none))] ++ post ∧
      jsNodup (innerItems.map Prod.snd) = true ∧
      jsInnerPureOuter lvl innerItems = true
  | _, [], _, _, _, h => by simp [jsFindSingleRow] at h
  | acc, f :: rest, pre, post, innerItems, h => by
    unfold jsFindSingleRow at h
    split at h
    · rename_i innerItems'
      split at h
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [Bool.and_eq_true] at hcond
        exact ⟨by simp, hcond.1, hcond.2⟩
      · have ih := jsFindSingleRow_spec lvl (acc ++ [_]) rest pre post innerItems h
        simpa [List.append_assoc] using ih
    · have ih := jsFindSingleRow_spec lvl (acc ++ [f]) rest pre post innerItems h
      simpa [List.append_assoc] using ih

private def jsGrpNotGlobal : Option (List Expr) → Bool
  | some [] => false
  | _ => true

private def jsSingleRowStep (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter grp ord off lim) =>
    if jsGrpNotGlobal grp && froms.length > 1 then
      match jsFindSingleRow lvl [] froms with
      | some (pre, innerItems, post) =>
        let pos := width pre
        let colOk := jsSingleRowColOk lvl pos innerItems
        if itemsAllCols (some lvl) colOk (lvl + 1) items &&
            exprsAllCols (some lvl) colOk (lvl + 1) filter &&
            optExprsAllCols (some lvl) colOk (lvl + 1) grp &&
            fromsAllCols (some lvl) colOk lvl post then
          let f := jsSubstSingleRow lvl pos innerItems
          .mk d
            (itemsMapCols (some lvl) f (lvl + 1) items)
            (pre ++ fromsMapCols (some lvl) f lvl post)
            (exprsMapCols (some lvl) f (lvl + 1) filter)
            (optExprsMapCols (some lvl) f (lvl + 1) grp)
            ord off lim
        else q
      | none => q
    else q
  | q => q

/-- **`singleRowValuesInline`** (`join.single-row-values`): inlines constant/outer-scoped
single-row derived tables out of `FROM`, substituting column references and shifting
subsequent FROM positions down by 1. -/
def singleRowValuesInline (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) jsSingleRowStep 0

private theorem jsSingleRowStep_outputNames (lvl : Nat) (q : Select) :
    (jsSingleRowStep lvl q).outputNames = q.outputNames := by
  unfold jsSingleRowStep
  split
  · split
    · split
      · dsimp only
        split
        · simp [Select.outputNames, itemsMapCols_names]
        · rfl
      · rfl
    · rfl
  · rfl

theorem singleRowValuesInline_outputNames (q : Query) :
    (singleRowValuesInline q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ jsSingleRowStep_outputNames 0 q

section SingleRowSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem jsEvalExpr_ext_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (e : Expr) (d : Nat),
      Expr.allCols none (fun l _ _ => l < bound) d e = true →
      exprPure e = true →
      evalExpr db S₂ g₂ e = evalExpr db S₁ g₁ e
  | .col l p c, _, hcol, _ => by
    simp only [Expr.allCols, decide_eq_true_eq] at hcol
    simp only [evalExpr, lookupCol, hpref l hcol]
  | .lit _, _, _, _ => rfl
  | .cmp _ a b, d, hcol, hp | .arith _ a b, d, hcol, hp | .and a b, d, hcol, hp
  | .or a b, d, hcol, hp | .strPred _ a b, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, jsEvalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol.1 hp.1,
      jsEvalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref b d hcol.2 hp.2]
  | .not a, d, hcol, hp | .isNull a, d, hcol, hp | .isNotNull a, d, hcol, hp
  | .size a, d, hcol, hp | .abs a, d, hcol, hp => by
    simp only [evalExpr, jsEvalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref a d hcol hp]
  | .caseWhen arms o, d, hcol, hp => by
    simp only [Expr.allCols, Bool.and_eq_true] at hcol
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [evalExpr, jsEvalArms_ext_pure db S₁ S₂ g₁ g₂ bound hpref arms d hcol.1 hp.1,
      jsEvalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref o d hcol.2 hp.2]
  | .fn _ args, d, hcol, hp | .array args, d, hcol, hp => by
    simp only [evalExpr, jsEvalValues_ext_pure db S₁ S₂ g₁ g₂ bound hpref args d hcol hp]
  | .countStar, _, _, hp | .agg _ _, _, _, hp | .exists _, _, _, hp | .sub _, _, _, hp => by cases hp

private theorem jsEvalValues_ext_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (es : List Expr) (d : Nat),
      exprsAllCols none (fun l _ _ => l < bound) d es = true →
      exprsPure es = true →
      evalValues db S₂ g₂ es = evalValues db S₁ g₁ es
  | [], _, _, _ => rfl
  | e :: es, d, hcol, hp => by
    simp only [exprsAllCols, Bool.and_eq_true] at hcol
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [evalValues, jsEvalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref e d hcol.1 hp.1,
      jsEvalValues_ext_pure db S₁ S₂ g₁ g₂ bound hpref es d hcol.2 hp.2]

private theorem jsEvalArms_ext_pure (db : Tables α) (S₁ S₂ : Stack α) (g₁ g₂ : List (Level α))
    (bound : Nat) (hpref : ∀ l < bound, S₁[l]? = S₂[l]?) :
    ∀ (arms : List (Expr × Expr)) (d : Nat),
      armsAllCols none (fun l _ _ => l < bound) d arms = true →
      armsPure arms = true →
      evalArms db S₂ g₂ arms = evalArms db S₁ g₁ arms
  | [], _, _, _ => rfl
  | (c, t) :: rest, d, ha, hpa => by
    simp only [armsAllCols, Bool.and_eq_true] at ha
    simp only [armsPure, Bool.and_eq_true] at hpa
    simp only [evalArms,
      jsEvalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref c d ha.1.1 hpa.1.1,
      jsEvalExpr_ext_pure db S₁ S₂ g₁ g₂ bound hpref t d ha.1.2 hpa.1.2,
      jsEvalArms_ext_pure db S₁ S₂ g₁ g₂ bound hpref rest d ha.2 hpa.2]
end

private theorem jsLookupCell_evalItems (db : Tables α) (S : Stack α) (g : List (Level α))
    (iitems : List (Expr × String)) (c : String) :
    lookupCell (evalItems db S g iitems) c =
      match lookupItemExpr iitems c with
      | some e => evalExpr db S g e
      | none => none := by
  induction iitems with
  | nil => rfl
  | cons it rest ih =>
    rcases it with ⟨e, name⟩
    simp only [evalItems, lookupCell, lookupItemExpr, List.find?_cons]
    cases h : (name == c) with
    | true => rfl
    | false => exact ih

private def jsSingleRowLvRel (pos : Nat) (row0 : Row α) (lv₁ lv₂ : Level α) : Prop :=
  ∃ lv_pre ext, lv_pre.length = pos ∧ lv₁ = lv_pre ++ [row0] ++ ext ∧ lv₂ = lv_pre ++ ext

private theorem jsSingleRowLvRel_append (pos : Nat) (row0 : Row α) {lv₁ lv₂ : Level α}
    (h : jsSingleRowLvRel pos row0 lv₁ lv₂) (ext' : Level α) :
    jsSingleRowLvRel pos row0 (lv₁ ++ ext') (lv₂ ++ ext') := by
  obtain ⟨lv_pre, ext, hlen, rfl, rfl⟩ := h
  exact ⟨lv_pre, ext ++ ext', hlen, by simp [List.append_assoc], by simp [List.append_assoc]⟩

private def jsSingleRowStackRel (S₀ : Stack α) (pos : Nat) (row0 : Row α)
    (d : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₀.length < d ∧
  S₁.length = d ∧ S₂.length = d ∧
  (∀ l < S₀.length, S₁[l]? = S₀[l]? ∧ S₂[l]? = S₀[l]?) ∧
  (∀ l, l ≠ S₀.length → S₁[l]? = S₂[l]?) ∧
  (∀ lv₁ lv₂, S₁[S₀.length]? = some lv₁ → S₂[S₀.length]? = some lv₂ →
    jsSingleRowLvRel pos row0 lv₁ lv₂)

private theorem jsSingleRow_spec (db : Tables α) (S₀ : Stack α) (pos : Nat)
    (innerItems : List (Expr × String))
    (hpure : jsInnerPureOuter S₀.length innerItems = true) :
    let lvl := S₀.length
    let row0 := lookupCell (evalItems db (S₀ ++ [[]]) [[]] innerItems)
    MapColsSpec db (some lvl) (jsSingleRowColOk lvl pos innerItems)
      (jsSubstSingleRow lvl pos innerItems) (jsSingleRowStackRel S₀ pos row0) := by
  intro lvl row0
  refine ⟨?_, ?_, ?_⟩
  · intro d S₁ S₂ lv h _
    obtain ⟨hgt, hlen1, hlen2, hpref, hoth, hlv⟩ := h
    refine ⟨by simp [nextDepth]; omega, by simp [nextDepth, hlen1], by simp [nextDepth, hlen2],
      fun l hl => ?_, fun l hl => ?_, fun lv₁ lv₂ h1 h2 => ?_⟩
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact hpref l hl
    · by_cases hlt1 : l < d
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        exact hoth l hl
      · by_cases hlt2 : l < d + 1
        · have heq : l = d := by omega
          subst heq
          simp [hlen1, hlen2]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rw [List.getElem?_append_left (by omega)] at h1
      rw [List.getElem?_append_left (by omega)] at h2
      exact hlv lv₁ lv₂ h1 h2
  · intro d S₁ S₂ h hstop
    simp only [beq_iff_eq, Option.some.injEq] at hstop
    have := h.1
    omega
  · intro d S₁ S₂ _ g₂ l p c h _ _
    obtain ⟨hgt, hlen1, hlen2, hpref, hoth, hlv⟩ := h
    simp only [jsSubstSingleRow]
    by_cases hl : l = lvl
    · subst hl
      simp only [beq_self_eq_true, ↓reduceIte]
      cases h1 : S₁[S₀.length]? with
      | none => exact absurd (List.getElem?_eq_none_iff.mp h1) (Nat.not_le.mpr (by omega))
      | some lv₁ =>
        cases h2 : S₂[S₀.length]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp h2) (Nat.not_le.mpr (by omega))
        | some lv₂ =>
          obtain ⟨lv_pre, ext, hpreLen, rfl, rfl⟩ := hlv lv₁ lv₂ h1 h2
          by_cases hp : p = pos
          · subst hp
            simp only [beq_self_eq_true, ↓reduceIte]
            have hget1 : (lv_pre ++ [row0] ++ ext)[lv_pre.length]? = some row0 := by
              rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
              rfl
            simp only [lookupCol, lvl, h1, ← hpreLen, hget1]
            rw [show row0 c = lookupCell (evalItems db (S₀ ++ [[]]) [[]] innerItems) c from rfl,
              jsLookupCell_evalItems]
            cases hlk : lookupItemExpr innerItems c with
            | none => simp [evalExpr, Scalar.ofLit_null]
            | some ie =>
              have hie_mem : ∃ n, (ie, n) ∈ innerItems := by
                unfold lookupItemExpr at hlk
                cases hf : innerItems.find? (·.2 == c) with
                | none => rw [hf] at hlk; cases hlk
                | some pair =>
                  rw [hf] at hlk; simp only [Option.map, Option.some.injEq] at hlk
                  subst hlk
                  exact ⟨pair.2, List.mem_of_find?_eq_some hf⟩
              obtain ⟨n, hmem⟩ := hie_mem
              have hpItem := List.all_eq_true.mp hpure (ie, n) hmem
              simp only [Bool.and_eq_true] at hpItem
              exact jsEvalExpr_ext_pure db (S₀ ++ [[]]) S₂ [[]] g₂ S₀.length
                (fun j hj => by
                  rw [List.getElem?_append_left hj, (hpref j hj).2])
                ie 0 hpItem.2 hpItem.1
          · have hpf : (p == pos) = false := beq_eq_false_iff_ne.mpr hp
            simp only [hpf, Bool.false_eq_true, ↓reduceIte]
            by_cases hgtp : p > pos
            · simp only [hgtp, ↓reduceIte, evalExpr, lookupCol, lvl, h1, h2]
              rw [List.append_assoc,
                List.getElem?_append_right (by omega : lv_pre.length ≤ p),
                List.getElem?_append_right (by omega : lv_pre.length ≤ p - 1)]
              have hsub : p - lv_pre.length = (p - 1 - lv_pre.length) + 1 := by omega
              rw [hsub, List.singleton_append, List.getElem?_cons_succ]
            · simp only [hgtp, ↓reduceIte, evalExpr, lookupCol, lvl, h1, h2]
              have hltp : p < lv_pre.length := by omega
              rw [List.append_assoc,
                List.getElem?_append_left hltp, List.getElem?_append_left hltp]
    · have hlf : (l == lvl) = false := beq_eq_false_iff_ne.mpr hl
      simp only [hlf, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol, hoth l hl]

private theorem jsSingleRowStackRel_push0 (S₀ : Stack α) (pos : Nat) (row0 : Row α)
    {lv₁ lv₂ : Level α} (h : jsSingleRowLvRel pos row0 lv₁ lv₂) :
    jsSingleRowStackRel S₀ pos row0 (S₀.length + 1) (S₀ ++ [lv₁]) (S₀ ++ [lv₂]) := by
  refine ⟨Nat.lt_succ_self _, by simp, by simp, fun l hl => ?_, fun l hl => ?_, fun a b ha hb => ?_⟩
  · rw [List.getElem?_append_left hl, List.getElem?_append_left hl]; exact ⟨rfl, rfl⟩
  · by_cases hlt : l < S₀.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at ha hb
    subst ha; subst hb; exact h

private theorem jsEvalItem_singleRow (db : Tables α) (S₀ : Stack α) (pos : Nat)
    (innerItems : List (Expr × String))
    (hpure : jsInnerPureOuter S₀.length innerItems = true)
    {lv₁ lv₂ : Level α}
    (hlv : jsSingleRowLvRel pos (lookupCell (evalItems db (S₀ ++ [[]]) [[]] innerItems)) lv₁ lv₂) :
    ∀ it : Item,
      it.allCols (some S₀.length) (jsSingleRowColOk S₀.length pos innerItems) S₀.length = true →
      evalItem db S₀ lv₂ (it.mapCols (some S₀.length) (jsSubstSingleRow S₀.length pos innerItems) S₀.length) =
        evalItem db S₀ lv₁ it := by
  intro it hit
  have hspec := jsSingleRow_spec db S₀ pos innerItems hpure
  have hS := jsSingleRowStackRel_push0 S₀ pos _ hlv
  cases it with
  | table _ => rfl
  | windowAgg _ _ _ _ => rfl
  | derived q => simp only [Item.mapCols, beq_self_eq_true, ↓reduceIte]
                 rfl
  | magicRecTrail _ _ _ _ _ _ _ _ _ _ => simp only [Item.mapCols, beq_self_eq_true, ↓reduceIte]
                                         rfl
  | lateral q =>
    simp only [Item.allCols, nextDepth] at hit
    simp only [Item.mapCols, nextDepth, evalItem, evalSelect_mapCols hspec hS q hit]
  | unnest e =>
    simp only [Item.allCols, nextDepth] at hit
    simp only [Item.mapCols, nextDepth, evalItem, evalExpr_mapCols hspec hS .nil e hit]
  | reach _ _ _ _ _ sk =>
    simp only [Item.allCols, nextDepth] at hit
    simp only [Item.mapCols, nextDepth, evalItem, evalValues_mapCols hspec hS .nil sk hit]
  | minDepthReach _ _ _ _ _ sk =>
    simp only [Item.allCols, nextDepth] at hit
    simp only [Item.mapCols, nextDepth, evalItem, evalValues_mapCols hspec hS .nil sk hit]
  | recTrail _ _ _ _ _ _ _ _ sk sc prior kf =>
    simp only [Item.allCols, nextDepth, Bool.and_eq_true] at hit
    simp only [Item.mapCols, nextDepth, evalItem,
      evalValues_mapCols hspec hS .nil sk hit.1.1.1,
      evalNamedExprs_mapCols hspec hS .nil sc hit.1.1.2,
      evalValueLists_mapCols hspec hS .nil prior hit.1.2,
      evalKeyFilters_mapCols hspec hS .nil kf hit.2]

private theorem jsCrossItems_singleRow (db : Tables α) (S₀ : Stack α) (pos : Nat)
    (innerItems : List (Expr × String))
    (hpure : jsInnerPureOuter S₀.length innerItems = true) :
    ∀ (is : List Item) (acc₁ acc₂ : List (Level α)),
      itemListAllCols (some S₀.length) (jsSingleRowColOk S₀.length pos innerItems) S₀.length is = true →
      Forall2 (jsSingleRowLvRel pos (lookupCell (evalItems db (S₀ ++ [[]]) [[]] innerItems))) acc₁ acc₂ →
      Forall2 (jsSingleRowLvRel pos (lookupCell (evalItems db (S₀ ++ [[]]) [[]] innerItems)))
        (crossItems db S₀ is acc₁)
        (crossItems db S₀ (itemListMapCols (some S₀.length) (jsSubstSingleRow S₀.length pos innerItems) S₀.length is) acc₂)
  | [], _, _, _, hacc => hacc
  | i :: rest, acc₁, acc₂, h, hacc => by
    simp only [itemListAllCols, Bool.and_eq_true] at h
    simp only [itemListMapCols, crossItems]
    apply jsCrossItems_singleRow db S₀ pos innerItems hpure rest _ _ h.2
    induction hacc with
    | nil => exact .nil
    | cons hxy _ ih =>
      simp only [List.flatMap_cons]
      apply Forall2.append _ ih
      rw [jsEvalItem_singleRow db S₀ pos innerItems hpure hxy i h.1]
      exact Forall2.of_map fun row _ => jsSingleRowLvRel_append pos _ hxy [row]

private theorem jsEvalFroms_singleRow (db : Tables α) (S₀ : Stack α) (pos : Nat)
    (innerItems : List (Expr × String))
    (hpure : jsInnerPureOuter S₀.length innerItems = true) :
    ∀ (fs : List From) (acc₁ acc₂ : List (Level α)),
      fromsAllCols (some S₀.length) (jsSingleRowColOk S₀.length pos innerItems) S₀.length fs = true →
      Forall2 (jsSingleRowLvRel pos (lookupCell (evalItems db (S₀ ++ [[]]) [[]] innerItems))) acc₁ acc₂ →
      Forall2 (jsSingleRowLvRel pos (lookupCell (evalItems db (S₀ ++ [[]]) [[]] innerItems)))
        (evalFroms db S₀ fs acc₁)
        (evalFroms db S₀ (fromsMapCols (some S₀.length) (jsSubstSingleRow S₀.length pos innerItems) S₀.length fs) acc₂)
  | [], _, _, _, hacc => hacc
  | .item i :: rest, acc₁, acc₂, h, hacc => by
    simp only [fromsAllCols, Bool.and_eq_true] at h
    simp only [fromsMapCols, evalFroms]
    apply jsEvalFroms_singleRow db S₀ pos innerItems hpure rest _ _ h.2
    induction hacc with
    | nil => exact .nil
    | cons hxy _ ih =>
      simp only [List.flatMap_cons]
      apply Forall2.append _ ih
      rw [jsEvalItem_singleRow db S₀ pos innerItems hpure hxy i h.1]
      exact Forall2.of_map fun row _ => jsSingleRowLvRel_append pos _ hxy [row]
  | .leftJoin is on :: rest, acc₁, acc₂, h, hacc => by
    simp only [fromsAllCols, nextDepth, Bool.and_eq_true] at h
    simp only [fromsMapCols, nextDepth, evalFroms]
    have hspec := jsSingleRow_spec db S₀ pos innerItems hpure
    apply jsEvalFroms_singleRow db S₀ pos innerItems hpure rest _ _ h.2
    induction hacc with
    | nil => exact .nil
    | @cons lv₁ lv₂ _ _ hxy _ ih =>
      simp only [List.flatMap_cons]
      apply Forall2.append _ ih
      have hcross := jsCrossItems_singleRow db S₀ pos innerItems hpure is [lv₁] [lv₂] h.1.1 (.cons hxy .nil)
      have hms := hcross.filter
        (p := fun lv' => isTrue (evalExpr db (S₀ ++ [lv']) [] on))
        (q := fun lv' => isTrue (evalExpr db (S₀ ++ [lv']) []
          (on.mapCols (some S₀.length) (jsSubstSingleRow S₀.length pos innerItems) (S₀.length + 1))))
        (fun lv₁' lv₂' hrel' => by
          dsimp only
          rw [evalExpr_mapCols hspec (jsSingleRowStackRel_push0 S₀ pos _ hrel') .nil on h.1.2])
      have hemp : ((crossItems db S₀ is [lv₁]).filter fun lv' => isTrue (evalExpr db (S₀ ++ [lv']) [] on)).isEmpty =
          ((crossItems db S₀ (itemListMapCols (some S₀.length) (jsSubstSingleRow S₀.length pos innerItems) S₀.length is) [lv₂]).filter
            fun lv' => isTrue (evalExpr db (S₀ ++ [lv']) []
              (on.mapCols (some S₀.length) (jsSubstSingleRow S₀.length pos innerItems) (S₀.length + 1)))).isEmpty := by
        have hlen := Forall2.length hms
        rw [Bool.eq_iff_iff]
        simp only [List.isEmpty_iff_length_eq_zero, hlen]
      rw [hemp]
      split
      · rw [itemListMapCols_map_nullRow]
        exact .cons (jsSingleRowLvRel_append pos _ hxy _) .nil
      · exact hms

private theorem jsSingleRowStep_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (jsSingleRowStep S.length q) = evalSelect db S q := by
  unfold jsSingleRowStep
  split
  · rename_i d items froms filter grp ord off lim
    split
    · rename_i hgrpOk
      cases hfind : jsFindSingleRow S.length [] froms with
      | none => rfl
      | some triple =>
        rcases triple with ⟨pre, innerItems, post⟩
        dsimp only
        split
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨⟨⟨hItems, hFilter⟩, hGrp⟩, hPost⟩ := hcond
          obtain ⟨hfromsEq, _, hiPure⟩ := jsFindSingleRow_spec S.length [] froms pre post innerItems hfind
          simp only [List.nil_append] at hfromsEq
          let lvl := S.length
          let pos := width pre
          let row0 := lookupCell (evalItems db (S ++ [[]]) [[]] innerItems)
          let f := jsSubstSingleRow lvl pos innerItems
          have hspec := jsSingleRow_spec db S pos innerItems hiPure
          have hpreLen : ∀ lv ∈ evalFroms db S pre [[]], lv.length = pos := fun lv hlv => by
            have := evalFroms_width_eq db S pre 0 [[]] (fun x hx => by simp at hx; subst hx; rfl) lv hlv
            simpa [pos] using this
          have hmid : evalFroms db S (pre ++ [.item (.derived (.mk false innerItems [] [] none [] 0 none))]) [[]] =
              (evalFroms db S pre [[]]).map (· ++ [row0]) := by
            rw [evalFroms_append]
            simp only [evalFroms, evalItem, evalSelect, orderRows_nil, window, holdsAll, row0,
              List.drop_zero, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil,
              List.map_cons, List.map_nil, List.nil_append]
            induction evalFroms db S pre [[]] with
            | nil => rfl
            | cons x xs ih => simp [ih]
          have haccRel : Forall2 (jsSingleRowLvRel pos row0)
              (evalFroms db S (pre ++ [.item (.derived (.mk false innerItems [] [] none [] 0 none))]) [[]])
              (evalFroms db S pre [[]]) := by
            rw [hmid]
            have : ∀ xs : List (Level α), (∀ lv ∈ xs, lv.length = pos) →
                Forall2 (jsSingleRowLvRel pos row0) (xs.map (· ++ [row0])) xs := by
              intro xs hxs
              induction xs with
              | nil => exact .nil
              | cons x xs ih =>
                exact .cons ⟨x, [], hxs x (by simp), by simp, by simp⟩
                  (ih fun y hy => hxs y (by simp [hy]))
            exact this _ hpreLen
          have hfromsRel : Forall2 (jsSingleRowLvRel pos row0)
              (evalFroms db S froms [[]])
              (evalFroms db S (pre ++ fromsMapCols (some lvl) f lvl post) [[]]) := by
            rw [hfromsEq, evalFroms_append, evalFroms_append db S pre (fromsMapCols (some lvl) f lvl post)]
            exact jsEvalFroms_singleRow db S pos innerItems hiPure post _ _ hPost haccRel
          have hkeptRel : Forall2 (jsSingleRowLvRel pos row0)
              ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
              ((evalFroms db S (pre ++ fromsMapCols (some lvl) f lvl post) [[]]).filter fun lv =>
                holdsAll db (S ++ [lv]) (exprsMapCols (some lvl) f (lvl + 1) filter)) :=
            hfromsRel.filter fun lv₁ lv₂ hrel => by
              rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues,
                evalValues_mapCols hspec (jsSingleRowStackRel_push0 S pos row0 hrel) .nil filter hFilter]
          have hgrp_items : ∀ (hd₁ hd₂ : Level α) (g₁ g₂ : List (Level α)),
              jsSingleRowLvRel pos row0 hd₁ hd₂ →
              Forall2 (jsSingleRowLvRel pos row0) g₁ g₂ →
              evalItems db (S ++ [hd₂]) g₂ (itemsMapCols (some lvl) f (lvl + 1) items) =
              evalItems db (S ++ [hd₁]) g₁ items := by
            intro hd₁ hd₂ g₁ g₂ hhd hg
            have hdl : ∀ x : Level α, (S ++ [x]).dropLast = S := by
              intro x; induction S with | nil => rfl | cons s ss ih => simp [List.dropLast, ih]
            have hfg : Forall2 (fun l1 l2 => jsSingleRowStackRel S pos row0 (lvl + 1)
                ((S ++ [hd₁]).dropLast ++ [l1]) ((S ++ [hd₂]).dropLast ++ [l2])) g₁ g₂ := by
              rw [hdl hd₁, hdl hd₂]
              induction hg with
              | nil => exact .nil
              | cons h1 _ ih => exact .cons (jsSingleRowStackRel_push0 S pos row0 h1) ih
            exact evalItems_mapCols hspec (jsSingleRowStackRel_push0 S pos row0 hhd) hfg items hItems
          cases grp with
          | none =>
            simp only [optExprsMapCols, evalSelect]
            have hout : (List.map (fun p => evalItems db (S ++ [p.1]) p.2 (itemsMapCols (some lvl) f (lvl + 1) items))
                  (List.map (fun lv => (lv, [lv]))
                    ((evalFroms db S (pre ++ fromsMapCols (some lvl) f lvl post) [[]]).filter fun lv =>
                      holdsAll db (S ++ [lv]) (exprsMapCols (some lvl) f (lvl + 1) filter)))) =
                List.map (fun p => evalItems db (S ++ [p.1]) p.2 items)
                  (List.map (fun lv => (lv, [lv]))
                    ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)) := by
              simp only [List.map_map, Function.comp_def]
              exact (hkeptRel.map_eq fun lv₁ lv₂ hrel =>
                (hgrp_items lv₁ lv₂ [lv₁] [lv₂] hrel (.cons hrel .nil)).symm).symm
            dsimp only [lvl, pos, f] at hout
            congr 1; congr 1
            cases d with
            | false => exact hout
            | true => exact congrArg (uniqueBy id) hout
          | some ks =>
            cases ks with
            | nil => simp [jsGrpNotGlobal] at hgrpOk
            | cons k ks' =>
              simp only [optExprsAllCols] at hGrp
              simp only [optExprsMapCols, exprsMapCols, evalSelect]
              have hgb : Forall2 (Forall2 (jsSingleRowLvRel pos row0))
                  (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                    ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter))
                  (groupBy (fun lv => evalKeys db (S ++ [lv])
                    (k.mapCols (some lvl) f (lvl + 1) :: exprsMapCols (some lvl) f (lvl + 1) ks'))
                    ((evalFroms db S (pre ++ fromsMapCols (some lvl) f lvl post) [[]]).filter fun lv =>
                      holdsAll db (S ++ [lv]) (exprsMapCols (some lvl) f (lvl + 1) filter))) :=
                hkeptRel.groupBy_eq fun lv₁ lv₂ hrel => by
                  rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
                  exact (evalValues_mapCols hspec (jsSingleRowStackRel_push0 S pos row0 hrel) .nil (k :: ks') hGrp).symm
              have hout : (List.map (fun p => evalItems db (S ++ [p.1]) p.2 (itemsMapCols (some lvl) f (lvl + 1) items))
                    (List.map (fun g => (g.headD [], g))
                      (groupBy (fun lv => evalKeys db (S ++ [lv])
                        (k.mapCols (some lvl) f (lvl + 1) :: exprsMapCols (some lvl) f (lvl + 1) ks'))
                        ((evalFroms db S (pre ++ fromsMapCols (some lvl) f lvl post) [[]]).filter fun lv =>
                          holdsAll db (S ++ [lv]) (exprsMapCols (some lvl) f (lvl + 1) filter))))) =
                  List.map (fun p => evalItems db (S ++ [p.1]) p.2 items)
                    (List.map (fun g => (g.headD [], g))
                      (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                        ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter))) := by
                simp only [List.map_map, Function.comp_def]
                have hne1 := groupBy_nonempty (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
                  ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)
                have hmap : ∀ {gs₁ gs₂ : List (List (Level α))},
                    (∀ g ∈ gs₁, g ≠ []) →
                    Forall2 (Forall2 (jsSingleRowLvRel pos row0)) gs₁ gs₂ →
                    gs₂.map (fun g => evalItems db (S ++ [g.headD []]) g (itemsMapCols (some lvl) f (lvl + 1) items)) =
                    gs₁.map (fun g => evalItems db (S ++ [g.headD []]) g items) := by
                  intro gs₁ gs₂ hne hgs
                  induction hgs with
                  | nil => rfl
                  | @cons g₁ g₂ rest₁ rest₂ hg _ ih =>
                    have hgne := hne g₁ (by simp)
                    cases hg with
                    | nil => exact absurd rfl hgne
                    | cons hhd htl =>
                      simp only [List.map_cons, List.headD_cons]
                      rw [hgrp_items _ _ _ _ hhd (.cons hhd htl),
                        ih (fun g hg' => hne g (by simp [hg']))]
                exact hmap hne1 hgb
              dsimp only [lvl, pos, f] at hout
              congr 1; congr 1
              cases d with
              | false => exact hout
              | true => exact congrArg (uniqueBy id) hout
        · rfl
    · rfl
  · rfl

theorem singleRowValuesInline_sound (db : Tables α) (q : Query) :
    evalQuery db (singleRowValuesInline q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (jsSingleRowStep_sound db) [] q

end SingleRowSound

/-! ## Pass 2: `join.const-table` & `join.inner-unique` (`constTableDistinctElim`) -/

private def jsIsLitColEqAt (lvl pos : Nat) (k : String) : Expr → Bool
  | .cmp .eq (.col l p c) (.lit _) => l == lvl && p == pos && c == k
  | .cmp .eq (.lit _) (.col l p c) => l == lvl && p == pos && c == k
  | _ => false

/-- True when `m.nodes` has a node mapping `nm` for `tbl` with `nm.key ≠ []` and
for every `k ∈ nm.key`, `filter` equates `(lvl, pos, k)` to a literal. -/
def isConstTableAt (m : Mapping) (lvl pos : Nat) (tbl : String) (filter : List Expr) : Bool :=
  m.nodes.any fun nm =>
    nm.table == tbl && !nm.key.isEmpty &&
    nm.key.all fun k => filter.any (jsIsLitColEqAt lvl pos k)

private def jsIsLeftOrOuterExpr (lvl : Nat) (e : Expr) : Bool :=
  exprPure e && Expr.allCols none (fun l p _ => l < lvl || (l == lvl && p == 0)) 0 e

private def jsIsColAt (lvl pos : Nat) (k : String) : Expr → Bool
  | .col l p c => l == lvl && p == pos && c == k
  | _ => false

private def jsIsRightKeyEqLeftAt (lvl : Nat) (k : String) : Expr → Bool
  | .cmp .eq a b =>
    (jsIsColAt lvl 1 k a && jsIsLeftOrOuterExpr lvl b) ||
    (jsIsColAt lvl 1 k b && jsIsLeftOrOuterExpr lvl a)
  | _ => false

/-- True when `m.nodes` has a node mapping `nm` for `tblR` with `nm.key ≠ []` and
for every `k ∈ nm.key`, `filter` equates `(lvl, 1, k)` to a pure expression depending
only on `(lvl, 0, _)` or outer levels `< lvl` (or literals). -/
def isInnerUniqueRight (m : Mapping) (lvl : Nat) (tblR : String) (filter : List Expr) : Bool :=
  m.nodes.any fun nm =>
    nm.table == tblR && !nm.key.isEmpty &&
    nm.key.all fun k => filter.any (jsIsRightKeyEqLeftAt lvl k)

private def jsProjectsNodeKeyAt (m : Mapping) (lvl pos : Nat) (tbl : String)
    (items : List (Expr × String)) : Bool :=
  m.nodes.any fun nm =>
    nm.table == tbl && !nm.key.isEmpty &&
    nm.key.all fun k => items.any fun it =>
      match it.1 with
      | .col l p c => l == lvl && p == pos && c == k
      | _ => false

private def jsConstTableDistinctStep (m : Mapping) (lvl : Nat) : Select → Select
  | q@(.mk true items [.item (.table tbl)] filter none ord off lim) =>
    if isConstTableAt m lvl 0 tbl filter then
      .mk false items [.item (.table tbl)] filter none ord off lim
    else q
  | q@(.mk true items [.item (.table tblL), .item (.table tblR)] filter none ord off lim) =>
    if isInnerUniqueRight m lvl tblR filter &&
        (isConstTableAt m lvl 0 tblL filter || jsProjectsNodeKeyAt m lvl 0 tblL items) then
      .mk false items [.item (.table tblL), .item (.table tblR)] filter none ord off lim
    else q
  | q => q

/-- **`constTableDistinctElim`** (`join.const-table` & `join.inner-unique`): drops
redundant `DISTINCT` when PK equality constraints or PK projections guarantee unique
output rows. -/
def constTableDistinctElim (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (jsConstTableDistinctStep m) 0

private theorem jsConstTableDistinctStep_outputNames (m : Mapping) (lvl : Nat) (q : Select) :
    (jsConstTableDistinctStep m lvl q).outputNames = q.outputNames := by
  unfold jsConstTableDistinctStep
  split
  · split <;> rfl
  · split <;> rfl
  · rfl

theorem constTableDistinctElim_outputNames (m : Mapping) (q : Query) :
    (constTableDistinctElim m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (jsConstTableDistinctStep_outputNames m) 0 q

section ConstTableSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem jsUniqueBy_id_of_nodup {β : Type} [DecidableEq β] :
    ∀ {xs : List β}, xs.Nodup → uniqueBy id xs = xs
  | [], _ => rfl
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [uniqueBy]
    have hnot : (xs.any fun y => decide (id y = id x)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      simp only [List.any_eq_true, id_eq, decide_eq_true_eq] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact hnd.1 hy
    rw [hnot]
    simp [jsUniqueBy_id_of_nodup hnd.2]

private theorem jsUniqueBy_id_of_length_le_one {β : Type} [DecidableEq β] :
    ∀ {xs : List β}, xs.length ≤ 1 → uniqueBy id xs = xs
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: _, h => by simp at h

private theorem jsList_length_le_one_of_pairwise_same {β γ : Type} {f : β → γ} :
    ∀ {xs : List β}, xs.Pairwise (fun a b => f a ≠ f b) →
      (∀ a ∈ xs, ∀ b ∈ xs, f a = f b) → xs.length ≤ 1
  | [], _, _ => Nat.zero_le 1
  | [_], _, _ => Nat.le_refl 1
  | a :: b :: _, hp, hsame => by
    rw [List.pairwise_cons] at hp
    exact absurd (hsame a (by simp) b (by simp)) (hp.1 b (by simp))

private theorem jsPairwise_filter {β : Type} {R : β → β → Prop} (p : β → Bool) :
    ∀ {xs : List β}, xs.Pairwise R → (xs.filter p).Pairwise R
  | [], _ => .nil
  | x :: xs, hp => by
    rw [List.pairwise_cons] at hp
    simp only [List.filter_cons]
    split
    · rw [List.pairwise_cons]
      exact ⟨fun y hy => hp.1 y (List.mem_filter.mp hy).1, jsPairwise_filter p hp.2⟩
    · exact jsPairwise_filter p hp.2

private theorem jsPairwise_flatMap_le_one {β γ : Type} {R : β → β → Prop} {Q : γ → γ → Prop}
    {f : β → List γ}
    (hle : ∀ x, (f x).length ≤ 1)
    (hrel : ∀ x y a b, R x y → a ∈ f x → b ∈ f y → Q a b) :
    ∀ {xs : List β}, xs.Pairwise R → (xs.flatMap f).Pairwise Q
  | [], _ => .nil
  | x :: xs, hp => by
    rw [List.pairwise_cons] at hp
    simp only [List.flatMap_cons]
    have hfx := hle x
    cases hfxEq : f x with
    | nil =>
      simp only [List.nil_append]
      exact jsPairwise_flatMap_le_one hle hrel hp.2
    | cons a rest =>
      rw [hfxEq] at hfx
      cases rest with
      | nil =>
        simp only [List.singleton_append, List.pairwise_cons]
        refine ⟨fun b hb => ?_, jsPairwise_flatMap_le_one hle hrel hp.2⟩
        obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb
        exact hrel x y a b (hp.1 y hy) (by simp [hfxEq]) hby
      | cons _ _ => simp at hfx

private theorem jsList_map_eq_iff {β γ : Type} {f g : β → γ} :
    ∀ {xs : List β}, xs.map f = xs.map g → ∀ x ∈ xs, f x = g x
  | [], _, _, hx => by simp at hx
  | a :: xs, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact jsList_map_eq_iff h.2 x hx'

private theorem jsHoldsAll_mem (db : Tables α) (S : Stack α) {filter : List Expr}
    (h : holdsAll db S filter = true) {e : Expr} (he : e ∈ filter) :
    isTrue (evalExpr db S [] e) = true := by
  rw [holdsAll_all, List.all_eq_true] at h
  exact h e he

mutual
private theorem jsEvalExpr_pure_col_agree (db : Tables α) (S₁ S₂ : Stack α)
    (P : Nat → Nat → String → Bool)
    (hagree : ∀ l p c, P l p c = true → lookupCol S₁ l p c = lookupCol S₂ l p c) :
    ∀ (e : Expr) (d : Nat), exprPure e = true → Expr.allCols none P d e = true →
      evalExpr db S₁ [] e = evalExpr db S₂ [] e
  | .col l p c, _, _, hc => hagree l p c hc
  | .lit _, _, _, _ => rfl
  | .cmp _ a b, d, hp, hc | .arith _ a b, d, hp, hc | .and a b, d, hp, hc
  | .or a b, d, hp, hc | .strPred _ a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [evalExpr,
      jsEvalExpr_pure_col_agree db S₁ S₂ P hagree a d hp.1 hc.1,
      jsEvalExpr_pure_col_agree db S₁ S₂ P hagree b d hp.2 hc.2]
  | .not a, d, hp, hc | .isNull a, d, hp, hc | .isNotNull a, d, hp, hc
  | .size a, d, hp, hc | .abs a, d, hp, hc => by
    simp only [evalExpr, jsEvalExpr_pure_col_agree db S₁ S₂ P hagree a d hp hc]
  | .caseWhen arms o, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [evalExpr,
      jsEvalArms_pure_col_agree db S₁ S₂ P hagree arms d hp.1 hc.1,
      jsEvalExpr_pure_col_agree db S₁ S₂ P hagree o d hp.2 hc.2]
  | .fn _ args, d, hp, hc | .array args, d, hp, hc => by
    simp only [evalExpr, jsEvalValues_pure_col_agree db S₁ S₂ P hagree args d hp hc]
  | .countStar, _, hp, _ | .agg _ _, _, hp, _ | .exists _, _, hp, _ | .sub _, _, hp, _ => by cases hp

private theorem jsEvalValues_pure_col_agree (db : Tables α) (S₁ S₂ : Stack α)
    (P : Nat → Nat → String → Bool)
    (hagree : ∀ l p c, P l p c = true → lookupCol S₁ l p c = lookupCol S₂ l p c) :
    ∀ (es : List Expr) (d : Nat), exprsPure es = true → exprsAllCols none P d es = true →
      evalValues db S₁ [] es = evalValues db S₂ [] es
  | [], _, _, _ => rfl
  | e :: es, d, hp, hc => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsAllCols, Bool.and_eq_true] at hc
    simp only [evalValues,
      jsEvalExpr_pure_col_agree db S₁ S₂ P hagree e d hp.1 hc.1,
      jsEvalValues_pure_col_agree db S₁ S₂ P hagree es d hp.2 hc.2]

private theorem jsEvalArms_pure_col_agree (db : Tables α) (S₁ S₂ : Stack α)
    (P : Nat → Nat → String → Bool)
    (hagree : ∀ l p c, P l p c = true → lookupCol S₁ l p c = lookupCol S₂ l p c) :
    ∀ (arms : List (Expr × Expr)) (d : Nat), armsPure arms = true → armsAllCols none P d arms = true →
      evalArms db S₁ [] arms = evalArms db S₂ [] arms
  | [], _, _, _ => rfl
  | (c, t) :: rest, d, hp, hc => by
    simp only [armsPure, Bool.and_eq_true] at hp
    simp only [armsAllCols, Bool.and_eq_true] at hc
    simp only [evalArms,
      jsEvalExpr_pure_col_agree db S₁ S₂ P hagree c d hp.1.1 hc.1.1,
      jsEvalExpr_pure_col_agree db S₁ S₂ P hagree t d hp.1.2 hc.1.2,
      jsEvalArms_pure_col_agree db S₁ S₂ P hagree rest d hp.2 hc.2]
end

private theorem jsLookupCol_append_self (S : Stack α) (lv : Level α) (p : Nat) (c : String) :
    lookupCol (S ++ [lv]) S.length p c = match lv[p]? with | some r => r c | none => none := by
  simp only [lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  rfl

private theorem jsConstTable_key_eq (db : Tables α) (S : Stack α) (pos : Nat) (k : String)
    (filter : List Expr)
    (heq : filter.any (jsIsLitColEqAt S.length pos k) = true)
    (lv₁ lv₂ : Level α) (r₁ r₂ : Row α)
    (h1 : lv₁[pos]? = some r₁) (h2 : lv₂[pos]? = some r₂)
    (hf1 : holdsAll db (S ++ [lv₁]) filter = true)
    (hf2 : holdsAll db (S ++ [lv₂]) filter = true) :
    r₁ k = r₂ k := by
  simp only [List.any_eq_true] at heq
  obtain ⟨e, heMem, heMatch⟩ := heq
  have ht1 := jsHoldsAll_mem db (S ++ [lv₁]) hf1 heMem
  have ht2 := jsHoldsAll_mem db (S ++ [lv₂]) hf2 heMem
  cases e with
  | cmp op a b =>
    cases op <;> try (simp [jsIsLitColEqAt] at heMatch)
    cases a with
    | col l p c =>
      cases b with
      | lit v =>
        simp only [jsIsLitColEqAt, Bool.and_eq_true, beq_iff_eq] at heMatch
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heMatch
        simp only [evalExpr, jsLookupCol_append_self, h1, h2] at ht1 ht2
        obtain ⟨x₁, hx1, hv1⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht1
        obtain ⟨x₂, hx2, hv2⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht2
        rw [hx1, hx2, ← hv1, ← hv2]
      | _ => simp [jsIsLitColEqAt] at heMatch
    | lit v =>
      cases b with
      | col l p c =>
        simp only [jsIsLitColEqAt, Bool.and_eq_true, beq_iff_eq] at heMatch
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heMatch
        simp only [evalExpr, jsLookupCol_append_self, h1, h2] at ht1 ht2
        obtain ⟨x₁, hv1, hx1⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht1
        obtain ⟨x₂, hv2, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht2
        rw [hx1, hx2, ← hv1, ← hv2]
      | _ => simp [jsIsLitColEqAt] at heMatch
    | _ => simp [jsIsLitColEqAt] at heMatch
  | _ => simp [jsIsLitColEqAt] at heMatch

private theorem jsIsColAt_eq (lvl pos : Nat) (k : String) :
    ∀ e : Expr, jsIsColAt lvl pos k e = true → e = .col lvl pos k
  | .col l p c, h => by
    simp only [jsIsColAt, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  | .lit _, h | .cmp .., h | .arith .., h | .and .., h | .or .., h | .not _, h
  | .isNull _, h | .isNotNull _, h | .caseWhen .., h | .size _, h | .abs _, h
  | .strPred .., h | .fn .., h | .countStar, h | .agg .., h | .exists _, h | .sub _, h
  | .array _, h => by simp [jsIsColAt] at h

private theorem jsInnerUniqueRight_key_eq (db : Tables α) (S : Stack α) (k : String)
    (filter : List Expr)
    (heq : filter.any (jsIsRightKeyEqLeftAt S.length k) = true)
    (rL rR₁ rR₂ : Row α)
    (hf1 : holdsAll db (S ++ [[rL, rR₁]]) filter = true)
    (hf2 : holdsAll db (S ++ [[rL, rR₂]]) filter = true) :
    rR₁ k = rR₂ k := by
  have hagree : ∀ l p c, (l < S.length || (l == S.length && p == 0)) = true →
      lookupCol (S ++ [[rL, rR₁]]) l p c = lookupCol (S ++ [[rL, rR₂]]) l p c := by
    intro l p c hp
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with hlt | ⟨rfl, rfl⟩
    · simp [lookupCol, List.getElem?_append_left hlt]
    · simp [lookupCol]
  simp only [List.any_eq_true] at heq
  obtain ⟨e, heMem, heMatch⟩ := heq
  have ht1 := jsHoldsAll_mem db (S ++ [[rL, rR₁]]) hf1 heMem
  have ht2 := jsHoldsAll_mem db (S ++ [[rL, rR₂]]) hf2 heMem
  cases e with
  | cmp op a b =>
    cases op <;> try (simp [jsIsRightKeyEqLeftAt] at heMatch)
    simp only [jsIsRightKeyEqLeftAt, Bool.or_eq_true, Bool.and_eq_true, jsIsLeftOrOuterExpr] at heMatch
    rcases heMatch with ⟨ha, hpure, hcols⟩ | ⟨hb, hpure, hcols⟩
    · have haEq := jsIsColAt_eq S.length 1 k a ha
      subst haEq
      have hsame := jsEvalExpr_pure_col_agree db (S ++ [[rL, rR₁]]) (S ++ [[rL, rR₂]]) _ hagree b 0 hpure hcols
      simp only [evalExpr, jsLookupCol_append_self, List.getElem?_cons_succ, List.getElem?_cons_zero] at ht1 ht2
      rw [hsame] at ht1
      obtain ⟨x₁, hx1, hv1⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht1
      obtain ⟨x₂, hx2, hv2⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht2
      rw [hx1, hx2, ← hv1, ← hv2]
    · have hbEq := jsIsColAt_eq S.length 1 k b hb
      subst hbEq
      have hsame := jsEvalExpr_pure_col_agree db (S ++ [[rL, rR₁]]) (S ++ [[rL, rR₂]]) _ hagree a 0 hpure hcols
      simp only [evalExpr, jsLookupCol_append_self, List.getElem?_cons_succ, List.getElem?_cons_zero] at ht1 ht2
      rw [hsame] at ht1
      obtain ⟨x₁, hv1, hx1⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht1
      obtain ⟨x₂, hv2, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp ht2
      rw [hx1, hx2, ← hv1, ← hv2]
  | _ => simp [jsIsRightKeyEqLeftAt] at heMatch

private theorem jsInnerUniqueRight_le_one (m : Mapping) (db : Tables α) (hv : ValidDb m db)
    (S : Stack α) (tblR : String) (filter : List Expr)
    (hu : isInnerUniqueRight m S.length tblR filter = true) (rL : Row α) :
    ((db tblR).filter fun rR => holdsAll db (S ++ [[rL, rR]]) filter).length ≤ 1 := by
  unfold isInnerUniqueRight at hu
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hu
  obtain ⟨nm, hnmMem, ⟨rfl, _⟩, hkeys⟩ := hu
  have hpw := (hv.1 nm hnmMem).2
  apply jsList_length_le_one_of_pairwise_same (f := fun r => nm.key.map r)
    (jsPairwise_filter _ hpw)
  intro r₁ hr₁ r₂ hr₂
  apply List.map_congr_left
  intro k hk
  exact jsInnerUniqueRight_key_eq db S k filter (List.any_eq_true.mpr (hkeys k hk)) rL r₁ r₂
    (List.mem_filter.mp hr₁).2 (List.mem_filter.mp hr₂).2

private theorem jsConstTableDistinctStep_sound (m : Mapping) (db : Tables α) (hv : ValidDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (jsConstTableDistinctStep m S.length q) = evalSelect db S q := by
  unfold jsConstTableDistinctStep
  split
  · -- Case (a): single table with `isConstTableAt`
    rename_i items tbl filter ord off lim
    split
    · rename_i hconst
      simp only [evalSelect, Bool.false_eq_true, ↓reduceIte]
      congr 1; congr 1
      symm
      apply jsUniqueBy_id_of_length_le_one
      simp only [List.length_map]
      unfold isConstTableAt at hconst
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hconst
      obtain ⟨nm, hnmMem, ⟨rfl, _⟩, hkeys⟩ := hconst
      have hpw := (hv.1 nm hnmMem).2
      have hfroms : evalFroms db S [.item (.table nm.table)] [[]] = (db nm.table).map fun r => [r] := by
        simp [evalFroms, evalItem]
      rw [hfroms, List.filter_map, List.length_map]
      apply jsList_length_le_one_of_pairwise_same (f := fun r => nm.key.map r)
        (jsPairwise_filter _ hpw)
      intro r₁ hr₁ r₂ hr₂
      apply List.map_congr_left
      intro k hk
      exact jsConstTable_key_eq db S 0 k filter (List.any_eq_true.mpr (hkeys k hk)) [r₁] [r₂] r₁ r₂ rfl rfl
        (List.mem_filter.mp hr₁).2 (List.mem_filter.mp hr₂).2
    · rfl
  · -- Cases (b) & (c): two-table join with `isInnerUniqueRight`
    rename_i items tblL tblR filter ord off lim
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hcond
      obtain ⟨huniqR, hL⟩ := hcond
      simp only [evalSelect, Bool.false_eq_true, ↓reduceIte]
      congr 1; congr 1
      symm
      have hfroms : evalFroms db S [.item (.table tblL), .item (.table tblR)] [[]] =
          (db tblL).flatMap fun rL => (db tblR).map fun rR => [rL, rR] := by
        simp [evalFroms, evalItem, List.flatMap_map]
      have hkept : ((evalFroms db S [.item (.table tblL), .item (.table tblR)] [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) filter) =
          (db tblL).flatMap fun rL =>
            ((db tblR).filter fun rR => holdsAll db (S ++ [[rL, rR]]) filter).map fun rR => [rL, rR] := by
        rw [hfroms, List.filter_flatMap]
        apply flatMap_congr_left; intro rL _
        rw [List.filter_map]; rfl
      rcases hL with hconstL | hprojL
      · -- Case (b): `isConstTableAt` on `tblL`
        apply jsUniqueBy_id_of_length_le_one
        simp only [List.length_map]
        rw [hkept]
        unfold isConstTableAt at hconstL
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hconstL
        obtain ⟨nmL, hnmLMem, ⟨rfl, _⟩, hkeysL⟩ := hconstL
        have hpwL := (hv.1 nmL hnmLMem).2
        have hpwKept : ((db nmL.table).flatMap fun rL =>
            ((db tblR).filter fun rR => holdsAll db (S ++ [[rL, rR]]) filter).map fun rR => [rL, rR]).Pairwise
            (fun lv₁ lv₂ => match lv₁, lv₂ with
              | [r₁, _], [r₂, _] => nmL.key.map r₁ ≠ nmL.key.map r₂
              | _, _ => False) := by
          apply jsPairwise_flatMap_le_one
            (fun rL => by
              rw [List.length_map]
              exact jsInnerUniqueRight_le_one m db hv S tblR filter huniqR rL)
            (fun rL₁ rL₂ a b hne ha hb => by
              simp only [List.mem_map] at ha hb
              obtain ⟨rR₁, _, rfl⟩ := ha
              obtain ⟨rR₂, _, rfl⟩ := hb
              exact hne)
            hpwL
        apply jsList_length_le_one_of_pairwise_same
          (f := fun lv => match lv with | [r, _] => some (nmL.key.map r) | _ => none)
        · exact hpwKept.imp fun {a b} h => by
            cases a with
            | nil => exact absurd h id
            | cons x₁ rest₁ =>
              cases rest₁ with
              | nil => exact absurd h id
              | cons y₁ rest₁' =>
                cases rest₁' with
                | cons _ _ => exact absurd h id
                | nil =>
                  cases b with
                  | nil => exact absurd h id
                  | cons x₂ rest₂ =>
                    cases rest₂ with
                    | nil => exact absurd h id
                    | cons y₂ rest₂' =>
                      cases rest₂' with
                      | cons _ _ => exact absurd h id
                      | nil => intro heq; exact h (Option.some.inj heq)
        · intro lv₁ hlv₁ lv₂ hlv₂
          obtain ⟨rL₁, _, hmem₁⟩ := List.mem_flatMap.mp hlv₁
          obtain ⟨rL₂, _, hmem₂⟩ := List.mem_flatMap.mp hlv₂
          simp only [List.mem_map, List.mem_filter] at hmem₁ hmem₂
          obtain ⟨rR₁, ⟨_, hf₁⟩, rfl⟩ := hmem₁
          obtain ⟨rR₂, ⟨_, hf₂⟩, rfl⟩ := hmem₂
          dsimp only
          congr 1
          apply List.map_congr_left; intro k hk
          exact jsConstTable_key_eq db S 0 k filter (List.any_eq_true.mpr (hkeysL k hk)) [rL₁, rR₁] [rL₂, rR₂] rL₁ rL₂ rfl rfl hf₁ hf₂
      · -- Case (c): `items` projects full PK of `tblL`
        apply jsUniqueBy_id_of_nodup
        rw [hkept]
        unfold jsProjectsNodeKeyAt at hprojL
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hprojL
        obtain ⟨nmL, hnmLMem, ⟨rfl, _⟩, hkeysL⟩ := hprojL
        have hpwL := (hv.1 nmL hnmLMem).2
        have hpwKept : ((db nmL.table).flatMap fun rL =>
            ((db tblR).filter fun rR => holdsAll db (S ++ [[rL, rR]]) filter).map fun rR => [rL, rR]).Pairwise
            (fun lv₁ lv₂ => match lv₁, lv₂ with
              | [r₁, _], [r₂, _] => nmL.key.map r₁ ≠ nmL.key.map r₂
              | _, _ => False) := by
          apply jsPairwise_flatMap_le_one
            (fun rL => by
              rw [List.length_map]
              exact jsInnerUniqueRight_le_one m db hv S tblR filter huniqR rL)
            (fun rL₁ rL₂ a b hne ha hb => by
              simp only [List.mem_map] at ha hb
              obtain ⟨rR₁, _, rfl⟩ := ha
              obtain ⟨rR₂, _, rfl⟩ := hb
              exact hne)
            hpwL
        simp only [List.map_map, Function.comp_def, List.Nodup]
        rw [List.pairwise_map]
        exact hpwKept.imp fun {lv₁ lv₂} hneq => by
          intro hitemsEq
          cases lv₁ with
          | nil => exact absurd hneq id
          | cons r₁ t₁ =>
            cases t₁ with
            | nil => exact absurd hneq id
            | cons s₁ t₁' =>
              cases t₁' with
              | cons _ _ => exact absurd hneq id
              | nil =>
                cases lv₂ with
                | nil => exact absurd hneq id
                | cons r₂ t₂ =>
                  cases t₂ with
                  | nil => exact absurd hneq id
                  | cons s₂ t₂' =>
                    cases t₂' with
                    | cons _ _ => exact absurd hneq id
                    | nil =>
                      apply hneq
                      apply List.map_congr_left
                      intro k hk
                      have hproj := hkeysL k hk
                      simp only [List.any_eq_true] at hproj
                      obtain ⟨it, hitMem, hitMatch⟩ := hproj
                      cases hite : it.1 with
                      | col l p c =>
                        rw [hite] at hitMatch
                        simp only [Bool.and_eq_true, beq_iff_eq] at hitMatch
                        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hitMatch
                        rw [evalItems_eq, evalItems_eq] at hitemsEq
                        have hpair := jsList_map_eq_iff hitemsEq it hitMem
                        have hval := congrArg Prod.snd hpair
                        simp only [hite, evalExpr, jsLookupCol_append_self, List.getElem?_cons_zero] at hval
                        exact hval
                      | _ => rw [hite] at hitMatch; cases hitMatch
    · rfl
  · rfl

theorem constTableDistinctElim_sound (m : Mapping) (db : Tables α) (hv : ValidDb m db) (q : Query) :
    evalQuery db (constTableDistinctElim m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (jsConstTableDistinctStep_sound m db hv) [] q

end ConstTableSound

/-! ## Pass 3: `join.self-join-to-aggregate` (`selfJoinToAggregate`) -/

/-- Order law for `COUNT(...) > 0`: comparing `Scalar.ofNat n` against `0` with `>`
returns true iff `n > 0`. -/
structure CountPosLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  ofNat_gt_zero : ∀ n : Nat,
    isTrue (cmpCell .gt (some (Scalar.ofNat n : α)) (Scalar.ofLit (.int 0))) = decide (n > 0)

private def jsIsSelfJoinKeyEq (lvl : Nat) (k : String) : Expr → Bool
  | .cmp .eq (.col l1 p1 c1) (.col l2 p2 c2) =>
    l1 == lvl && l2 == lvl && c1 == k && c2 == k &&
    ((p1 == 0 && p2 == 1) || (p1 == 1 && p2 == 0))
  | _ => false

private def jsOnlyPosAt (lvl pos : Nat) (e : Expr) : Bool :=
  exprPure e && Expr.allCols none (fun l p _ => l == lvl && p == pos) 0 e

private def jsShiftPos1To0 (lvl : Nat) : Nat → Nat → String → Expr :=
  fun l p c => if l == lvl && p == 1 then .col lvl 0 c else .col l p c

private def jsSelfJoinSelect (lvl : Nat) : Select → Select
  | q@(.mk true [(.col l0 p0 k, outName)] [.item (.table tbl1), .item (.table tbl2)]
        [eqCond, p1, p2] none [] 0 none) =>
    if l0 == lvl && p0 == 0 && tbl1 == tbl2 &&
        jsIsSelfJoinKeyEq lvl k eqCond &&
        jsOnlyPosAt lvl 0 p1 && jsOnlyPosAt lvl 1 p2 then
      let p2' := p2.mapCols none (jsShiftPos1To0 lvl) 0
      let inner : Select :=
        .mk false
          [ (.col lvl 0 k, "__k")
          , (.agg .count (.caseWhen [(p1, .lit (.int 1))] (.lit .null)), "__c1")
          , (.agg .count (.caseWhen [(p2', .lit (.int 1))] (.lit .null)), "__c2") ]
          [.item (.table tbl1)]
          [.isNotNull (.col lvl 0 k)]
          (some [.col lvl 0 k])
          [] 0 none
      .mk false
        [(.col lvl 0 "__k", outName)]
        [.item (.derived inner)]
        [ .cmp .gt (.col lvl 0 "__c1") (.lit (.int 0))
        , .cmp .gt (.col lvl 0 "__c2") (.lit (.int 0)) ]
        none [] 0 none
    else q
  | .unionAll names a b => .unionAll names (jsSelfJoinSelect lvl a) (jsSelfJoinSelect lvl b)
  | q => q

/-- **`selfJoinToAggregate`** (`join.self-join-to-aggregate`): rewrites a `DISTINCT`
equi-self-join `SELECT DISTINCT t0.k FROM t t0, t t1 WHERE t0.k = t1.k AND p1(t0) AND p2(t1)`
into a single-scan grouped aggregate with `COUNT(CASE WHEN p1 THEN 1 END) > 0` and
`COUNT(CASE WHEN p2 THEN 1 END) > 0`. -/
def selfJoinToAggregate (q : Query) : Query :=
  jsSelfJoinSelect 0 q

private theorem jsSelfJoinSelect_outputNames (lvl : Nat) (q : Select) :
    (jsSelfJoinSelect lvl q).outputNames = q.outputNames := by
  unfold jsSelfJoinSelect
  split
  · split <;> rfl
  · rfl
  · rfl

theorem selfJoinToAggregate_outputNames (q : Query) :
    (selfJoinToAggregate q).outputNames = q.outputNames :=
  jsSelfJoinSelect_outputNames 0 q

section SelfJoinSound
variable {α : Type} [Scalar α] [DecidableEq α]

mutual
private theorem jsEvalExpr_shiftPos1To0 (db : Tables α) (S : Stack α) (r₁ r₂ : Row α) :
    ∀ (e : Expr) (d : Nat),
      exprPure e = true →
      Expr.allCols none (fun l p _ => l == S.length && p == 1) d e = true →
      evalExpr db (S ++ [[r₂]]) [] (e.mapCols none (jsShiftPos1To0 S.length) d) =
        evalExpr db (S ++ [[r₁, r₂]]) [] e
  | .col l p c, _, _, hc => by
    simp only [Expr.allCols, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp [Expr.mapCols, jsShiftPos1To0, evalExpr, lookupCol]
  | .lit _, _, _, _ => rfl
  | .cmp _ a b, d, hp, hc | .arith _ a b, d, hp, hc | .and a b, d, hp, hc
  | .or a b, d, hp, hc | .strPred _ a b, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      jsEvalExpr_shiftPos1To0 db S r₁ r₂ a d hp.1 hc.1,
      jsEvalExpr_shiftPos1To0 db S r₁ r₂ b d hp.2 hc.2]
  | .not a, d, hp, hc | .isNull a, d, hp, hc | .isNotNull a, d, hp, hc
  | .size a, d, hp, hc | .abs a, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, jsEvalExpr_shiftPos1To0 db S r₁ r₂ a d hp hc]
  | .caseWhen arms o, d, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      jsEvalArms_shiftPos1To0 db S r₁ r₂ arms d hp.1 hc.1,
      jsEvalExpr_shiftPos1To0 db S r₁ r₂ o d hp.2 hc.2]
  | .fn _ args, d, hp, hc | .array args, d, hp, hc => by
    simp only [Expr.mapCols, evalExpr, jsEvalValues_shiftPos1To0 db S r₁ r₂ args d hp hc]
  | .countStar, _, hp, _ | .agg _ _, _, hp, _ | .exists _, _, hp, _ | .sub _, _, hp, _ => by cases hp

private theorem jsEvalValues_shiftPos1To0 (db : Tables α) (S : Stack α) (r₁ r₂ : Row α) :
    ∀ (es : List Expr) (d : Nat),
      exprsPure es = true →
      exprsAllCols none (fun l p _ => l == S.length && p == 1) d es = true →
      evalValues db (S ++ [[r₂]]) [] (exprsMapCols none (jsShiftPos1To0 S.length) d es) =
        evalValues db (S ++ [[r₁, r₂]]) [] es
  | [], _, _, _ => rfl
  | e :: es, d, hp, hc => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsAllCols, Bool.and_eq_true] at hc
    simp only [exprsMapCols, evalValues,
      jsEvalExpr_shiftPos1To0 db S r₁ r₂ e d hp.1 hc.1,
      jsEvalValues_shiftPos1To0 db S r₁ r₂ es d hp.2 hc.2]

private theorem jsEvalArms_shiftPos1To0 (db : Tables α) (S : Stack α) (r₁ r₂ : Row α) :
    ∀ (arms : List (Expr × Expr)) (d : Nat),
      armsPure arms = true →
      armsAllCols none (fun l p _ => l == S.length && p == 1) d arms = true →
      evalArms db (S ++ [[r₂]]) [] (armsMapCols none (jsShiftPos1To0 S.length) d arms) =
        evalArms db (S ++ [[r₁, r₂]]) [] arms
  | [], _, _, _ => rfl
  | (c, t) :: rest, d, hp, hc => by
    simp only [armsPure, Bool.and_eq_true] at hp
    simp only [armsAllCols, Bool.and_eq_true] at hc
    simp only [armsMapCols, evalArms,
      jsEvalExpr_shiftPos1To0 db S r₁ r₂ c d hp.1.1 hc.1.1,
      jsEvalExpr_shiftPos1To0 db S r₁ r₂ t d hp.1.2 hc.1.2,
      jsEvalArms_shiftPos1To0 db S r₁ r₂ rest d hp.2 hc.2]
end

private theorem jsGroupBy_keys_nodup {β κ : Type} [DecidableEq κ] (key : β → κ) (d : β) :
    ∀ (xs : List β), ((groupBy key xs).map fun g => key (g.headD d)).Nodup := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ((groupBy key xs).map fun g => key (g.headD d)).Nodup := by
    intro n; induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy, List.map_cons, List.headD_cons, List.nodup_cons]
        refine ⟨?_, ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega))⟩
        intro hmem
        simp only [List.mem_map] at hmem
        obtain ⟨g, hg, hkey⟩ := hmem
        have hgne := groupBy_nonempty key (rest.filter fun y => !decide (key y = key x)) g hg
        cases g with
        | nil => exact absurd rfl hgne
        | cons y tl =>
          simp only [List.headD_cons] at hkey
          have hy := groupBy_mem_subset key (rest.filter fun y => !decide (key y = key x)) (y :: tl) hg y (by simp)
          have hne := (List.mem_filter.mp hy).2
          simp [hkey] at hne
  intro xs; exact aux xs.length xs (Nat.le_refl _)

private theorem jsGroupBy_group_mem {β κ : Type} [DecidableEq κ] (key : β → κ) (d : β) :
    ∀ (xs : List β) (g : List β), g ∈ groupBy key xs →
      g ≠ [] ∧ ∀ y, y ∈ g ↔ y ∈ xs ∧ key y = key (g.headD d) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ∀ g ∈ groupBy key xs, g ≠ [] ∧ ∀ y, y ∈ g ↔ y ∈ xs ∧ key y = key (g.headD d) := by
    intro n; induction n with
    | zero =>
      intro xs hlen g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen g hg
      cases xs with
      | nil => simp [groupBy] at hg
      | cons x rest =>
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | hrest
        · refine ⟨List.cons_ne_nil _ _, fun y => ?_⟩
          simp only [List.headD_cons, List.mem_cons, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro (rfl | ⟨hy, hk⟩)
            · exact ⟨Or.inl rfl, rfl⟩
            · exact ⟨Or.inr hy, hk⟩
          · rintro ⟨rfl | hy, hk⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hy, hk⟩
        · obtain ⟨hgne, hmem⟩ := ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)) g hrest
          have hhd_ne : key (g.headD d) ≠ key x := by
            cases g with
            | nil => exact absurd rfl hgne
            | cons z tl =>
              simp only [List.headD_cons]
              have hz := (hmem z).mp (by simp)
              have := (List.mem_filter.mp hz.1).2
              simpa using this
          refine ⟨hgne, fun y => ?_⟩
          rw [hmem y]
          simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons]
          constructor
          · rintro ⟨⟨hy, _⟩, hk⟩; exact ⟨Or.inr hy, hk⟩
          · rintro ⟨rfl | hy, hk⟩
            · exact absurd hk.symm hhd_ne
            · exact ⟨⟨hy, fun heq => hhd_ne (hk.symm.trans heq)⟩, hk⟩
  intro xs g hg; exact aux xs.length xs (Nat.le_refl _) g hg

private theorem jsGroupBy_exists_group {β κ : Type} [DecidableEq κ] (key : β → κ) (d : β) :
    ∀ (xs : List β) (x : β), x ∈ xs → ∃ g ∈ groupBy key xs, key (g.headD d) = key x := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ∀ x ∈ xs, ∃ g ∈ groupBy key xs, key (g.headD d) = key x := by
    intro n; induction n with
    | zero =>
      intro xs hlen x hx
      cases xs with
      | nil => simp at hx
      | cons _ _ => simp at hlen
    | succ m ih =>
      intro xs hlen x hx
      cases xs with
      | nil => simp at hx
      | cons y rest =>
        simp only [groupBy]
        by_cases hk : key x = key y
        · exact ⟨y :: rest.filter (fun z => decide (key z = key y)), by simp, by simp [hk]⟩
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd rfl hk
          · have hxFilt : x ∈ rest.filter (fun z => !decide (key z = key y)) :=
              List.mem_filter.mpr ⟨hx', by simp [hk]⟩
            obtain ⟨g, hg, hkg⟩ := ih _ (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega)) x hxFilt
            exact ⟨g, List.mem_cons_of_mem _ hg, hkg⟩
  intro xs x hx; exact aux xs.length xs (Nat.le_refl _) x hx

private theorem jsFilterMap_caseCount {β : Type} (P : β → Bool) (v : α) :
    ∀ xs : List β,
      ((xs.map fun r => if P r then some v else (none : Option α)).filterMap id).length =
        (xs.filter P).length
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.filter_cons]
    cases hpx : P x <;>
      simp only [↓reduceIte, Bool.false_eq_true, List.filterMap_cons, id_eq, List.length_cons,
        jsFilterMap_caseCount P v xs]

private theorem jsPerm_of_nodup_mem_iff {β : Type} [DecidableEq β] :
    ∀ {xs ys : List β}, xs.Nodup → ys.Nodup → (∀ a, a ∈ xs ↔ a ∈ ys) → xs.Perm ys
  | [], ys, _, _, hmem => by
    cases ys with
    | nil => exact .nil
    | cons y _ => exact absurd ((hmem y).mpr (by simp)) (by simp)
  | x :: xs, ys, hndX, hndY, hmem => by
    rw [List.nodup_cons] at hndX
    have hxY : x ∈ ys := (hmem x).mp (by simp)
    have hpermY : ys.Perm (x :: ys.erase x) := List.perm_cons_erase hxY
    have hndErase : (ys.erase x).Nodup := hndY.erase x
    have hmem' : ∀ a, a ∈ xs ↔ a ∈ ys.erase x := fun a => by
      constructor
      · intro ha
        have hne : a ≠ x := fun h => hndX.1 (h ▸ ha)
        exact (List.mem_erase_of_ne hne).mpr ((hmem a).mp (by simp [ha]))
      · intro ha
        have hne : a ≠ x := fun h => by
          subst h
          have hnd' := hpermY.nodup_iff.mp hndY
          rw [List.nodup_cons] at hnd'
          exact hnd'.1 ha
        have haY := List.mem_of_mem_erase ha
        rcases List.mem_cons.mp ((hmem a).mpr haY) with rfl | hax
        · exact absurd rfl hne
        · exact hax
    exact (List.Perm.cons x (jsPerm_of_nodup_mem_iff hndX.2 hndErase hmem')).trans hpermY.symm

private theorem jsSelfJoin_matched_perm (hl : CountPosLaws α) (db : Tables α) (S : Stack α)
    (l0 p0 : Nat) (k outName tbl1 tbl2 : String) (eqCond p1 p2 : Expr)
    (hcond : (l0 == S.length && p0 == 0 && tbl1 == tbl2 &&
      jsIsSelfJoinKeyEq S.length k eqCond &&
      jsOnlyPosAt S.length 0 p1 && jsOnlyPosAt S.length 1 p2) = true) :
    List.Perm
      (evalSelect db S
        (.mk false
          [(.col S.length 0 "__k", outName)]
          [.item (.derived
            (.mk false
              [ (.col S.length 0 k, "__k")
              , (.agg .count (.caseWhen [(p1, .lit (.int 1))] (.lit .null)), "__c1")
              , (.agg .count (.caseWhen [(p2.mapCols none (jsShiftPos1To0 S.length) 0, .lit (.int 1))] (.lit .null)), "__c2") ]
              [.item (.table tbl1)]
              [.isNotNull (.col S.length 0 k)]
              (some [.col S.length 0 k])
              [] 0 none))]
          [ .cmp .gt (.col S.length 0 "__c1") (.lit (.int 0))
          , .cmp .gt (.col S.length 0 "__c2") (.lit (.int 0)) ]
          none [] 0 none))
      (evalSelect db S
        (.mk true [(.col l0 p0 k, outName)] [.item (.table tbl1), .item (.table tbl2)]
          [eqCond, p1, p2] none [] 0 none)) := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, heqCond⟩, hp1Cond⟩, hp2Cond⟩ := hcond
        let lvl := S.length
        let rows := db tbl1
        let p2' := p2.mapCols none (jsShiftPos1To0 lvl) 0
        let P1 : Row α → Bool := fun r => isTrue (evalExpr db (S ++ [[r]]) [] p1)
        let P2 : Row α → Bool := fun r => isTrue (evalExpr db (S ++ [[r]]) [] p2')
        have hp1_eq : ∀ r₁ r₂ : Row α,
            evalExpr db (S ++ [[r₁, r₂]]) [] p1 = evalExpr db (S ++ [[r₁]]) [] p1 := by
          intro r₁ r₂
          simp only [jsOnlyPosAt, Bool.and_eq_true] at hp1Cond
          apply jsEvalExpr_pure_col_agree db (S ++ [[r₁, r₂]]) (S ++ [[r₁]]) _ _ p1 0 hp1Cond.1 hp1Cond.2
          intro l p c hp
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          simp [lookupCol]
        have hp2_eq : ∀ r₁ r₂ : Row α,
            evalExpr db (S ++ [[r₁, r₂]]) [] p2 = evalExpr db (S ++ [[r₂]]) [] p2' := by
          intro r₁ r₂
          simp only [jsOnlyPosAt, Bool.and_eq_true] at hp2Cond
          exact (jsEvalExpr_shiftPos1To0 db S r₁ r₂ p2 0 hp2Cond.1 hp2Cond.2).symm
        have heqCond_eq : ∀ r₁ r₂ : Row α,
            isTrue (evalExpr db (S ++ [[r₁, r₂]]) [] eqCond) = isTrue (cmpCell .eq (r₁ k) (r₂ k)) := by
          intro r₁ r₂
          cases eqCond with
          | cmp op a b =>
            cases op <;> try (simp [jsIsSelfJoinKeyEq] at heqCond)
            cases a with
            | col l1 p1c c1 =>
              cases b with
              | col l2 p2c c2 =>
                simp only [jsIsSelfJoinKeyEq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at heqCond
                obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := heqCond
                · simp [evalExpr, jsLookupCol_append_self]
                · simp [evalExpr, jsLookupCol_append_self, cmpCell_eq_comm]
              | _ => simp [jsIsSelfJoinKeyEq] at heqCond
            | _ => simp [jsIsSelfJoinKeyEq] at heqCond
          | _ => simp [jsIsSelfJoinKeyEq] at heqCond
        -- Evaluate RHS (original query)
        have hrhs_nodup : (evalSelect db S (.mk true [(.col S.length 0 k, outName)]
            [.item (.table tbl1), .item (.table tbl1)] [eqCond, p1, p2] none [] 0 none)).Nodup := by
          simp only [evalSelect, orderRows_nil, window, List.drop_zero, ↓reduceIte]
          exact uniqueBy_id_nodup _
        have hrhs_mem : ∀ row : OutRow α,
            row ∈ evalSelect db S (.mk true [(.col S.length 0 k, outName)]
              [.item (.table tbl1), .item (.table tbl1)] [eqCond, p1, p2] none [] 0 none) ↔
            ∃ x : α, row = [(outName, some x)] ∧
              (∃ r₁ ∈ rows, r₁ k = some x ∧ P1 r₁ = true) ∧
              (∃ r₂ ∈ rows, r₂ k = some x ∧ P2 r₂ = true) := by
          intro row
          simp only [evalSelect, orderRows_nil, window, List.drop_zero, ↓reduceIte,
            mem_uniqueBy_id, List.mem_map, List.mem_filter]
          have hfroms2 : evalFroms db S [.item (.table tbl1), .item (.table tbl1)] [[]] =
              rows.flatMap fun r₁ => rows.map fun r₂ => [r₁, r₂] := by
            simp [evalFroms, evalItem, List.flatMap_map, rows]
          rw [hfroms2]
          constructor
          · rintro ⟨⟨lv, grp'⟩, ⟨lv', ⟨hmem, hfilt⟩, hpair⟩, rfl⟩
            simp only [Prod.mk.injEq] at hpair
            obtain ⟨rfl, rfl⟩ := hpair
            obtain ⟨r₁, hr₁, hmem₂⟩ := List.mem_flatMap.mp hmem
            obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.mp hmem₂
            simp only [holdsAll, Bool.and_true, Bool.and_eq_true, heqCond_eq, hp1_eq, hp2_eq] at hfilt
            obtain ⟨heq, h1, h2⟩ := hfilt
            obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp heq
            refine ⟨x, ?_, ⟨r₁, hr₁, hx1, h1⟩, ⟨r₂, hr₂, hx2, h2⟩⟩
            simp [evalItems, evalExpr, jsLookupCol_append_self, hx1]
          · rintro ⟨x, rfl, ⟨r₁, hr₁, hx1, h1⟩, ⟨r₂, hr₂, hx2, h2⟩⟩
            refine ⟨([r₁, r₂], [[r₁, r₂]]), ⟨[r₁, r₂], ⟨?_, ?_⟩, rfl⟩, ?_⟩
            · exact List.mem_flatMap.mpr ⟨r₁, hr₁, List.mem_map.mpr ⟨r₂, hr₂, rfl⟩⟩
            · simp only [holdsAll, Bool.and_true, Bool.and_eq_true, heqCond_eq, hp1_eq, hp2_eq]
              exact ⟨(isTrue_cmpCell_eq_iff _ _).mpr ⟨x, hx1, hx2⟩, h1, h2⟩
            · simp [evalItems, evalExpr, jsLookupCol_append_self, hx1]
        -- Evaluate LHS (rewritten aggregate query)
        let inner : Select :=
          .mk false
            [ (.col S.length 0 k, "__k")
            , (.agg .count (.caseWhen [(p1, .lit (.int 1))] (.lit .null)), "__c1")
            , (.agg .count (.caseWhen [(p2', .lit (.int 1))] (.lit .null)), "__c2") ]
            [.item (.table tbl1)]
            [.isNotNull (.col S.length 0 k)]
            (some [.col S.length 0 k])
            [] 0 none
        let rowsNN := rows.filter fun r => (r k).isSome
        let gs := groupBy (fun r => [r k]) rowsNN
        let mkInnerRow : List (Row α) → OutRow α := fun g =>
          [ ("__k", (g.headD nullRow) k)
          , ("__c1", some (Scalar.ofNat (g.filter P1).length))
          , ("__c2", some (Scalar.ofNat (g.filter P2).length)) ]
        have hinner_eval : evalSelect db S inner = gs.map mkInnerRow := by
          simp only [inner, evalSelect, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte]
          have hfroms1 : evalFroms db S [.item (.table tbl1)] [[]] = rows.map fun r => [r] := by
            simp [evalFroms, evalItem, rows]
          rw [hfroms1, List.filter_map]
          simp only [Function.comp_def]
          have hfiltNN : (rows.filter (fun r => holdsAll db (S ++ [[r]]) [.isNotNull (.col S.length 0 k)])) = rowsNN := by
            apply List.filter_congr; intro r _
            simp [holdsAll, evalExpr, jsLookupCol_append_self, isTrue_ofBool]
          rw [hfiltNN]
          have hgb : groupBy (fun lv => evalKeys db (S ++ [lv]) [.col S.length 0 k]) (rowsNN.map fun r => [r]) =
              gs.map (List.map fun r => [r]) := by
            rw [groupBy_map]
            congr 1
            apply groupBy_congr_fun; intro r _
            simp [evalKeys, evalExpr, jsLookupCol_append_self]
          rw [hgb]
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro g hg
          have hgne := groupBy_nonempty (fun r => [r k]) rowsNN g hg
          have hdl : ∀ x : Level α, (S ++ [x]).dropLast = S := by
            intro x; induction S with | nil => rfl | cons s ss ih => simp [List.dropLast, ih]
          cases g with
          | nil => exact absurd rfl hgne
          | cons hd tl =>
            simp only [List.map_cons, List.headD_cons, evalItems, evalExpr, evalArms,
              jsLookupCol_append_self, List.getElem?_cons_zero, hdl, mkInnerRow]
            congr 1; congr 1
            · simp only [aggCells, List.map_map, Function.comp_def, caseCell, P1,
                Scalar.ofLit_one, Scalar.ofLit_null]
              congr 1; congr 1; congr 1
              exact jsFilterMap_caseCount P1 (Scalar.ofNat 1) (hd :: tl)
            · congr 1
              simp only [aggCells, List.map_map, Function.comp_def, caseCell, P2,
                Scalar.ofLit_one, Scalar.ofLit_null]
              congr 1; congr 1; congr 1
              exact jsFilterMap_caseCount P2 (Scalar.ofNat 1) (hd :: tl)
        have hlhs_eval : evalSelect db S (.mk false [(.col S.length 0 "__k", outName)] [.item (.derived inner)]
              [.cmp .gt (.col S.length 0 "__c1") (.lit (.int 0)),
               .cmp .gt (.col S.length 0 "__c2") (.lit (.int 0))] none [] 0 none) =
            (gs.filter fun g => decide ((g.filter P1).length > 0) && decide ((g.filter P2).length > 0)).map
              fun g => [(outName, (g.headD nullRow) k)] := by
          simp only [evalSelect, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte]
          have hfromsD : evalFroms db S [.item (.derived inner)] [[]] =
              gs.map fun g => [lookupCell (mkInnerRow g)] := by
            simp [evalFroms, evalItem, hinner_eval, List.map_map, Function.comp_def]
          rw [hfromsD, List.filter_map]
          simp only [List.map_map, Function.comp_def]
          have hfiltG : (gs.filter fun g => holdsAll db (S ++ [[lookupCell (mkInnerRow g)]])
              [.cmp .gt (.col S.length 0 "__c1") (.lit (.int 0)),
               .cmp .gt (.col S.length 0 "__c2") (.lit (.int 0))]) =
              gs.filter fun g => decide ((g.filter P1).length > 0) && decide ((g.filter P2).length > 0) := by
            apply List.filter_congr; intro g _
            simp only [holdsAll, Bool.and_true, evalExpr, jsLookupCol_append_self, List.getElem?_cons_zero,
              mkInnerRow, lookupCell, List.find?_cons]
            have h1 : ("__k" == "__c1") = false := by decide
            have h2 : ("__c1" == "__c1") = true := by decide
            have h3 : ("__k" == "__c2") = false := by decide
            have h4 : ("__c1" == "__c2") = false := by decide
            have h5 : ("__c2" == "__c2") = true := by decide
            simp only [h1, h2, h3, h4, h5, hl.ofNat_gt_zero]
          rw [hfiltG]
          apply List.map_congr_left; intro g _
          simp only [evalItems, evalExpr, jsLookupCol_append_self, List.getElem?_cons_zero,
            mkInnerRow, lookupCell, List.find?_cons]
          have hk : ("__k" == "__k") = true := by decide
          simp [hk]
        -- Prove LHS is Nodup
        have hlhs_nodup : (evalSelect db S (.mk false [(.col S.length 0 "__k", outName)] [.item (.derived inner)]
              [.cmp .gt (.col S.length 0 "__c1") (.lit (.int 0)),
               .cmp .gt (.col S.length 0 "__c2") (.lit (.int 0))] none [] 0 none)).Nodup := by
          rw [hlhs_eval]
          have hndAll : (gs.map fun g => [(g.headD nullRow) k]).Nodup :=
            jsGroupBy_keys_nodup (fun r => [r k]) nullRow rowsNN
          have hpwAll : gs.Pairwise fun g₁ g₂ => (g₁.headD nullRow) k ≠ (g₂.headD nullRow) k := by
            rw [List.Nodup, List.pairwise_map] at hndAll
            exact hndAll.imp fun h heq => h (by rw [heq])
          have hpwFilt := jsPairwise_filter
            (fun g => decide ((g.filter P1).length > 0) && decide ((g.filter P2).length > 0)) hpwAll
          rw [List.Nodup, List.pairwise_map]
          exact hpwFilt.imp fun h heq => h (by
            simp only [List.cons.injEq, Prod.mk.injEq] at heq
            exact heq.1.2)
        -- Prove LHS membership matches RHS membership
        have hlhs_mem : ∀ row : OutRow α,
            row ∈ evalSelect db S (.mk false [(.col S.length 0 "__k", outName)] [.item (.derived inner)]
              [.cmp .gt (.col S.length 0 "__c1") (.lit (.int 0)),
               .cmp .gt (.col S.length 0 "__c2") (.lit (.int 0))] none [] 0 none) ↔
            ∃ x : α, row = [(outName, some x)] ∧
              (∃ r₁ ∈ rows, r₁ k = some x ∧ P1 r₁ = true) ∧
              (∃ r₂ ∈ rows, r₂ k = some x ∧ P2 r₂ = true) := by
          intro row
          rw [hlhs_eval]
          simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨g, ⟨hg, hc1, hc2⟩, rfl⟩
            obtain ⟨hgne, hgmem⟩ := jsGroupBy_group_mem (fun r => [r k]) nullRow rowsNN g hg
            have hhdNN : g.headD nullRow ∈ rowsNN := by
              cases g with
              | nil => exact absurd rfl hgne
              | cons hd tl => exact ((hgmem hd).mp (by simp)).1
            have hhdSome : ((g.headD nullRow) k).isSome = true := (List.mem_filter.mp hhdNN).2
            cases hxk : (g.headD nullRow) k with
            | none => rw [hxk] at hhdSome; simp at hhdSome
            | some x =>
              have hne1 : g.filter P1 ≠ [] := fun h => by rw [h] at hc1; simp at hc1
              have hne2 : g.filter P2 ≠ [] := fun h => by rw [h] at hc2; simp at hc2
              obtain ⟨r₁, hr₁⟩ := List.exists_mem_of_ne_nil _ hne1
              obtain ⟨r₂, hr₂⟩ := List.exists_mem_of_ne_nil _ hne2
              have hr₁' := List.mem_filter.mp hr₁
              have hr₂' := List.mem_filter.mp hr₂
              have hr₁g := (hgmem r₁).mp hr₁'.1
              have hr₂g := (hgmem r₂).mp hr₂'.1
              simp only [List.cons.injEq, and_true] at hr₁g hr₂g
              refine ⟨x, rfl,
                ⟨r₁, (List.mem_filter.mp hr₁g.1).1, hr₁g.2.trans hxk, hr₁'.2⟩,
                ⟨r₂, (List.mem_filter.mp hr₂g.1).1, hr₂g.2.trans hxk, hr₂'.2⟩⟩
          · rintro ⟨x, rfl, ⟨r₁, hr₁, hx1, h1⟩, ⟨r₂, hr₂, hx2, h2⟩⟩
            have hr₁NN : r₁ ∈ rowsNN := List.mem_filter.mpr ⟨hr₁, by simp [hx1]⟩
            have hr₂NN : r₂ ∈ rowsNN := List.mem_filter.mpr ⟨hr₂, by simp [hx2]⟩
            obtain ⟨g, hg, hkg⟩ := jsGroupBy_exists_group (fun r => [r k]) nullRow rowsNN r₁ hr₁NN
            obtain ⟨_, hgmem⟩ := jsGroupBy_group_mem (fun r => [r k]) nullRow rowsNN g hg
            simp only [List.cons.injEq, and_true] at hkg
            have hhd_eq : (g.headD nullRow) k = some x := hkg.trans hx1
            have hr₁InG : r₁ ∈ g := (hgmem r₁).mpr ⟨hr₁NN, by simp [hx1, hhd_eq]⟩
            have hr₂InG : r₂ ∈ g := (hgmem r₂).mpr ⟨hr₂NN, by simp [hx2, hhd_eq]⟩
            have hc1 : (g.filter P1).length > 0 :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hr₁InG, h1⟩)
            have hc2 : (g.filter P2).length > 0 :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨hr₂InG, h2⟩)
            exact ⟨g, ⟨hg, hc1, hc2⟩, by simp [hhd_eq]⟩
        exact jsPerm_of_nodup_mem_iff hlhs_nodup hrhs_nodup fun row =>
          (hlhs_mem row).trans (hrhs_mem row).symm

private theorem jsSelfJoinSelect_perm (hl : CountPosLaws α) (db : Tables α) (S : Stack α) :
    ∀ q : Select, List.Perm (evalSelect db S (jsSelfJoinSelect S.length q)) (evalSelect db S q)
  | .unionAll names a b => by
    simp only [jsSelfJoinSelect, evalSelect]
    exact List.Perm.append
      ((jsSelfJoinSelect_perm hl db S a).map _)
      ((jsSelfJoinSelect_perm hl db S b).map _)
  | .mk d items froms filter grp ord off lim => by
    unfold jsSelfJoinSelect
    split
    · rename_i l0 p0 k outName tbl1 tbl2 eqCond p1 p2 heq
      split
      · rename_i hcond
        rw [heq]
        exact jsSelfJoin_matched_perm hl db S l0 p0 k outName tbl1 tbl2 eqCond p1 p2 hcond
      · rw [heq]
    · rename_i heq; cases heq
    · exact List.Perm.refl _

theorem selfJoinToAggregate_perm (hl : CountPosLaws α) (db : Tables α) (q : Query) :
    List.Perm (evalQuery db (selfJoinToAggregate q)) (evalQuery db q) :=
  jsSelfJoinSelect_perm hl db [] q

end SelfJoinSound

end CypherLean.Sql

