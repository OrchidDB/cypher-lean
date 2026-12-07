import CypherLean.Materialize.FlinkDag

/-!
# Streaming Query Optimizations for Flink SQL

This module implements three Flink SQL streaming optimizations with formal
correctness proofs (zero `sorry`):

1. **`stream.changelog-normalize-pushdown` (`pushFilterBelowDedup`)**:
   Pushes a row-level `FlinkPlan.filter` below `FlinkPlan.dedup` whenever the
   predicate references only the deduplication partition-key columns (`predOnlyCols`).
   Proved sound (`pushFilterBelowDedup_sound`): `evalFlinkAt` produces the exact
   same output rows at every watermark (finite or quiescent).

2. **`stream.window-tvf-fusion` (`fuseWindowTvfs`)**:
   Fuses two `FlinkPlan.tumbleAgg` or `FlinkPlan.windowAgg` plans over identical
   `(input, timeCol, windowSpec, groupKeys)` with disjoint aggregate output names
   into a single windowed scan computing `aggs₁ ++ aggs₂`.
   Proved sound (`fuseWindowTvfs_sound`, `fuseTumbleAgg_sound`, `fuseWindowAgg_sound`):
   projecting `windowBaseCols groupKeys ++ aggs₁.map Prod.snd` (resp. `aggs₂`) from
   the fused plan yields the exact same rows as evaluating the first (resp. second)
   plan independently.

3. **`stream.early-late-fire` (`EmitConfig`, `renderFlinkEmitOptions`, `renderFlinkEmitBlock`)**:
   Configures and renders Flink SQL `SET` statements for early-fire, late-fire,
   and allowed-lateness window emission strategies.
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-! ## 1. `stream.changelog-normalize-pushdown`: `pushFilterBelowDedup` -/

mutual
/-- Check that `e` is a pure scalar expression whose only column references are
`.col 0 0 c` with `c ∈ cols` (no subqueries, no aggregates, no other levels/positions). -/
def predOnlyCols (cols : List String) : Sql.Expr → Bool
  | .col 0 0 c => cols.contains c
  | .col _ _ _ => false
  | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    predOnlyCols cols a && predOnlyCols cols b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a =>
    predOnlyCols cols a
  | .caseWhen arms d =>
    predOnlyColsArms cols arms && predOnlyCols cols d
  | .fn _ xs | .array xs =>
    predOnlyColsList cols xs
  | .countStar | .agg _ _ | .exists _ | .sub _ => false

def predOnlyColsList (cols : List String) : List Sql.Expr → Bool
  | [] => true
  | e :: es => predOnlyCols cols e && predOnlyColsList cols es

def predOnlyColsArms (cols : List String) : List (Sql.Expr × Sql.Expr) → Bool
  | [] => true
  | (c, v) :: rest => predOnlyCols cols c && predOnlyCols cols v && predOnlyColsArms cols rest
end

/-- Push partition-key-only filters below `FlinkPlan.dedup` (bottom-up).
In `temporalJoinView`, the build side is only transformed inside an existing
keep-last `dedup` so that the temporal-join versioned-view dispatch is preserved. -/
def pushFilterBelowDedup : FlinkPlan → FlinkPlan
  | .scan t => .scan t
  | .filter pred input =>
    match pushFilterBelowDedup input with
    | .dedup inner pk timeCol keepLast =>
      if predOnlyCols pk pred then
        .dedup (.filter pred inner) pk timeCol keepLast
      else
        .filter pred (.dedup inner pk timeCol keepLast)
    | other => .filter pred other
  | .project items input => .project items (pushFilterBelowDedup input)
  | .dedup input pk timeCol keepLast =>
    .dedup (pushFilterBelowDedup input) pk timeCol keepLast
  | .temporalJoin isLeft probe buildTable probeTimeCol probeKeys buildKeys extraOn probeOut buildOut =>
    .temporalJoin isLeft (pushFilterBelowDedup probe) buildTable probeTimeCol
      probeKeys buildKeys extraOn probeOut buildOut
  | .temporalJoinView isLeft probe build probeTimeCol probeKeys buildKeys extraOn probeOut buildOut =>
    let build' := match build with
      | .dedup rawInput pk btc true => .dedup (pushFilterBelowDedup rawInput) pk btc true
      | other => other
    .temporalJoinView isLeft (pushFilterBelowDedup probe) build'
      probeTimeCol probeKeys buildKeys extraOn probeOut buildOut
  | .intervalJoin isLeft left right lt rt lo hi lk rk ex lOut rOut =>
    .intervalJoin isLeft (pushFilterBelowDedup left) (pushFilterBelowDedup right)
      lt rt lo hi lk rk ex lOut rOut
  | .streamJoin isLeft left right onPreds lOut rOut =>
    .streamJoin isLeft (pushFilterBelowDedup left) (pushFilterBelowDedup right)
      onPreds lOut rOut
  | .tumbleAgg input timeCol sz gk aggs =>
    .tumbleAgg (pushFilterBelowDedup input) timeCol sz gk aggs
  | .windowAgg input timeCol spec gk aggs =>
    .windowAgg (pushFilterBelowDedup input) timeCol spec gk aggs
  | .upsertAgg input gk aggs =>
    .upsertAgg (pushFilterBelowDedup input) gk aggs
  | .topN input pk ob lim =>
    .topN (pushFilterBelowDedup input) pk ob lim

/-! ### Soundness of `pushFilterBelowDedup` -/

private theorem eq_on_mem_of_map_eq {α : Type} {cols : List String} {r₁ r₂ : Row α}
    (h : cols.map r₁ = cols.map r₂) :
    ∀ c ∈ cols, r₁ c = r₂ c := by
  induction cols with
  | nil => intro c hc; cases hc
  | cons x xs ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hxs
    · exact h.1
    · exact ih h.2 c hxs

mutual
private theorem evalExpr_predOnlyCols {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (cols : List String) (r₁ r₂ : Row α)
    (heq : ∀ c ∈ cols, r₁ c = r₂ c) :
    ∀ e : Sql.Expr, predOnlyCols cols e = true →
      Sql.evalExpr db [[r₁]] [] e = Sql.evalExpr db [[r₂]] [] e
  | .col 0 0 c, h => by
    simp only [predOnlyCols, List.contains_eq_mem, decide_eq_true_eq] at h
    simp only [Sql.evalExpr, Sql.lookupCol, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.getElem?_cons_zero, Option.bind_some]
    exact heq c h
  | .col 0 (p + 1) _, h => by simp [predOnlyCols] at h
  | .col (l + 1) _ _, h => by simp [predOnlyCols] at h
  | .lit _, _ => rfl
  | .cmp op a b, h => by
    simp only [predOnlyCols, Bool.and_eq_true] at h
    simp only [Sql.evalExpr,
      evalExpr_predOnlyCols db cols r₁ r₂ heq a h.1,
      evalExpr_predOnlyCols db cols r₁ r₂ heq b h.2]
  | .arith op a b, h => by
    simp only [predOnlyCols, Bool.and_eq_true] at h
    simp only [Sql.evalExpr,
      evalExpr_predOnlyCols db cols r₁ r₂ heq a h.1,
      evalExpr_predOnlyCols db cols r₁ r₂ heq b h.2]
  | .and a b, h => by
    simp only [predOnlyCols, Bool.and_eq_true] at h
    simp only [Sql.evalExpr,
      evalExpr_predOnlyCols db cols r₁ r₂ heq a h.1,
      evalExpr_predOnlyCols db cols r₁ r₂ heq b h.2]
  | .or a b, h => by
    simp only [predOnlyCols, Bool.and_eq_true] at h
    simp only [Sql.evalExpr,
      evalExpr_predOnlyCols db cols r₁ r₂ heq a h.1,
      evalExpr_predOnlyCols db cols r₁ r₂ heq b h.2]
  | .strPred op a b, h => by
    simp only [predOnlyCols, Bool.and_eq_true] at h
    simp only [Sql.evalExpr,
      evalExpr_predOnlyCols db cols r₁ r₂ heq a h.1,
      evalExpr_predOnlyCols db cols r₁ r₂ heq b h.2]
  | .not a, h => by
    simp only [predOnlyCols] at h
    simp only [Sql.evalExpr, evalExpr_predOnlyCols db cols r₁ r₂ heq a h]
  | .isNull a, h => by
    simp only [predOnlyCols] at h
    simp only [Sql.evalExpr, evalExpr_predOnlyCols db cols r₁ r₂ heq a h]
  | .isNotNull a, h => by
    simp only [predOnlyCols] at h
    simp only [Sql.evalExpr, evalExpr_predOnlyCols db cols r₁ r₂ heq a h]
  | .size a, h => by
    simp only [predOnlyCols] at h
    simp only [Sql.evalExpr, evalExpr_predOnlyCols db cols r₁ r₂ heq a h]
  | .abs a, h => by
    simp only [predOnlyCols] at h
    simp only [Sql.evalExpr, evalExpr_predOnlyCols db cols r₁ r₂ heq a h]
  | .caseWhen arms d, h => by
    simp only [predOnlyCols, Bool.and_eq_true] at h
    simp only [Sql.evalExpr,
      evalArms_predOnlyCols db cols r₁ r₂ heq arms h.1,
      evalExpr_predOnlyCols db cols r₁ r₂ heq d h.2]
  | .fn name xs, h => by
    simp only [predOnlyCols] at h
    simp only [Sql.evalExpr, evalValues_predOnlyCols db cols r₁ r₂ heq xs h]
  | .array xs, h => by
    simp only [predOnlyCols] at h
    simp only [Sql.evalExpr, evalValues_predOnlyCols db cols r₁ r₂ heq xs h]
  | .countStar, h => by simp [predOnlyCols] at h
  | .agg _ _, h => by simp [predOnlyCols] at h
  | .exists _, h => by simp [predOnlyCols] at h
  | .sub _, h => by simp [predOnlyCols] at h

private theorem evalValues_predOnlyCols {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (cols : List String) (r₁ r₂ : Row α)
    (heq : ∀ c ∈ cols, r₁ c = r₂ c) :
    ∀ xs : List Sql.Expr, predOnlyColsList cols xs = true →
      Sql.evalValues db [[r₁]] [] xs = Sql.evalValues db [[r₂]] [] xs
  | [], _ => rfl
  | e :: es, h => by
    simp only [predOnlyColsList, Bool.and_eq_true] at h
    simp only [Sql.evalValues,
      evalExpr_predOnlyCols db cols r₁ r₂ heq e h.1,
      evalValues_predOnlyCols db cols r₁ r₂ heq es h.2]

private theorem evalArms_predOnlyCols {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (cols : List String) (r₁ r₂ : Row α)
    (heq : ∀ c ∈ cols, r₁ c = r₂ c) :
    ∀ arms : List (Sql.Expr × Sql.Expr), predOnlyColsArms cols arms = true →
      Sql.evalArms db [[r₁]] [] arms = Sql.evalArms db [[r₂]] [] arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [predOnlyColsArms, Bool.and_eq_true] at h
    simp only [Sql.evalArms,
      evalExpr_predOnlyCols db cols r₁ r₂ heq c h.1.1,
      evalExpr_predOnlyCols db cols r₁ r₂ heq v h.1.2,
      evalArms_predOnlyCols db cols r₁ r₂ heq rest h.2]
end

private def headPred {β : Type} (p : β → Bool) : List β → Bool
  | [] => false
  | x :: _ => p x

/-- Filtering a list by a key-invariant predicate commutes with `groupBy`. -/
private theorem groupBy_filter_key_inv {β κ : Type} [DecidableEq κ]
    (key : β → κ) (p : β → Bool) (hinv : ∀ x y, key x = key y → p x = p y) (xs : List β) :
    groupBy key (xs.filter p) = (groupBy key xs).filter (headPred p) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      groupBy key (xs.filter p) = (groupBy key xs).filter (headPred p) := by
    intro n
    induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        have hlt : (rest.filter (fun y => !decide (key y = key x))).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
        cases hpx : p x with
        | true =>
          simp only [List.filter_cons, hpx, ↓reduceIte, groupBy, headPred]
          have hsame : (rest.filter p).filter (fun y => decide (key y = key x)) =
              rest.filter (fun y => decide (key y = key x)) := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro y _
            cases hky : decide (key y = key x)
            · simp
            · have heq : key y = key x := of_decide_eq_true hky
              simp [hinv y x heq, hpx]
          have hdiff : (rest.filter p).filter (fun y => !decide (key y = key x)) =
              (rest.filter (fun y => !decide (key y = key x))).filter p := by
            rw [List.filter_filter, List.filter_filter]
            apply List.filter_congr
            intro y _; exact Bool.and_comm _ _
          rw [hsame, hdiff, ih _ hlt]
        | false =>
          simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, groupBy, headPred]
          rw [← ih _ hlt]
          congr 1
          rw [List.filter_filter]
          apply List.filter_congr
          intro y _
          cases hpy : p y
          · simp
          · have hne : key y ≠ key x := by
              intro heq
              have := hinv y x heq
              rw [hpy, hpx] at this
              cases this
            simp [hne]
  exact aux xs.length xs (Nat.le_refl _)

/-- Every group produced by `groupBy key xs` is homogeneous: every member shares the
head's key. -/
private theorem groupBy_all_same_key {β κ : Type} [DecidableEq κ]
    (key : β → κ) (xs : List β) :
    ∀ g ∈ groupBy key xs, ∀ x rest, g = x :: rest → ∀ y ∈ g, key y = key x := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      ∀ g ∈ groupBy key xs, ∀ x rest, g = x :: rest → ∀ y ∈ g, key y = key x := by
    intro n
    induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl g hg x rest hgx y hy
      cases xs with
      | nil => simp [groupBy] at hg
      | cons hd tl =>
        simp only [groupBy, List.mem_cons] at hg
        rcases hg with rfl | htl
        · cases hgx
          rcases List.mem_cons.mp hy with rfl | hyf
          · rfl
          · rw [List.mem_filter] at hyf
            exact of_decide_eq_true hyf.2
        · have hlt : (tl.filter (fun z => !decide (key z = key hd))).length ≤ m :=
            Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
          exact ih _ hlt g htl x rest hgx y hy
  exact aux xs.length xs (Nat.le_refl _)

/-- The deduplication `foldl` always returns an element of the group it folds over. -/
private theorem dedup_foldl_mem {α : Type}
    (tsOf : Option α → Option Int) (timeCol : String) (keepLast : Bool)
    (ys : List (Row α)) :
    ∀ (xs : List (Row α)) (init : Option (Int × Row α)),
      (∀ t r, init = some (t, r) → r ∈ ys) →
      (∀ r ∈ xs, r ∈ ys) →
      ∀ t r,
        xs.foldl (fun best r =>
          match best, tsOf (r timeCol) with
          | none, some rt => some (rt, r)
          | some (bestT, _), some rt =>
            if keepLast then (if bestT ≤ rt then some (rt, r) else best)
            else (if rt < bestT then some (rt, r) else best)
          | none, none => some (0, r)
          | some _, none => best) init = some (t, r) →
        r ∈ ys
  | [], init, hInit, _, t, r, h => hInit t r h
  | x :: xs, init, hInit, hSub, t, r, h => by
    simp only [List.foldl_cons] at h
    apply dedup_foldl_mem tsOf timeCol keepLast ys xs _ _ (fun z hz => hSub z (List.mem_cons_of_mem _ hz)) t r h
    intro t' r' hstep
    cases hinit : init with
    | none =>
      cases hts : tsOf (x timeCol) with
      | none =>
        simp only [hinit, hts, Option.some.injEq, Prod.mk.injEq] at hstep
        rw [← hstep.2]
        exact hSub x (List.mem_cons_self ..)
      | some rt =>
        simp only [hinit, hts, Option.some.injEq, Prod.mk.injEq] at hstep
        rw [← hstep.2]
        exact hSub x (List.mem_cons_self ..)
    | some p =>
      rcases p with ⟨bestT, bestR⟩
      cases hts : tsOf (x timeCol) with
      | none =>
        simp only [hinit, hts, Option.some.injEq, Prod.mk.injEq] at hstep
        rw [← hstep.2]
        exact hInit bestT bestR hinit
      | some rt =>
        simp only [hinit, hts] at hstep
        cases keepLast
        · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
          split at hstep
          · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rw [← hstep.2]
            exact hSub x (List.mem_cons_self ..)
          · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rw [← hstep.2]
            exact hInit bestT bestR hinit
        · simp only [↓reduceIte] at hstep
          split at hstep
          · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rw [← hstep.2]
            exact hSub x (List.mem_cons_self ..)
          · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
            rw [← hstep.2]
            exact hInit bestT bestR hinit

/-- Core rewrite soundness: pushing a `pk`-only filter below `FlinkPlan.dedup` preserves
exact `evalFlinkAt` semantics. -/
theorem evalFlinkAt_filter_dedup {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (wm : Option Int)
    (inner : FlinkPlan) (pred : Sql.Expr) (pk : List String) (timeCol : String)
    (keepLast : Bool) (hOnly : predOnlyCols pk pred = true) :
    evalFlinkAt m db tsOf wm (.dedup (.filter pred inner) pk timeCol keepLast) =
    evalFlinkAt m db tsOf wm (.filter pred (.dedup inner pk timeCol keepLast)) := by
  let rows := evalFlinkAt m db tsOf wm inner
  let key : Row α → List (Option α) := fun r => pk.map r
  let P : Row α → Bool := fun r => isTrue (Sql.evalExpr db [[r]] [] pred)
  let pick : List (Row α) → Option (Row α) := fun grp =>
    (grp.foldl (fun best r =>
      match best, tsOf (r timeCol) with
      | none, some rt => some (rt, r)
      | some (bestT, _), some rt =>
        if keepLast then (if bestT ≤ rt then some (rt, r) else best)
        else (if rt < bestT then some (rt, r) else best)
      | none, none => some (0, r)
      | some _, none => best) none).map (·.2)
  have hInv : ∀ r₁ r₂ : Row α, key r₁ = key r₂ → P r₁ = P r₂ := by
    intro r₁ r₂ hk
    have hmem := eq_on_mem_of_map_eq hk
    simp only [P, evalExpr_predOnlyCols db pk r₁ r₂ hmem pred hOnly]
  have hPickMem : ∀ grp r, pick grp = some r → r ∈ grp := by
    intro grp r hpick
    dsimp only [pick] at hpick
    cases hfold : grp.foldl (fun best r =>
      match best, tsOf (r timeCol) with
      | none, some rt => some (rt, r)
      | some (bestT, _), some rt =>
        if keepLast then (if bestT ≤ rt then some (rt, r) else best)
        else (if rt < bestT then some (rt, r) else best)
      | none, none => some (0, r)
      | some _, none => best) none with
    | none => simp [hfold] at hpick
    | some p =>
      rcases p with ⟨t, r'⟩
      simp only [hfold, Option.map_some', Option.some.injEq] at hpick
      subst hpick
      exact dedup_foldl_mem tsOf timeCol keepLast grp grp none (fun _ _ h => by cases h)
        (fun _ h => h) t r' hfold
  change (groupBy key (rows.filter P)).filterMap pick =
    ((groupBy key rows).filterMap pick).filter P
  rw [groupBy_filter_key_inv key P hInv rows]
  have hAllSame := groupBy_all_same_key key rows
  suffices ∀ gs : List (List (Row α)),
      (∀ g ∈ gs, ∀ x rest, g = x :: rest → ∀ y ∈ g, key y = key x) →
      (gs.filter (headPred P)).filterMap pick = (gs.filterMap pick).filter P by
    exact this (groupBy key rows) hAllSame
  intro gs hgs
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have ih' := ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    cases g with
    | nil =>
      simp [headPred, pick, ih']
    | cons x tl =>
      have hSame : ∀ y ∈ x :: tl, P y = P x := fun y hy =>
        hInv y x (hgs (x :: tl) (List.mem_cons_self ..) x tl rfl y hy)
      simp only [List.filter_cons, headPred, List.filterMap_cons]
      rcases Bool.eq_false_or_eq_true (P x) with hpx | hpx
      · simp only [hpx, ↓reduceIte, List.filterMap_cons]
        cases hpick : pick (x :: tl) with
        | none => exact ih'
        | some r =>
          have hpr : P r = true := by
            rw [hSame r (hPickMem (x :: tl) r hpick), hpx]
          simp [hpr, ih']
      · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
        cases hpick : pick (x :: tl) with
        | none => exact ih'
        | some r =>
          have hpr : P r = false := by
            rw [hSame r (hPickMem (x :: tl) r hpick), hpx]
          simp [hpr, ih']

private theorem evalFlinkAt_temporalJoinView_other {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (wm : Option Int)
    (isLeft : Bool) (p₁ p₂ build : FlinkPlan)
    (ptc : String) (pks : List Sql.Expr) (bks : List String)
    (ex : List Sql.Expr) (po bo : List (String × String))
    (hNotDedup : ∀ r pk btc, build ≠ .dedup r pk btc true)
    (hp : evalFlinkAt m db tsOf wm p₁ = evalFlinkAt m db tsOf wm p₂) :
    evalFlinkAt m db tsOf wm (.temporalJoinView isLeft p₁ build ptc pks bks ex po bo) =
    evalFlinkAt m db tsOf wm (.temporalJoinView isLeft p₂ build ptc pks bks ex po bo) := by
  rw [evalFlinkAt.eq_9, evalFlinkAt.eq_9, hp]
  · exact hNotDedup
  · exact hNotDedup

/-- **Soundness of `stream.changelog-normalize-pushdown`**:
`pushFilterBelowDedup` preserves exact `evalFlinkAt` semantics for every `FlinkPlan`
at every watermark `wm`. -/
theorem pushFilterBelowDedup_sound {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (wm : Option Int) :
    ∀ p : FlinkPlan,
      evalFlinkAt m db tsOf wm (pushFilterBelowDedup p) = evalFlinkAt m db tsOf wm p
  | .scan _ => rfl
  | .filter pred input => by
    have ih := pushFilterBelowDedup_sound m db tsOf wm input
    simp only [pushFilterBelowDedup]
    cases hpush : pushFilterBelowDedup input with
    | dedup inner pk timeCol keepLast =>
      cases honly : predOnlyCols pk pred with
      | false =>
        simp only [honly, Bool.false_eq_true, ↓reduceIte]
        rw [← hpush]
        simp only [evalFlinkAt, ih]
      | true =>
        simp only [honly, ↓reduceIte]
        rw [evalFlinkAt_filter_dedup m db tsOf wm inner pred pk timeCol keepLast honly, ← hpush]
        simp only [evalFlinkAt, ih]
    | scan _ | filter _ _ | project _ _ | temporalJoin _ _ _ _ _ _ _ _ _
    | temporalJoinView _ _ _ _ _ _ _ _ _ | intervalJoin _ _ _ _ _ _ _ _ _ _ _ _
    | streamJoin _ _ _ _ _ _ | tumbleAgg _ _ _ _ _ | windowAgg _ _ _ _ _
    | upsertAgg _ _ _ | topN _ _ _ _ =>
      dsimp only
      rw [← hpush]
      simp only [evalFlinkAt, ih]
  | .project items input => by
    have ih := pushFilterBelowDedup_sound m db tsOf wm input
    simp only [pushFilterBelowDedup, evalFlinkAt, ih]
  | .dedup input pk timeCol keepLast => by
    have ih := pushFilterBelowDedup_sound m db tsOf wm input
    simp only [pushFilterBelowDedup, evalFlinkAt, ih]
  | .temporalJoin isLeft probe buildTable probeTimeCol probeKeys buildKeys extraOn probeOut buildOut => by
    have ih := pushFilterBelowDedup_sound m db tsOf wm probe
    simp only [pushFilterBelowDedup, evalFlinkAt, ih]
  | .temporalJoinView isLeft probe build probeTimeCol probeKeys buildKeys extraOn probeOut buildOut => by
    have ihP := pushFilterBelowDedup_sound m db tsOf wm probe
    cases build with
    | dedup rawInput pk btc keepLast =>
      cases keepLast with
      | true =>
        have ihRaw := pushFilterBelowDedup_sound m db tsOf wm rawInput
        simp only [pushFilterBelowDedup, evalFlinkAt, ihP, ihRaw]
      | false =>
        simp only [pushFilterBelowDedup]
        exact evalFlinkAt_temporalJoinView_other m db tsOf wm isLeft _ _ _
          probeTimeCol probeKeys buildKeys extraOn probeOut buildOut
          (fun _ _ _ h => by cases h) ihP
    | scan _ | filter _ _ | project _ _ | temporalJoin _ _ _ _ _ _ _ _ _
    | temporalJoinView _ _ _ _ _ _ _ _ _ | intervalJoin _ _ _ _ _ _ _ _ _ _ _ _
    | streamJoin _ _ _ _ _ _ | tumbleAgg _ _ _ _ _ | windowAgg _ _ _ _ _
    | upsertAgg _ _ _ | topN _ _ _ _ =>
      simp only [pushFilterBelowDedup]
      exact evalFlinkAt_temporalJoinView_other m db tsOf wm isLeft _ _ _
        probeTimeCol probeKeys buildKeys extraOn probeOut buildOut
        (fun _ _ _ h => by cases h) ihP
  | .intervalJoin isLeft left right lt rt lo hi lk rk ex lOut rOut => by
    have ihL := pushFilterBelowDedup_sound m db tsOf wm left
    have ihR := pushFilterBelowDedup_sound m db tsOf wm right
    simp only [pushFilterBelowDedup, evalFlinkAt, ihL, ihR]
  | .streamJoin isLeft left right onPreds lOut rOut => by
    have ihL := pushFilterBelowDedup_sound m db tsOf wm left
    have ihR := pushFilterBelowDedup_sound m db tsOf wm right
    simp only [pushFilterBelowDedup, evalFlinkAt, ihL, ihR]
  | .tumbleAgg input timeCol sz gk aggs => by
    have ih := pushFilterBelowDedup_sound m db tsOf wm input
    simp only [pushFilterBelowDedup, evalFlinkAt, ih]
  | .windowAgg input timeCol spec gk aggs => by
    have ih := pushFilterBelowDedup_sound m db tsOf wm input
    simp only [pushFilterBelowDedup, evalFlinkAt, ih]
  | .upsertAgg input gk aggs => by
    have ih := pushFilterBelowDedup_sound m db tsOf wm input
    simp only [pushFilterBelowDedup, evalFlinkAt, ih]
  | .topN input pk ob lim => by
    have ih := pushFilterBelowDedup_sound m db tsOf wm input
    simp only [pushFilterBelowDedup, evalFlinkAt, ih]

/-! ## 2. `stream.window-tvf-fusion`: `fuseWindowTvfs` -/

/-- Decidable check that two lists of column names are disjoint. -/
def disjointNames (a b : List String) : Bool :=
  a.all fun x => !b.contains x

/-- Window metadata + group-key columns emitted by `FlinkPlan.tumbleAgg` and `FlinkPlan.windowAgg`. -/
def windowBaseCols (groupKeys : List (Sql.Expr × String)) : List String :=
  ["window_start", "window_end", "window_time"] ++ groupKeys.map Prod.snd

/-- Project a list of columns by name from a `FlinkPlan`. -/
def projectCols (cols : List String) (p : FlinkPlan) : FlinkPlan :=
  .project (cols.map fun c => (.col 0 0 c, c)) p

/-- Unified window kind for `tumbleAgg` and `windowAgg`. -/
inductive WindowTvfKind where
  | tumble (windowSizeMs : Nat)
  | window (spec : WindowSpec)
  deriving Repr, DecidableEq

/-- Construct either a `tumbleAgg` or `windowAgg` plan from a `WindowTvfKind`. -/
def mkWindowTvf (input : FlinkPlan) (timeCol : String) (kind : WindowTvfKind)
    (groupKeys : List (Sql.Expr × String)) (aggs : List (PartialAgg × String)) : FlinkPlan :=
  match kind with
  | .tumble sz => .tumbleAgg input timeCol sz groupKeys aggs
  | .window sp => .windowAgg input timeCol sp groupKeys aggs

/-- Fuse two `tumbleAgg` (or two `windowAgg`) plans sharing identical
`(input, timeCol, windowSpec, groupKeys)` with disjoint aggregate output column names
into a single windowed scan computing `aggs₁ ++ aggs₂`. -/
def fuseWindowTvfs (p₁ p₂ : FlinkPlan) : Option FlinkPlan :=
  match p₁, p₂ with
  | .tumbleAgg in₁ tc₁ sz₁ gk₁ ag₁, .tumbleAgg in₂ tc₂ sz₂ gk₂ ag₂ =>
    if flinkPlanBeq in₁ in₂ && tc₁ == tc₂ && sz₁ == sz₂ &&
       sqlNamedExprListBeq gk₁ gk₂ &&
       disjointNames (ag₁.map Prod.snd) (ag₂.map Prod.snd) then
      some (.tumbleAgg in₁ tc₁ sz₁ gk₁ (ag₁ ++ ag₂))
    else none
  | .windowAgg in₁ tc₁ sp₁ gk₁ ag₁, .windowAgg in₂ tc₂ sp₂ gk₂ ag₂ =>
    if flinkPlanBeq in₁ in₂ && tc₁ == tc₂ && sp₁ == sp₂ &&
       sqlNamedExprListBeq gk₁ gk₂ &&
       disjointNames (ag₁.map Prod.snd) (ag₂.map Prod.snd) then
      some (.windowAgg in₁ tc₁ sp₁ gk₁ (ag₁ ++ ag₂))
    else none
  | _, _ => none

/-! ### Soundness of `fuseWindowTvfs` -/

private theorem contains_append (a b : List String) (c : String) :
    (a ++ b).contains c = (a.contains c || b.contains c) := by
  simp [List.contains_eq_mem]

private theorem rowOfPairs_projectCols {α : Type} (cols : List String) (r : Row α) (c : String) :
    rowOfPairs (cols.map fun k => (k, r k)) c = if cols.contains c then r c else none := by
  induction cols with
  | nil => simp [rowOfPairs]
  | cons x xs ih =>
    by_cases hxc : x = c
    · subst hxc; simp [rowOfPairs]
    · have h1 : (x == c) = false := beq_eq_false_iff_ne.mpr hxc
      have h2 : (c == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hxc)
      simp only [List.map_cons, rowOfPairs, List.find?_cons, h1, List.contains_cons, h2,
        Bool.false_or]
      exact ih

private theorem rowOfPairs_append {α : Type}
    (l₁ l₂ : List (String × Option α)) (c : String) :
    rowOfPairs (l₁ ++ l₂) c =
      if (l₁.map Prod.fst).contains c then rowOfPairs l₁ c else rowOfPairs l₂ c := by
  induction l₁ with
  | nil => simp [rowOfPairs]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    by_cases hkc : k = c
    · subst hkc; simp [rowOfPairs]
    · have h1 : (k == c) = false := beq_eq_false_iff_ne.mpr hkc
      have h2 : (c == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hkc)
      simp only [List.cons_append, List.map_cons, List.contains_cons, h2, Bool.false_or,
        rowOfPairs, List.find?_cons, h1]
      exact ih

private theorem rowOfPairs_eq_none_of_not_contains {α : Type}
    (l : List (String × Option α)) (c : String)
    (h : (l.map Prod.fst).contains c = false) :
    rowOfPairs l c = none := by
  induction l with
  | nil => simp [rowOfPairs]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at h
    have h1 : (k == c) = false := by
      rw [beq_eq_false_iff_ne]
      intro hkc
      subst hkc
      simp at h
    simp only [rowOfPairs, List.find?_cons, h1]
    exact ih h.2

private theorem not_contains_of_disjointNames {a b : List String}
    (hdisj : disjointNames a b = true) {c : String} (hb : b.contains c = true) :
    a.contains c = false := by
  simp only [disjointNames, List.all_eq_true, Bool.not_eq_true'] at hdisj
  cases ha : a.contains c with
  | false => rfl
  | true =>
    have hmem : c ∈ a := List.contains_iff_mem.mp ha
    have hnot : b.contains c = false := hdisj c hmem
    rw [hb] at hnot
    cases hnot

private theorem projectCols_row_left {α : Type}
    (base agg₁ agg₂ : List (String × Option α)) :
    let cols₁ := base.map Prod.fst ++ agg₁.map Prod.fst
    rowOfPairs (cols₁.map fun k => (k, rowOfPairs (base ++ agg₁ ++ agg₂) k)) =
    rowOfPairs (base ++ agg₁) := by
  funext c
  simp only [rowOfPairs_projectCols, contains_append]
  rw [rowOfPairs_append (base ++ agg₁) agg₂ c]
  simp only [List.map_append, contains_append]
  cases h : ((base.map Prod.fst).contains c || (agg₁.map Prod.fst).contains c) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    symm
    apply rowOfPairs_eq_none_of_not_contains
    simpa [List.map_append, contains_append] using h

private theorem projectCols_row_right {α : Type}
    (base agg₁ agg₂ : List (String × Option α))
    (hdisj : disjointNames (agg₁.map Prod.fst) (agg₂.map Prod.fst) = true) :
    let cols₂ := base.map Prod.fst ++ agg₂.map Prod.fst
    rowOfPairs (cols₂.map fun k => (k, rowOfPairs (base ++ agg₁ ++ agg₂) k)) =
    rowOfPairs (base ++ agg₂) := by
  funext c
  simp only [rowOfPairs_projectCols, contains_append]
  cases hbase : (base.map Prod.fst).contains c with
  | true =>
    simp only [Bool.true_or, ↓reduceIte]
    rw [List.append_assoc, rowOfPairs_append base (agg₁ ++ agg₂) c,
        rowOfPairs_append base agg₂ c, hbase]
    simp
  | false =>
    simp only [Bool.false_or]
    cases hagg₂ : (agg₂.map Prod.fst).contains c with
    | true =>
      have hnot1 : (agg₁.map Prod.fst).contains c = false :=
        not_contains_of_disjointNames hdisj hagg₂
      simp only [↓reduceIte]
      rw [List.append_assoc, rowOfPairs_append base (agg₁ ++ agg₂) c,
          rowOfPairs_append agg₁ agg₂ c, rowOfPairs_append base agg₂ c,
          hbase, hnot1]
      simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      apply rowOfPairs_eq_none_of_not_contains
      simp only [List.map_append, contains_append, hbase, hagg₂, Bool.or_self]

private theorem evalFlinkAt_projectCols {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (wm : Option Int)
    (cols : List String) (p : FlinkPlan) :
    evalFlinkAt m db tsOf wm (projectCols cols p) =
      (evalFlinkAt m db tsOf wm p).map fun r => rowOfPairs (cols.map fun k => (k, r k)) := by
  simp only [projectCols, evalFlinkAt]
  apply List.map_congr_left
  intro r _
  rw [List.map_map]
  congr 1

private theorem map_filterMap_eq {β γ δ : Type} (xs : List β)
    (f : β → Option γ) (g : γ → δ) (h : β → Option δ)
    (heq : ∀ x ∈ xs, (f x).map g = h x) :
    (xs.filterMap f).map g = xs.filterMap h := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filterMap_cons]
    have hx := heq x (List.mem_cons_self ..)
    cases hfx : f x with
    | none =>
      rw [hfx] at hx
      simp only [Option.map_none'] at hx
      rw [← hx]
      exact ih (fun y hy => heq y (List.mem_cons_of_mem _ hy))
    | some y =>
      rw [hfx] at hx
      simp only [Option.map_some'] at hx
      rw [← hx, List.map_cons]
      congr 1
      exact ih (fun z hz => heq z (List.mem_cons_of_mem _ hz))

private theorem window_fusion_groups {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (wm : Option Int)
    (groupKeys : List (Sql.Expr × String))
    (aggs₁ aggs₂ : List (PartialAgg × String))
    (hdisj : disjointNames (aggs₁.map Prod.snd) (aggs₂.map Prod.snd) = true)
    (groups : List (List (Int × Int × List (Option α) × Row α)))
    (hLen : ∀ grp ∈ groups, ∀ ws we gVals r0 tl, grp = (ws, we, gVals, r0) :: tl →
      gVals.length = groupKeys.length) :
    let render (aggs : List (PartialAgg × String)) :
        List (Int × Int × List (Option α) × Row α) → Option (Row α) :=
      fun grp =>
        match grp with
        | [] => none
        | (ws, we, gVals, _) :: _ =>
          if windowClosed wm we then
            let gRows := grp.map (·.2.2.2)
            let keyPairs := (groupKeys.map (·.2)).zip gVals
            let aggPairs := aggs.map fun (a, name) => (name, evalPartialAgg db gRows a)
            some (rowOfPairs (
              [("window_start", Scalar.ofLit (.int ws)),
               ("window_end", Scalar.ofLit (.int we)),
               ("window_time", Scalar.ofLit (.int (we - 1)))] ++
              keyPairs ++ aggPairs))
          else none
    let baseCols := windowBaseCols groupKeys
    ((groups.filterMap (render (aggs₁ ++ aggs₂))).map fun r =>
        rowOfPairs ((baseCols ++ aggs₁.map Prod.snd).map fun k => (k, r k))) =
      groups.filterMap (render aggs₁) ∧
    ((groups.filterMap (render (aggs₁ ++ aggs₂))).map fun r =>
        rowOfPairs ((baseCols ++ aggs₂.map Prod.snd).map fun k => (k, r k))) =
      groups.filterMap (render aggs₂) := by
  intro render baseCols
  constructor
  · apply map_filterMap_eq
    intro grp hgrp
    cases grp with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨ws, we, gVals, r0⟩
      simp only [render]
      cases windowClosed wm we with
      | false => rfl
      | true =>
        simp only [↓reduceIte, Option.map_some', Option.some.injEq]
        have hgl : gVals.length = groupKeys.length := hLen _ hgrp ws we gVals r0 tl rfl
        let base : List (String × Option α) :=
          [("window_start", Scalar.ofLit (.int ws)),
           ("window_end", Scalar.ofLit (.int we)),
           ("window_time", Scalar.ofLit (.int (we - 1)))] ++
          (groupKeys.map (·.2)).zip gVals
        let gRows := ((ws, we, gVals, r0) :: tl).map (·.2.2.2)
        let agg₁ := aggs₁.map fun (a, name) => (name, evalPartialAgg db gRows a)
        let agg₂ := aggs₂.map fun (a, name) => (name, evalPartialAgg db gRows a)
        have hBaseMap : base.map Prod.fst = baseCols := by
          simp only [base, baseCols, windowBaseCols, List.map_append, List.map_cons, List.map_nil]
          congr 1
          rw [List.map_fst_zip]
          simp [hgl]
        have hAgg1Map : agg₁.map Prod.fst = aggs₁.map Prod.snd := by
          simp [agg₁, List.map_map, Function.comp_def]
        have hCols : baseCols ++ aggs₁.map Prod.snd = base.map Prod.fst ++ agg₁.map Prod.fst := by
          rw [hBaseMap, hAgg1Map]
        change rowOfPairs ((baseCols ++ aggs₁.map Prod.snd).map fun k =>
            (k, rowOfPairs (base ++ (aggs₁ ++ aggs₂).map fun (a, name) => (name, evalPartialAgg db gRows a)) k)) =
          rowOfPairs (base ++ agg₁)
        rw [hCols, show ((aggs₁ ++ aggs₂).map fun (a, name) => (name, evalPartialAgg db gRows a)) = agg₁ ++ agg₂
              from List.map_append, ← List.append_assoc base agg₁ agg₂]
        exact projectCols_row_left base agg₁ agg₂
  · apply map_filterMap_eq
    intro grp hgrp
    cases grp with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨ws, we, gVals, r0⟩
      simp only [render]
      cases windowClosed wm we with
      | false => rfl
      | true =>
        simp only [↓reduceIte, Option.map_some', Option.some.injEq]
        have hgl : gVals.length = groupKeys.length := hLen _ hgrp ws we gVals r0 tl rfl
        let base : List (String × Option α) :=
          [("window_start", Scalar.ofLit (.int ws)),
           ("window_end", Scalar.ofLit (.int we)),
           ("window_time", Scalar.ofLit (.int (we - 1)))] ++
          (groupKeys.map (·.2)).zip gVals
        let gRows := ((ws, we, gVals, r0) :: tl).map (·.2.2.2)
        let agg₁ := aggs₁.map fun (a, name) => (name, evalPartialAgg db gRows a)
        let agg₂ := aggs₂.map fun (a, name) => (name, evalPartialAgg db gRows a)
        have hBaseMap : base.map Prod.fst = baseCols := by
          simp only [base, baseCols, windowBaseCols, List.map_append, List.map_cons, List.map_nil]
          congr 1
          rw [List.map_fst_zip]
          simp [hgl]
        have hAgg1Map : agg₁.map Prod.fst = aggs₁.map Prod.snd := by
          simp [agg₁, List.map_map, Function.comp_def]
        have hAgg2Map : agg₂.map Prod.fst = aggs₂.map Prod.snd := by
          simp [agg₂, List.map_map, Function.comp_def]
        have hCols : baseCols ++ aggs₂.map Prod.snd = base.map Prod.fst ++ agg₂.map Prod.fst := by
          rw [hBaseMap, hAgg2Map]
        have hDisj' : disjointNames (agg₁.map Prod.fst) (agg₂.map Prod.fst) = true := by
          rw [hAgg1Map, hAgg2Map]; exact hdisj
        change rowOfPairs ((baseCols ++ aggs₂.map Prod.snd).map fun k =>
            (k, rowOfPairs (base ++ (aggs₁ ++ aggs₂).map fun (a, name) => (name, evalPartialAgg db gRows a)) k)) =
          rowOfPairs (base ++ agg₂)
        rw [hCols, show ((aggs₁ ++ aggs₂).map fun (a, name) => (name, evalPartialAgg db gRows a)) = agg₁ ++ agg₂
              from List.map_append, ← List.append_assoc base agg₁ agg₂]
        exact projectCols_row_right base agg₁ agg₂ hDisj'

/-- **Soundness of `tumbleAgg` fusion**: projecting either plan's columns from the fused
`tumbleAgg` yields the exact same rows as evaluating that plan independently. -/
theorem fuseTumbleAgg_sound {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (wm : Option Int)
    (input : FlinkPlan) (timeCol : String) (windowSizeMs : Nat)
    (groupKeys : List (Sql.Expr × String))
    (aggs₁ aggs₂ : List (PartialAgg × String))
    (hdisj : disjointNames (aggs₁.map Prod.snd) (aggs₂.map Prod.snd) = true) :
    let fused := FlinkPlan.tumbleAgg input timeCol windowSizeMs groupKeys (aggs₁ ++ aggs₂)
    let baseCols := windowBaseCols groupKeys
    evalFlinkAt m db tsOf wm (projectCols (baseCols ++ aggs₁.map Prod.snd) fused) =
      evalFlinkAt m db tsOf wm (.tumbleAgg input timeCol windowSizeMs groupKeys aggs₁) ∧
    evalFlinkAt m db tsOf wm (projectCols (baseCols ++ aggs₂.map Prod.snd) fused) =
      evalFlinkAt m db tsOf wm (.tumbleAgg input timeCol windowSizeMs groupKeys aggs₂) := by
  dsimp only
  rw [evalFlinkAt_projectCols, evalFlinkAt_projectCols]
  simp only [evalFlinkAt]
  apply window_fusion_groups db wm groupKeys aggs₁ aggs₂ hdisj
  intro grp hgrp ws we gVals r0 tl hEq
  have hmem := groupBy_mem_subset _ _ _ hgrp (ws, we, gVals, r0) (by simp [hEq])
  rw [List.mem_filterMap] at hmem
  obtain ⟨r, _, hrEq⟩ := hmem
  cases hts : tsOf (r timeCol) with
  | none => simp [hts] at hrEq
  | some t =>
    simp only [hts, Option.some.injEq, Prod.mk.injEq] at hrEq
    rw [← hrEq.2.2.1]
    simp

/-- **Soundness of `windowAgg` fusion**: projecting either plan's columns from the fused
`windowAgg` yields the exact same rows as evaluating that plan independently. -/
theorem fuseWindowAgg_sound {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (wm : Option Int)
    (input : FlinkPlan) (timeCol : String) (spec : WindowSpec)
    (groupKeys : List (Sql.Expr × String))
    (aggs₁ aggs₂ : List (PartialAgg × String))
    (hdisj : disjointNames (aggs₁.map Prod.snd) (aggs₂.map Prod.snd) = true) :
    let fused := FlinkPlan.windowAgg input timeCol spec groupKeys (aggs₁ ++ aggs₂)
    let baseCols := windowBaseCols groupKeys
    evalFlinkAt m db tsOf wm (projectCols (baseCols ++ aggs₁.map Prod.snd) fused) =
      evalFlinkAt m db tsOf wm (.windowAgg input timeCol spec groupKeys aggs₁) ∧
    evalFlinkAt m db tsOf wm (projectCols (baseCols ++ aggs₂.map Prod.snd) fused) =
      evalFlinkAt m db tsOf wm (.windowAgg input timeCol spec groupKeys aggs₂) := by
  dsimp only
  rw [evalFlinkAt_projectCols, evalFlinkAt_projectCols]
  simp only [evalFlinkAt]
  apply window_fusion_groups db wm groupKeys aggs₁ aggs₂ hdisj
  intro grp hgrp ws we gVals r0 tl hEq
  have hmem := groupBy_mem_subset _ _ _ hgrp (ws, we, gVals, r0) (by simp [hEq])
  rw [List.mem_flatMap] at hmem
  obtain ⟨r, _, hrMem⟩ := hmem
  cases hts : tsOf (r timeCol) with
  | none => simp [hts] at hrMem
  | some t =>
    simp only [hts, List.mem_map] at hrMem
    obtain ⟨⟨ws', we'⟩, _, hrEq⟩ := hrMem
    simp only [Prod.mk.injEq] at hrEq
    rw [← hrEq.2.2.1]
    simp

/-- **Soundness of `stream.window-tvf-fusion` (`fuseWindowTvfs`)**:
Whenever `fuseWindowTvfs` fuses two `tumbleAgg` or `windowAgg` plans over identical
`(input, timeCol, kind, groupKeys)` into `fused`, projecting `windowBaseCols groupKeys ++ aggs₁.map Prod.snd`
(resp. `aggs₂.map Prod.snd`) from `fused` produces the exact same `evalFlinkAt` rows as
the first (resp. second) plan at every watermark `wm`. -/
theorem fuseWindowTvfs_sound {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (wm : Option Int)
    (input : FlinkPlan) (timeCol : String) (kind : WindowTvfKind)
    (groupKeys : List (Sql.Expr × String))
    (aggs₁ aggs₂ : List (PartialAgg × String))
    (fused : FlinkPlan)
    (hFuse : fuseWindowTvfs
      (mkWindowTvf input timeCol kind groupKeys aggs₁)
      (mkWindowTvf input timeCol kind groupKeys aggs₂) = some fused) :
    let baseCols := windowBaseCols groupKeys
    evalFlinkAt m db tsOf wm (projectCols (baseCols ++ aggs₁.map Prod.snd) fused) =
      evalFlinkAt m db tsOf wm (mkWindowTvf input timeCol kind groupKeys aggs₁) ∧
    evalFlinkAt m db tsOf wm (projectCols (baseCols ++ aggs₂.map Prod.snd) fused) =
      evalFlinkAt m db tsOf wm (mkWindowTvf input timeCol kind groupKeys aggs₂) := by
  cases kind with
  | tumble sz =>
    simp only [mkWindowTvf, fuseWindowTvfs] at hFuse ⊢
    split at hFuse
    · rename_i hCond
      simp only [Option.some.injEq] at hFuse
      subst hFuse
      simp only [Bool.and_eq_true] at hCond
      exact fuseTumbleAgg_sound m db tsOf wm input timeCol sz groupKeys aggs₁ aggs₂ hCond.2
    · cases hFuse
  | window sp =>
    simp only [mkWindowTvf, fuseWindowTvfs] at hFuse ⊢
    split at hFuse
    · rename_i hCond
      simp only [Option.some.injEq] at hFuse
      subst hFuse
      simp only [Bool.and_eq_true] at hCond
      exact fuseWindowAgg_sound m db tsOf wm input timeCol sp groupKeys aggs₁ aggs₂ hCond.2
    · cases hFuse

/-! ## 3. `stream.early-late-fire`: `EmitConfig` & `renderFlinkEmitOptions` -/

/-- Configuration for Flink SQL window early-fire, late-fire, and allowed-lateness
emission options. -/
structure EmitConfig where
  earlyFireMs : Option Nat := none
  lateFireMs : Option Nat := none
  allowLatenessMs : Option Nat := none
  deriving Repr, DecidableEq

/-- Render Flink SQL `SET` statements for the configured early-fire, late-fire,
and allowed-lateness options. -/
def renderFlinkEmitOptions (cfg : EmitConfig) : List String :=
  let early := match cfg.earlyFireMs with
    | some ms =>
      ["SET 'table.exec.emit.early-fire.enabled' = 'true'",
       s!"SET 'table.exec.emit.early-fire.delay' = '{ms} ms'"]
    | none => []
  let late := match cfg.lateFireMs with
    | some ms =>
      ["SET 'table.exec.emit.late-fire.enabled' = 'true'",
       s!"SET 'table.exec.emit.late-fire.delay' = '{ms} ms'"]
    | none => []
  let lateness := match cfg.allowLatenessMs with
    | some ms =>
      [s!"SET 'table.exec.emit.allow-lateness' = '{ms} ms'"]
    | none => []
  early ++ late ++ lateness

/-- Render all configured Flink SQL emit `SET` statements as a `";\n"`-joined block. -/
def renderFlinkEmitBlock (cfg : EmitConfig) : String :=
  match renderFlinkEmitOptions cfg with
  | [] => ""
  | opts => String.intercalate ";\n" opts ++ ";"

theorem renderFlinkEmitOptions_empty : renderFlinkEmitOptions {} = [] := rfl

theorem renderFlinkEmitBlock_empty : renderFlinkEmitBlock {} = "" := rfl

end CypherLean.Materialize
