import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Optimize.NotNullFold
import CypherLean.Optimize.DistinctTopK

/-!
# Verified Window, Subquery, and Graph Optimizer Passes

Four formally verified passes in `CypherLean.Sql`:

1. **`winCountNonNull` (`win.sum-to-sum0`)**: Rewrites
   `Item.windowAgg tbl partCols (some (.count, argCol)) winAlias` to
   `Item.windowAgg tbl partCols none winAlias` (`COUNT(*) OVER (...)`)
   whenever `m` declares `(tbl, argCol)` as `NOT NULL` (`nullable = false`),
   preserving `evalQuery` under `NotNullDb m db`.
2. **`delimElim` (`subq.delim-elim`)**: Drops redundant `DISTINCT` on the
   magic seed query of `Item.magicRecTrail` whenever `isDistinctRedundant`
   certifies duplicate-freeness under `ValidDb m db`.
3. **`limitBeforeCount` (`graph.limit-before-count`)**: For
   `SELECT COUNT(*) AS alias FROM (SELECT ... LIMIT iLim) GROUP BY ()`,
   folds `iLim = some 0` directly to `SELECT 0 AS alias` and drops
   unused `ORDER BY` when `iLim = none`.
4. **`edgeBindElide` (`graph.edge-bind-elide`)**: Prunes unreferenced
   output columns from unordered, ungrouped, non-`DISTINCT` derived tables
   at arbitrary positions in a `FROM` list.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Pass 1: `win.sum-to-sum0` (`winCountNonNull`) -/

/-- Rewrite `COUNT(argCol) OVER (...)` to `COUNT(*) OVER (...)` on a window scan
when `m` declares `(tbl, argCol)` as `NOT NULL`. -/
def winCountNonNullItem (m : Mapping) (_lvl : Nat) : Item → Item
  | .windowAgg tbl partCols (some (.count, argCol)) winAlias =>
    if isNotNullCol m tbl argCol then
      .windowAgg tbl partCols none winAlias
    else
      .windowAgg tbl partCols (some (.count, argCol)) winAlias
  | it => it

/-- Bottom-up `win.sum-to-sum0` pass across a query. -/
def winCountNonNull (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (winCountNonNullItem m) (fun _ s => s) 0

theorem winCountNonNull_outputNames (m : Mapping) (q : Query) :
    (winCountNonNull m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ _ => rfl) 0 q

section WinCountNonNullSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem wsgFilterMap_id_length_of_isSome :
    ∀ (l : List (Row α)) (col : String),
      (∀ r ∈ l, (r col).isSome = true) →
      ((l.map fun r => r col).filterMap id).length = l.length
  | [], _, _ => rfl
  | r :: rs, col, hall => by
    have hr := hall r List.mem_cons_self
    cases hrc : r col with
    | none => rw [hrc] at hr; cases hr
    | some v =>
      simp only [List.map_cons, List.filterMap_cons, hrc, id, List.length_cons]
      exact congrArg Nat.succ
        (wsgFilterMap_id_length_of_isSome rs col fun r' hr' => hall r' (List.mem_cons_of_mem _ hr'))

private theorem wsgIsNotNullCol_row_isSome {m : Mapping} {db : Tables α}
    (hnn : NotNullDb m db) {tbl col : String}
    (hcol : isNotNullCol m tbl col = true) :
    ∀ r ∈ db tbl, (r col).isSome = true := by
  simp only [isNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hcol
  obtain ⟨tm, htm, rfl, cm, hcm, rfl, hnull⟩ := hcol
  intro r hr
  exact hnn tm htm r hr cm hcm hnull

private theorem wsgWinCountNonNullItem_sound (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (S : Stack α) (cur : Level α) (it : Item) :
    evalItem db S cur (winCountNonNullItem m S.length it) = evalItem db S cur it := by
  cases it with
  | windowAgg tbl partCols winFn winAlias =>
    cases winFn with
    | none => rfl
    | some p =>
      rcases p with ⟨fn, argCol⟩
      cases fn with
      | count =>
        simp only [winCountNonNullItem]
        split
        · rename_i hcol
          have hsome := wsgIsNotNullCol_row_isSome hnn hcol
          simp only [evalItem, evalWindowAgg]
          apply List.map_congr_left
          intro r _
          funext c
          have hlen := wsgFilterMap_id_length_of_isSome
            ((db tbl).filter fun r' => partCols.map r' == partCols.map r) argCol
            (fun r' hr' => hsome r' (List.mem_filter.mp hr').1)
          simp only [aggCells, hlen]
        · rfl
      | _ => rfl
  | _ => rfl

/-- **`winCountNonNull_sound`**: replacing `COUNT(argCol)` with `COUNT(*)` in
`Item.windowAgg` for `NOT NULL` columns preserves `evalQuery db` under `NotNullDb m db`. -/
theorem winCountNonNull_sound (m : Mapping) (db : Tables α) (hnn : NotNullDb m db) (q : Query) :
    evalQuery db (winCountNonNull m q) = evalQuery db q :=
  evalSelect_transformBottomUp (wsgWinCountNonNullItem_sound m db hnn) (fun _ _ => rfl) [] q

end WinCountNonNullSound

/-! ## Pass 2: `subq.delim-elim` (`delimElim`) -/

/-- Drop redundant `DISTINCT` on the seed query of `Item.magicRecTrail`. -/
def delimElimItem (m : Mapping) (lvl : Nat) : Item → Item
  | .magicRecTrail (.mk true sItems sFroms sFilter sGrp sOrd sOff sLim)
      et near far eid tt tk tc minD kf =>
    if isDistinctRedundant m lvl sItems sFroms sGrp then
      .magicRecTrail (.mk false sItems sFroms sFilter sGrp sOrd sOff sLim)
        et near far eid tt tk tc minD kf
    else
      .magicRecTrail (.mk true sItems sFroms sFilter sGrp sOrd sOff sLim)
        et near far eid tt tk tc minD kf
  | it => it

/-- Bottom-up `subq.delim-elim` pass across a query. -/
def delimElim (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (delimElimItem m) (fun _ s => s) 0

theorem delimElim_outputNames (m : Mapping) (q : Query) :
    (delimElim m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ _ => rfl) 0 q

section DelimElimSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem wsgDelimElimItem_sound (m : Mapping) (db : Tables α) (hv : ValidDb m db)
    (S : Stack α) (cur : Level α) (it : Item) :
    evalItem db S cur (delimElimItem m S.length it) = evalItem db S cur it := by
  cases it with
  | magicRecTrail seed et near far eid tt tk tc minD kf =>
    cases seed with
    | unionAll _ _ _ => rfl
    | mk d sItems sFroms sFilter sGrp sOrd sOff sLim =>
      cases d with
      | false => rfl
      | true =>
        simp only [delimElimItem]
        split
        · rename_i hred
          have hseed := distinctElimSelect_sound hv S
            (.mk true sItems sFroms sFilter sGrp sOrd sOff sLim)
          simp only [distinctElimSelect, hred, ↓reduceIte] at hseed
          simp only [evalItem, hseed]
        · rfl
  | _ => rfl

/-- **`delimElim_sound`**: dropping redundant `DISTINCT` on magic-set seed queries
preserves `evalQuery db` on every valid database for `m`. -/
theorem delimElim_sound (m : Mapping) (db : Tables α) (hv : ValidDb m db) (q : Query) :
    evalQuery db (delimElim m q) = evalQuery db q :=
  evalSelect_transformBottomUp (wsgDelimElimItem_sound m db hv) (fun _ _ => rfl) [] q

end DelimElimSound

/-! ## Pass 3: `graph.limit-before-count` (`limitBeforeCount`) -/

/-- Local `graph.limit-before-count` rewrite on a single `Select`. -/
def limitBeforeCountSelect : Select → Select
  | q@(.mk d [(.countStar, alias)]
      [.item (.derived (.mk false iItems iFroms iFilter iGrp iOrd 0 iLim))]
      [] (some []) ord off lim) =>
    match iLim with
    | some 0 =>
      .mk d [(.lit (.int 0), alias)] [] [] none ord off lim
    | none =>
      if !iOrd.isEmpty then
        .mk d [(.countStar, alias)]
          [.item (.derived (.mk false iItems iFroms iFilter iGrp [] 0 none))]
          [] (some []) ord off lim
      else q
    | some (_ + 1) => q
  | q => q

/-- Bottom-up `graph.limit-before-count` pass across a query. -/
def limitBeforeCount (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (fun _ => limitBeforeCountSelect) 0

private theorem wsgLimitBeforeCountSelect_outputNames (q : Select) :
    (limitBeforeCountSelect q).outputNames = q.outputNames := by
  unfold limitBeforeCountSelect
  split
  · split
    · rfl
    · split <;> rfl
    · rfl
  · rfl

theorem limitBeforeCount_outputNames (q : Query) :
    (limitBeforeCount q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ => wsgLimitBeforeCountSelect_outputNames) 0 q

section LimitBeforeCountSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem wsgInsertBy_length {γ : Type} (lt : γ → γ → Bool) (x : γ) :
    ∀ xs : List γ, (insertBy lt x xs).length = xs.length + 1
  | [] => rfl
  | y :: ys => by
    simp only [insertBy]
    split
    · rfl
    · simp only [List.length_cons, wsgInsertBy_length lt x ys]

private theorem wsgFoldl_insertBy_length {γ : Type} (lt : γ → γ → Bool) :
    ∀ (xs acc : List γ),
      (xs.foldl (fun a x => insertBy lt x a) acc).length = acc.length + xs.length
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, wsgFoldl_insertBy_length lt xs, wsgInsertBy_length, List.length_cons]
    omega

private theorem wsgSortBy_length {γ : Type} (lt : γ → γ → Bool) (xs : List γ) :
    (sortBy lt xs).length = xs.length := by
  simpa [sortBy] using wsgFoldl_insertBy_length lt xs []

private theorem wsgOrderRows_length (keys : List (Nat × SortDir × NullsOrder))
    (rows : List (OutRow α)) :
    (orderRows keys rows).length = rows.length :=
  wsgSortBy_length _ rows

private theorem wsgFilter_true {β : Type} :
    ∀ xs : List β, xs.filter (fun _ => true) = xs
  | [] => rfl
  | x :: xs => by simp [wsgFilter_true xs]

private theorem wsgEvalFroms_single_derived (db : Tables α) (S : Stack α) (inner : Select) :
    evalFroms db S [.item (.derived inner)] [[]] =
      (evalSelect db S inner).map fun row => [lookupCell row] := by
  simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.map_map, Function.comp_def]

private theorem wsgLimitBeforeCountSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (limitBeforeCountSelect q) = evalSelect db S q := by
  unfold limitBeforeCountSelect
  split
  · rename_i d alias iItems iFroms iFilter iGrp iOrd iLim ord off lim
    split
    · unfold evalSelect
      dsimp only
      apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
      simp only [evalFroms, evalItem, holdsAll, wsgFilter_true, evalItems, evalExpr,
        Scalar.ofLit_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.length_map]
      unfold evalSelect
      simp [window]
    · split
      · unfold evalSelect
        dsimp only
        apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
        simp only [evalFroms, evalItem, holdsAll, wsgFilter_true, evalItems, evalExpr,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
          List.length_map]
        unfold evalSelect
        simp [window, orderRows_nil, wsgOrderRows_length]
      · rfl
    · rfl
  · rfl

/-- **`limitBeforeCount_sound`**: folding `LIMIT 0` beneath `COUNT(*)` and dropping
unused `ORDER BY` beneath `COUNT(*)` preserves `evalQuery db` unconditionally. -/
theorem limitBeforeCount_sound (db : Tables α) (q : Query) :
    evalQuery db (limitBeforeCount q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (wsgLimitBeforeCountSelect_sound db) [] q

end LimitBeforeCountSound

/-! ## Pass 4: `graph.edge-bind-elide` (`edgeBindElide`) -/

/-- Check whether column `(lvl, pos, c)` is referenced anywhere in `items`, `filter`,
`grp`, or subsequent `FROM` entries `post`. -/
private def wsgIsColLiveAt (lvl pos : Nat) (items : List (Expr × String))
    (filter : List Expr) (grp : Option (List Expr)) (post : List From) (c : String) : Bool :=
  let notRef : Nat → Nat → String → Bool := fun l p col => !(l == lvl && p == pos && col == c)
  !itemsAllCols none notRef 0 items ||
  !exprsAllCols none notRef 0 filter ||
  !optExprsAllCols none notRef 0 grp ||
  !fromsAllCols none notRef 0 post

/-- Compute the pruned projection list for a derived table at `(lvl, pos)`, keeping
at least one item when no columns are referenced. -/
private def wsgPrunedItems (lvl pos : Nat) (items : List (Expr × String))
    (filter : List Expr) (grp : Option (List Expr)) (post : List From)
    (innerItems : List (Expr × String)) : List (Expr × String) :=
  let live := innerItems.filter fun it => wsgIsColLiveAt lvl pos items filter grp post it.2
  if live.isEmpty then innerItems.take 1 else live

/-- Walk `froms` left-to-right, pruning unreferenced output columns from any unordered,
ungrouped, non-`DISTINCT` derived table `.item (.derived ...)`. -/
def edgeBindElideFroms (lvl : Nat) (items : List (Expr × String)) (filter : List Expr)
    (grp : Option (List Expr)) : List From → List From → List From
  | pre, [] => pre
  | pre, f :: post =>
    match f with
    | .item (.derived (.mk false innerItems iFroms iFilter none [] 0 iLim)) =>
      let pos := width pre
      if decide (innerItems.map Prod.snd).Nodup then
        let pruned := wsgPrunedItems lvl pos items filter grp post innerItems
        let keptPred : Nat → Nat → String → Bool := fun l p c =>
          if l == lvl && p == pos then pruned.any (·.2 == c) else true
        if pruned.length < innerItems.length &&
            itemsAllCols none keptPred 0 items &&
            exprsAllCols none keptPred 0 filter &&
            optExprsAllCols none keptPred 0 grp &&
            fromsAllCols none keptPred 0 post then
          let f' := From.item (.derived (.mk false pruned iFroms iFilter none [] 0 iLim))
          edgeBindElideFroms lvl items filter grp (pre ++ [f']) post
        else
          edgeBindElideFroms lvl items filter grp (pre ++ [f]) post
      else
        edgeBindElideFroms lvl items filter grp (pre ++ [f]) post
    | _ =>
      edgeBindElideFroms lvl items filter grp (pre ++ [f]) post

/-- Local `graph.edge-bind-elide` rewrite on a single `Select`. -/
def edgeBindElideSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items (edgeBindElideFroms lvl items filter grp [] froms) filter grp ord off lim
  | q@(.unionAll ..) => q

/-- Bottom-up `graph.edge-bind-elide` pass across a query. -/
def edgeBindElide (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) edgeBindElideSelect 0

private theorem wsgEdgeBindElideSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (edgeBindElideSelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem edgeBindElide_outputNames (q : Query) :
    (edgeBindElide q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ wsgEdgeBindElideSelect_outputNames 0 q

section EdgeBindElideSound
variable {α : Type} [Scalar α] [DecidableEq α]

private def wsgLevelRel (pos : Nat) (livePred : String → Bool) (lv₁ lv₂ : Level α) : Prop :=
  lv₁.length = lv₂.length ∧
  (∀ p, p ≠ pos → lv₁[p]? = lv₂[p]?) ∧
  (∀ r₁ r₂, lv₁[pos]? = some r₁ → lv₂[pos]? = some r₂ →
    ∀ c, livePred c = true → r₂ c = r₁ c)

private theorem wsgLevelRel_refl (pos : Nat) (livePred : String → Bool) (lv : Level α) :
    wsgLevelRel pos livePred lv lv :=
  ⟨rfl, fun _ _ => rfl, fun _ _ h1 h2 _ _ => by rw [h1] at h2; cases h2; rfl⟩

private theorem wsgLevelRel_append_same {pos : Nat} {livePred : String → Bool}
    {lv₁ lv₂ : Level α} (h : wsgLevelRel pos livePred lv₁ lv₂) (hlt : pos < lv₁.length)
    (ext : Level α) :
    wsgLevelRel pos livePred (lv₁ ++ ext) (lv₂ ++ ext) := by
  obtain ⟨hlen, hoth, hpos⟩ := h
  refine ⟨by simp [hlen], fun p hp => ?_, fun r₁ r₂ h1 h2 c hc => ?_⟩
  · by_cases hlt1 : p < lv₁.length
    · rw [List.getElem?_append_left hlt1, List.getElem?_append_left (by omega)]
      exact hoth p hp
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt1),
          List.getElem?_append_right (by omega), hlen]
  · rw [List.getElem?_append_left hlt] at h1
    rw [List.getElem?_append_left (by omega)] at h2
    exact hpos r₁ r₂ h1 h2 c hc

private def wsgStackRel (lvl pos : Nat) (livePred : String → Bool)
    (_ : Nat) (S₁ S₂ : Stack α) : Prop :=
  S₁.length = S₂.length ∧
  (∀ l, l ≠ lvl → S₁[l]? = S₂[l]?) ∧
  (∀ lv₁ lv₂, S₁[lvl]? = some lv₁ → S₂[lvl]? = some lv₂ →
    wsgLevelRel pos livePred lv₁ lv₂)

private theorem wsgStackRel_refl (lvl pos : Nat) (livePred : String → Bool) (d : Nat)
    (S : Stack α) : wsgStackRel lvl pos livePred d S S :=
  ⟨rfl, fun _ _ => rfl, fun _ _ h1 h2 => by
    rw [h1] at h2; cases h2; exact wsgLevelRel_refl pos livePred _⟩

private theorem wsgStackRel_push_rel {pos : Nat} {livePred : String → Bool} (d : Nat)
    (S : Stack α) {lv₁ lv₂ : Level α} (hlv : wsgLevelRel pos livePred lv₁ lv₂) :
    wsgStackRel S.length pos livePred d (S ++ [lv₁]) (S ++ [lv₂]) := by
  refine ⟨by simp, fun l hl => ?_, fun a b h1 h2 => ?_⟩
  · by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2; exact hlv

private theorem wsgStackRel_spec (db : Tables α) (lvl pos : Nat) (livePred : String → Bool) :
    MapColsSpec db none (fun l p c => if l == lvl && p == pos then livePred c else true)
      Expr.col (wsgStackRel lvl pos livePred) where
  push _ S₁ S₂ lv h _ := by
    obtain ⟨hlen, hoth, hlv⟩ := h
    refine ⟨by simp [hlen], fun l hl => ?_, fun a b h1 h2 => ?_⟩
    · by_cases hlt : l < S₁.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left (by omega)]
        exact hoth l hl
      · by_cases heq : l = S₁.length
        · subst heq; simp [hlen]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · by_cases hlt : lvl < S₁.length
      · rw [List.getElem?_append_left hlt] at h1
        rw [List.getElem?_append_left (by omega)] at h2
        exact hlv a b h1 h2
      · by_cases heq : lvl = S₁.length
        · subst heq
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at h1
          rw [hlen] at h2
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq] at h2
          subst h1; subst h2
          exact wsgLevelRel_refl pos livePred lv
        · rw [List.getElem?_eq_none (by simp; omega)] at h1
          cases h1
  onStop _ _ _ _ h := by cases h
  onCol _ S₁ S₂ _ _ l p c h _ hpred := by
    obtain ⟨hlen, hoth, hlv⟩ := h
    by_cases hl : l = lvl
    · subst hl
      cases h1 : S₁[l]? with
      | none =>
        have hge : S₁.length ≤ l := List.getElem?_eq_none_iff.mp h1
        have h2 : S₂[l]? = none := List.getElem?_eq_none (by omega)
        simp only [evalExpr, lookupCol, h1, h2]
      | some lv₁ =>
        have hlt : l < S₁.length := by
          cases hdec : Nat.decLt l S₁.length with
          | isTrue h => exact h
          | isFalse h =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at h1
            cases h1
        cases h2 : S₂[l]? with
        | none =>
          have hge : S₂.length ≤ l := List.getElem?_eq_none_iff.mp h2
          omega
        | some lv₂ =>
          obtain ⟨hlen_lv, hoth_lv, hpos_lv⟩ := hlv lv₁ lv₂ h1 h2
          by_cases hp : p = pos
          · subst hp
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hpred
            cases hr1 : lv₁[p]? with
            | none =>
              have hge : lv₁.length ≤ p := List.getElem?_eq_none_iff.mp hr1
              have hr2 : lv₂[p]? = none := List.getElem?_eq_none (by omega)
              simp only [evalExpr, lookupCol, h1, h2, hr1, hr2]
            | some r₁ =>
              have hlt_p : p < lv₁.length := by
                cases hdec : Nat.decLt p lv₁.length with
                | isTrue h => exact h
                | isFalse h =>
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hr1
                  cases hr1
              cases hr2 : lv₂[p]? with
              | none =>
                have hge : lv₂.length ≤ p := List.getElem?_eq_none_iff.mp hr2
                omega
              | some r₂ =>
                simp only [evalExpr, lookupCol, h1, h2, hr1, hr2]
                exact hpos_lv r₁ r₂ hr1 hr2 c hpred
          · simp only [evalExpr, lookupCol, h1, h2, hoth_lv p hp]
    · simp only [evalExpr, lookupCol, hoth l hl]

private theorem wsgForall2_append {β : Type} {R : β → β → Prop} :
    ∀ {xs₁ xs₂ ys₁ ys₂ : List β},
      Forall2 R xs₁ xs₂ → Forall2 R ys₁ ys₂ → Forall2 R (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | [], [], _, _, .nil, hy => hy
  | _ :: _, _ :: _, _, _, .cons h hr, hy => .cons h (wsgForall2_append hr hy)

private theorem wsgForall2_flatMap {β γ : Type} {R : β → β → Prop} {Q : γ → γ → Prop}
    {f₁ f₂ : β → List γ} (hf : ∀ a b, R a b → Forall2 Q (f₁ a) (f₂ b)) :
    ∀ {xs₁ xs₂ : List β}, Forall2 R xs₁ xs₂ → Forall2 Q (xs₁.flatMap f₁) (xs₂.flatMap f₂)
  | [], [], .nil => .nil
  | a :: _, b :: _, .cons hab hrest =>
    wsgForall2_append (hf a b hab) (wsgForall2_flatMap hf hrest)

private theorem wsgForall2_map {β γ : Type} {R : β → β → Prop} {Q : γ → γ → Prop}
    {f₁ f₂ : β → γ} (hf : ∀ a b, R a b → Q (f₁ a) (f₂ b)) :
    ∀ {xs₁ xs₂ : List β}, Forall2 R xs₁ xs₂ → Forall2 Q (xs₁.map f₁) (xs₂.map f₂)
  | [], [], .nil => .nil
  | a :: _, b :: _, .cons hab hrest =>
    .cons (hf a b hab) (wsgForall2_map hf hrest)

private theorem wsgForall2_filter {β : Type} {R : β → β → Prop}
    {p₁ p₂ : β → Bool} (hp : ∀ a b, R a b → p₁ a = p₂ b) :
    ∀ {xs₁ xs₂ : List β}, Forall2 R xs₁ xs₂ → Forall2 R (xs₁.filter p₁) (xs₂.filter p₂)
  | [], [], .nil => .nil
  | a :: xs₁, b :: xs₂, .cons hab hrest => by
    simp only [List.filter_cons, hp a b hab]
    cases p₂ b with
    | true => exact .cons hab (wsgForall2_filter hp hrest)
    | false => exact wsgForall2_filter hp hrest

private theorem wsgForall2_isEmpty {β : Type} {R : β → β → Prop} :
    ∀ {xs₁ xs₂ : List β}, Forall2 R xs₁ xs₂ → xs₁.isEmpty = xs₂.isEmpty
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ _ => rfl

private theorem wsgForall2_groupBy {β γ : Type} [DecidableEq γ] {R : β → β → Prop}
    {k₁ k₂ : β → γ} (hk : ∀ a b, R a b → k₁ a = k₂ b) :
    ∀ (xs₁ xs₂ : List β), Forall2 R xs₁ xs₂ →
      Forall2 (Forall2 R) (groupBy k₁ xs₁) (groupBy k₂ xs₂) := by
  suffices ∀ (n : Nat) (xs₁ xs₂ : List β), xs₁.length ≤ n → Forall2 R xs₁ xs₂ →
      Forall2 (Forall2 R) (groupBy k₁ xs₁) (groupBy k₂ xs₂) by
    intro xs₁ xs₂ h; exact this xs₁.length xs₁ xs₂ (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro xs₁ xs₂ hlen h
    cases h with
    | nil => simp only [groupBy]; exact .nil
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs₁ xs₂ hlen h
    cases h with
    | nil => simp only [groupBy]; exact .nil
    | cons hab hrest =>
      rename_i a b r₁ r₂
      have hkeq : k₁ a = k₂ b := hk a b hab
      simp only [groupBy]
      refine .cons (.cons hab ?_) ?_
      · exact wsgForall2_filter (fun x y hxy => by rw [hk x y hxy, hkeq]) hrest
      · exact ih _ _
          (Nat.le_trans (List.length_filter_le _ _) (by simp at hlen; omega))
          (wsgForall2_filter (fun x y hxy => by rw [hk x y hxy, hkeq]) hrest)

private theorem wsgForall2_headD {pos : Nat} {livePred : String → Bool} :
    ∀ {xs₁ xs₂ : List (Level α)},
      Forall2 (fun l₁ l₂ => wsgLevelRel pos livePred l₁ l₂ ∧ pos < l₁.length) xs₁ xs₂ →
      wsgLevelRel pos livePred (xs₁.headD []) (xs₂.headD [])
  | [], [], .nil => wsgLevelRel_refl pos livePred []
  | _ :: _, _ :: _, .cons h _ => h.1

private theorem wsgCrossItems_rel (db : Tables α) (S : Stack α) (pos : Nat)
    (livePred : String → Bool) :
    ∀ (is : List Item) (acc₁ acc₂ : List (Level α)),
      itemListAllCols none (fun l p c => if l == S.length && p == pos then livePred c else true) 0 is = true →
      Forall2 (fun l₁ l₂ => wsgLevelRel pos livePred l₁ l₂ ∧ pos < l₁.length) acc₁ acc₂ →
      Forall2 (fun l₁ l₂ => wsgLevelRel pos livePred l₁ l₂ ∧ pos < l₁.length)
        (crossItems db S is acc₁) (crossItems db S is acc₂)
  | [], _, _, _, hacc => hacc
  | i :: rest, acc₁, acc₂, hall, hacc => by
    have ⟨hi, hrest⟩ := Bool.and_eq_true _ _ |>.mp hall
    simp only [crossItems]
    have hspec := wsgStackRel_spec db S.length pos livePred
    have hstep : Forall2 (fun l₁ l₂ => wsgLevelRel pos livePred l₁ l₂ ∧ pos < l₁.length)
        (acc₁.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row])
        (acc₂.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      refine wsgForall2_flatMap (fun lv₁ lv₂ hlv => ?_) hacc
      have hev : evalItem db S lv₂ i = evalItem db S lv₁ i := by
        simpa only [i.mapCols_id none 0] using
          evalItem_mapCols hspec (wsgStackRel_refl S.length pos livePred 0 S)
            (wsgStackRel_push_rel 0 S hlv.1) i hi
      rw [hev]
      exact wsgForall2_map
        (fun row _ hrow => by
          subst hrow
          exact ⟨wsgLevelRel_append_same hlv.1 hlv.2 [row], by simp; omega⟩)
        (Forall2.refl_of_mem _ fun _ _ => rfl)
    exact wsgCrossItems_rel db S pos livePred rest _ _ hrest hstep

private theorem wsgEvalFroms_rel (db : Tables α) (S : Stack α) (pos : Nat)
    (livePred : String → Bool) :
    ∀ (fs : List From) (acc₁ acc₂ : List (Level α)),
      fromsAllCols none (fun l p c => if l == S.length && p == pos then livePred c else true) 0 fs = true →
      Forall2 (fun l₁ l₂ => wsgLevelRel pos livePred l₁ l₂ ∧ pos < l₁.length) acc₁ acc₂ →
      Forall2 (fun l₁ l₂ => wsgLevelRel pos livePred l₁ l₂ ∧ pos < l₁.length)
        (evalFroms db S fs acc₁) (evalFroms db S fs acc₂)
  | [], _, _, _, hacc => hacc
  | .item i :: rest, acc₁, acc₂, hall, hacc => by
    have ⟨hi, hrest⟩ := Bool.and_eq_true _ _ |>.mp hall
    simp only [evalFroms]
    have hspec := wsgStackRel_spec db S.length pos livePred
    have hstep : Forall2 (fun l₁ l₂ => wsgLevelRel pos livePred l₁ l₂ ∧ pos < l₁.length)
        (acc₁.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row])
        (acc₂.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      refine wsgForall2_flatMap (fun lv₁ lv₂ hlv => ?_) hacc
      have hev : evalItem db S lv₂ i = evalItem db S lv₁ i := by
        simpa only [i.mapCols_id none 0] using
          evalItem_mapCols hspec (wsgStackRel_refl S.length pos livePred 0 S)
            (wsgStackRel_push_rel 0 S hlv.1) i hi
      rw [hev]
      exact wsgForall2_map
        (fun row _ hrow => by
          subst hrow
          exact ⟨wsgLevelRel_append_same hlv.1 hlv.2 [row], by simp; omega⟩)
        (Forall2.refl_of_mem _ fun _ _ => rfl)
    exact wsgEvalFroms_rel db S pos livePred rest _ _ hrest hstep
  | .leftJoin is on :: rest, acc₁, acc₂, hall, hacc => by
    have ⟨hlj, hrest⟩ := Bool.and_eq_true _ _ |>.mp hall
    have ⟨his, hon⟩ := Bool.and_eq_true _ _ |>.mp hlj
    simp only [evalFroms]
    have hspec := wsgStackRel_spec db S.length pos livePred
    have hstep : Forall2 (fun l₁ l₂ => wsgLevelRel pos livePred l₁ l₂ ∧ pos < l₁.length)
        (acc₁.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms)
        (acc₂.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      refine wsgForall2_flatMap (fun lv₁ lv₂ hlv => ?_) hacc
      have hcr := wsgCrossItems_rel db S pos livePred is [lv₁] [lv₂] his (.cons hlv .nil)
      have hms : Forall2 (fun l₁ l₂ => wsgLevelRel pos livePred l₁ l₂ ∧ pos < l₁.length)
          ((crossItems db S is [lv₁]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on))
          ((crossItems db S is [lv₂]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        wsgForall2_filter (fun x₁ x₂ hx => by
          have hev : evalExpr db (S ++ [x₂]) [] on = evalExpr db (S ++ [x₁]) [] on := by
            simpa only [on.mapCols_id none 0] using
              evalExpr_mapCols hspec (wsgStackRel_push_rel 0 S hx.1) .nil on hon
          rw [hev]) hcr
      have hempty := wsgForall2_isEmpty hms
      dsimp only
      rw [hempty]
      split
      · exact .cons ⟨wsgLevelRel_append_same hlv.1 hlv.2 (is.map fun _ => nullRow), by simp; omega⟩ .nil
      · exact hms
    exact wsgEvalFroms_rel db S pos livePred rest _ _ hrest hstep

private theorem wsgLookupCell_evalItems_sublist (db : Tables α) (S : Stack α) (g : List (Level α))
    (iitems pruned : List (Expr × String))
    (hnd : (iitems.map Prod.snd).Nodup)
    (hsub : ∀ x ∈ pruned, x ∈ iitems)
    (c : String) (hc : pruned.any (·.2 == c) = true) :
    lookupCell (evalItems db S g pruned) c = lookupCell (evalItems db S g iitems) c := by
  obtain ⟨⟨e, n⟩, hit_mem, hit_name⟩ := List.any_eq_true.mp hc
  simp only [beq_iff_eq] at hit_name
  subst hit_name
  have hmem_orig : (e, n) ∈ iitems := hsub (e, n) hit_mem
  have huniq : ∀ (ys : List (Expr × String)) (ex : Expr),
      (ys.map Prod.snd).Nodup → (ex, n) ∈ ys → (e, n) ∈ ys → ex = e := by
    intro ys ex hys h1 h2
    induction ys with
    | nil => cases h1
    | cons y rest ihy =>
      rw [List.map_cons, List.nodup_cons] at hys
      rcases List.mem_cons.mp h1 with rfl | h1r <;> rcases List.mem_cons.mp h2 with h2h | h2r
      · cases h2h; rfl
      · exact absurd (List.mem_map.mpr ⟨(e, n), h2r, rfl⟩) hys.1
      · cases h2h; exact absurd (List.mem_map.mpr ⟨(ex, n), h1r, rfl⟩) hys.1
      · exact ihy hys.2 h1r h2r
  have hfind : ∀ (l : List (Expr × String)),
      (∀ x ∈ l, x ∈ iitems) → (e, n) ∈ l → l.find? (·.2 == n) = some (e, n) := by
    intro l hl hm
    induction l with
    | nil => cases hm
    | cons x xs ih =>
      rcases x with ⟨ex, nx⟩
      simp only [List.find?_cons]
      by_cases hnx : (nx == n) = true
      · have hne : nx = n := beq_iff_eq.mp hnx
        subst hne
        have heq_ex := huniq iitems ex hnd (hl (ex, nx) List.mem_cons_self) hmem_orig
        subst heq_ex
        simp
      · simp only [hnx]
        rcases List.mem_cons.mp hm with heq | hxs
        · cases heq; simp at hnx
        · exact ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hxs
  have hlookup : ∀ (l : List (Expr × String)),
      lookupCell (evalItems db S g l) n =
        match l.find? (·.2 == n) with | some (ex, _) => evalExpr db S g ex | none => none := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨ex, nx⟩
      simp only [evalItems, lookupCell, List.find?_cons]
      cases (nx == n) with
      | false => exact ih
      | true => rfl
  rw [hlookup pruned, hlookup iitems, hfind pruned hsub hit_mem,
    hfind iitems (fun _ h => h) hmem_orig]

private theorem wsgWindow_zero_map {β γ : Type} (lim : Option Nat) (f : β → γ) (xs : List β) :
    window 0 lim (xs.map f) = (window 0 lim xs).map f := by
  cases lim with
  | none => simp [window]
  | some n => simp [window, List.map_take]

private theorem wsgEdgeBindElideStep_sound (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String))
    (pre post : List From) (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × SortDir × NullsOrder)) (off : Nat) (lim : Option Nat)
    (innerItems pruned : List (Expr × String))
    (iFroms : List From) (iFilter : List Expr) (iLim : Option Nat)
    (hnd : (innerItems.map Prod.snd).Nodup)
    (hsub : ∀ x ∈ pruned, x ∈ innerItems)
    (hItems : itemsAllCols none (fun l p c => if l == S.length && p == width pre then pruned.any (·.2 == c) else true) 0 items = true)
    (hFilter : exprsAllCols none (fun l p c => if l == S.length && p == width pre then pruned.any (·.2 == c) else true) 0 filter = true)
    (hGrp : optExprsAllCols none (fun l p c => if l == S.length && p == width pre then pruned.any (·.2 == c) else true) 0 grp = true)
    (hPost : fromsAllCols none (fun l p c => if l == S.length && p == width pre then pruned.any (·.2 == c) else true) 0 post = true) :
    evalSelect db S (.mk d items
      (pre ++ [.item (.derived (.mk false pruned iFroms iFilter none [] 0 iLim))] ++ post)
      filter grp ord off lim) =
    evalSelect db S (.mk d items
      (pre ++ [.item (.derived (.mk false innerItems iFroms iFilter none [] 0 iLim))] ++ post)
      filter grp ord off lim) := by
  let pos := width pre
  let livePred : String → Bool := fun c => pruned.any (·.2 == c)
  let R : Level α → Level α → Prop := fun l₁ l₂ => wsgLevelRel pos livePred l₁ l₂ ∧ pos < l₁.length
  have hspec := wsgStackRel_spec db S.length pos livePred
  -- 1. Evaluate `pre`, then the derived table at `pos`, then `post`.
  have hpre_len : ∀ lv ∈ evalFroms db S pre [[]], lv.length = pos := fun lv hlv => by
    have h := evalFroms_width_eq db S pre 0 [[]] (by intro x hx; simp at hx; subst hx; rfl) lv hlv
    simpa [pos] using h
  let keptIn := (evalFroms db S iFroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) iFilter
  have hitem_eq : ∀ its : List (Expr × String), ∀ lv : Level α,
      evalItem db S lv (.derived (.mk false its iFroms iFilter none [] 0 iLim)) =
        (window 0 iLim keptIn).map fun lvIn => lookupCell (evalItems db (S ++ [lvIn]) [lvIn] its) := by
    intro its _
    simp only [evalItem, evalSelect, orderRows_nil, Bool.false_eq_true, ↓reduceIte,
      List.map_map, Function.comp_def, wsgWindow_zero_map, keptIn]
  have hmid : Forall2 R
      (evalFroms db S (pre ++ [.item (.derived (.mk false innerItems iFroms iFilter none [] 0 iLim))]) [[]])
      (evalFroms db S (pre ++ [.item (.derived (.mk false pruned iFroms iFilter none [] 0 iLim))]) [[]]) := by
    rw [evalFroms_append, evalFroms_append]
    simp only [evalFroms, hitem_eq]
    refine wsgForall2_flatMap (fun lv₁ lv₂ hlv => ?_)
      (Forall2.refl_of_mem (R := fun a b => a = b ∧ a.length = pos) _ fun lv hlv => ⟨rfl, hpre_len lv hlv⟩)
    obtain ⟨rfl, hlen⟩ := hlv
    simp only [List.map_map, Function.comp_def]
    exact wsgForall2_map (fun lvIn _ hEq => by
      subst hEq
      refine ⟨⟨by simp, fun p hp => ?_, fun r₁ r₂ h1 h2 c hc => ?_⟩, by simp [hlen]⟩
      · by_cases hlt : p < lv₁.length
        · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
        · have hgt : lv₁.length + 1 ≤ p := by omega
          rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      · rw [← hlen] at h1 h2
        simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq] at h1 h2
        subst h1; subst h2
        exact wsgLookupCell_evalItems_sublist db (S ++ [lvIn]) [lvIn] innerItems pruned hnd hsub c hc)
      (Forall2.refl_of_mem _ fun _ _ => rfl)
  have hraw : Forall2 R
      (evalFroms db S (pre ++ [.item (.derived (.mk false innerItems iFroms iFilter none [] 0 iLim))] ++ post) [[]])
      (evalFroms db S (pre ++ [.item (.derived (.mk false pruned iFroms iFilter none [] 0 iLim))] ++ post) [[]]) := by
    have h1 := evalFroms_append db S (pre ++ [.item (.derived (.mk false innerItems iFroms iFilter none [] 0 iLim))]) post [[]]
    have h2 := evalFroms_append db S (pre ++ [.item (.derived (.mk false pruned iFroms iFilter none [] 0 iLim))]) post [[]]
    rw [h1, h2]
    exact wsgEvalFroms_rel db S pos livePred post _ _ hPost hmid
  -- 2. Outer filter agrees on related levels.
  have hkept : Forall2 R
      ((evalFroms db S (pre ++ [.item (.derived (.mk false innerItems iFroms iFilter none [] 0 iLim))] ++ post) [[]]).filter
        fun lv => holdsAll db (S ++ [lv]) filter)
      ((evalFroms db S (pre ++ [.item (.derived (.mk false pruned iFroms iFilter none [] 0 iLim))] ++ post) [[]]).filter
        fun lv => holdsAll db (S ++ [lv]) filter) :=
    wsgForall2_filter (fun lv₁ lv₂ hlv => by
      rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
      have hv : evalValues db (S ++ [lv₂]) [] filter = evalValues db (S ++ [lv₁]) [] filter := by
        simpa only [exprsMapCols_id none 0 filter] using
          evalValues_mapCols hspec (wsgStackRel_push_rel 0 S hlv.1) .nil filter hFilter
      rw [hv]) hraw
  -- 3. Groups and `evalItems` produce identical output rows.
  have hitems_congr : ∀ {lv₁ lv₂ : Level α} {g₁ g₂ : List (Level α)},
      wsgLevelRel pos livePred lv₁ lv₂ →
      Forall2 R g₁ g₂ →
      evalItems db (S ++ [lv₂]) g₂ items = evalItems db (S ++ [lv₁]) g₁ items := by
    intro lv₁ lv₂ g₁ g₂ hlv hg
    have hgrpRel : Forall2
        (fun l₁ l₂ => wsgStackRel S.length pos livePred 0
          ((S ++ [lv₁]).dropLast ++ [l₁]) ((S ++ [lv₂]).dropLast ++ [l₂])) g₁ g₂ :=
      Forall2.imp (fun l₁ l₂ hl => by
        simp only [List.dropLast_concat]
        exact wsgStackRel_push_rel 0 S hl.1) hg
    simpa only [itemsMapCols_id none 0 items] using
      evalItems_mapCols hspec (wsgStackRel_push_rel 0 S hlv) hgrpRel items hItems
  unfold evalSelect
  dsimp only
  apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
  cases grp with
  | none =>
    simp only [List.map_map, Function.comp_def]
    exact (Forall2.map_eq (R := R) (fun lv₁ lv₂ hlv => (hitems_congr hlv.1 (.cons hlv .nil)).symm) hkept).symm
  | some ks =>
    cases ks with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact hitems_congr (wsgForall2_headD hkept) hkept
    | cons k ks' =>
      simp only [optExprsAllCols] at hGrp
      have hgb : Forall2 (Forall2 R)
          (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
            ((evalFroms db S (pre ++ [.item (.derived (.mk false innerItems iFroms iFilter none [] 0 iLim))] ++ post) [[]]).filter
              fun lv => holdsAll db (S ++ [lv]) filter))
          (groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks'))
            ((evalFroms db S (pre ++ [.item (.derived (.mk false pruned iFroms iFilter none [] 0 iLim))] ++ post) [[]]).filter
              fun lv => holdsAll db (S ++ [lv]) filter)) :=
        wsgForall2_groupBy (fun lv₁ lv₂ hlv => by
          rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
          have hv : evalValues db (S ++ [lv₂]) [] (k :: ks') = evalValues db (S ++ [lv₁]) [] (k :: ks') := by
            simpa only [exprsMapCols_id none 0 (k :: ks')] using
              evalValues_mapCols hspec (wsgStackRel_push_rel 0 S hlv.1) .nil (k :: ks') hGrp
          exact hv.symm) _ _ hkept
      simp only [List.map_map, Function.comp_def]
      exact (Forall2.map_eq (R := Forall2 R) (fun g₁ g₂ hg => (hitems_congr (wsgForall2_headD hg) hg).symm) hgb).symm

private theorem wsgEdgeBindElideFroms_sound (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (filter : List Expr) (grp : Option (List Expr))
    (ord : List (Nat × SortDir × NullsOrder)) (off : Nat) (lim : Option Nat) :
    ∀ (post pre : List From),
      evalSelect db S (.mk d items (edgeBindElideFroms S.length items filter grp pre post) filter grp ord off lim) =
      evalSelect db S (.mk d items (pre ++ post) filter grp ord off lim)
  | [], pre => by simp [edgeBindElideFroms]
  | f :: post, pre => by
    have hkeep :
        evalSelect db S (.mk d items (edgeBindElideFroms S.length items filter grp (pre ++ [f]) post) filter grp ord off lim) =
        evalSelect db S (.mk d items (pre ++ f :: post) filter grp ord off lim) := by
      have ih := wsgEdgeBindElideFroms_sound db S d items filter grp ord off lim post (pre ++ [f])
      simpa [List.append_assoc] using ih
    cases f with
    | leftJoin is on => exact hkeep
    | item it =>
      cases it with
      | derived q =>
        cases q with
        | unionAll _ _ _ => exact hkeep
        | mk iDist innerItems iFroms iFilter iGrp iOrd iOff iLim =>
          cases iDist with
          | true => exact hkeep
          | false =>
            cases iGrp with
            | some _ => exact hkeep
            | none =>
              cases iOrd with
              | cons _ _ => exact hkeep
              | nil =>
                cases iOff with
                | succ _ => exact hkeep
                | zero =>
                  simp only [edgeBindElideFroms]
                  split
                  · rename_i hnd
                    simp only [decide_eq_true_eq] at hnd
                    split
                    · rename_i hcond
                      have ⟨hcond1, hPost⟩ := Bool.and_eq_true _ _ |>.mp hcond
                      have ⟨hcond2, hGrp⟩ := Bool.and_eq_true _ _ |>.mp hcond1
                      have ⟨hcond3, hFilter⟩ := Bool.and_eq_true _ _ |>.mp hcond2
                      have ⟨_, hItems⟩ := Bool.and_eq_true _ _ |>.mp hcond3
                      have hsub : ∀ x ∈ wsgPrunedItems S.length (width pre) items filter grp post innerItems,
                          x ∈ innerItems := by
                        intro x hx
                        unfold wsgPrunedItems at hx
                        dsimp only at hx
                        split at hx
                        · exact List.mem_of_mem_take hx
                        · exact (List.mem_filter.mp hx).1
                      have ih := wsgEdgeBindElideFroms_sound db S d items filter grp ord off lim post
                        (pre ++ [.item (.derived (.mk false
                          (wsgPrunedItems S.length (width pre) items filter grp post innerItems)
                          iFroms iFilter none [] 0 iLim))])
                      have hstep := wsgEdgeBindElideStep_sound db S d items pre post filter grp ord off lim
                        innerItems (wsgPrunedItems S.length (width pre) items filter grp post innerItems)
                        iFroms iFilter iLim hnd hsub hItems hFilter hGrp hPost
                      exact ih.trans (by simpa [List.append_assoc] using hstep)
                    · exact hkeep
                  · exact hkeep
      | _ => exact hkeep

private theorem wsgEdgeBindElideSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (edgeBindElideSelect S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    exact wsgEdgeBindElideFroms_sound db S d items filter grp ord off lim froms []

/-- **`edgeBindElide_sound`**: pruning unreferenced columns from derived tables
at any position in a `FROM` list preserves `evalQuery db` unconditionally. -/
theorem edgeBindElide_sound (db : Tables α) (q : Query) :
    evalQuery db (edgeBindElide q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (wsgEdgeBindElideSelect_sound db) [] q

end EdgeBindElideSound

end CypherLean.Sql
