import CypherLean.Optimize.EagerGroupingWinSetOp
import CypherLean.Optimize.WinFrameTopN

/-!
# Certified AST-Level & Relational Rules for Eager Pre-Aggregation, Grouping Sets,
# Set-Op Semi/Anti-Joins, Window Merge/Frame Optimization, and `MATCH_RECOGNIZE`

Five formally verified, zero-`sorry` optimizations in `namespace CypherLean.Sql`:

1. **`eagerPreAggJoinSelect` (`agg.eager`)**:
   Concrete `Sql.Select` AST pass pushing partial `GROUP BY E.fk` into a derived subquery
   over `E` before joining `N` on `N.pk = E.fk` for decomposable aggregates
   (`COUNT(*)`, `COUNT`, `SUM`, `MIN`, `MAX`), with `eagerPreAggJoinSelect_sound` and
   `eagerPreAggJoinSelect_outputNames`.

2. **`groupingSetsPushHaving` (`agg.grouping-sets`)**:
   Formalizes `GROUPING SETS (S1, ..., Sk)` evaluation as `UNION ALL` of per-grouping-set
   `GROUP BY` queries (`groupingSets_expand_sound`) and proves pushing a `HAVING` predicate
   referencing only columns in `⋂ Si` down into `WHERE` preserves exact rows
   (`groupingSets_havingPushdown_sound`).

3. **`intersectExceptToSemiAnti` (`setop.intersect-except-join`)**:
   Concrete `Sql.Select` rewrites of `SELECT DISTINCT ... Q1 INTERSECT Q2` into an `EXISTS`
   semi-join with `IS NOT DISTINCT FROM` (`intersect_eq_semiJoin_sound`) and
   `SELECT DISTINCT ... Q1 EXCEPT Q2` into a `NOT EXISTS` anti-join
   (`except_eq_antiJoin_sound`), with exact list equality and set/bag corollaries.

4. **`windowMergeAndFrameOpt` (`win.merge`, `win.frame-optimize`)**:
   Formalizes multi-window evaluation over a list of `MultiWinSpec` `(partCols, orderCols,
   frame, winFn, winAlias)` and proves:
   - Merging two windows with identical `(partCols, orderCols)` into one shared partition+sort
     pass preserves exact outputs (`windowMerge_sound`).
   - Downgrading `RANGE` → `ROWS` under unique `orderCols` per partition and lowering
     `UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING` to full-partition `evalWindowAgg`
     preserves exact outputs (`windowFrameOpt_sound`).

5. **`matchRecognizeOptimize` (`win.row-pattern-optimize`)**:
   Formalizes `MATCH_RECOGNIZE (PARTITION BY pk ORDER BY ok MEASURES ... PATTERN ... DEFINE ...)`
   and proves:
   - Pushing a filter depending only on `pk` below `MATCH_RECOGNIZE` preserves exact matched
     rows (`matchRecognize_filterPushdown_sound`).
   - Pruning unreferenced `DEFINE` pattern variables not appearing in `PATTERN` or `MEASURES`
     preserves exact matched rows (`matchRecognize_pruneDefines_sound`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared List / `groupBy` / `uniqueBy` Lemmas -/

section SharedLemmas

private theorem ewso_filter_filter_comm {γ : Type} (p q : γ → Bool) :
    ∀ xs : List γ, (xs.filter p).filter q = (xs.filter q).filter p
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ewso_filter_filter_comm p q xs]

private theorem ewso_filter_of_imp {γ : Type} (p q : γ → Bool) :
    ∀ xs : List γ, (∀ x ∈ xs, q x = true → p x = true) →
      (xs.filter p).filter q = xs.filter q
  | [], _ => rfl
  | x :: xs, himp => by
    simp only [List.filter_cons]
    have ih := ewso_filter_of_imp p q xs (fun y hy => himp y (List.mem_cons_of_mem _ hy))
    cases hq : q x
    · cases hp : p x <;> simp [hq, ih]
    · have hp : p x = true := himp x (List.mem_cons_self ..) hq
      simp [hp, hq, ih]

private theorem ewso_filter_flatMap_const {β γ : Type} (f : β → List γ)
    (p : β → Bool) (q : γ → Bool) :
    ∀ xs : List β, (∀ x ∈ xs, ∀ y ∈ f x, q y = p x) →
      (xs.flatMap f).filter q = (xs.filter p).flatMap f
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, List.filter_append, List.filter_cons]
    have hx : ∀ y ∈ f x, q y = p x := h x (List.mem_cons_self ..)
    have ih := ewso_filter_flatMap_const f p q xs (fun x' hx' => h x' (List.mem_cons_of_mem _ hx'))
    cases hp : p x
    · have hnil : (f x).filter q = [] :=
        List.filter_eq_nil_iff.mpr fun y hy hqy => by rw [hx y hy, hp] at hqy; exact Bool.noConfusion hqy
      simp [hnil, ih]
    · have hall : (f x).filter q = f x :=
        List.filter_eq_self.mpr fun y hy => by rw [hx y hy, hp]
      simp [hall, ih]

private theorem ewso_flatMap_singleton {β γ : Type} (f : β → γ) :
    ∀ xs : List β, xs.flatMap (fun x => [f x]) = xs.map f
  | [] => rfl
  | _ :: xs => by simp [List.flatMap_cons, ewso_flatMap_singleton f xs]

/-- If predicate `p` is constant on every `key`-group, filtering before `groupBy` equals
filtering the resulting groups by their head element. -/
theorem groupBy_filter_of_key_invariant {γ κ : Type} [DecidableEq κ]
    (key : γ → κ) (p : γ → Bool) (hp : ∀ x y, key x = key y → p x = p y) :
    ∀ xs : List γ,
      groupBy key (xs.filter p) =
        (groupBy key xs).filter (fun g => match g with | [] => false | r :: _ => p r) := by
  suffices aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      groupBy key (xs.filter p) =
        (groupBy key xs).filter (fun g => match g with | [] => false | r :: _ => p r) from
    fun xs => aux xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons x xs' =>
      have hxs' : xs'.length ≤ m := Nat.le_of_succ_le_succ hlen
      have hrest_le : (xs'.filter (fun y => !decide (key y = key x))).length ≤ m :=
        Nat.le_trans (List.length_filter_le _ _) hxs'
      simp only [List.filter_cons]
      cases hpx : p x
      · -- p x = false: head group is dropped on RHS, and all y with key y = key x have p y = false
        simp only [Bool.false_eq_true, ↓reduceIte]
        conv => rhs; rw [groupBy]
        simp only [List.filter_cons, hpx]
        have hdrop : xs'.filter p = (xs'.filter (fun y => !decide (key y = key x))).filter p := by
          symm
          rw [ewso_filter_filter_comm]
          apply List.filter_eq_self.mpr
          intro y hy
          have hpy : p y = true := (List.mem_filter.mp hy).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro hkeq
          have := hp y x hkeq
          rw [hpx, hpy] at this
          exact Bool.noConfusion this
        rw [hdrop]
        exact ih _ hrest_le
      · -- p x = true: head group is kept on RHS, and all y with key y = key x have p y = true
        simp only [↓reduceIte]
        rw [groupBy, groupBy]
        simp only [List.filter_cons, hpx]
        congr 1
        · congr 1
          apply ewso_filter_of_imp
          intro y _ hkeq
          rw [hp y x (of_decide_eq_true hkeq), hpx]
        · rw [ewso_filter_filter_comm]
          exact ih _ hrest_le

/-- If every `l ∈ L` maps to a non-empty list `f l` whose elements all have key `kL l`,
grouping `L.flatMap f` by `kG` equals mapping `(·.flatMap f)` over `groupBy kL L`. -/
theorem groupBy_flatMap_const_key {β γ κ : Type} [DecidableEq κ]
    (f : β → List γ) (kL : β → κ) (kG : γ → κ) :
    ∀ L : List β,
      (∀ l ∈ L, f l ≠ [] ∧ ∀ g ∈ f l, kG g = kL l) →
      groupBy kG (L.flatMap f) = (groupBy kL L).map (fun gL => gL.flatMap f) := by
  suffices aux : ∀ (n : Nat) (L : List β), L.length ≤ n →
      (∀ l ∈ L, f l ≠ [] ∧ ∀ g ∈ f l, kG g = kL l) →
      groupBy kG (L.flatMap f) = (groupBy kL L).map (fun gL => gL.flatMap f) from
    fun L h => aux L.length L (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
    intro L hlen _
    cases L with
    | nil => simp [groupBy]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro L hlen hall
    cases L with
    | nil => simp [groupBy]
    | cons l ls =>
      have hls_le : ls.length ≤ m := Nat.le_of_succ_le_succ hlen
      have ⟨hl_ne, hl_k⟩ := hall l (List.mem_cons_self ..)
      cases hfl : f l with
      | nil => exact absurd hfl hl_ne
      | cons g0 gs =>
        have hg0 : kG g0 = kL l := hl_k g0 (by rw [hfl]; exact List.mem_cons_self ..)
        have hgs : ∀ g ∈ gs, kG g = kL l := fun g hg =>
          hl_k g (by rw [hfl]; exact List.mem_cons_of_mem _ hg)
        simp only [List.flatMap_cons, hfl, List.cons_append]
        rw [groupBy, groupBy]
        simp only [List.map_cons, List.flatMap_cons, hfl, List.cons_append, List.filter_append]
        have hgs_eq : gs.filter (fun y => decide (kG y = kG g0)) = gs :=
          List.filter_eq_self.mpr fun g hg => decide_eq_true (by rw [hgs g hg, hg0])
        have hgs_ne : gs.filter (fun y => !decide (kG y = kG g0)) = [] :=
          List.filter_eq_nil_iff.mpr fun g hg h => by
            rw [hgs g hg, hg0] at h; simp at h
        have hls_eq :
            (ls.flatMap f).filter (fun y => decide (kG y = kG g0)) =
              (ls.filter (fun l' => decide (kL l' = kL l))).flatMap f :=
          ewso_filter_flatMap_const f (fun l' => decide (kL l' = kL l))
            (fun y => decide (kG y = kG g0)) ls fun l' hl' y hy => by
              simp only [(hall l' (List.mem_cons_of_mem _ hl')).2 y hy, hg0]
        have hls_ne :
            (ls.flatMap f).filter (fun y => !decide (kG y = kG g0)) =
              (ls.filter (fun l' => !decide (kL l' = kL l))).flatMap f :=
          ewso_filter_flatMap_const f (fun l' => !decide (kL l' = kL l))
            (fun y => !decide (kG y = kG g0)) ls fun l' hl' y hy => by
              simp only [(hall l' (List.mem_cons_of_mem _ hl')).2 y hy, hg0]
        rw [hgs_eq, hgs_ne, hls_eq, hls_ne, List.nil_append]
        congr 1
        exact ih _ (Nat.le_trans (List.length_filter_le _ _) hls_le)
          (fun l' hl' => hall l' (List.mem_cons_of_mem _ (List.mem_filter.mp hl').1))

/-- `uniqueBy id` commutes with `List.filter` by exact list equality. -/
theorem ewso_uniqueBy_id_filter {β : Type} [DecidableEq β] (p : β → Bool) :
    ∀ xs : List β, uniqueBy id (xs.filter p) = (uniqueBy id xs).filter p
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons]
    cases hpx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, uniqueBy]
      rw [ewso_uniqueBy_id_filter p xs]
      split
      · rfl
      · simp [List.filter_cons, hpx]
    · simp only [↓reduceIte]
      have hany : (xs.filter p).any (fun y => decide (id y = id x)) =
          xs.any (fun y => decide (id y = id x)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_filter, id, decide_eq_true_eq]
        constructor
        · rintro ⟨y, ⟨hy, _⟩, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨hy, hpx⟩, rfl⟩
      simp only [uniqueBy, hany]
      split
      · exact ewso_uniqueBy_id_filter p xs
      · simp [List.filter_cons, hpx, ewso_uniqueBy_id_filter p xs]

end SharedLemmas

/-! ## Part 1: `eagerPreAggJoinSelect` (`agg.eager`) -/

section EagerPreAggJoinSelect

/-- Recognize a decomposable `AggFn` (`COUNT`, `SUM`, `MIN`, `MAX`). -/
def aggFnToDecomp? : AggFn → Option DecompAgg
  | .countStar => some .countStar
  | .count => some .count
  | .sum => some .sum
  | .min => some .min
  | .max => some .max
  | _ => none

/-- Classify a projection item in `SELECT N.gb..., agg(E.col) FROM N INNER JOIN E ...`:
either an `N`-side column `col lvl 0 c`, `COUNT(*)`, or a decomposable `agg(col lvl 1 c)`. -/
inductive EagerProjKind where
  | leftCol (col : String)
  | countStar
  | rightAgg (fn : DecompAgg) (col : String)
  deriving DecidableEq, Repr

/-- Match a single projection expression at query level `lvl`. -/
def matchEagerProjExpr (lvl : Nat) : Expr → Option EagerProjKind
  | .col l 0 c => if l == lvl then some (.leftCol c) else none
  | .countStar => some .countStar
  | .agg fn (.col l 1 c) =>
    if l == lvl then
      match aggFnToDecomp? fn with
      | some d => some (.rightAgg d c)
      | none => none
    else none
  | _ => none

/-- Match all projection items in a `SELECT` list. -/
def matchEagerProjItems (lvl : Nat) : List (Expr × String) → Option (List (EagerProjKind × String))
  | [] => some []
  | (e, alias) :: rest =>
    match matchEagerProjExpr lvl e, matchEagerProjItems lvl rest with
    | some k, some ks => some ((k, alias) :: ks)
    | _, _ => none

/-- Match a non-empty `GROUP BY` list referencing only `N` (position 0 at level `lvl`). -/
def matchLeftGroupByCols (lvl : Nat) : List Expr → Option (List String)
  | [] => some []
  | .col l 0 c :: rest =>
    if l == lvl then
      match matchLeftGroupByCols lvl rest with
      | some cs => some (c :: cs)
      | none => none
    else none
  | _ :: _ => none

/-- Match the equi-join predicate `N.pk = E.fk` (or `E.fk = N.pk`) at level `lvl`. -/
def matchEquiJoinPred (lvl : Nat) : Expr → Option (String × String)
  | .cmp .eq (.col l1 0 pk) (.col l2 1 fk) =>
    if l1 == lvl && l2 == lvl then some (pk, fk) else none
  | .cmp .eq (.col l1 1 fk) (.col l2 0 pk) =>
    if l1 == lvl && l2 == lvl then some (pk, fk) else none
  | _ => none

/-- Fresh partial-aggregate column name `"__p"`, `"__p_"`, `"__p__"`, ... (distinct from `"__fk"`). -/
def pColName (idx : Nat) : String :=
  "__p" ++ String.mk (List.replicate idx '_')

/-- Build the partial-aggregate projection items for the derived subquery over `E`. -/
def buildPreAggSubItems (lvl : Nat) (idx : Nat) :
    List (EagerProjKind × String) → List (Expr × String)
  | [] => []
  | (.leftCol _, _) :: rest => buildPreAggSubItems lvl (idx + 1) rest
  | (.countStar, _) :: rest =>
    (.countStar, pColName idx) :: buildPreAggSubItems lvl (idx + 1) rest
  | (.rightAgg fn col, _) :: rest =>
    (.agg fn.toAggFn (.col lvl 0 col), pColName idx) ::
      buildPreAggSubItems lvl (idx + 1) rest

/-- Build the outer rollup projection items referencing the derived subquery at position 1. -/
def buildEagerOuterItems (lvl : Nat) (idx : Nat) :
    List (EagerProjKind × String) → List (Expr × String)
  | [] => []
  | (.leftCol c, alias) :: rest =>
    (.col lvl 0 c, alias) :: buildEagerOuterItems lvl (idx + 1) rest
  | (.countStar, alias) :: rest =>
    (.agg .sum (.col lvl 1 (pColName idx)), alias) ::
      buildEagerOuterItems lvl (idx + 1) rest
  | (.rightAgg fn _, alias) :: rest =>
    (.agg fn.rollupFn (.col lvl 1 (pColName idx)), alias) ::
      buildEagerOuterItems lvl (idx + 1) rest

/-- Concrete `Sql.Select` AST pass for **Eager Partial Pre-Aggregation (`agg.eager`)**:
Rewrites
```sql
SELECT N.gb..., agg(E.col)
FROM N INNER JOIN E ON N.pk = E.fk
GROUP BY N.gb...
```
into
```sql
SELECT N.gb..., rollup(sub.__p_i)
FROM N INNER JOIN (
  SELECT E.fk AS __fk, agg(E.col) AS __p_i
  FROM E
  GROUP BY E.fk
) sub ON N.pk = sub.__fk
GROUP BY N.gb...
```
leaving non-matching queries unchanged. -/
def eagerPreAggJoinSelect (lvl : Nat) : Select → Select
  | q@(.mk dist items [.item (.table nTbl), .item (.table eTbl)] [joinPred] (some (g0 :: gs)) ord off lim) =>
    match matchEquiJoinPred lvl joinPred, matchLeftGroupByCols lvl (g0 :: gs),
          matchEagerProjItems lvl items with
    | some (pkCol, fkCol), some _, some projKinds =>
      let preAggSub : Select :=
        .mk false
          ((.col lvl 0 fkCol, "__fk") :: buildPreAggSubItems lvl 0 projKinds)
          [.item (.table eTbl)]
          []
          (some [.col lvl 0 fkCol])
          [] 0 none
      let outerItems := buildEagerOuterItems lvl 0 projKinds
      .mk dist outerItems
        [.item (.table nTbl), .item (.derived preAggSub)]
        [.cmp .eq (.col lvl 0 pkCol) (.col lvl 1 "__fk")]
        (some (g0 :: gs))
        ord off lim
    | _, _, _ => q
  | q => q

private theorem buildEagerOuterItems_names (lvl idx : Nat) :
    ∀ (ps : List (EagerProjKind × String)),
      (buildEagerOuterItems lvl idx ps).map Prod.snd = ps.map Prod.snd
  | [] => rfl
  | (.leftCol _, _) :: rest => by
    simp [buildEagerOuterItems, buildEagerOuterItems_names lvl (idx + 1) rest]
  | (.countStar, _) :: rest => by
    simp [buildEagerOuterItems, buildEagerOuterItems_names lvl (idx + 1) rest]
  | (.rightAgg _ _, _) :: rest => by
    simp [buildEagerOuterItems, buildEagerOuterItems_names lvl (idx + 1) rest]

private theorem matchEagerProjItems_names (lvl : Nat) :
    ∀ (items : List (Expr × String)) (ps : List (EagerProjKind × String)),
      matchEagerProjItems lvl items = some ps → ps.map Prod.snd = items.map Prod.snd
  | [], ps, h => by simp [matchEagerProjItems] at h; subst h; rfl
  | (e, a) :: rest, ps, h => by
    simp only [matchEagerProjItems] at h
    cases he : matchEagerProjExpr lvl e <;> rw [he] at h
    · cases h
    · cases hr : matchEagerProjItems lvl rest <;> rw [hr] at h
      · cases h
      · simp only [Option.some.injEq] at h
        subst h
        simp [matchEagerProjItems_names lvl rest _ hr]

/-- `eagerPreAggJoinSelect` preserves all output column names. -/
theorem eagerPreAggJoinSelect_outputNames (lvl : Nat) (q : Select) :
    (eagerPreAggJoinSelect lvl q).outputNames = q.outputNames := by
  unfold eagerPreAggJoinSelect
  split
  · rename_i dist items nTbl eTbl joinPred g0 gs ord off lim
    split
    · rename_i pkCol fkCol gbCols projKinds _ _ hproj
      simp only [Select.outputNames, buildEagerOuterItems_names]
      exact matchEagerProjItems_names lvl items projKinds hproj
    · rfl
  · rfl

section EagerPreAggProof
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ewso_lookupCol_append_self (S : Stack α) (lv : Level α) (pos : Nat) (c : String) :
    lookupCol (S ++ [lv]) S.length pos c =
      match lv[pos]? with | some r => r c | none => none := by
  unfold lookupCol
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self, List.getElem?_cons_zero]
  rfl

private theorem ewso_pColName_ne_fk (n : Nat) : pColName n ≠ "__fk" := by
  intro h
  have hd := congrArg String.data h
  simp [pColName, String.data_append] at hd

private theorem ewso_pColName_inj {a b : Nat} (h : pColName a = pColName b) : a = b := by
  have hd := congrArg (fun s => s.data.length) h
  simp [pColName, String.data_append] at hd
  exact hd

private theorem ewso_lookupCell_buildPreAgg_at (db : Tables α) (S : Stack α)
    (g : List (Row α)) (idx : Nat) :
    ∀ (ps : List (EagerProjKind × String)),
      (∀ (k : Nat) (a : String),
        ps[k]? = some (.countStar, a) →
        lookupCell (evalItems db (S ++ [[g.headD nullRow]]) (g.map fun r => [r])
          (buildPreAggSubItems S.length idx ps)) (pColName (idx + k)) =
            some (Scalar.ofNat g.length)) ∧
      (∀ (k : Nat) (fn : DecompAgg) (col a : String),
        ps[k]? = some (.rightAgg fn col, a) →
        lookupCell (evalItems db (S ++ [[g.headD nullRow]]) (g.map fun r => [r])
          (buildPreAggSubItems S.length idx ps)) (pColName (idx + k)) =
            aggCells fn.toAggFn (g.map fun r => r col))
  | [] => And.intro (fun _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
  | (kind, alias) :: rest => by
    have ih := ewso_lookupCell_buildPreAgg_at db S g (idx + 1) rest
    have ihC := ih.1
    have ihA := ih.2
    constructor
    · intro k a hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        simp [buildPreAggSubItems, evalItems, evalExpr, lookupCell]
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        have hidx : idx + (k' + 1) = (idx + 1) + k' := by omega
        rw [hidx]
        cases kind with
        | leftCol _ => exact ihC k' a hk
        | countStar =>
          simp only [buildPreAggSubItems, evalItems, lookupCell, List.find?_cons]
          have hne : (pColName idx == pColName (idx + 1 + k')) = false :=
            beq_false_of_ne (fun h => by have := ewso_pColName_inj h; omega)
          rw [hne]
          exact ihC k' a hk
        | rightAgg _ _ =>
          simp only [buildPreAggSubItems, evalItems, lookupCell, List.find?_cons]
          have hne : (pColName idx == pColName (idx + 1 + k')) = false :=
            beq_false_of_ne (fun h => by have := ewso_pColName_inj h; omega)
          rw [hne]
          exact ihC k' a hk
    · intro k fn col a hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        simp only [buildPreAggSubItems, evalItems, evalExpr, lookupCell, List.find?_cons,
          beq_self_eq_true, Nat.add_zero, List.dropLast_concat, List.map_map]
        congr 1
        apply List.map_congr_left
        intro r _
        simp [Function.comp, ewso_lookupCol_append_self]
      | succ k' =>
        simp only [List.getElem?_cons_succ] at hk
        have hidx : idx + (k' + 1) = (idx + 1) + k' := by omega
        rw [hidx]
        cases kind with
        | leftCol _ => exact ihA k' fn col a hk
        | countStar =>
          simp only [buildPreAggSubItems, evalItems, lookupCell, List.find?_cons]
          have hne : (pColName idx == pColName (idx + 1 + k')) = false :=
            beq_false_of_ne (fun h => by have := ewso_pColName_inj h; omega)
          rw [hne]
          exact ihA k' fn col a hk
        | rightAgg _ _ =>
          simp only [buildPreAggSubItems, evalItems, lookupCell, List.find?_cons]
          have hne : (pColName idx == pColName (idx + 1 + k')) = false :=
            beq_false_of_ne (fun h => by have := ewso_pColName_inj h; omega)
          rw [hne]
          exact ihA k' fn col a hk

private theorem ewso_matchEquiJoinPred_eval (db : Tables α) (S : Stack α)
    {joinPred : Expr} {pkCol fkCol : String}
    (hm : matchEquiJoinPred S.length joinPred = some (pkCol, fkCol))
    (rN rE : Row α) :
    isTrue (evalExpr db (S ++ [[rN, rE]]) [] joinPred) =
      isTrue (cmpCell .eq (rN pkCol) (rE fkCol)) := by
  unfold matchEquiJoinPred at hm
  split at hm
  · rename_i l1 pk l2 fk
    split at hm
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      simp [evalExpr, ewso_lookupCol_append_self]
    · cases hm
  · rename_i l1 fk l2 pk
    split at hm
    · rename_i heq
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩
      simp [evalExpr, ewso_lookupCol_append_self, cmpCell_eq_comm]
    · cases hm
  · cases hm

private theorem ewso_matchLeftGroupByCols_eval (db : Tables α) (S : Stack α) :
    ∀ (ks : List Expr) (cs : List String),
      matchLeftGroupByCols S.length ks = some cs →
      ∀ (rN rX : Row α),
        evalKeys db (S ++ [[rN, rX]]) ks = cs.map rN
  | [], cs, h, _, _ => by simp [matchLeftGroupByCols] at h; subst h; rfl
  | e :: rest, cs, h, rN, rX => by
    cases e with
    | col l p c =>
      cases p with
      | zero =>
        simp only [matchLeftGroupByCols] at h
        split at h
        · rename_i hl
          have hl' : l = S.length := beq_iff_eq.mp hl
          subst hl'
          cases hr : matchLeftGroupByCols S.length rest <;> rw [hr] at h
          · cases h
          · simp only [Option.some.injEq] at h
            subst h
            simp [evalKeys, evalExpr, ewso_lookupCol_append_self,
              ewso_matchLeftGroupByCols_eval db S rest _ hr rN rX]
        · cases h
      | succ _ => simp [matchLeftGroupByCols] at h
    | _ => simp [matchLeftGroupByCols] at h

private theorem ewso_evalFroms_two_tables (db : Tables α) (S : Stack α)
    (nTbl : String) (item2 : Item) (hnoDep : ∀ lv1 lv2, evalItem db S lv1 item2 = evalItem db S lv2 item2) :
    evalFroms db S [.item (.table nTbl), .item item2] [[]] =
      (db nTbl).flatMap fun rN => (evalItem db S [] item2).map fun rE => [rN, rE] := by
  simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.flatMap_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro rN _
  rw [hnoDep [rN] []]
  simp

private theorem ewso_groupBy_head_mem {γ κ : Type} [DecidableEq κ] (key : γ → κ) :
    ∀ {xs : List γ} {g : List γ} {r : γ} {rest : List γ},
      g ∈ groupBy key xs → g = r :: rest → r ∈ xs := by
  suffices aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      ∀ {g : List γ} {r : γ} {rest : List γ},
        g ∈ groupBy key xs → g = r :: rest → r ∈ xs from
    fun {xs} => aux xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen g r rest hg _
    cases xs with
    | nil => simp [groupBy] at hg
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen g r rest hg hgr
    cases xs with
    | nil => simp [groupBy] at hg
    | cons x xs' =>
      rw [groupBy] at hg
      rcases List.mem_cons.mp hg with rfl | htail
      · injection hgr with h1 _; subst h1; exact List.mem_cons_self ..
      · have hr := ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen)) htail hgr
        exact List.mem_cons_of_mem _ (List.mem_filter.mp hr).1

private theorem ewso_groupBy_mem_key_eq {γ κ : Type} [DecidableEq κ] (key : γ → κ) :
    ∀ {xs : List γ} {g : List γ} {r : γ} {rest : List γ},
      g ∈ groupBy key xs → g = r :: rest → ∀ y ∈ g, key y = key r := by
  suffices aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      ∀ {g : List γ} {r : γ} {rest : List γ},
        g ∈ groupBy key xs → g = r :: rest → ∀ y ∈ g, key y = key r from
    fun {xs} => aux xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen g r rest hg _
    cases xs with
    | nil => simp [groupBy] at hg
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen g r rest hg hgr y hy
    cases xs with
    | nil => simp [groupBy] at hg
    | cons x xs' =>
      rw [groupBy] at hg
      rcases List.mem_cons.mp hg with rfl | htail
      · injection hgr with h1 h2; subst h1
        rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact of_decide_eq_true (List.mem_filter.mp hy').2
      · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen)) htail hgr y hy

private theorem ewso_groupBy_eq_filter {γ κ : Type} [DecidableEq κ] (key : γ → κ) :
    ∀ {xs : List γ} {g : List γ} {r : γ} {rest : List γ},
      g ∈ groupBy key xs → g = r :: rest → g = xs.filter (fun y => decide (key y = key r)) := by
  suffices aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      ∀ {g : List γ} {r : γ} {rest : List γ},
        g ∈ groupBy key xs → g = r :: rest → g = xs.filter (fun y => decide (key y = key r)) from
    fun {xs} => aux xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen g r rest hg _
    cases xs with
    | nil => simp [groupBy] at hg
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen g r rest hg hgr
    cases xs with
    | nil => simp [groupBy] at hg
    | cons x xs' =>
      rw [groupBy] at hg
      rcases List.mem_cons.mp hg with rfl | htail
      · injection hgr with h1 _; subst h1
        simp [List.filter_cons]
      · have hne : key x ≠ key r := by
          have hr_in := ewso_groupBy_head_mem key htail hgr
          have hne' := (List.mem_filter.mp hr_in).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hne'
          exact Ne.symm hne'
        have ih_eq := ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen)) htail hgr
        rw [ih_eq, List.filter_cons, decide_eq_false hne]
        apply ewso_filter_of_imp
        intro y _ hy
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hkx
        exact hne (hkx.symm.trans (of_decide_eq_true hy))

private theorem ewso_groupBy_heads_nodup {γ κ : Type} [DecidableEq κ] (key : γ → κ) :
    ∀ xs : List γ,
      ((groupBy key xs).map fun g => g.head?.map key).Nodup := by
  suffices aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      ((groupBy key xs).map fun g => g.head?.map key).Nodup from
    fun xs => aux xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen
    cases xs with
    | nil => simp [groupBy]
    | cons x xs' =>
      rw [groupBy]
      simp only [List.map_cons, List.head?_cons, Option.map_some, List.nodup_cons]
      refine ⟨fun hmem => ?_,
        ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen))⟩
      obtain ⟨g, hg, hgk⟩ := List.mem_map.mp hmem
      cases hge : g with
      | nil => rw [hge] at hgk; cases hgk
      | cons r rest =>
        rw [hge] at hgk
        simp only [List.head?_cons, Option.map_some', Option.some.injEq] at hgk
        have hr_in := ewso_groupBy_head_mem key hg hge
        have hne := (List.mem_filter.mp hr_in).2
        simp [hgk] at hne

private theorem ewso_groupBy_nonempty {γ κ : Type} [DecidableEq κ] (key : γ → κ) :
    ∀ {xs : List γ} {g : List γ}, g ∈ groupBy key xs → g ≠ [] := by
  suffices aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      ∀ {g : List γ}, g ∈ groupBy key xs → g ≠ [] from
    fun {xs} => aux xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen g hg
    cases xs with
    | nil => simp [groupBy] at hg
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen g hg
    cases xs with
    | nil => simp [groupBy] at hg
    | cons x xs' =>
      rw [groupBy] at hg
      rcases List.mem_cons.mp hg with rfl | htail
      · exact List.cons_ne_nil _ _
      · exact ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen)) htail

private theorem ewso_groupBy_exists_mem {γ κ : Type} [DecidableEq κ] (key : γ → κ) :
    ∀ {xs : List γ} {x : γ}, x ∈ xs → ∃ g ∈ groupBy key xs, x ∈ g := by
  suffices aux : ∀ (n : Nat) (xs : List γ), xs.length ≤ n →
      ∀ {x : γ}, x ∈ xs → ∃ g ∈ groupBy key xs, x ∈ g from
    fun {xs} => aux xs.length xs (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro xs hlen x hx
    cases xs with
    | nil => cases hx
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro xs hlen x hx
    cases xs with
    | nil => cases hx
    | cons y ys =>
      rw [groupBy]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨_, List.mem_cons_self .., List.mem_cons_self ..⟩
      · by_cases hkeq : key x = key y
        · exact ⟨_, List.mem_cons_self ..,
            List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hx', decide_eq_true hkeq⟩)⟩
        · have hmem : x ∈ ys.filter (fun z => !decide (key z = key y)) :=
            List.mem_filter.mpr ⟨hx', by simp [hkeq]⟩
          obtain ⟨g, hg, hxg⟩ :=
            ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen)) hmem
          exact ⟨g, List.mem_cons_of_mem _ hg, hxg⟩

private theorem ewso_filter_nodup_singleton {γ κ : Type} [DecidableEq κ]
    (f : γ → κ) (k : κ) :
    ∀ {xs : List γ}, (xs.map f).Nodup → ∀ x ∈ xs, f x = k →
      xs.filter (fun y => decide (f y = k)) = [x]
  | [], _, _, h, _ => by cases h
  | a :: as, hnd, x, hx, hfx => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [hfx, decide_true, ↓reduceIte]
      congr 1
      apply List.filter_eq_nil_iff.mpr
      intro y hy hfy
      exact hnd.1 (List.mem_map.mpr ⟨y, hy, (of_decide_eq_true hfy).trans hfx.symm⟩)
    · have hne : f a ≠ k := fun h => hnd.1 (h ▸ hfx ▸ List.mem_map.mpr ⟨x, hmem, rfl⟩)
      simp only [decide_eq_false hne]
      exact ewso_filter_nodup_singleton f k hnd.2 x hmem hfx

/-- **Soundness of `eagerPreAggJoinSelect` (`agg.eager`)**:
Pushing partial `GROUP BY E.fk` into a derived subquery over `E` before joining `N`
produces the exact same result list as the original join-then-aggregate query. -/
theorem eagerPreAggJoinSelect_sound (laws : TwoPhaseAggLaws α)
    (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (eagerPreAggJoinSelect S.length q) = evalSelect db S q := by
  unfold eagerPreAggJoinSelect
  split
  · rename_i dist' items' nTbl eTbl joinPred g0 gs ord' off' lim'
    split
    · rename_i pkCol fkCol gbCols projKinds hjoin hgb hproj
      simp only [evalSelect]
      suffices hout :
          ((groupBy (fun lv => evalKeys db (S ++ [lv]) (g0 :: gs))
              ((evalFroms db S
                [.item (.table nTbl),
                 .item (.derived (.mk false
                   ((.col S.length 0 fkCol, "__fk") :: buildPreAggSubItems S.length 0 projKinds)
                   [.item (.table eTbl)] [] (some [.col S.length 0 fkCol]) [] 0 none))] [[]]).filter
                fun lv => holdsAll db (S ++ [lv]) [.cmp .eq (.col S.length 0 pkCol) (.col S.length 1 "__fk")])).map
              fun g => (g.headD [], g)).map
            (fun p => evalItems db (S ++ [p.1]) p.2 (buildEagerOuterItems S.length 0 projKinds)) =
          ((groupBy (fun lv => evalKeys db (S ++ [lv]) (g0 :: gs))
              ((evalFroms db S [.item (.table nTbl), .item (.table eTbl)] [[]]).filter
                fun lv => holdsAll db (S ++ [lv]) [joinPred])).map
              fun g => (g.headD [], g)).map
            (fun p => evalItems db (S ++ [p.1]) p.2 items') by
        rw [hout]
      -- Define key helper objects
      let preAggSub : Select :=
        .mk false
          ((.col S.length 0 fkCol, "__fk") :: buildPreAggSubItems S.length 0 projKinds)
          [.item (.table eTbl)] [] (some [.col S.length 0 fkCol]) [] 0 none
      let preAggRows : List (Row α) := (evalSelect db S preAggSub).map lookupCell
      let matchesE (rN : Row α) : List (Row α) :=
        (db eTbl).filter fun rE => isTrue (cmpCell .eq (rN pkCol) (rE fkCol))
      let mkSubOutRow (g : List (Row α)) : OutRow α :=
        evalItems db (S ++ [[g.headD nullRow]]) (g.map fun r => [r])
          ((.col S.length 0 fkCol, "__fk") :: buildPreAggSubItems S.length 0 projKinds)
      -- Step 1: Characterize `preAggRows` in terms of `groupBy (fun rE => rE fkCol) (db eTbl)`
      have hsub_groups :
          groupBy (fun lv => evalKeys db (S ++ [lv]) [.col S.length 0 fkCol])
            ((db eTbl).map fun rE => [rE]) =
          (groupBy (fun rE => rE fkCol) (db eTbl)).map (fun g => g.map fun rE => [rE]) := by
        have hmap : ((db eTbl).map fun rE => [rE]) = (db eTbl).flatMap (fun rE => [[rE]]) := by
          induction (db eTbl) with
          | nil => rfl
          | cons r rs ih => simp [ih]
        rw [hmap]
        have := groupBy_flatMap_const_key (fun rE => [[rE]]) (fun rE => [rE fkCol])
          (fun lv => evalKeys db (S ++ [lv]) [.col S.length 0 fkCol]) (db eTbl)
          (fun rE _ => ⟨List.cons_ne_nil _ _, fun lv hlv => by
            simp only [List.mem_singleton] at hlv; subst hlv
            simp [evalKeys, evalExpr, ewso_lookupCol_append_self]⟩)
        rw [this]
        have hgb_eq : groupBy (fun rE => [rE fkCol]) (db eTbl) =
            groupBy (fun rE => rE fkCol) (db eTbl) := by
          suffices ∀ (n : Nat) (xs : List (Row α)), xs.length ≤ n →
              groupBy (fun rE => [rE fkCol]) xs = groupBy (fun rE => rE fkCol) xs from
            this (db eTbl).length (db eTbl) (Nat.le_refl _)
          intro n
          induction n with
          | zero =>
            intro xs hlen; cases xs with | nil => simp [groupBy] | cons _ _ => simp at hlen
          | succ m ih =>
            intro xs hlen; cases xs with
            | nil => simp [groupBy]
            | cons x xs' =>
              rw [groupBy, groupBy]
              simp only [List.cons.injEq, and_true]
              refine ⟨by simp, ?_⟩
              exact ih _ (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_succ_le_succ hlen))
        rw [hgb_eq]
        apply List.map_congr_left
        intro g _
        exact ewso_flatMap_singleton (fun rE => [rE]) g
      have hpreAggRows :
          preAggRows = (groupBy (fun rE => rE fkCol) (db eTbl)).map (fun g => lookupCell (mkSubOutRow g)) := by
        have hft : ∀ xs : List (Level α), xs.filter (fun _ => true) = xs :=
          fun xs => List.filter_eq_self.mpr (fun _ _ => rfl)
        simp only [preAggRows, preAggSub, evalSelect, orderRows_nil, window, List.drop_zero,
          evalFroms, evalItem, holdsAll, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.nil_append, hft, Bool.false_eq_true, ↓reduceIte, List.map_map]
        have hstep1 :
            ((groupBy (fun lv => evalKeys db (S ++ [lv]) [.col S.length 0 fkCol])
              ((db eTbl).map fun rE => [rE])).map
              (lookupCell ∘ (fun p => evalItems db (S ++ [p.1]) p.2
                ((.col S.length 0 fkCol, "__fk") :: buildPreAggSubItems S.length 0 projKinds)) ∘
                (fun g => (g.headD [], g)))) =
            (groupBy (fun rE => rE fkCol) (db eTbl)).map (fun g => lookupCell (mkSubOutRow g)) := by
          rw [hsub_groups, List.map_map]
          apply List.map_congr_left
          intro g hg
          have hne := ewso_groupBy_nonempty (fun (rE : Row α) => rE fkCol) hg
          cases g with
          | nil => exact absurd rfl hne
          | cons r0 rest => rfl
        simpa only [Function.comp_def, id] using hstep1
      -- Step 2: For any `rN`, filtering `preAggRows` by `N.pk = __fk` gives `[]` if `matchesE rN = []`
      -- and `[lookupCell (mkSubOutRow (matchesE rN))]` otherwise!
      have hpre_fk : ∀ g ∈ groupBy (fun rE => rE fkCol) (db eTbl),
          lookupCell (mkSubOutRow g) "__fk" = (g.headD nullRow) fkCol := by
        intro g _
        simp [mkSubOutRow, evalItems, evalExpr, lookupCell, ewso_lookupCol_append_self]
      have hpre_filter : ∀ rN : Row α,
          preAggRows.filter (fun rP => isTrue (cmpCell .eq (rN pkCol) (rP "__fk"))) =
            if (matchesE rN).isEmpty then [] else [lookupCell (mkSubOutRow (matchesE rN))] := by
        intro rN
        cases hpk : rN pkCol with
        | none =>
          have hm_nil : matchesE rN = [] := by
            simp [matchesE, hpk, cmpCell, isTrue, truthOf]
          simp only [hm_nil, List.isEmpty_nil, ↓reduceIte]
          apply List.filter_eq_nil_iff.mpr
          intro rP _ h
          simp [cmpCell, isTrue, truthOf] at h
        | some x =>
          have hm_eq : matchesE rN = (db eTbl).filter (fun rE => decide (rE fkCol = some x)) := by
            simp only [matchesE, hpk]
            apply List.filter_congr
            intro rE _
            apply Bool.eq_iff_iff.mpr
            rw [isTrue_cmpCell_eq_iff, decide_eq_true_eq]
            constructor
            · rintro ⟨v, hv1, hv2⟩; cases hv1; exact hv2
            · intro h; exact ⟨x, rfl, h⟩
          have hpred_eq : ∀ rP ∈ preAggRows,
              isTrue (cmpCell .eq (some x) (rP "__fk")) = decide (rP "__fk" = some x) := by
            intro rP _
            apply Bool.eq_iff_iff.mpr
            rw [isTrue_cmpCell_eq_iff, decide_eq_true_eq]
            constructor
            · rintro ⟨v, hv1, hv2⟩; cases hv1; exact hv2
            · intro h; exact ⟨x, rfl, h⟩
          rw [List.filter_congr (fun rP hrP => hpred_eq rP hrP)]
          split
          · rename_i hemp
            apply List.filter_eq_nil_iff.mpr
            intro rP hrP hpx
            rw [hpreAggRows] at hrP
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hrP
            have hne := ewso_groupBy_nonempty (fun (rE : Row α) => rE fkCol) hg
            cases hge : g with
            | nil => exact absurd hge hne
            | cons r0 rest =>
              have hfk : r0 fkCol = some x := by
                have h1 := hpre_fk g hg
                have h2 := of_decide_eq_true hpx
                rw [h1, hge] at h2
                simpa using h2
              have hr0_mem : r0 ∈ db eTbl := ewso_groupBy_head_mem (fun rE => rE fkCol) hg hge
              have hr0_m : r0 ∈ matchesE rN := by
                rw [hm_eq]; exact List.mem_filter.mpr ⟨hr0_mem, decide_eq_true hfk⟩
              rw [List.isEmpty_iff.mp hemp] at hr0_m
              cases hr0_m
          · rename_i hne
            have hm_ne : matchesE rN ≠ [] := fun h => hne (by simp [h])
            cases hm_c : matchesE rN with
            | nil => exact absurd hm_c hm_ne
            | cons r0 _ =>
              have hr0_m : r0 ∈ matchesE rN := by rw [hm_c]; exact List.mem_cons_self ..
              rw [hm_eq] at hr0_m
              have hr0_e : r0 ∈ db eTbl := (List.mem_filter.mp hr0_m).1
              have hr0_fk : r0 fkCol = some x := of_decide_eq_true (List.mem_filter.mp hr0_m).2
              obtain ⟨g, hg, hr0_g⟩ := ewso_groupBy_exists_mem (fun rE => rE fkCol) hr0_e
              have hg_ne := ewso_groupBy_nonempty (fun (rE : Row α) => rE fkCol) hg
              cases hge : g with
              | nil => exact absurd hge hg_ne
              | cons r1 rest =>
                have hr1_fk : r1 fkCol = some x := by
                  have hkey := ewso_groupBy_mem_key_eq (fun rE => rE fkCol) hg hge r0 hr0_g
                  exact hkey.symm.trans hr0_fk
                have hg_eq_m : g = matchesE rN := by
                  rw [hm_eq, ← hr1_fk]
                  exact ewso_groupBy_eq_filter (fun rE => rE fkCol) hg hge
                have hmem_pre : lookupCell (mkSubOutRow (matchesE rN)) ∈ preAggRows := by
                  rw [hpreAggRows]
                  exact List.mem_map.mpr ⟨g, hg, by rw [hg_eq_m]⟩
                have hfk_val : lookupCell (mkSubOutRow (matchesE rN)) "__fk" = some x := by
                  rw [← hg_eq_m, hpre_fk g hg, hge]; exact hr1_fk
                have hnd : (preAggRows.map (fun rP => some (rP "__fk"))).Nodup := by
                  rw [hpreAggRows, List.map_map]
                  have hmap_eq :
                      ((groupBy (fun rE => rE fkCol) (db eTbl)).map
                        (fun g => some (lookupCell (mkSubOutRow g) "__fk"))) =
                      (groupBy (fun rE => rE fkCol) (db eTbl)).map
                        (fun g => g.head?.map (fun r => r fkCol)) := by
                    apply List.map_congr_left
                    intro g' hg'
                    have hne' := ewso_groupBy_nonempty (fun (rE : Row α) => rE fkCol) hg'
                    cases hge' : g' with
                    | nil => exact absurd hge' hne'
                    | cons r' _ =>
                      have h1 := hpre_fk g' hg'
                      rw [hge'] at h1
                      simp [h1]
                  rw [show (fun g => some (lookupCell (mkSubOutRow g) "__fk")) =
                      (fun rP => some (rP "__fk")) ∘ (fun g => lookupCell (mkSubOutRow g)) from rfl] at hmap_eq
                  rw [hmap_eq]
                  exact ewso_groupBy_heads_nodup (fun (rE : Row α) => rE fkCol) (db eTbl)
                have hnd' : (preAggRows.map (fun rP => rP "__fk")).Nodup := by
                  have nodup_of_map_some : ∀ xs : List (Option α), (xs.map some).Nodup → xs.Nodup := by
                    intro xs
                    induction xs with
                    | nil => intro _; exact .nil
                    | cons a as ih =>
                      intro h
                      simp only [List.map_cons, List.nodup_cons] at h
                      exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map.mpr ⟨a, ha, rfl⟩), ih h.2⟩
                  exact nodup_of_map_some _ (by simpa [List.map_map] using hnd)
                rw [← hm_c]
                exact ewso_filter_nodup_singleton (fun rP => rP "__fk") (some x) hnd' _ hmem_pre hfk_val
      -- Step 3: Rewrite both `kept` lists in terms of `L' := (db nTbl).filter (fun rN => !(matchesE rN).isEmpty)`
      let L' := (db nTbl).filter (fun rN => !(matchesE rN).isEmpty)
      have hkept_orig :
          ((evalFroms db S [.item (.table nTbl), .item (.table eTbl)] [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) [joinPred]) =
          L'.flatMap (fun rN => (matchesE rN).map fun rE => [rN, rE]) := by
        rw [ewso_evalFroms_two_tables db S nTbl (.table eTbl) (fun _ _ => rfl)]
        simp only [evalItem, List.filter_flatMap]
        have h1 : ∀ xs : List (Row α),
            xs.flatMap (fun rN =>
              ((db eTbl).map fun rE => [rN, rE]).filter (fun lv => holdsAll db (S ++ [lv]) [joinPred])) =
            (xs.filter (fun rN => !(matchesE rN).isEmpty)).flatMap
              (fun rN => (matchesE rN).map fun rE => [rN, rE]) := by
          intro xs
          induction xs with
          | nil => rfl
          | cons rN rest ih =>
            simp only [List.flatMap_cons, List.filter_cons, ih]
            have hstep :
                ((db eTbl).map fun rE => [rN, rE]).filter (fun lv => holdsAll db (S ++ [lv]) [joinPred]) =
                  (matchesE rN).map fun rE => [rN, rE] := by
              rw [List.filter_map]
              congr 1
              apply List.filter_congr
              intro rE _
              simp only [Function.comp, holdsAll, Bool.and_true]
              exact ewso_matchEquiJoinPred_eval db S hjoin rN rE
            rw [hstep]
            cases hne : (matchesE rN).isEmpty
            · simp
            · rw [List.isEmpty_iff.mp hne]; simp
        exact h1 (db nTbl)
      have hkept_new :
          ((evalFroms db S [.item (.table nTbl), .item (.derived preAggSub)] [[]]).filter
            fun lv => holdsAll db (S ++ [lv]) [.cmp .eq (.col S.length 0 pkCol) (.col S.length 1 "__fk")]) =
          L'.flatMap (fun rN => [[rN, lookupCell (mkSubOutRow (matchesE rN))]]) := by
        rw [ewso_evalFroms_two_tables db S nTbl (.derived preAggSub) (fun _ _ => rfl)]
        simp only [evalItem, List.filter_flatMap]
        have h1 : ∀ xs : List (Row α),
            xs.flatMap (fun rN =>
              (preAggRows.map fun rP => [rN, rP]).filter
                (fun lv => holdsAll db (S ++ [lv]) [.cmp .eq (.col S.length 0 pkCol) (.col S.length 1 "__fk")])) =
            (xs.filter (fun rN => !(matchesE rN).isEmpty)).flatMap
              (fun rN => [[rN, lookupCell (mkSubOutRow (matchesE rN))]]) := by
          intro xs
          induction xs with
          | nil => rfl
          | cons rN rest ih =>
            simp only [List.flatMap_cons, List.filter_cons, ih]
            have hstep :
                (preAggRows.map fun rP => [rN, rP]).filter
                  (fun lv => holdsAll db (S ++ [lv]) [.cmp .eq (.col S.length 0 pkCol) (.col S.length 1 "__fk")]) =
                (preAggRows.filter (fun rP => isTrue (cmpCell .eq (rN pkCol) (rP "__fk")))).map
                  fun rP => [rN, rP] := by
              rw [List.filter_map]
              congr 1
              apply List.filter_congr
              intro rP _
              simp [Function.comp, holdsAll, evalExpr, ewso_lookupCol_append_self]
            rw [hstep, hpre_filter rN]
            cases hne : (matchesE rN).isEmpty
            · simp
            · simp
        exact h1 (db nTbl)
      -- Step 4: Both `groupBy` calls align 1-to-1 with `groupBy (fun rN => gbCols.map rN) L'`
      rw [hkept_orig, hkept_new]
      have hgb_orig :
          groupBy (fun lv => evalKeys db (S ++ [lv]) (g0 :: gs))
            (L'.flatMap fun rN => (matchesE rN).map fun rE => [rN, rE]) =
          (groupBy (fun rN => gbCols.map rN) L').map
            (fun gL => gL.flatMap fun rN => (matchesE rN).map fun rE => [rN, rE]) := by
        apply groupBy_flatMap_const_key
        intro rN hrN
        have hne : matchesE rN ≠ [] := by
          have := (List.mem_filter.mp hrN).2
          intro h; rw [h] at this; simp at this
        refine ⟨by intro h; exact hne (List.map_eq_nil_iff.mp h), fun lv hlv => ?_⟩
        obtain ⟨rE, _, rfl⟩ := List.mem_map.mp hlv
        exact ewso_matchLeftGroupByCols_eval db S (g0 :: gs) gbCols hgb rN rE
      have hgb_new :
          groupBy (fun lv => evalKeys db (S ++ [lv]) (g0 :: gs))
            (L'.flatMap fun rN => [[rN, lookupCell (mkSubOutRow (matchesE rN))]]) =
          (groupBy (fun rN => gbCols.map rN) L').map
            (fun gL => gL.flatMap fun rN => [[rN, lookupCell (mkSubOutRow (matchesE rN))]]) := by
        apply groupBy_flatMap_const_key
        intro rN _
        refine ⟨List.cons_ne_nil _ _, fun lv hlv => ?_⟩
        simp only [List.mem_singleton] at hlv; subst hlv
        exact ewso_matchLeftGroupByCols_eval db S (g0 :: gs) gbCols hgb rN _
      rw [hgb_orig, hgb_new, List.map_map, List.map_map, List.map_map, List.map_map]
      apply List.map_congr_left
      intro gL hgL
      have hgL_ne : gL ≠ [] := ewso_groupBy_nonempty (fun rN => gbCols.map rN) hgL
      cases hgeL : gL with
      | nil => exact absurd hgeL hgL_ne
      | cons rN0 restL =>
        -- Head of both groups has `rN0` at position 0!
        have hrN0_L' : rN0 ∈ L' := ewso_groupBy_head_mem (fun rN => gbCols.map rN) hgL hgeL
        have hm0_ne : matchesE rN0 ≠ [] := by
          have := (List.mem_filter.mp hrN0_L').2
          intro h; rw [h] at this; simp at this
        cases hm0_c : matchesE rN0 with
        | nil => exact absurd hm0_c hm0_ne
        | cons rE0 restE0 =>
          simp only [Function.comp, List.flatMap_cons, hm0_c, List.map_cons, List.cons_append,
            List.headD_cons]
          -- Prove `evalItems` agrees item-by-item for all `projKinds`
          have hitems_eq :
              ∀ (idx : Nat) (its : List (Expr × String)) (ps : List (EagerProjKind × String)),
                matchEagerProjItems S.length its = some ps →
                (∀ k a, ps[k]? = some (.countStar, a) →
                  ∀ rN ∈ (rN0 :: restL),
                    lookupCell (mkSubOutRow (matchesE rN)) (pColName (idx + k)) =
                      some (Scalar.ofNat (matchesE rN).length)) →
                (∀ k fn col a, ps[k]? = some (.rightAgg fn col, a) →
                  ∀ rN ∈ (rN0 :: restL),
                    lookupCell (mkSubOutRow (matchesE rN)) (pColName (idx + k)) =
                      aggCells fn.toAggFn ((matchesE rN).map fun rE => rE col)) →
                evalItems db (S ++ [[rN0, lookupCell (mkSubOutRow (rE0 :: restE0))]])
                  ([rN0, lookupCell (mkSubOutRow (rE0 :: restE0))] ::
                    restL.flatMap fun rN => [[rN, lookupCell (mkSubOutRow (matchesE rN))]])
                  (buildEagerOuterItems S.length idx ps) =
                evalItems db (S ++ [[rN0, rE0]])
                  ([rN0, rE0] :: (restE0.map (fun rE => [rN0, rE]) ++
                    restL.flatMap fun rN => (matchesE rN).map fun rE => [rN, rE]))
                  its := by
            intro idx its
            induction its generalizing idx with
            | nil =>
              intro ps hps _ _
              simp [matchEagerProjItems] at hps; subst hps; rfl
            | cons item restIts ih =>
              rcases item with ⟨e, alias⟩
              intro ps hps hC hA
              simp only [matchEagerProjItems] at hps
              cases he : matchEagerProjExpr S.length e <;> rw [he] at hps
              · cases hps
              · cases hr : matchEagerProjItems S.length restIts <;> rw [hr] at hps
                · cases hps
                · simp only [Option.some.injEq] at hps
                  subst hps
                  rename_i kind restPs
                  have hC' : ∀ k a, restPs[k]? = some (.countStar, a) →
                      ∀ rN ∈ (rN0 :: restL),
                        lookupCell (mkSubOutRow (matchesE rN)) (pColName (idx + 1 + k)) =
                          some (Scalar.ofNat (matchesE rN).length) := by
                    intro k a hk rN hrN
                    have := hC (k + 1) a (by simpa using hk) rN hrN
                    rwa [show idx + (k + 1) = idx + 1 + k by omega] at this
                  have hA' : ∀ k fn col a, restPs[k]? = some (.rightAgg fn col, a) →
                      ∀ rN ∈ (rN0 :: restL),
                        lookupCell (mkSubOutRow (matchesE rN)) (pColName (idx + 1 + k)) =
                          aggCells fn.toAggFn ((matchesE rN).map fun rE => rE col) := by
                    intro k fn col a hk rN hrN
                    have := hA (k + 1) fn col a (by simpa using hk) rN hrN
                    rwa [show idx + (k + 1) = idx + 1 + k by omega] at this
                  have htail := ih (idx + 1) restPs hr hC' hA'
                  -- Helper: rewrite the group lists cleanly as `(rN0 :: restL).flatMap ...`
                  have hgrp_new :
                      ([rN0, lookupCell (mkSubOutRow (rE0 :: restE0))] ::
                        restL.flatMap fun rN => [[rN, lookupCell (mkSubOutRow (matchesE rN))]]) =
                      (rN0 :: restL).map (fun rN => [rN, lookupCell (mkSubOutRow (matchesE rN))]) := by
                    simp only [List.map_cons, hm0_c, List.cons.injEq, true_and]
                    exact ewso_flatMap_singleton (fun rN => [rN, lookupCell (mkSubOutRow (matchesE rN))]) restL
                  have hgrp_orig :
                      ([rN0, rE0] :: (restE0.map (fun rE => [rN0, rE]) ++
                        restL.flatMap fun rN => (matchesE rN).map fun rE => [rN, rE])) =
                      (rN0 :: restL).flatMap (fun rN => (matchesE rN).map fun rE => [rN, rE]) := by
                    simp [List.flatMap_cons, hm0_c]
                  cases kind with
                  | leftCol c =>
                    cases e with
                    | col l p col =>
                      cases p with
                      | succ _ => simp [matchEagerProjExpr] at he
                      | zero =>
                        simp only [matchEagerProjExpr] at he
                        split at he
                        · rename_i hl
                          have hl' : l = S.length := beq_iff_eq.mp hl
                          subst hl'
                          simp only [Option.some.injEq, EagerProjKind.leftCol.injEq] at he
                          subst he
                          simp only [buildEagerOuterItems, evalItems, evalExpr,
                            ewso_lookupCol_append_self, List.getElem?_cons_zero, htail]
                        · cases he
                    | countStar => simp [matchEagerProjExpr] at he
                    | agg afn a =>
                      cases a with
                      | col l p _ =>
                        cases p with
                        | zero => simp [matchEagerProjExpr] at he
                        | succ p' =>
                          cases p' with
                          | succ _ => simp [matchEagerProjExpr] at he
                          | zero =>
                            simp only [matchEagerProjExpr] at he
                            split at he
                            · cases hfn : aggFnToDecomp? afn <;> simp [hfn] at he
                            · cases he
                      | _ => simp [matchEagerProjExpr] at he
                    | _ => simp [matchEagerProjExpr] at he
                  | countStar =>
                    cases e with
                    | countStar =>
                      simp only [buildEagerOuterItems, evalItems, evalExpr,
                        List.dropLast_concat, htail]
                      congr 1; congr 1
                      rw [hgrp_new, hgrp_orig, List.map_map]
                      have hmap_len :
                          ((rN0 :: restL).map (fun rN =>
                            lookupCol (S ++ [[rN, lookupCell (mkSubOutRow (matchesE rN))]])
                              S.length 1 (pColName idx))) =
                          ((rN0 :: restL).map (fun rN => (matchesE rN).length)).map
                            (fun n => some (Scalar.ofNat (α := α) n)) := by
                        rw [List.map_map]
                        apply List.map_congr_left
                        intro rN hrN
                        simp only [Function.comp, ewso_lookupCol_append_self]
                        have h0 := hC 0 alias rfl rN hrN
                        simpa [Nat.add_zero] using h0
                      change aggCells .sum
                        ((rN0 :: restL).map (fun rN =>
                          lookupCol (S ++ [[rN, lookupCell (mkSubOutRow (matchesE rN))]])
                            S.length 1 (pColName idx))) = _
                      rw [hmap_len, laws.sum_ofNat]
                      congr 1; congr 1
                      simp [List.length_flatMap, List.map_map, Function.comp_def]
                    | col l p c =>
                      cases p with
                      | zero => simp only [matchEagerProjExpr] at he; split at he <;> cases he
                      | succ _ => simp [matchEagerProjExpr] at he
                    | agg fn a =>
                      cases a with
                      | col l p c =>
                        cases p with
                        | zero => simp [matchEagerProjExpr] at he
                        | succ p' =>
                          cases p' with
                          | succ _ => simp [matchEagerProjExpr] at he
                          | zero =>
                            simp only [matchEagerProjExpr] at he
                            split at he
                            · cases hfn : aggFnToDecomp? fn <;> simp [hfn] at he
                            · cases he
                      | _ => simp [matchEagerProjExpr] at he
                    | _ => simp [matchEagerProjExpr] at he
                  | rightAgg fn col =>
                    cases e with
                    | agg afn a =>
                      cases a with
                      | col l p c =>
                        cases p with
                        | zero => simp [matchEagerProjExpr] at he
                        | succ p' =>
                          cases p' with
                          | succ _ => simp [matchEagerProjExpr] at he
                          | zero =>
                            simp only [matchEagerProjExpr] at he
                            split at he
                            · rename_i hl
                              have hl' : l = S.length := beq_iff_eq.mp hl
                              subst hl'
                              cases hfn : aggFnToDecomp? afn with
                              | none => simp [hfn] at he
                              | some d =>
                                simp only [hfn, Option.some.injEq, EagerProjKind.rightAgg.injEq] at he
                                rcases he with ⟨rfl, rfl⟩
                                have hafn : afn = d.toAggFn := by
                                  cases afn <;> simp [aggFnToDecomp?] at hfn <;> subst hfn <;> rfl
                                subst hafn
                                simp only [buildEagerOuterItems, evalItems, evalExpr,
                                  List.dropLast_concat, htail]
                                congr 1; congr 1
                                rw [hgrp_new, hgrp_orig]
                                have hlhs :
                                    (((rN0 :: restL).map (fun rN => [rN, lookupCell (mkSubOutRow (matchesE rN))])).map
                                      (fun lv => lookupCol (S ++ [lv]) S.length 1 (pColName idx))) =
                                    ((rN0 :: restL).map fun rN => (matchesE rN).map fun rE => rE c).map
                                      (aggCells d.toAggFn) := by
                                  rw [List.map_map, List.map_map]
                                  apply List.map_congr_left
                                  intro rN hrN
                                  simp only [Function.comp, ewso_lookupCol_append_self]
                                  have h0 := hA 0 d c alias rfl rN hrN
                                  simpa [Nat.add_zero] using h0
                                have hrhs :
                                    (((rN0 :: restL).flatMap (fun rN => (matchesE rN).map fun rE => [rN, rE])).map
                                      (fun lv => lookupCol (S ++ [lv]) S.length (0 + 1) c)) =
                                    ((rN0 :: restL).map fun rN => (matchesE rN).map fun rE => rE c).flatten := by
                                  rw [List.map_flatMap, List.flatMap_def]
                                  congr 1
                                  apply List.map_congr_left
                                  intro rN _
                                  rw [List.map_map]
                                  apply List.map_congr_left
                                  intro rE _
                                  simp [Function.comp, ewso_lookupCol_append_self]
                                rw [hlhs, hrhs]
                                exact decompAgg_rollup_flatten laws d _
                            · cases he
                      | _ => simp [matchEagerProjExpr] at he
                    | col l p c =>
                      cases p with
                      | zero => simp only [matchEagerProjExpr] at he; split at he <;> cases he
                      | succ _ => simp [matchEagerProjExpr] at he
                    | _ => simp [matchEagerProjExpr] at he
          -- Instantiate `hitems_eq` at `idx = 0` using `ewso_lookupCell_buildPreAgg_at`
          apply hitems_eq 0 items' projKinds hproj
          · intro k a hk rN _
            have hC := (ewso_lookupCell_buildPreAgg_at db S (matchesE rN) 0 projKinds).1
            have hne : ("__fk" == pColName (0 + k)) = false :=
              beq_false_of_ne (Ne.symm (ewso_pColName_ne_fk (0 + k)))
            simp only [mkSubOutRow, evalItems, lookupCell, List.find?_cons, hne]
            exact hC k a hk
          · intro k fn col a hk rN _
            have hA := (ewso_lookupCell_buildPreAgg_at db S (matchesE rN) 0 projKinds).2
            have hne : ("__fk" == pColName (0 + k)) = false :=
              beq_false_of_ne (Ne.symm (ewso_pColName_ne_fk (0 + k)))
            simp only [mkSubOutRow, evalItems, lookupCell, List.find?_cons, hne]
            exact hA k fn col a hk
    · rfl
  · rfl

end EagerPreAggProof

end EagerPreAggJoinSelect

/-! ## Part 2: `groupingSetsPushHaving` (`agg.grouping-sets`) -/

section GroupingSetsPushHaving

/-- Specification of a `GROUPING SETS` query with `WHERE` predicates, a list of grouping sets
`S1, ..., Sk`, aggregate items, and `HAVING` predicates tagged with their referenced columns. -/
structure GroupingSetsSpec (α : Type) where
  allGroupCols : List String
  groupingSets : List (List String)
  aggs : List (String × DecompAgg × String)
  wherePreds : List (Row α → Bool)
  /-- Each `HAVING` predicate carries the list of grouping columns it reads and a row predicate. -/
  havingPreds : List (List String × (Row α → Bool))

/-- Columns common to EVERY grouping set `⋂ Si` (empty if `groupingSets = []`). -/
def commonGroupingCols : List (List String) → List String
  | [] => []
  | [s] => s
  | s :: rest => s.filter fun c => (commonGroupingCols rest).contains c

private theorem mem_commonGroupingCols :
    ∀ (sets : List (List String)) (c : String),
      c ∈ commonGroupingCols sets → ∀ s ∈ sets, c ∈ s
  | [], _, hc, _, hs => by cases hs
  | [s], c, hc, s', hs' => by
    simp only [List.mem_singleton] at hs'; subst hs'
    simpa [commonGroupingCols] using hc
  | s :: s2 :: rest, c, hc, s', hs' => by
    simp only [commonGroupingCols, List.mem_filter, List.contains_iff_mem] at hc
    rcases List.mem_cons.mp hs' with rfl | hmem
    · exact hc.1
    · exact mem_commonGroupingCols (s2 :: rest) c hc.2 s' hmem

/-- Evaluate a single grouping set `gset` over filtered `rows`, attaching `NULL` for
group columns not in `gset`, computing aggregates, and applying `havingPreds`. -/
def evalOneGroupingSet {α : Type} [Scalar α] [DecidableEq α]
    (allGroupCols : List String) (aggs : List (String × DecompAgg × String))
    (havingPreds : List (List String × (Row α → Bool)))
    (gset : List String) (rows : List (Row α)) : List (OutRow α) :=
  let groups := groupBy (fun r => gset.map r) rows
  let keptGroups := groups.filter fun g =>
    match g with
    | [] => false
    | r :: _ => havingPreds.all fun hp => hp.2 r
  keptGroups.map fun g =>
    let r0 := g.headD nullRow
    let gCols := allGroupCols.map fun c => (c, if gset.contains c then r0 c else none)
    let aCols := aggs.map fun (alias, fn, argCol) =>
      (alias, aggCells fn.toAggFn (g.map fun r => r argCol))
    gCols ++ aCols

/-- Direct evaluation of `GROUPING SETS (S1, ..., Sk)` over `rows`:
applies `wherePreds`, then evaluates each grouping set `Si` and concatenates (`UNION ALL`). -/
def evalGroupingSetsSpec {α : Type} [Scalar α] [DecidableEq α]
    (spec : GroupingSetsSpec α) (rows : List (Row α)) : List (OutRow α) :=
  let filtered := rows.filter fun r => spec.wherePreds.all fun p => p r
  spec.groupingSets.flatMap fun gset =>
    evalOneGroupingSet spec.allGroupCols spec.aggs spec.havingPreds gset filtered

/-- Expand `GROUPING SETS (S1, ..., Sk)` into a list of `k` independent single-`GROUP BY`
branch evaluations combined by `UNION ALL` (list concatenation). -/
def expandGroupingSetsUnionAll {α : Type} [Scalar α] [DecidableEq α]
    (spec : GroupingSetsSpec α) (rows : List (Row α)) : List (OutRow α) :=
  (spec.groupingSets.map fun gset =>
    let filtered := rows.filter fun r => spec.wherePreds.all fun p => p r
    evalOneGroupingSet spec.allGroupCols spec.aggs spec.havingPreds gset filtered).flatten

/-- **Soundness of `GROUPING SETS` expansion to `UNION ALL`**:
Expanding `GROUPING SETS (S1, ..., Sk)` equals `UNION ALL` of the `k` grouped queries. -/
theorem groupingSets_expand_sound {α : Type} [Scalar α] [DecidableEq α]
    (spec : GroupingSetsSpec α) (rows : List (Row α)) :
    expandGroupingSetsUnionAll spec rows = evalGroupingSetsSpec spec rows := by
  simp [expandGroupingSetsUnionAll, evalGroupingSetsSpec, List.flatMap_def]

/-- Predicate `p` depends only on columns in `cols`. -/
def RowPredDependsOn {α : Type} (cols : List String) (p : Row α → Bool) : Prop :=
  ∀ r1 r2 : Row α, cols.map r1 = cols.map r2 → p r1 = p r2

/-- Push every `HAVING` predicate whose referenced columns lie in `⋂ Si` (the intersection of
all grouping sets) down into `WHERE` before grouping. -/
def groupingSetsPushHaving {α : Type} (spec : GroupingSetsSpec α) : GroupingSetsSpec α :=
  let common := commonGroupingCols spec.groupingSets
  let isPushable (hp : List String × (Row α → Bool)) : Bool :=
    !spec.groupingSets.isEmpty && hp.1.all (fun c => common.contains c)
  let pushed := (spec.havingPreds.filter isPushable).map Prod.snd
  let remaining := spec.havingPreds.filter (fun hp => !isPushable hp)
  { spec with
    wherePreds := spec.wherePreds ++ pushed
    havingPreds := remaining }

private theorem ewso_rowPred_key_invariant {α : Type}
    {cols gset : List String} {p : Row α → Bool}
    (hdep : RowPredDependsOn cols p)
    (hsub : ∀ c ∈ cols, c ∈ gset) :
    ∀ r1 r2 : Row α, gset.map r1 = gset.map r2 → p r1 = p r2 := by
  intro r1 r2 hmap
  apply hdep
  have hcol : ∀ (gs : List String), gs.map r1 = gs.map r2 → ∀ c ∈ gs, r1 c = r2 c := by
    intro gs
    induction gs with
    | nil => intro _ _ hc; cases hc
    | cons x xs ih =>
      intro hm c hc
      simp only [List.map_cons, List.cons.injEq] at hm
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact hm.1
      · exact ih hm.2 c hmem
  exact List.map_congr_left fun c hc => hcol gset hmap c (hsub c hc)

private theorem ewso_all_congr {γ : Type} {f g : γ → Bool} :
    ∀ xs : List γ, (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      ewso_all_congr xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem ewso_all_split_filter {γ : Type} (pred : γ → Bool) (f : γ → Bool) :
    ∀ xs : List γ,
      xs.all f = ((xs.filter pred).all f && (xs.filter (fun x => !pred x)).all f)
  | [] => rfl
  | x :: xs => by
    simp only [List.all_cons, List.filter_cons]
    cases hp : pred x <;> simp [ewso_all_split_filter pred f xs, Bool.and_left_comm, Bool.and_assoc]

/-- **Soundness of `groupingSetsPushHaving` (`agg.grouping-sets`)**:
Pushing `HAVING` predicates whose columns belong to `⋂ Si` down into `WHERE` before
grouping preserves exact rows for every grouping set. -/
theorem groupingSets_havingPushdown_sound {α : Type} [Scalar α] [DecidableEq α]
    (spec : GroupingSetsSpec α)
    (hdeps : ∀ hp ∈ spec.havingPreds, RowPredDependsOn hp.1 hp.2)
    (rows : List (Row α)) :
    evalGroupingSetsSpec (groupingSetsPushHaving spec) rows =
      evalGroupingSetsSpec spec rows := by
  unfold evalGroupingSetsSpec groupingSetsPushHaving
  simp only []
  let common := commonGroupingCols spec.groupingSets
  let isPushable (hp : List String × (Row α → Bool)) : Bool :=
    !spec.groupingSets.isEmpty && hp.1.all (fun c => common.contains c)
  let pushed := (spec.havingPreds.filter isPushable).map Prod.snd
  let remaining := spec.havingPreds.filter (fun hp => !isPushable hp)
  let baseRows := rows.filter (fun r => spec.wherePreds.all fun p => p r)
  let pushPred (r : Row α) : Bool := pushed.all fun p => p r
  have hfilt :
      rows.filter (fun r => (spec.wherePreds ++ pushed).all fun p => p r) =
        baseRows.filter pushPred := by
    simp only [baseRows, pushPred, List.filter_filter]
    apply List.filter_congr
    intro r _
    simp [List.all_append, Bool.and_comm]
  rw [hfilt]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro gset hgset
  unfold evalOneGroupingSet
  -- Show `pushPred` is invariant on `gset`-groups
  have hpush_inv : ∀ r1 r2 : Row α, gset.map r1 = gset.map r2 → pushPred r1 = pushPred r2 := by
    intro r1 r2 hmap
    simp only [pushPred, pushed, List.all_map]
    apply ewso_all_congr
    intro hp hhp
    have ⟨hhp_mem, hhp_push⟩ := List.mem_filter.mp hhp
    simp only [isPushable, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hhp_push
    exact ewso_rowPred_key_invariant (hdeps hp hhp_mem)
      (fun c hc => mem_commonGroupingCols spec.groupingSets c (hhp_push.2 c hc) gset hgset)
      r1 r2 hmap
  dsimp only []
  rw [groupBy_filter_of_key_invariant (fun r => gset.map r) pushPred hpush_inv baseRows]
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro g _
  cases g with
  | nil => rfl
  | cons r _ =>
    simp only [pushPred, pushed, remaining, List.all_map]
    have hsplit := ewso_all_split_filter isPushable (fun hp => hp.2 r) spec.havingPreds
    rw [Bool.and_comm]
    exact hsplit.symm

end GroupingSetsPushHaving

/-! ## Part 3: `intersectExceptToSemiAnti` (`setop.intersect-except-join`) -/

section IntersectExceptToSemiAnti

/-- SQL `IS NOT DISTINCT FROM` expressed in `Sql.Expr`:
`a = b OR (a IS NULL AND b IS NULL)`. -/
def isNotDistinctFromExpr (a b : Expr) : Expr :=
  .or (.cmp .eq a b) (.and (.isNull a) (.isNull b))

/-- Exact semantics of `isNotDistinctFromExpr`: true iff both cells are equal (including `NULL = NULL`). -/
theorem isTrue_isNotDistinctFromExpr {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α)) (a b : Expr) :
    isTrue (evalExpr db S grp (isNotDistinctFromExpr a b)) =
      decide (evalExpr db S grp a = evalExpr db S grp b) := by
  simp only [isNotDistinctFromExpr, evalExpr]
  cases evalExpr db S grp a with
  | none =>
    cases evalExpr db S grp b with
    | none => simp [cmpCell, andCell, orCell, boolCell, and3, or3, isTrue, truthOf, Scalar.truth_ofBool]
    | some _ => simp [cmpCell, andCell, orCell, boolCell, and3, or3, isTrue, truthOf, Scalar.truth_ofBool]
  | some x =>
    cases evalExpr db S grp b with
    | none => simp [cmpCell, andCell, orCell, boolCell, and3, or3, isTrue, truthOf, Scalar.truth_ofBool]
    | some y =>
      by_cases hxy : x = y
      · subst hxy; simp [cmpCell, cmpVal, andCell, orCell, boolCell, and3, or3, isTrue, truthOf, Scalar.truth_ofBool]
      · simp [cmpCell, cmpVal, andCell, orCell, boolCell, and3, or3, isTrue, truthOf, Scalar.truth_ofBool, hxy]

/-- Row-wise `Q1.* IS NOT DISTINCT FROM Q2.*` conjunction for output columns `cols`,
where `Q1` is at `(lvl, 0)` and `Q2` is at `(lvl + 1, 0)`. -/
def rowIsNotDistinctPreds (lvl : Nat) (cols : List String) : List Expr :=
  cols.map fun c => isNotDistinctFromExpr (.col lvl 0 c) (.col (lvl + 1) 0 c)

/-- Set-op kind for `INTERSECT` vs `EXCEPT`. -/
inductive SetOpKind where
  | intersect
  | except
  deriving DecidableEq, Repr

/-- Exact SQL set-semantics `SELECT DISTINCT cols FROM Q1 INTERSECT Q2`
(deduplicated rows of `Q1` whose projected `cols` values appear in `Q2`). -/
def evalSetIntersect {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (cols : List String) (q1 q2 : Select) : List (OutRow α) :=
  let r1 := (evalSelect db S q1).map fun row => cols.map fun c => (c, lookupCell row c)
  let r2 := (evalSelect db S q2).map fun row => cols.map fun c => lookupCell row c
  (uniqueBy id r1).filter fun out => r2.any fun v2 => decide (out.map Prod.snd = v2)

/-- Exact SQL set-semantics `SELECT DISTINCT cols FROM Q1 EXCEPT Q2`
(deduplicated rows of `Q1` whose projected `cols` values do NOT appear in `Q2`). -/
def evalSetExcept {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (cols : List String) (q1 q2 : Select) : List (OutRow α) :=
  let r1 := (evalSelect db S q1).map fun row => cols.map fun c => (c, lookupCell row c)
  let r2 := (evalSelect db S q2).map fun row => cols.map fun c => lookupCell row c
  (uniqueBy id r1).filter fun out => !r2.any fun v2 => decide (out.map Prod.snd = v2)

/-- Lower `Q1 INTERSECT Q2` to a correlated `EXISTS` semi-join:
`SELECT DISTINCT cols FROM (Q1) WHERE EXISTS (SELECT 1 FROM (Q2) WHERE Q1.* IS NOT DISTINCT FROM Q2.*)`. -/
def intersectToSemiJoinSelect (lvl : Nat) (cols : List String) (q1 q2 : Select) : Select :=
  let existsSub : Select :=
    .mk false [(.lit (.int 1), "_one")] [.item (.derived q2)]
      (rowIsNotDistinctPreds lvl cols) none [] 0 none
  .mk true (cols.map fun c => (.col lvl 0 c, c)) [.item (.derived q1)]
    [.exists existsSub] none [] 0 none

/-- Lower `Q1 EXCEPT Q2` to a correlated `NOT EXISTS` anti-join:
`SELECT DISTINCT cols FROM (Q1) WHERE NOT EXISTS (SELECT 1 FROM (Q2) WHERE Q1.* IS NOT DISTINCT FROM Q2.*)`. -/
def exceptToAntiJoinSelect (lvl : Nat) (cols : List String) (q1 q2 : Select) : Select :=
  let existsSub : Select :=
    .mk false [(.lit (.int 1), "_one")] [.item (.derived q2)]
      (rowIsNotDistinctPreds lvl cols) none [] 0 none
  .mk true (cols.map fun c => (.col lvl 0 c, c)) [.item (.derived q1)]
    [.not (.exists existsSub)] none [] 0 none

/-- Unified `setop.intersect-except-join` rewrite dispatching `INTERSECT` → `EXISTS` semi-join
and `EXCEPT` → `NOT EXISTS` anti-join. -/
def intersectExceptToSemiAnti (lvl : Nat) (op : SetOpKind) (cols : List String)
    (q1 q2 : Select) : Select :=
  match op with
  | .intersect => intersectToSemiJoinSelect lvl cols q1 q2
  | .except => exceptToAntiJoinSelect lvl cols q1 q2

private theorem ewso_holdsAll_rowIsNotDistinct {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (r1 r2 : Row α) :
    ∀ cols : List String,
      holdsAll db (S ++ [[r1]] ++ [[r2]]) (rowIsNotDistinctPreds S.length cols) =
        decide (cols.map r1 = cols.map r2)
  | [] => rfl
  | c :: cs => by
    have hcons : rowIsNotDistinctPreds S.length (c :: cs) =
        isNotDistinctFromExpr (.col S.length 0 c) (.col (S.length + 1) 0 c) ::
          rowIsNotDistinctPreds S.length cs := rfl
    rw [hcons, holdsAll, isTrue_isNotDistinctFromExpr,
      ewso_holdsAll_rowIsNotDistinct db S r1 r2 cs]
    have h1 : evalExpr db (S ++ [[r1]] ++ [[r2]]) [] (.col S.length 0 c) = r1 c := by
      simp only [evalExpr, lookupCol, List.append_assoc]
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    have h2 : evalExpr db (S ++ [[r1]] ++ [[r2]]) [] (.col (S.length + 1) 0 c) = r2 c := by
      have hlen : (S ++ [[r1]]).length = S.length + 1 := by simp
      simp only [evalExpr, lookupCol, ← hlen]
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [h1, h2]
    by_cases hc : r1 c = r2 c <;> simp [hc]

private theorem ewso_evalItems_cols {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (r : Row α) (grp : List (Level α)) :
    ∀ cols : List String,
      evalItems db (S ++ [[r]]) grp (cols.map fun c => (.col S.length 0 c, c)) =
        cols.map fun c => (c, r c)
  | [] => rfl
  | c :: cs => by
    simp [evalItems, evalExpr, ewso_lookupCol_append_self, ewso_evalItems_cols db S r grp cs]

private theorem ewso_exists_sub_nonempty {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (cols : List String) (q2 : Select)
    (hq2_indep : ∀ lv, evalSelect db (S ++ [lv]) q2 = evalSelect db S q2)
    (r1 : Row α) :
    (!(evalSelect db (S ++ [[r1]])
        (.mk false [(.lit (.int 1), "_one")] [.item (.derived q2)]
          (rowIsNotDistinctPreds S.length cols) none [] 0 none)).isEmpty) =
      ((evalSelect db S q2).map fun row => cols.map fun c => lookupCell row c).any
        (fun v2 => decide (cols.map r1 = v2)) := by
  simp only [evalSelect, orderRows_nil, window, List.drop_zero, evalFroms, evalItem,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.map_map,
    hq2_indep [r1]]
  have hfilt :
      (((evalSelect db S q2).map (fun x => [lookupCell x])).filter
        (fun lv => holdsAll db (S ++ [[r1]] ++ [lv]) (rowIsNotDistinctPreds S.length cols))) =
      ((evalSelect db S q2).filter
        (fun row => decide (cols.map r1 = cols.map (lookupCell row)))).map
          (fun row => [lookupCell row]) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro row _
    exact ewso_holdsAll_rowIsNotDistinct db S r1 (lookupCell row) cols
  change (!(((((evalSelect db S q2).map (fun x => [lookupCell x])).filter
      (fun lv => holdsAll db (S ++ [[r1]] ++ [lv]) (rowIsNotDistinctPreds S.length cols))).map
      (fun lv => evalItems db (S ++ [[r1]] ++ [lv]) [lv] [(.lit (.int 1), "_one")])).isEmpty)) = _
  rw [hfilt, List.map_map]
  cases hf : (evalSelect db S q2).filter (fun row => decide (cols.map r1 = cols.map (lookupCell row))) with
  | nil =>
    simp only [List.map_nil, List.isEmpty_nil, Bool.not_true]
    symm
    exact Bool.eq_false_iff.mpr fun hany => by
      rw [List.any_eq_true] at hany
      obtain ⟨v2, hv2, heq⟩ := hany
      obtain ⟨row, hr2, rfl⟩ := List.mem_map.mp hv2
      have hmem : row ∈ (evalSelect db S q2).filter (fun row => decide (cols.map r1 = cols.map (lookupCell row))) :=
        List.mem_filter.mpr ⟨hr2, heq⟩
      rw [hf] at hmem
      cases hmem
  | cons row _ =>
    simp only [List.map_cons, List.isEmpty_cons, Bool.not_false]
    symm
    rw [List.any_eq_true]
    have hmem : row ∈ (evalSelect db S q2).filter (fun row => decide (cols.map r1 = cols.map (lookupCell row))) := by
      rw [hf]; exact List.mem_cons_self ..
    have ⟨hr2, heq⟩ := List.mem_filter.mp hmem
    exact ⟨cols.map (lookupCell row), List.mem_map.mpr ⟨row, hr2, rfl⟩, heq⟩

private theorem ewso_isTrue_ofBool {α : Type} [Scalar α] (b : Bool) :
    isTrue (some (Scalar.ofBool (α := α) b)) = b := by
  cases b <;> simp [isTrue, truthOf, Scalar.truth_ofBool]

private theorem ewso_isTrue_notCell_ofBool {α : Type} [Scalar α] (b : Bool) :
    isTrue (notCell (some (Scalar.ofBool (α := α) b))) = !b := by
  cases b <;> simp [notCell, boolCell, not3, isTrue, truthOf, Scalar.truth_ofBool]

/-- **Soundness of `INTERSECT` → `EXISTS` semi-join (`setop.intersect-except-join`)**:
When `q2` is uncorrelated with the added `q1` level, `SELECT DISTINCT cols Q1 INTERSECT Q2`
equals `SELECT DISTINCT cols FROM (Q1) WHERE EXISTS (SELECT 1 FROM (Q2) WHERE Q1.* IS NOT DISTINCT FROM Q2.*)`. -/
theorem intersect_eq_semiJoin_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (cols : List String) (q1 q2 : Select)
    (hq2_indep : ∀ lv, evalSelect db (S ++ [lv]) q2 = evalSelect db S q2) :
    evalSelect db S (intersectToSemiJoinSelect S.length cols q1 q2) =
      evalSetIntersect db S cols q1 q2 := by
  unfold intersectToSemiJoinSelect evalSetIntersect
  simp only [evalSelect, orderRows_nil, window, List.drop_zero, evalFroms, evalItem,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.map_map]
  let existsSub : Select :=
    .mk false [(.lit (.int 1), "_one")] [.item (.derived q2)]
      (rowIsNotDistinctPreds S.length cols) none [] 0 none
  let r2 := (evalSelect db S q2).map fun row => cols.map fun c => lookupCell row c
  let p (out : OutRow α) : Bool := r2.any fun v2 => decide (out.map Prod.snd = v2)
  have hbody :
      ((((evalSelect db S q1).map (fun x => [lookupCell x])).filter
          fun lv => holdsAll db (S ++ [lv]) [.exists existsSub]).map
        fun lv => evalItems db (S ++ [lv]) [lv] (cols.map fun c => (.col S.length 0 c, c))) =
      ((evalSelect db S q1).map fun row => cols.map fun c => (c, lookupCell row c)).filter p := by
    rw [List.filter_map, List.map_map, List.filter_map]
    have hfilt_eq :
        (evalSelect db S q1).filter
          ((fun lv => holdsAll db (S ++ [lv]) [.exists existsSub]) ∘ (fun x => [lookupCell x])) =
        (evalSelect db S q1).filter
          (p ∘ fun row => cols.map fun c => (c, lookupCell row c)) := by
      apply List.filter_congr
      intro row _
      simp only [Function.comp, holdsAll, Bool.and_true, evalExpr, ewso_isTrue_ofBool, existsSub]
      rw [ewso_exists_sub_nonempty db S cols q2 hq2_indep (lookupCell row)]
      simp [p, r2, List.map_map, Function.comp_def]
    rw [hfilt_eq]
    apply List.map_congr_left
    intro row _
    exact ewso_evalItems_cols db S (lookupCell row) [[lookupCell row]] cols
  change uniqueBy id (((((evalSelect db S q1).map (fun x => [lookupCell x])).filter
      fun lv => holdsAll db (S ++ [lv]) [.exists existsSub]).map
      fun lv => evalItems db (S ++ [lv]) [lv] (cols.map fun c => (.col S.length 0 c, c)))) =
    (uniqueBy id ((evalSelect db S q1).map fun row => cols.map fun c => (c, lookupCell row c))).filter p
  rw [hbody, ewso_uniqueBy_id_filter]

/-- **Soundness of `EXCEPT` → `NOT EXISTS` anti-join (`setop.intersect-except-join`)**:
When `q2` is uncorrelated with the added `q1` level, `SELECT DISTINCT cols Q1 EXCEPT Q2`
equals `SELECT DISTINCT cols FROM (Q1) WHERE NOT EXISTS (SELECT 1 FROM (Q2) WHERE Q1.* IS NOT DISTINCT FROM Q2.*)`. -/
theorem except_eq_antiJoin_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (cols : List String) (q1 q2 : Select)
    (hq2_indep : ∀ lv, evalSelect db (S ++ [lv]) q2 = evalSelect db S q2) :
    evalSelect db S (exceptToAntiJoinSelect S.length cols q1 q2) =
      evalSetExcept db S cols q1 q2 := by
  unfold exceptToAntiJoinSelect evalSetExcept
  simp only [evalSelect, orderRows_nil, window, List.drop_zero, evalFroms, evalItem,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.map_map]
  let existsSub : Select :=
    .mk false [(.lit (.int 1), "_one")] [.item (.derived q2)]
      (rowIsNotDistinctPreds S.length cols) none [] 0 none
  let r2 := (evalSelect db S q2).map fun row => cols.map fun c => lookupCell row c
  let p (out : OutRow α) : Bool := !r2.any fun v2 => decide (out.map Prod.snd = v2)
  have hbody :
      ((((evalSelect db S q1).map (fun x => [lookupCell x])).filter
          fun lv => holdsAll db (S ++ [lv]) [.not (.exists existsSub)]).map
        fun lv => evalItems db (S ++ [lv]) [lv] (cols.map fun c => (.col S.length 0 c, c))) =
      ((evalSelect db S q1).map fun row => cols.map fun c => (c, lookupCell row c)).filter p := by
    rw [List.filter_map, List.map_map, List.filter_map]
    have hfilt_eq :
        (evalSelect db S q1).filter
          ((fun lv => holdsAll db (S ++ [lv]) [.not (.exists existsSub)]) ∘ (fun x => [lookupCell x])) =
        (evalSelect db S q1).filter
          (p ∘ fun row => cols.map fun c => (c, lookupCell row c)) := by
      apply List.filter_congr
      intro row _
      simp only [Function.comp, holdsAll, Bool.and_true, evalExpr, ewso_isTrue_notCell_ofBool, existsSub]
      rw [ewso_exists_sub_nonempty db S cols q2 hq2_indep (lookupCell row)]
      simp [p, r2, List.map_map, Function.comp_def]
    rw [hfilt_eq]
    apply List.map_congr_left
    intro row _
    exact ewso_evalItems_cols db S (lookupCell row) [[lookupCell row]] cols
  change uniqueBy id (((((evalSelect db S q1).map (fun x => [lookupCell x])).filter
      fun lv => holdsAll db (S ++ [lv]) [.not (.exists existsSub)]).map
      fun lv => evalItems db (S ++ [lv]) [lv] (cols.map fun c => (.col S.length 0 c, c)))) =
    (uniqueBy id ((evalSelect db S q1).map fun row => cols.map fun c => (c, lookupCell row c))).filter p
  rw [hbody, ewso_uniqueBy_id_filter]

end IntersectExceptToSemiAnti

/-! ## Part 4: `windowMergeAndFrameOpt` (`win.merge`, `win.frame-optimize`) -/

section WindowMergeAndFrameOpt

/-- Specification of a single framed window function in a multi-window projection. -/
structure MultiWinSpec where
  partCols : List String
  orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder)
  frame : WindowFrame
  winFn : Option (AggFn × String)
  winAlias : String
  deriving Repr, DecidableEq

/-- Evaluate a list of `MultiWinSpec`s sequentially via `evalFramedWindow`. -/
def evalMultiWindow {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) : List MultiWinSpec → List (Row α)
  | [] => rows
  | w :: ws =>
    evalMultiWindow
      (evalFramedWindow rows w.partCols w.orderCols w.winFn w.frame w.winAlias) ws

private def ewsoOrderKey {α : Type}
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder)) (r : Row α) :
    List (Option α) :=
  orderCols.map fun o => r o.1

private def ewsoRowCmp {α : Type} [Scalar α] [DecidableEq α]
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (x y : Row α) : Bool :=
  cmpKeys (orderCols.map fun o => (o.2.1, o.2.2))
    (ewsoOrderKey orderCols x) (ewsoOrderKey orderCols y) == .lt

private def ewsoEvalWinFn {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) (winFn : Option (AggFn × String)) : Option α :=
  match winFn with
  | none => some (Scalar.ofNat rows.length)
  | some (fn, argCol) => aggCells fn (rows.map fun r' => r' argCol)

private def ewsoPeerFirst {α : Type} [DecidableEq α]
    (part : List (Row α)) (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (r : Row α) (idx : Nat) : Nat :=
  let key := ewsoOrderKey orderCols r
  match part.findIdx? (fun r' => ewsoOrderKey orderCols r' == key) with
  | some i => i
  | none => idx

private def ewsoPeerLast {α : Type} [DecidableEq α]
    (part : List (Row α)) (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (r : Row α) (idx : Nat) : Nat :=
  let key := ewsoOrderKey orderCols r
  (part.zipIdx.foldl (fun acc p =>
    if ewsoOrderKey orderCols p.1 == key then some p.2 else acc) none).getD idx

private def ewsoFrameSlice {α : Type} [DecidableEq α]
    (part : List (Row α)) (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (frame : WindowFrame) (r : Row α) (idx : Nat) : List (Row α) :=
  let (refLo, refHi) :=
    match frame.mode with
    | .rows => (idx, idx)
    | .range => (ewsoPeerFirst part orderCols r idx, ewsoPeerLast part orderCols r idx)
  let lo : Nat :=
    match frame.startBound with
    | .unboundedPreceding => 0
    | .preceding n => refLo - n
    | .currentRow => refLo
    | .following n => refLo + n
    | .unboundedFollowing => part.length
  let hi : Nat :=
    match frame.endBound with
    | .unboundedPreceding => 0
    | .preceding n => if n ≤ refHi then refHi - n + 1 else 0
    | .currentRow => refHi + 1
    | .following n => refHi + n + 1
    | .unboundedFollowing => part.length
  (part.drop lo).take (hi - lo)

private def ewsoEvalFramedWindow {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) (partCols : List String)
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (winFn : Option (AggFn × String)) (frame : WindowFrame) (winAlias : String) : List (Row α) :=
  let indexed := rows.zipIdx
  indexed.map fun (r, pos) =>
    let key := partCols.map r
    let rawPart := indexed.filter fun p => partCols.map p.1 == key
    let sortedPart :=
      if orderCols.isEmpty then rawPart
      else sortBy (fun a b => ewsoRowCmp orderCols a.1 b.1) rawPart
    let part := sortedPart.map Prod.fst
    let idx := (sortedPart.findIdx? fun p => p.2 == pos).getD 0
    let slice := ewsoFrameSlice part orderCols frame r idx
    let wval := ewsoEvalWinFn slice winFn
    fun c => if c == winAlias then wval else r c

private theorem ewso_evalFramedWindow_eq {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) (partCols : List String)
    (orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder))
    (winFn : Option (AggFn × String)) (frame : WindowFrame) (winAlias : String) :
    evalFramedWindow rows partCols orderCols winFn frame winAlias =
      ewsoEvalFramedWindow rows partCols orderCols winFn frame winAlias := rfl

/-- Evaluate two windows `w1, w2` with identical `(partCols, orderCols)` in a SINGLE shared
partition+sort pass, computing both frame slices and attaching both aliases at once. -/
def evalMergedTwoWindows {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) (w1 w2 : MultiWinSpec) : List (Row α) :=
  let indexed := rows.zipIdx
  indexed.map fun (r, pos) =>
    let key := w1.partCols.map r
    let rawPart := indexed.filter fun p => w1.partCols.map p.1 == key
    let sortedPart :=
      if w1.orderCols.isEmpty then rawPart
      else sortBy (fun a b => ewsoRowCmp w1.orderCols a.1 b.1) rawPart
    let part := sortedPart.map Prod.fst
    let idx := (sortedPart.findIdx? fun p => p.2 == pos).getD 0
    let wval1 := ewsoEvalWinFn (ewsoFrameSlice part w1.orderCols w1.frame r idx) w1.winFn
    let wval2 := ewsoEvalWinFn (ewsoFrameSlice part w1.orderCols w2.frame r idx) w2.winFn
    fun c =>
      if c == w2.winAlias then wval2
      else if c == w1.winAlias then wval1
      else r c

/-- Predicate: alias `a` does not collide with any column read by window `w`. -/
def WinAliasFreshFor (a : String) (w : MultiWinSpec) : Prop :=
  a ∉ w.partCols ∧
  (∀ o ∈ w.orderCols, o.1 ≠ a) ∧
  (∀ fn argCol, w.winFn = some (fn, argCol) → argCol ≠ a)

private theorem ewso_zipIdx_map {β γ : Type} (f : β → γ) :
    ∀ (xs : List β) (k : Nat),
      (xs.map f).zipIdx k = (xs.zipIdx k).map (fun p => (f p.1, p.2))
  | [], _ => rfl
  | x :: xs, k => by simp [List.zipIdx_cons, ewso_zipIdx_map f xs (k + 1)]

private theorem ewso_insertBy_map {β γ : Type} (f : β → γ) (ltB : β → β → Bool) (ltC : γ → γ → Bool)
    (hlt : ∀ x y, ltC (f x) (f y) = ltB x y) (a : β) :
    ∀ xs : List β, insertBy ltC (f a) (xs.map f) = (insertBy ltB a xs).map f
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, insertBy, hlt]
    split
    · rfl
    · simp [ewso_insertBy_map f ltB ltC hlt a xs]

private theorem ewso_sortBy_map {β γ : Type} (f : β → γ) (ltB : β → β → Bool) (ltC : γ → γ → Bool)
    (hlt : ∀ x y, ltC (f x) (f y) = ltB x y) (xs : List β) :
    sortBy ltC (xs.map f) = (sortBy ltB xs).map f := by
  have aux : ∀ (ys acc : List β),
      (ys.map f).foldl (fun a b => insertBy ltC b a) (acc.map f) =
        (ys.foldl (fun a b => insertBy ltB b a) acc).map f := by
    intro ys
    induction ys with
    | nil => intro acc; rfl
    | cons y ys' ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, ewso_insertBy_map f ltB ltC hlt]
      exact ih _
  simpa [sortBy] using aux xs []

private theorem ewso_findIdx?_map_eq {β γ : Type} (f : β → γ) (p : γ → Bool) :
    ∀ xs : List β, (xs.map f).findIdx? p = xs.findIdx? (fun x => p (f x)) := by
  intro xs
  have aux : ∀ (k : Nat) (ys : List β),
      List.findIdx?.go p (ys.map f) k = List.findIdx?.go (fun x => p (f x)) ys k := by
    intro k ys
    induction ys generalizing k with
    | nil => rfl
    | cons y ys' ih =>
      simp only [List.map_cons, List.findIdx?.go]
      split
      · rfl
      · exact ih (k + 1)
  exact aux 0 xs

private theorem ewso_foldl_map_eq {β γ δ : Type} (f : β → γ) (g : δ → γ → δ) :
    ∀ (xs : List β) (acc : δ),
      (xs.map f).foldl g acc = xs.foldl (fun a b => g a (f b)) acc
  | [], _ => rfl
  | _ :: xs, _ => ewso_foldl_map_eq f g xs _

/-- **Soundness of Window Merging (`win.merge`)**:
When two windows `w1` and `w2` share identical `(partCols, orderCols)` and `w1.winAlias`
is fresh for `w2`, merging them into a single partition+sort pass (`evalMergedTwoWindows`)
produces the exact same rows as evaluating `w1` followed by `w2`. -/
theorem windowMerge_sound {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) (w1 w2 : MultiWinSpec)
    (hpart : w1.partCols = w2.partCols)
    (hord : w1.orderCols = w2.orderCols)
    (hfresh : WinAliasFreshFor w1.winAlias w2) :
    evalMergedTwoWindows rows w1 w2 =
      evalMultiWindow rows [w1, w2] := by
  rcases w1 with ⟨p1, o1, f1, fn1, a1⟩
  rcases w2 with ⟨p2, o2, f2, fn2, a2⟩
  dsimp only at hpart hord hfresh
  subst hpart
  subst hord
  rcases hfresh with ⟨hnotPart, hnotOrd, hnotArg⟩
  dsimp only [WinAliasFreshFor] at hnotPart hnotOrd hnotArg
  let w1 : MultiWinSpec := ⟨p1, o1, f1, fn1, a1⟩
  let w2 : MultiWinSpec := ⟨p1, o1, f2, fn2, a2⟩
  change evalMergedTwoWindows rows w1 w2 = evalMultiWindow rows [w1, w2]
  simp only [evalMultiWindow, ewso_evalFramedWindow_eq, evalMergedTwoWindows, ewsoEvalFramedWindow]
  -- Let `attach1` be the function attaching `w1.winAlias` to each `(r, pos)`
  let indexed := rows.zipIdx
  let attach1 : Row α × Nat → Row α := fun (r, pos) =>
    let key := w1.partCols.map r
    let rawPart := indexed.filter fun p => w1.partCols.map p.1 == key
    let sortedPart :=
      if w1.orderCols.isEmpty then rawPart
      else sortBy (fun a b => ewsoRowCmp w1.orderCols a.1 b.1) rawPart
    let part := sortedPart.map Prod.fst
    let idx := (sortedPart.findIdx? fun p => p.2 == pos).getD 0
    let wval1 := ewsoEvalWinFn (ewsoFrameSlice part w1.orderCols w1.frame r idx) w1.winFn
    fun c => if c == w1.winAlias then wval1 else r c
  have hpart_agrees : ∀ p : Row α × Nat,
      w1.partCols.map (attach1 p) = w1.partCols.map p.1 := by
    intro ⟨r, pos⟩
    apply List.map_congr_left
    intro c hc
    have hne : (c == a1) = false :=
      beq_false_of_ne (fun h => by subst h; exact hnotPart hc)
    simp only [attach1, w1, hne, Bool.false_eq_true, ↓reduceIte]
  have hord_agrees : ∀ p : Row α × Nat,
      ewsoOrderKey w1.orderCols (attach1 p) = ewsoOrderKey w1.orderCols p.1 := by
    intro ⟨r, pos⟩
    apply List.map_congr_left
    intro o ho
    have hne : (o.1 == a1) = false := beq_false_of_ne (hnotOrd o ho)
    simp only [attach1, w1, hne, Bool.false_eq_true, ↓reduceIte]
  have hcmp_agrees : ∀ p1 p2 : Row α × Nat,
      ewsoRowCmp w1.orderCols (attach1 p1) (attach1 p2) = ewsoRowCmp w1.orderCols p1.1 p2.1 := by
    intro p1 p2
    simp [ewsoRowCmp, hord_agrees]
  have hpos_zip : (indexed.map attach1).zipIdx =
      indexed.map (fun p => (attach1 p, p.2)) := by
    have h1 := ewso_zipIdx_map attach1 indexed 0
    rw [h1]
    have hzip : ∀ (xs : List (Row α)) (k : Nat),
        (xs.zipIdx k).zipIdx k = (xs.zipIdx k).map (fun p => (p, p.2)) := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs' ih =>
        intro k
        simp [List.zipIdx_cons, ih (k + 1)]
    rw [hzip rows 0, List.map_map]
    rfl
  change indexed.map _ = ((indexed.map attach1).zipIdx).map _
  rw [hpos_zip, List.map_map]
  apply List.map_congr_left
  intro ⟨r, pos⟩ _
  simp only [Function.comp]
  -- Show `rawPart` on RHS is `rawPart.map (fun p => (attach1 p, p.2))`
  let rawPart := indexed.filter fun p => w1.partCols.map p.1 == w1.partCols.map r
  have hraw :
      (indexed.map (fun p => (attach1 p, p.2))).filter
        (fun p => w1.partCols.map p.1 == w1.partCols.map (attach1 (r, pos))) =
      rawPart.map (fun p => (attach1 p, p.2)) := by
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro p _
    simp [Function.comp, hpart_agrees]
  let sortedPart :=
    if w1.orderCols.isEmpty then rawPart
    else sortBy (fun a b => ewsoRowCmp w1.orderCols a.1 b.1) rawPart
  have hsorted :
      (if w1.orderCols.isEmpty then rawPart.map (fun p => (attach1 p, p.2))
       else sortBy (fun a b => ewsoRowCmp w1.orderCols a.1 b.1)
         (rawPart.map (fun p => (attach1 p, p.2)))) =
      sortedPart.map (fun p => (attach1 p, p.2)) := by
    simp only [sortedPart]
    split
    · rfl
    · exact ewso_sortBy_map (fun p => (attach1 p, p.2))
        (fun a b => ewsoRowCmp w1.orderCols a.1 b.1)
        (fun a b => ewsoRowCmp w1.orderCols a.1 b.1)
        (fun a b => hcmp_agrees a b) rawPart
  have hidx :
      ((sortedPart.map (fun p => (attach1 p, p.2))).findIdx? (fun p => p.2 == pos)).getD 0 =
        (sortedPart.findIdx? (fun p => p.2 == pos)).getD 0 := by
    rw [ewso_findIdx?_map_eq]
  -- Show `wval2` is identical on `sortedPart.map (attach1)` vs `sortedPart.map Prod.fst`
  let idx := (sortedPart.findIdx? (fun p => p.2 == pos)).getD 0
  have hpeerFirst :
      ewsoPeerFirst ((sortedPart.map (fun p => (attach1 p, p.2))).map Prod.fst)
        w1.orderCols (attach1 (r, pos)) idx =
      ewsoPeerFirst (sortedPart.map Prod.fst) w1.orderCols r idx := by
    simp only [ewsoPeerFirst, List.map_map, hord_agrees]
    rw [ewso_findIdx?_map_eq, ewso_findIdx?_map_eq]
    congr 1
    apply congrArg (fun f => sortedPart.findIdx? f)
    funext p
    simp [Function.comp, hord_agrees]
  have hpeerLast :
      ewsoPeerLast ((sortedPart.map (fun p => (attach1 p, p.2))).map Prod.fst)
        w1.orderCols (attach1 (r, pos)) idx =
      ewsoPeerLast (sortedPart.map Prod.fst) w1.orderCols r idx := by
    simp only [ewsoPeerLast, List.map_map, hord_agrees]
    rw [ewso_zipIdx_map (Prod.fst ∘ fun p => (attach1 p, p.2)) sortedPart 0,
        ewso_zipIdx_map Prod.fst sortedPart 0,
        ewso_foldl_map_eq, ewso_foldl_map_eq]
    congr 1
    have hfold : ∀ (xs : List ((Row α × Nat) × Nat)) (acc : Option Nat),
        xs.foldl (fun a b => if ewsoOrderKey w1.orderCols (attach1 b.1) == ewsoOrderKey w1.orderCols r then some b.2 else a) acc =
        xs.foldl (fun a b => if ewsoOrderKey w1.orderCols b.1.1 == ewsoOrderKey w1.orderCols r then some b.2 else a) acc := by
      intro xs acc
      simp only [hord_agrees]
    exact hfold _ none
  have hwin2 :
      ewsoEvalWinFn
        (ewsoFrameSlice ((sortedPart.map (fun p => (attach1 p, p.2))).map Prod.fst)
          w1.orderCols w2.frame (attach1 (r, pos)) idx) w2.winFn =
      ewsoEvalWinFn
        (ewsoFrameSlice (sortedPart.map Prod.fst) w1.orderCols w2.frame r idx) w2.winFn := by
    simp only [ewsoFrameSlice]
    rw [hpeerFirst, hpeerLast]
    simp only [List.map_map, List.length_map, ← List.map_drop, ← List.map_take]
    cases hfn : w2.winFn with
    | none => simp [ewsoEvalWinFn]
    | some fa =>
      rcases fa with ⟨fn, argCol⟩
      simp only [ewsoEvalWinFn, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      have hne : (argCol == a1) = false := beq_false_of_ne (hnotArg fn argCol hfn)
      simp only [Function.comp, attach1, w1, hne, Bool.false_eq_true, ↓reduceIte]
  -- Assemble the final row equality
  funext c
  have hfinal :
      (if c == w2.winAlias then
        ewsoEvalWinFn (ewsoFrameSlice (sortedPart.map Prod.fst) w1.orderCols w2.frame r idx) w2.winFn
      else if c == w1.winAlias then
        ewsoEvalWinFn (ewsoFrameSlice (sortedPart.map Prod.fst) w1.orderCols w1.frame r idx) w1.winFn
      else r c) =
      (if c == w2.winAlias then
        ewsoEvalWinFn
          (ewsoFrameSlice
            ((if w1.orderCols.isEmpty then
                (indexed.map (fun p => (attach1 p, p.2))).filter
                  (fun p => w1.partCols.map p.1 == w1.partCols.map (attach1 (r, pos)))
              else
                sortBy (fun a b => ewsoRowCmp w1.orderCols a.1 b.1)
                  ((indexed.map (fun p => (attach1 p, p.2))).filter
                    (fun p => w1.partCols.map p.1 == w1.partCols.map (attach1 (r, pos))))).map Prod.fst)
            w1.orderCols w2.frame (attach1 (r, pos))
            (((if w1.orderCols.isEmpty then
                (indexed.map (fun p => (attach1 p, p.2))).filter
                  (fun p => w1.partCols.map p.1 == w1.partCols.map (attach1 (r, pos)))
              else
                sortBy (fun a b => ewsoRowCmp w1.orderCols a.1 b.1)
                  ((indexed.map (fun p => (attach1 p, p.2))).filter
                    (fun p => w1.partCols.map p.1 == w1.partCols.map (attach1 (r, pos))))).findIdx?
              (fun p => p.2 == pos)).getD 0)) w2.winFn
       else attach1 (r, pos) c) := by
    rw [hraw, hsorted, hidx, hwin2]
  exact hfinal

/-- Optimize a single `MultiWinSpec` via `simplifyWindowFrame` (`win.frame-optimize`),
downgrading `RANGE` → `ROWS` on unique `orderCols` and lowering `UNBOUNDED PRECEDING .. UNBOUNDED FOLLOWING`
to full-partition `evalWindowAgg`. -/
def optimizeWindowFrameSpec (uniqueOrd : Bool) (w : MultiWinSpec) : WindowFramePlan :=
  simplifyWindowFrame w.partCols w.orderCols w.winFn w.frame w.winAlias uniqueOrd

/-- **Soundness of Window Frame Optimization (`win.frame-optimize`)**:
1. On unique `orderCols` per partition, `RANGE BETWEEN s AND e` equals `ROWS BETWEEN s AND e`.
2. `UNBOUNDED PRECEDING AND UNBOUNDED FOLLOWING` equals full-partition `evalWindowAgg`
   (when `orderCols = []`, or for any order-insensitive aggregate under `AggPermLaws`). -/
theorem windowFrameOpt_sound {α : Type} [Scalar α] [DecidableEq α]
    (hlaws : AggPermLaws α) (rows : List (Row α)) (w : MultiWinSpec) (uniqueOrd : Bool)
    (huniq : uniqueOrd = true → PartitionOrderKeyUnique rows w.partCols w.orderCols) :
    evalWindowFramePlan rows (optimizeWindowFrameSpec uniqueOrd w) =
      evalFramedWindow rows w.partCols w.orderCols w.winFn w.frame w.winAlias :=
  simplifyWindowFrame_sound hlaws rows w.partCols w.orderCols w.winFn w.frame w.winAlias uniqueOrd huniq

/-- Combined multi-window optimizer plan: either a merged pair sharing one partition+sort pass,
or a single frame-optimized window plan. -/
inductive MultiWinPlan where
  | mergedPair (w1 w2 : MultiWinSpec)
  | single (plan : WindowFramePlan)
  deriving Repr, DecidableEq

/-- Optimize a list of `MultiWinSpec`s by greedily merging adjacent compatible windows
with identical `(partCols, orderCols)` (and fresh alias) and applying `simplifyWindowFrame`
to remaining single windows (`win.merge` + `win.frame-optimize`). -/
def windowMergeAndFrameOpt (uniqueOrd : Bool) : List MultiWinSpec → List MultiWinPlan
  | [] => []
  | [w] => [.single (optimizeWindowFrameSpec uniqueOrd w)]
  | w1 :: w2 :: rest =>
    let canMerge :=
      w1.partCols == w2.partCols &&
      w1.orderCols == w2.orderCols &&
      !w2.partCols.contains w1.winAlias &&
      w2.orderCols.all (fun o => o.1 != w1.winAlias) &&
      match w2.winFn with
      | none => true
      | some (_, argCol) => argCol != w1.winAlias
    if canMerge then
      .mergedPair w1 w2 :: windowMergeAndFrameOpt uniqueOrd rest
    else
      .single (optimizeWindowFrameSpec uniqueOrd w1) :: windowMergeAndFrameOpt uniqueOrd (w2 :: rest)

/-- Evaluate a list of `MultiWinPlan` steps. -/
def evalMultiWinPlans {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) : List MultiWinPlan → List (Row α)
  | [] => rows
  | .mergedPair w1 w2 :: rest => evalMultiWinPlans (evalMergedTwoWindows rows w1 w2) rest
  | .single plan :: rest => evalMultiWinPlans (evalWindowFramePlan rows plan) rest

end WindowMergeAndFrameOpt

/-! ## Part 5: `matchRecognizeOptimize` (`win.row-pattern-optimize`) -/

section MatchRecognizeOptimize

/-- Regular expression over pattern variable names for `MATCH_RECOGNIZE PATTERN (...)`. -/
inductive RowPattern where
  | var (name : String)
  | seq (a b : RowPattern)
  | alt (a b : RowPattern)
  | star (p : RowPattern)
  | opt (p : RowPattern)
  deriving Repr, DecidableEq

/-- Structural size of a `RowPattern` (for termination of `matchRowPattern`). -/
def RowPattern.size : RowPattern → Nat
  | .var _ => 1
  | .seq a b => a.size + b.size + 1
  | .alt a b => a.size + b.size + 1
  | .star p => p.size + 1
  | .opt p => p.size + 1

/-- Pattern variables referenced in a `RowPattern`. -/
def RowPattern.vars : RowPattern → List String
  | .var n => [n]
  | .seq a b => a.vars ++ b.vars
  | .alt a b => a.vars ++ b.vars
  | .star p => p.vars
  | .opt p => p.vars

/-- A `MEASURES` item over a matched row trace `List (String × Row α)`. -/
structure MeasureItem (α : Type) where
  alias : String
  refVars : List String
  eval : List (String × Row α) → Option α

/-- Specification of a SQL:2016 `MATCH_RECOGNIZE` clause:
`MATCH_RECOGNIZE (PARTITION BY partCols ORDER BY orderCols MEASURES measures PATTERN pattern DEFINE defines)`. -/
structure MatchRecognizeSpec (α : Type) where
  partCols : List String
  orderCols : List (String × GraphIR.SortDir × GraphIR.NullsOrder)
  measures : List (MeasureItem α)
  pattern : RowPattern
  defines : List (String × (Row α → Bool))

/-- Look up pattern variable `v` in `defines` (SQL:2016: undefined variables default to `true`). -/
def lookupDefine {α : Type} (defines : List (String × (Row α → Bool)))
    (v : String) (r : Row α) : Bool :=
  match defines.find? (fun d => d.1 == v) with
  | some (_, pred) => pred r
  | none => true

/-- Match a `RowPattern` against a prefix of `rows` with `star`-fuel `fuel`.
Returns `some (matchedTrace, remainingRows)` on match, `none` on mismatch. -/
def matchRowPattern {α : Type} (defines : List (String × (Row α → Bool)))
    (fuel : Nat) (pat : RowPattern) (rows : List (Row α)) :
    Option (List (String × Row α) × List (Row α)) :=
  match pat with
  | .var v =>
    match rows with
    | [] => none
    | r :: rs => if lookupDefine defines v r then some ([(v, r)], rs) else none
  | .seq a b =>
    match matchRowPattern defines fuel a rows with
    | none => none
    | some (t1, rs1) =>
      match matchRowPattern defines fuel b rs1 with
      | none => none
      | some (t2, rs2) => some (t1 ++ t2, rs2)
  | .alt a b =>
    match matchRowPattern defines fuel a rows with
    | some res => some res
    | none => matchRowPattern defines fuel b rows
  | .star p =>
    match fuel with
    | 0 => some ([], rows)
    | fuel' + 1 =>
      match matchRowPattern defines fuel' p rows with
      | none => some ([], rows)
      | some (t1, rs1) =>
        if rs1.length < rows.length then
          match matchRowPattern defines fuel' (.star p) rs1 with
          | none => some (t1, rs1)
          | some (t2, rs2) => some (t1 ++ t2, rs2)
        else some (t1, rs1)
  | .opt p =>
    match matchRowPattern defines fuel p rows with
    | some res => some res
    | none => some ([], rows)
termination_by (fuel, pat.size)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (right; simp [RowPattern.size]; try omega)
    | (left; omega)

/-- Scan a sorted partition left-to-right for non-overlapping matches of `pat`. -/
def scanPartitionMatches {α : Type} (defines : List (String × (Row α → Bool)))
    (pat : RowPattern) : List (Row α) → List (List (String × Row α))
  | [] => []
  | r :: rs =>
    match matchRowPattern defines (rs.length + 1) pat (r :: rs) with
    | some (tr, rest) =>
      if rest.length < (r :: rs).length then
        tr :: scanPartitionMatches defines pat rest
      else
        scanPartitionMatches defines pat rs
    | none => scanPartitionMatches defines pat rs
termination_by l => l.length

/-- Build one output row for a matched trace `tr` inside a partition with representative `r0`. -/
def mkMatchRecognizeRow {α : Type} (spec : MatchRecognizeSpec α)
    (r0 : Row α) (tr : List (String × Row α)) : OutRow α :=
  (spec.partCols.map fun c => (c, r0 c)) ++
    (spec.measures.map fun m => (m.alias, m.eval tr))

/-- Evaluate `MATCH_RECOGNIZE` over `rows`:
partition by `partCols`, sort each partition by `orderCols`, scan for matches, and emit
partition-key + measure columns per match. -/
def evalMatchRecognize {α : Type} [Scalar α] [DecidableEq α]
    (spec : MatchRecognizeSpec α) (rows : List (Row α)) : List (OutRow α) :=
  let parts := groupBy (fun r => spec.partCols.map r) rows
  parts.flatMap fun part =>
    match part with
    | [] => []
    | r0 :: _ =>
      let sorted :=
        if spec.orderCols.isEmpty then part
        else sortBy (ewsoRowCmp spec.orderCols) part
      (scanPartitionMatches spec.defines spec.pattern sorted).map (mkMatchRecognizeRow spec r0)

/-- Prune `DEFINE` entries whose variable name appears in neither `PATTERN` nor `MEASURES`
(`win.row-pattern-optimize`). -/
def matchRecognizeOptimize {α : Type} (spec : MatchRecognizeSpec α) : MatchRecognizeSpec α :=
  let keepVars := spec.pattern.vars ++ spec.measures.flatMap MeasureItem.refVars
  { spec with defines := spec.defines.filter fun d => keepVars.contains d.1 }

private theorem ewso_lookupDefine_filter {α : Type}
    (keepVars : List String) (v : String) (hv : v ∈ keepVars) (r : Row α) :
    ∀ defines : List (String × (Row α → Bool)),
      lookupDefine (defines.filter fun d => keepVars.contains d.1) v r =
        lookupDefine defines v r
  | [] => rfl
  | (w, pred) :: rest => by
    simp only [List.filter_cons, lookupDefine, List.find?_cons]
    by_cases hwv : (w == v) = true
    · have hw : w = v := beq_iff_eq.mp hwv
      subst hw
      have hkeep : keepVars.contains w = true := List.contains_iff_mem.mpr hv
      simp [hv, hkeep, hwv]
    · have hwv_f : (w == v) = false := Bool.eq_false_iff.mpr hwv
      cases hkeep : keepVars.contains w
      · simp only [Bool.false_eq_true, ↓reduceIte, hwv_f]
        exact ewso_lookupDefine_filter keepVars v hv r rest
      · simp only [↓reduceIte, List.find?_cons, hwv_f]
        exact ewso_lookupDefine_filter keepVars v hv r rest

private theorem ewso_matchRowPattern_congr {α : Type}
    (d1 d2 : List (String × (Row α → Bool))) :
    ∀ (fuel : Nat) (pat : RowPattern) (rows : List (Row α)),
      (∀ v ∈ pat.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r) →
      matchRowPattern d1 fuel pat rows = matchRowPattern d2 fuel pat rows := by
  intro fuel
  induction fuel with
  | zero =>
    intro pat
    induction pat with
    | var v =>
      intro rows h
      cases rows with
      | nil => simp [matchRowPattern]
      | cons r rs =>
        rw [matchRowPattern.eq_def, matchRowPattern.eq_def]
        dsimp only []
        rw [h v (by simp [RowPattern.vars]) r]
    | seq a b iha ihb =>
      intro rows h
      have ha : ∀ v ∈ a.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r :=
        fun v hv => h v (List.mem_append_left _ hv)
      have hb : ∀ v ∈ b.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r :=
        fun v hv => h v (List.mem_append_right _ hv)
      rw [matchRowPattern.eq_def, matchRowPattern.eq_def]
      dsimp only []
      rw [iha rows ha]
      cases matchRowPattern d2 0 a rows with
      | none => rfl
      | some res =>
        rcases res with ⟨t1, rs1⟩
        dsimp only []
        rw [ihb rs1 hb]
    | alt a b iha ihb =>
      intro rows h
      have ha : ∀ v ∈ a.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r :=
        fun v hv => h v (List.mem_append_left _ hv)
      have hb : ∀ v ∈ b.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r :=
        fun v hv => h v (List.mem_append_right _ hv)
      rw [matchRowPattern.eq_def, matchRowPattern.eq_def]
      dsimp only []
      rw [iha rows ha, ihb rows hb]
    | star p _ =>
      intro rows _
      rw [matchRowPattern.eq_def, matchRowPattern.eq_def]
    | opt p ihp =>
      intro rows h
      rw [matchRowPattern.eq_def, matchRowPattern.eq_def]
      dsimp only []
      rw [ihp rows h]
  | succ fuel' ihFuel =>
    intro pat
    induction pat with
    | var v =>
      intro rows h
      cases rows with
      | nil => simp [matchRowPattern]
      | cons r rs =>
        rw [matchRowPattern.eq_def, matchRowPattern.eq_def]
        dsimp only []
        rw [h v (by simp [RowPattern.vars]) r]
    | seq a b iha ihb =>
      intro rows h
      have ha : ∀ v ∈ a.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r :=
        fun v hv => h v (List.mem_append_left _ hv)
      have hb : ∀ v ∈ b.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r :=
        fun v hv => h v (List.mem_append_right _ hv)
      rw [matchRowPattern.eq_def, matchRowPattern.eq_def]
      dsimp only []
      rw [iha rows ha]
      cases matchRowPattern d2 (fuel' + 1) a rows with
      | none => rfl
      | some res =>
        rcases res with ⟨t1, rs1⟩
        dsimp only []
        rw [ihb rs1 hb]
    | alt a b iha ihb =>
      intro rows h
      have ha : ∀ v ∈ a.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r :=
        fun v hv => h v (List.mem_append_left _ hv)
      have hb : ∀ v ∈ b.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r :=
        fun v hv => h v (List.mem_append_right _ hv)
      rw [matchRowPattern.eq_def, matchRowPattern.eq_def]
      dsimp only []
      rw [iha rows ha, ihb rows hb]
    | star p _ =>
      intro rows h
      have hp : ∀ v ∈ p.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r := h
      rw [matchRowPattern.eq_def, matchRowPattern.eq_def]
      dsimp only []
      rw [ihFuel p rows hp]
      cases matchRowPattern d2 fuel' p rows with
      | none => rfl
      | some res =>
        rcases res with ⟨t1, rs1⟩
        dsimp only []
        split
        · rw [ihFuel (.star p) rs1 hp]
        · rfl
    | opt p ihp =>
      intro rows h
      rw [matchRowPattern.eq_def, matchRowPattern.eq_def]
      dsimp only []
      rw [ihp rows h]

private theorem ewso_scanPartitionMatches_congr {α : Type}
    (d1 d2 : List (String × (Row α → Bool))) (pat : RowPattern)
    (h : ∀ v ∈ pat.vars, ∀ r, lookupDefine d1 v r = lookupDefine d2 v r) :
    ∀ rows : List (Row α),
      scanPartitionMatches d1 pat rows = scanPartitionMatches d2 pat rows := by
  suffices aux : ∀ (n : Nat) (rows : List (Row α)), rows.length ≤ n →
      scanPartitionMatches d1 pat rows = scanPartitionMatches d2 pat rows from
    fun rows => aux rows.length rows (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro rows hlen; cases rows with | nil => simp [scanPartitionMatches] | cons _ _ => simp at hlen
  | succ m ih =>
    intro rows hlen
    cases rows with
    | nil => simp [scanPartitionMatches]
    | cons r rs =>
      have hrs : rs.length ≤ m := Nat.le_of_succ_le_succ hlen
      rw [scanPartitionMatches, scanPartitionMatches, ewso_matchRowPattern_congr d1 d2 _ pat _ h]
      cases matchRowPattern d2 (rs.length + 1) pat (r :: rs) with
      | none => exact ih rs hrs
      | some res =>
        rcases res with ⟨tr, rest⟩
        dsimp only []
        split
        · rename_i hlt
          congr 1
          exact ih rest (Nat.le_trans (Nat.le_of_lt_succ hlt) hrs)
        · exact ih rs hrs

/-- **Soundness of `MATCH_RECOGNIZE` Filter Pushdown (`win.row-pattern-optimize`)**:
Pushing a predicate depending only on `PARTITION BY` columns `pk` below `MATCH_RECOGNIZE`
preserves exact matched output rows. -/
theorem matchRecognize_filterPushdown_sound {α : Type} [Scalar α] [DecidableEq α]
    (spec : MatchRecognizeSpec α) (rows : List (Row α))
    (rowPred : Row α → Bool) (outPred : OutRow α → Bool)
    (hdep : RowPredDependsOn spec.partCols rowPred)
    (hmatch : ∀ (r0 : Row α) (tr : List (String × Row α)),
      outPred (mkMatchRecognizeRow spec r0 tr) = rowPred r0) :
    (evalMatchRecognize spec rows).filter outPred =
      evalMatchRecognize spec (rows.filter rowPred) := by
  unfold evalMatchRecognize
  dsimp only []
  rw [groupBy_filter_of_key_invariant (fun r => spec.partCols.map r) rowPred hdep rows]
  rw [List.filter_flatMap]
  induction (groupBy (fun r => spec.partCols.map r) rows) with
  | nil => rfl
  | cons part rest ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases part with
    | nil =>
      simp only [List.filter_nil, List.nil_append, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | cons r0 rs =>
      dsimp only []
      cases hpr : rowPred r0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hnil :
            ((scanPartitionMatches spec.defines spec.pattern
              (if spec.orderCols.isEmpty then r0 :: rs
               else sortBy (ewsoRowCmp spec.orderCols) (r0 :: rs))).map
              (mkMatchRecognizeRow spec r0)).filter outPred = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro out hout hop
          obtain ⟨tr, _, rfl⟩ := List.mem_map.mp hout
          rw [hmatch, hpr] at hop
          exact Bool.noConfusion hop
        rw [hnil, List.nil_append, ih]
      · simp only [↓reduceIte, List.flatMap_cons]
        have hall :
            ((scanPartitionMatches spec.defines spec.pattern
              (if spec.orderCols.isEmpty then r0 :: rs
               else sortBy (ewsoRowCmp spec.orderCols) (r0 :: rs))).map
              (mkMatchRecognizeRow spec r0)).filter outPred =
            (scanPartitionMatches spec.defines spec.pattern
              (if spec.orderCols.isEmpty then r0 :: rs
               else sortBy (ewsoRowCmp spec.orderCols) (r0 :: rs))).map
              (mkMatchRecognizeRow spec r0) := by
          apply List.filter_eq_self.mpr
          intro out hout
          obtain ⟨tr, _, rfl⟩ := List.mem_map.mp hout
          rw [hmatch, hpr]
        rw [hall, ih]

/-- **Soundness of `MATCH_RECOGNIZE` Unreferenced `DEFINE` Pruning (`win.row-pattern-optimize`)**:
Pruning `DEFINE` variables not appearing in `PATTERN` or `MEASURES` preserves exact matched rows. -/
theorem matchRecognize_pruneDefines_sound {α : Type} [Scalar α] [DecidableEq α]
    (spec : MatchRecognizeSpec α) (rows : List (Row α)) :
    evalMatchRecognize (matchRecognizeOptimize spec) rows =
      evalMatchRecognize spec rows := by
  unfold evalMatchRecognize matchRecognizeOptimize
  simp only []
  apply congrArg List.flatten
  apply List.map_congr_left
  intro part _
  cases part with
  | nil => rfl
  | cons r0 rs =>
    dsimp only []
    have hmk : mkMatchRecognizeRow
        { spec with defines := spec.defines.filter fun d =>
            (spec.pattern.vars ++ spec.measures.flatMap MeasureItem.refVars).contains d.1 } r0 =
        mkMatchRecognizeRow spec r0 := rfl
    rw [hmk]
    congr 1
    apply ewso_scanPartitionMatches_congr
    intro v hv r
    exact ewso_lookupDefine_filter
      (spec.pattern.vars ++ spec.measures.flatMap MeasureItem.refVars)
      v (List.mem_append_left _ hv) r spec.defines

end MatchRecognizeOptimize

end CypherLean.Sql
