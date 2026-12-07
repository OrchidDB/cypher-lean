import CypherLean.Sql.Traverse

/-!
# Certified Subquery Pullout, `IN`-to-`EXISTS`, Window Partition Pushdown, and Top-K Rank

Four formally verified SQL optimization components with zero `sorry`:

1. **`subq.sj-table-pullout` (`sjTablePullout`)**:
   Pulls a primary-key-unique node table `dim` out of a correlated `EXISTS` subquery
   into the outer `FROM` clause when `subFilter` equates every primary-key column of `dim`
   to an outer-scoped expression (`l ≤ lvl`). Under `ValidDb m db`, at most one row of
   `db dim` matches per outer row, preserving `evalQuery` row-for-row.

2. **`subq.in-to-exists` (`inToExists`)**:
   Rewrites `WHERE` conjuncts `.fn "__pg_quant" [lhs, .sub (.mk false [(rhs, _)] iFroms iFilter none [] 0 none), .lit (.string "= ANY")]`
   into `.exists (.mk false [(.lit (.int 1), "_")] iFroms (iFilter ++ [.cmp .eq (shiftExpr (lvl + 1) lhs) rhs]) none [] 0 none)`,
   proved sound under `InSubquerySemantics α` for single-row `= ANY` subqueries.

3. **`win.join-pushdown` (`evalWindowAgg_filter_partition`)**:
   Algebraic commutation of `evalWindowAgg` with any filter predicate `P` depending only
   on the partition key `partCols.map r`.

4. **`subq.correlate-topn-to-rank` (`correlateTopN_eq_partitionedTopK`, `renderTopKWindowSql`)**:
   Exact equivalence between correlated Top-K per partition and partitioned
   `ROW_NUMBER() OVER (PARTITION BY ... ORDER BY ...) <= K`, plus standard SQL rendering.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## Component 1: `subq.sj-table-pullout` (`sjTablePullout`) -/

/-- Column remapping when pulling a single-table `EXISTS` subquery from level `lvl + 1`
into outer `FROM` position `newPos` at level `lvl`:
- `(lvl + 1, 0, c) ↦ (lvl, newPos, c)`
- `(l, p, c)` with `l > lvl + 1 ↦ (l - 1, p, c)`
- `(l, p, c)` with `l ≤ lvl ↦ (l, p, c)` -/
def pulloutRemap (lvl newPos : Nat) (l p : Nat) (c : String) : Expr :=
  if l == lvl + 1 then .col lvl newPos c
  else if l > lvl + 1 then .col (l - 1) p c
  else .col l p c

/-- Column validity guard for `subFilter` pulled out of `EXISTS` at level `lvl + 1` into
outer `FROM` width `newPos`: references at `lvl` stay `< newPos` and references at
`lvl + 1` use position `0`. -/
def subFilterPulloutOk (lvl newPos : Nat) (l p : Nat) (_ : String) : Bool :=
  (l != lvl || p < newPos) && (l != lvl + 1 || p == 0)

/-- Outer scope guard: references at level `lvl` stay strictly below `newPos`. -/
def outerPosOk (lvl newPos : Nat) (l p : Nat) (_ : String) : Bool :=
  l != lvl || p < newPos

/-- True when `e` equates the inner column `(.col (lvl + 1) 0 k)` (in either operand order)
to an outer expression referencing only levels `≤ lvl`. -/
def isPkEqExpr (lvl : Nat) (k : String) : Expr → Bool
  | .cmp .eq (.col l 0 c) rhs =>
    l == lvl + 1 && c == k && rhs.allCols none (fun l' _ _ => l' ≤ lvl) 0
  | .cmp .eq lhs (.col l 0 c) =>
    l == lvl + 1 && c == k && lhs.allCols none (fun l' _ _ => l' ≤ lvl) 0
  | _ => false

/-- Match an `EXISTS` predicate over a single node table `dim` in `m.nodes` with non-empty
primary key `pk`, ungrouped, offset 0, `lim' ≠ some 0`, where `subFilter` equates every
`k ∈ pk` to an outer expression (`l ≤ lvl`) and satisfies `subFilterPulloutOk`. -/
def matchSjPulloutExists (m : Mapping) (lvl newPos : Nat) : Expr → Option (String × List Expr)
  | .exists (.mk _ _ [.item (.table dim)] subFilter none _ 0 lim') =>
    if lim' == some 0 then none
    else
      match m.nodes.find? (fun nm => nm.table == dim && !nm.key.isEmpty) with
      | some nm =>
        if nm.key.all (fun k => subFilter.any (isPkEqExpr lvl k)) &&
           exprsAllCols none (subFilterPulloutOk lvl newPos) 0 subFilter then
          some (dim, subFilter)
        else none
      | none => none
  | _ => none

/-- Find the first pullout-eligible `EXISTS` conjunct in `filter`, returning
`(dim, subFilter, restFilter)` where `restFilter` preserves the order of all other conjuncts. -/
def extractSjPullout (m : Mapping) (lvl newPos : Nat) :
    List Expr → Option (String × List Expr × List Expr)
  | [] => none
  | e :: rest =>
    match matchSjPulloutExists m lvl newPos e with
    | some (dim, subFilter) => some (dim, subFilter, rest)
    | none =>
      match extractSjPullout m lvl newPos rest with
      | some (dim, subFilter, rest') => some (dim, subFilter, e :: rest')
      | none => none

/-- Pull one PK-unique `EXISTS` node table into the outer `FROM` of a `Select` at depth `lvl`. -/
def sjTablePulloutSelect (m : Mapping) (lvl : Nat) : Select → Select
  | q@(.mk d items froms filter none ord off lim) =>
    let newPos := width froms
    match extractSjPullout m lvl newPos filter with
    | some (dim, subFilter, restFilter) =>
      if itemsAllCols none (outerPosOk lvl newPos) 0 items &&
         exprsAllCols none (outerPosOk lvl newPos) 0 restFilter then
        let froms' := froms ++ [.item (.table dim)]
        let subFilter' := exprsMapCols none (pulloutRemap lvl newPos) 0 subFilter
        .mk d items froms' (restFilter ++ subFilter') none ord off lim
      else q
    | none => q
  | q => q

/-- Certified `subq.sj-table-pullout` pass (bottom-up over the full query). -/
def sjTablePullout (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (sjTablePulloutSelect m) 0

private theorem sjTablePulloutSelect_outputNames (m : Mapping) (lvl : Nat) (q : Select) :
    (sjTablePulloutSelect m lvl q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      simp only [sjTablePulloutSelect]
      cases extractSjPullout m lvl (width froms) filter with
      | none => rfl
      | some res =>
        rcases res with ⟨dim, subFilter, restFilter⟩
        dsimp only
        split <;> rfl

theorem sjTablePullout_outputNames (m : Mapping) (q : Query) :
    (sjTablePullout m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (sjTablePulloutSelect_outputNames m) 0 q

section SjPulloutSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem isEmpty_map' {β γ : Type} (f : β → γ) :
    ∀ (xs : List β), (xs.map f).isEmpty = xs.isEmpty
  | [] => rfl
  | _ :: _ => rfl

private theorem uniqueBy_isEmpty' {β γ : Type} [DecidableEq β] (f : γ → β) :
    ∀ (xs : List γ), (uniqueBy f xs).isEmpty = xs.isEmpty
  | [] => rfl
  | x :: xs => by
    simp only [uniqueBy, List.isEmpty_cons]
    split
    · rename_i hany
      cases xs with
      | nil => simp at hany
      | cons y ys =>
        rw [uniqueBy_isEmpty' f (y :: ys)]
        rfl
    · rfl

private theorem insertBy_isEmpty' {β : Type} (cmp : β → β → Bool) (x : β) :
    ∀ (ys : List β), (insertBy cmp x ys).isEmpty = false
  | [] => rfl
  | _ :: _ => by simp only [insertBy]; split <;> rfl

private theorem foldl_insertBy_isEmpty' {β : Type} (cmp : β → β → Bool) :
    ∀ (xs acc : List β),
      (xs.foldl (fun acc x => insertBy cmp x acc) acc).isEmpty = (acc.isEmpty && xs.isEmpty)
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, foldl_insertBy_isEmpty' cmp xs, insertBy_isEmpty']
    simp

private theorem sortBy_isEmpty' {β : Type} (cmp : β → β → Bool) (xs : List β) :
    (sortBy cmp xs).isEmpty = xs.isEmpty := by
  unfold sortBy
  rw [foldl_insertBy_isEmpty']
  simp

private theorem window_zero_isEmpty' {β : Type} (lim : Option Nat) (rows : List β) :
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

private theorem evalSelect_singleTable_isEmpty (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (dim : String) (subFilter : List Expr)
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (lim : Option Nat)
    (hlim : lim ≠ some 0) :
    (evalSelect db S (.mk d items [.item (.table dim)] subFilter none ord 0 lim)).isEmpty =
      ((db dim).filter fun r => holdsAll db (S ++ [[r]]) subFilter).isEmpty := by
  unfold evalSelect
  rw [window_zero_isEmpty']
  have hlimF : (lim == some 0) = false := beq_false_of_ne hlim
  rw [hlimF, Bool.false_or]
  unfold orderRows
  rw [sortBy_isEmpty']
  have hdis : (if d then uniqueBy id ((List.map (fun lv => (lv, [lv]))
      ((evalFroms db S [.item (.table dim)] [[]]).filter fun lv => holdsAll db (S ++ [lv]) subFilter)).map
      fun p => evalItems db (S ++ [p.1]) p.2 items)
      else ((List.map (fun lv => (lv, [lv]))
      ((evalFroms db S [.item (.table dim)] [[]]).filter fun lv => holdsAll db (S ++ [lv]) subFilter)).map
      fun p => evalItems db (S ++ [p.1]) p.2 items)).isEmpty =
      ((evalFroms db S [.item (.table dim)] [[]]).filter fun lv => holdsAll db (S ++ [lv]) subFilter).isEmpty := by
    cases d <;> simp only [↓reduceIte, Bool.false_eq_true, uniqueBy_isEmpty', isEmpty_map']
  rw [hdis]
  simp only [evalFroms, evalItem, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.nil_append, List.filter_map, isEmpty_map']
  rfl

/-- Framing for outer expressions (`l ≤ lvl`): evaluating at stacks agreeing on levels `≤ lvl`
produces the exact same value. -/
private theorem evalExpr_outerOnly_eq (db : Tables α) (lvl : Nat)
    (S1 S2 : Stack α) (hAgree : ∀ l ≤ lvl, S1[l]? = S2[l]?)
    (hlen1 : lvl < S1.length) (hlen2 : lvl < S2.length)
    (e : Expr) (he : e.allCols none (fun l _ _ => l ≤ lvl) 0 = true) :
    evalExpr db S2 [] e = evalExpr db S1 [] e := by
  refine evalExpr_allCols_congr
    (R := fun _ T1 T2 => (∀ l ≤ lvl, T1[l]? = T2[l]?) ∧ lvl < T1.length ∧ lvl < T2.length)
    ?_ (fun _ _ _ _ h => by simp at h) ?_ ⟨hAgree, hlen1, hlen2⟩ .nil e he
  · intro _ T1 T2 lv ⟨hA, h1, h2⟩
    refine ⟨fun l hl => ?_, by simp; omega, by simp; omega⟩
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact hA l hl
  · intro _ T1 T2 l pos c ⟨hA, _, _⟩ hp
    simp only [decide_eq_true_eq] at hp
    simp only [lookupCol, hA l hp]

/-- Framing for `outerPosOk lvl newPos`: appending one row `r` to level `lvl` (which has
length `newPos`) preserves evaluation of `items` and `restFilter`. -/
private theorem outerPosOkSpec (db : Tables α) (lvl newPos : Nat)
    (S : Stack α) (lv : Level α) (r : Row α)
    (hS : S.length = lvl) (hlv : lv.length = newPos) :
    MapColsSpec db none (outerPosOk lvl newPos) Expr.col
      (fun _ S1 S2 => ∃ ext : Stack α,
        S1 = S ++ (lv :: ext) ∧ S2 = S ++ ((lv ++ [r]) :: ext)) :=
  MapColsSpec.of_col
    (fun _ _ _ lv' ⟨ext, h1, h2⟩ _ =>
      ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩)
    (fun _ _ _ _ h => by simp at h)
    (fun _ S1 S2 l pos c ⟨ext, h1, h2⟩ hp => by
      subst h1; subst h2
      simp only [outerPosOk, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hp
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

/-- Soundness of `pulloutRemap lvl newPos`: maps stack `S ++ [lv, [r]] ++ ext` to
`S ++ [lv ++ [r]] ++ ext`. -/
private theorem pulloutRemapSpec (db : Tables α) (lvl newPos : Nat)
    (S : Stack α) (lv : Level α) (r : Row α)
    (hS : S.length = lvl) (hlv : lv.length = newPos) :
    MapColsSpec db none (subFilterPulloutOk lvl newPos) (pulloutRemap lvl newPos)
      (fun _ S1 S2 => ∃ ext : Stack α,
        S1 = S ++ (lv :: [r] :: ext) ∧ S2 = S ++ ((lv ++ [r]) :: ext)) where
  push _ _ _ lv' hR _ := by
    rcases hR with ⟨ext, h1, h2⟩
    exact ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩
  onStop _ _ _ _ h := by simp at h
  onCol _ S1 S2 _ _ l pos c hR _ hp := by
    rcases hR with ⟨ext, h1, h2⟩
    subst h1; subst h2
    simp only [subFilterPulloutOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq, beq_iff_eq] at hp
    simp only [pulloutRemap]
    by_cases h1 : l = lvl + 1
    · subst h1
      have hpos : pos = 0 := by rcases hp.2 with h | h; exact absurd rfl h; exact h
      subst hpos
      simp only [beq_self_eq_true, ↓reduceIte, evalExpr, lookupCol]
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have hsub1 : lvl + 1 - S.length = 1 := by omega
      have hsub2 : lvl - S.length = 0 := by omega
      rw [hsub1, hsub2]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [List.getElem?_append_right (by omega)]
      simp [hlv]
    · have h1f : (l == lvl + 1) = false := beq_false_of_ne h1
      simp only [h1f, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : l > lvl + 1
      · rw [if_pos hgt]
        simp only [evalExpr, lookupCol]
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have hsub1 : l - 1 - S.length = (l - S.length - 2) + 1 := by omega
        have hsub2 : l - S.length = (l - S.length - 2) + 2 := by omega
        rw [hsub1, hsub2]
        simp
      · rw [if_neg hgt]
        simp only [evalExpr, lookupCol]
        by_cases hlt : l < S.length
        · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
        · have heq : l = lvl := by omega
          subst heq
          have hpos : pos < newPos := by rcases hp.1 with h | h; exact absurd rfl h; exact h
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          simp only [hS, Nat.sub_self, List.getElem?_cons_zero]
          rw [List.getElem?_append_left (by omega)]

/-- If a list has pairwise distinct keys `f` and predicate `P` forces all surviving elements
to share the same key `f`, then filtering by `P` yields at most one element. -/
private theorem filter_length_le_one_of_pairwise {β γ : Type}
    (f : β → γ) (P : β → Bool) :
    ∀ (xs : List β),
      xs.Pairwise (fun a b => f a ≠ f b) →
      (∀ a ∈ xs, ∀ b ∈ xs, P a = true → P b = true → f a = f b) →
      (xs.filter P).length ≤ 1
  | [], _, _ => by simp
  | x :: xs, hpw, hsame => by
    rw [List.pairwise_cons] at hpw
    simp only [List.filter_cons]
    cases hPx : P x with
    | false =>
      exact filter_length_le_one_of_pairwise f P xs hpw.2
        (fun a ha b hb hPa hPb => hsame a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hPa hPb)
    | true =>
      have hnil : xs.filter P = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy hPy
        exact hpw.1 y hy (hsame x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy) hPx hPy)
      simp [hnil]

private theorem eq_of_cmp_outer (db : Tables α) (S : Stack α) (lv : Level α)
    (k : String) (other : Expr) (hother : other.allCols none (fun l' _ _ => l' ≤ S.length) 0 = true)
    (r₁ r₂ : Row α)
    (h1 : isTrue (cmpCell .eq (r₁ k) (evalExpr db (S ++ [lv, [r₁]]) [] other)) = true)
    (h2 : isTrue (cmpCell .eq (r₂ k) (evalExpr db (S ++ [lv, [r₂]]) [] other)) = true) :
    r₁ k = r₂ k := by
  have hAgree : ∀ l ≤ S.length, (S ++ [lv, [r₁]])[l]? = (S ++ [lv, [r₂]])[l]? := by
    intro l hl
    by_cases hlt : l < S.length
    · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
    · have heq : l = S.length := by omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), List.getElem?_append_right (Nat.le_refl _)]
      simp
  have heq := evalExpr_outerOnly_eq db S.length _ _ hAgree (by simp) (by simp) other hother
  rw [isTrue_cmpCell_eq_iff] at h1 h2
  obtain ⟨v1, hr1, hv1⟩ := h1
  obtain ⟨v2, hr2, hv2⟩ := h2
  rw [hr1, hr2, ← hv1, ← hv2, heq]

private theorem isPkEqExpr_eq_col (db : Tables α) (S : Stack α) (lv : Level α)
    (k : String) (e : Expr) (hpk : isPkEqExpr S.length k e = true)
    (r₁ r₂ : Row α)
    (h1 : isTrue (evalExpr db (S ++ [lv, [r₁]]) [] e) = true)
    (h2 : isTrue (evalExpr db (S ++ [lv, [r₂]]) [] e) = true) :
    r₁ k = r₂ k := by
  have hlookup : ∀ (r : Row α), evalExpr db (S ++ [lv, [r]]) [] (.col (S.length + 1) 0 k) = r k := by
    intro r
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
              simp only [isPkEqExpr, Bool.and_eq_true, beq_iff_eq] at hpk
              obtain ⟨⟨hl1, hc1⟩, hrhs⟩ := hpk
              subst hl1; subst hc1
              rw [evalExpr, hlookup] at h1 h2
              exact eq_of_cmp_outer db S lv c1 (.col l2 0 c2) hrhs r₁ r₂ h1 h2
            | succ p2' =>
              simp only [isPkEqExpr, Bool.and_eq_true, beq_iff_eq] at hpk
              obtain ⟨⟨hl1, hc1⟩, hrhs⟩ := hpk
              subst hl1; subst hc1
              rw [evalExpr, hlookup] at h1 h2
              exact eq_of_cmp_outer db S lv c1 (.col l2 (p2' + 1) c2) hrhs r₁ r₂ h1 h2
          | _ =>
            simp only [isPkEqExpr, Bool.and_eq_true, beq_iff_eq] at hpk
            obtain ⟨⟨hl1, hc1⟩, hrhs⟩ := hpk
            subst hl1; subst hc1
            rw [evalExpr, hlookup] at h1 h2
            exact eq_of_cmp_outer db S lv c1 _ hrhs r₁ r₂ h1 h2
        | succ p1' =>
          cases b with
          | col l2 p2 c2 =>
            cases p2 with
            | zero =>
              simp only [isPkEqExpr, Bool.and_eq_true, beq_iff_eq] at hpk
              obtain ⟨⟨hl2, hc2⟩, hlhs⟩ := hpk
              subst hl2; subst hc2
              rw [evalExpr, hlookup, cmpCell_eq_comm] at h1 h2
              exact eq_of_cmp_outer db S lv c2 (.col l1 (p1' + 1) c1) hlhs r₁ r₂ h1 h2
            | succ _ => simp [isPkEqExpr] at hpk
          | _ => simp [isPkEqExpr] at hpk
      | _ =>
        cases b with
        | col l2 p2 c2 =>
          cases p2 with
          | zero =>
            simp only [isPkEqExpr, Bool.and_eq_true, beq_iff_eq] at hpk
            obtain ⟨⟨hl2, hc2⟩, hlhs⟩ := hpk
            subst hl2; subst hc2
            rw [evalExpr, hlookup, cmpCell_eq_comm] at h1 h2
            exact eq_of_cmp_outer db S lv c2 _ hlhs r₁ r₂ h1 h2
          | succ _ => simp [isPkEqExpr] at hpk
        | _ => simp [isPkEqExpr] at hpk
    | ne | lt | le | gt | ge => simp [isPkEqExpr] at hpk
  | _ => simp [isPkEqExpr] at hpk

private theorem extractSjPullout_holdsAll (m : Mapping) (lvl newPos : Nat)
    (db : Tables α) (T : Stack α) :
    ∀ (filter : List Expr) (dim : String) (subFilter restFilter : List Expr),
      extractSjPullout m lvl newPos filter = some (dim, subFilter, restFilter) →
      ∃ e, matchSjPulloutExists m lvl newPos e = some (dim, subFilter) ∧
        holdsAll db T filter = (holdsAll db T restFilter && isTrue (evalExpr db T [] e))
  | [], _, _, _, h => by simp [extractSjPullout] at h
  | e :: rest, dim, subFilter, restFilter, h => by
    simp only [extractSjPullout] at h
    cases hm : matchSjPulloutExists m lvl newPos e with
    | some p =>
      rw [hm] at h
      rcases p with ⟨dim', sf'⟩
      cases h
      exact ⟨e, hm, by simp [holdsAll, Bool.and_comm]⟩
    | none =>
      rw [hm] at h
      cases he : extractSjPullout m lvl newPos rest with
      | none => rw [he] at h; cases h
      | some res =>
        rw [he] at h
        rcases res with ⟨dim', sf', rf'⟩
        cases h
        obtain ⟨e0, hm0, hhold⟩ := extractSjPullout_holdsAll m lvl newPos db T rest dim subFilter rf' he
        refine ⟨e0, hm0, ?_⟩
        simp only [holdsAll, hhold, Bool.and_assoc]

private theorem matchSjPulloutExists_spec (m : Mapping) (lvl newPos : Nat)
    (db : Tables α) (T : Stack α) (e : Expr) (dim : String) (subFilter : List Expr)
    (hMatch : matchSjPulloutExists m lvl newPos e = some (dim, subFilter)) :
    (∃ nm ∈ m.nodes, nm.table = dim ∧ !nm.key.isEmpty ∧
      nm.key.all (fun k => subFilter.any (isPkEqExpr lvl k)) = true ∧
      exprsAllCols none (subFilterPulloutOk lvl newPos) 0 subFilter = true) ∧
    isTrue (evalExpr db T [] e) =
      !((db dim).filter fun r => holdsAll db (T ++ [[r]]) subFilter).isEmpty := by
  unfold matchSjPulloutExists at hMatch
  split at hMatch
  · rename_i d' subItems dim' subFilter' subOrd lim'
    by_cases hlim0 : lim' = some 0
    · simp [hlim0] at hMatch
    · have hlim0F : (lim' == some 0) = false := beq_false_of_ne hlim0
      simp only [hlim0F, Bool.false_eq_true, ↓reduceIte] at hMatch
      cases hfind : m.nodes.find? (fun nm => nm.table == dim' && !nm.key.isEmpty) with
      | none => rw [hfind] at hMatch; cases hMatch
      | some nm =>
        rw [hfind] at hMatch
        dsimp only at hMatch
        split at hMatch
        · rename_i hSubOk
          cases hMatch
          simp only [Bool.and_eq_true] at hSubOk
          have hnmMem : nm ∈ m.nodes := List.mem_of_find?_eq_some hfind
          have hnmPred := List.find?_some hfind
          simp only [Bool.and_eq_true, beq_iff_eq] at hnmPred
          refine ⟨⟨nm, hnmMem, hnmPred.1, hnmPred.2, hSubOk.1, hSubOk.2⟩, ?_⟩
          simp only [evalExpr, isTrue_ofBool]
          rw [evalSelect_singleTable_isEmpty db T d' subItems dim subFilter subOrd lim' hlim0]
        · cases hMatch
  · cases hMatch

private theorem sjTablePulloutSelect_sound (m : Mapping) (db : Tables α) (hv : ValidDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (sjTablePulloutSelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      simp only [sjTablePulloutSelect]
      cases hex : extractSjPullout m S.length (width froms) filter with
      | none => rfl
      | some res =>
        rcases res with ⟨dim, subFilter, restFilter⟩
        dsimp only
        split
        · rename_i hguard
          simp only [Bool.and_eq_true] at hguard
          obtain ⟨hItemsOk, hRestOk⟩ := hguard
          obtain ⟨eEx, hMatch, _⟩ :=
            extractSjPullout_holdsAll m S.length (width froms) db (S ++ [[]]) filter dim subFilter restFilter hex
          obtain ⟨⟨nm, hnmMem, hnmTbl, _, hPkEqs, hSubColsOk⟩, _⟩ :=
            matchSjPulloutExists_spec m S.length (width froms) db (S ++ [[]]) eEx dim subFilter hMatch
          have hPairwise : (db dim).Pairwise (fun r s => nm.key.map r ≠ nm.key.map s) := by
            rw [← hnmTbl]; exact (hv.1 nm hnmMem).2
          unfold evalSelect
          apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
          rw [evalFroms_append]
          simp only [evalFroms, evalItem]
          have hKept : Forall2
              (fun lv2 lv1 => ∃ r, lv2 = lv1 ++ [r] ∧ lv1.length = width froms)
              (((evalFroms db S froms [[]]).flatMap fun lv => (db dim).map fun r => lv ++ [r]).filter
                fun lv' => holdsAll db (S ++ [lv']) (restFilter ++ exprsMapCols none (pulloutRemap S.length (width froms)) 0 subFilter))
              ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter) := by
            have hFromLen : ∀ lv ∈ evalFroms db S froms [[]], lv.length = width froms := by
              intro lv hlv
              have := evalFroms_width_eq db S froms 0 [[]] (fun _ h => by simp at h; simp [h]) lv hlv
              simpa using this
            rw [List.filter_flatMap]
            have hRhsFlat : ∀ (xs : List (Level α)) (p : Level α → Bool),
                xs.filter p = xs.flatMap fun lv => if p lv then [lv] else [] := by
              intro xs p
              induction xs with
              | nil => rfl
              | cons x xs ih =>
                simp only [List.filter_cons, List.flatMap_cons, ih]
                split <;> simp
            rw [hRhsFlat]
            refine Forall2.flatMap_same fun lv hlv => ?_
            have hlvLen : lv.length = width froms := hFromLen lv hlv
            obtain ⟨e0, hMatch0, hHoldsLv⟩ :=
              extractSjPullout_holdsAll m S.length (width froms) db (S ++ [lv]) filter dim subFilter restFilter hex
            obtain ⟨_, hExVal⟩ :=
              matchSjPulloutExists_spec m S.length (width froms) db (S ++ [lv]) e0 dim subFilter hMatch0
            have hFilterRel : holdsAll db (S ++ [lv]) filter =
                (holdsAll db (S ++ [lv]) restFilter &&
                 !((db dim).filter fun r => holdsAll db (S ++ [lv, [r]]) subFilter).isEmpty) := by
              rw [hHoldsLv, hExVal]
              simp [List.append_assoc]
            rw [List.filter_map]
            have hPredEq : ∀ r ∈ db dim,
                holdsAll db (S ++ [lv ++ [r]])
                  (restFilter ++ exprsMapCols none (pulloutRemap S.length (width froms)) 0 subFilter) =
                (holdsAll db (S ++ [lv]) restFilter && holdsAll db (S ++ [lv, [r]]) subFilter) := by
              intro r _
              rw [holdsAll_append, holdsAll_eq_evalValues, holdsAll_eq_evalValues,
                holdsAll_eq_evalValues, holdsAll_eq_evalValues]
              have hRestEq : evalValues db (S ++ [lv ++ [r]]) [] restFilter =
                  evalValues db (S ++ [lv]) [] restFilter := by
                simpa only [exprsMapCols_id none 0 restFilter] using
                  evalValues_mapCols (outerPosOkSpec db S.length (width froms) S lv r rfl hlvLen)
                    ⟨[], rfl, rfl⟩ .nil restFilter hRestOk
              have hSubEq : evalValues db (S ++ [lv ++ [r]]) []
                  (exprsMapCols none (pulloutRemap S.length (width froms)) 0 subFilter) =
                  evalValues db (S ++ [lv, [r]]) [] subFilter :=
                evalValues_mapCols (pulloutRemapSpec db S.length (width froms) S lv r rfl hlvLen)
                  ⟨[], rfl, rfl⟩ .nil subFilter hSubColsOk
              rw [hRestEq, hSubEq]
            have hLhsFilt : ((db dim).filter ((fun lv' =>
                holdsAll db (S ++ [lv'])
                  (restFilter ++ exprsMapCols none (pulloutRemap S.length (width froms)) 0 subFilter)) ∘
                fun r => lv ++ [r])) =
                ((db dim).filter fun r =>
                  holdsAll db (S ++ [lv]) restFilter && holdsAll db (S ++ [lv, [r]]) subFilter) :=
              List.filter_congr fun r hr => hPredEq r hr
            rw [hLhsFilt, hFilterRel]
            cases hRest : holdsAll db (S ++ [lv]) restFilter with
            | false =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have hnil : ((db dim).filter fun _ => false) = [] := by
                apply List.filter_eq_nil_iff.mpr; intro _ _; simp
              rw [hnil]; exact .nil
            | true =>
              simp only [Bool.true_and]
              have hLenLe1 : ((db dim).filter fun r => holdsAll db (S ++ [lv, [r]]) subFilter).length ≤ 1 := by
                refine filter_length_le_one_of_pairwise (fun r => nm.key.map r)
                  (fun r => holdsAll db (S ++ [lv, [r]]) subFilter) (db dim) hPairwise ?_
                intro r1 _ r2 _ hr1 hr2
                apply List.map_congr_left
                intro k hk
                have hkAny : subFilter.any (isPkEqExpr S.length k) = true :=
                  List.all_eq_true.mp hPkEqs k hk
                obtain ⟨ePk, hePkMem, hePk⟩ := List.any_eq_true.mp hkAny
                dsimp only at hr1 hr2
                rw [holdsAll_all, List.all_eq_true] at hr1 hr2
                exact isPkEqExpr_eq_col db S lv k ePk hePk r1 r2 (hr1 ePk hePkMem) (hr2 ePk hePkMem)
              cases hms : (db dim).filter (fun r => holdsAll db (S ++ [lv, [r]]) subFilter) with
              | nil => simp; exact .nil
              | cons r0 rs =>
                rw [hms] at hLenLe1
                cases rs with
                | cons _ _ => simp at hLenLe1
                | nil =>
                  simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.map_cons, List.map_nil]
                  exact .cons ⟨r0, rfl, hlvLen⟩ .nil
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
              (outerPosOkSpec db S.length (width froms) S lv1 r rfl hlvLen).onCol 0 S1 S2 [] [] l pos c hR .nil hp)
            ⟨[], rfl, rfl⟩
            (.cons ⟨[], by simp only [List.dropLast_concat], by simp only [List.dropLast_concat]⟩ .nil)
            items hItemsOk
        · rfl

/-- **`sjTablePullout_sound`**: pulling a PK-unique node table out of `EXISTS` into the
outer `FROM` preserves `evalQuery db` row-for-row under `ValidDb m db`. -/
theorem sjTablePullout_sound (m : Mapping) (db : Tables α) (hv : ValidDb m db) (q : Query) :
    evalQuery db (sjTablePullout m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (sjTablePulloutSelect_sound m db hv) [] q

end SjPulloutSound

/-! ## Component 2: `subq.in-to-exists` (`inToExists`) -/

/-- Shift all column references at level `≥ minLvl` upward by `+1` so an expression evaluated
at stack `S` (of length `minLvl`) evaluates identically inside a nested subquery at `S ++ [lv_i]`. -/
def shiftExpr (minLvl : Nat) (e : Expr) : Expr :=
  e.mapCols none (fun l p c => if l ≥ minLvl then .col (l + 1) p c else .col l p c) 0

/-- Semantics of PostgreSQL `= ANY` (`__pg_quant`) on a single-row subquery result
in `WHERE` position (under `isTrue`). -/
structure InSubquerySemantics (α : Type) [Scalar α] [DecidableEq α] : Prop where
  pgQuantEqAny : ∀ (lhsVal subVal : Option α),
    isTrue (Scalar.evalFn "__pg_quant" [lhsVal, subVal, Scalar.ofLit (.string "= ANY")]) =
      isTrue (cmpCell .eq lhsVal subVal)

mutual
/-- True when `e` contains no top-level `.countStar` or `.agg` (without descending into
nested subqueries, which bind their own groups). -/
def Expr.noTopAgg : Expr → Bool
  | .countStar | .agg _ _ => false
  | .col .. | .lit _ | .exists _ | .sub _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => a.noTopAgg && b.noTopAgg
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => a.noTopAgg
  | .caseWhen arms e => armsNoTopAgg arms && e.noTopAgg
  | .array xs | .fn _ xs => exprsNoTopAgg xs

def armsNoTopAgg : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => c.noTopAgg && v.noTopAgg && armsNoTopAgg rest

def exprsNoTopAgg : List Expr → Bool
  | [] => true
  | e :: rest => e.noTopAgg && exprsNoTopAgg rest
end

/-- Rewrite `WHERE` conjuncts `.fn "__pg_quant" [lhs, .sub (.mk false [(rhs, _)] iFroms iFilter none [] 0 none), .lit (.string "= ANY")]`
(when `rhs` has no top-level aggregates) into
`.exists (.mk false [(.lit (.int 1), "_")] iFroms (iFilter ++ [.cmp .eq (shiftExpr (lvl + 1) lhs) rhs]) none [] 0 none)`. -/
def inToExistsWhereExpr (lvl : Nat) : Expr → Expr
  | .fn "__pg_quant" [lhs, .sub (.mk false [(rhs, alias)] iFroms iFilter none [] 0 none), .lit (.string "= ANY")] =>
    if rhs.noTopAgg then
      .exists (.mk false [(.lit (.int 1), "_")] iFroms
        (iFilter ++ [.cmp .eq (shiftExpr (lvl + 1) lhs) rhs]) none [] 0 none)
    else
      .fn "__pg_quant" [lhs, .sub (.mk false [(rhs, alias)] iFroms iFilter none [] 0 none), .lit (.string "= ANY")]
  | .and a b => .and (inToExistsWhereExpr lvl a) (inToExistsWhereExpr lvl b)
  | e => e

/-- Apply `inToExistsWhereExpr` to the `WHERE` filter conjuncts of a `Select` at depth `lvl`. -/
def inToExistsSelect (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter.map (inToExistsWhereExpr lvl)) grp ord off lim
  | .unionAll names a b =>
    .unionAll names (inToExistsSelect lvl a) (inToExistsSelect lvl b)

/-- Certified `subq.in-to-exists` pass. -/
def inToExists (q : Query) : Query :=
  inToExistsSelect 0 q

theorem inToExistsSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (inToExistsSelect lvl q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

theorem inToExists_outputNames (q : Query) :
    (inToExists q).outputNames = q.outputNames :=
  inToExistsSelect_outputNames 0 q

/-- Every `= ANY` subquery matched by `inToExistsWhereExpr` in `e` produces at most one row
at stack `S` (matching `Sql.evalExpr`'s scalar `.sub` semantics). -/
def InSubqAtMostOneExpr {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) : Expr → Prop
  | .fn "__pg_quant" [_, .sub q@(.mk false [(_, _)] _ _ none [] 0 none), .lit (.string "= ANY")] =>
    (evalSelect db S q).length ≤ 1
  | .and a b => InSubqAtMostOneExpr db S a ∧ InSubqAtMostOneExpr db S b
  | _ => True

/-- Every `= ANY` subquery matched by `inToExistsSelect` produces at most one row for every
outer row produced by `froms`. -/
def InSubqAtMostOne {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) : Select → Prop
  | .mk _ _ froms filter _ _ _ _ =>
    ∀ lv ∈ evalFroms db S froms [[]], ∀ e ∈ filter, InSubqAtMostOneExpr db (S ++ [lv]) e
  | .unionAll _ a b => InSubqAtMostOne db S a ∧ InSubqAtMostOne db S b

section InToExistsSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalExpr_shiftExpr (db : Tables α) (S : Stack α) (lv_i : Level α) (e : Expr) :
    evalExpr db (S ++ [lv_i]) [] (shiftExpr S.length e) = evalExpr db S [] e := by
  have hSpec : MapColsSpec db none (fun _ _ _ => true)
      (fun l p c => if l ≥ S.length then .col (l + 1) p c else .col l p c)
      (fun _ S1 S2 => ∃ ext : Stack α, S1 = S ++ ext ∧ S2 = S ++ (lv_i :: ext)) :=
    { push := fun _ _ _ lv' ⟨ext, h1, h2⟩ _ =>
        ⟨ext ++ [lv'], by simp [h1, List.append_assoc], by simp [h2, List.append_assoc]⟩
      onStop := fun _ _ _ _ h => by simp at h
      onCol := fun _ S1 S2 _ _ l pos c ⟨ext, h1, h2⟩ _ _ => by
        subst h1; subst h2
        by_cases hge : l ≥ S.length
        · rw [if_pos hge]
          simp only [evalExpr, lookupCol]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          have hsub : l + 1 - S.length = (l - S.length) + 1 := by omega
          rw [hsub]
          simp
        · rw [if_neg hge]
          simp only [evalExpr, lookupCol]
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)] }
  exact evalExpr_mapCols hSpec ⟨[], by simp, rfl⟩ .nil e (allCols_true_expr e)
where
  allCols_true_expr : ∀ e : Expr, e.allCols none (fun _ _ _ => true) 0 = true
    | .col .. | .lit _ | .countStar => rfl
    | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
      simp [Expr.allCols, allCols_true_expr a, allCols_true_expr b]
    | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a =>
      allCols_true_expr a
    | .caseWhen arms e => by simp [Expr.allCols, allCols_true_arms arms, allCols_true_expr e]
    | .array xs | .fn _ xs => allCols_true_exprs xs
    | .exists q | .sub q => allCols_true_select q
  allCols_true_arms : ∀ arms : List (Expr × Expr), armsAllCols none (fun _ _ _ => true) 0 arms = true
    | [] => rfl
    | (c, v) :: rest => by simp [armsAllCols, allCols_true_expr c, allCols_true_expr v, allCols_true_arms rest]
  allCols_true_exprs : ∀ xs : List Expr, exprsAllCols none (fun _ _ _ => true) 0 xs = true
    | [] => rfl
    | e :: rest => by simp [exprsAllCols, allCols_true_expr e, allCols_true_exprs rest]
  allCols_true_exprLists : ∀ xss : List (List Expr), exprListsAllCols none (fun _ _ _ => true) 0 xss = true
    | [] => rfl
    | xs :: rest => by simp [exprListsAllCols, allCols_true_exprs xs, allCols_true_exprLists rest]
  allCols_true_namedExprs : ∀ xs : List (String × Expr), namedExprsAllCols none (fun _ _ _ => true) 0 xs = true
    | [] => rfl
    | (_, e) :: rest => by simp [namedExprsAllCols, allCols_true_expr e, allCols_true_namedExprs rest]
  allCols_true_keyFilters : ∀ kf : List (Nat × Expr), keyFiltersAllCols none (fun _ _ _ => true) 0 kf = true
    | [] => rfl
    | (_, e) :: rest => by simp [keyFiltersAllCols, allCols_true_expr e, allCols_true_keyFilters rest]
  allCols_true_items : ∀ its : List (Expr × String), itemsAllCols none (fun _ _ _ => true) 0 its = true
    | [] => rfl
    | (e, _) :: rest => by simp [itemsAllCols, allCols_true_expr e, allCols_true_items rest]
  allCols_true_item : ∀ it : Item, it.allCols none (fun _ _ _ => true) 0 = true
    | .table _ | .windowAgg .. => rfl
    | .derived q => by simp [Item.allCols, allCols_true_select q]
    | .lateral q => allCols_true_select q
    | .unnest e => allCols_true_expr e
    | .reach _ _ _ _ _ sk => allCols_true_exprs sk
    | .minDepthReach _ _ _ _ _ sk => allCols_true_exprs sk
    | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
      simp [Item.allCols, allCols_true_exprs sk, allCols_true_namedExprs sc,
        allCols_true_exprLists prior, allCols_true_keyFilters kf]
    | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
      simp [Item.allCols, allCols_true_select seed, allCols_true_keyFilters kf]
  allCols_true_itemList : ∀ is : List Item, itemListAllCols none (fun _ _ _ => true) 0 is = true
    | [] => rfl
    | i :: rest => by simp [itemListAllCols, allCols_true_item i, allCols_true_itemList rest]
  allCols_true_froms : ∀ fs : List From, fromsAllCols none (fun _ _ _ => true) 0 fs = true
    | [] => rfl
    | .item i :: rest => by simp [fromsAllCols, allCols_true_item i, allCols_true_froms rest]
    | .leftJoin is on :: rest => by
      simp [fromsAllCols, allCols_true_itemList is, allCols_true_expr on, allCols_true_froms rest]
  allCols_true_optExprs : ∀ opt : Option (List Expr), optExprsAllCols none (fun _ _ _ => true) 0 opt = true
    | none => rfl
    | some ks => allCols_true_exprs ks
  allCols_true_select : ∀ q : Select, q.allCols none (fun _ _ _ => true) 0 = true
    | .mk _ items froms filter grp _ _ _ => by
      simp [Select.allCols, allCols_true_items items, allCols_true_froms froms,
        allCols_true_exprs filter, allCols_true_optExprs grp]
    | .unionAll _ a b => by simp [Select.allCols, allCols_true_select a, allCols_true_select b]

private theorem isTrue_andCell' (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  simp only [isTrue, andCell, boolCell, truthOf]
  cases ha : a.bind Scalar.truth with
  | none =>
    cases hb : b.bind Scalar.truth with
    | none => simp [and3]
    | some vb => cases vb <;> simp [and3, Scalar.truth_ofBool]
  | some va =>
    cases va <;> cases hb : b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some vb => cases vb <;> simp [and3, Scalar.truth_ofBool]

mutual
private theorem evalExpr_noTopAgg_grp_irrel (db : Tables α) (S : Stack α) (g1 g2 : List (Level α)) :
    ∀ e : Expr, e.noTopAgg = true → evalExpr db S g1 e = evalExpr db S g2 e
  | .col .., _ | .lit _, _ | .exists _, _ | .sub _, _ => rfl
  | .countStar, h | .agg _ _, h => by simp [Expr.noTopAgg] at h
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [Expr.noTopAgg, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_noTopAgg_grp_irrel db S g1 g2 a h.1,
      evalExpr_noTopAgg_grp_irrel db S g1 g2 b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [Expr.noTopAgg] at h
    simp only [evalExpr, evalExpr_noTopAgg_grp_irrel db S g1 g2 a h]
  | .caseWhen arms e, h => by
    simp only [Expr.noTopAgg, Bool.and_eq_true] at h
    simp only [evalExpr, evalArms_noTopAgg_grp_irrel db S g1 g2 arms h.1,
      evalExpr_noTopAgg_grp_irrel db S g1 g2 e h.2]
  | .array xs, h | .fn _ xs, h => by
    simp only [Expr.noTopAgg] at h
    simp only [evalExpr, evalValues_noTopAgg_grp_irrel db S g1 g2 xs h]

private theorem evalArms_noTopAgg_grp_irrel (db : Tables α) (S : Stack α) (g1 g2 : List (Level α)) :
    ∀ arms : List (Expr × Expr), armsNoTopAgg arms = true → evalArms db S g1 arms = evalArms db S g2 arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [armsNoTopAgg, Bool.and_eq_true] at h
    simp only [evalArms, evalExpr_noTopAgg_grp_irrel db S g1 g2 c h.1.1,
      evalExpr_noTopAgg_grp_irrel db S g1 g2 v h.1.2,
      evalArms_noTopAgg_grp_irrel db S g1 g2 rest h.2]

private theorem evalValues_noTopAgg_grp_irrel (db : Tables α) (S : Stack α) (g1 g2 : List (Level α)) :
    ∀ xs : List Expr, exprsNoTopAgg xs = true → evalValues db S g1 xs = evalValues db S g2 xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsNoTopAgg, Bool.and_eq_true] at h
    simp only [evalValues, evalExpr_noTopAgg_grp_irrel db S g1 g2 e h.1,
      evalValues_noTopAgg_grp_irrel db S g1 g2 rest h.2]
end

private theorem inToExistsWhereExpr_sound (hsem : InSubquerySemantics α)
    (db : Tables α) (S : Stack α) (lvl : Nat) (hS : S.length = lvl + 1) :
    ∀ (e : Expr), InSubqAtMostOneExpr db S e →
      isTrue (evalExpr db S [] (inToExistsWhereExpr lvl e)) = isTrue (evalExpr db S [] e)
  | e, hsingle => by
    unfold inToExistsWhereExpr
    split
    · rename_i lhs rhs alias iFroms iFilter
      cases hrhs : rhs.noTopAgg with
      | false => simp
      | true =>
        simp only [↓reduceIte, evalExpr, evalValues, isTrue_ofBool]
        rw [hsem.pgQuantEqAny]
        simp only [InSubqAtMostOneExpr] at hsingle
        unfold evalSelect at hsingle ⊢
        simp only [orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
          isEmpty_map']
        have hFilt :
            ((evalFroms db S iFroms [[]]).filter fun lv =>
              holdsAll db (S ++ [lv]) (iFilter ++ [.cmp .eq (shiftExpr (lvl + 1) lhs) rhs])) =
            (((evalFroms db S iFroms [[]]).filter fun lv => holdsAll db (S ++ [lv]) iFilter).filter
              fun lv => isTrue (cmpCell .eq (evalExpr db S [] lhs) (evalExpr db (S ++ [lv]) [] rhs))) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro lv _
          rw [holdsAll_append, holdsAll_single]
          simp only [evalExpr, ← hS, evalExpr_shiftExpr, Bool.and_comm]
        rw [hFilt]
        simp only [orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte,
          List.length_map] at hsingle
        cases hkept : (evalFroms db S iFroms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) iFilter) with
        | nil =>
          simp [cmpCell, isTrue, truthOf]
        | cons lv0 rest =>
          rw [hkept] at hsingle
          cases rest with
          | cons _ _ => simp at hsingle
          | nil =>
            simp only [List.filter_cons, List.filter_nil, List.map_cons, List.map_nil,
              evalItems, List.head?_cons, Option.bind_some]
            rw [evalExpr_noTopAgg_grp_irrel db (S ++ [lv0]) [lv0] [] rhs hrhs]
            cases hcmp : isTrue (cmpCell .eq (evalExpr db S [] lhs) (evalExpr db (S ++ [lv0]) [] rhs)) <;> simp [hcmp]
    · rename_i a b
      simp only [InSubqAtMostOneExpr] at hsingle
      obtain ⟨ha, hb⟩ := hsingle
      simp only [evalExpr, isTrue_andCell',
        inToExistsWhereExpr_sound hsem db S lvl hS a ha,
        inToExistsWhereExpr_sound hsem db S lvl hS b hb]
    · rfl

private theorem holdsAll_inToExistsWhereExpr (hsem : InSubquerySemantics α)
    (db : Tables α) (S : Stack α) (lvl : Nat) (hS : S.length = lvl + 1) :
    ∀ (fs : List Expr), (∀ e ∈ fs, InSubqAtMostOneExpr db S e) →
      holdsAll db S (fs.map (inToExistsWhereExpr lvl)) = holdsAll db S fs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [List.map_cons, holdsAll,
      inToExistsWhereExpr_sound hsem db S lvl hS e (h e (List.mem_cons_self ..)),
      holdsAll_inToExistsWhereExpr hsem db S lvl hS rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem inToExistsSelect_sound (hsem : InSubquerySemantics α)
    (db : Tables α) (S : Stack α) :
    ∀ (q : Select), InSubqAtMostOne db S q →
      evalSelect db S (inToExistsSelect S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim, hSingle => by
    simp only [inToExistsSelect]
    unfold evalSelect
    have hFilt :
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (filter.map (inToExistsWhereExpr S.length))) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv hlv
      exact holdsAll_inToExistsWhereExpr hsem db (S ++ [lv]) S.length (by simp) filter (hSingle lv hlv)
    rw [hFilt]
  | .unionAll names a b, ⟨ha, hb⟩ => by
    simp only [inToExistsSelect, evalSelect,
      inToExistsSelect_sound hsem db S a ha, inToExistsSelect_sound hsem db S b hb]

/-- **`inToExists_sound`**: rewriting single-row `= ANY` (`__pg_quant`) `WHERE` conjuncts into
correlated `EXISTS` preserves `evalQuery db` under `InSubquerySemantics α`. -/
theorem inToExists_sound (hsem : InSubquerySemantics α)
    (db : Tables α) (q : Query) (hSingle : InSubqAtMostOne db [] q) :
    evalQuery db (inToExists q) = evalQuery db q :=
  inToExistsSelect_sound hsem db [] q hSingle

end InToExistsSound

/-! ## Component 3: `win.join-pushdown` (`evalWindowAgg_filter_partition`) -/

/-- **`evalWindowAgg_filter_partition`**: filtering by any predicate `P` depending only on the
partition key `partCols.map r` commutes with `evalWindowAgg`, provided `winAlias ∉ partCols`. -/
theorem evalWindowAgg_filter_partition {α : Type} [Scalar α] [DecidableEq α]
    (rows : List (Row α)) (partCols : List String)
    (winFn : Option (AggFn × String)) (winAlias : String)
    (hFresh : ∀ c ∈ partCols, c ≠ winAlias)
    (P : List (Option α) → Bool) :
    (evalWindowAgg rows partCols winFn winAlias).filter (fun r => P (partCols.map r)) =
      evalWindowAgg (rows.filter fun r => P (partCols.map r)) partCols winFn winAlias := by
  unfold evalWindowAgg
  rw [List.filter_map]
  have hKeyPres : ∀ (r : Row α) (wval : Option α),
      partCols.map (fun c => if c == winAlias then wval else r c) = partCols.map r := by
    intro r wval
    apply List.map_congr_left
    intro c hc
    have hne : (c == winAlias) = false := beq_false_of_ne (hFresh c hc)
    simp [hne]
  let f : Row α → Row α := fun r =>
    let key := partCols.map r
    let part := rows.filter fun r' => partCols.map r' == key
    let wval : Option α :=
      match winFn with
      | none => some (Scalar.ofNat part.length)
      | some (fn, argCol) => aggCells fn (part.map fun r' => r' argCol)
    fun c => if c == winAlias then wval else r c
  change (rows.filter ((fun r => P (partCols.map r)) ∘ f)).map f = _
  have hFilt : rows.filter ((fun r => P (partCols.map r)) ∘ f) = rows.filter (fun r => P (partCols.map r)) := by
    apply List.filter_congr
    intro r _
    simp only [Function.comp, f]
    rw [hKeyPres]
  rw [hFilt]
  apply List.map_congr_left
  intro r hr
  have hPr : P (partCols.map r) = true := (List.mem_filter.mp hr).2
  have hPartEq :
      (rows.filter fun r' => partCols.map r' == partCols.map r) =
      ((rows.filter fun r' => P (partCols.map r')).filter fun r' => partCols.map r' == partCols.map r) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro r' _
    cases hEq : (partCols.map r' == partCols.map r) with
    | false => simp
    | true =>
      have hEq' : partCols.map r' = partCols.map r := eq_of_beq hEq
      simp [hEq', hPr]
  dsimp only [f]
  rw [hPartEq]
  rfl

/-! ## Component 4: `subq.correlate-topn-to-rank` (`correlateTopN_eq_partitionedTopK` & `renderTopKWindowSql`) -/

/-- 1-based `ROW_NUMBER()` of row `r` within its partition (`partKey r`), ordered by `cmp`.
If `r` appears at 0-based index `idx` in `sortBy cmp (rows.filter fun r' => partKey r' == partKey r)`,
its row number is `idx + 1`; otherwise `part.length + 1`. -/
def rowNumberInPartition {β κ : Type} [DecidableEq β] [DecidableEq κ]
    (rows : List β) (partKey : β → κ) (cmp : β → β → Bool) (r : β) : Nat :=
  let part := sortBy cmp (rows.filter fun r' => partKey r' == partKey r)
  match part.findIdx? (· == r) with
  | some idx => idx + 1
  | none => part.length + 1

private theorem nodup_insertBy {β : Type} (lt : β → β → Bool) {x : β} :
    ∀ {l : List β}, l.Nodup → x ∉ l → (insertBy lt x l).Nodup
  | [], _, _ => List.nodup_cons.mpr ⟨by simp, .nil⟩
  | y :: ys, hnd, hx => by
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons, not_or] at hx
    simp only [insertBy]
    split
    · exact List.nodup_cons.mpr ⟨fun h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hx.1 rfl
        · exact hx.2 h, List.nodup_cons.mpr hnd⟩
    · refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_insertBy lt hnd.2 hx.2⟩
      rw [mem_insertBy] at h
      rcases h with rfl | h
      · exact hx.1 rfl
      · exact hnd.1 h

private theorem nodup_foldl_insertBy {β : Type} (lt : β → β → Bool) :
    ∀ {l acc : List β}, l.Nodup → acc.Nodup → (∀ x ∈ l, x ∉ acc) →
      (l.foldl (fun acc x => insertBy lt x acc) acc).Nodup
  | [], _, _, hacc, _ => hacc
  | x :: xs, acc, hl, hacc, hdisj => by
    rw [List.nodup_cons] at hl
    simp only [List.foldl_cons]
    refine nodup_foldl_insertBy lt hl.2
      (nodup_insertBy lt hacc (hdisj x (List.mem_cons_self ..))) ?_
    intro y hy hmem
    rw [mem_insertBy] at hmem
    rcases hmem with rfl | hmem
    · exact hl.1 hy
    · exact hdisj y (List.mem_cons_of_mem _ hy) hmem

private theorem nodup_sortBy {β : Type} (lt : β → β → Bool) {l : List β} (h : l.Nodup) :
    (sortBy lt l).Nodup :=
  nodup_foldl_insertBy lt h .nil (fun _ _ hm => by simp at hm)

private theorem findIdx?_go_eq {β : Type} (p : β → Bool) :
    ∀ (xs : List β) (n : Nat), List.findIdx?.go p xs n = (xs.findIdx? p).map (· + n)
  | [], _ => rfl
  | z :: zs, n => by
    unfold List.findIdx? List.findIdx?.go
    cases hp : p z with
    | true => simp
    | false =>
      rw [findIdx?_go_eq p zs (n + 1), findIdx?_go_eq p zs 1]
      cases zs.findIdx? p with
      | none => rfl
      | some k => simp; omega

private theorem findIdx?_cons_eq {β : Type} [DecidableEq β] (y : β) (ys : List β) (x : β)
    (hne : y ≠ x) :
    (y :: ys).findIdx? (· == x) = (ys.findIdx? (· == x)).map (· + 1) := by
  have hbf : (y == x) = false := beq_false_of_ne hne
  change List.findIdx?.go (· == x) (y :: ys) 0 = _
  simp only [List.findIdx?.go, hbf, Bool.false_eq_true, ↓reduceIte]
  exact findIdx?_go_eq (· == x) ys 1

private theorem findIdx?_eq_some_of_nodup {β : Type} [DecidableEq β] :
    ∀ {l : List β} {x : β}, l.Nodup → x ∈ l →
      ∃ i, l.findIdx? (· == x) = some i ∧ i < l.length ∧ l[i]? = some x
  | [], _, _, hx => by simp at hx
  | y :: ys, x, hnd, hx => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hx'
    · refine ⟨0, ?_, by simp, by simp⟩
      unfold List.findIdx? List.findIdx?.go
      simp
    · have hne : y ≠ x := fun heq => hnd.1 (heq ▸ hx')
      obtain ⟨i, hi, hlt, hget⟩ := findIdx?_eq_some_of_nodup hnd.2 hx'
      refine ⟨i + 1, ?_, by simp; omega, by simpa using hget⟩
      rw [findIdx?_cons_eq y ys x hne, hi]
      rfl

private theorem take_eq_filter_findIdx?_of_nodup {β : Type} [DecidableEq β] :
    ∀ (l : List β) (K : Nat), l.Nodup →
      l.take K = l.filter (fun x =>
        match l.findIdx? (· == x) with
        | some idx => decide (idx + 1 ≤ K)
        | none => false)
  | [], _, _ => by simp
  | x :: xs, 0, _ => by
    simp only [List.take_zero]
    symm
    apply List.filter_eq_nil_iff.mpr
    intro y _
    cases (x :: xs).findIdx? (· == y) <;> simp
  | x :: xs, K + 1, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.take_succ_cons, List.filter_cons]
    have hhead : (x :: xs).findIdx? (· == x) = some 0 := by
      unfold List.findIdx? List.findIdx?.go; simp
    rw [hhead]
    simp only [Nat.zero_add, Nat.succ_le_succ_iff, Nat.zero_le, decide_true, ↓reduceIte]
    congr 1
    rw [take_eq_filter_findIdx?_of_nodup xs K hnd.2]
    apply List.filter_congr
    intro y hy
    have hne : x ≠ y := fun heq => hnd.1 (heq ▸ hy)
    rw [findIdx?_cons_eq x xs y hne]
    cases xs.findIdx? (· == y) with
    | none => rfl
    | some idx => simp

/-- **`correlateTopN_eq_partitionedTopK`**: for any duplicate-free input table `rows` and any
partition key `k`, taking the Top-`K` rows of partition `k` sorted by `cmp` equals filtering
that sorted partition by `rowNumberInPartition rows partKey cmp r ≤ K`. -/
theorem correlateTopN_eq_partitionedTopK {β κ : Type} [DecidableEq β] [DecidableEq κ]
    (rows : List β) (partKey : β → κ) (cmp : β → β → Bool) (K : Nat) (k : κ)
    (hnd : rows.Nodup) :
    (sortBy cmp (rows.filter fun r' => partKey r' == k)).take K =
      (sortBy cmp (rows.filter fun r' => partKey r' == k)).filter
        (fun r => decide (rowNumberInPartition rows partKey cmp r ≤ K)) := by
  have hpartNd : (sortBy cmp (rows.filter fun r' => partKey r' == k)).Nodup :=
    nodup_sortBy cmp (hnd.filter _)
  rw [take_eq_filter_findIdx?_of_nodup _ K hpartNd]
  apply List.filter_congr
  intro r hr
  have hrFilt : r ∈ rows.filter (fun r' => partKey r' == k) := mem_sortBy.mp hr
  have hk : partKey r = k := eq_of_beq (List.mem_filter.mp hrFilt).2
  unfold rowNumberInPartition
  rw [hk]
  obtain ⟨idx, hidx, _, _⟩ := findIdx?_eq_some_of_nodup hpartNd hr
  dsimp only
  rw [hidx]

/-- Membership equivalence between correlated Top-`K` for partition `k` and filtering `rows` by
`partKey r == k && rowNumberInPartition rows partKey cmp r ≤ K`. -/
theorem mem_correlateTopN_iff_partitionedTopK {β κ : Type} [DecidableEq β] [DecidableEq κ]
    (rows : List β) (partKey : β → κ) (cmp : β → β → Bool) (K : Nat) (k : κ)
    (hnd : rows.Nodup) (r : β) :
    r ∈ (sortBy cmp (rows.filter fun r' => partKey r' == k)).take K ↔
      r ∈ (rows.filter fun r' => partKey r' == k && decide (rowNumberInPartition rows partKey cmp r' ≤ K)) := by
  rw [correlateTopN_eq_partitionedTopK rows partKey cmp K k hnd]
  simp only [List.mem_filter, mem_sortBy, Bool.and_eq_true]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Render a partitioned Top-K window query using `ROW_NUMBER() OVER (PARTITION BY ... ORDER BY ...) <= K`. -/
def renderTopKWindowSql (tbl : String) (partCols : List String)
    (orderCol : String) (desc : Bool) (k : Nat) : String :=
  let quoteIdent (s : String) : String := "\"" ++ s ++ "\""
  let partClause :=
    if partCols.isEmpty then ""
    else "PARTITION BY " ++ String.intercalate ", " (partCols.map quoteIdent) ++ " "
  let dir := if desc then "DESC" else "ASC"
  s!"SELECT * FROM (SELECT *, ROW_NUMBER() OVER ({partClause}ORDER BY {quoteIdent orderCol} {dir}) AS \"__rn\" FROM {quoteIdent tbl}) AS \"_w\" WHERE \"__rn\" <= {k}"

end CypherLean.Sql
