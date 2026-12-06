import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Proof.WellFormed
import CypherLean.Optimize.ConstProp
import CypherLean.Optimize.DistinctTopK

/-!
# Verified Empty-Relation Propagation (`join.empty-prune`) & `UNION` → `UNION ALL` (`setop.union-distinct`)

Two verified passes:

1. **`emptyPrune`** (`join.empty-prune`):
   Bottom-up empty-relation propagation:
   - Any `SELECT` without global aggregation (`grp = none` or `grp = some (_ :: _)`) whose
     `WHERE` contains an always-false conjunct (`exprIsAlwaysFalse`) or whose inner `FROM`
     list contains a provably empty derived table (`isKnownEmpty`) collapses to a minimal
     empty query (`SELECT NULL AS ... WHERE FALSE`) with the same output column names,
     dropping all dead joins, subqueries, and `GROUP BY`.
   - Any `UNION ALL` where one branch is provably empty and the other branch already has
     the same `outputNames` collapses directly to the non-empty branch.
   Preserves `evalQuery db` row-for-row (`emptyPrune_sound`).

2. **`unionDistinctElim`** (`setop.union-distinct`):
   Drops redundant `DISTINCT` on `SELECT DISTINCT items FROM (u) WHERE ...` when `u` is a
   `UNION ALL` tree of branches `[b₁, ..., bₖ]` such that:
   - `u`'s column names are duplicate-free and match every branch's arity;
   - every column `n ∈ u.outputNames` is directly projected in `items` as `.col lvl 0 n`;
   - every branch `bᵢ` is internally duplicate-free (`isBranchUnique m lvl bᵢ`: either
     `DISTINCT`, or `isDistinctRedundant m lvl ...` from `DistinctTopK.lean`);
   - every pair of distinct branches `(bᵢ, bⱼ)` (`i < j`) has a discriminating output
     column index `k` where `bᵢ` produces a known literal `vᵢ` (either a `WHERE col = lit`
     equality on the projected column, or a literal `.bool`), `bⱼ` produces a known literal
     `vⱼ`, and `litsConflict vᵢ vⱼ = true`.
   Preserves `evalQuery db` row-for-row on valid databases (`unionDistinctElim_sound`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Part 1: Bottom-up empty-relation propagation (`join.empty-prune`) -/

/-- Whether a `Select` is provably empty on every database and stack. -/
def isKnownEmpty : Select → Bool
  | .mk _ _ _ filter none _ _ _ => filter.any exprIsAlwaysFalse
  | .mk _ _ _ filter (some (_ :: _)) _ _ _ => filter.any exprIsAlwaysFalse
  | .mk _ _ _ _ (some []) _ _ _ => false
  | .unionAll _ a b => isKnownEmpty a && isKnownEmpty b

/-- Whether a `FROM` list contains an inner derived table that is provably empty. -/
def hasEmptyInnerFrom : List From → Bool
  | [] => false
  | .item (.derived q) :: rest => isKnownEmpty q || hasEmptyInnerFrom rest
  | _ :: rest => hasEmptyInnerFrom rest

/-- Minimal empty `Select` with the exact same output column names as `items`. -/
def mkEmptySelect (items : List (Expr × String)) : Select :=
  .mk false (items.map fun (_, n) => (.lit .null, n)) [] [.lit (.bool false)] none [] 0 none

/-- Whether every `unionAll` inside `q` has branches matching its column count. -/
def branchesMatchArity : Select → Bool
  | .mk .. => true
  | .unionAll names a b =>
    a.outputNames.length == names.length &&
    b.outputNames.length == names.length &&
    branchesMatchArity a && branchesMatchArity b

def emptyPruneSelect (_lvl : Nat) : Select → Select
  | q@(.mk _ items froms filter grp _ _ _) =>
    match grp with
    | some [] => q
    | none | some (_ :: _) =>
      if filter.any exprIsAlwaysFalse || hasEmptyInnerFrom froms then
        mkEmptySelect items
      else q
  | .unionAll names a b =>
    if isKnownEmpty a && b.outputNames == names && branchesMatchArity b then b
    else if isKnownEmpty b && a.outputNames == names && branchesMatchArity a then a
    else .unionAll names a b

def emptyPrune (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) emptyPruneSelect 0

theorem emptyPruneSelect_outputNames (lvl : Nat) :
    ∀ q : Select, (emptyPruneSelect lvl q).outputNames = q.outputNames
  | .mk _ items froms filter grp ord off lim => by
    cases grp with
    | some ks =>
      cases ks with
      | nil => rfl
      | cons _ _ =>
        simp only [emptyPruneSelect]
        split
        · simp [mkEmptySelect, Select.outputNames]
        · rfl
    | none =>
      simp only [emptyPruneSelect]
      split
      · simp [mkEmptySelect, Select.outputNames]
      · rfl
  | .unionAll names a b => by
    simp only [emptyPruneSelect]
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.2
    · split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact h.1.2
      · rfl

theorem emptyPrune_outputNames (q : Query) :
    (emptyPrune q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ emptyPruneSelect_outputNames 0 q

section EmptyPruneSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem exprIsAlwaysFalse_eval (db : Tables α) (S : Stack α) {e : Expr}
    (h : exprIsAlwaysFalse e = true) :
    isTrue (evalExpr db S [] e) = false := by
  cases e with
  | lit v =>
    cases v with
    | bool b =>
      cases b with
      | true => simp [exprIsAlwaysFalse] at h
      | false => simp [evalExpr, Scalar.ofLit_bool, isTrue, truthOf, Scalar.truth_ofBool]
    | null => simp [evalExpr, Scalar.ofLit_null, isTrue, truthOf]
    | _ => simp [exprIsAlwaysFalse] at h
  | cmp op a b =>
    cases op with
    | eq =>
      cases b with
      | lit v =>
        cases v with
        | null => simp [evalExpr, Scalar.ofLit_null, cmpCell, isTrue, truthOf]
        | _ =>
          cases a with
          | lit w =>
            cases w with
            | null => simp [evalExpr, Scalar.ofLit_null, cmpCell, isTrue, truthOf]
            | _ => simp [exprIsAlwaysFalse] at h
          | _ => simp [exprIsAlwaysFalse] at h
      | _ =>
        cases a with
        | lit w =>
          cases w with
          | null => simp [evalExpr, Scalar.ofLit_null, cmpCell, isTrue, truthOf]
          | _ => simp [exprIsAlwaysFalse] at h
        | _ => simp [exprIsAlwaysFalse] at h
    | _ => simp [exprIsAlwaysFalse] at h
  | _ => simp [exprIsAlwaysFalse] at h

private theorem holdsAll_false_of_any (db : Tables α) (S : Stack α) :
    ∀ {fs : List Expr}, fs.any exprIsAlwaysFalse = true → holdsAll db S fs = false
  | [], h => by simp at h
  | e :: rest, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [holdsAll]
    rcases h with he | hrest
    · rw [exprIsAlwaysFalse_eval db S he]; rfl
    · rw [holdsAll_false_of_any db S hrest, Bool.and_false]

private theorem evalSelect_mk_nil_of_kept_nil (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Expr × String)) (froms : List From) (filter : List Expr)
    (grp : Option (List Expr)) (hnotglob : grp ≠ some [])
    (ord : List (Nat × SortDir × NullsOrder)) (off : Nat) (lim : Option Nat)
    (hkept : (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) = []) :
    evalSelect db S (.mk d items froms filter grp ord off lim) = [] := by
  unfold evalSelect
  rw [hkept]
  cases grp with
  | none =>
    cases d <;> simp [uniqueBy, orderRows, sortBy, window]
    all_goals cases lim <;> rfl
  | some ks =>
    cases ks with
    | nil => exact absurd rfl hnotglob
    | cons _ _ =>
      cases d <;> simp [groupBy, uniqueBy, orderRows, sortBy, window]
      all_goals cases lim <;> rfl

private theorem evalSelect_mkEmpty (db : Tables α) (S : Stack α) (items : List (Expr × String)) :
    evalSelect db S (mkEmptySelect items) = [] := by
  apply evalSelect_mk_nil_of_kept_nil db S false _ [] [.lit (.bool false)] none (by simp) [] 0 none
  simp [evalFroms, holdsAll, evalExpr, Scalar.ofLit_bool, isTrue, truthOf, Scalar.truth_ofBool]

private theorem isKnownEmpty_sound (db : Tables α) (S : Stack α) :
    ∀ {q : Select}, isKnownEmpty q = true → evalSelect db S q = []
  | .mk d items froms filter grp ord off lim, h => by
    cases grp with
    | some ks =>
      cases ks with
      | nil => simp [isKnownEmpty] at h
      | cons k rest =>
        apply evalSelect_mk_nil_of_kept_nil db S d items froms filter (some (k :: rest)) (by simp)
        apply List.filter_eq_nil_iff.mpr
        intro lv _
        simp [holdsAll_false_of_any db (S ++ [lv]) h]
    | none =>
      apply evalSelect_mk_nil_of_kept_nil db S d items froms filter none (by simp)
      apply List.filter_eq_nil_iff.mpr
      intro lv _
      simp [holdsAll_false_of_any db (S ++ [lv]) h]
  | .unionAll names a b, h => by
    simp only [isKnownEmpty, Bool.and_eq_true] at h
    simp [evalSelect, isKnownEmpty_sound db S h.1, isKnownEmpty_sound db S h.2]

private theorem evalFroms_nil_acc (db : Tables α) (S : Stack α) :
    ∀ fs : List From, evalFroms db S fs [] = []
  | [] => rfl
  | .item _ :: rest => by simp [evalFroms, evalFroms_nil_acc db S rest]
  | .leftJoin _ _ :: rest => by simp [evalFroms, evalFroms_nil_acc db S rest]

private theorem evalFroms_nil_of_hasEmptyInnerFrom (db : Tables α) (S : Stack α) :
    ∀ {fs : List From} (acc : List (Level α)),
      hasEmptyInnerFrom fs = true → evalFroms db S fs acc = []
  | [], _, h => by simp [hasEmptyInnerFrom] at h
  | .item (.derived q) :: rest, acc, h => by
    simp only [hasEmptyInnerFrom, Bool.or_eq_true] at h
    rcases h with hq | hrest
    · simp only [evalFroms, evalItem, isKnownEmpty_sound db S hq, List.map_nil]
      have hemp : (acc.flatMap fun _ => ([] : List (Level α))) = [] := by
        induction acc with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [hemp, evalFroms_nil_acc]
    · simp only [evalFroms]
      exact evalFroms_nil_of_hasEmptyInnerFrom db S _ hrest
  | .item (.table _) :: rest, acc, h
  | .item (.lateral _) :: rest, acc, h
  | .item (.unnest _) :: rest, acc, h
  | .item (.recTrail ..) :: rest, acc, h
  | .item (.magicRecTrail ..) :: rest, acc, h
  | .item (.reach ..) :: rest, acc, h
  | .item (.minDepthReach ..) :: rest, acc, h
  | .item (.windowAgg ..) :: rest, acc, h => by
    simp only [evalFroms]
    exact evalFroms_nil_of_hasEmptyInnerFrom db S _ h
  | .leftJoin _ _ :: rest, acc, h => by
    simp only [evalFroms]
    exact evalFroms_nil_of_hasEmptyInnerFrom db S _ h

private theorem evalItems_names (db : Tables α) (S : Stack α) (g : List (Level α)) :
    ∀ items : List (Expr × String), (evalItems db S g items).map Prod.fst = items.map Prod.snd
  | [] => rfl
  | (_, n) :: rest => congrArg (n :: ·) (evalItems_names db S g rest)

private theorem zip_map_fst_snd {β γ : Type} :
    ∀ {xs : List (β × γ)} {ns : List β}, xs.map Prod.fst = ns → ns.zip (xs.map Prod.snd) = xs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, b) :: rest, n :: nrest, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    exact congrArg ((a, b) :: ·) (zip_map_fst_snd hrest)

private theorem zip_fst_of_len_eq {β γ : Type} :
    ∀ {ns : List β} {vs : List γ}, ns.length = vs.length → (ns.zip vs).map Prod.fst = ns
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | n :: nrest, v :: vrest, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    exact congrArg (n :: ·) (zip_fst_of_len_eq h)

private theorem evalSelect_row_names (db : Tables α) (S : Stack α) :
    ∀ (q : Select), branchesMatchArity q = true →
      ∀ (row : OutRow α), row ∈ evalSelect db S q → row.map Prod.fst = q.outputNames
  | .mk d items froms filter grp ord off lim, _, row, hmem => by
    unfold evalSelect at hmem
    have hwin : ∀ {rows : List (OutRow α)}, row ∈ window off lim rows → row ∈ rows := by
      intro rows h
      unfold window at h
      split at h
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
      · exact List.mem_of_mem_drop h
    have hord : ∀ {rows : List (OutRow α)}, row ∈ orderRows ord rows → row ∈ rows := by
      intro rows h
      exact (sortBy_perm _ rows).subset h
    have h1 := hord (hwin hmem)
    have h2 : row ∈ (match grp with
        | none => ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map fun lv => (lv, [lv])
        | some [] => [(((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).headD [],
            (evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)]
        | some ks => (groupBy (fun lv => evalKeys db (S ++ [lv]) ks)
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter)).map
            fun (g : List (Level α)) => (g.headD [], g)).map
        fun (p : Level α × List (Level α)) => evalItems db (S ++ [p.1]) p.2 items := by
      cases d with
      | false => exact h1
      | true => exact mem_uniqueBy_id.mp h1
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2
    exact evalItems_names db (S ++ [p.1]) p.2 items
  | .unionAll names a b, har, row, hmem => by
    simp only [branchesMatchArity, Bool.and_eq_true, beq_iff_eq] at har
    obtain ⟨⟨⟨hal, hbl⟩, ha⟩, hb⟩ := har
    simp only [evalSelect, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · have hrn := evalSelect_row_names db S a ha r hr
      have hlen : names.length = (r.map Prod.snd).length := by
        have := congrArg List.length hrn
        simp only [List.length_map] at this ⊢
        omega
      exact zip_fst_of_len_eq hlen
    · have hrn := evalSelect_row_names db S b hb r hr
      have hlen : names.length = (r.map Prod.snd).length := by
        have := congrArg List.length hrn
        simp only [List.length_map] at this ⊢
        omega
      exact zip_fst_of_len_eq hlen

theorem emptyPruneSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (emptyPruneSelect S.length q) = evalSelect db S q := by
  cases q with
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some ks =>
      cases ks with
      | nil => rfl
      | cons k krest =>
        simp only [emptyPruneSelect]
        split
        · rename_i h
          rw [evalSelect_mkEmpty]
          symm
          apply evalSelect_mk_nil_of_kept_nil db S d items froms filter (some (k :: krest)) (by simp)
          simp only [Bool.or_eq_true] at h
          rcases h with hf | he
          · apply List.filter_eq_nil_iff.mpr
            intro lv _
            simp [holdsAll_false_of_any db (S ++ [lv]) hf]
          · rw [evalFroms_nil_of_hasEmptyInnerFrom db S [[]] he]; rfl
        · rfl
    | none =>
      simp only [emptyPruneSelect]
      split
      · rename_i h
        rw [evalSelect_mkEmpty]
        symm
        apply evalSelect_mk_nil_of_kept_nil db S d items froms filter none (by simp)
        simp only [Bool.or_eq_true] at h
        rcases h with hf | he
        · apply List.filter_eq_nil_iff.mpr
          intro lv _
          simp [holdsAll_false_of_any db (S ++ [lv]) hf]
        · rw [evalFroms_nil_of_hasEmptyInnerFrom db S [[]] he]; rfl
      · rfl
  | unionAll names a b =>
    simp only [emptyPruneSelect]
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨ha, hbn⟩, hbar⟩ := h
      simp only [evalSelect, isKnownEmpty_sound db S ha, List.map_nil, List.nil_append]
      symm
      conv => rhs; rw [← List.map_id (evalSelect db S b)]
      apply List.map_congr_left
      intro row hrow
      have hrn := evalSelect_row_names db S b hbar row hrow
      rw [hbn] at hrn
      exact zip_map_fst_snd hrn
    · split
      · rename_i h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨hb, han⟩, haar⟩ := h
        simp only [evalSelect, isKnownEmpty_sound db S hb, List.map_nil, List.append_nil]
        symm
        conv => rhs; rw [← List.map_id (evalSelect db S a)]
        apply List.map_congr_left
        intro row hrow
        have hrn := evalSelect_row_names db S a haar row hrow
        rw [han] at hrn
        exact zip_map_fst_snd hrn
      · rfl

theorem emptyPrune_sound (db : Tables α) (q : Query) :
    evalQuery db (emptyPrune q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => emptyPruneSelect_sound db S q) [] q

end EmptyPruneSoundness

/-! ## Part 2: `UNION` → `UNION ALL` via disjointness & uniqueness (`setop.union-distinct`) -/

/-- Flatten a `unionAll` tree into its list of leaf branches. -/
def flattenUnionBranches : Select → List Select
  | .unionAll _ a b => flattenUnionBranches a ++ flattenUnionBranches b
  | q => [q]

/-- Extract a constant literal known to hold for output column `idx` of a branch `Select`.
Matches either:
- a direct boolean literal `.lit (.bool b)` at `items[idx]`, or
- a column reference `.col l p c` at `items[idx]` equated to a literal in `filter`
  (when `grp = none` so `p.1` satisfies `filter`). -/
def branchColConst (idx : Nat) : Select → Option Lit
  | .mk _ items _ filter none _ _ _ =>
    match items[idx]? with
    | some (.lit (.bool b), _) => some (.bool b)
    | some (.col l p c, _) =>
      (extractColConsts filter).findSome? fun (r, v) =>
        if r == (l, p, c) then some v else none
    | _ => none
  | _ => none

/-- Whether two branches are provably disjoint on some output column index `< arity`. -/
def branchesDisjoint (arity : Nat) (b₁ b₂ : Select) : Bool :=
  (List.range arity).any fun idx =>
    match branchColConst idx b₁, branchColConst idx b₂ with
    | some v₁, some v₂ => litsConflict v₁ v₂
    | _, _ => false

/-- Pairwise check over a list of branches. -/
def allPairsDisjoint (arity : Nat) : List Select → Bool
  | [] => true
  | b :: rest =>
    rest.all (branchesDisjoint arity b) && allPairsDisjoint arity rest

/-- Whether a single leaf branch produces duplicate-free rows on any valid database. -/
def isBranchUnique (m : Mapping) (lvl : Nat) : Select → Bool
  | .mk true _ _ _ _ _ _ _ => true
  | .mk false items froms _ grp _ _ _ => isDistinctRedundant m lvl items froms grp
  | .unionAll .. => false

/-- Check whether `List String` has no duplicates. -/
def nodupStrings : List String → Bool
  | [] => true
  | s :: rest => !rest.contains s && nodupStrings rest

/-- Drop redundant `DISTINCT` on `SELECT DISTINCT items FROM (u) ...` when `u` is a
`UNION ALL` of pairwise-disjoint, internally-unique branches and all columns of `u`
are directly projected in `items`. -/
def unionDistinctElimSelect (m : Mapping) (lvl : Nat) : Select → Select
  | q@(.mk true items [.item (.derived u@(.unionAll names _ _))] filter none ord off lim) =>
    let branches := flattenUnionBranches u
    if nodupStrings names &&
       branchesMatchArity u &&
       names.all (fun n => itemsProjectCol lvl 0 n items) &&
       branches.all (isBranchUnique m lvl) &&
       allPairsDisjoint names.length branches then
      .mk false items [.item (.derived u)] filter none ord off lim
    else q
  | q => q

def unionDistinctElim (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (unionDistinctElimSelect m) 0

theorem unionDistinctElimSelect_outputNames (m : Mapping) (lvl : Nat) (q : Select) :
    (unionDistinctElimSelect m lvl q).outputNames = q.outputNames := by
  unfold unionDistinctElimSelect
  split
  · dsimp only; split <;> rfl
  · rfl

theorem unionDistinctElim_outputNames (m : Mapping) (q : Query) :
    (unionDistinctElim m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (unionDistinctElimSelect_outputNames m) 0 q

section UnionDistinctSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem nodupStrings_sound : ∀ {xs : List String}, nodupStrings xs = true → xs.Nodup
  | [], _ => .nil
  | s :: rest, h => by
    simp only [nodupStrings, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodupStrings_sound h.2⟩
    intro hmem
    have hc : rest.contains s = true := List.contains_iff_mem.mpr hmem
    rw [hc] at h
    exact Bool.noConfusion h.1

private theorem uniqueBy_id_of_nodup' {β : Type} [DecidableEq β] :
    ∀ {l : List β}, l.Nodup → uniqueBy id l = l
  | [], _ => rfl
  | x :: xs, hnd => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
    simp only [uniqueBy]
    have hnot : (xs.any fun y => decide (y = x)) = false := by
      cases h : xs.any fun y => decide (y = x) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h
        simp only [decide_eq_true_eq] at heq
        subst heq
        exact hx hy
    simp only [id, hnot, Bool.false_eq_true, ↓reduceIte]
    exact congrArg (x :: ·) (uniqueBy_id_of_nodup' hxs)

private theorem litsConflict_ne {v₁ v₂ : Lit} {x : α}
    (h : litsConflict v₁ v₂ = true)
    (h₁ : Scalar.ofLit v₁ = some x) (h₂ : Scalar.ofLit v₂ = some x) : False := by
  cases v₁ <;> cases v₂ <;> simp [litsConflict] at h
  · rw [Scalar.ofLit_bool] at h₁ h₂
    cases h₁
    have htb := congrArg Scalar.truth (Option.some.inj h₂)
    rw [Scalar.truth_ofBool, Scalar.truth_ofBool] at htb
    exact h (Option.some.inj htb).symm
  · exact h (Scalar.ofLit_int_inj _ _ _ h₁ h₂)
  · exact h (Scalar.ofLit_string_inj _ _ _ h₁ h₂)

private theorem extractColConsts_holds {db : Tables α} {S : Stack α} {r : ColRef} {v : Lit} :
    ∀ {fs : List Expr}, holdsAll db S fs = true → (r, v) ∈ extractColConsts fs →
      ∃ x, lookupCol S r.1 r.2.1 r.2.2 = some x ∧ Scalar.ofLit v = some x
  | [], _, hm => by simp [extractColConsts] at hm
  | e :: rest, hh, hm => by
    simp only [holdsAll, Bool.and_eq_true] at hh
    cases e with
    | cmp op a b =>
      cases op with
      | eq =>
        cases a with
        | col l p c =>
          cases b with
          | lit w =>
            simp only [extractColConsts, List.mem_cons] at hm
            rcases hm with hpair | hrest
            · cases hpair
              have hev := hh.1
              simp only [evalExpr, cmpCell, isTrue, truthOf] at hev
              cases hl : lookupCol S l p c with
              | none => simp [hl] at hev
              | some x =>
                cases hw : (Scalar.ofLit v : Option α) with
                | none => simp [hl, hw] at hev
                | some y =>
                  simp only [hl, hw, cmpVal, Option.bind, Scalar.truth_ofBool, beq_iff_eq,
                    Option.some.injEq, decide_eq_true_eq] at hev
                  subst hev
                  exact ⟨x, rfl, rfl⟩
            · exact extractColConsts_holds hh.2 hrest
          | _ => exact extractColConsts_holds hh.2 (by simpa [extractColConsts] using hm)
        | lit w =>
          cases b with
          | col l p c =>
            simp only [extractColConsts, List.mem_cons] at hm
            rcases hm with hpair | hrest
            · cases hpair
              have hev := hh.1
              simp only [evalExpr, cmpCell, isTrue, truthOf] at hev
              cases hw : (Scalar.ofLit v : Option α) with
              | none => simp [hw] at hev
              | some y =>
                cases hl : lookupCol S l p c with
                | none => simp [hw, hl] at hev
                | some x =>
                  simp only [hw, hl, cmpVal, Option.bind, Scalar.truth_ofBool, beq_iff_eq,
                    Option.some.injEq, decide_eq_true_eq] at hev
                  subst hev
                  exact ⟨y, rfl, rfl⟩
            · exact extractColConsts_holds hh.2 hrest
          | _ => exact extractColConsts_holds hh.2 (by simpa [extractColConsts] using hm)
        | _ => exact extractColConsts_holds hh.2 (by simpa [extractColConsts] using hm)
      | _ => exact extractColConsts_holds hh.2 (by simpa [extractColConsts] using hm)
    | _ => exact extractColConsts_holds hh.2 (by simpa [extractColConsts] using hm)

private theorem evalItems_getElem? (db : Tables α) (S : Stack α) (g : List (Level α)) :
    ∀ (items : List (Expr × String)) (idx : Nat) (e : Expr) (n : String),
      items[idx]? = some (e, n) →
      (evalItems db S g items)[idx]? = some (n, evalExpr db S g e)
  | [], _, _, _, h => by simp at h
  | (e₀, n₀) :: rest, 0, e, n, h => by cases h; rfl
  | _ :: rest, idx + 1, e, n, h => evalItems_getElem? db S g rest idx e n h

private theorem branchColConst_sound (db : Tables α) (S : Stack α) {b : Select} {idx : Nat} {v : Lit}
    (hc : branchColConst idx b = some v) :
    ∀ row ∈ evalSelect db S b, ∃ x, row[idx]?.map Prod.snd = some (some x) ∧ Scalar.ofLit v = some x := by
  intro row hrow
  cases b with
  | unionAll _ _ _ => simp [branchColConst] at hc
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => simp [branchColConst] at hc
    | none =>
      unfold evalSelect at hrow
      have hwin : ∀ {rows : List (OutRow α)}, row ∈ window off lim rows → row ∈ rows := by
        intro rows h; unfold window at h; split at h
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
        · exact List.mem_of_mem_drop h
      have h1 := (sortBy_perm _ _).subset (hwin hrow)
      have h2 : row ∈ ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map
          fun lv => evalItems db (S ++ [lv]) [lv] items := by
        have hmap : (((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map
            fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) =
            ((evalFroms db S froms [[]]).filter fun lv => holdsAll db (S ++ [lv]) filter).map
            fun lv => evalItems db (S ++ [lv]) [lv] items := by
          rw [List.map_map]; rfl
        cases d with
        | false => rw [← hmap]; exact h1
        | true => rw [← hmap]; exact mem_uniqueBy_id.mp h1
      obtain ⟨lv, hlv, rfl⟩ := List.mem_map.mp h2
      have hfilt := (List.mem_filter.mp hlv).2
      simp only [branchColConst] at hc
      cases hget : items[idx]? with
      | none => simp [hget] at hc
      | some p =>
        rw [hget] at hc
        rcases p with ⟨e, n⟩
        have hrow_idx := evalItems_getElem? db (S ++ [lv]) [lv] items idx e n hget
        cases e with
        | lit w =>
          cases w with
          | bool bv =>
            simp only [Option.some.injEq] at hc
            subst hc
            refine ⟨Scalar.ofBool bv, ?_, Scalar.ofLit_bool bv⟩
            simp [hrow_idx, evalExpr, Scalar.ofLit_bool]
          | _ => simp at hc
        | col l p c =>
          obtain ⟨⟨r, w⟩, hmem, hfind⟩ := findSome?_some hc
          split at hfind
          · rename_i heq
            simp only [beq_iff_eq] at heq
            subst heq
            cases hfind
            obtain ⟨x, hl, hw⟩ := extractColConsts_holds hfilt hmem
            refine ⟨x, ?_, hw⟩
            simp [hrow_idx, evalExpr, hl]
          · cases hfind
        | _ => simp at hc

private theorem branchesDisjoint_sound (db : Tables α) (S : Stack α) {arity : Nat} {b₁ b₂ : Select}
    (hdisj : branchesDisjoint arity b₁ b₂ = true)
    (_h1len : b₁.outputNames.length = arity) (_h2len : b₂.outputNames.length = arity)
    (names : List String) (hnlen : names.length = arity) :
    ∀ r₁ ∈ evalSelect db S b₁, ∀ r₂ ∈ evalSelect db S b₂,
      names.zip (r₁.map Prod.snd) ≠ names.zip (r₂.map Prod.snd) := by
  simp only [branchesDisjoint, List.any_eq_true, List.mem_range] at hdisj
  obtain ⟨idx, hidx, hconf⟩ := hdisj
  cases hc1 : branchColConst idx b₁ with
  | none => simp [hc1] at hconf
  | some v₁ =>
    rw [hc1] at hconf
    cases hc2 : branchColConst idx b₂ with
    | none => simp [hc2] at hconf
    | some v₂ =>
      rw [hc2] at hconf
      intro r₁ hr₁ r₂ hr₂ heq
      obtain ⟨x₁, hx₁, hv₁⟩ := branchColConst_sound db S hc1 r₁ hr₁
      obtain ⟨x₂, hx₂, hv₂⟩ := branchColConst_sound db S hc2 r₂ hr₂
      have hget : (names.zip (r₁.map Prod.snd))[idx]? = (names.zip (r₂.map Prod.snd))[idx]? :=
        congrArg (·[idx]?) heq
      have hget_zip : ∀ (ns : List String) (r : OutRow α) (x : α),
          idx < ns.length → r[idx]?.map Prod.snd = some (some x) →
          (ns.zip (r.map Prod.snd))[idx]?.map Prod.snd = some (some x) := by
        intro ns r x hlt hr
        have hlt_r : idx < r.length := by
          cases hr_eq : r[idx]? with
          | none => simp [hr_eq] at hr
          | some _ => exact (List.getElem?_eq_some_iff.mp hr_eq).1
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp only [Option.map_some, List.getElem_zip, List.getElem_map]
        rw [List.getElem?_eq_getElem hlt_r] at hr
        exact hr
      have hz1 := hget_zip names r₁ x₁ (by omega) hx₁
      have hz2 := hget_zip names r₂ x₂ (by omega) hx₂
      rw [hget] at hz1
      rw [hz1] at hz2
      cases hz2
      exact litsConflict_ne hconf hv₁ hv₂

private theorem isBranchUnique_nodup {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) {b : Select} (hu : isBranchUnique m S.length b = true) :
    (evalSelect db S b).Nodup := by
  cases b with
  | unionAll _ _ _ => simp [isBranchUnique] at hu
  | mk d items froms filter grp ord off lim =>
    have hwin_nd : ∀ {rows : List (OutRow α)}, rows.Nodup → (window off lim rows).Nodup := by
      intro rows hnd
      unfold window
      split
      · exact hnd.drop.take
      · exact hnd.drop
    have hord_nd : ∀ {rows : List (OutRow α)}, rows.Nodup → (orderRows ord rows).Nodup := by
      intro rows hnd
      exact (sortBy_perm _ rows).nodup_iff.mpr hnd
    cases d with
    | true =>
      unfold evalSelect
      exact hwin_nd (hord_nd (uniqueBy_id_nodup _))
    | false =>
      simp only [isBranchUnique] at hu
      have hsel := distinctElimSelect_sound hv S (.mk true items froms filter grp ord off lim)
      simp only [distinctElimSelect, hu, ↓reduceIte] at hsel
      rw [hsel]
      unfold evalSelect
      exact hwin_nd (hord_nd (uniqueBy_id_nodup _))

private theorem map_zip_nodup {names : List String} {rows : List (OutRow α)}
    (hlen : ∀ r ∈ rows, r.map Prod.fst = r_names)
    (hsz : r_names.length = names.length)
    (hnd : rows.Nodup) :
    (rows.map fun r => names.zip (r.map Prod.snd)).Nodup := by
  induction rows with
  | nil => exact .nil
  | cons r rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx => hlen x (List.mem_cons_of_mem _ hx)) hnd.2⟩
    intro hmem
    obtain ⟨r', hr', heq⟩ := List.mem_map.mp hmem
    have h1 := hlen r (List.mem_cons_self ..)
    have h2 := hlen r' (List.mem_cons_of_mem _ hr')
    have hsnd : r'.map Prod.snd = r.map Prod.snd := by
      have hzip_snd : ∀ {ns : List String} {xs : List (Option α)},
          ns.length = xs.length → (ns.zip xs).map Prod.snd = xs := by
        intro ns xs; induction ns generalizing xs with
        | nil => cases xs <;> simp
        | cons _ _ ihn => cases xs with | nil => simp | cons _ _ => simp; intro h; exact ihn h
      have h1len : names.length = (r.map Prod.snd).length := by
        have := congrArg List.length h1; simp only [List.length_map] at this ⊢; omega
      have h2len : names.length = (r'.map Prod.snd).length := by
        have := congrArg List.length h2; simp only [List.length_map] at this ⊢; omega
      have := congrArg (List.map Prod.snd) heq
      rw [hzip_snd h2len, hzip_snd h1len] at this
      exact this
    have hrr' : r' = r := by
      rw [← zip_map_fst_snd h2, ← zip_map_fst_snd h1, hsnd]
    exact hnd.1 (hrr' ▸ hr')

private theorem flattenUnion_eval (db : Tables α) (S : Stack α) :
    ∀ (u : Select) (names : List String),
      branchesMatchArity u = true →
      u.outputNames.length = names.length →
      (evalSelect db S u).map (fun r => names.zip (r.map Prod.snd)) =
        (flattenUnionBranches u).flatMap fun b =>
          (evalSelect db S b).map fun r => names.zip (r.map Prod.snd)
  | .mk .., names, _, _ => by simp [flattenUnionBranches]
  | .unionAll uns a b, names, har, hlen => by
    simp only [branchesMatchArity, Bool.and_eq_true, beq_iff_eq] at har
    obtain ⟨⟨⟨hal, hbl⟩, ha⟩, hb⟩ := har
    simp only [Select.outputNames] at hlen
    simp only [flattenUnionBranches, evalSelect, List.map_append, List.flatMap_append]
    have hcomp : ∀ (x : Select), branchesMatchArity x = true → x.outputNames.length = uns.length →
        ((evalSelect db S x).map (fun r => uns.zip (r.map (·.2)))).map
          (fun r => names.zip (r.map Prod.snd)) =
        (evalSelect db S x).map (fun r => names.zip (r.map Prod.snd)) := by
      intro x hx hxl
      rw [List.map_map]
      apply List.map_congr_left
      intro r hr
      have hrn := evalSelect_row_names db S x hx r hr
      have hlen_r : uns.length = (r.map Prod.snd).length := by
        have := congrArg List.length hrn; simp only [List.length_map] at this ⊢; omega
      have hzip_snd : ∀ {ns : List String} {xs : List (Option α)},
          ns.length = xs.length → (ns.zip xs).map Prod.snd = xs := by
        intro ns xs; induction ns generalizing xs with
        | nil => cases xs <;> simp
        | cons _ _ ihn => cases xs with | nil => simp | cons _ _ => simp; intro h; exact ihn h
      have hsnd := hzip_snd hlen_r
      simp only [Function.comp_apply]
      exact congrArg (names.zip ·) hsnd
    rw [hcomp a ha hal, hcomp b hb hbl,
      flattenUnion_eval db S a names ha (hal.trans hlen),
      flattenUnion_eval db S b names hb (hbl.trans hlen)]

private theorem flattenUnion_arity :
    ∀ {u : Select}, branchesMatchArity u = true →
      ∀ b ∈ flattenUnionBranches u, b.outputNames.length = u.outputNames.length ∧ branchesMatchArity b = true
  | .mk .., har, b, hb => by
    simp only [flattenUnionBranches, List.mem_singleton] at hb
    subst hb; exact ⟨rfl, har⟩
  | .unionAll names a b, har, x, hx => by
    simp only [branchesMatchArity, Bool.and_eq_true, beq_iff_eq] at har
    obtain ⟨⟨⟨hal, hbl⟩, ha⟩, hb⟩ := har
    simp only [flattenUnionBranches, List.mem_append] at hx
    rcases hx with hxa | hxb
    · obtain ⟨h1, h2⟩ := flattenUnion_arity ha x hxa
      exact ⟨h1.trans hal, h2⟩
    · obtain ⟨h1, h2⟩ := flattenUnion_arity hb x hxb
      exact ⟨h1.trans hbl, h2⟩

private theorem flatMap_branches_nodup {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) (names : List String) :
    ∀ (bs : List Select),
      (∀ b ∈ bs, b.outputNames.length = names.length ∧ branchesMatchArity b = true) →
      bs.all (isBranchUnique m S.length) = true →
      allPairsDisjoint names.length bs = true →
      (bs.flatMap fun b => (evalSelect db S b).map fun r => names.zip (r.map Prod.snd)).Nodup
  | [], _, _, _ => .nil
  | b :: rest, har, huniq, hdisj => by
    simp only [List.all_cons, Bool.and_eq_true] at huniq
    simp only [allPairsDisjoint, Bool.and_eq_true] at hdisj
    simp only [List.flatMap_cons]
    have hb_ar := har b (List.mem_cons_self ..)
    have hb_nd : ((evalSelect db S b).map fun r => names.zip (r.map Prod.snd)).Nodup :=
      map_zip_nodup (evalSelect_row_names db S b hb_ar.2) hb_ar.1 (isBranchUnique_nodup hv S huniq.1)
    have hrest_nd := flatMap_branches_nodup hv S names rest
      (fun x hx => har x (List.mem_cons_of_mem _ hx)) huniq.2 hdisj.2
    rw [List.Nodup, List.pairwise_append]
    refine ⟨hb_nd, hrest_nd, ?_⟩
    intro x hx y hy heq
    subst heq
    obtain ⟨r₁, hr₁, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b₂, hb₂, hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨r₂, hr₂, heq2⟩ := List.mem_map.mp hy'
    have hb₂_ar := har b₂ (List.mem_cons_of_mem _ hb₂)
    have hdisj_b := List.all_eq_true.mp hdisj.1 b₂ hb₂
    exact branchesDisjoint_sound db S hdisj_b hb_ar.1 hb₂_ar.1 names rfl r₁ hr₁ r₂ hr₂ heq2.symm

private theorem lookupCell_zip_eq {names : List String} (hnd : names.Nodup) :
    ∀ {r₁ r₂ : OutRow α},
      r₁.map Prod.fst = names → r₂.map Prod.fst = names →
      (∀ n ∈ names, lookupCell r₁ n = lookupCell r₂ n) → r₁ = r₂ := by
  induction names with
  | nil =>
    intro r₁ r₂ h1 h2 _
    cases r₁ <;> cases r₂ <;> simp at h1 h2 ⊢
  | cons n rest ih =>
    intro r₁ r₂ h1 h2 hlk
    cases r₁ with
    | nil => simp at h1
    | cons p₁ t₁ =>
      cases r₂ with
      | nil => simp at h2
      | cons p₂ t₂ =>
        rcases p₁ with ⟨n₁, v₁⟩
        rcases p₂ with ⟨n₂, v₂⟩
        simp only [List.map_cons, List.cons.injEq] at h1 h2
        obtain ⟨rfl, ht₁⟩ := h1
        obtain ⟨rfl, ht₂⟩ := h2
        rw [List.nodup_cons] at hnd
        have hv : v₁ = v₂ := by
          have := hlk n₂ (List.mem_cons_self ..)
          simpa [lookupCell] using this
        subst hv
        congr 1
        apply ih hnd.2 ht₁ ht₂
        intro m hm
        have hne : (n₂ == m) = false := by
          cases h : (n₂ == m) with
          | false => rfl
          | true => exact absurd (beq_iff_eq.mp h ▸ hm) hnd.1
        have := hlk m (List.mem_cons_of_mem _ hm)
        simpa [lookupCell, hne] using this

private theorem evalItems_eq_implies_lookupCol' {db : Tables α} {S₁ S₂ : Stack α}
    {g₁ g₂ : List (Level α)} {l p : Nat} {c : String} {items : List (Expr × String)}
    (hproj : itemsProjectCol l p c items = true)
    (heq : evalItems db S₁ g₁ items = evalItems db S₂ g₂ items) :
    lookupCol S₁ l p c = lookupCol S₂ l p c := by
  induction items with
  | nil => simp [itemsProjectCol] at hproj
  | cons hd rest ih =>
    simp only [evalItems, List.cons.injEq, Prod.mk.injEq] at heq
    simp only [itemsProjectCol, List.any_cons, Bool.or_eq_true] at hproj
    rcases hproj with hhd | hrest
    · cases h1 : hd.1 with
      | col l' p' c' =>
        simp only [h1, Bool.and_eq_true, beq_iff_eq] at hhd
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hhd
        simpa [h1, evalExpr] using heq.1.2
      | _ => simp [h1] at hhd
    · exact ih hrest heq.2

private theorem nodup_map_of_inj {β γ : Type} (f : β → γ) :
    ∀ {xs : List β}, xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup
  | [], _, _ => .nil
  | x :: rest, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj f hnd.2 (fun a ha b hb =>
      hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hmem
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
    have hxy := hinj y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) heq
    subst hxy
    exact hnd.1 hy

theorem unionDistinctElimSelect_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (unionDistinctElimSelect m S.length q) = evalSelect db S q := by
  unfold unionDistinctElimSelect
  split
  · rename_i items names a b filter ord off lim
    dsimp only
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨⟨hnd_names, har⟩, hproj⟩, huniq⟩, hdisj⟩ := hcond
      have hnd_s : names.Nodup := nodupStrings_sound hnd_names
      have hu_nd : (evalSelect db S (.unionAll names a b)).Nodup := by
        have hzip_id : (evalSelect db S (.unionAll names a b)).map
            (fun r => names.zip (r.map Prod.snd)) =
            evalSelect db S (.unionAll names a b) := by
          conv => rhs; rw [← List.map_id (evalSelect db S (.unionAll names a b))]
          apply List.map_congr_left
          intro r hr
          exact zip_map_fst_snd (evalSelect_row_names db S (.unionAll names a b) har r hr)
        rw [← hzip_id, flattenUnion_eval db S (.unionAll names a b) names har rfl]
        exact flatMap_branches_nodup hv S names _ (flattenUnion_arity har) huniq hdisj
      unfold evalSelect
      apply congrArg (window off lim ∘ orderRows ord)
      have hfroms : evalFroms db S [.item (.derived (.unionAll names a b))] [[]] =
          (evalSelect db S (.unionAll names a b)).map (fun r => [lookupCell r]) := by
        simp [evalFroms, evalItem, List.map_map]
      dsimp only
      rw [hfroms, List.filter_map, List.map_map, List.map_map]
      have hout_nd : (((evalSelect db S (.unionAll names a b)).filter
          (fun r => holdsAll db (S ++ [[lookupCell r]]) filter)).map
          (fun r => evalItems db (S ++ [[lookupCell r]]) [[lookupCell r]] items)).Nodup := by
        apply nodup_map_of_inj
        · exact hu_nd.filter _
        · intro r₁ hr₁ r₂ hr₂ heq
          have h1m := (List.mem_filter.mp hr₁).1
          have h2m := (List.mem_filter.mp hr₂).1
          apply lookupCell_zip_eq hnd_s
            (evalSelect_row_names db S (.unionAll names a b) har r₁ h1m)
            (evalSelect_row_names db S (.unionAll names a b) har r₂ h2m)
          intro n hn
          have hp := List.all_eq_true.mp hproj n hn
          have hl := evalItems_eq_implies_lookupCol' hp heq
          simpa [lookupCol] using hl
      exact (uniqueBy_id_of_nodup' hout_nd).symm
    · rfl
  · rfl

theorem unionDistinctElim_sound {m : Mapping} {db : Tables α} (hv : ValidDb m db) (q : Query) :
    evalQuery db (unionDistinctElim m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => unionDistinctElimSelect_sound hv S q) [] q

end UnionDistinctSoundness

end CypherLean.Sql

