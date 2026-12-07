import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Optimize.EmptyUnionElim
import CypherLean.Optimize.ExprSimplify
import CypherLean.Optimize.DerivedFlatten
import CypherLean.Optimize.AggPullupOrExpand

/-!
# Verified Set-Operation Distribution, Set-Op-to-Filter Folding, and Projection Expression Pushdown

Three verified SQL IR optimization passes:

1. **`setOpJoinDistribute` (`setop.join-distribute`)**:
   Distributes a join over a `UNION ALL` derived table in the first `FROM` position:
   `SELECT items FROM (a UNION ALL b), rest WHERE filter`
   → `(SELECT items FROM a, rest WHERE filter) UNION ALL (SELECT items FROM b, rest WHERE filter)`
   when `rest ≠ []`, `a.outputNames == names`, `b.outputNames == names`, and both branches
   satisfy `branchesMatchArity`. Proved sound with exact list equality (`setOpJoinDistribute_sound`)
   and output-name preservation (`setOpJoinDistribute_outputNames`), unconditionally.

2. **`setOpToFilter` (`setop.to-filter`)**:
   Folds a `UNION ALL` of two single-table scans over the same table and identical projections
   with provably disjoint `WHERE` predicates into a single scan with disjunctive `WHERE`:
   - exact dual of `orExpand` (branch 2 guarded by `NOT p1 OR p1 IS NULL`), and
   - range/equality-contradicting predicates (`rangeHasContradiction (flattenFilters [p1, p2])`).
   Proved sound up to `List.Perm` (`setOpToFilter_perm`), exact under `EXISTS`
   (`setOpToFilter_exists_sound`), and output-name preserving (`setOpToFilter_outputNames`).

3. **`projExprPushdown` (`proj.expr-pushdown`)**:
   Pushes pure outer projection expressions down through a plain derived table
   `SELECT outerItems FROM (SELECT innerItems FROM iFroms WHERE iFilter)` (when `innerItems`
   has duplicate-free output names and every column referenced in `outerItems` is either from
   an outer level `< lvl` or a uniquely defined column `(lvl, 0, c)` of `innerItems`),
   eliminating the intermediate derived-table projection wrapper. Proved sound with exact
   list equality (`projExprPushdown_sound`) and output-name preservation
   (`projExprPushdown_outputNames`).
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Shared Helpers -/

/-- Structural equality test on `SELECT` projection item lists. -/
def itemsSynEq : List (Expr × String) → List (Expr × String) → Bool
  | [], [] => true
  | (e1, n1) :: r1, (e2, n2) :: r2 => exprSynEq e1 e2 && n1 == n2 && itemsSynEq r1 r2
  | _, _ => false

theorem itemsSynEq_eq : ∀ (a b : List (Expr × String)), itemsSynEq a b = true → a = b
  | [], [], _ => rfl
  | (e1, n1) :: r1, (e2, n2) :: r2, h => by
    simp only [itemsSynEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [exprSynEq_eq e1 e2 h.1.1, h.1.2, itemsSynEq_eq r1 r2 h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

section SharedRowHelpers
variable {α : Type} [Scalar α] [DecidableEq α]

omit [Scalar α] [DecidableEq α] in
private theorem zip_map_fst_snd_eq :
    ∀ {xs : List (String × Option α)} {ns : List String},
      xs.map Prod.fst = ns → ns.zip (xs.map Prod.snd) = xs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, b) :: rest, n :: nrest, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, hrest⟩ := h
    exact congrArg ((a, b) :: ·) (zip_map_fst_snd_eq hrest)

omit [Scalar α] [DecidableEq α] in
private theorem zip_fst_of_len :
    ∀ {ns : List String} {vs : List (Option α)},
      ns.length = vs.length → (ns.zip vs).map Prod.fst = ns
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | n :: nrest, v :: vrest, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    exact congrArg (n :: ·) (zip_fst_of_len h)

private theorem evalSelect_row_names_of_arity (db : Tables α) (S : Stack α) :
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
    have h1 := (sortBy_perm _ _).subset (hwin hmem)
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
    exact evalItems_map_fst db (S ++ [p.1]) p.2 items
  | .unionAll names a b, har, row, hmem => by
    simp only [branchesMatchArity, Bool.and_eq_true, beq_iff_eq] at har
    obtain ⟨⟨⟨hal, hbl⟩, ha⟩, hb⟩ := har
    simp only [evalSelect, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · have hrn := evalSelect_row_names_of_arity db S a ha r hr
      have hlen : names.length = (r.map Prod.snd).length := by
        have := congrArg List.length hrn
        simp only [List.length_map] at this ⊢
        omega
      exact zip_fst_of_len hlen
    · have hrn := evalSelect_row_names_of_arity db S b hb r hr
      have hlen : names.length = (r.map Prod.snd).length := by
        have := congrArg List.length hrn
        simp only [List.length_map] at this ⊢
        omega
      exact zip_fst_of_len hlen

private theorem map_relabel_eq_self (db : Tables α) (S : Stack α)
    (names : List String) (q : Select)
    (hnames : q.outputNames = names) (har : branchesMatchArity q = true) :
    (evalSelect db S q).map (fun row => names.zip (row.map Prod.snd)) = evalSelect db S q := by
  conv => rhs; rw [← List.map_id (evalSelect db S q)]
  apply List.map_congr_left
  intro row hrow
  have hrn := evalSelect_row_names_of_arity db S q har row hrow
  rw [hnames] at hrn
  exact zip_map_fst_snd_eq hrn

end SharedRowHelpers

/-! ## Pass 1: `setop.join-distribute` (`setOpJoinDistribute`) -/

/-- Local `setop.join-distribute` rewrite: distributes a non-empty trailing `FROM` list
over a `UNION ALL` derived table in the first `FROM` position. -/
def setOpJoinDistributeSelect : Select → Select
  | q@(.mk false items (.item (.derived (.unionAll names a b)) :: r :: rest) filter none [] 0 none) =>
    if a.outputNames == names && b.outputNames == names &&
       branchesMatchArity a && branchesMatchArity b then
      Select.unionAll (items.map Prod.snd)
        (.mk false items (.item (.derived a) :: r :: rest) filter none [] 0 none)
        (.mk false items (.item (.derived b) :: r :: rest) filter none [] 0 none)
    else q
  | q => q

/-- **`setOpJoinDistribute`** (`setop.join-distribute`): bottom-up distribution of joins
over `UNION ALL` derived tables. -/
def setOpJoinDistribute (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (fun _ s => setOpJoinDistributeSelect s) 0

theorem setOpJoinDistributeSelect_outputNames (q : Select) :
    (setOpJoinDistributeSelect q).outputNames = q.outputNames := by
  unfold setOpJoinDistributeSelect
  split
  · split <;> rfl
  · rfl

theorem setOpJoinDistribute_outputNames (q : Query) :
    (setOpJoinDistribute q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun _ s => setOpJoinDistributeSelect_outputNames s) 0 q

section SetOpJoinDistributeSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem evalFroms_append_acc (db : Tables α) (S : Stack α) (fs : List From)
    (acc1 acc2 : List (Level α)) :
    evalFroms db S fs (acc1 ++ acc2) = evalFroms db S fs acc1 ++ evalFroms db S fs acc2 := by
  rw [evalFroms_flatMap db S fs (acc1 ++ acc2), List.flatMap_append,
    ← evalFroms_flatMap db S fs acc1, ← evalFroms_flatMap db S fs acc2]

theorem setOpJoinDistributeSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (setOpJoinDistributeSelect q) = evalSelect db S q := by
  unfold setOpJoinDistributeSelect
  split
  · rename_i items names a b r rest filter
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨han, hbn⟩, haar⟩, hbar⟩ := hcond
      have hunion : evalSelect db S (.unionAll names a b) = evalSelect db S a ++ evalSelect db S b := by
        simp only [evalSelect]
        rw [map_relabel_eq_self db S names a han haar, map_relabel_eq_self db S names b hbn hbar]
      have hfroms :
          evalFroms db S (.item (.derived (.unionAll names a b)) :: r :: rest) [[]] =
            evalFroms db S (.item (.derived a) :: r :: rest) [[]] ++
            evalFroms db S (.item (.derived b) :: r :: rest) [[]] := by
        simp only [evalFroms, evalItem, hunion, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.map_append]
        exact evalFroms_append_acc db S (r :: rest) _ _
      simp only [evalSelect, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte]
      have hrelabel : ∀ (xs : List (Level α)),
          ((xs.map fun lv => (lv, [lv])).map fun p => evalItems db (S ++ [p.1]) p.2 items).map
            (fun row => (items.map Prod.snd).zip (row.map Prod.snd)) =
          (xs.map fun lv => (lv, [lv])).map fun p => evalItems db (S ++ [p.1]) p.2 items := by
        intro xs
        conv => rhs; rw [← List.map_id ((xs.map fun lv => (lv, [lv])).map _)]
        apply List.map_congr_left
        intro row hrow
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hrow
        exact zip_map_fst_snd_eq (evalItems_map_fst db (S ++ [p.1]) p.2 items)
      rw [hrelabel, hrelabel, hfroms, List.filter_append, List.map_append, List.map_append]
    · rfl
  · rfl

theorem setOpJoinDistribute_sound (db : Tables α) (q : Query) :
    evalQuery db (setOpJoinDistribute q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S s => setOpJoinDistributeSelect_sound db S s) [] q

end SetOpJoinDistributeSound

/-! ## Pass 2: `setop.to-filter` (`setOpToFilter`) -/

/-- Combine single-predicate `UNION ALL` branch filters `p1` and `p2` into a single
disjunctive `WHERE` predicate when `p1` and `p2` are provably disjoint. -/
def setOpToFilterSingleFilter (p1 p2 : Expr) : Option Expr :=
  match p2 with
  | .and q2 (.or (.not p1') (.isNull p1'')) =>
    if exprSynEq p1 p1' && exprSynEq p1 p1'' then
      if p1.isBoolValued then some (.or p1 q2)
      else some (.or p1 p2)
    else if rangeHasContradiction (flattenFilters [p1, p2]) then
      some (.or p1 p2)
    else none
  | _ =>
    if rangeHasContradiction (flattenFilters [p1, p2]) then
      some (.or p1 p2)
    else none

/-- Local `setop.to-filter` rewrite on a `Select.unionAll` of two single-table scans over the
same table and identical projections with provably disjoint `WHERE` predicates. -/
def setOpToFilterSelect : Select → Select
  -- Case 1: exact dual of `orExpand` where branch 2 has `[q2, .or (.not p1') (.isNull p1'')]`
  | q@(.unionAll names
      (.mk false items [.item (.table tbl1)] [p1] none [] 0 none)
      (.mk false items2 [.item (.table tbl2)] [q2, .or (.not p1') (.isNull p1'')] none [] 0 none)) =>
    if tbl1 == tbl2 && itemsSynEq items items2 && items.map Prod.snd == names &&
       exprSynEq p1 p1' && exprSynEq p1 p1'' then
      if p1.isBoolValued then
        .mk false items [.item (.table tbl1)] [.or p1 q2] none [] 0 none
      else
        .mk false items [.item (.table tbl1)] [.or p1 (.and q2 (.or (.not p1') (.isNull p1'')))] none [] 0 none
    else q
  -- Case 2: single-predicate branches, either `.and q2 (.or (.not p1') (.isNull p1''))` or range contradiction
  | q@(.unionAll names
      (.mk false items [.item (.table tbl1)] [p1] none [] 0 none)
      (.mk false items2 [.item (.table tbl2)] [p2] none [] 0 none)) =>
    if tbl1 == tbl2 && itemsSynEq items items2 && items.map Prod.snd == names then
      match setOpToFilterSingleFilter p1 p2 with
      | some pOut => .mk false items [.item (.table tbl1)] [pOut] none [] 0 none
      | none => q
    else q
  | q => q

/-- **`setOpToFilter`** (`setop.to-filter`): folds disjoint single-table `UNION ALL` branches
back into a single scan with disjunctive `WHERE`. -/
def setOpToFilter : Query → Query
  | .unionAll names a b => setOpToFilterSelect (.unionAll names (setOpToFilter a) (setOpToFilter b))
  | q => q

theorem setOpToFilterSelect_outputNames (q : Select) :
    (setOpToFilterSelect q).outputNames = q.outputNames := by
  unfold setOpToFilterSelect
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      split <;> simp [Select.outputNames, h.1.1.2]
    · rfl
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      cases setOpToFilterSingleFilter _ _ with
      | some _ => simp [Select.outputNames, h.2]
      | none => rfl
    · rfl
  · rfl

theorem setOpToFilter_outputNames : ∀ q : Query, (setOpToFilter q).outputNames = q.outputNames
  | .unionAll names a b => by
    rw [setOpToFilter, setOpToFilterSelect_outputNames]; rfl
  | .mk .. => rfl

section SetOpToFilterSound
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem isTrue_orCell_bool (a b : Option α) :
    isTrue (orCell a b) = (isTrue a || isTrue b) := by
  unfold isTrue orCell boolCell truthOf
  cases a.bind Scalar.truth with
  | none =>
    cases b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [or3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases b.bind Scalar.truth with
    | none => simp [or3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [or3, Scalar.truth_ofBool]

omit [DecidableEq α] in
private theorem isTrue_andCell_bool (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell boolCell truthOf
  cases a.bind Scalar.truth with
  | none =>
    cases b.bind Scalar.truth with
    | none => rfl
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]
  | some x =>
    cases x <;> cases b.bind Scalar.truth with
    | none => simp [and3, Scalar.truth_ofBool]
    | some y => cases y <;> simp [and3, Scalar.truth_ofBool]

private theorem isTrue_not_or_isNull_of_boolValued {db : Tables α} {S : Stack α} {p : Expr}
    (hb : p.isBoolValued = true) :
    isTrue (evalExpr db S [] (.or (.not p) (.isNull p))) = !isTrue (evalExpr db S [] p) := by
  simp only [evalExpr, isTrue_orCell_bool, isTrue_ofBool]
  rcases evalExpr_isBoolValued db S [] p hb with hnone | ⟨b, hsome⟩
  · rw [hnone]
    simp [isTrue, truthOf, notCell, boolCell, not3]
  · rw [hsome]
    cases b <;> simp [isTrue, truthOf, notCell, boolCell, not3, Scalar.truth_ofBool]

private theorem isTrue_not_or_isNull_false_of_isTrue {db : Tables α} {S : Stack α} {p : Expr}
    (ht : isTrue (evalExpr db S [] p) = true) :
    isTrue (evalExpr db S [] (.or (.not p) (.isNull p))) = false := by
  simp only [evalExpr, isTrue_orCell_bool, isTrue_ofBool]
  simp only [isTrue, truthOf] at ht
  cases hv : evalExpr db S [] p with
  | none => simp [hv] at ht
  | some x =>
    rw [hv] at ht
    simp only [Option.bind_some, beq_iff_eq] at ht
    simp [isTrue, truthOf, notCell, boolCell, ht, not3, Scalar.truth_ofBool]

private theorem perm_filter_or_partition_symm {β : Type} (P1 P2 : β → Bool) :
    ∀ xs : List β,
      List.Perm (xs.filter fun x => P1 x || P2 x)
        (xs.filter P1 ++ xs.filter fun x => P2 x && !P1 x)
  | [] => .nil
  | x :: xs => by
    have ih := perm_filter_or_partition_symm P1 P2 xs
    cases h1 : P1 x <;> cases h2 : P2 x <;> simp [List.filter_cons, h1, h2]
    · exact ih
    · exact (List.Perm.cons x ih).trans List.perm_middle.symm
    · exact ih
    · exact ih

private theorem perm_filter_disjoint {β : Type} (P1 P2 : β → Bool)
    (hdisj : ∀ x, P1 x = true → P2 x = false) :
    ∀ xs : List β,
      List.Perm (xs.filter fun x => P1 x || P2 x) (xs.filter P1 ++ xs.filter P2)
  | [] => .nil
  | x :: xs => by
    have ih := perm_filter_disjoint P1 P2 hdisj xs
    cases h1 : P1 x with
    | true =>
      have h2 := hdisj x h1
      simp only [List.filter_cons, h1, h2, Bool.true_or, ↓reduceIte, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons x ih
    | false =>
      cases h2 : P2 x <;> simp [List.filter_cons, h1, h2]
      · exact ih
      · exact (List.Perm.cons x ih).trans List.perm_middle.symm

private theorem evalSelect_union_table_perm (db : Tables α) (S : Stack α)
    (items : List (Expr × String)) (tbl : String) (fOut f1 f2 : List Expr)
    (hperm : ∀ xs : List (Level α),
      List.Perm
        (xs.filter fun lv => holdsAll db (S ++ [lv]) fOut)
        (xs.filter (fun lv => holdsAll db (S ++ [lv]) f1) ++
          xs.filter (fun lv => holdsAll db (S ++ [lv]) f2))) :
    List.Perm
      (evalSelect db S (.mk false items [.item (.table tbl)] fOut none [] 0 none))
      (evalSelect db S (.unionAll (items.map Prod.snd)
        (.mk false items [.item (.table tbl)] f1 none [] 0 none)
        (.mk false items [.item (.table tbl)] f2 none [] 0 none))) := by
  simp only [evalSelect, orderRows_nil, window, List.drop_zero, Bool.false_eq_true, ↓reduceIte]
  have hzip : ∀ rows : List (Level α),
      (rows.map fun lv =>
        (items.map Prod.snd).zip ((evalItems db (S ++ [lv]) [lv] items).map Prod.snd)) =
      rows.map fun lv => evalItems db (S ++ [lv]) [lv] items := by
    intro rows
    apply List.map_congr_left; intro lv _
    exact zip_map_fst_snd_eq (evalItems_map_fst db (S ++ [lv]) [lv] items)
  simp only [List.map_map, Function.comp_def]
  rw [hzip, hzip, ← List.map_append]
  exact List.Perm.map _ (hperm _)

private theorem rangeHasContradiction_disjoint (db : Tables α) (T : Stack α) (p1 p2 : Expr)
    (hcon : rangeHasContradiction (flattenFilters [p1, p2]) = true)
    (h1 : isTrue (evalExpr db T [] p1) = true) :
    isTrue (evalExpr db T [] p2) = false := by
  have hm := holdsAll_rangeMergeFilters db T [p1, p2]
  simp only [rangeMergeFilters, hcon, ↓reduceIte, holdsAll, evalExpr, Scalar.ofLit_bool,
    isTrue_ofBool, Bool.and_true, h1, Bool.true_and] at hm
  exact hm.symm

private theorem setOpToFilterSingleFilter_perm (db : Tables α) (S : Stack α)
    (p1 p2 pOut : Expr) (hs : setOpToFilterSingleFilter p1 p2 = some pOut)
    (xs : List (Level α)) :
    List.Perm
      (xs.filter fun lv => holdsAll db (S ++ [lv]) [pOut])
      (xs.filter (fun lv => holdsAll db (S ++ [lv]) [p1]) ++
        xs.filter (fun lv => holdsAll db (S ++ [lv]) [p2])) := by
  have hcon_case : ∀ (hcon : rangeHasContradiction (flattenFilters [p1, p2]) = true),
      pOut = .or p1 p2 →
      List.Perm
        (xs.filter fun lv => holdsAll db (S ++ [lv]) [pOut])
        (xs.filter (fun lv => holdsAll db (S ++ [lv]) [p1]) ++
          xs.filter (fun lv => holdsAll db (S ++ [lv]) [p2])) := by
    intro hcon hpOut
    subst hpOut
    have hfOut : (xs.filter fun lv => holdsAll db (S ++ [lv]) [.or p1 p2]) =
        xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] p1) || isTrue (evalExpr db (S ++ [lv]) [] p2) :=
      List.filter_congr fun lv _ => by simp [holdsAll, evalExpr, isTrue_orCell_bool]
    have hf1 : (xs.filter fun lv => holdsAll db (S ++ [lv]) [p1]) =
        xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] p1) :=
      List.filter_congr fun lv _ => by simp [holdsAll]
    have hf2 : (xs.filter fun lv => holdsAll db (S ++ [lv]) [p2]) =
        xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] p2) :=
      List.filter_congr fun lv _ => by simp [holdsAll]
    rw [hfOut, hf1, hf2]
    apply perm_filter_disjoint
    intro lv h1
    exact rangeHasContradiction_disjoint db (S ++ [lv]) p1 p2 hcon h1
  unfold setOpToFilterSingleFilter at hs
  split at hs
  · rename_i q2 p1' p1''
    split at hs
    · rename_i hp
      simp only [Bool.and_eq_true] at hp
      have he1 := exprSynEq_eq _ _ hp.1; subst he1
      have he2 := exprSynEq_eq _ _ hp.2; subst he2
      split at hs
      · rename_i hb1
        cases hs
        have hfOut : (xs.filter fun lv => holdsAll db (S ++ [lv]) [.or p1 q2]) =
            xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] p1) || isTrue (evalExpr db (S ++ [lv]) [] q2) :=
          List.filter_congr fun lv _ => by simp [holdsAll, evalExpr, isTrue_orCell_bool]
        have hf1 : (xs.filter fun lv => holdsAll db (S ++ [lv]) [p1]) =
            xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] p1) :=
          List.filter_congr fun lv _ => by simp [holdsAll]
        have hf2 : (xs.filter fun lv => holdsAll db (S ++ [lv]) [.and q2 (.or (.not p1) (.isNull p1))]) =
            xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] q2) && !isTrue (evalExpr db (S ++ [lv]) [] p1) :=
          List.filter_congr fun lv _ => by
            simp only [holdsAll, Bool.and_true]
            change isTrue (andCell (evalExpr db (S ++ [lv]) [] q2)
              (evalExpr db (S ++ [lv]) [] (.or (.not p1) (.isNull p1)))) = _
            rw [isTrue_andCell_bool, isTrue_not_or_isNull_of_boolValued hb1]
        rw [hfOut, hf1, hf2]
        exact perm_filter_or_partition_symm _ _ xs
      · cases hs
        have hfOut : (xs.filter fun lv => holdsAll db (S ++ [lv]) [.or p1 (.and q2 (.or (.not p1) (.isNull p1)))]) =
            xs.filter fun lv =>
              isTrue (evalExpr db (S ++ [lv]) [] p1) ||
              isTrue (evalExpr db (S ++ [lv]) [] (.and q2 (.or (.not p1) (.isNull p1)))) :=
          List.filter_congr fun lv _ => by simp [holdsAll, evalExpr, isTrue_orCell_bool]
        have hf1 : (xs.filter fun lv => holdsAll db (S ++ [lv]) [p1]) =
            xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] p1) :=
          List.filter_congr fun lv _ => by simp [holdsAll]
        have hf2 : (xs.filter fun lv => holdsAll db (S ++ [lv]) [.and q2 (.or (.not p1) (.isNull p1))]) =
            xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] (.and q2 (.or (.not p1) (.isNull p1)))) :=
          List.filter_congr fun lv _ => by simp [holdsAll]
        rw [hfOut, hf1, hf2]
        apply perm_filter_disjoint
        intro lv h1
        change isTrue (andCell (evalExpr db (S ++ [lv]) [] q2)
          (evalExpr db (S ++ [lv]) [] (.or (.not p1) (.isNull p1)))) = false
        rw [isTrue_andCell_bool, isTrue_not_or_isNull_false_of_isTrue h1, Bool.and_false]
    · split at hs
      · rename_i hcon
        cases hs
        exact hcon_case hcon rfl
      · cases hs
  · split at hs
    · rename_i hcon
      cases hs
      exact hcon_case hcon rfl
    · cases hs

theorem evalSelect_setOpToFilterSelect_perm (db : Tables α) (S : Stack α) (q : Select) :
    List.Perm (evalSelect db S (setOpToFilterSelect q)) (evalSelect db S q) := by
  unfold setOpToFilterSelect
  split
  · -- Case 1: `[q2, .or (.not p1') (.isNull p1'')]`
    rename_i names items tbl1 p1 items2 tbl2 q2 p1' p1''
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨⟨⟨rfl, hit⟩, hnm⟩, hp1'⟩, hp1''⟩ := hcond
      have hitems := itemsSynEq_eq _ _ hit; subst hitems
      have he1 := exprSynEq_eq _ _ hp1'; subst he1
      have he2 := exprSynEq_eq _ _ hp1''; subst he2
      subst hnm
      split
      · rename_i hb1
        apply evalSelect_union_table_perm
        intro xs
        have hfOut : (xs.filter fun lv => holdsAll db (S ++ [lv]) [.or p1 q2]) =
            xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] p1) || isTrue (evalExpr db (S ++ [lv]) [] q2) :=
          List.filter_congr fun lv _ => by simp [holdsAll, evalExpr, isTrue_orCell_bool]
        have hf1 : (xs.filter fun lv => holdsAll db (S ++ [lv]) [p1]) =
            xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] p1) :=
          List.filter_congr fun lv _ => by simp [holdsAll]
        have hf2 : (xs.filter fun lv => holdsAll db (S ++ [lv]) [q2, .or (.not p1) (.isNull p1)]) =
            xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] q2) && !isTrue (evalExpr db (S ++ [lv]) [] p1) :=
          List.filter_congr fun lv _ => by
            simp only [holdsAll, Bool.and_true, isTrue_not_or_isNull_of_boolValued hb1]
        rw [hfOut, hf1, hf2]
        exact perm_filter_or_partition_symm _ _ xs
      · apply evalSelect_union_table_perm
        intro xs
        have hfOut : (xs.filter fun lv => holdsAll db (S ++ [lv]) [.or p1 (.and q2 (.or (.not p1) (.isNull p1)))]) =
            xs.filter fun lv =>
              isTrue (evalExpr db (S ++ [lv]) [] p1) ||
              (isTrue (evalExpr db (S ++ [lv]) [] q2) && isTrue (evalExpr db (S ++ [lv]) [] (.or (.not p1) (.isNull p1)))) :=
          List.filter_congr fun lv _ => by simp [holdsAll, evalExpr, isTrue_orCell_bool, isTrue_andCell_bool]
        have hf1 : (xs.filter fun lv => holdsAll db (S ++ [lv]) [p1]) =
            xs.filter fun lv => isTrue (evalExpr db (S ++ [lv]) [] p1) :=
          List.filter_congr fun lv _ => by simp [holdsAll]
        have hf2 : (xs.filter fun lv => holdsAll db (S ++ [lv]) [q2, .or (.not p1) (.isNull p1)]) =
            xs.filter fun lv =>
              isTrue (evalExpr db (S ++ [lv]) [] q2) && isTrue (evalExpr db (S ++ [lv]) [] (.or (.not p1) (.isNull p1))) :=
          List.filter_congr fun lv _ => by simp [holdsAll]
        rw [hfOut, hf1, hf2]
        apply perm_filter_disjoint
        intro lv h1
        rw [isTrue_not_or_isNull_false_of_isTrue h1, Bool.and_false]
    · exact List.Perm.refl _
  · -- Case 2: `[p2]`
    rename_i names items tbl1 p1 items2 tbl2 p2
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨rfl, hit⟩, hnm⟩ := hcond
      have hitems := itemsSynEq_eq _ _ hit; subst hitems
      subst hnm
      cases hs : setOpToFilterSingleFilter p1 p2 with
      | none => exact List.Perm.refl _
      | some pOut =>
        apply evalSelect_union_table_perm
        exact setOpToFilterSingleFilter_perm db S p1 p2 pOut hs
    · exact List.Perm.refl _
  · exact List.Perm.refl _

theorem evalSelect_setOpToFilter_perm (db : Tables α) (S : Stack α) :
    ∀ q : Select, List.Perm (evalSelect db S (setOpToFilter q)) (evalSelect db S q)
  | .unionAll names a b => by
    simp only [setOpToFilter]
    refine (evalSelect_setOpToFilterSelect_perm db S _).trans ?_
    simp only [evalSelect]
    exact List.Perm.append
      (List.Perm.map _ (evalSelect_setOpToFilter_perm db S a))
      (List.Perm.map _ (evalSelect_setOpToFilter_perm db S b))
  | .mk .. => List.Perm.refl _

/-- Soundness of `setop.to-filter`: exact bag equality (`List.Perm`), unconditionally. -/
theorem setOpToFilter_perm (db : Tables α) (q : Query) :
    List.Perm (evalQuery db (setOpToFilter q)) (evalQuery db q) :=
  evalSelect_setOpToFilter_perm db [] q

/-- Under `EXISTS`, `setOpToFilter` preserves exact boolean semantics. -/
theorem setOpToFilter_exists_sound (db : Tables α) (q : Query) :
    evalExpr db [] [] (.exists (setOpToFilter q)) = evalExpr db [] [] (.exists q) := by
  simp only [evalExpr]
  have hp := setOpToFilter_perm db q
  have hlen := hp.length_eq
  cases h1 : evalQuery db (setOpToFilter q) <;> cases h2 : evalQuery db q <;>
    simp_all [evalQuery]

end SetOpToFilterSound

/-! ## Pass 3: `proj.expr-pushdown` (`projExprPushdown`) -/

/-- Column predicate for `projExprPushdown`: every column reference is either from an
enclosing level `< lvl` or is `(lvl, 0, c)` where `c` is defined in `innerItems`. -/
def projPushColOk (lvl : Nat) (innerItems : List (Expr × String)) : Nat → Nat → String → Bool :=
  fun l p c => l < lvl || (l == lvl && p == 0 && (lookupItemExpr innerItems c).isSome)

/-- Local `proj.expr-pushdown` rewrite: pushes pure outer projection expressions through a
plain derived table whose output names are duplicate-free, substituting `(lvl, 0, c)` with
its unique defining expression in `innerItems`. -/
def projExprPushdownSelect (lvl : Nat) : Select → Select
  | q@(.mk false outerItems
      [.item (.derived (.mk false innerItems iFroms iFilter none [] 0 none))]
      [] none ord off lim) =>
    if !iFroms.isEmpty && isNodup (innerItems.map Prod.snd) &&
       !(iFroms.any fun | .item (.unnest _) => true | _ => false) &&
       outerItems.all (fun it => exprPure it.1 && Expr.allCols none (projPushColOk lvl innerItems) (lvl + 1) it.1) then
      let outerItems' := itemsMapCols none (substDerivedCol lvl innerItems) (lvl + 1) outerItems
      .mk false outerItems' iFroms iFilter none ord off lim
    else q
  | q => q

/-- **`projExprPushdown`** (`proj.expr-pushdown`): bottom-up projection expression pushdown
through plain derived tables. -/
def projExprPushdown (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) projExprPushdownSelect 0

theorem projExprPushdownSelect_outputNames (lvl : Nat) (q : Select) :
    (projExprPushdownSelect lvl q).outputNames = q.outputNames := by
  unfold projExprPushdownSelect
  split
  · split
    · simp [Select.outputNames, itemsMapCols_names]
    · rfl
  · rfl

theorem projExprPushdown_outputNames (q : Query) :
    (projExprPushdown q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ projExprPushdownSelect_outputNames 0 q

section ProjExprPushdownSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem lookupCell_evalItems_eq (db : Tables α) (S : Stack α) (g : List (Level α))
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
    cases (name == c) with
    | false => exact ih
    | true => rfl

mutual
private theorem evalExpr_projPush_subst (db : Tables α) (S : Stack α) (lv : Level α)
    (innerItems : List (Expr × String)) (d : Nat) :
    ∀ e : Expr,
      exprPure e = true →
      Expr.allCols none (projPushColOk S.length innerItems) d e = true →
      evalExpr db (S ++ [lv]) [lv] (e.mapCols none (substDerivedCol S.length innerItems) d) =
        evalExpr db (S ++ [[lookupCell (evalItems db (S ++ [lv]) [lv] innerItems)]])
          [[lookupCell (evalItems db (S ++ [lv]) [lv] innerItems)]] e
  | .col l p c, _, hc => by
    simp only [Expr.allCols, projPushColOk, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hc
    simp only [Expr.mapCols, substDerivedCol]
    rcases hc with hlt | ⟨⟨rfl, rfl⟩, hsome⟩
    · have hne : (l == S.length) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt)
      simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, evalExpr, lookupCol,
        List.getElem?_append_left hlt]
    · simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, lookupCell_evalItems_eq]
      cases hlk : lookupItemExpr innerItems c with
      | none => rw [hlk] at hsome; cases hsome
      | some ie => rfl
  | .lit _, _, _ => rfl
  | .cmp _ a b, hp, hc | .arith _ a b, hp, hc | .and a b, hp, hc
  | .or a b, hp, hc | .strPred _ a b, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      evalExpr_projPush_subst db S lv innerItems d a hp.1 hc.1,
      evalExpr_projPush_subst db S lv innerItems d b hp.2 hc.2]
  | .not a, hp, hc | .isNull a, hp, hc | .isNotNull a, hp, hc
  | .size a, hp, hc | .abs a, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalExpr_projPush_subst db S lv innerItems d a hp hc]
  | .caseWhen arms o, hp, hc => by
    simp only [exprPure, Bool.and_eq_true] at hp
    simp only [Expr.allCols, Bool.and_eq_true] at hc
    simp only [Expr.mapCols, evalExpr,
      evalArms_projPush_subst db S lv innerItems d arms hp.1 hc.1,
      evalExpr_projPush_subst db S lv innerItems d o hp.2 hc.2]
  | .fn _ args, hp, hc | .array args, hp, hc => by
    simp only [Expr.mapCols, evalExpr, evalValues_projPush_subst db S lv innerItems d args hp hc]
  | .countStar, hp, _ | .agg _ _, hp, _ | .exists _, hp, _ | .sub _, hp, _ => by cases hp

private theorem evalValues_projPush_subst (db : Tables α) (S : Stack α) (lv : Level α)
    (innerItems : List (Expr × String)) (d : Nat) :
    ∀ es : List Expr,
      exprsPure es = true →
      exprsAllCols none (projPushColOk S.length innerItems) d es = true →
      evalValues db (S ++ [lv]) [lv] (exprsMapCols none (substDerivedCol S.length innerItems) d es) =
        evalValues db (S ++ [[lookupCell (evalItems db (S ++ [lv]) [lv] innerItems)]])
          [[lookupCell (evalItems db (S ++ [lv]) [lv] innerItems)]] es
  | [], _, _ => rfl
  | e :: es, hp, hc => by
    simp only [exprsPure, Bool.and_eq_true] at hp
    simp only [exprsAllCols, Bool.and_eq_true] at hc
    simp only [exprsMapCols, evalValues,
      evalExpr_projPush_subst db S lv innerItems d e hp.1 hc.1,
      evalValues_projPush_subst db S lv innerItems d es hp.2 hc.2]

private theorem evalArms_projPush_subst (db : Tables α) (S : Stack α) (lv : Level α)
    (innerItems : List (Expr × String)) (d : Nat) :
    ∀ arms : List (Expr × Expr),
      armsPure arms = true →
      armsAllCols none (projPushColOk S.length innerItems) d arms = true →
      evalArms db (S ++ [lv]) [lv] (armsMapCols none (substDerivedCol S.length innerItems) d arms) =
        evalArms db (S ++ [[lookupCell (evalItems db (S ++ [lv]) [lv] innerItems)]])
          [[lookupCell (evalItems db (S ++ [lv]) [lv] innerItems)]] arms
  | [], _, _ => rfl
  | (c, t) :: rest, hp, hc => by
    simp only [armsPure, Bool.and_eq_true] at hp
    simp only [armsAllCols, Bool.and_eq_true] at hc
    simp only [armsMapCols, evalArms,
      evalExpr_projPush_subst db S lv innerItems d c hp.1.1 hc.1.1,
      evalExpr_projPush_subst db S lv innerItems d t hp.1.2 hc.1.2,
      evalArms_projPush_subst db S lv innerItems d rest hp.2 hc.2]
end

private theorem evalItems_projPush_subst (db : Tables α) (S : Stack α) (lv : Level α)
    (innerItems : List (Expr × String)) (d : Nat) :
    ∀ items : List (Expr × String),
      items.all (fun it => exprPure it.1 && Expr.allCols none (projPushColOk S.length innerItems) d it.1) = true →
      evalItems db (S ++ [lv]) [lv] (itemsMapCols none (substDerivedCol S.length innerItems) d items) =
        evalItems db (S ++ [[lookupCell (evalItems db (S ++ [lv]) [lv] innerItems)]])
          [[lookupCell (evalItems db (S ++ [lv]) [lv] innerItems)]] items
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [itemsMapCols, evalItems,
      evalExpr_projPush_subst db S lv innerItems d e h.1.1 h.1.2,
      evalItems_projPush_subst db S lv innerItems d rest h.2]

theorem projExprPushdownSelect_sound (db : Tables α) (S : Stack α) (q : Select) :
    evalSelect db S (projExprPushdownSelect S.length q) = evalSelect db S q := by
  unfold projExprPushdownSelect
  split
  · rename_i outerItems innerItems iFroms iFilter ord off lim
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hall := hcond.2
      have hft : ∀ xs : List (Level α), xs.filter (fun _ => true) = xs := fun xs => by
        induction xs with
        | nil => rfl
        | cons _ _ ih => simp [List.filter_cons, ih]
      simp only [evalSelect, evalFroms, evalItem, holdsAll, orderRows_nil,
        Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.nil_append, hft, List.map_map, Function.comp_def]
      congr 1; congr 1
      simp only [window, List.drop_zero, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro lv _
      exact evalItems_projPush_subst db S lv innerItems (S.length + 1) outerItems hall
    · rfl
  · rfl

theorem projExprPushdown_sound (db : Tables α) (q : Query) :
    evalQuery db (projExprPushdown q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S s => projExprPushdownSelect_sound db S s) [] q

end ProjExprPushdownSound

end CypherLean.Sql
