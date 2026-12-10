import CypherLean.Optimize.NotNullFold
import CypherLean.Optimize.ExprSimplify

/-!
# Schema-Aware `CHECK` Constraint Folding (`expr.check-constraint-fold`)

Uses declarative `CHECK` constraints harvested from SQL `CREATE TABLE` DDL
(`Mapping.Table.checkConstraints`) together with `NOT NULL` column constraints
(`NotNullDb`) to fold `WHERE` predicates on guaranteed inner base tables:

- **Tautology elimination**: when a `NOT NULL` column `c` satisfies a `CHECK`
  constraint that subsumes a `WHERE` conjunct `f` (e.g., `CHECK (amount >= 0)`
  subsumes `amount >= 0` or `CHECK (status <> 'deleted')` subsumes
  `status <> 'deleted'`), folds `f` to `TRUE` (which `constFold` drops).
- **Contradiction elimination**: when a `NOT NULL` column `c` satisfies a `CHECK`
  constraint that contradicts a `WHERE` conjunct `f` (e.g., `CHECK (amount >= 0)`
  contradicts `amount < 0`, or `CHECK (status = 'active')` contradicts
  `status = 'archived'`), folds `f` to `FALSE` (which `emptyPrune` collapses).

Main theorems (zero `sorry`):
- `checkConstraintFold_sound`: exact preservation of `evalQuery db` (rows,
  multiplicities, and order) on every database satisfying `NotNullDb m db` and
  `CheckDb m db`.
- `checkConstraintFold_outputNames`: output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

def checkOpToCmpOp : CheckOp → CmpOp
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge

/-- Lower a single-column `CheckConstraint` to a `Sql.Expr` at `(lvl, pos)`. -/
def checkToSqlExpr (lvl pos : Nat) : CheckConstraint → Expr
  | .intCmp c op v => .cmp (checkOpToCmpOp op) (.col lvl pos c) (.lit (.int v))
  | .strNeq c v => .cmp .ne (.col lvl pos c) (.lit (.string v))
  | .strIn _ [] => .lit (.bool false)
  | .strIn c (v :: vs) =>
    vs.foldl (fun acc w => .or acc (.cmp .eq (.col lvl pos c) (.lit (.string w))))
      (.cmp .eq (.col lvl pos c) (.lit (.string v)))

/-- Database-level `CHECK` constraint invariant: for every table `tm ∈ m.tables`,
every row `r ∈ db tm.name`, and every `c ∈ tm.checkConstraints`, whenever the
constrained column is non-NULL (SQL `CHECK` allows `NULL`), the check predicate
holds on `r`. -/
def CheckDb {α : Type} [Scalar α] [DecidableEq α] (m : Mapping) (db : Tables α) : Prop :=
  ∀ tm ∈ m.tables, ∀ r ∈ db tm.name, ∀ c ∈ tm.checkConstraints,
    (r c.col).isSome = true →
    isTrue (evalExpr db [[r]] [] (checkToSqlExpr 0 0 c)) = true

/-- Collect active `(pos, constraint)` pairs for `NOT NULL` columns of guaranteed
inner base tables in `tbls`. -/
def activeInnerChecks (m : Mapping) (tbls : List (Nat × String)) : List (Nat × CheckConstraint) :=
  tbls.flatMap fun (pos, tname) =>
    match m.tables.find? (·.name == tname) with
    | none => []
    | some tm =>
      tm.checkConstraints.filterMap fun c =>
        if isNotNullCol m tname c.col then some (pos, c) else none

/-- Fold a single `WHERE` conjunct `f` using active `CHECK` constraints at level `lvl`. -/
def foldCheckFilter (checks : List (Nat × CheckConstraint)) (lvl : Nat) (f : Expr) : Expr :=
  if checks.any (fun (pos, c) => subsumes (checkToSqlExpr lvl pos c) f) then
    .lit (.bool true)
  else if checks.any (fun (pos, c) => contradicts (checkToSqlExpr lvl pos c) f) then
    .lit (.bool false)
  else
    f

/-- Apply `CHECK` constraint folding to one `Select` node at nesting depth `lvl`. -/
def checkConstraintFoldSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let tbls := innerTablePositions froms 0
    let checks := activeInnerChecks m tbls
    if checks.isEmpty then .mk d items froms filter grp ord off lim
    else .mk d items froms (filter.map (foldCheckFilter checks lvl)) grp ord off lim
  | q@(.unionAll _ _ _) => q

/-- Schema-aware `CHECK` constraint folding across an entire `Query`. -/
def checkConstraintFold (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (checkConstraintFoldSelect m) 0

theorem checkConstraintFoldSelect_outputNames (m : Mapping) (lvl : Nat) (q : Select) :
    (checkConstraintFoldSelect m lvl q).outputNames = q.outputNames := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [checkConstraintFoldSelect]
    split <;> rfl

theorem checkConstraintFold_outputNames (m : Mapping) (q : Query) :
    (checkConstraintFold m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (checkConstraintFoldSelect_outputNames m) 0 q

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem lookupCol_shift (S : Stack α) (lv : Level α)
    (pos : Nat) (r : Row α) (hpos : lv[pos]? = some r) (col : String) :
    lookupCol (S ++ [lv]) S.length pos col = lookupCol [[r]] 0 0 col := by
  simp [lookupCol, hpos]

private theorem evalStrInFold_shift (db : Tables α) (S : Stack α) (lv : Level α)
    (pos : Nat) (r : Row α) (hpos : lv[pos]? = some r) (col : String) :
    ∀ (vs : List String) (acc₁ acc₂ : Expr),
      evalExpr db (S ++ [lv]) [] acc₁ = evalExpr db [[r]] [] acc₂ →
      evalExpr db (S ++ [lv]) []
        (vs.foldl (fun acc w => .or acc (.cmp .eq (.col S.length pos col) (.lit (.string w)))) acc₁) =
      evalExpr db [[r]] []
        (vs.foldl (fun acc w => .or acc (.cmp .eq (.col 0 0 col) (.lit (.string w)))) acc₂)
  | [], _, _, h => h
  | w :: ws, acc₁, acc₂, h => by
    simp only [List.foldl_cons]
    apply evalStrInFold_shift db S lv pos r hpos col ws
    simp only [evalExpr, h, lookupCol_shift S lv pos r hpos col]

private theorem evalCheckToSqlExpr_shift (db : Tables α) (S : Stack α) (lv : Level α)
    (pos : Nat) (r : Row α) (hpos : lv[pos]? = some r) (c : CheckConstraint) :
    evalExpr db (S ++ [lv]) [] (checkToSqlExpr S.length pos c) =
      evalExpr db [[r]] [] (checkToSqlExpr 0 0 c) := by
  cases c with
  | intCmp col op v =>
    simp [checkToSqlExpr, evalExpr, lookupCol_shift S lv pos r hpos col]
  | strNeq col v =>
    simp [checkToSqlExpr, evalExpr, lookupCol_shift S lv pos r hpos col]
  | strIn col vals =>
    cases vals with
    | nil => rfl
    | cons v vs =>
      simp only [checkToSqlExpr]
      apply evalStrInFold_shift db S lv pos r hpos col vs
      simp [evalExpr, lookupCol_shift S lv pos r hpos col]

private theorem activeInnerChecks_sound (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    {pos : Nat} {c : CheckConstraint}
    (hmem : (pos, c) ∈ activeInnerChecks m tbls) :
    isTrue (evalExpr db (S ++ [lv]) [] (checkToSqlExpr S.length pos c)) = true := by
  simp only [activeInnerChecks, List.mem_flatMap] at hmem
  obtain ⟨⟨p, tname⟩, hpt, hinner⟩ := hmem
  cases hfind : m.tables.find? (·.name == tname) with
  | none => rw [hfind] at hinner; cases hinner
  | some tm =>
    rw [hfind] at hinner
    have htm_mem : tm ∈ m.tables := List.mem_of_find?_eq_some hfind
    have htm_beq : (tm.name == tname) = true := List.find?_some (p := fun (x : Table) => x.name == tname) hfind
    have htm_name : tm.name = tname := beq_iff_eq.mp htm_beq
    simp only [List.mem_filterMap] at hinner
    obtain ⟨c', hc'_mem, hc'_eq⟩ := hinner
    split at hc'_eq
    · rename_i hnnCol
      injection hc'_eq with hpair
      have hpos_eq : p = pos := congrArg Prod.fst hpair
      have hc_eq : c' = c := congrArg Prod.snd hpair
      subst hpos_eq; subst hc_eq
      obtain ⟨r, hr_db, hr_pos⟩ := htbls p tname hpt
      rw [← htm_name] at hr_db
      -- Show `(r c.col).isSome = true` from `hnn` and `hnnCol`
      simp only [isNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnnCol
      obtain ⟨tm2, htm2_mem, htm2_name, colSpec, hcol_mem, hcol_name, hcol_nn⟩ := hnnCol
      rw [← htm2_name] at htm_name
      have hr_db2 : r ∈ db tm2.name := by rw [← htm_name]; exact hr_db
      have hsome : (r c'.col).isSome = true := by
        rw [← hcol_name]
        exact hnn tm2 htm2_mem r hr_db2 colSpec hcol_mem hcol_nn
      rw [evalCheckToSqlExpr_shift db S lv p r hr_pos c']
      exact hchk tm htm_mem r hr_db c' hc'_mem hsome
    · cases hc'_eq

private theorem isTrue_foldCheckFilter (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    (f : Expr) :
    isTrue (evalExpr db (S ++ [lv]) [] (foldCheckFilter (activeInnerChecks m tbls) S.length f)) =
      isTrue (evalExpr db (S ++ [lv]) [] f) := by
  simp only [foldCheckFilter]
  split
  · rename_i hsub
    simp only [List.any_eq_true] at hsub
    obtain ⟨⟨pos, c⟩, hmem, hsub_ok⟩ := hsub
    have hc_true := activeInnerChecks_sound m db hnn hchk S lv tbls htbls hmem
    have hf_true := subsumes_sound db (S ++ [lv]) hsub_ok hc_true
    rw [hf_true]
    simp [evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
  · split
    · rename_i hcon
      simp only [List.any_eq_true] at hcon
      obtain ⟨⟨pos, c⟩, hmem, hcon_ok⟩ := hcon
      have hc_true := activeInnerChecks_sound m db hnn hchk S lv tbls htbls hmem
      have hf_false : isTrue (evalExpr db (S ++ [lv]) [] f) = false := by
        cases h : isTrue (evalExpr db (S ++ [lv]) [] f) with
        | false => rfl
        | true => exact absurd (contradicts_sound db (S ++ [lv]) hcon_ok hc_true h) False.elim
      rw [hf_false]
      simp [evalExpr, isTrue, truthOf, Scalar.ofLit_bool, Scalar.truth_ofBool]
    · rfl

private theorem holdsAll_map_foldCheck (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ fs : List Expr,
      holdsAll db (S ++ [lv]) (fs.map (foldCheckFilter (activeInnerChecks m tbls) S.length)) =
        holdsAll db (S ++ [lv]) fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll,
      isTrue_foldCheckFilter m db hnn hchk S lv tbls htbls f,
      holdsAll_map_foldCheck m db hnn hchk S lv tbls htbls rest]

theorem checkConstraintFoldSelect_sound (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (checkConstraintFoldSelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [checkConstraintFoldSelect]
    split
    · rfl
    · have htbls : ∀ lv ∈ evalFroms db S froms [[]],
          ∀ p t, (p, t) ∈ innerTablePositions froms 0 → ∃ r ∈ db t, lv[p]? = some r := by
        intro lv hlv p t hmem
        exact evalFroms_innerTablePositions db S froms 0 [] [[]]
          (by intro lv0 h0; simp at h0; subst h0; exact ⟨rfl, fun _ _ h => by cases h⟩)
          lv hlv p t hmem
      have hfilt : (evalFroms db S froms [[]]).filter
            (fun lv => holdsAll db (S ++ [lv]) (filter.map (foldCheckFilter (activeInnerChecks m (innerTablePositions froms 0)) S.length))) =
          (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
        apply List.filter_congr
        intro lv hlv
        exact holdsAll_map_foldCheck m db hnn hchk S lv (innerTablePositions froms 0) (htbls lv hlv) filter
      cases grp with
      | none =>
        unfold evalSelect
        dsimp only
        rw [hfilt]
      | some ks =>
        unfold evalSelect
        dsimp only
        rw [hfilt]

/-- **`checkConstraintFold_sound`**: schema-aware `CHECK` constraint folding preserves
`evalQuery db` (exact rows, multiplicities, and order) on every database satisfying
`NotNullDb m db` and `CheckDb m db`. -/
theorem checkConstraintFold_sound (m : Mapping) (db : Tables α)
    (hnn : NotNullDb m db) (hchk : CheckDb m db) (q : Query) :
    evalQuery db (checkConstraintFold m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (checkConstraintFoldSelect_sound m db hnn hchk) [] q

end Soundness
end CypherLean.Sql
