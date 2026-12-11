import CypherLean.Mapping
import CypherLean.Sql.Traverse

/-!
# Schema-Aware `NOT NULL` Column Folding (`expr.not-null-fold`)

Uses `NOT NULL` column constraints declared in `Mapping.tables` (`col.nullable = false`)
to fold `col IS NULL → FALSE` and `col IS NOT NULL → TRUE` for columns belonging to
guaranteed inner base tables (never `LEFT JOIN` right-hand tables, which can be
NULL-extended).

Soundness (`notNullFold_sound`) is proved under `NotNullDb m db`:
for every declared table `tm ∈ m.tables`, every row `row ∈ db tm.name`, and every
column `col ∈ tm.columns` with `col.nullable = false`, `(row col.name).isSome = true`.
-/

namespace CypherLean

/-- Table-level `NOT NULL` column constraints declared in `m.tables`. -/
def NotNullDb {α : Type} (m : Mapping) (db : Tables α) : Prop :=
  ∀ tm ∈ m.tables, ∀ row ∈ db tm.name, ∀ col ∈ tm.columns,
    col.nullable = false → (row col.name).isSome = true

end CypherLean

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-- Check whether column `col` of table `tname` is declared `NOT NULL` in `m.tables`. -/
def isNotNullCol (m : Mapping) (tname col : String) : Bool :=
  m.tables.any fun tm =>
    tm.name == tname && tm.columns.any fun cm => cm.name == col && !cm.nullable

/-- Collect `(position, tableName)` pairs for guaranteed inner base tables in a `FROM` list.
`LEFT JOIN` items are skipped because they may be NULL-extended. -/
def innerTablePositions : List From → Nat → List (Nat × String)
  | [], _ => []
  | .item (.table tname) :: rest, pos => (pos, tname) :: innerTablePositions rest (pos + 1)
  | .item _ :: rest, pos => innerTablePositions rest (pos + 1)
  | .leftJoin items _ :: rest, pos => innerTablePositions rest (pos + items.length)

/-- Does `(pos, col)` refer to a `NOT NULL` column of an inner base table in `tbls`? -/
def isInnerNotNullCol (m : Mapping) (tbls : List (Nat × String)) (pos : Nat) (col : String) : Bool :=
  tbls.any fun (p, tname) => p == pos && isNotNullCol m tname col

mutual
/-- Rewrite `col IS NULL → FALSE` and `col IS NOT NULL → TRUE` for guaranteed `NOT NULL`
columns at level `lvl` (leaving subqueries to `transformBottomUp`). -/
def foldNotNullExpr (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) : Expr → Expr
  | .isNull (.col l p c) =>
    if l == lvl && isInnerNotNullCol m tbls p c then .lit (.bool false)
    else .isNull (.col l p c)
  | .isNotNull (.col l p c) =>
    if l == lvl && isInnerNotNullCol m tbls p c then .lit (.bool true)
    else .isNotNull (.col l p c)
  | .isNull a => .isNull (foldNotNullExpr m tbls lvl a)
  | .isNotNull a => .isNotNull (foldNotNullExpr m tbls lvl a)
  | .cmp op a b => .cmp op (foldNotNullExpr m tbls lvl a) (foldNotNullExpr m tbls lvl b)
  | .arith op a b => .arith op (foldNotNullExpr m tbls lvl a) (foldNotNullExpr m tbls lvl b)
  | .and a b => .and (foldNotNullExpr m tbls lvl a) (foldNotNullExpr m tbls lvl b)
  | .or a b => .or (foldNotNullExpr m tbls lvl a) (foldNotNullExpr m tbls lvl b)
  | .not a => .not (foldNotNullExpr m tbls lvl a)
  | .caseWhen arms d =>
    .caseWhen (foldNotNullArms m tbls lvl arms) (foldNotNullExpr m tbls lvl d)
  | .size a => .size (foldNotNullExpr m tbls lvl a)
  | .abs a => .abs (foldNotNullExpr m tbls lvl a)
  | .strPred op a b => .strPred op (foldNotNullExpr m tbls lvl a) (foldNotNullExpr m tbls lvl b)
  | .fn name xs => .fn name (foldNotNullExprs m tbls lvl xs)
  | .array xs => .array (foldNotNullExprs m tbls lvl xs)
  | .exists (.mk d items froms filter none ord off lim) =>
    .exists (.mk d items froms (foldNotNullExprs m tbls lvl filter) none ord off lim)
  | e@(.col _ _ _) | e@(.lit _) | e@.countStar | e@(.agg _ _) | e@(.exists _) | e@(.sub _) => e

def foldNotNullExprs (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) : List Expr → List Expr
  | [] => []
  | e :: es => foldNotNullExpr m tbls lvl e :: foldNotNullExprs m tbls lvl es

def foldNotNullArms (m : Mapping) (tbls : List (Nat × String)) (lvl : Nat) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (foldNotNullExpr m tbls lvl c, foldNotNullExpr m tbls lvl v) :: foldNotNullArms m tbls lvl rest
end

/-- Apply schema-aware `NOT NULL` column folding to one `Select`. -/
def notNullFoldSelect (m : Mapping) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let tbls := innerTablePositions froms 0
    if tbls.isEmpty then .mk d items froms filter grp ord off lim
    else
      let filter' := filter.map (foldNotNullExpr m tbls lvl)
      let items' := match grp with
        | none => items.map fun (e, n) => (foldNotNullExpr m tbls lvl e, n)
        | some _ => items
      .mk d items' froms filter' grp ord off lim
  | q@(.unionAll ..) => q

/-- **`notNullFold`**: bottom-up schema-aware `NOT NULL` column folding across a query. -/
def notNullFold (m : Mapping) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (notNullFoldSelect m) 0

theorem notNullFoldSelect_outputNames (m : Mapping) (lvl : Nat) :
    ∀ q : Select, (notNullFoldSelect m lvl q).outputNames = q.outputNames
  | .mk _ items froms _ grp _ _ _ => by
    simp only [notNullFoldSelect]
    split
    · rfl
    · cases grp with
      | none =>
        simp only [Select.outputNames, List.map_map]
        rfl
      | some _ => rfl
  | .unionAll .. => rfl

theorem notNullFold_outputNames (m : Mapping) (q : Query) :
    (notNullFold m q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (notNullFoldSelect_outputNames m) 0 q

/-! ## Soundness proofs -/

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

theorem evalFroms_innerTablePositions (db : Tables α) (S : Stack α) :
    ∀ (froms : List From) (pos : Nat) (known : List (Nat × String)) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = pos ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv[p]? = some r) →
      ∀ lv ∈ evalFroms db S froms acc,
        ∀ p t, (p, t) ∈ known ++ innerTablePositions froms pos → ∃ r ∈ db t, lv[p]? = some r
  | [], _, _, _, hacc, lv, hlv => by
    intro p t hmem
    simp only [evalFroms] at hlv
    simp only [innerTablePositions, List.append_nil] at hmem
    exact (hacc lv hlv).2 p t hmem
  | .item it :: rest, pos, known, acc, hacc, lv, hlv => by
    have hpreserve : ∀ lv' ∈ acc.flatMap (fun lv => (evalItem db S lv it).map (fun r => lv ++ [r])),
        lv'.length = pos + 1 ∧
        ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv'[p]? = some r := by
      intro lv' hlv'
      obtain ⟨lv0, hlv0, hmap⟩ := List.mem_flatMap.mp hlv'
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap
      have ⟨hlen, hk⟩ := hacc lv0 hlv0
      refine ⟨by simp [hlen], fun p t hpt => ?_⟩
      obtain ⟨r0, hr0, hget⟩ := hk p t hpt
      have hlt : p < lv0.length := by
        cases hlt' : Nat.decLt p lv0.length with
        | isTrue h => exact h
        | isFalse h =>
          rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
          cases hget
      exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
    cases it with
    | table tname =>
      simp only [evalFroms, evalItem, innerTablePositions] at hlv ⊢
      have hnext : ∀ lv' ∈ acc.flatMap (fun lv => (db tname).map (fun r => lv ++ [r])),
          lv'.length = pos + 1 ∧
          ∀ p t, (p, t) ∈ known ++ [(pos, tname)] → ∃ r ∈ db t, lv'[p]? = some r := by
        intro lv' hlv'
        obtain ⟨lv0, hlv0, hmap⟩ := List.mem_flatMap.mp hlv'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmap
        have ⟨hlen, hk⟩ := hacc lv0 hlv0
        refine ⟨by simp [hlen], fun p t hpt => ?_⟩
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hpt
        rcases hpt with hpt | ⟨rfl, rfl⟩
        · obtain ⟨r0, hr0, hget⟩ := hk p t hpt
          have hlt : p < lv0.length := by
            cases hlt' : Nat.decLt p lv0.length with
            | isTrue h => exact h
            | isFalse h =>
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
              cases hget
          exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
        · exact ⟨r, hr, by simp [hlen]⟩
      have hrec := evalFroms_innerTablePositions db S rest (pos + 1) (known ++ [(pos, tname)]) _ hnext lv hlv
      intro p t hmem
      apply hrec p t
      simpa [List.append_assoc] using hmem
    | _ =>
      simp only [evalFroms, innerTablePositions] at hlv ⊢
      exact evalFroms_innerTablePositions db S rest (pos + 1) known _ hpreserve lv hlv
  | .leftJoin items on :: rest, pos, known, acc, hacc, lv, hlv => by
    simp only [evalFroms, innerTablePositions] at hlv ⊢
    have hcross : ∀ (its : List Item) (n : Nat) (a : List (Level α)),
        (∀ e ∈ a, e.length = n ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, e[p]? = some r) →
        ∀ e ∈ crossItems db S its a,
          e.length = n + its.length ∧ ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, e[p]? = some r := by
      intro its
      induction its with
      | nil =>
        intro n a ha e he
        simpa [crossItems] using ha e he
      | cons it its' ih =>
        intro n a ha e he
        simp only [crossItems] at he
        have hstep := ih (n + 1) _ (fun e' he' => by
          obtain ⟨e0, he0, hmap⟩ := List.mem_flatMap.mp he'
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmap
          have ⟨hlen0, hk0⟩ := ha e0 he0
          refine ⟨by simp [hlen0], fun p t hpt => ?_⟩
          obtain ⟨r0, hr0, hget⟩ := hk0 p t hpt
          have hlt : p < e0.length := by
            cases hlt' : Nat.decLt p e0.length with
            | isTrue h => exact h
            | isFalse h =>
              rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
              cases hget
          exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩) e he
        exact ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep.1, hstep.2⟩
    have hnext : ∀ lv' ∈ acc.flatMap (fun lv =>
        let ms := (crossItems db S items [lv]).filter fun lv' =>
          isTrue (evalExpr db (S ++ [lv']) [] on)
        if ms.isEmpty then [lv ++ items.map fun _ => nullRow] else ms),
        lv'.length = pos + items.length ∧
        ∀ p t, (p, t) ∈ known → ∃ r ∈ db t, lv'[p]? = some r := by
      intro lv' hlv'
      obtain ⟨lv0, hlv0, hbranch⟩ := List.mem_flatMap.mp hlv'
      have ⟨hlen, hk⟩ := hacc lv0 hlv0
      dsimp only at hbranch
      split at hbranch
      · simp only [List.mem_singleton] at hbranch
        subst hbranch
        refine ⟨by simp [hlen], fun p t hpt => ?_⟩
        obtain ⟨r0, hr0, hget⟩ := hk p t hpt
        have hlt : p < lv0.length := by
          cases hlt' : Nat.decLt p lv0.length with
          | isTrue h => exact h
          | isFalse h =>
            rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget
            cases hget
        exact ⟨r0, hr0, by rw [List.getElem?_append_left hlt]; exact hget⟩
      · have hmem := (List.mem_filter.mp hbranch).1
        exact hcross items pos [lv0] (by intro e he; simp at he; subst he; exact ⟨hlen, hk⟩) lv' hmem
    exact evalFroms_innerTablePositions db S rest (pos + items.length) known _ hnext lv hlv

private theorem isInnerNotNullCol_evalCol {m : Mapping} {db : Tables α}
    (hnn : NotNullDb m db) (S : Stack α) {lv : Level α} (ext : Stack α)
    {tbls : List (Nat × String)}
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r)
    {p : Nat} {c : String}
    (hcol : isInnerNotNullCol m tbls p c = true) :
    (evalExpr db (S ++ lv :: ext) grp (.col S.length p c)).isSome = true := by
  simp only [isInnerNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcol
  obtain ⟨⟨p', tname⟩, hmem, rfl, hnotNull⟩ := hcol
  simp only [isNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hnotNull
  obtain ⟨tm, htm, rfl, cm, hcm, rfl, hnull⟩ := hnotNull
  obtain ⟨r, hr, hget⟩ := htbls p' tm.name hmem
  have hsome := hnn tm htm r hr cm hcm hnull
  simp only [evalExpr, lookupCol, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.bind_some, hget]
  exact hsome

mutual
private theorem evalExpr_foldNotNullExpr (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ e : Expr,
      evalExpr db (S ++ lv :: ext) grp (foldNotNullExpr m tbls S.length e) = evalExpr db (S ++ lv :: ext) grp e
  | .isNull (.col l p c) => by
    simp only [foldNotNullExpr]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hcol⟩ := hcond
      have hsome := isInnerNotNullCol_evalCol (grp := grp) hnn S ext htbls hcol
      simp only [evalExpr, Scalar.ofLit_bool]
      cases h : evalExpr db (S ++ lv :: ext) grp (.col S.length p c) with
      | none => rw [h] at hsome; cases hsome
      | some _ => simp [evalExpr] at h; rw [h]; rfl
    · rfl
  | .isNotNull (.col l p c) => by
    simp only [foldNotNullExpr]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨rfl, hcol⟩ := hcond
      have hsome := isInnerNotNullCol_evalCol (grp := grp) hnn S ext htbls hcol
      simp only [evalExpr, Scalar.ofLit_bool]
      cases h : evalExpr db (S ++ lv :: ext) grp (.col S.length p c) with
      | none => rw [h] at hsome; cases hsome
      | some _ => simp [evalExpr] at h; rw [h]; rfl
    · rfl
  | .isNull (.lit _) | .isNull (.cmp ..) | .isNull (.arith ..) | .isNull (.and ..) | .isNull (.or ..)
  | .isNull (.not _) | .isNull (.isNull _) | .isNull (.isNotNull _) | .isNull (.caseWhen ..)
  | .isNull (.size _) | .isNull (.abs _) | .isNull (.strPred ..) | .isNull (.fn ..)
  | .isNull .countStar | .isNull (.agg ..) | .isNull (.exists _) | .isNull (.sub _) | .isNull (.array _) => by
    simp only [foldNotNullExpr, evalExpr,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls,
      evalValues_foldNotNullExprs m db hnn S lv ext grp tbls htbls,
      evalArms_foldNotNullArms m db hnn S lv ext grp tbls htbls]
  | .isNotNull (.lit _) | .isNotNull (.cmp ..) | .isNotNull (.arith ..) | .isNotNull (.and ..) | .isNotNull (.or ..)
  | .isNotNull (.not _) | .isNotNull (.isNull _) | .isNotNull (.isNotNull _) | .isNotNull (.caseWhen ..)
  | .isNotNull (.size _) | .isNotNull (.abs _) | .isNotNull (.strPred ..) | .isNotNull (.fn ..)
  | .isNotNull .countStar | .isNotNull (.agg ..) | .isNotNull (.exists _) | .isNotNull (.sub _) | .isNotNull (.array _) => by
    simp only [foldNotNullExpr, evalExpr,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls,
      evalValues_foldNotNullExprs m db hnn S lv ext grp tbls htbls,
      evalArms_foldNotNullArms m db hnn S lv ext grp tbls htbls]
  | .cmp op a b => by
    simp only [foldNotNullExpr, evalExpr,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls a,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls b]
  | .arith op a b => by
    simp only [foldNotNullExpr, evalExpr,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls a,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls b]
  | .and a b => by
    simp only [foldNotNullExpr, evalExpr,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls a,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls b]
  | .or a b => by
    simp only [foldNotNullExpr, evalExpr,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls a,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls b]
  | .not a => by
    simp only [foldNotNullExpr, evalExpr,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls a]
  | .caseWhen arms d => by
    simp only [foldNotNullExpr, evalExpr,
      evalArms_foldNotNullArms m db hnn S lv ext grp tbls htbls arms,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls d]
  | .size a => by
    simp only [foldNotNullExpr, evalExpr,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls a]
  | .abs a => by
    simp only [foldNotNullExpr, evalExpr,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls a]
  | .strPred op a b => by
    simp only [foldNotNullExpr, evalExpr,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls a,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls b]
  | .fn name xs => by
    simp only [foldNotNullExpr, evalExpr,
      evalValues_foldNotNullExprs m db hnn S lv ext grp tbls htbls xs]
  | .array xs => by
    simp only [foldNotNullExpr, evalExpr,
      evalValues_foldNotNullExprs m db hnn S lv ext grp tbls htbls xs]
  | .exists (.mk d items froms filter none ord off lim) => by
    simp only [foldNotNullExpr, evalExpr]
    congr 2
    unfold evalSelect
    dsimp only
    have hfilt : (evalFroms db (S ++ lv :: ext) froms [[]]).filter
          (fun lv' => holdsAll db ((S ++ lv :: ext) ++ [lv']) (foldNotNullExprs m tbls S.length filter)) =
        (evalFroms db (S ++ lv :: ext) froms [[]]).filter
          (fun lv' => holdsAll db ((S ++ lv :: ext) ++ [lv']) filter) := by
      apply List.filter_congr
      intro lv' _
      have hstack : (S ++ lv :: ext) ++ [lv'] = S ++ lv :: (ext ++ [lv']) := by
        simp [List.append_assoc]
      rw [hstack]
      exact holdsAll_foldNotNullExprs m db hnn S lv (ext ++ [lv']) tbls htbls filter
    rw [hfilt]
  | .exists (.mk _ _ _ _ (some _) _ _ _) | .exists (.unionAll ..) => rfl
  | .col _ _ _ | .lit _ | .countStar | .agg _ _ | .sub _ => rfl

private theorem evalValues_foldNotNullExprs (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ xs : List Expr,
      evalValues db (S ++ lv :: ext) grp (foldNotNullExprs m tbls S.length xs) = evalValues db (S ++ lv :: ext) grp xs
  | [] => rfl
  | e :: es => by
    simp only [foldNotNullExprs, evalValues,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls e,
      evalValues_foldNotNullExprs m db hnn S lv ext grp tbls htbls es]

private theorem holdsAll_foldNotNullExprs (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ fs : List Expr,
      holdsAll db (S ++ lv :: ext) (foldNotNullExprs m tbls S.length fs) = holdsAll db (S ++ lv :: ext) fs
  | [] => rfl
  | f :: rest => by
    simp only [foldNotNullExprs, holdsAll,
      evalExpr_foldNotNullExpr m db hnn S lv ext [] tbls htbls f,
      holdsAll_foldNotNullExprs m db hnn S lv ext tbls htbls rest]

private theorem evalArms_foldNotNullArms (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (ext : Stack α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ arms : List (Expr × Expr),
      evalArms db (S ++ lv :: ext) grp (foldNotNullArms m tbls S.length arms) = evalArms db (S ++ lv :: ext) grp arms
  | [] => rfl
  | (c, v) :: rest => by
    simp only [foldNotNullArms, evalArms,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls c,
      evalExpr_foldNotNullExpr m db hnn S lv ext grp tbls htbls v,
      evalArms_foldNotNullArms m db hnn S lv ext grp tbls htbls rest]
end

private theorem holdsAll_map_foldNotNull (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ fs : List Expr,
      holdsAll db (S ++ [lv]) (fs.map (foldNotNullExpr m tbls S.length)) = holdsAll db (S ++ [lv]) fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll,
      evalExpr_foldNotNullExpr m db hnn S lv [] [] tbls htbls f,
      holdsAll_map_foldNotNull m db hnn S lv tbls htbls rest]

private theorem evalItems_map_foldNotNull (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (lv : Level α) (grp : List (Level α)) (tbls : List (Nat × String))
    (htbls : ∀ p t, (p, t) ∈ tbls → ∃ r ∈ db t, lv[p]? = some r) :
    ∀ items : List (Expr × String),
      evalItems db (S ++ [lv]) grp (items.map fun (e, n) => (foldNotNullExpr m tbls S.length e, n)) =
        evalItems db (S ++ [lv]) grp items
  | [] => rfl
  | (e, n) :: rest => by
    simp only [List.map_cons, evalItems,
      evalExpr_foldNotNullExpr m db hnn S lv [] grp tbls htbls e,
      evalItems_map_foldNotNull m db hnn S lv grp tbls htbls rest]

theorem notNullFoldSelect_sound (m : Mapping) (db : Tables α) (hnn : NotNullDb m db)
    (S : Stack α) (q : Select) :
    evalSelect db S (notNullFoldSelect m S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    simp only [notNullFoldSelect]
    split
    · rfl
    · have htbls : ∀ lv ∈ evalFroms db S froms [[]],
          ∀ p t, (p, t) ∈ innerTablePositions froms 0 → ∃ r ∈ db t, lv[p]? = some r := by
        intro lv hlv p t hmem
        exact evalFroms_innerTablePositions db S froms 0 [] [[]]
          (by intro lv0 h0; simp at h0; subst h0; exact ⟨rfl, fun _ _ h => by cases h⟩)
          lv hlv p t hmem
      have hfilt : (evalFroms db S froms [[]]).filter
            (fun lv => holdsAll db (S ++ [lv]) (filter.map (foldNotNullExpr m (innerTablePositions froms 0) S.length))) =
          (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
        apply List.filter_congr
        intro lv hlv
        exact holdsAll_map_foldNotNull m db hnn S lv (innerTablePositions froms 0) (htbls lv hlv) filter
      cases grp with
      | none =>
        unfold evalSelect
        dsimp only
        rw [hfilt]
        have hmap : (((evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter)).map
              fun lv => (lv, [lv])).map (fun p =>
                evalItems db (S ++ [p.1]) p.2 (items.map fun (e, n) => (foldNotNullExpr m (innerTablePositions froms 0) S.length e, n))) =
            (((evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter)).map
              fun lv => (lv, [lv])).map (fun p => evalItems db (S ++ [p.1]) p.2 items) := by
          simp only [List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro lv hlv
          have hmem := (List.mem_filter.mp hlv).1
          exact evalItems_map_foldNotNull m db hnn S lv [lv] (innerTablePositions froms 0) (htbls lv hmem) items
        rw [hmap]
      | some ks =>
        unfold evalSelect
        dsimp only
        rw [hfilt]

/-- **`notNullFold_sound`**: schema-aware `NOT NULL` column folding preserves `evalQuery db`
(exact rows, multiplicities, and order) on every database satisfying `NotNullDb m db`. -/
theorem notNullFold_sound (m : Mapping) (db : Tables α) (hnn : NotNullDb m db) (q : Query) :
    evalQuery db (notNullFold m q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (notNullFoldSelect_sound m db hnn) [] q

/-! ## Certified PostgreSQL 19 `NOT IN` → `NOT EXISTS` / Anti-Join Nullability Laws -/

/-- Exact SQL three-valued semantics of `x NOT IN (SELECT y FROM ...)` in a `WHERE` clause:
keeps the outer row iff the subquery is empty, OR `x` is non-null and every inner value `y`
is non-null and unequal to `x`. -/
def sqlNotInHolds {β : Type} [DecidableEq β] (x : Option β) (ys : List (Option β)) : Bool :=
  ys.all fun y =>
    match x, y with
    | some a, some b => a != b
    | _, _ => false

/-- Null-safe `NOT EXISTS (SELECT 1 FROM ... WHERE x = y OR x IS NULL OR y IS NULL)` predicate. -/
def nullSafeNotExistsHolds {β : Type} [DecidableEq β] (x : Option β) (ys : List (Option β)) : Bool :=
  !(ys.any fun y =>
    match x, y with
    | some a, some b => a == b
    | _, _ => true)

/-- Plain `NOT EXISTS (SELECT 1 FROM ... WHERE x = y)` predicate (anti-join). -/
def plainNotExistsHolds {β : Type} [DecidableEq β] (x : Option β) (ys : List (Option β)) : Bool :=
  !(ys.any fun y =>
    match x, y with
    | some a, some b => a == b
    | _, _ => false)

/-- **Unconditional `NOT IN` → Null-Safe `NOT EXISTS` Equivalence**:
for every database (nullable or not), `x NOT IN (SELECT y ...)` in `WHERE` is exact to
`NOT EXISTS (SELECT 1 ... WHERE x = y OR x IS NULL OR y IS NULL)`. -/
theorem sqlNotInHolds_eq_nullSafeNotExists {β : Type} [DecidableEq β]
    (x : Option β) (ys : List (Option β)) :
    sqlNotInHolds x ys = nullSafeNotExistsHolds x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [sqlNotInHolds, nullSafeNotExistsHolds, List.all_cons, List.any_cons, Bool.not_or] at ih ⊢
    rw [ih]
    cases x <;> cases y <;> simp [bne]

/-- **PostgreSQL 19 `NOT IN` → Plain `NOT EXISTS` / Anti-Join under `NOT NULL`**:
whenever both the outer value `x` and every inner value `y ∈ ys` are proven non-null
(e.g., via `NotNullDb` schema constraints), `NOT IN` is exact to plain `NOT EXISTS`
(enabling `Hash Anti Join` on PostgreSQL 15–18 as well as 19). -/
theorem sqlNotInHolds_eq_plainNotExists_of_notNull {β : Type} [DecidableEq β]
    (x : Option β) (ys : List (Option β))
    (hx : x.isSome = true) (hys : ∀ y ∈ ys, y.isSome = true) :
    sqlNotInHolds x ys = plainNotExistsHolds x ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy : y.isSome = true := hys y (List.mem_cons_self ..)
    have hys' : ∀ z ∈ ys, z.isSome = true := fun z hz => hys z (List.mem_cons_of_mem _ hz)
    simp only [sqlNotInHolds, plainNotExistsHolds, List.all_cons, List.any_cons, Bool.not_or] at ih ⊢
    rw [ih hys']
    cases x with
    | none => cases hx
    | some a =>
      cases y with
      | none => cases hy
      | some b => simp [bne]

end Soundness
end CypherLean.Sql
