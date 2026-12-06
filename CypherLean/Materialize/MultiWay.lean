import CypherLean.Materialize.FlinkIR
import CypherLean.Materialize.RenderFlink
import CypherLean.Sql.Traverse

/-!
# Multi-Way Streaming Joins, Normal SQL Re-Expression, and Feldera/DBSP Delta Decomposition

Models N-way streaming inner joins (`MultiWayJoin`) with per-branch pushdown filters,
together with:

1. **Normal SQL Re-Expression (`multiWayToSql`, `renderMultiWaySql`)**:
   Re-expresses any `MultiWayJoin` as a flat relational `Sql.Select` over its N base
   tables with shifted branch filters and join predicates, renderable to standard
   PostgreSQL/SQL via `Sql.renderPortable .postgres`.
2. **Feldera / DBSP Delta-Query SQL Decomposition (`multiWayDeltaJoin`,
   `multiWayDeltaQuery`, `multiWayDeltaQueries`, `renderFelderaDeltaSql`,
   `renderFelderaViews`)**:
   Decomposes an N-way join `R_0 ⋈ R_1 ⋈ ... ⋈ R_{n-1}` into its N first-order
   multilinear incremental delta queries `Δ_i = R_0 ⋈ ... ⋈ ΔR_i ⋈ ... ⋈ R_{n-1}`.
3. **Quiescent Multi-Way Semantics & Formal Proofs (zero `sorry`)**:
   - `evalMultiWay_eq_multiWayToSql`: exact equivalence between `evalMultiWay` and
     `Sql.evalQuery db (multiWayToSql mw)` whenever branch filters are scoped to `(0, 0)`.
   - `multiWayToSql_outputNames`: output column names match `mw.outItems.map Prod.snd`.
   - `multiWayDeltaQuery_zero_delta`: empty delta for branch `i` yields empty output `[]`.
   - `multiWayDeltaQuery_additive`: multilinear additivity (batch append `r₁ ++ r₂` on
     branch `i`'s delta table is bag-equivalent to appending the two delta evaluations).
4. **Extractor (`extractMultiWayJoin`)**:
   Recognizes flat N-way (`N ≥ 3`) inner-join `Sql.Select` queries and partitions
   single-table predicates into per-branch `MultiWayBranch.filter`.
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-! ## Data Structures -/

/-- One input stream or table in an N-way streaming join, optionally pre-filtered by
single-branch predicates referencing `(lvl := 0, pos := 0, col)`. -/
structure MultiWayBranch where
  alias : String
  table : String
  filter : List Sql.Expr := []
  isStream : Bool := true

/-- An N-way streaming inner join over `branches`.
`joinPreds` and `outItems` reference branch `i` via `Sql.Expr.col 0 i col`. -/
structure MultiWayJoin where
  branches : List MultiWayBranch
  joinPreds : List Sql.Expr
  outItems : List (Sql.Expr × String)
  distinct : Bool := false
  hints : List String := []

/-! ## Normal SQL Re-Expression -/

/-- Shift a single-branch expression referencing `(0, 0, c)` to FROM position `pos` (`(0, pos, c)`). -/
def shiftExprToPos (pos : Nat) (e : Sql.Expr) : Sql.Expr :=
  e.mapCols none (fun l p c => if l == 0 && p == 0 then .col 0 pos c else .col l p c) 0

/-- Collect all shifted per-branch filter predicates starting from FROM position `pos`. -/
def multiWayBranchFiltersFrom : Nat → List MultiWayBranch → List Sql.Expr
  | _, [] => []
  | pos, b :: rest => b.filter.map (shiftExprToPos pos) ++ multiWayBranchFiltersFrom (pos + 1) rest

/-- Re-express any `MultiWayJoin` as a flat standard relational `Sql.Select`:
`SELECT [DISTINCT] <outItems> FROM t_0, t_1, ..., t_{n-1} WHERE <shifted branch filters> AND <joinPreds>`. -/
def multiWayToSql (mw : MultiWayJoin) : Sql.Select :=
  .mk mw.distinct mw.outItems
    (mw.branches.map fun b => .item (.table b.table))
    (multiWayBranchFiltersFrom 0 mw.branches ++ mw.joinPreds)
    none [] 0 none

/-- Render a `MultiWayJoin` to standard PostgreSQL/SQL via `Sql.renderPortable .postgres`,
prepending any `/*+ ... */` hints if `mw.hints` is non-empty. -/
def renderMultiWaySql (m : Mapping) (mw : MultiWayJoin) : Except String String := do
  let sql ← Sql.renderPortable .postgres m (multiWayToSql mw)
  if mw.hints.isEmpty then
    pure sql
  else
    pure s!"/*+ {String.intercalate ", " mw.hints} */\n{sql}"

/-! ## Feldera / DBSP Delta-Query SQL Decomposition -/

/-- Replace branch `branchIdx`'s table `t` with `deltaPrefix ++ t`, representing the
first-order multilinear DBSP/Feldera delta `Δ_i = R_0 ⋈ ... ⋈ ΔR_i ⋈ ... ⋈ R_{n-1}`. -/
def multiWayDeltaJoin (mw : MultiWayJoin) (branchIdx : Nat) (deltaPrefix : String := "__delta_") :
    MultiWayJoin :=
  { mw with
    branches := mw.branches.mapIdx fun i b =>
      if i == branchIdx then { b with table := deltaPrefix ++ b.table } else b }

/-- Standard relational `Sql.Select` for the `branchIdx`-th DBSP/Feldera delta query. -/
def multiWayDeltaQuery (mw : MultiWayJoin) (branchIdx : Nat) (deltaPrefix : String := "__delta_") :
    Sql.Select :=
  multiWayToSql (multiWayDeltaJoin mw branchIdx deltaPrefix)

/-- All N per-branch delta queries `(branchAlias, deltaSelect)` for `mw`. -/
def multiWayDeltaQueries (mw : MultiWayJoin) (deltaPrefix : String := "__delta_") :
    List (String × Sql.Select) :=
  mw.branches.mapIdx fun i b => (b.alias, multiWayDeltaQuery mw i deltaPrefix)

/-- Extend `m` with a schema entry for `deltaPrefix ++ tableName` cloned from `tableName`. -/
private def withDeltaTable (m : Mapping) (tableName : String) (deltaPrefix : String) : Mapping :=
  match findTable m tableName with
  | some tbl =>
    let deltaTbl : Table := { tbl with name := deltaPrefix ++ tbl.name }
    { m with tables := deltaTbl :: m.tables }
  | none => m

/-- Render the `branchIdx`-th Feldera/DBSP delta query as standard SQL. -/
def renderFelderaDeltaSql (m : Mapping) (mw : MultiWayJoin) (branchIdx : Nat)
    (deltaPrefix : String := "__delta_") : Except String String := do
  let some b := mw.branches[branchIdx]?
    | throw s!"multi-way join branch index {branchIdx} out of bounds (branches={mw.branches.length})"
  let mDelta := withDeltaTable m b.table deltaPrefix
  Sql.renderPortable .postgres mDelta (multiWayDeltaQuery mw branchIdx deltaPrefix)

private def pgIdentMW (s : String) : String :=
  "\"" ++ (s.replace "\"" "\"\"") ++ "\""

/-- Render both the full declarative `CREATE VIEW <viewName> AS <standard SQL>` and all N
per-branch DBSP/Feldera delta queries as standard SQL. -/
def renderFelderaViews (m : Mapping) (viewName : String) (mw : MultiWayJoin)
    (deltaPrefix : String := "__delta_") : Except String String := do
  let fullSql ← renderMultiWaySql m mw
  let fullView := s!"CREATE VIEW {pgIdentMW viewName} AS\n{fullSql};"
  let deltaViews ← (mw.branches.zipIdx).mapM fun (b, i) => do
    let dSql ← renderFelderaDeltaSql m mw i deltaPrefix
    let dViewName := s!"{viewName}_delta_{b.alias}"
    pure s!"-- Delta view for {b.alias} ({b.table})\nCREATE VIEW {pgIdentMW dViewName} AS\n{dSql};"
  pure (String.intercalate "\n\n" (fullView :: deltaViews))

/-! ### Full DBSP Bilinear / Multilinear Delta Expansion -/

/-- Apply bitmask `mask` to `branches`: bit `i = 1` selects the delta table
`deltaPrefix ++ b.table`, while bit `i = 0` keeps the base table `b.table`. -/
def maskBranches (bs : List MultiWayBranch) (mask : Nat) (deltaPrefix : String := "__delta_") :
    List MultiWayBranch :=
  bs.mapIdx fun i b =>
    if mask.testBit i then { b with table := deltaPrefix ++ b.table } else b

/-- Multilinear DBSP delta term selected by bitmask `mask`: bit `i = 1` selects `ΔR_i`
(`deltaPrefix ++ b.table`) and bit `i = 0` selects `R_i` (`b.table`).
Mask `0` reproduces `mw` unchanged; masks `1 .. 2^n - 1` give all `2^n - 1` delta terms. -/
def multiWayDeltaMaskJoin (mw : MultiWayJoin) (mask : Nat) (deltaPrefix : String := "__delta_") :
    MultiWayJoin :=
  { mw with branches := maskBranches mw.branches mask deltaPrefix }

/-- All `2^n - 1` non-empty multilinear DBSP delta terms for `mask ∈ 1 .. (1 <<< n) - 1`,
where `n = mw.branches.length`. For `n = 2`, this produces the classic bilinear expansion
`Δ(A ⋈ B) = (ΔA ⋈ B) + (A ⋈ ΔB) + (ΔA ⋈ ΔB)`. -/
def multiWayFullDeltaTerms (mw : MultiWayJoin) (deltaPrefix : String := "__delta_") :
    List MultiWayJoin :=
  (List.range ((1 <<< mw.branches.length) - 1)).map fun k =>
    multiWayDeltaMaskJoin mw (k + 1) deltaPrefix

/-- Extend `m` with delta table schemas for every branch in `branches`. -/
private def withAllDeltaTables (m : Mapping) (branches : List MultiWayBranch)
    (deltaPrefix : String) : Mapping :=
  branches.foldl (fun acc b => withDeltaTable acc b.table deltaPrefix) m

/-- Render the full declarative `CREATE VIEW <viewName>` plus all `2^n - 1` multilinear
DBSP delta SQL queries combined via `UNION ALL` as a standard SQL delta view. -/
def renderFelderaFullDeltaViews (m : Mapping) (viewName : String) (mw : MultiWayJoin)
    (deltaPrefix : String := "__delta_") : Except String String := do
  let fullSql ← renderMultiWaySql m mw
  let fullView := s!"CREATE VIEW {pgIdentMW viewName} AS\n{fullSql};"
  let mDelta := withAllDeltaTables m mw.branches deltaPrefix
  let terms := multiWayFullDeltaTerms mw deltaPrefix
  let deltaSqls ← terms.mapM fun term =>
    Sql.renderPortable .postgres mDelta (multiWayToSql term)
  if deltaSqls.isEmpty then
    pure fullView
  else
    let deltaViewName := s!"{viewName}_delta"
    let unionSql := String.intercalate "\nUNION ALL\n" deltaSqls
    let deltaView :=
      s!"-- Full multilinear DBSP delta view ({deltaSqls.length} terms)\n" ++
      s!"CREATE VIEW {pgIdentMW deltaViewName} AS\n{unionSql};"
    pure s!"{fullView}\n\n{deltaView}"

/-! ## Quiescent Multi-Way Semantics -/

section Semantics
variable {α : Type} [Scalar α] [DecidableEq α]

/-- Cartesian product of filtered branch rows, extending each accumulator tuple `lv` left-to-right. -/
def evalMultiWayBranches (db : Tables α) :
    List MultiWayBranch → List (Sql.Level α) → List (Sql.Level α)
  | [], acc => acc
  | b :: rest, acc =>
    let rows := (db b.table).filter fun r => Sql.holdsAll db [[r]] b.filter
    evalMultiWayBranches db rest (acc.flatMap fun lv => rows.map fun r => lv ++ [r])

/-- Direct quiescent semantics of a `MultiWayJoin`: Cartesian product of per-branch
filtered rows, filtered by `joinPreds`, projected via `outItems`, and deduplicated if `distinct`. -/
def evalMultiWay (db : Tables α) (mw : MultiWayJoin) : List (Sql.OutRow α) :=
  let kept := (evalMultiWayBranches db mw.branches [[]]).filter fun lv =>
    Sql.holdsAll db [lv] mw.joinPreds
  let out := kept.map fun lv => Sql.evalItems db [lv] [lv] mw.outItems
  if mw.distinct then uniqueBy id out else out

/-! ## Formal Proofs (Zero `sorry`) -/

/-- Predicate checking that an expression only references position `0` at query level `0`. -/
def branchFilterScoped (e : Sql.Expr) : Bool :=
  e.allCols none (fun l p _ => l != 0 || p == 0) 0

private theorem mapColsSpec_shiftExprToPos (db : Tables α) (pos : Nat)
    (r : Row α) (lv : Sql.Level α) (hpos : lv[pos]? = some r) :
    Sql.MapColsSpec db none (fun l p _ => l != 0 || p == 0)
      (fun l p c => if l == 0 && p == 0 then .col 0 pos c else .col l p c)
      (fun _ S1 S2 => ∃ tail, S1 = [r] :: tail ∧ S2 = lv :: tail) where
  push := fun _ _ _ lv' ⟨tail, h1, h2⟩ _ =>
    ⟨tail ++ [lv'], by simp [h1], by simp [h2]⟩
  onStop := fun _ _ _ _ h => by simp at h
  onCol := fun _ _ _ _ _ l p c ⟨tail, h1, h2⟩ _ hp => by
    subst h1; subst h2
    cases l with
    | zero =>
      have hp0 : p = 0 := by simpa using hp
      subst hp0
      simp [Sql.evalExpr, Sql.lookupCol, hpos]
    | succ k =>
      simp [Sql.evalExpr, Sql.lookupCol]

theorem evalExpr_shiftExprToPos (db : Tables α) (pos : Nat)
    (r : Row α) (lv : Sql.Level α) (hpos : lv[pos]? = some r)
    (e : Sql.Expr) (hScoped : branchFilterScoped e = true) :
    Sql.evalExpr db [lv] [] (shiftExprToPos pos e) = Sql.evalExpr db [[r]] [] e :=
  Sql.evalExpr_mapCols (mapColsSpec_shiftExprToPos db pos r lv hpos)
    ⟨[], rfl, rfl⟩ .nil e hScoped

theorem holdsAll_shiftExprToPos (db : Tables α) (pos : Nat)
    (r : Row α) (lv : Sql.Level α) (hpos : lv[pos]? = some r) :
    ∀ (es : List Sql.Expr), es.all branchFilterScoped = true →
      Sql.holdsAll db [lv] (es.map (shiftExprToPos pos)) = Sql.holdsAll db [[r]] es
  | [], _ => rfl
  | e :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, Sql.holdsAll,
      evalExpr_shiftExprToPos db pos r lv hpos e h.1,
      holdsAll_shiftExprToPos db pos r lv hpos rest h.2]

private theorem evalMultiWayBranches_flatMap (db : Tables α) :
    ∀ (bs : List MultiWayBranch) (acc : List (Sql.Level α)),
      evalMultiWayBranches db bs acc = acc.flatMap fun lv => evalMultiWayBranches db bs [lv]
  | [], acc => by simp [evalMultiWayBranches]
  | b :: rest, acc => by
    simp only [evalMultiWayBranches]
    rw [evalMultiWayBranches_flatMap db rest, List.flatMap_assoc]
    exact congrArg List.flatten (List.map_congr_left fun lv _ => by
      rw [evalMultiWayBranches_flatMap db rest (List.flatMap _ [lv])]; simp)

private theorem evalMultiWayBranches_flatMap_fn (db : Tables α) (bs : List MultiWayBranch)
    {β : Type} (xs : List β) (f : β → List (Sql.Level α)) :
    evalMultiWayBranches db bs (xs.flatMap f) =
      xs.flatMap fun x => evalMultiWayBranches db bs (f x) := by
  rw [evalMultiWayBranches_flatMap, List.flatMap_assoc]
  exact congrArg List.flatten (List.map_congr_left fun x _ =>
    (evalMultiWayBranches_flatMap db bs (f x)).symm)

private theorem flatMap_filter {β γ : Type} (p : β → Bool) (f : β → List γ) :
    ∀ xs : List β, (xs.filter p).flatMap f = xs.flatMap fun x => if p x then f x else []
  | [] => rfl
  | x :: rest => by
    cases hx : p x <;> simp [flatMap_filter p f rest, hx]

private theorem evalFroms_branches_filter_eq (db : Tables α) :
    ∀ (k : Nat) (bs : List MultiWayBranch) (acc : List (Sql.Level α)),
      (∀ lv ∈ acc, lv.length = k) →
      bs.all (fun b => b.filter.all branchFilterScoped) = true →
      (Sql.evalFroms db [] (bs.map fun b => .item (.table b.table)) acc).filter
        (fun lv => Sql.holdsAll db [lv] (multiWayBranchFiltersFrom k bs)) =
      evalMultiWayBranches db bs acc
  | _, [], acc, _, _ => by
    simp [Sql.evalFroms, multiWayBranchFiltersFrom, Sql.holdsAll, evalMultiWayBranches]
  | k, b :: rest, acc, hlen, hScoped => by
    simp only [List.all_cons, Bool.and_eq_true] at hScoped
    simp only [List.map_cons, Sql.evalFroms, Sql.evalItem, multiWayBranchFiltersFrom,
      evalMultiWayBranches]
    rw [Sql.evalFroms_flatMap_fn, evalMultiWayBranches_flatMap_fn, List.filter_flatMap]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro lv hlv
    have hlvLen : lv.length = k := hlen lv hlv
    rw [Sql.evalFroms_flatMap, evalMultiWayBranches_flatMap, List.flatMap_map, List.flatMap_map,
      List.filter_flatMap, flatMap_filter]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro r _
    have hcongr : (Sql.evalFroms db [] (rest.map fun b => .item (.table b.table)) [lv ++ [r]]).filter
        (fun lv' => Sql.holdsAll db [lv'] (b.filter.map (shiftExprToPos k) ++ multiWayBranchFiltersFrom (k + 1) rest)) =
      (Sql.evalFroms db [] (rest.map fun b => .item (.table b.table)) [lv ++ [r]]).filter
        (fun lv' => Sql.holdsAll db [[r]] b.filter && Sql.holdsAll db [lv'] (multiWayBranchFiltersFrom (k + 1) rest)) := by
      apply List.filter_congr
      intro lv' hlv'
      rw [Sql.holdsAll_append]
      obtain ⟨ext, rfl, _⟩ := Sql.evalFroms_prefix db [] (rest.map fun b => .item (.table b.table)) (lv ++ [r]) lv' hlv'
      have hpos : ((lv ++ [r]) ++ ext)[k]? = some r := by
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        simp [hlvLen]
      rw [holdsAll_shiftExprToPos db k r _ hpos b.filter hScoped.1]
    rw [hcongr]
    cases hb : Sql.holdsAll db [[r]] b.filter
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      exact evalFroms_branches_filter_eq db (k + 1) rest [lv ++ [r]]
        (fun x hx => by simp at hx; subst hx; simp [hlvLen]) hScoped.2

/-- **Formal Equivalence Theorem**: `evalMultiWay` equals `Sql.evalQuery db (multiWayToSql mw)`
whenever every branch filter is scoped to `(lvl := 0, pos := 0)`. -/
theorem evalMultiWay_eq_multiWayToSql (db : Tables α) (mw : MultiWayJoin)
    (hScoped : mw.branches.all (fun b => b.filter.all branchFilterScoped) = true) :
    evalMultiWay db mw = Sql.evalQuery db (multiWayToSql mw) := by
  unfold evalMultiWay Sql.evalQuery multiWayToSql Sql.evalSelect
  simp only [List.nil_append, Sql.orderRows_nil, Sql.window, List.drop_zero, List.map_map]
  have hfilter :
      (Sql.evalFroms db [] (mw.branches.map fun b => .item (.table b.table)) [[]]).filter
        (fun lv => Sql.holdsAll db [lv] (multiWayBranchFiltersFrom 0 mw.branches ++ mw.joinPreds)) =
      (evalMultiWayBranches db mw.branches [[]]).filter (fun lv => Sql.holdsAll db [lv] mw.joinPreds) := by
    have hsplit :
        ∀ xs : List (Sql.Level α),
          xs.filter (fun lv => Sql.holdsAll db [lv] (multiWayBranchFiltersFrom 0 mw.branches ++ mw.joinPreds)) =
          (xs.filter (fun lv => Sql.holdsAll db [lv] (multiWayBranchFiltersFrom 0 mw.branches))).filter
            (fun lv => Sql.holdsAll db [lv] mw.joinPreds) := by
      intro xs
      rw [List.filter_filter]
      apply List.filter_congr
      intro lv _
      rw [Sql.holdsAll_append, Bool.and_comm]
    rw [hsplit]
    congr 1
    exact evalFroms_branches_filter_eq db 0 mw.branches [[]]
      (fun x hx => by simp at hx; subst hx; rfl) hScoped
  rw [hfilter]
  rfl

/-- Output column names of `multiWayToSql mw` match `mw.outItems.map Prod.snd`. -/
theorem multiWayToSql_outputNames (mw : MultiWayJoin) :
    (multiWayToSql mw).outputNames = mw.outItems.map Prod.snd := rfl

private theorem evalFroms_nil_acc (db : Tables α) (S : Sql.Stack α) :
    ∀ fs : List Sql.From, Sql.evalFroms db S fs [] = []
  | [] => rfl
  | .item _ :: rest => by simp [Sql.evalFroms, evalFroms_nil_acc db S rest]
  | .leftJoin _ _ :: rest => by simp [Sql.evalFroms, evalFroms_nil_acc db S rest]

private theorem evalFroms_empty_table (db : Tables α) (S : Sql.Stack α)
    (t : String) (ht : db t = []) :
    ∀ (fs : List Sql.From) (acc : List (Sql.Level α)),
      Sql.From.item (.table t) ∈ fs →
      Sql.evalFroms db S fs acc = []
  | [], _, h => by cases h
  | f :: rest, acc, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · have hnil : acc.flatMap (fun _ => ([] : List (Sql.Level α))) = [] := by
        induction acc with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      simp [Sql.evalFroms, Sql.evalItem, ht, hnil, evalFroms_nil_acc]
    · cases f with
      | item i =>
        simp only [Sql.evalFroms]
        exact evalFroms_empty_table db S t ht rest _ hmem
      | leftJoin is on =>
        simp only [Sql.evalFroms]
        exact evalFroms_empty_table db S t ht rest _ hmem

/-- **Zero-Delta Theorem**: if branch `branchIdx`'s delta table is empty (`[]`),
the `branchIdx`-th Feldera/DBSP delta query evaluates to `[]`. -/
theorem multiWayDeltaQuery_zero_delta (db : Tables α) (mw : MultiWayJoin)
    (branchIdx : Nat) (deltaPrefix : String := "__delta_")
    (hIdx : branchIdx < mw.branches.length)
    (hEmpty : db (deltaPrefix ++ (mw.branches[branchIdx]'hIdx).table) = []) :
    Sql.evalQuery db (multiWayDeltaQuery mw branchIdx deltaPrefix) = [] := by
  unfold Sql.evalQuery multiWayDeltaQuery multiWayToSql multiWayDeltaJoin Sql.evalSelect
  have hmem : Sql.From.item (.table (deltaPrefix ++ (mw.branches[branchIdx]'hIdx).table)) ∈
      (mw.branches.mapIdx fun i b =>
        if i == branchIdx then { b with table := deltaPrefix ++ b.table } else b).map
        (fun b => Sql.From.item (.table b.table)) := by
    rw [List.mem_map]
    refine ⟨{ (mw.branches[branchIdx]'hIdx) with
        table := deltaPrefix ++ (mw.branches[branchIdx]'hIdx).table }, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨branchIdx, by simp [hIdx], by simp [hIdx]⟩
  have hfroms := evalFroms_empty_table db [] _ hEmpty _ [[]] hmem
  rw [hfroms]
  cases mw.distinct <;> simp [Sql.window, Sql.orderRows_nil, uniqueBy]

/-! ### Multilinear Additivity of Delta Queries -/

mutual
/-- Whether a `Sql.Expr` is purely scalar (contains no `.exists` or `.sub` subqueries,
so its evaluation does not read `db`). -/
def exprIsScalar : Sql.Expr → Bool
  | .col _ _ _ | .lit _ | .countStar => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    exprIsScalar a && exprIsScalar b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a | .agg _ a => exprIsScalar a
  | .caseWhen arms d => armsAreScalar arms && exprIsScalar d
  | .array xs | .fn _ xs => exprsAreScalar xs
  | .exists _ | .sub _ => false

def armsAreScalar : List (Sql.Expr × Sql.Expr) → Bool
  | [] => true
  | (c, v) :: rest => exprIsScalar c && exprIsScalar v && armsAreScalar rest

def exprsAreScalar : List Sql.Expr → Bool
  | [] => true
  | e :: rest => exprIsScalar e && exprsAreScalar rest
end

/-- Whether all expressions in a `MultiWayJoin` (branch filters, join predicates, and
output projections) are scalar (subquery-free). -/
def MultiWayJoin.isScalar (mw : MultiWayJoin) : Bool :=
  mw.branches.all (fun b => exprsAreScalar b.filter) &&
  exprsAreScalar mw.joinPreds &&
  mw.outItems.all (fun it => exprIsScalar it.1)

mutual
private theorem evalExpr_db_indep (db₁ db₂ : Tables α) (S : Sql.Stack α)
    (grp : List (Sql.Level α)) :
    ∀ e : Sql.Expr, exprIsScalar e = true →
      Sql.evalExpr db₁ S grp e = Sql.evalExpr db₂ S grp e
  | .col _ _ _, _ | .lit _, _ | .countStar, _ => rfl
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [exprIsScalar, Bool.and_eq_true] at h
    simp only [Sql.evalExpr, evalExpr_db_indep db₁ db₂ S grp a h.1,
      evalExpr_db_indep db₁ db₂ S grp b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [exprIsScalar] at h
    simp only [Sql.evalExpr, evalExpr_db_indep db₁ db₂ S grp a h]
  | .agg _ a, h => by
    simp only [exprIsScalar] at h
    simp only [Sql.evalExpr]
    congr 1
    exact List.map_congr_left fun lv _ => evalExpr_db_indep db₁ db₂ (S.dropLast ++ [lv]) [] a h
  | .caseWhen arms d, h => by
    simp only [exprIsScalar, Bool.and_eq_true] at h
    simp only [Sql.evalExpr, evalArms_db_indep db₁ db₂ S grp arms h.1,
      evalExpr_db_indep db₁ db₂ S grp d h.2]
  | .array xs, h | .fn _ xs, h => by
    simp only [exprIsScalar] at h
    simp only [Sql.evalExpr, evalValues_db_indep db₁ db₂ S grp xs h]
  | .exists _, h | .sub _, h => by simp [exprIsScalar] at h

private theorem evalArms_db_indep (db₁ db₂ : Tables α) (S : Sql.Stack α)
    (grp : List (Sql.Level α)) :
    ∀ arms : List (Sql.Expr × Sql.Expr), armsAreScalar arms = true →
      Sql.evalArms db₁ S grp arms = Sql.evalArms db₂ S grp arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [armsAreScalar, Bool.and_eq_true] at h
    simp only [Sql.evalArms, evalExpr_db_indep db₁ db₂ S grp c h.1.1,
      evalExpr_db_indep db₁ db₂ S grp v h.1.2,
      evalArms_db_indep db₁ db₂ S grp rest h.2]

private theorem evalValues_db_indep (db₁ db₂ : Tables α) (S : Sql.Stack α)
    (grp : List (Sql.Level α)) :
    ∀ xs : List Sql.Expr, exprsAreScalar xs = true →
      Sql.evalValues db₁ S grp xs = Sql.evalValues db₂ S grp xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAreScalar, Bool.and_eq_true] at h
    simp only [Sql.evalValues, evalExpr_db_indep db₁ db₂ S grp e h.1,
      evalValues_db_indep db₁ db₂ S grp rest h.2]
end

private theorem holdsAll_db_indep (db₁ db₂ : Tables α) (S : Sql.Stack α) :
    ∀ es : List Sql.Expr, exprsAreScalar es = true →
      Sql.holdsAll db₁ S es = Sql.holdsAll db₂ S es
  | [], _ => rfl
  | e :: rest, h => by
    simp only [exprsAreScalar, Bool.and_eq_true] at h
    simp only [Sql.holdsAll, evalExpr_db_indep db₁ db₂ S [] e h.1,
      holdsAll_db_indep db₁ db₂ S rest h.2]

private theorem evalItems_db_indep (db₁ db₂ : Tables α) (S : Sql.Stack α)
    (grp : List (Sql.Level α)) :
    ∀ items : List (Sql.Expr × String), items.all (fun it => exprIsScalar it.1) = true →
      Sql.evalItems db₁ S grp items = Sql.evalItems db₂ S grp items
  | [], _ => rfl
  | (e, n) :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Sql.evalItems, evalExpr_db_indep db₁ db₂ S grp e h.1,
      evalItems_db_indep db₁ db₂ S grp rest h.2]

private theorem perm_flatMap {β γ : Type} (f : β → List γ) {xs ys : List β} (h : List.Perm xs ys) :
    List.Perm (xs.flatMap f) (ys.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => simpa only [List.flatMap_cons] using List.Perm.append_left (f x) ih
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem perm_flatMap_append {β γ : Type} (f g : β → List γ) :
    ∀ xs : List β, List.Perm (xs.flatMap fun x => f x ++ g x) (xs.flatMap f ++ xs.flatMap g)
  | [] => by simp
  | x :: rest => by
    simp only [List.flatMap_cons]
    have h1 : List.Perm ((f x ++ g x) ++ rest.flatMap fun y => f y ++ g y)
        ((f x ++ g x) ++ (rest.flatMap f ++ rest.flatMap g)) :=
      List.Perm.append_left _ (perm_flatMap_append f g rest)
    have h2 : List.Perm ((f x ++ g x) ++ (rest.flatMap f ++ rest.flatMap g))
        (f x ++ ((g x ++ rest.flatMap f) ++ rest.flatMap g)) := by
      simp only [List.append_assoc]; exact List.Perm.refl _
    have h3 : List.Perm (f x ++ ((g x ++ rest.flatMap f) ++ rest.flatMap g))
        (f x ++ ((rest.flatMap f ++ g x) ++ rest.flatMap g)) :=
      List.Perm.append_left _ (List.Perm.append_right _ List.perm_append_comm)
    have h4 : List.Perm (f x ++ ((rest.flatMap f ++ g x) ++ rest.flatMap g))
        ((f x ++ rest.flatMap f) ++ (g x ++ rest.flatMap g)) := by
      simp only [List.append_assoc]; exact List.Perm.refl _
    exact ((h1.trans h2).trans h3).trans h4

private theorem evalMultiWayBranches_congr_db (db₁ db₂ : Tables α) :
    ∀ (bs : List MultiWayBranch) (acc : List (Sql.Level α)),
      (∀ b ∈ bs, db₁ b.table = db₂ b.table) →
      bs.all (fun b => exprsAreScalar b.filter) = true →
      evalMultiWayBranches db₁ bs acc = evalMultiWayBranches db₂ bs acc
  | [], acc, _, _ => rfl
  | b :: rest, acc, hdb, hsc => by
    simp only [List.all_cons, Bool.and_eq_true] at hsc
    simp only [evalMultiWayBranches]
    have htbl : db₁ b.table = db₂ b.table := hdb b (List.mem_cons_self ..)
    have hrows : (db₁ b.table).filter (fun r => Sql.holdsAll db₁ [[r]] b.filter) =
        (db₂ b.table).filter (fun r => Sql.holdsAll db₂ [[r]] b.filter) := by
      rw [htbl]
      exact List.filter_congr fun r _ => holdsAll_db_indep db₁ db₂ [[r]] b.filter hsc.1
    rw [hrows]
    exact evalMultiWayBranches_congr_db db₁ db₂ rest _
      (fun b' hb' => hdb b' (List.mem_cons_of_mem _ hb')) hsc.2

private theorem evalMultiWayBranches_perm_acc (db : Tables α) (bs : List MultiWayBranch)
    {acc₁ acc₂ : List (Sql.Level α)} (hp : List.Perm acc₁ acc₂) :
    List.Perm (evalMultiWayBranches db bs acc₁) (evalMultiWayBranches db bs acc₂) := by
  rw [evalMultiWayBranches_flatMap db bs acc₁, evalMultiWayBranches_flatMap db bs acc₂]
  exact perm_flatMap (fun lv => evalMultiWayBranches db bs [lv]) hp

private theorem evalMultiWayBranches_append_acc (db : Tables α) (bs : List MultiWayBranch)
    (acc₁ acc₂ : List (Sql.Level α)) :
    evalMultiWayBranches db bs (acc₁ ++ acc₂) =
      evalMultiWayBranches db bs acc₁ ++ evalMultiWayBranches db bs acc₂ := by
  rw [evalMultiWayBranches_flatMap db bs (acc₁ ++ acc₂), List.flatMap_append,
    ← evalMultiWayBranches_flatMap db bs acc₁, ← evalMultiWayBranches_flatMap db bs acc₂]

private theorem evalMultiWayBranches_additive_at (db : Tables α)
    (dt : String) (r₁ r₂ : List (Row α)) :
    ∀ (idx : Nat) (bs : List MultiWayBranch) (acc : List (Sql.Level α)),
      (hIdx : idx < bs.length) →
      (bs[idx]'hIdx).table = dt →
      (∀ j (hj : j < bs.length), j ≠ idx → (bs[j]'hj).table ≠ dt) →
      bs.all (fun b => exprsAreScalar b.filter) = true →
      List.Perm
        (evalMultiWayBranches (fun t => if t == dt then r₁ ++ r₂ else db t) bs acc)
        (evalMultiWayBranches (fun t => if t == dt then r₁ else db t) bs acc ++
         evalMultiWayBranches (fun t => if t == dt then r₂ else db t) bs acc)
  | _, [], _, hIdx, _, _, _ => by simp at hIdx
  | 0, b :: rest, acc, _, hdt, hother, hsc => by
    simp only [List.all_cons, Bool.and_eq_true] at hsc
    simp only [List.getElem_cons_zero] at hdt
    let db₁₂ : Tables α := fun t => if t == dt then r₁ ++ r₂ else db t
    let db₁ : Tables α := fun t => if t == dt then r₁ else db t
    let db₂ : Tables α := fun t => if t == dt then r₂ else db t
    have hrestNe : ∀ b' ∈ rest, b'.table ≠ dt := by
      intro b' hb'
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb'
      exact hother (j + 1) (by simpa using hj) (by omega)
    have hrest₁ : ∀ b' ∈ rest, db₁₂ b'.table = db₁ b'.table := fun b' hb' => by
      simp [db₁₂, db₁, hrestNe b' hb']
    have hrest₂ : ∀ b' ∈ rest, db₁₂ b'.table = db₂ b'.table := fun b' hb' => by
      simp [db₁₂, db₂, hrestNe b' hb']
    have hrows :
        (db₁₂ b.table).filter (fun r => Sql.holdsAll db₁₂ [[r]] b.filter) =
        (db₁ b.table).filter (fun r => Sql.holdsAll db₁ [[r]] b.filter) ++
        (db₂ b.table).filter (fun r => Sql.holdsAll db₂ [[r]] b.filter) := by
      simp only [db₁₂, db₁, db₂, hdt, beq_self_eq_true, ↓reduceIte, List.filter_append]
      congr 1
      · exact List.filter_congr fun r _ => holdsAll_db_indep db₁₂ db₁ [[r]] b.filter hsc.1
      · exact List.filter_congr fun r _ => holdsAll_db_indep db₁₂ db₂ [[r]] b.filter hsc.1
    simp only [evalMultiWayBranches]
    rw [hrows]
    have hstep :
        List.Perm
          (acc.flatMap fun lv =>
            ((db₁ b.table).filter (fun r => Sql.holdsAll db₁ [[r]] b.filter) ++
             (db₂ b.table).filter (fun r => Sql.holdsAll db₂ [[r]] b.filter)).map fun r => lv ++ [r])
          ((acc.flatMap fun lv =>
              ((db₁ b.table).filter (fun r => Sql.holdsAll db₁ [[r]] b.filter)).map fun r => lv ++ [r]) ++
           (acc.flatMap fun lv =>
              ((db₂ b.table).filter (fun r => Sql.holdsAll db₂ [[r]] b.filter)).map fun r => lv ++ [r])) := by
      simpa only [List.map_append] using perm_flatMap_append
        (fun lv => ((db₁ b.table).filter (fun r => Sql.holdsAll db₁ [[r]] b.filter)).map fun r => lv ++ [r])
        (fun lv => ((db₂ b.table).filter (fun r => Sql.holdsAll db₂ [[r]] b.filter)).map fun r => lv ++ [r])
        acc
    have hp := evalMultiWayBranches_perm_acc db₁₂ rest hstep
    rw [evalMultiWayBranches_append_acc] at hp
    have hr₁ := evalMultiWayBranches_congr_db db₁₂ db₁ rest
      (acc.flatMap fun lv => ((db₁ b.table).filter (fun r => Sql.holdsAll db₁ [[r]] b.filter)).map fun r => lv ++ [r])
      hrest₁ hsc.2
    have hr₂ := evalMultiWayBranches_congr_db db₁₂ db₂ rest
      (acc.flatMap fun lv => ((db₂ b.table).filter (fun r => Sql.holdsAll db₂ [[r]] b.filter)).map fun r => lv ++ [r])
      hrest₂ hsc.2
    exact hp.trans (by rw [hr₁, hr₂])
  | idx + 1, b :: rest, acc, hIdx, hdt, hother, hsc => by
    simp only [List.all_cons, Bool.and_eq_true] at hsc
    simp only [List.getElem_cons_succ] at hdt
    have hbNe : b.table ≠ dt := hother 0 (by simp) (by omega)
    have hbeq : (b.table == dt) = false := beq_false_of_ne hbNe
    let db₁₂ : Tables α := fun t => if t == dt then r₁ ++ r₂ else db t
    let db₁ : Tables α := fun t => if t == dt then r₁ else db t
    let db₂ : Tables α := fun t => if t == dt then r₂ else db t
    have hrows₁ : (db₁₂ b.table).filter (fun r => Sql.holdsAll db₁₂ [[r]] b.filter) =
        (db₁ b.table).filter (fun r => Sql.holdsAll db₁ [[r]] b.filter) := by
      simp only [db₁₂, db₁, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact List.filter_congr fun r _ => holdsAll_db_indep db₁₂ db₁ [[r]] b.filter hsc.1
    have hrows₂ : (db₁₂ b.table).filter (fun r => Sql.holdsAll db₁₂ [[r]] b.filter) =
        (db₂ b.table).filter (fun r => Sql.holdsAll db₂ [[r]] b.filter) := by
      simp only [db₁₂, db₂, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact List.filter_congr fun r _ => holdsAll_db_indep db₁₂ db₂ [[r]] b.filter hsc.1
    simp only [evalMultiWayBranches]
    rw [← hrows₁, ← hrows₂]
    exact evalMultiWayBranches_additive_at db dt r₁ r₂ idx rest _ (by simpa using hIdx) hdt
      (fun j hj hne => hother (j + 1) (by simpa using hj) (by omega)) hsc.2

/-- **Multilinear Additivity Theorem**: when `mw.distinct = false` and `branchIdx`'s delta
table receives a batch append `r₁ ++ r₂`, evaluating the `branchIdx`-th delta join on
`r₁ ++ r₂` is bag-equivalent (`List.Perm`) to appending the two delta evaluations on `r₁` and `r₂`. -/
theorem multiWayDeltaQuery_additive (db : Tables α) (mw : MultiWayJoin)
    (branchIdx : Nat) (deltaPrefix : String := "__delta_")
    (r₁ r₂ : List (Row α))
    (hIdx : branchIdx < mw.branches.length)
    (hDistinct : mw.distinct = false)
    (hFresh : ∀ j (hj : j < mw.branches.length), j ≠ branchIdx →
      (mw.branches[j]'hj).table ≠ deltaPrefix ++ (mw.branches[branchIdx]'hIdx).table)
    (hScalar : mw.isScalar = true) :
    let dmw := multiWayDeltaJoin mw branchIdx deltaPrefix
    let dt := deltaPrefix ++ (mw.branches[branchIdx]'hIdx).table
    List.Perm
      (evalMultiWay (fun t => if t == dt then r₁ ++ r₂ else db t) dmw)
      (evalMultiWay (fun t => if t == dt then r₁ else db t) dmw ++
       evalMultiWay (fun t => if t == dt then r₂ else db t) dmw) := by
  intro dmw dt
  simp only [MultiWayJoin.isScalar, Bool.and_eq_true] at hScalar
  let db₁₂ : Tables α := fun t => if t == dt then r₁ ++ r₂ else db t
  let db₁ : Tables α := fun t => if t == dt then r₁ else db t
  let db₂ : Tables α := fun t => if t == dt then r₂ else db t
  have hBranchesLen : dmw.branches.length = mw.branches.length := by
    simp [dmw, multiWayDeltaJoin]
  have hIdx' : branchIdx < dmw.branches.length := hBranchesLen ▸ hIdx
  have hdt : (dmw.branches[branchIdx]'hIdx').table = dt := by
    simp [dmw, multiWayDeltaJoin, dt]
  have hother : ∀ j (hj : j < dmw.branches.length), j ≠ branchIdx → (dmw.branches[j]'hj).table ≠ dt := by
    intro j hj hne
    have hj' : j < mw.branches.length := hBranchesLen ▸ hj
    simpa [dmw, multiWayDeltaJoin, dt, hne] using hFresh j hj' hne
  have hscBranches : dmw.branches.all (fun b => exprsAreScalar b.filter) = true := by
    rw [List.all_eq_true]
    intro b hb
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hj' : j < mw.branches.length := hBranchesLen ▸ hj
    have hbOrig : exprsAreScalar (mw.branches[j]'hj').filter = true :=
      List.all_eq_true.mp hScalar.1.1 (mw.branches[j]'hj') (List.getElem_mem hj')
    simp only [dmw, multiWayDeltaJoin, List.getElem_mapIdx]
    split <;> exact hbOrig
  have hperm := evalMultiWayBranches_additive_at db dt r₁ r₂ branchIdx dmw.branches [[]]
    hIdx' hdt hother hscBranches
  unfold evalMultiWay
  have hd : dmw.distinct = false := hDistinct
  simp only [hd, Bool.false_eq_true, ↓reduceIte]
  have hfilt₁ : ∀ lv, Sql.holdsAll db₁₂ [lv] dmw.joinPreds = Sql.holdsAll db₁ [lv] dmw.joinPreds :=
    fun lv => holdsAll_db_indep db₁₂ db₁ [lv] dmw.joinPreds hScalar.1.2
  have hfilt₂ : ∀ lv, Sql.holdsAll db₁₂ [lv] dmw.joinPreds = Sql.holdsAll db₂ [lv] dmw.joinPreds :=
    fun lv => holdsAll_db_indep db₁₂ db₂ [lv] dmw.joinPreds hScalar.1.2
  have hitems₁ : ∀ lv, Sql.evalItems db₁₂ [lv] [lv] dmw.outItems = Sql.evalItems db₁ [lv] [lv] dmw.outItems :=
    fun lv => evalItems_db_indep db₁₂ db₁ [lv] [lv] dmw.outItems hScalar.2
  have hitems₂ : ∀ lv, Sql.evalItems db₁₂ [lv] [lv] dmw.outItems = Sql.evalItems db₂ [lv] [lv] dmw.outItems :=
    fun lv => evalItems_db_indep db₁₂ db₂ [lv] [lv] dmw.outItems hScalar.2
  have hpermFilt : List.Perm
      ((evalMultiWayBranches db₁₂ dmw.branches [[]]).filter fun lv => Sql.holdsAll db₁₂ [lv] dmw.joinPreds)
      (((evalMultiWayBranches db₁ dmw.branches [[]]).filter fun lv => Sql.holdsAll db₁ [lv] dmw.joinPreds) ++
       ((evalMultiWayBranches db₂ dmw.branches [[]]).filter fun lv => Sql.holdsAll db₂ [lv] dmw.joinPreds)) := by
    have h1 := hperm.filter (fun lv => Sql.holdsAll db₁₂ [lv] dmw.joinPreds)
    rw [List.filter_append] at h1
    have hf1 : (evalMultiWayBranches db₁ dmw.branches [[]]).filter (fun lv => Sql.holdsAll db₁₂ [lv] dmw.joinPreds) =
        (evalMultiWayBranches db₁ dmw.branches [[]]).filter (fun lv => Sql.holdsAll db₁ [lv] dmw.joinPreds) :=
      List.filter_congr fun lv _ => hfilt₁ lv
    have hf2 : (evalMultiWayBranches db₂ dmw.branches [[]]).filter (fun lv => Sql.holdsAll db₁₂ [lv] dmw.joinPreds) =
        (evalMultiWayBranches db₂ dmw.branches [[]]).filter (fun lv => Sql.holdsAll db₂ [lv] dmw.joinPreds) :=
      List.filter_congr fun lv _ => hfilt₂ lv
    exact h1.trans (by rw [hf1, hf2])
  have hpermMap := hpermFilt.map (fun lv => Sql.evalItems db₁₂ [lv] [lv] dmw.outItems)
  rw [List.map_append] at hpermMap
  have hm1 : ((evalMultiWayBranches db₁ dmw.branches [[]]).filter fun lv => Sql.holdsAll db₁ [lv] dmw.joinPreds).map
      (fun lv => Sql.evalItems db₁₂ [lv] [lv] dmw.outItems) =
      ((evalMultiWayBranches db₁ dmw.branches [[]]).filter fun lv => Sql.holdsAll db₁ [lv] dmw.joinPreds).map
      (fun lv => Sql.evalItems db₁ [lv] [lv] dmw.outItems) :=
    List.map_congr_left fun lv _ => hitems₁ lv
  have hm2 : ((evalMultiWayBranches db₂ dmw.branches [[]]).filter fun lv => Sql.holdsAll db₂ [lv] dmw.joinPreds).map
      (fun lv => Sql.evalItems db₁₂ [lv] [lv] dmw.outItems) =
      ((evalMultiWayBranches db₂ dmw.branches [[]]).filter fun lv => Sql.holdsAll db₂ [lv] dmw.joinPreds).map
      (fun lv => Sql.evalItems db₂ [lv] [lv] dmw.outItems) :=
    List.map_congr_left fun lv _ => hitems₂ lv
  exact hpermMap.trans (by rw [hm1, hm2])

/-! ### Full DBSP Multilinear Expansion Proof (Zero `sorry`) -/

private theorem perm_range_two_mul :
    ∀ k : Nat,
      List.Perm (List.range (2 * k))
        ((List.range k).map (fun m => 2 * m) ++ (List.range k).map (fun m => 2 * m + 1))
  | 0 => by simp
  | k + 1 => by
    have hmul : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hmul, List.range_succ, List.range_succ, List.range_succ,
      List.map_append, List.map_append, List.map_singleton, List.map_singleton]
    have ih := perm_range_two_mul k
    have h1 : List.Perm (List.range (2 * k) ++ [2 * k] ++ [2 * k + 1])
        (((List.range k).map (fun m => 2 * m) ++ (List.range k).map (fun m => 2 * m + 1)) ++
          [2 * k] ++ [2 * k + 1]) :=
      (ih.append_right [2 * k]).append_right [2 * k + 1]
    have h2 : List.Perm
        (((List.range k).map (fun m => 2 * m) ++ (List.range k).map (fun m => 2 * m + 1)) ++
          [2 * k] ++ [2 * k + 1])
        (((List.range k).map (fun m => 2 * m) ++ [2 * k]) ++
          ((List.range k).map (fun m => 2 * m + 1) ++ [2 * k + 1])) := by
      simp only [List.append_assoc]
      apply List.Perm.append_left
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right [2 * k + 1] List.perm_append_comm
    exact h1.trans h2

private theorem mapIdx_cons_eq {β γ : Type} (f : Nat → β → γ) (x : β) (xs : List β) :
    (x :: xs).mapIdx f = f 0 x :: xs.mapIdx (fun i y => f (i + 1) y) := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    cases i with
    | zero => simp
    | succ j => simp

private theorem maskBranches_cons_even (b : MultiWayBranch) (rest : List MultiWayBranch)
    (m : Nat) (deltaPrefix : String) :
    maskBranches (b :: rest) (2 * m) deltaPrefix = b :: maskBranches rest m deltaPrefix := by
  unfold maskBranches
  rw [mapIdx_cons_eq]
  have h0 : (2 * m).testBit 0 = false := by
    simp [Nat.testBit, Nat.shiftRight_zero]
  simp only [h0, Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_mapIdx]
    have hbit : (2 * m).testBit (i + 1) = m.testBit i := by
      rw [Nat.testBit_succ]
      have : (2 * m) / 2 = m := by omega
      rw [this]
    rw [hbit]

private theorem maskBranches_cons_odd (b : MultiWayBranch) (rest : List MultiWayBranch)
    (m : Nat) (deltaPrefix : String) :
    maskBranches (b :: rest) (2 * m + 1) deltaPrefix =
      { b with table := deltaPrefix ++ b.table } :: maskBranches rest m deltaPrefix := by
  unfold maskBranches
  rw [mapIdx_cons_eq]
  have h0 : (2 * m + 1).testBit 0 = true := by
    simp [Nat.testBit, Nat.shiftRight_zero]
  simp only [h0, ↓reduceIte]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_mapIdx]
    have hbit : (2 * m + 1).testBit (i + 1) = m.testBit i := by
      rw [Nat.testBit_succ]
      have : (2 * m + 1) / 2 = m := by omega
      rw [this]
    rw [hbit]

private theorem maskBranches_zero (bs : List MultiWayBranch) (deltaPrefix : String) :
    maskBranches bs 0 deltaPrefix = bs := by
  unfold maskBranches
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp [Nat.zero_testBit]

/-- **Multilinear Branch Expansion Theorem**: when every branch `b ∈ bs` has
`dbCombined b.table = dbEnv b.table ++ dbEnv (deltaPrefix ++ b.table)` and all branch
filters are scalar, evaluating `evalMultiWayBranches dbCombined bs acc` is bag-equivalent
(`List.Perm`) to the flatMap over all `2^|bs|` bitmasks `mask ∈ 0 .. 2^|bs| - 1` of
`evalMultiWayBranches dbEnv (maskBranches bs mask deltaPrefix) acc`. -/
theorem evalMultiWayBranches_append_perm (dbCombined dbEnv : Tables α)
    (deltaPrefix : String := "__delta_") :
    ∀ (bs : List MultiWayBranch) (acc : List (Sql.Level α)),
      (∀ b ∈ bs, dbCombined b.table = dbEnv b.table ++ dbEnv (deltaPrefix ++ b.table)) →
      bs.all (fun b => exprsAreScalar b.filter) = true →
      List.Perm
        (evalMultiWayBranches dbCombined bs acc)
        ((List.range (2 ^ bs.length)).flatMap fun mask =>
          evalMultiWayBranches dbEnv (maskBranches bs mask deltaPrefix) acc)
  | [], acc, _, _ => by
    simp [evalMultiWayBranches, maskBranches, List.range_succ]
  | b :: rest, acc, hComb, hsc => by
    simp only [List.all_cons, Bool.and_eq_true] at hsc
    have hbComb := hComb b (List.mem_cons_self ..)
    have hrestComb : ∀ b' ∈ rest,
        dbCombined b'.table = dbEnv b'.table ++ dbEnv (deltaPrefix ++ b'.table) :=
      fun b' hb' => hComb b' (List.mem_cons_of_mem _ hb')
    let rows0 := (dbEnv b.table).filter fun r => Sql.holdsAll dbEnv [[r]] b.filter
    let rows1 := (dbEnv (deltaPrefix ++ b.table)).filter fun r => Sql.holdsAll dbEnv [[r]] b.filter
    let acc0 := acc.flatMap fun lv => rows0.map fun r => lv ++ [r]
    let acc1 := acc.flatMap fun lv => rows1.map fun r => lv ++ [r]
    have hrows :
        (dbCombined b.table).filter (fun r => Sql.holdsAll dbCombined [[r]] b.filter) =
        rows0 ++ rows1 := by
      rw [hbComb, List.filter_append]
      congr 1
      · exact List.filter_congr fun r _ => holdsAll_db_indep dbCombined dbEnv [[r]] b.filter hsc.1
      · exact List.filter_congr fun r _ => holdsAll_db_indep dbCombined dbEnv [[r]] b.filter hsc.1
    have hstep :
        List.Perm
          (acc.flatMap fun lv => (rows0 ++ rows1).map fun r => lv ++ [r])
          (acc0 ++ acc1) := by
      simpa only [List.map_append] using perm_flatMap_append
        (fun lv => rows0.map fun r => lv ++ [r])
        (fun lv => rows1.map fun r => lv ++ [r])
        acc
    simp only [evalMultiWayBranches]
    rw [hrows]
    have hp1 := evalMultiWayBranches_perm_acc dbCombined rest hstep
    rw [evalMultiWayBranches_append_acc] at hp1
    have ih0 := evalMultiWayBranches_append_perm dbCombined dbEnv deltaPrefix rest acc0 hrestComb hsc.2
    have ih1 := evalMultiWayBranches_append_perm dbCombined dbEnv deltaPrefix rest acc1 hrestComb hsc.2
    have hp2 : List.Perm
        (evalMultiWayBranches dbCombined rest acc0 ++ evalMultiWayBranches dbCombined rest acc1)
        (((List.range (2 ^ rest.length)).flatMap fun m =>
            evalMultiWayBranches dbEnv (maskBranches rest m deltaPrefix) acc0) ++
         ((List.range (2 ^ rest.length)).flatMap fun m =>
            evalMultiWayBranches dbEnv (maskBranches rest m deltaPrefix) acc1)) :=
      ih0.append ih1
    have heven :
        ((List.range (2 ^ rest.length)).flatMap fun m =>
          evalMultiWayBranches dbEnv (maskBranches rest m deltaPrefix) acc0) =
        ((List.range (2 ^ rest.length)).map (fun m => 2 * m)).flatMap fun mask =>
          evalMultiWayBranches dbEnv (maskBranches (b :: rest) mask deltaPrefix) acc := by
      rw [List.flatMap_map]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro m _
      rw [maskBranches_cons_even]
      rfl
    have hodd :
        ((List.range (2 ^ rest.length)).flatMap fun m =>
          evalMultiWayBranches dbEnv (maskBranches rest m deltaPrefix) acc1) =
        ((List.range (2 ^ rest.length)).map (fun m => 2 * m + 1)).flatMap fun mask =>
          evalMultiWayBranches dbEnv (maskBranches (b :: rest) mask deltaPrefix) acc := by
      rw [List.flatMap_map]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro m _
      rw [maskBranches_cons_odd]
      rfl
    have hpow : 2 ^ (b :: rest).length = 2 * 2 ^ rest.length := by
      simp [Nat.pow_succ, Nat.mul_comm]
    rw [heven, hodd, ← List.flatMap_append] at hp2
    have hp3 := perm_flatMap
      (fun mask => evalMultiWayBranches dbEnv (maskBranches (b :: rest) mask deltaPrefix) acc)
      (perm_range_two_mul (2 ^ rest.length)).symm
    rw [hpow]
    exact (hp1.trans hp2).trans hp3

/-- **Exact DBSP Multilinear Incrementalization Theorem (Zero `sorry`)**:
Given combined tables `dbCombined` and split environment `dbEnv` where every branch
`b ∈ mw.branches` satisfies `dbCombined b.table = dbEnv b.table ++ dbEnv (deltaPrefix ++ b.table)`,
evaluating `mw` on `dbCombined` is bag-equivalent (`List.Perm`) to appending the old state
`evalMultiWay dbEnv mw` (mask `0`) with all `2^n - 1` non-empty multilinear delta terms
`(multiWayFullDeltaTerms mw deltaPrefix).flatMap (evalMultiWay dbEnv)`. -/
theorem multiWayFullDelta_sound (dbCombined dbEnv : Tables α) (mw : MultiWayJoin)
    (deltaPrefix : String := "__delta_")
    (hComb : ∀ b ∈ mw.branches,
      dbCombined b.table = dbEnv b.table ++ dbEnv (deltaPrefix ++ b.table))
    (hDistinct : mw.distinct = false)
    (hScalar : mw.isScalar = true) :
    List.Perm
      (evalMultiWay dbCombined mw)
      (evalMultiWay dbEnv mw ++
       (multiWayFullDeltaTerms mw deltaPrefix).flatMap (evalMultiWay dbEnv)) := by
  simp only [MultiWayJoin.isScalar, Bool.and_eq_true] at hScalar
  have hbr := evalMultiWayBranches_append_perm dbCombined dbEnv deltaPrefix mw.branches [[]]
    hComb hScalar.1.1
  have hfilt := hbr.filter (fun lv => Sql.holdsAll dbCombined [lv] mw.joinPreds)
  have hfiltCon :
      (((List.range (2 ^ mw.branches.length)).flatMap fun mask =>
          evalMultiWayBranches dbEnv (maskBranches mw.branches mask deltaPrefix) [[]]).filter
        fun lv => Sql.holdsAll dbCombined [lv] mw.joinPreds) =
      (((List.range (2 ^ mw.branches.length)).flatMap fun mask =>
          evalMultiWayBranches dbEnv (maskBranches mw.branches mask deltaPrefix) [[]]).filter
        fun lv => Sql.holdsAll dbEnv [lv] mw.joinPreds) :=
    List.filter_congr fun lv _ => holdsAll_db_indep dbCombined dbEnv [lv] mw.joinPreds hScalar.1.2
  rw [hfiltCon] at hfilt
  have hmap := hfilt.map (fun lv => Sql.evalItems dbCombined [lv] [lv] mw.outItems)
  have hmapCon :
      ((((List.range (2 ^ mw.branches.length)).flatMap fun mask =>
          evalMultiWayBranches dbEnv (maskBranches mw.branches mask deltaPrefix) [[]]).filter
        fun lv => Sql.holdsAll dbEnv [lv] mw.joinPreds).map
        fun lv => Sql.evalItems dbCombined [lv] [lv] mw.outItems) =
      ((((List.range (2 ^ mw.branches.length)).flatMap fun mask =>
          evalMultiWayBranches dbEnv (maskBranches mw.branches mask deltaPrefix) [[]]).filter
        fun lv => Sql.holdsAll dbEnv [lv] mw.joinPreds).map
        fun lv => Sql.evalItems dbEnv [lv] [lv] mw.outItems) :=
    List.map_congr_left fun lv _ => evalItems_db_indep dbCombined dbEnv [lv] [lv] mw.outItems hScalar.2
  rw [hmapCon, List.filter_flatMap, List.map_flatMap] at hmap
  have hshift : 1 <<< mw.branches.length = 2 ^ mw.branches.length := by
    simp [Nat.shiftLeft_eq]
  have hpos : 0 < 2 ^ mw.branches.length := Nat.pow_pos (by omega)
  have hrange :
      List.range (2 ^ mw.branches.length) =
        0 :: (List.range ((1 <<< mw.branches.length) - 1)).map (· + 1) := by
    have hsucc : (2 ^ mw.branches.length - 1) + 1 = 2 ^ mw.branches.length := by omega
    have h := @List.range_succ_eq_map (2 ^ mw.branches.length - 1)
    rw [hsucc, ← hshift] at h
    rw [← hshift]
    exact h
  have hrhs :
      ((List.range (2 ^ mw.branches.length)).flatMap fun mask =>
        ((evalMultiWayBranches dbEnv (maskBranches mw.branches mask deltaPrefix) [[]]).filter
          fun lv => Sql.holdsAll dbEnv [lv] mw.joinPreds).map
          fun lv => Sql.evalItems dbEnv [lv] [lv] mw.outItems) =
      evalMultiWay dbEnv mw ++
        (multiWayFullDeltaTerms mw deltaPrefix).flatMap (evalMultiWay dbEnv) := by
    rw [hrange, List.flatMap_cons, List.flatMap_map]
    congr 1
    · unfold evalMultiWay
      simp [hDistinct, maskBranches_zero]
    · unfold multiWayFullDeltaTerms
      rw [List.flatMap_map]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro k _
      unfold evalMultiWay multiWayDeltaMaskJoin
      simp [hDistinct]
  rw [← hrhs]
  unfold evalMultiWay
  simp only [hDistinct, Bool.false_eq_true, ↓reduceIte]
  exact hmap

end Semantics

/-! ## `stream.async-lookup` & Flink/MultiWay Bridge -/

/-- Configuration for Flink SQL's `LOOKUP` async/cached dimension-table join hint
(`stream.async-lookup`). -/
structure AsyncLookupConfig where
  table : String
  async : Bool := true
  capacity : Nat := 100
  timeoutMs : Nat := 30000
  cacheType : String := "PARTIAL"
  cacheMaxRows : Nat := 10000
  cacheTtl : String := "10min"
  deriving Repr, DecidableEq

/-- Render the inner Flink SQL `LOOKUP(...)` hint clause (for embedding inside `/*+ ... */`). -/
def renderFlinkAsyncLookupClause (cfg : AsyncLookupConfig) : String :=
  s!"LOOKUP('table'='{cfg.table}', 'async'='{if cfg.async then "true" else "false"}', 'capacity'='{cfg.capacity}', 'timeout'='{cfg.timeoutMs}ms', 'cache'='{cfg.cacheType}', 'max-rows'='{cfg.cacheMaxRows}', 'ttl'='{cfg.cacheTtl}')"

/-- Render Flink SQL's full async lookup hint comment:
`/*+ LOOKUP('table'='...', 'async'='true', 'capacity'='100', 'timeout'='30000ms', 'cache'='PARTIAL', 'max-rows'='10000', 'ttl'='10min') */`. -/
def renderFlinkAsyncLookupHint (cfg : AsyncLookupConfig) : String :=
  s!"/*+ {renderFlinkAsyncLookupClause cfg} */"

/-- Attach Flink SQL `LOOKUP(...)` async lookup hints to `mw.hints` for every non-stream
branch (`isStream = false`, or `tableStreamMeta` kind `.static` / `.versionedTable`). -/
def attachAsyncLookupHints (m : Mapping) (mw : MultiWayJoin) : MultiWayJoin :=
  let lookupHints := mw.branches.filterMap fun b =>
    let kind := (tableStreamMeta m b.table).kind
    if !b.isStream || kind == .static || kind == .versionedTable then
      some (renderFlinkAsyncLookupClause { table := b.table })
    else
      none
  { mw with hints := mw.hints ++ lookupHints }

/-! ## Extractor from `Sql.Select` -/

/-- Whether `e` references only position `pos` at query level `0` (and mentions it at least once). -/
private def isSingleBranchExpr (pos : Nat) (e : Sql.Expr) : Bool :=
  e.allCols none (fun l p _ => l != 0 || p == pos) 0 &&
  !(e.allCols none (fun l p _ => l != 0 || p != pos) 0)

/-- Rewrite `(0, pos, c)` back to `(0, 0, c)` for per-branch filter storage. -/
private def unshiftExprFromPos (pos : Nat) (e : Sql.Expr) : Sql.Expr :=
  e.mapCols none (fun l p c => if l == 0 && p == pos then .col 0 0 c else .col l p c) 0

/-- Recognize a flat N-way (`N ≥ 3`) inner-join `Sql.Select` over base tables, partitioning
single-table predicates into per-branch `MultiWayBranch.filter` and keeping multi-table
predicates in `MultiWayJoin.joinPreds`. -/
def extractMultiWayJoin (m : Mapping) : Sql.Select → Option MultiWayJoin
  | .mk distinct items froms filter none [] 0 none =>
    if froms.length < 3 then none
    else
      match froms.mapM (fun f => match f with | .item (.table t) => some t | _ => none) with
      | none => none
      | some tables =>
        let n := tables.length
        let branches : List MultiWayBranch := tables.mapIdx fun i t =>
          let branchPreds := filter.filter (isSingleBranchExpr i)
          { alias := s!"t{i}"
            table := t
            filter := branchPreds.map (unshiftExprFromPos i)
            isStream := (tableStreamMeta m t).kind != .static }
        let joinPreds := filter.filter fun e =>
          !(List.range n).any fun i => isSingleBranchExpr i e
        some {
          branches := branches
          joinPreds := joinPreds
          outItems := items
          distinct := distinct
          hints := []
        }
  | _ => none

end CypherLean.Materialize
