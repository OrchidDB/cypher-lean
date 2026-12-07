import CypherLean.Sql.Traverse
import CypherLean.Optimize.ExprSimplify

/-!
# Date-Extract Range Rewrite and Generated-Column Substitution Passes

Two verified, semantics-preserving SQL IR optimization passes:

1. **`dateExtractToRange` (`expr.date-extract-range`):** Calcite `DateRangeRules` —
   rewrites calendar extraction equality predicates in predicate positions
   (`WHERE`, `LEFT JOIN ON`, `CASE WHEN` conditions, and inside `AND`/`OR` in
   predicate positions):
   - `EXTRACT(YEAR FROM ts) = y` (as well as `date_part('year', ts) = y`,
     `EXTRACT_YEAR(ts) = y`, `year(ts) = y`, and symmetric `y = ...`) for
     `1 ≤ y ≤ 9998` becomes the half-open range
     `ts >= 'YYYY-01-01' AND ts < '(YYYY+1)-01-01'`.
   - `EXTRACT(YEAR FROM ts) = y AND EXTRACT(MONTH FROM ts) = m` (in either order,
     either as an `AND` expression or as separate `WHERE` conjuncts) for
     `1 ≤ y ≤ 9998` and `1 ≤ m ≤ 12` becomes the tighter half-open month range
     `ts >= 'YYYY-MM-01' AND ts < 'YYYY-MM'-01'` (wrapping month 12 to
     `'(YYYY+1)-01-01'`).
   Proved sound under `DateExtractLaws α`.

2. **`gcSubstitute` (`expr.gc-substitute`):** MySQL generated-column /
   functional-index expression substitution. Given a list of `GeneratedCol`
   definitions `(table, col, expr)` that are valid on `db`
   (`ValidGeneratedCols gcs db`), rewrites matching row-local subexpressions in
   `WHERE`, `GROUP BY`, and `SELECT` items (which also covers `ORDER BY`, since
   `Select.orderBy` references output columns by ordinal) to
   `Expr.col lvl pos gc.col` whenever inner FROM position `pos` scans `gc.table`.
   Proved sound unconditionally under `ValidGeneratedCols gcs db`.
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Pass 1: Date-Extract to Half-Open Range (`expr.date-extract-range`) -/

/-- Zero-pad a natural number to 2 digits (for ISO-8601 months `01`..`12`). -/
private def dgPad2 (n : Nat) : String :=
  if n < 10 then "0" ++ toString n else toString n

/-- Zero-pad a natural number to 4 digits (for ISO-8601 years `0001`..`9999`). -/
private def dgPad4 (n : Nat) : String :=
  if n < 10 then "000" ++ toString n
  else if n < 100 then "00" ++ toString n
  else if n < 1000 then "0" ++ toString n
  else toString n

/-- Lower bound ISO-8601 date string for calendar year `y` (`"YYYY-01-01"`). -/
def dateYearStart (y : Int) : String :=
  dgPad4 y.toNat ++ "-01-01"

/-- Exclusive upper bound ISO-8601 date string for calendar year `y` (`"(YYYY+1)-01-01"`). -/
def dateYearEnd (y : Int) : String :=
  dgPad4 (y + 1).toNat ++ "-01-01"

/-- Lower bound ISO-8601 date string for calendar `(y, m)` (`"YYYY-MM-01"`). -/
def dateYearMonthStart (y m : Int) : String :=
  dgPad4 y.toNat ++ "-" ++ dgPad2 m.toNat ++ "-01"

/-- Exclusive upper bound ISO-8601 date string for calendar `(y, m)`
(`"YYYY-(MM+1)-01"`, or `"(YYYY+1)-01-01"` when `m = 12`). -/
def dateYearMonthEnd (y m : Int) : String :=
  if m == 12 then dgPad4 (y + 1).toNat ++ "-01-01"
  else dgPad4 y.toNat ++ "-" ++ dgPad2 (m + 1).toNat ++ "-01"

/-- Recognizes whether an evaluated `Expr.fn name args` extracts the calendar year
of timestamp/date value `x`. Covers `EXTRACT(YEAR FROM x)`, `date_part('year', x)`,
`EXTRACT_YEAR(x)`, and `year(x)` (case-insensitive). -/
def isYearExtractFn {α : Type} [Scalar α]
    (name : String) (args : List (Option α)) (x : Option α) : Prop :=
  (name = "extract" ∧ ∃ u : String, u.toLower = "year" ∧ args = [Scalar.ofLit (.string u), x]) ∨
  (name = "date_part" ∧ ∃ u : String, u.toLower = "year" ∧ args = [Scalar.ofLit (.string u), x]) ∨
  (name = "EXTRACT_YEAR" ∧ args = [x]) ∨
  (name.toLower = "year" ∧ args = [x])

/-- Recognizes whether an evaluated `Expr.fn name args` extracts the calendar month
of timestamp/date value `x`. Covers `EXTRACT(MONTH FROM x)`, `date_part('month', x)`,
`EXTRACT_MONTH(x)`, and `month(x)` (case-insensitive). -/
def isMonthExtractFn {α : Type} [Scalar α]
    (name : String) (args : List (Option α)) (x : Option α) : Prop :=
  (name = "extract" ∧ ∃ u : String, u.toLower = "month" ∧ args = [Scalar.ofLit (.string u), x]) ∨
  (name = "date_part" ∧ ∃ u : String, u.toLower = "month" ∧ args = [Scalar.ofLit (.string u), x]) ∨
  (name = "EXTRACT_MONTH" ∧ args = [x]) ∨
  (name.toLower = "month" ∧ args = [x])

/-- Semantic laws justifying `expr.date-extract-range` (Calcite `DateRangeRules`):
comparing extracted calendar `YEAR` (and `YEAR` + `MONTH`) against integer
constants is truth-equivalent to half-open ISO-8601 timestamp/date range bounds. -/
structure DateExtractLaws (α : Type) [Scalar α] [DecidableEq α] : Prop where
  year_eq_range : ∀ (name : String) (args : List (Option α)) (x : Option α) (y : Int),
    isYearExtractFn name args x →
    1 ≤ y → y ≤ 9998 →
    isTrue (cmpCell .eq (Scalar.evalFn name args) (Scalar.ofLit (.int y))) =
      (isTrue (cmpCell .ge x (Scalar.ofLit (.string (dateYearStart y)))) &&
       isTrue (cmpCell .lt x (Scalar.ofLit (.string (dateYearEnd y)))))
  yearMonth_eq_range : ∀ (yName mName : String) (yArgs mArgs : List (Option α))
      (x : Option α) (y m : Int),
    isYearExtractFn yName yArgs x →
    isMonthExtractFn mName mArgs x →
    1 ≤ y → y ≤ 9998 → 1 ≤ m → m ≤ 12 →
    (isTrue (cmpCell .eq (Scalar.evalFn yName yArgs) (Scalar.ofLit (.int y))) &&
     isTrue (cmpCell .eq (Scalar.evalFn mName mArgs) (Scalar.ofLit (.int m)))) =
      (isTrue (cmpCell .ge x (Scalar.ofLit (.string (dateYearMonthStart y m)))) &&
       isTrue (cmpCell .lt x (Scalar.ofLit (.string (dateYearMonthEnd y m)))))

private def dgValidYear (y : Int) : Bool := decide (1 ≤ y ∧ y ≤ 9998)
private def dgValidMonth (m : Int) : Bool := decide (1 ≤ m ∧ m ≤ 12)

private def dgMatchYearExtract : Expr → Option Expr
  | .fn name args =>
    match args with
    | [.lit (.string u), ts] =>
      if (name == "extract" || name == "date_part") && u.toLower == "year" then some ts else none
    | [ts] =>
      if name == "EXTRACT_YEAR" || name.toLower == "year" then some ts else none
    | _ => none
  | _ => none

private def dgMatchMonthExtract : Expr → Option Expr
  | .fn name args =>
    match args with
    | [.lit (.string u), ts] =>
      if (name == "extract" || name == "date_part") && u.toLower == "month" then some ts else none
    | [ts] =>
      if name == "EXTRACT_MONTH" || name.toLower == "month" then some ts else none
    | _ => none
  | _ => none

private def dgMatchYearEq : Expr → Option (Expr × Int)
  | .cmp .eq a b =>
    match b with
    | .lit (.int y) =>
      if dgValidYear y then (dgMatchYearExtract a).map (·, y) else none
    | _ =>
      match a with
      | .lit (.int y) =>
        if dgValidYear y then (dgMatchYearExtract b).map (·, y) else none
      | _ => none
  | _ => none

private def dgMatchMonthEq : Expr → Option (Expr × Int)
  | .cmp .eq a b =>
    match b with
    | .lit (.int m) =>
      if dgValidMonth m then (dgMatchMonthExtract a).map (·, m) else none
    | _ =>
      match a with
      | .lit (.int m) =>
        if dgValidMonth m then (dgMatchMonthExtract b).map (·, m) else none
      | _ => none
  | _ => none

/-- Rewrite date-extract equality predicates in predicate position (and recursively
through `AND` / `OR` in predicate position). -/
private def dgDateExtractPred : Expr → Expr
  | .and a b =>
    match dgMatchYearEq a, dgMatchMonthEq b with
    | some (ts1, y), some (ts2, m) =>
      if exprSynEq ts1 ts2 then
        .and (.cmp .ge ts1 (.lit (.string (dateYearMonthStart y m))))
             (.cmp .lt ts1 (.lit (.string (dateYearMonthEnd y m))))
      else .and (dgDateExtractPred a) (dgDateExtractPred b)
    | _, _ =>
      match dgMatchMonthEq a, dgMatchYearEq b with
      | some (ts1, m), some (ts2, y) =>
        if exprSynEq ts1 ts2 then
          .and (.cmp .ge ts2 (.lit (.string (dateYearMonthStart y m))))
               (.cmp .lt ts2 (.lit (.string (dateYearMonthEnd y m))))
        else .and (dgDateExtractPred a) (dgDateExtractPred b)
      | _, _ => .and (dgDateExtractPred a) (dgDateExtractPred b)
  | .or a b => .or (dgDateExtractPred a) (dgDateExtractPred b)
  | e =>
    match dgMatchYearEq e with
    | some (ts, y) =>
      .and (.cmp .ge ts (.lit (.string (dateYearStart y))))
           (.cmp .lt ts (.lit (.string (dateYearEnd y))))
    | none => e

private def dgTakeMonthEq (ts : Expr) : List Expr → Option (Int × List Expr)
  | [] => none
  | e :: rest =>
    match dgMatchMonthEq e with
    | some (ts', m) =>
      if exprSynEq ts ts' then some (m, rest)
      else (dgTakeMonthEq ts rest).map fun (m', r') => (m', e :: r')
    | none => (dgTakeMonthEq ts rest).map fun (m', r') => (m', e :: r')

private def dgTakeYearEq (ts : Expr) : List Expr → Option (Int × List Expr)
  | [] => none
  | e :: rest =>
    match dgMatchYearEq e with
    | some (ts', y) =>
      if exprSynEq ts ts' then some (y, rest)
      else (dgTakeYearEq ts rest).map fun (y', r') => (y', e :: r')
    | none => (dgTakeYearEq ts rest).map fun (y', r') => (y', e :: r')

private theorem dgTakeMonthEq_length_le (ts : Expr) :
    ∀ (fs : List Expr) (m : Int) (rest' : List Expr),
      dgTakeMonthEq ts fs = some (m, rest') → rest'.length ≤ fs.length
  | [], _, _, h => by simp [dgTakeMonthEq] at h
  | e :: rest, m, rest', h => by
    simp only [dgTakeMonthEq] at h
    cases hm : dgMatchMonthEq e with
    | none =>
      rw [hm] at h
      cases ht : dgTakeMonthEq ts rest with
      | none => rw [ht] at h; cases h
      | some p =>
        rw [ht] at h
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact Nat.succ_le_succ (dgTakeMonthEq_length_le ts rest p.1 p.2 ht)
    | some p =>
      rw [hm] at h
      by_cases heq : exprSynEq ts p.1 = true
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact Nat.le_succ _
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        cases ht : dgTakeMonthEq ts rest with
        | none => rw [ht] at h; cases h
        | some q =>
          rw [ht] at h
          simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact Nat.succ_le_succ (dgTakeMonthEq_length_le ts rest q.1 q.2 ht)

private theorem dgTakeYearEq_length_le (ts : Expr) :
    ∀ (fs : List Expr) (y : Int) (rest' : List Expr),
      dgTakeYearEq ts fs = some (y, rest') → rest'.length ≤ fs.length
  | [], _, _, h => by simp [dgTakeYearEq] at h
  | e :: rest, y, rest', h => by
    simp only [dgTakeYearEq] at h
    cases hy : dgMatchYearEq e with
    | none =>
      rw [hy] at h
      cases ht : dgTakeYearEq ts rest with
      | none => rw [ht] at h; cases h
      | some p =>
        rw [ht] at h
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact Nat.succ_le_succ (dgTakeYearEq_length_le ts rest p.1 p.2 ht)
    | some p =>
      rw [hy] at h
      by_cases heq : exprSynEq ts p.1 = true
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact Nat.le_succ _
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        cases ht : dgTakeYearEq ts rest with
        | none => rw [ht] at h; cases h
        | some q =>
          rw [ht] at h
          simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact Nat.succ_le_succ (dgTakeYearEq_length_le ts rest q.1 q.2 ht)

/-- Rewrite a `WHERE` filter list, pairing matching `YEAR` and `MONTH` equality
conjuncts into a single half-open month range and rewriting all other date-extract
predicates. -/
private def dgPairFilter : List Expr → List Expr
  | [] => []
  | e :: rest =>
    match dgMatchYearEq e with
    | some (ts, y) =>
      match htm : dgTakeMonthEq ts rest with
      | some (m, rest') =>
        have : rest'.length < (e :: rest).length :=
          Nat.lt_succ_of_le (dgTakeMonthEq_length_le ts rest m rest' htm)
        .and (.cmp .ge ts (.lit (.string (dateYearMonthStart y m))))
             (.cmp .lt ts (.lit (.string (dateYearMonthEnd y m)))) :: dgPairFilter rest'
      | none => dgDateExtractPred e :: dgPairFilter rest
    | none =>
      match dgMatchMonthEq e with
      | some (ts, m) =>
        match hty : dgTakeYearEq ts rest with
        | some (y, rest') =>
          have : rest'.length < (e :: rest).length :=
            Nat.lt_succ_of_le (dgTakeYearEq_length_le ts rest y rest' hty)
          .and (.cmp .ge ts (.lit (.string (dateYearMonthStart y m))))
               (.cmp .lt ts (.lit (.string (dateYearMonthEnd y m)))) :: dgPairFilter rest'
        | none => dgDateExtractPred e :: dgPairFilter rest
      | none => dgDateExtractPred e :: dgPairFilter rest
termination_by l => l.length

mutual
private def dgDateExtractExpr : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (dgDateExtractExpr a) (dgDateExtractExpr b)
  | .arith op a b => .arith op (dgDateExtractExpr a) (dgDateExtractExpr b)
  | .and a b => .and (dgDateExtractExpr a) (dgDateExtractExpr b)
  | .or a b => .or (dgDateExtractExpr a) (dgDateExtractExpr b)
  | .not a => .not (dgDateExtractExpr a)
  | .isNull a => .isNull (dgDateExtractExpr a)
  | .isNotNull a => .isNotNull (dgDateExtractExpr a)
  | .caseWhen arms d => .caseWhen (dgDateExtractArms arms) (dgDateExtractExpr d)
  | .size a => .size (dgDateExtractExpr a)
  | .abs a => .abs (dgDateExtractExpr a)
  | .strPred op a b => .strPred op (dgDateExtractExpr a) (dgDateExtractExpr b)
  | .fn name xs => .fn name (dgDateExtractExprs xs)
  | .agg fn a => .agg fn (dgDateExtractExpr a)
  | .exists q => .exists (dgDateExtractSelect q)
  | .sub q => .sub (dgDateExtractSelect q)
  | .array xs => .array (dgDateExtractExprs xs)

private def dgDateExtractArms : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (dgDateExtractPred (dgDateExtractExpr c), dgDateExtractExpr v) :: dgDateExtractArms rest

private def dgDateExtractExprs : List Expr → List Expr
  | [] => []
  | e :: rest => dgDateExtractExpr e :: dgDateExtractExprs rest

private def dgDateExtractExprLists : List (List Expr) → List (List Expr)
  | [] => []
  | xs :: rest => dgDateExtractExprs xs :: dgDateExtractExprLists rest

private def dgDateExtractNamedExprs : List (String × Expr) → List (String × Expr)
  | [] => []
  | (n, e) :: rest => (n, dgDateExtractExpr e) :: dgDateExtractNamedExprs rest

private def dgDateExtractKeyFilters : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (idx, e) :: rest => (idx, dgDateExtractExpr e) :: dgDateExtractKeyFilters rest

private def dgDateExtractItems : List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (dgDateExtractExpr e, n) :: dgDateExtractItems rest

private def dgDateExtractItem : Item → Item
  | .table n => .table n
  | .windowAgg tbl pc wf wa => .windowAgg tbl pc wf wa
  | .derived q => .derived (dgDateExtractSelect q)
  | .lateral q => .lateral (dgDateExtractSelect q)
  | .unnest e => .unnest (dgDateExtractExpr e)
  | .reach et near far tt tk sk => .reach et near far tt tk (dgDateExtractExprs sk)
  | .minDepthReach et near far tt tk sk => .minDepthReach et near far tt tk (dgDateExtractExprs sk)
  | .recTrail et near far eid tt tk tc md sk sc prior kf =>
    .recTrail et near far eid tt tk tc md
      (dgDateExtractExprs sk) (dgDateExtractNamedExprs sc)
      (dgDateExtractExprLists prior) (dgDateExtractKeyFilters kf)
  | .magicRecTrail seed et near far eid tt tk tc md kf =>
    .magicRecTrail (dgDateExtractSelect seed) et near far eid tt tk tc md (dgDateExtractKeyFilters kf)

private def dgDateExtractItemList : List Item → List Item
  | [] => []
  | i :: rest => dgDateExtractItem i :: dgDateExtractItemList rest

private def dgDateExtractFroms : List From → List From
  | [] => []
  | .item i :: rest => .item (dgDateExtractItem i) :: dgDateExtractFroms rest
  | .leftJoin is on :: rest =>
    .leftJoin (dgDateExtractItemList is) (dgDateExtractPred (dgDateExtractExpr on)) ::
      dgDateExtractFroms rest

private def dgDateExtractOptExprs : Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (dgDateExtractExprs ks)

private def dgDateExtractSelect : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d (dgDateExtractItems items) (dgDateExtractFroms froms)
      (dgPairFilter (dgDateExtractExprs filter)) (dgDateExtractOptExprs grp) ord off lim
  | .unionAll names a b => .unionAll names (dgDateExtractSelect a) (dgDateExtractSelect b)
end

/-- `expr.date-extract-range`: rewrite `EXTRACT(YEAR ...)` (and paired
`EXTRACT(MONTH ...)`) equality predicates into half-open ISO-8601 date ranges. -/
def dateExtractToRange (q : Query) : Query := dgDateExtractSelect q

private theorem dgDateExtractItems_names :
    ∀ its : List (Expr × String), (dgDateExtractItems its).map Prod.snd = its.map Prod.snd
  | [] => by simp [dgDateExtractItems]
  | (_, _) :: rest => by simp [dgDateExtractItems, dgDateExtractItems_names rest]

private theorem dgDateExtractItemList_map_nullRow {α : Type} :
    ∀ is : List Item,
      (dgDateExtractItemList is).map (fun _ => nullRow (α := α)) =
        is.map (fun _ => nullRow (α := α))
  | [] => by simp [dgDateExtractItemList]
  | _ :: rest => by simp [dgDateExtractItemList, dgDateExtractItemList_map_nullRow rest]

theorem dateExtractToRange_outputNames :
    ∀ q : Query, (dateExtractToRange q).outputNames = q.outputNames
  | .mk .. => by simp [dateExtractToRange, dgDateExtractSelect, Select.outputNames, dgDateExtractItems_names]
  | .unionAll .. => by simp [dateExtractToRange, dgDateExtractSelect, Select.outputNames]

section DateExtractSound
variable {α : Type} [Scalar α] [DecidableEq α]

omit [DecidableEq α] in
private theorem dgIsTrue_andCell (a b : Option α) :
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

omit [DecidableEq α] in
private theorem dgIsTrue_orCell (a b : Option α) :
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

private theorem dgMatchYearExtract_spec (db : Tables α) (S : Stack α) (grp : List (Level α))
    {e ts : Expr} (h : dgMatchYearExtract e = some ts) :
    ∃ (name : String) (args : List (Option α)),
      evalExpr db S grp e = Scalar.evalFn name args ∧
      isYearExtractFn name args (evalExpr db S grp ts) := by
  cases e with
  | fn name xs =>
    cases xs with
    | nil => simp [dgMatchYearExtract] at h
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [dgMatchYearExtract] at h
        split at h
        · rename_i hcond
          simp only [Option.some.injEq] at h
          subst h
          simp only [Bool.or_eq_true, beq_iff_eq] at hcond
          rcases hcond with rfl | hlow
          · exact ⟨"EXTRACT_YEAR", [evalExpr db S grp a], rfl,
              Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          · exact ⟨name, [evalExpr db S grp a], rfl,
              Or.inr (Or.inr (Or.inr ⟨hlow, rfl⟩))⟩
        · simp at h
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          cases a with
          | lit v =>
            cases v with
            | string u =>
              simp only [dgMatchYearExtract] at h
              split at h
              · rename_i hcond
                simp only [Option.some.injEq] at h
                subst h
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨rfl | rfl, hlow⟩
                · exact ⟨"extract", [Scalar.ofLit (.string u), evalExpr db S grp b], rfl,
                    Or.inl ⟨rfl, u, hlow, rfl⟩⟩
                · exact ⟨"date_part", [Scalar.ofLit (.string u), evalExpr db S grp b], rfl,
                    Or.inr (Or.inl ⟨rfl, u, hlow, rfl⟩)⟩
              · simp at h
            | _ => simp [dgMatchYearExtract] at h
          | _ => simp [dgMatchYearExtract] at h
        | cons _ _ => simp [dgMatchYearExtract] at h
  | _ => simp [dgMatchYearExtract] at h

private theorem dgMatchMonthExtract_spec (db : Tables α) (S : Stack α) (grp : List (Level α))
    {e ts : Expr} (h : dgMatchMonthExtract e = some ts) :
    ∃ (name : String) (args : List (Option α)),
      evalExpr db S grp e = Scalar.evalFn name args ∧
      isMonthExtractFn name args (evalExpr db S grp ts) := by
  cases e with
  | fn name xs =>
    cases xs with
    | nil => simp [dgMatchMonthExtract] at h
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [dgMatchMonthExtract] at h
        split at h
        · rename_i hcond
          simp only [Option.some.injEq] at h
          subst h
          simp only [Bool.or_eq_true, beq_iff_eq] at hcond
          rcases hcond with rfl | hlow
          · exact ⟨"EXTRACT_MONTH", [evalExpr db S grp a], rfl,
              Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          · exact ⟨name, [evalExpr db S grp a], rfl,
              Or.inr (Or.inr (Or.inr ⟨hlow, rfl⟩))⟩
        · simp at h
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          cases a with
          | lit v =>
            cases v with
            | string u =>
              simp only [dgMatchMonthExtract] at h
              split at h
              · rename_i hcond
                simp only [Option.some.injEq] at h
                subst h
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨rfl | rfl, hlow⟩
                · exact ⟨"extract", [Scalar.ofLit (.string u), evalExpr db S grp b], rfl,
                    Or.inl ⟨rfl, u, hlow, rfl⟩⟩
                · exact ⟨"date_part", [Scalar.ofLit (.string u), evalExpr db S grp b], rfl,
                    Or.inr (Or.inl ⟨rfl, u, hlow, rfl⟩)⟩
              · simp at h
            | _ => simp [dgMatchMonthExtract] at h
          | _ => simp [dgMatchMonthExtract] at h
        | cons _ _ => simp [dgMatchMonthExtract] at h
  | _ => simp [dgMatchMonthExtract] at h

private theorem dgMatchYearEq_spec (db : Tables α) (S : Stack α) (grp : List (Level α))
    {e ts : Expr} {y : Int} (h : dgMatchYearEq e = some (ts, y)) :
    1 ≤ y ∧ y ≤ 9998 ∧
    ∃ (name : String) (args : List (Option α)),
      isYearExtractFn name args (evalExpr db S grp ts) ∧
      isTrue (evalExpr db S grp e) =
        isTrue (cmpCell .eq (Scalar.evalFn name args) (Scalar.ofLit (.int y))) := by
  cases e with
  | cmp op a b =>
    cases op with
    | eq =>
      simp only [dgMatchYearEq] at h
      split at h
      · rename_i y'
        split at h
        · rename_i hvy
          cases hye : dgMatchYearExtract a with
          | none => rw [hye] at h; cases h
          | some ts' =>
            rw [hye] at h
            simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ⟨h1, h2⟩ := of_decide_eq_true hvy
            have ⟨name, args, hev, his⟩ := dgMatchYearExtract_spec db S grp hye
            exact ⟨h1, h2, name, args, his, by simp [evalExpr, hev]⟩
        · simp at h
      · split at h
        · rename_i y'
          split at h
          · rename_i hvy
            cases hye : dgMatchYearExtract b with
            | none => rw [hye] at h; cases h
            | some ts' =>
              rw [hye] at h
              simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨h1, h2⟩ := of_decide_eq_true hvy
              have ⟨name, args, hev, his⟩ := dgMatchYearExtract_spec db S grp hye
              exact ⟨h1, h2, name, args, his, by
                simp only [evalExpr, hev]
                rw [cmpCell_eq_comm]⟩
          · simp at h
        · simp at h
    | _ => simp [dgMatchYearEq] at h
  | _ => simp [dgMatchYearEq] at h

private theorem dgMatchMonthEq_spec (db : Tables α) (S : Stack α) (grp : List (Level α))
    {e ts : Expr} {m : Int} (h : dgMatchMonthEq e = some (ts, m)) :
    1 ≤ m ∧ m ≤ 12 ∧
    ∃ (name : String) (args : List (Option α)),
      isMonthExtractFn name args (evalExpr db S grp ts) ∧
      isTrue (evalExpr db S grp e) =
        isTrue (cmpCell .eq (Scalar.evalFn name args) (Scalar.ofLit (.int m))) := by
  cases e with
  | cmp op a b =>
    cases op with
    | eq =>
      simp only [dgMatchMonthEq] at h
      split at h
      · rename_i m'
        split at h
        · rename_i hvm
          cases hme : dgMatchMonthExtract a with
          | none => rw [hme] at h; cases h
          | some ts' =>
            rw [hme] at h
            simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ⟨h1, h2⟩ := of_decide_eq_true hvm
            have ⟨name, args, hev, his⟩ := dgMatchMonthExtract_spec db S grp hme
            exact ⟨h1, h2, name, args, his, by simp [evalExpr, hev]⟩
        · simp at h
      · split at h
        · rename_i m'
          split at h
          · rename_i hvm
            cases hme : dgMatchMonthExtract b with
            | none => rw [hme] at h; cases h
            | some ts' =>
              rw [hme] at h
              simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ⟨h1, h2⟩ := of_decide_eq_true hvm
              have ⟨name, args, hev, his⟩ := dgMatchMonthExtract_spec db S grp hme
              exact ⟨h1, h2, name, args, his, by
                simp only [evalExpr, hev]
                rw [cmpCell_eq_comm]⟩
          · simp at h
        · simp at h
    | _ => simp [dgMatchMonthEq] at h
  | _ => simp [dgMatchMonthEq] at h

private theorem dgIsTrue_evalExpr_dateExtractPred (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, isTrue (evalExpr db S grp (dgDateExtractPred e)) = isTrue (evalExpr db S grp e)
  | .and a b => by
    simp only [dgDateExtractPred]
    cases hya : dgMatchYearEq a with
    | some p =>
      rcases p with ⟨ts1, y⟩
      cases hmb : dgMatchMonthEq b with
      | some q =>
        rcases q with ⟨ts2, m⟩
        by_cases heq : exprSynEq ts1 ts2 = true
        · simp only [heq, ↓reduceIte, evalExpr, dgIsTrue_andCell]
          have hts : ts1 = ts2 := exprSynEq_eq _ _ heq
          subst hts
          have ⟨hy1, hy2, yName, yArgs, hyis, hyev⟩ := dgMatchYearEq_spec db S grp hya
          have ⟨hm1, hm2, mName, mArgs, hmis, hmev⟩ := dgMatchMonthEq_spec db S grp hmb
          rw [hyev, hmev]
          exact (h.yearMonth_eq_range yName mName yArgs mArgs (evalExpr db S grp ts1)
            y m hyis hmis hy1 hy2 hm1 hm2).symm
        · simp only [heq, Bool.false_eq_true, ↓reduceIte, evalExpr, dgIsTrue_andCell,
            dgIsTrue_evalExpr_dateExtractPred h db S grp a,
            dgIsTrue_evalExpr_dateExtractPred h db S grp b]
      | none =>
        cases hma : dgMatchMonthEq a with
        | none =>
          simp only [evalExpr, dgIsTrue_andCell,
            dgIsTrue_evalExpr_dateExtractPred h db S grp a,
            dgIsTrue_evalExpr_dateExtractPred h db S grp b]
        | some q =>
          rcases q with ⟨ts1', m⟩
          cases hyb : dgMatchYearEq b with
          | none =>
            simp only [evalExpr, dgIsTrue_andCell,
              dgIsTrue_evalExpr_dateExtractPred h db S grp a,
              dgIsTrue_evalExpr_dateExtractPred h db S grp b]
          | some r =>
            rcases r with ⟨ts2', y'⟩
            by_cases heq : exprSynEq ts1' ts2' = true
            · simp only [heq, ↓reduceIte, evalExpr, dgIsTrue_andCell]
              have hts : ts1' = ts2' := exprSynEq_eq _ _ heq
              subst hts
              have ⟨hm1, hm2, mName, mArgs, hmis, hmev⟩ := dgMatchMonthEq_spec db S grp hma
              have ⟨hy1, hy2, yName, yArgs, hyis, hyev⟩ := dgMatchYearEq_spec db S grp hyb
              rw [hmev, hyev, Bool.and_comm (isTrue (cmpCell .eq (Scalar.evalFn mName mArgs) _))]
              exact (h.yearMonth_eq_range yName mName yArgs mArgs (evalExpr db S grp ts1')
                y' m hyis hmis hy1 hy2 hm1 hm2).symm
            · simp only [heq, Bool.false_eq_true, ↓reduceIte, evalExpr, dgIsTrue_andCell,
                dgIsTrue_evalExpr_dateExtractPred h db S grp a,
                dgIsTrue_evalExpr_dateExtractPred h db S grp b]
    | none =>
      cases hma : dgMatchMonthEq a with
      | none =>
        simp only [evalExpr, dgIsTrue_andCell,
          dgIsTrue_evalExpr_dateExtractPred h db S grp a,
          dgIsTrue_evalExpr_dateExtractPred h db S grp b]
      | some q =>
        rcases q with ⟨ts1', m⟩
        cases hyb : dgMatchYearEq b with
        | none =>
          simp only [evalExpr, dgIsTrue_andCell,
            dgIsTrue_evalExpr_dateExtractPred h db S grp a,
            dgIsTrue_evalExpr_dateExtractPred h db S grp b]
        | some r =>
          rcases r with ⟨ts2', y'⟩
          by_cases heq : exprSynEq ts1' ts2' = true
          · simp only [heq, ↓reduceIte, evalExpr, dgIsTrue_andCell]
            have hts : ts1' = ts2' := exprSynEq_eq _ _ heq
            subst hts
            have ⟨hm1, hm2, mName, mArgs, hmis, hmev⟩ := dgMatchMonthEq_spec db S grp hma
            have ⟨hy1, hy2, yName, yArgs, hyis, hyev⟩ := dgMatchYearEq_spec db S grp hyb
            rw [hmev, hyev, Bool.and_comm (isTrue (cmpCell .eq (Scalar.evalFn mName mArgs) _))]
            exact (h.yearMonth_eq_range yName mName yArgs mArgs (evalExpr db S grp ts1')
              y' m hyis hmis hy1 hy2 hm1 hm2).symm
          · simp only [heq, Bool.false_eq_true, ↓reduceIte, evalExpr, dgIsTrue_andCell,
              dgIsTrue_evalExpr_dateExtractPred h db S grp a,
              dgIsTrue_evalExpr_dateExtractPred h db S grp b]
  | .or a b => by
    simp only [dgDateExtractPred, evalExpr, dgIsTrue_orCell,
      dgIsTrue_evalExpr_dateExtractPred h db S grp a,
      dgIsTrue_evalExpr_dateExtractPred h db S grp b]
  | .cmp op a b => by
    simp only [dgDateExtractPred]
    cases hye : dgMatchYearEq (.cmp op a b) with
    | none => rfl
    | some p =>
      rcases p with ⟨ts, y⟩
      have ⟨hy1, hy2, name, args, his, hev⟩ := dgMatchYearEq_spec db S grp hye
      rw [hev]
      simp only [evalExpr, dgIsTrue_andCell]
      exact (h.year_eq_range name args (evalExpr db S grp ts) y his hy1 hy2).symm
  | .col .. | .lit _ | .countStar | .arith .. | .not _
  | .isNull _ | .isNotNull _ | .caseWhen .. | .size _ | .abs _
  | .strPred .. | .fn .. | .agg .. | .exists _ | .sub _ | .array _ => rfl

private theorem dgTakeMonthEq_holdsAll (db : Tables α) (S : Stack α) (ts : Expr) :
    ∀ (fs : List Expr) (m : Int) (rest' : List Expr),
      dgTakeMonthEq ts fs = some (m, rest') →
      1 ≤ m ∧ m ≤ 12 ∧
      ∃ (mName : String) (mArgs : List (Option α)),
        isMonthExtractFn mName mArgs (evalExpr db S [] ts) ∧
        holdsAll db S fs =
          (isTrue (cmpCell .eq (Scalar.evalFn mName mArgs) (Scalar.ofLit (.int m))) &&
           holdsAll db S rest')
  | [], _, _, h => by simp [dgTakeMonthEq] at h
  | e :: rest, m, rest', h => by
    simp only [dgTakeMonthEq] at h
    cases hm : dgMatchMonthEq e with
    | none =>
      rw [hm] at h
      cases ht : dgTakeMonthEq ts rest with
      | none => rw [ht] at h; cases h
      | some p =>
        rw [ht] at h
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hm1, hm2, mName, mArgs, hmis, hholds⟩ :=
          dgTakeMonthEq_holdsAll db S ts rest p.1 p.2 ht
        refine ⟨hm1, hm2, mName, mArgs, hmis, ?_⟩
        simp only [holdsAll, hholds]
        rw [Bool.and_left_comm]
    | some p =>
      rw [hm] at h
      by_cases heq : exprSynEq ts p.1 = true
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hts : ts = p.1 := exprSynEq_eq _ _ heq
        subst hts
        have ⟨hm1, hm2, mName, mArgs, hmis, hmev⟩ := dgMatchMonthEq_spec db S [] hm
        exact ⟨hm1, hm2, mName, mArgs, hmis, by simp [holdsAll, hmev]⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        cases ht : dgTakeMonthEq ts rest with
        | none => rw [ht] at h; cases h
        | some q =>
          rw [ht] at h
          simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ⟨hm1, hm2, mName, mArgs, hmis, hholds⟩ :=
            dgTakeMonthEq_holdsAll db S ts rest q.1 q.2 ht
          refine ⟨hm1, hm2, mName, mArgs, hmis, ?_⟩
          simp only [holdsAll, hholds]
          rw [Bool.and_left_comm]

private theorem dgTakeYearEq_holdsAll (db : Tables α) (S : Stack α) (ts : Expr) :
    ∀ (fs : List Expr) (y : Int) (rest' : List Expr),
      dgTakeYearEq ts fs = some (y, rest') →
      1 ≤ y ∧ y ≤ 9998 ∧
      ∃ (yName : String) (yArgs : List (Option α)),
        isYearExtractFn yName yArgs (evalExpr db S [] ts) ∧
        holdsAll db S fs =
          (isTrue (cmpCell .eq (Scalar.evalFn yName yArgs) (Scalar.ofLit (.int y))) &&
           holdsAll db S rest')
  | [], _, _, h => by simp [dgTakeYearEq] at h
  | e :: rest, y, rest', h => by
    simp only [dgTakeYearEq] at h
    cases hy : dgMatchYearEq e with
    | none =>
      rw [hy] at h
      cases ht : dgTakeYearEq ts rest with
      | none => rw [ht] at h; cases h
      | some p =>
        rw [ht] at h
        simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hy1, hy2, yName, yArgs, hyis, hholds⟩ :=
          dgTakeYearEq_holdsAll db S ts rest p.1 p.2 ht
        refine ⟨hy1, hy2, yName, yArgs, hyis, ?_⟩
        simp only [holdsAll, hholds]
        rw [Bool.and_left_comm]
    | some p =>
      rw [hy] at h
      by_cases heq : exprSynEq ts p.1 = true
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hts : ts = p.1 := exprSynEq_eq _ _ heq
        subst hts
        have ⟨hy1, hy2, yName, yArgs, hyis, hyev⟩ := dgMatchYearEq_spec db S [] hy
        exact ⟨hy1, hy2, yName, yArgs, hyis, by simp [holdsAll, hyev]⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        cases ht : dgTakeYearEq ts rest with
        | none => rw [ht] at h; cases h
        | some q =>
          rw [ht] at h
          simp only [Option.map, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ⟨hy1, hy2, yName, yArgs, hyis, hholds⟩ :=
            dgTakeYearEq_holdsAll db S ts rest q.1 q.2 ht
          refine ⟨hy1, hy2, yName, yArgs, hyis, ?_⟩
          simp only [holdsAll, hholds]
          rw [Bool.and_left_comm]

private theorem dgHoldsAll_pairFilter (h : DateExtractLaws α) (db : Tables α) (S : Stack α) :
    ∀ fs : List Expr, holdsAll db S (dgPairFilter fs) = holdsAll db S fs
  | [] => by rw [dgPairFilter]
  | e :: rest => by
    rw [dgPairFilter]
    cases hye : dgMatchYearEq e with
    | some p =>
      rcases p with ⟨ts, y⟩
      simp only
      split
      · rename_i m rest' htm
        have _ : rest'.length < (e :: rest).length :=
          Nat.lt_succ_of_le (dgTakeMonthEq_length_le ts rest m rest' htm)
        simp only [holdsAll, evalExpr, dgIsTrue_andCell, dgHoldsAll_pairFilter h db S rest']
        have ⟨hy1, hy2, yName, yArgs, hyis, hyev⟩ := dgMatchYearEq_spec db S [] hye
        have ⟨hm1, hm2, mName, mArgs, hmis, hholds⟩ := dgTakeMonthEq_holdsAll db S ts rest m rest' htm
        rw [hyev, hholds, ← Bool.and_assoc]
        exact congrArg (· && holdsAll db S rest')
          (h.yearMonth_eq_range yName mName yArgs mArgs (evalExpr db S [] ts)
            y m hyis hmis hy1 hy2 hm1 hm2).symm
      · simp only [holdsAll, dgIsTrue_evalExpr_dateExtractPred h db S [] e,
          dgHoldsAll_pairFilter h db S rest]
    | none =>
      cases hme : dgMatchMonthEq e with
      | some p =>
        rcases p with ⟨ts, m⟩
        simp only
        split
        · rename_i y rest' hty
          have _ : rest'.length < (e :: rest).length :=
            Nat.lt_succ_of_le (dgTakeYearEq_length_le ts rest y rest' hty)
          simp only [holdsAll, evalExpr, dgIsTrue_andCell, dgHoldsAll_pairFilter h db S rest']
          have ⟨hm1, hm2, mName, mArgs, hmis, hmev⟩ := dgMatchMonthEq_spec db S [] hme
          have ⟨hy1, hy2, yName, yArgs, hyis, hholds⟩ := dgTakeYearEq_holdsAll db S ts rest y rest' hty
          rw [hmev, hholds, ← Bool.and_assoc, Bool.and_comm (isTrue (cmpCell .eq (Scalar.evalFn mName mArgs) _))]
          exact congrArg (· && holdsAll db S rest')
            (h.yearMonth_eq_range yName mName yArgs mArgs (evalExpr db S [] ts)
              y m hyis hmis hy1 hy2 hm1 hm2).symm
        · simp only [holdsAll, dgIsTrue_evalExpr_dateExtractPred h db S [] e,
            dgHoldsAll_pairFilter h db S rest]
      | none =>
        simp only [holdsAll, dgIsTrue_evalExpr_dateExtractPred h db S [] e,
          dgHoldsAll_pairFilter h db S rest]
termination_by fs => fs.length

mutual
private theorem dgEvalExpr_dateExtract (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ e : Expr, evalExpr db S grp (dgDateExtractExpr e) = evalExpr db S grp e
  | .col .. | .lit _ | .countStar => rfl
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [dgDateExtractExpr, evalExpr,
      dgEvalExpr_dateExtract h db S grp a, dgEvalExpr_dateExtract h db S grp b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [dgDateExtractExpr, evalExpr, dgEvalExpr_dateExtract h db S grp a]
  | .caseWhen arms d => by
    simp only [dgDateExtractExpr, evalExpr, dgEvalExpr_dateExtract h db S grp d]
    exact dgCaseCell_dateExtractArms h db S grp arms (evalExpr db S grp d)
  | .fn _ xs | .array xs => by
    simp only [dgDateExtractExpr, evalExpr, dgEvalValues_dateExtract h db S grp xs]
  | .agg fn a => by
    simp only [dgDateExtractExpr, evalExpr]
    congr 1
    exact List.map_congr_left fun lv _ => dgEvalExpr_dateExtract h db (S.dropLast ++ [lv]) [] a
  | .exists q => by
    simp only [dgDateExtractExpr, evalExpr, dgEvalSelect_dateExtract h db S q]
  | .sub q => by
    simp only [dgDateExtractExpr, evalExpr, dgEvalSelect_dateExtract h db S q]

private theorem dgCaseCell_dateExtractArms (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ (arms : List (Expr × Expr)) (d : Option α),
      caseCell (evalArms db S grp (dgDateExtractArms arms)) d = caseCell (evalArms db S grp arms) d
  | [], _ => rfl
  | (c, v) :: rest, d => by
    simp only [dgDateExtractArms, evalArms, caseCell,
      dgIsTrue_evalExpr_dateExtractPred h db S grp (dgDateExtractExpr c),
      dgEvalExpr_dateExtract h db S grp c,
      dgEvalExpr_dateExtract h db S grp v,
      dgCaseCell_dateExtractArms h db S grp rest d]

private theorem dgEvalValues_dateExtract (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List Expr, evalValues db S grp (dgDateExtractExprs xs) = evalValues db S grp xs
  | [] => rfl
  | e :: rest => by
    simp only [dgDateExtractExprs, evalValues,
      dgEvalExpr_dateExtract h db S grp e, dgEvalValues_dateExtract h db S grp rest]

private theorem dgEvalValueLists_dateExtract (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xss : List (List Expr),
      evalValueLists db S grp (dgDateExtractExprLists xss) = evalValueLists db S grp xss
  | [] => by simp [dgDateExtractExprLists]
  | xs :: rest => by
    simp only [dgDateExtractExprLists, evalValueLists,
      dgEvalValues_dateExtract h db S grp xs, dgEvalValueLists_dateExtract h db S grp rest]

private theorem dgEvalNamedExprs_dateExtract (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ xs : List (String × Expr),
      evalNamedExprs db S grp (dgDateExtractNamedExprs xs) = evalNamedExprs db S grp xs
  | [] => by simp [dgDateExtractNamedExprs]
  | (_, e) :: rest => by
    simp only [dgDateExtractNamedExprs, evalNamedExprs,
      dgEvalExpr_dateExtract h db S grp e, dgEvalNamedExprs_dateExtract h db S grp rest]

private theorem dgEvalKeyFilters_dateExtract (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ kf : List (Nat × Expr),
      evalKeyFilters db S grp (dgDateExtractKeyFilters kf) = evalKeyFilters db S grp kf
  | [] => by simp [dgDateExtractKeyFilters]
  | (_, e) :: rest => by
    simp only [dgDateExtractKeyFilters, evalKeyFilters,
      dgEvalExpr_dateExtract h db S grp e, dgEvalKeyFilters_dateExtract h db S grp rest]

private theorem dgEvalItems_dateExtract (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) (grp : List (Level α)) :
    ∀ its : List (Expr × String),
      evalItems db S grp (dgDateExtractItems its) = evalItems db S grp its
  | [] => by simp [dgDateExtractItems]
  | (e, _) :: rest => by
    simp only [dgDateExtractItems, evalItems,
      dgEvalExpr_dateExtract h db S grp e, dgEvalItems_dateExtract h db S grp rest]

private theorem dgEvalItem_dateExtract (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) (cur : Level α) :
    ∀ it : Item, evalItem db S cur (dgDateExtractItem it) = evalItem db S cur it
  | .table _ | .windowAgg .. => by simp [dgDateExtractItem]
  | .derived q => by simp only [dgDateExtractItem, evalItem, dgEvalSelect_dateExtract h db S q]
  | .lateral q => by simp only [dgDateExtractItem, evalItem, dgEvalSelect_dateExtract h db (S ++ [cur]) q]
  | .unnest e => by simp only [dgDateExtractItem, evalItem, dgEvalExpr_dateExtract h db (S ++ [cur]) [] e]
  | .reach _ _ _ _ _ sk => by simp only [dgDateExtractItem, evalItem, dgEvalValues_dateExtract h db (S ++ [cur]) [] sk]
  | .minDepthReach _ _ _ _ _ sk => by simp only [dgDateExtractItem, evalItem, dgEvalValues_dateExtract h db (S ++ [cur]) [] sk]
  | .recTrail _ _ _ _ _ _ _ _ sk sc prior kf => by
    simp only [dgDateExtractItem, evalItem,
      dgEvalValues_dateExtract h db (S ++ [cur]) [] sk,
      dgEvalNamedExprs_dateExtract h db (S ++ [cur]) [] sc,
      dgEvalValueLists_dateExtract h db (S ++ [cur]) [] prior,
      dgEvalKeyFilters_dateExtract h db (S ++ [cur]) [] kf]
  | .magicRecTrail seed _ _ _ _ _ _ _ _ kf => by
    simp only [dgDateExtractItem, evalItem,
      dgEvalSelect_dateExtract h db S seed,
      dgEvalKeyFilters_dateExtract h db S [] kf]

private theorem dgCrossItems_dateExtract (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)),
      crossItems db S (dgDateExtractItemList is) acc = crossItems db S is acc
  | [], _ => by simp [dgDateExtractItemList]
  | i :: rest, acc => by
    simp only [dgDateExtractItemList, crossItems]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (dgDateExtractItem i)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [dgEvalItem_dateExtract h db S lv i]
    rw [hstep]
    exact dgCrossItems_dateExtract h db S rest _

private theorem dgEvalFroms_dateExtract (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)),
      evalFroms db S (dgDateExtractFroms fs) acc = evalFroms db S fs acc
  | [], _ => by simp [dgDateExtractFroms]
  | .item i :: rest, acc => by
    simp only [dgDateExtractFroms, evalFroms]
    have hstep : (acc.flatMap fun lv => (evalItem db S lv (dgDateExtractItem i)).map fun row => lv ++ [row]) =
        (acc.flatMap fun lv => (evalItem db S lv i).map fun row => lv ++ [row]) := by
      congr 1; funext lv; rw [dgEvalItem_dateExtract h db S lv i]
    rw [hstep]
    exact dgEvalFroms_dateExtract h db S rest _
  | .leftJoin is on :: rest, acc => by
    simp only [dgDateExtractFroms, evalFroms]
    have hstep : (acc.flatMap fun lv =>
          let ms := (crossItems db S (dgDateExtractItemList is) [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (dgDateExtractPred (dgDateExtractExpr on)))
          if ms.isEmpty then [lv ++ (dgDateExtractItemList is).map fun _ => nullRow] else ms) =
        (acc.flatMap fun lv =>
          let ms := (crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)
          if ms.isEmpty then [lv ++ is.map fun _ => nullRow] else ms) := by
      congr 1; funext lv
      rw [dgCrossItems_dateExtract h db S is [lv], dgDateExtractItemList_map_nullRow]
      have hfilt : ((crossItems db S is [lv]).filter fun lv' =>
            isTrue (evalExpr db (S ++ [lv']) [] (dgDateExtractPred (dgDateExtractExpr on)))) =
          ((crossItems db S is [lv]).filter fun lv' => isTrue (evalExpr db (S ++ [lv']) [] on)) :=
        List.filter_congr fun lv' _ => by
          rw [dgIsTrue_evalExpr_dateExtractPred h db (S ++ [lv']) [] (dgDateExtractExpr on),
              dgEvalExpr_dateExtract h db (S ++ [lv']) [] on]
      rw [hfilt]
    rw [hstep]
    exact dgEvalFroms_dateExtract h db S rest _

private theorem dgEvalSelect_dateExtract (h : DateExtractLaws α)
    (db : Tables α) (S : Stack α) :
    ∀ q : Select, evalSelect db S (dgDateExtractSelect q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    unfold dgDateExtractSelect
    refine evalSelect_mk_congr db S S d _ _ _ _ _ _ _ _ ord off lim ?_ ?_ ?_
    · rw [dgEvalFroms_dateExtract h db S froms [[]]]
      apply List.filter_congr; intro cur _
      rw [dgHoldsAll_pairFilter h db (S ++ [cur]),
          holdsAll_eq_evalValues, holdsAll_eq_evalValues,
          dgEvalValues_dateExtract h db (S ++ [cur]) [] filter]
    · intro kept
      cases grp with
      | none => rfl
      | some ks =>
        cases ks with
        | nil => rfl
        | cons k ks' =>
          simp only [dgDateExtractOptExprs, dgDateExtractExprs]
          have hkeys : (fun cur => evalKeys db (S ++ [cur])
                (dgDateExtractExpr k :: dgDateExtractExprs ks')) =
              (fun cur => evalKeys db (S ++ [cur]) (k :: ks')) := by
            funext cur
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            exact dgEvalValues_dateExtract h db (S ++ [cur]) [] (k :: ks')
          rw [hkeys]
    · intro pr
      exact dgEvalItems_dateExtract h db (S ++ [pr.1]) pr.2 items
  | .unionAll names a b => by
    simp only [dgDateExtractSelect, evalSelect,
      dgEvalSelect_dateExtract h db S a, dgEvalSelect_dateExtract h db S b]
end

/-- Soundness of `expr.date-extract-range` under `DateExtractLaws α`. -/
theorem dateExtractToRange_sound (h : DateExtractLaws α) (db : Tables α) (q : Query) :
    evalQuery db (dateExtractToRange q) = evalQuery db q :=
  dgEvalSelect_dateExtract h db [] q

end DateExtractSound

/-! ## Pass 2: Generated-Column / Functional-Index Substitution (`expr.gc-substitute`) -/

/-- Specification of a generated column (or functional index) on a base table:
for every row `r` of `table`, column `col` equals `expr` evaluated on `[[r]]`
(with columns of `table` referenced as `Expr.col 0 0 c`). -/
structure GeneratedCol where
  table : String
  col : String
  expr : Expr

/-- A list of generated column definitions is valid on database `db` if for every
`gc ∈ gcs` and every row `r ∈ db gc.table`, `r gc.col = evalExpr db [[r]] [] gc.expr`. -/
def ValidGeneratedCols {α : Type} [Scalar α] [DecidableEq α]
    (gcs : List GeneratedCol) (db : Tables α) : Prop :=
  ∀ gc ∈ gcs, ∀ r ∈ db gc.table, r gc.col = evalExpr db [[r]] [] gc.expr

mutual
/-- Whether `e` is a pure row-local scalar expression referencing only columns
at `(0, 0)` (no aggregates, no `COUNT(*)`, no subqueries). -/
private def dgIsRowLocalExpr : Expr → Bool
  | .col l p _ => l == 0 && p == 0
  | .lit _ => true
  | .countStar | .agg .. | .exists _ | .sub _ => false
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b =>
    dgIsRowLocalExpr a && dgIsRowLocalExpr b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => dgIsRowLocalExpr a
  | .caseWhen arms d => dgIsRowLocalArms arms && dgIsRowLocalExpr d
  | .fn _ xs | .array xs => dgIsRowLocalExprs xs

private def dgIsRowLocalArms : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest => dgIsRowLocalExpr c && dgIsRowLocalExpr v && dgIsRowLocalArms rest

private def dgIsRowLocalExprs : List Expr → Bool
  | [] => true
  | e :: rest => dgIsRowLocalExpr e && dgIsRowLocalExprs rest
end

mutual
/-- Instantiate a row-local expression at `(lvl, pos)` by rewriting every
`.col 0 0 c` to `.col lvl pos c`. -/
private def dgInstExpr (lvl pos : Nat) : Expr → Expr
  | .col 0 0 c => .col lvl pos c
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (dgInstExpr lvl pos a) (dgInstExpr lvl pos b)
  | .arith op a b => .arith op (dgInstExpr lvl pos a) (dgInstExpr lvl pos b)
  | .and a b => .and (dgInstExpr lvl pos a) (dgInstExpr lvl pos b)
  | .or a b => .or (dgInstExpr lvl pos a) (dgInstExpr lvl pos b)
  | .not a => .not (dgInstExpr lvl pos a)
  | .isNull a => .isNull (dgInstExpr lvl pos a)
  | .isNotNull a => .isNotNull (dgInstExpr lvl pos a)
  | .caseWhen arms d => .caseWhen (dgInstArms lvl pos arms) (dgInstExpr lvl pos d)
  | .size a => .size (dgInstExpr lvl pos a)
  | .abs a => .abs (dgInstExpr lvl pos a)
  | .strPred op a b => .strPred op (dgInstExpr lvl pos a) (dgInstExpr lvl pos b)
  | .fn name xs => .fn name (dgInstExprs lvl pos xs)
  | .agg fn a => .agg fn (dgInstExpr lvl pos a)
  | .exists q => .exists q
  | .sub q => .sub q
  | .array xs => .array (dgInstExprs lvl pos xs)

private def dgInstArms (lvl pos : Nat) : List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest => (dgInstExpr lvl pos c, dgInstExpr lvl pos v) :: dgInstArms lvl pos rest

private def dgInstExprs (lvl pos : Nat) : List Expr → List Expr
  | [] => []
  | e :: rest => dgInstExpr lvl pos e :: dgInstExprs lvl pos rest
end

/-- Collect `(fromPos, tableName)` pairs for inner base-table scans (`.item (.table t)`).
Positions inside `LEFT JOIN` are excluded because unmatched rows are NULL-padded. -/
private def dgTableBindings : List From → Nat → List (Nat × String)
  | [], _ => []
  | .item (.table t) :: rest, off => (off, t) :: dgTableBindings rest (off + 1)
  | .item _ :: rest, off => dgTableBindings rest (off + 1)
  | .leftJoin is _ :: rest, off => dgTableBindings rest (off + is.length)

/-- Build `(instantiatedTargetExpr, replacementColExpr)` rewrite rules for a
`Select` block at `lvl` with inner base-table bindings `bindings`. -/
private def dgBuildGcRules (gcs : List GeneratedCol) (lvl : Nat)
    (bindings : List (Nat × String)) : List (Expr × Expr) :=
  bindings.flatMap fun (pos, tbl) =>
    gcs.filterMap fun gc =>
      if gc.table == tbl && dgIsRowLocalExpr gc.expr then
        some (dgInstExpr lvl pos gc.expr, .col lvl pos gc.col)
      else none

/-- Look up the first matching rewrite rule for `e`. -/
private def dgFindGcRule (rules : List (Expr × Expr)) (e : Expr) : Option Expr :=
  (rules.find? fun p => exprSynEq e p.1).map Prod.snd

mutual
/-- Top-down generated-column substitution within a single `Select` block
(leaving nested `.exists` / `.sub` queries to `Select.transformBottomUp`).
When `allowTop = false` (used for ungrouped-row positions in `GROUP BY ()`),
substitutions are only applied inside aggregate arguments `.agg fn a`. -/
private def dgApplyGcExpr (rules : List (Expr × Expr)) (allowTop : Bool) (e : Expr) : Expr :=
  if allowTop then
    match dgFindGcRule rules e with
    | some repl => repl
    | none => dgApplyGcChildren rules true e
  else
    dgApplyGcChildren rules false e

private def dgApplyGcChildren (rules : List (Expr × Expr)) (allowTop : Bool) : Expr → Expr
  | .col l p c => .col l p c
  | .lit v => .lit v
  | .countStar => .countStar
  | .cmp op a b => .cmp op (dgApplyGcExpr rules allowTop a) (dgApplyGcExpr rules allowTop b)
  | .arith op a b => .arith op (dgApplyGcExpr rules allowTop a) (dgApplyGcExpr rules allowTop b)
  | .and a b => .and (dgApplyGcExpr rules allowTop a) (dgApplyGcExpr rules allowTop b)
  | .or a b => .or (dgApplyGcExpr rules allowTop a) (dgApplyGcExpr rules allowTop b)
  | .not a => .not (dgApplyGcExpr rules allowTop a)
  | .isNull a => .isNull (dgApplyGcExpr rules allowTop a)
  | .isNotNull a => .isNotNull (dgApplyGcExpr rules allowTop a)
  | .caseWhen arms d => .caseWhen (dgApplyGcArms rules allowTop arms) (dgApplyGcExpr rules allowTop d)
  | .size a => .size (dgApplyGcExpr rules allowTop a)
  | .abs a => .abs (dgApplyGcExpr rules allowTop a)
  | .strPred op a b => .strPred op (dgApplyGcExpr rules allowTop a) (dgApplyGcExpr rules allowTop b)
  | .fn name xs => .fn name (dgApplyGcExprs rules allowTop xs)
  | .agg fn a => .agg fn (dgApplyGcExpr rules true a)
  | .exists q => .exists q
  | .sub q => .sub q
  | .array xs => .array (dgApplyGcExprs rules allowTop xs)

private def dgApplyGcArms (rules : List (Expr × Expr)) (allowTop : Bool) :
    List (Expr × Expr) → List (Expr × Expr)
  | [] => []
  | (c, v) :: rest =>
    (dgApplyGcExpr rules allowTop c, dgApplyGcExpr rules allowTop v) ::
      dgApplyGcArms rules allowTop rest

private def dgApplyGcExprs (rules : List (Expr × Expr)) (allowTop : Bool) :
    List Expr → List Expr
  | [] => []
  | e :: rest => dgApplyGcExpr rules allowTop e :: dgApplyGcExprs rules allowTop rest
end

private def dgApplyGcItems (rules : List (Expr × Expr)) (allowTop : Bool) :
    List (Expr × String) → List (Expr × String)
  | [] => []
  | (e, n) :: rest => (dgApplyGcExpr rules allowTop e, n) :: dgApplyGcItems rules allowTop rest

private def dgApplyGcOptExprs (rules : List (Expr × Expr)) :
    Option (List Expr) → Option (List Expr)
  | none => none
  | some ks => some (dgApplyGcExprs rules true ks)

private def dgGcSelect (gcs : List GeneratedCol) (lvl : Nat) : Select → Select
  | .mk d items froms filter grp ord off lim =>
    let rules := dgBuildGcRules gcs lvl (dgTableBindings froms 0)
    if rules.isEmpty then .mk d items froms filter grp ord off lim
    else
      let allowItemsTop := match grp with
        | some [] => false
        | _ => true
      .mk d (dgApplyGcItems rules allowItemsTop items) froms
        (dgApplyGcExprs rules true filter) (dgApplyGcOptExprs rules grp) ord off lim
  | .unionAll names a b => .unionAll names a b

/-- `expr.gc-substitute`: rewrite expressions matching generated-column definitions
in `WHERE`, `GROUP BY`, and `SELECT` items (and hence ordinal `ORDER BY`) to the
corresponding generated column reference. -/
def gcSubstitute (gcs : List GeneratedCol) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (dgGcSelect gcs) 0

private theorem dgApplyGcItems_names (rules : List (Expr × Expr)) (allowTop : Bool) :
    ∀ its : List (Expr × String), (dgApplyGcItems rules allowTop its).map Prod.snd = its.map Prod.snd
  | [] => rfl
  | (_, _) :: rest => by simp [dgApplyGcItems, dgApplyGcItems_names rules allowTop rest]

private theorem dgGcSelect_outputNames (gcs : List GeneratedCol) (lvl : Nat) :
    ∀ q : Select, (dgGcSelect gcs lvl q).outputNames = q.outputNames
  | .mk d items froms filter grp ord off lim => by
    simp only [dgGcSelect]
    split
    · rfl
    · simp [Select.outputNames, dgApplyGcItems_names]
  | .unionAll .. => rfl

theorem gcSubstitute_outputNames (gcs : List GeneratedCol) (q : Query) :
    (gcSubstitute gcs q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames (fun _ it => it) (dgGcSelect gcs)
    (dgGcSelect_outputNames gcs) 0 q

section GcSubstituteSound
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem dgCrossItems_prefix (db : Tables α) (S : Stack α) :
    ∀ (is : List Item) (acc : List (Level α)) (lv' : Level α),
      lv' ∈ crossItems db S is acc →
      ∃ lv ∈ acc, ∃ ext : Level α, lv' = lv ++ ext ∧ ext.length = is.length
  | [], acc, lv', h => ⟨lv', h, [], by simp, rfl⟩
  | i :: rest, acc, lv', h => by
    simp only [crossItems] at h
    have ⟨lv1, hlv1, ext1, hEq1, hlen1⟩ := dgCrossItems_prefix db S rest _ lv' h
    simp only [List.mem_flatMap, List.mem_map] at hlv1
    rcases hlv1 with ⟨lv0, hlv0, row, _, rfl⟩
    exact ⟨lv0, hlv0, row :: ext1, by simp [hEq1], by simp [hlen1]⟩

private theorem dgEvalFroms_prefix (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (acc : List (Level α)) (lv' : Level α),
      lv' ∈ evalFroms db S fs acc →
      ∃ lv ∈ acc, ∃ ext : Level α, lv' = lv ++ ext
  | [], acc, lv', h => ⟨lv', h, [], by simp⟩
  | .item i :: rest, acc, lv', h => by
    simp only [evalFroms] at h
    have ⟨lv1, hlv1, ext1, hEq1⟩ := dgEvalFroms_prefix db S rest _ lv' h
    simp only [List.mem_flatMap, List.mem_map] at hlv1
    rcases hlv1 with ⟨lv0, hlv0, row, _, rfl⟩
    exact ⟨lv0, hlv0, row :: ext1, by simp [hEq1]⟩
  | .leftJoin is on :: rest, acc, lv', h => by
    simp only [evalFroms] at h
    have ⟨lv1, hlv1, ext1, hEq1⟩ := dgEvalFroms_prefix db S rest _ lv' h
    simp only [List.mem_flatMap] at hlv1
    rcases hlv1 with ⟨lv0, hlv0, hmem⟩
    split at hmem
    · simp only [List.mem_singleton] at hmem
      subst hmem
      exact ⟨lv0, hlv0, (is.map fun _ => nullRow) ++ ext1, by simp [hEq1]⟩
    · have hfilt := (List.mem_filter.mp hmem).1
      have ⟨lv2, hlv2, ext2, hEq2, _⟩ := dgCrossItems_prefix db S is [lv0] lv1 hfilt
      simp only [List.mem_singleton] at hlv2
      subst hlv2
      exact ⟨lv2, hlv0, ext2 ++ ext1, by simp [hEq1, hEq2]⟩

private theorem dgTableBindings_sound (db : Tables α) (S : Stack α) :
    ∀ (fs : List From) (off : Nat) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = off) →
      ∀ lv ∈ evalFroms db S fs acc,
        ∀ p ∈ dgTableBindings fs off, ∃ r ∈ db p.2, lv[p.1]? = some r
  | [], _, _, _, _, _, _, hp => by simp [dgTableBindings] at hp
  | .item i :: rest, off, acc, hlen, lv, hlv, p, hp => by
    have hlen' : ∀ lv' ∈ (acc.flatMap fun lv0 => (evalItem db S lv0 i).map fun row => lv0 ++ [row]),
        lv'.length = off + 1 := by
      intro lv' hmem
      simp only [List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨lv0, hlv0, row, _, rfl⟩
      simp [hlen lv0 hlv0]
    cases i with
    | table t =>
      simp only [dgTableBindings, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · simp only [evalFroms] at hlv
        have ⟨lv1, hlv1, ext, hEq⟩ := dgEvalFroms_prefix db S rest _ lv hlv
        simp only [List.mem_flatMap, List.mem_map, evalItem] at hlv1
        rcases hlv1 with ⟨lv0, hlv0, r, hr, rfl⟩
        refine ⟨r, hr, ?_⟩
        rw [hEq]
        have hlen0 : lv0.length = off := hlen lv0 hlv0
        simp [List.append_assoc, hlen0]
      · exact dgTableBindings_sound db S rest (off + 1) _ hlen' lv hlv p hp'
    | _ =>
      simp only [dgTableBindings] at hp
      exact dgTableBindings_sound db S rest (off + 1) _ hlen' lv hlv p hp
  | .leftJoin is on :: rest, off, acc, hlen, lv, hlv, p, hp => by
    simp only [dgTableBindings] at hp
    have hlen' : ∀ lv' ∈ (acc.flatMap fun lv0 =>
        let ms := (crossItems db S is [lv0]).filter fun lv1 => isTrue (evalExpr db (S ++ [lv1]) [] on)
        if ms.isEmpty then [lv0 ++ is.map fun _ => nullRow] else ms),
        lv'.length = off + is.length := by
      intro lv' hmem
      simp only [List.mem_flatMap] at hmem
      rcases hmem with ⟨lv0, hlv0, hstep⟩
      split at hstep
      · simp only [List.mem_singleton] at hstep
        subst hstep
        simp [hlen lv0 hlv0]
      · have hfilt := (List.mem_filter.mp hstep).1
        have ⟨lv2, hlv2, ext, hEq, hlenExt⟩ := dgCrossItems_prefix db S is [lv0] lv' hfilt
        simp only [List.mem_singleton] at hlv2
        subst hlv2
        simp [hEq, hlen lv2 hlv0, hlenExt]
    exact dgTableBindings_sound db S rest (off + is.length) _ hlen' lv hlv p hp

mutual
private theorem dgEvalExpr_instExpr (db : Tables α) (S : Stack α) (grp : List (Level α))
    (lvl pos : Nat) (r : Row α)
    (hlook : lookupCol S lvl pos = r) :
    ∀ e : Expr, dgIsRowLocalExpr e = true →
      evalExpr db S grp (dgInstExpr lvl pos e) = evalExpr db [[r]] [] e
  | .col l p c, h => by
    simp only [dgIsRowLocalExpr, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [dgInstExpr, evalExpr]
    have h1 : lookupCol S lvl pos c = r c := congrFun hlook c
    rw [h1]
    rfl
  | .lit _, _ => rfl
  | .countStar, h | .agg .., h | .exists _, h | .sub _, h => by simp [dgIsRowLocalExpr] at h
  | .cmp _ a b, h | .arith _ a b, h | .and a b, h | .or a b, h | .strPred _ a b, h => by
    simp only [dgIsRowLocalExpr, Bool.and_eq_true] at h
    simp only [dgInstExpr, evalExpr,
      dgEvalExpr_instExpr db S grp lvl pos r hlook a h.1,
      dgEvalExpr_instExpr db S grp lvl pos r hlook b h.2]
  | .not a, h | .isNull a, h | .isNotNull a, h | .size a, h | .abs a, h => by
    simp only [dgIsRowLocalExpr] at h
    simp only [dgInstExpr, evalExpr, dgEvalExpr_instExpr db S grp lvl pos r hlook a h]
  | .caseWhen arms d, h => by
    simp only [dgIsRowLocalExpr, Bool.and_eq_true] at h
    simp only [dgInstExpr, evalExpr,
      dgEvalArms_instArms db S grp lvl pos r hlook arms h.1,
      dgEvalExpr_instExpr db S grp lvl pos r hlook d h.2]
  | .fn _ xs, h | .array xs, h => by
    simp only [dgIsRowLocalExpr] at h
    simp only [dgInstExpr, evalExpr, dgEvalValues_instExprs db S grp lvl pos r hlook xs h]

private theorem dgEvalArms_instArms (db : Tables α) (S : Stack α) (grp : List (Level α))
    (lvl pos : Nat) (r : Row α) (hlook : lookupCol S lvl pos = r) :
    ∀ arms : List (Expr × Expr), dgIsRowLocalArms arms = true →
      evalArms db S grp (dgInstArms lvl pos arms) = evalArms db [[r]] [] arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [dgIsRowLocalArms, Bool.and_eq_true] at h
    simp only [dgInstArms, evalArms,
      dgEvalExpr_instExpr db S grp lvl pos r hlook c h.1.1,
      dgEvalExpr_instExpr db S grp lvl pos r hlook v h.1.2,
      dgEvalArms_instArms db S grp lvl pos r hlook rest h.2]

private theorem dgEvalValues_instExprs (db : Tables α) (S : Stack α) (grp : List (Level α))
    (lvl pos : Nat) (r : Row α) (hlook : lookupCol S lvl pos = r) :
    ∀ xs : List Expr, dgIsRowLocalExprs xs = true →
      evalValues db S grp (dgInstExprs lvl pos xs) = evalValues db [[r]] [] xs
  | [], _ => rfl
  | e :: rest, h => by
    simp only [dgIsRowLocalExprs, Bool.and_eq_true] at h
    simp only [dgInstExprs, evalValues,
      dgEvalExpr_instExpr db S grp lvl pos r hlook e h.1,
      dgEvalValues_instExprs db S grp lvl pos r hlook rest h.2]
end

private theorem dgBuildGcRules_sound (db : Tables α) (S : Stack α) (froms : List From)
    (gcs : List GeneratedCol) (hvalid : ValidGeneratedCols gcs db)
    {lv : Level α} (hlv : lv ∈ evalFroms db S froms [[]])
    (grp : List (Level α)) :
    ∀ p ∈ dgBuildGcRules gcs S.length (dgTableBindings froms 0),
      evalExpr db (S ++ [lv]) grp p.2 = evalExpr db (S ++ [lv]) grp p.1 := by
  intro p hp
  simp only [dgBuildGcRules, List.mem_flatMap, List.mem_filterMap] at hp
  rcases hp with ⟨⟨pos, tbl⟩, hbind, gc, hgc, hsome⟩
  split at hsome
  · rename_i hcond
    simp only [Option.some.injEq] at hsome
    subst hsome
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨htbl, hloc⟩
    have ⟨r, hr, hget⟩ :=
      dgTableBindings_sound db S froms 0 [[]] (by simp) lv hlv (pos, tbl) hbind
    have hlook : lookupCol (S ++ [lv]) S.length pos = r := by
      funext c
      simp [lookupCol, hget]
    rw [dgEvalExpr_instExpr db (S ++ [lv]) grp S.length pos r hlook gc.expr hloc]
    have hr' : r ∈ db gc.table := htbl ▸ hr
    have hgcEq := hvalid gc hgc r hr'
    simp only [evalExpr]
    rw [congrFun hlook gc.col, hgcEq]
  · simp at hsome

private theorem dgFindGcRule_sound (db : Tables α) (S : Stack α) (grp : List (Level α))
    (rules : List (Expr × Expr))
    (hrules : ∀ p ∈ rules, evalExpr db S grp p.2 = evalExpr db S grp p.1)
    {e repl : Expr} (h : dgFindGcRule rules e = some repl) :
    evalExpr db S grp repl = evalExpr db S grp e := by
  simp only [dgFindGcRule] at h
  cases hf : rules.find? (fun p => exprSynEq e p.1) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    simp only [Option.map, Option.some.injEq] at h
    subst h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have heq : e = p.1 := exprSynEq_eq _ _ hpred
    rw [heq]
    exact hrules p hmem

mutual
private theorem dgEvalExpr_applyGcExpr (db : Tables α) (S : Stack α) (froms : List From)
    (gcs : List GeneratedCol) (hvalid : ValidGeneratedCols gcs db)
    (cur : Level α) (grp : List (Level α)) (allowTop : Bool)
    (hcur : allowTop = true → cur ∈ evalFroms db S froms [[]])
    (hgrp : ∀ lv ∈ grp, lv ∈ evalFroms db S froms [[]]) :
    ∀ e : Expr,
      evalExpr db (S ++ [cur]) grp
        (dgApplyGcExpr (dgBuildGcRules gcs S.length (dgTableBindings froms 0)) allowTop e) =
      evalExpr db (S ++ [cur]) grp e := by
  intro e
  unfold dgApplyGcExpr
  cases allowTop with
  | false =>
    exact dgEvalExpr_applyGcChildren db S froms gcs hvalid cur grp false hcur hgrp e
  | true =>
    simp only [↓reduceIte]
    cases hf : dgFindGcRule (dgBuildGcRules gcs S.length (dgTableBindings froms 0)) e with
    | some repl =>
      exact dgFindGcRule_sound db (S ++ [cur]) grp _
        (dgBuildGcRules_sound db S froms gcs hvalid (hcur rfl) grp) hf
    | none =>
      exact dgEvalExpr_applyGcChildren db S froms gcs hvalid cur grp true hcur hgrp e

private theorem dgEvalExpr_applyGcChildren (db : Tables α) (S : Stack α) (froms : List From)
    (gcs : List GeneratedCol) (hvalid : ValidGeneratedCols gcs db)
    (cur : Level α) (grp : List (Level α)) (allowTop : Bool)
    (hcur : allowTop = true → cur ∈ evalFroms db S froms [[]])
    (hgrp : ∀ lv ∈ grp, lv ∈ evalFroms db S froms [[]]) :
    ∀ e : Expr,
      evalExpr db (S ++ [cur]) grp
        (dgApplyGcChildren (dgBuildGcRules gcs S.length (dgTableBindings froms 0)) allowTop e) =
      evalExpr db (S ++ [cur]) grp e
  | .col .. | .lit _ | .countStar | .exists _ | .sub _ => by simp only [dgApplyGcChildren]
  | .cmp _ a b | .arith _ a b | .and a b | .or a b | .strPred _ a b => by
    simp only [dgApplyGcChildren, evalExpr,
      dgEvalExpr_applyGcExpr db S froms gcs hvalid cur grp allowTop hcur hgrp a,
      dgEvalExpr_applyGcExpr db S froms gcs hvalid cur grp allowTop hcur hgrp b]
  | .not a | .isNull a | .isNotNull a | .size a | .abs a => by
    simp only [dgApplyGcChildren, evalExpr,
      dgEvalExpr_applyGcExpr db S froms gcs hvalid cur grp allowTop hcur hgrp a]
  | .caseWhen arms d => by
    simp only [dgApplyGcChildren, evalExpr,
      dgEvalArms_applyGcArms db S froms gcs hvalid cur grp allowTop hcur hgrp arms,
      dgEvalExpr_applyGcExpr db S froms gcs hvalid cur grp allowTop hcur hgrp d]
  | .fn _ xs | .array xs => by
    simp only [dgApplyGcChildren, evalExpr,
      dgEvalValues_applyGcExprs db S froms gcs hvalid cur grp allowTop hcur hgrp xs]
  | .agg fn a => by
    simp only [dgApplyGcChildren, evalExpr]
    congr 1
    apply List.map_congr_left
    intro lv hlv
    have hdrop : (S ++ [cur]).dropLast = S := by simp
    rw [hdrop]
    exact dgEvalExpr_applyGcExpr db S froms gcs hvalid lv [] true
      (fun _ => hgrp lv hlv) (by simp) a

private theorem dgEvalArms_applyGcArms (db : Tables α) (S : Stack α) (froms : List From)
    (gcs : List GeneratedCol) (hvalid : ValidGeneratedCols gcs db)
    (cur : Level α) (grp : List (Level α)) (allowTop : Bool)
    (hcur : allowTop = true → cur ∈ evalFroms db S froms [[]])
    (hgrp : ∀ lv ∈ grp, lv ∈ evalFroms db S froms [[]]) :
    ∀ arms : List (Expr × Expr),
      evalArms db (S ++ [cur]) grp
        (dgApplyGcArms (dgBuildGcRules gcs S.length (dgTableBindings froms 0)) allowTop arms) =
      evalArms db (S ++ [cur]) grp arms
  | [] => by simp only [dgApplyGcArms, evalArms]
  | (c, v) :: rest => by
    simp only [dgApplyGcArms, evalArms,
      dgEvalExpr_applyGcExpr db S froms gcs hvalid cur grp allowTop hcur hgrp c,
      dgEvalExpr_applyGcExpr db S froms gcs hvalid cur grp allowTop hcur hgrp v,
      dgEvalArms_applyGcArms db S froms gcs hvalid cur grp allowTop hcur hgrp rest]

private theorem dgEvalValues_applyGcExprs (db : Tables α) (S : Stack α) (froms : List From)
    (gcs : List GeneratedCol) (hvalid : ValidGeneratedCols gcs db)
    (cur : Level α) (grp : List (Level α)) (allowTop : Bool)
    (hcur : allowTop = true → cur ∈ evalFroms db S froms [[]])
    (hgrp : ∀ lv ∈ grp, lv ∈ evalFroms db S froms [[]]) :
    ∀ xs : List Expr,
      evalValues db (S ++ [cur]) grp
        (dgApplyGcExprs (dgBuildGcRules gcs S.length (dgTableBindings froms 0)) allowTop xs) =
      evalValues db (S ++ [cur]) grp xs
  | [] => by simp only [dgApplyGcExprs, evalValues]
  | e :: rest => by
    simp only [dgApplyGcExprs, evalValues,
      dgEvalExpr_applyGcExpr db S froms gcs hvalid cur grp allowTop hcur hgrp e,
      dgEvalValues_applyGcExprs db S froms gcs hvalid cur grp allowTop hcur hgrp rest]
end

private theorem dgEvalItems_applyGcItems (db : Tables α) (S : Stack α) (froms : List From)
    (gcs : List GeneratedCol) (hvalid : ValidGeneratedCols gcs db)
    (cur : Level α) (grp : List (Level α)) (allowTop : Bool)
    (hcur : allowTop = true → cur ∈ evalFroms db S froms [[]])
    (hgrp : ∀ lv ∈ grp, lv ∈ evalFroms db S froms [[]]) :
    ∀ its : List (Expr × String),
      evalItems db (S ++ [cur]) grp
        (dgApplyGcItems (dgBuildGcRules gcs S.length (dgTableBindings froms 0)) allowTop its) =
      evalItems db (S ++ [cur]) grp its
  | [] => rfl
  | (e, _) :: rest => by
    simp only [dgApplyGcItems, evalItems,
      dgEvalExpr_applyGcExpr db S froms gcs hvalid cur grp allowTop hcur hgrp e,
      dgEvalItems_applyGcItems db S froms gcs hvalid cur grp allowTop hcur hgrp rest]

private theorem dgGroupBy_mem_sub {β γ : Type} [DecidableEq β] (key : γ → β) :
    ∀ (xs : List γ) (g : List γ), g ∈ groupBy key xs → g ≠ [] ∧ ∀ x ∈ g, x ∈ xs
  | [], _, h => by simp [groupBy] at h
  | x :: xs, g, h => by
    simp only [groupBy, List.mem_cons] at h
    rcases h with rfl | hrest
    · refine ⟨List.cons_ne_nil _ _, ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (List.mem_filter.mp hy').1
    · have _ : (xs.filter fun y => !decide (key y = key x)).length < (x :: xs).length :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      have ⟨hne, hsub⟩ := dgGroupBy_mem_sub key (xs.filter fun y => !decide (key y = key x)) g hrest
      exact ⟨hne, fun y hy => List.mem_cons_of_mem x (List.mem_filter.mp (hsub y hy)).1⟩
termination_by xs => xs.length

private theorem dgGroupBy_congr {β γ : Type} [DecidableEq β] (k₁ k₂ : γ → β) :
    ∀ xs : List γ, (∀ x ∈ xs, k₁ x = k₂ x) → groupBy k₁ xs = groupBy k₂ xs
  | [], _ => by simp [groupBy]
  | x :: xs, h => by
    simp only [groupBy]
    have hx := h x List.mem_cons_self
    have hf1 : xs.filter (fun y => decide (k₁ y = k₁ x)) = xs.filter (fun y => decide (k₂ y = k₂ x)) :=
      List.filter_congr fun y hy => by rw [h y (List.mem_cons_of_mem x hy), hx]
    have hf2 : xs.filter (fun y => !decide (k₁ y = k₁ x)) = xs.filter (fun y => !decide (k₂ y = k₂ x)) :=
      List.filter_congr fun y hy => by rw [h y (List.mem_cons_of_mem x hy), hx]
    rw [hf1, hf2]
    have _ : (xs.filter fun y => !decide (k₂ y = k₂ x)).length < (x :: xs).length :=
      Nat.lt_succ_of_le (List.length_filter_le _ _)
    exact congrArg _ (dgGroupBy_congr k₁ k₂ _ fun y hy =>
      h y (List.mem_cons_of_mem x (List.mem_filter.mp hy).1))
termination_by xs => xs.length

private theorem dgGcSelect_sound (db : Tables α) (gcs : List GeneratedCol)
    (hvalid : ValidGeneratedCols gcs db) (S : Stack α) :
    ∀ q : Select, evalSelect db S (dgGcSelect gcs S.length q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [dgGcSelect]
    split
    · rfl
    · unfold evalSelect
      have hkept :
          (evalFroms db S froms [[]]).filter
            (fun lv => holdsAll db (S ++ [lv])
              (dgApplyGcExprs (dgBuildGcRules gcs S.length (dgTableBindings froms 0)) true filter)) =
          (evalFroms db S froms [[]]).filter
            (fun lv => holdsAll db (S ++ [lv]) filter) := by
        apply List.filter_congr
        intro cur hcur
        rw [holdsAll_eq_evalValues, holdsAll_eq_evalValues]
        exact congrArg (List.all · isTrue)
          (dgEvalValues_applyGcExprs db S froms gcs hvalid cur [] true
            (fun _ => hcur) (by simp) filter)
      rw [hkept]
      generalize hkeptDef :
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) = kept
      have hkeptSub : ∀ lv ∈ kept, lv ∈ evalFroms db S froms [[]] := by
        intro lv hlv
        rw [← hkeptDef] at hlv
        exact (List.mem_filter.mp hlv).1
      apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
      cases grp with
      | none =>
        simp only [dgApplyGcOptExprs]
        apply List.map_congr_left
        intro p hp
        simp only [List.mem_map] at hp
        rcases hp with ⟨lv, hlv, rfl⟩
        exact dgEvalItems_applyGcItems db S froms gcs hvalid lv [lv] true
          (fun _ => hkeptSub lv hlv)
          (fun lv' hlv' => by simp only [List.mem_singleton] at hlv'; subst hlv'; exact hkeptSub lv' hlv)
          items
      | some ks =>
        cases ks with
        | nil =>
          simp only [dgApplyGcOptExprs, dgApplyGcExprs]
          apply List.map_congr_left
          intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          exact dgEvalItems_applyGcItems db S froms gcs hvalid (kept.headD []) kept false
            (by intro h; cases h) hkeptSub items
        | cons k ks' =>
          simp only [dgApplyGcOptExprs, dgApplyGcExprs]
          have hkeys :
              groupBy (fun lv => evalKeys db (S ++ [lv])
                (dgApplyGcExpr (dgBuildGcRules gcs S.length (dgTableBindings froms 0)) true k ::
                  dgApplyGcExprs (dgBuildGcRules gcs S.length (dgTableBindings froms 0)) true ks')) kept =
              groupBy (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) kept := by
            apply dgGroupBy_congr
            intro lv hlv
            rw [evalKeys_eq_evalValues, evalKeys_eq_evalValues]
            have hv := dgEvalValues_applyGcExprs db S froms gcs hvalid lv [] true
              (fun _ => hkeptSub lv hlv) (by simp) (k :: ks')
            simp only [dgApplyGcExprs] at hv
            exact hv
          rw [hkeys]
          apply List.map_congr_left
          intro p hp
          simp only [List.mem_map] at hp
          rcases hp with ⟨g, hg, rfl⟩
          have ⟨hne, hgsub⟩ := dgGroupBy_mem_sub (fun lv => evalKeys db (S ++ [lv]) (k :: ks')) kept g hg
          have hhead : g.headD [] ∈ evalFroms db S froms [[]] := by
            cases g with
            | nil => exact absurd rfl hne
            | cons x _ => exact hkeptSub x (hgsub x List.mem_cons_self)
          exact dgEvalItems_applyGcItems db S froms gcs hvalid (g.headD []) g true
            (fun _ => hhead) (fun lv hlv => hkeptSub lv (hgsub lv hlv)) items
  | .unionAll .. => rfl

/-- Soundness of `expr.gc-substitute` under `ValidGeneratedCols gcs db`. -/
theorem gcSubstitute_sound {gcs : List GeneratedCol} {db : Tables α}
    (hvalid : ValidGeneratedCols gcs db) (q : Query) :
    evalQuery db (gcSubstitute gcs q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (dgGcSelect_sound db gcs hvalid) [] q

end GcSubstituteSound

end CypherLean.Sql
