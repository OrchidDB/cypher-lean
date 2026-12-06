import CypherLean.Proof.Frag

/-!
# Formally Verified Semijoin / First-Witness Optimization for `EXISTS`

Proves that evaluating `EXISTS (subquery)` as a first-witness semijoin
(stopping after the first witness via `LIMIT 1`, and dropping redundant
`DISTINCT` / `ORDER BY` inside an ungrouped, zero-offset `EXISTS` subquery)
preserves exact SQL semantics:
- A source row survives iff the correlated pattern has at least one witness.
- Multiple witnesses contribute one `true` decision (no row duplication).
- Repeated outer source rows each independently retain their own decision and
  position in the output stream.

Main theorems:
- `evalSelect_isEmpty_limitOne`: `!(evalSelect db S (.mk false items froms filter none [] 0 (some 1))).isEmpty = !(evalSelect db S (.mk d items froms filter none ord 0 lim)).isEmpty`
  whenever `lim ≠ some 0`.
- `existsSemijoin_sound`: exact `evalQuery db` preservation for the `existsSemijoin` pass.
- `existsSemijoin_outputNames`: output column names are unchanged.
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-- Whether a `FROM` item is a recursive CTE that PostgreSQL cannot pull up into a
hash semi/anti-join. -/
def Item.isRecursive : Item → Bool
  | .recTrail .. | .magicRecTrail .. | .reach .. | .minDepthReach .. => true
  | _ => false

/-- Whether a `FROM` entry contains a recursive CTE. -/
def From.isRecursive : From → Bool
  | .item i => i.isRecursive
  | .leftJoin is _ => is.any Item.isRecursive

/-- Simplify an `EXISTS` subquery by dropping redundant `DISTINCT` and `ORDER BY`
when it is ungrouped, has `offset = 0`, and does not force `LIMIT 0`.
For non-recursive subqueries, drop any positive `LIMIT` (`none`) so PostgreSQL's
`pull_up_sublinks` can convert `EXISTS` / `NOT EXISTS` into a Hash Semi-Join or
Hash Anti-Join instead of a per-row correlated `SubPlan`. For recursive CTE
subqueries (which PostgreSQL cannot pull up), keep `LIMIT 1` to stop at the
first witness. -/
def simplifyExistsSub : Select → Select
  | .mk _ items froms filter none _ 0 lim =>
    match lim with
    | some 0 => .mk false items froms filter none [] 0 (some 0)
    | _ =>
      let lim' := if froms.any From.isRecursive then some 1 else none
      .mk false items froms filter none [] 0 lim'
  | q => q

/-- Apply semijoin first-witness simplification to `EXISTS` predicates in an `Expr`. -/
def existsSemijoinExpr : Expr → Expr
  | .exists q => .exists (simplifyExistsSub q)
  | .and a b => .and (existsSemijoinExpr a) (existsSemijoinExpr b)
  | .or a b => .or (existsSemijoinExpr a) (existsSemijoinExpr b)
  | .not a => .not (existsSemijoinExpr a)
  | e => e

/-- Apply semijoin first-witness simplification to `WHERE` filters of a `Select`. -/
def existsSemijoin : Select → Select
  | .mk d items froms filter grp ord off lim =>
    .mk d items froms (filter.map existsSemijoinExpr) grp ord off lim
  | .unionAll names a b =>
    .unionAll names (existsSemijoin a) (existsSemijoin b)

theorem existsSemijoin_outputNames : ∀ q : Select, (existsSemijoin q).outputNames = q.outputNames
  | .mk .. => rfl
  | .unionAll .. => rfl

section Soundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem uniqueBy_isEmpty {β γ : Type} [DecidableEq β] (f : γ → β) :
    ∀ (xs : List γ), (uniqueBy f xs).isEmpty = xs.isEmpty
  | [] => rfl
  | x :: xs => by
    simp only [uniqueBy, List.isEmpty_cons]
    split
    · rename_i hany
      have hne : xs ≠ [] := by
        intro hnil; subst hnil; simp at hany
      cases xs with
      | nil => exact absurd rfl hne
      | cons y ys =>
        rw [uniqueBy_isEmpty f (y :: ys)]
        rfl
    · rfl

private theorem insertBy_isEmpty {β : Type} (cmp : β → β → Bool) (x : β) :
    ∀ (ys : List β), (insertBy cmp x ys).isEmpty = false
  | [] => rfl
  | y :: ys => by
    simp only [insertBy]
    split <;> rfl

private theorem foldl_insertBy_isEmpty {β : Type} (cmp : β → β → Bool) :
    ∀ (xs acc : List β),
      (xs.foldl (fun acc x => insertBy cmp x acc) acc).isEmpty = (acc.isEmpty && xs.isEmpty)
  | [], acc => by simp
  | x :: xs, acc => by
    rw [List.foldl_cons, foldl_insertBy_isEmpty cmp xs, insertBy_isEmpty]
    simp

private theorem sortBy_isEmpty {β : Type} (cmp : β → β → Bool) (xs : List β) :
    (sortBy cmp xs).isEmpty = xs.isEmpty := by
  unfold sortBy
  rw [foldl_insertBy_isEmpty]
  simp

private theorem orderRows_isEmpty (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (rows : List (OutRow α)) : (orderRows ord rows).isEmpty = rows.isEmpty := by
  unfold orderRows
  exact sortBy_isEmpty _ rows

private theorem window_zero_isEmpty (lim : Option Nat) (rows : List (OutRow α)) :
    (window 0 lim rows).isEmpty = (lim == some 0 || rows.isEmpty) := by
  unfold window
  cases lim with
  | none => simp
  | some n =>
    cases n with
    | zero => simp
    | succ k =>
      cases rows with
      | nil => simp
      | cons r rs => simp

/-- **Core semijoin equivalence:** for any ungrouped, zero-offset subquery,
checking non-emptiness with `LIMIT 1` (and no `DISTINCT`/`ORDER BY`) produces
the exact same Boolean decision as evaluating the full subquery. -/
theorem evalSelect_isEmpty_simplifyExistsSub (db : Tables α) (S : Stack α) (q : Select) :
    (evalSelect db S (simplifyExistsSub q)).isEmpty = (evalSelect db S q).isEmpty := by
  cases q with
  | unionAll names a b => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | some _ => rfl
    | none =>
      cases off with
      | succ _ => rfl
      | zero =>
        cases lim with
        | none =>
          simp only [simplifyExistsSub]
          cases froms.any From.isRecursive <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · unfold evalSelect
            rw [window_zero_isEmpty none, window_zero_isEmpty none,
              orderRows_isEmpty, orderRows_isEmpty]
            cases d <;> simp [uniqueBy_isEmpty]
          · unfold evalSelect
            rw [window_zero_isEmpty (some 1), window_zero_isEmpty none,
              orderRows_isEmpty, orderRows_isEmpty]
            cases d <;> simp [uniqueBy_isEmpty]
        | some n =>
          cases n with
          | zero =>
            simp only [simplifyExistsSub]
            unfold evalSelect
            rw [window_zero_isEmpty (some 0), window_zero_isEmpty (some 0)]
            simp
          | succ k =>
            simp only [simplifyExistsSub]
            cases froms.any From.isRecursive <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · unfold evalSelect
              rw [window_zero_isEmpty none, window_zero_isEmpty (some (k + 1)),
                orderRows_isEmpty, orderRows_isEmpty]
              cases d <;> simp [uniqueBy_isEmpty]
            · unfold evalSelect
              rw [window_zero_isEmpty (some 1), window_zero_isEmpty (some (k + 1)),
                orderRows_isEmpty, orderRows_isEmpty]
              cases d <;> simp [uniqueBy_isEmpty]

theorem evalExpr_existsSemijoin (db : Tables α) (S : Stack α) :
    ∀ (e : Expr), evalExpr db S [] (existsSemijoinExpr e) = evalExpr db S [] e
  | .exists q => by
    simp only [existsSemijoinExpr, evalExpr, evalSelect_isEmpty_simplifyExistsSub]
  | .and a b => by
    simp only [existsSemijoinExpr, evalExpr,
      evalExpr_existsSemijoin db S a, evalExpr_existsSemijoin db S b]
  | .or a b => by
    simp only [existsSemijoinExpr, evalExpr,
      evalExpr_existsSemijoin db S a, evalExpr_existsSemijoin db S b]
  | .not a => by
    simp only [existsSemijoinExpr, evalExpr, evalExpr_existsSemijoin db S a]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .isNull _ | .isNotNull _
  | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _ | .fn _ _ | .countStar
  | .agg _ _ | .sub _ | .array _ => rfl

private theorem holdsAll_existsSemijoin (db : Tables α) (S : Stack α) :
    ∀ (fs : List Expr), holdsAll db S (fs.map existsSemijoinExpr) = holdsAll db S fs
  | [] => rfl
  | f :: rest => by
    simp only [List.map_cons, holdsAll, evalExpr_existsSemijoin, holdsAll_existsSemijoin db S rest]

theorem existsSemijoin_select_sound (db : Tables α) (S : Stack α) :
    ∀ (q : Select), evalSelect db S (existsSemijoin q) = evalSelect db S q
  | .mk d items froms filter grp ord off lim => by
    simp only [existsSemijoin]
    unfold evalSelect
    have hfilt : (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) (filter.map existsSemijoinExpr)) =
        (evalFroms db S froms [[]]).filter (fun lv => holdsAll db (S ++ [lv]) filter) := by
      apply List.filter_congr
      intro lv _
      exact holdsAll_existsSemijoin db (S ++ [lv]) filter
    rw [hfilt]
  | .unionAll names a b => by
    simp only [existsSemijoin, evalSelect,
      existsSemijoin_select_sound db S a, existsSemijoin_select_sound db S b]

/-- **`existsSemijoin_sound`**: evaluating `EXISTS` predicates via first-witness
semijoins preserves `evalQuery db` (exact rows, multiplicities, and order). -/
theorem existsSemijoin_sound (db : Tables α) (q : Query) :
    evalQuery db (existsSemijoin q) = evalQuery db q :=
  existsSemijoin_select_sound db [] q

end Soundness

end CypherLean.Sql
