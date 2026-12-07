import CypherLean.Sql
import CypherLean.Sql.Traverse
import CypherLean.Optimize.NotNullFold
import CypherLean.Optimize.GroupByElim
import CypherLean.Optimize.LeftJoinElim
import CypherLean.Optimize.OptionalElim

/-!
# Formally Verified Multiple Candidate Keys Optimization (`UNIQUE NOT NULL` / `UNIQUE NULLS NOT DISTINCT`)

Extends single-primary-key query optimizations to **all candidate keys** of a table:
- Primary keys from `Mapping.nodes` (`nm.key`) and `Mapping.edges` (`em.id`),
- Additional schema `UNIQUE NOT NULL` constraints (`nullsNotDistinct = false`, paired with
  `NOT NULL` columns in `Mapping.tables`), and
- PostgreSQL 15+ `UNIQUE NULLS NOT DISTINCT` constraints (`nullsNotDistinct = true`).

## Contents

1. **Candidate Key Model & Soundness Preconditions**:
   - `CandidateKey`, `allCandidateKeys`, `allNonNullCandidateKeys`, `ValidCandidateKeys`
   - `allCandidateKeys_nodup`, `allNonNullCandidateKeys_notNull`, `allNonNullCandidateKeys_subset`
   - `stats_ndv_not_sound_counterexample`: formal counterexample proving why approximate/stale
     statistics (`pg_stats.n_distinct = -1`, `ndv_est = reltuples`) are UNSOUND for semantic
     rewrites (`SELECT DISTINCT` ≠ `SELECT`), and may only drive cost/ordering heuristics.

2. **Certified Multi-Candidate-Key Optimizer Passes**:
   - `distinctElimCandidateKeys` (`distinctElimCandidateKeys_sound`, `distinctElimCandidateKeys_outputNames`)
   - `groupByElimCandidateKeys` (`groupByElimCandidateKeys_sound`, `groupByElimCandidateKeys_outputNames`)
   - `selfJoinElimCandidateKeys` (`selfJoinElimCandidateKeys_sound`, `selfJoinElimCandidateKeys_outputNames`)
   - `leftJoinElimCandidateKeys` (`leftJoinElimCandidateKeys_sound`, `leftJoinElimCandidateKeys_outputNames`)
-/

namespace CypherLean.Sql

open CypherLean GraphIR

set_option linter.unusedSectionVars false

/-! ## Part 1: Candidate Key Model & Soundness Preconditions -/

/-- A declared uniqueness constraint on `table` over `cols`.
- `nullsNotDistinct = false` models standard SQL `UNIQUE (cols)`: duplicate `NULL`s are permitted
  unless every column in `cols` is also declared `NOT NULL`.
- `nullsNotDistinct = true` models PostgreSQL 15+ `UNIQUE NULLS NOT DISTINCT (cols)`: every row's
  `cols` tuple (including `NULL`s) is unique across the table. -/
structure CandidateKey where
  table : String
  cols : List String
  nullsNotDistinct : Bool := false
  deriving Repr, DecidableEq

/-- All valid candidate keys of `tbl` whose key tuples are guaranteed unique across all rows of
`tbl` under `ValidDb`, `NotNullDb`, and `ValidCandidateKeys`:
- primary keys from `m.nodes` (`nm.key`),
- primary keys from `m.edges` (`em.id`), and
- every `ck ∈ extra` for `tbl` that is non-empty and either has `ck.nullsNotDistinct = true` or
  has all columns declared `NOT NULL` in `m.tables`. -/
def allCandidateKeys (m : Mapping) (extra : List CandidateKey) (tbl : String) : List (List String) :=
  (m.nodes.filterMap fun nm =>
    if nm.table == tbl && !nm.key.isEmpty then some nm.key else none) ++
  (m.edges.filterMap fun em =>
    if em.table == tbl && !em.id.isEmpty then some em.id else none) ++
  (extra.filterMap fun ck =>
    if ck.table == tbl && !ck.cols.isEmpty &&
       (ck.nullsNotDistinct || ck.cols.all (isNotNullCol m tbl))
    then some ck.cols else none)

/-- All **non-null** candidate keys of `tbl`: primary keys from `m.nodes` and `m.edges`, plus
every `ck ∈ extra` for `tbl` whose columns are all declared `NOT NULL` in `m.tables`.
Required when a rewrite relies on `ck = ck` evaluating to `TRUE` (e.g., self-join elimination),
since SQL `NULL = NULL` evaluates to `UNKNOWN`. -/
def allNonNullCandidateKeys (m : Mapping) (extra : List CandidateKey) (tbl : String) :
    List (List String) :=
  (m.nodes.filterMap fun nm =>
    if nm.table == tbl && !nm.key.isEmpty then some nm.key else none) ++
  (m.edges.filterMap fun em =>
    if em.table == tbl && !em.id.isEmpty then some em.id else none) ++
  (extra.filterMap fun ck =>
    if ck.table == tbl && !ck.cols.isEmpty && ck.cols.all (isNotNullCol m tbl)
    then some ck.cols else none)

/-- Database soundness precondition for extra candidate keys:
- If `ck.nullsNotDistinct = true`, the key tuple `ck.cols.map r` is unique across all rows of
  `db ck.table` (`Nodup`).
- If `ck.nullsNotDistinct = false`, the key tuple `ck.cols.map r` is unique among all rows of
  `db ck.table` where every column in `ck.cols` is non-`NULL`. -/
def ValidCandidateKeys {α : Type} (_m : Mapping) (extra : List CandidateKey) (db : Tables α) :
    Prop :=
  ∀ ck ∈ extra,
    if ck.nullsNotDistinct then
      ((db ck.table).map (fun r => ck.cols.map r)).Nodup
    else
      (((db ck.table).filter (fun r => ck.cols.all fun c => (r c).isSome)).map
        (fun r => ck.cols.map r)).Nodup

section CandidateKeyLemmas
variable {α : Type}

private theorem ck_notNullCol_isSome {m : Mapping} {db : Tables α} (hnn : NotNullDb m db)
    {tbl col : String} (hcol : isNotNullCol m tbl col = true)
    {r : Row α} (hr : r ∈ db tbl) : (r col).isSome = true := by
  simp only [isNotNullCol, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hcol
  obtain ⟨tm, htm, rfl, cm, hcm, rfl, hnull⟩ := hcol
  exact hnn tm htm r hr cm hcm hnull

private theorem ck_allNotNull_filter_eq {m : Mapping} {db : Tables α} (hnn : NotNullDb m db)
    {tbl : String} {cols : List String}
    (hall : cols.all (isNotNullCol m tbl) = true) :
    (db tbl).filter (fun r => cols.all fun c => (r c).isSome) = db tbl := by
  apply List.filter_eq_self.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro c hc
  exact ck_notNullCol_isSome hnn (List.all_eq_true.mp hall c hc) hr

theorem allCandidateKeys_nonempty {m : Mapping} {extra : List CandidateKey}
    {tbl : String} {ks : List String} (hmem : ks ∈ allCandidateKeys m extra tbl) :
    ks ≠ [] := by
  simp only [allCandidateKeys, List.mem_append, List.mem_filterMap] at hmem
  rcases hmem with (⟨nm, _, h⟩ | ⟨em, _, h⟩) | ⟨ck, _, h⟩
  · split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
      exact hc.2
    · cases h
  · split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
      exact hc.2
    · cases h
  · split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
      exact hc.1.2
    · cases h

/-- Every key in `allCandidateKeys m extra tbl` has duplicate-free key tuples in `db tbl`. -/
theorem allCandidateKeys_nodup {m : Mapping} {extra : List CandidateKey} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (hck : ValidCandidateKeys m extra db)
    {tbl : String} {ks : List String} (hmem : ks ∈ allCandidateKeys m extra tbl) :
    ((db tbl).map (fun r => ks.map r)).Nodup := by
  simp only [allCandidateKeys, List.mem_append, List.mem_filterMap] at hmem
  rcases hmem with (⟨nm, hnm, h⟩ | ⟨em, hem, h⟩) | ⟨ck, hck_mem, h⟩
  · split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [← hc.1]
      exact List.pairwise_map.mpr (hv.1 nm hnm).2
    · cases h
  · split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [← hc.1]
      exact List.pairwise_map.mpr (hv.2 em hem).2.1
    · cases h
  · split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hc
      have htbl : ck.table = tbl := hc.1.1
      subst htbl
      have hvalid := hck ck hck_mem
      rcases hc.2 with hnnd | hall
      · simpa [hnnd] using hvalid
      · cases hnnd' : ck.nullsNotDistinct with
        | true => simpa [hnnd'] using hvalid
        | false =>
          simp only [hnnd', Bool.false_eq_true, ↓reduceIte] at hvalid
          rwa [ck_allNotNull_filter_eq hnn hall] at hvalid
    · cases h

/-- Every non-null candidate key is also a candidate key. -/
theorem allNonNullCandidateKeys_subset {m : Mapping} {extra : List CandidateKey}
    {tbl : String} {ks : List String} (hmem : ks ∈ allNonNullCandidateKeys m extra tbl) :
    ks ∈ allCandidateKeys m extra tbl := by
  simp only [allNonNullCandidateKeys, allCandidateKeys, List.mem_append, List.mem_filterMap] at hmem ⊢
  rcases hmem with (h1 | h2) | ⟨ck, hck_mem, h⟩
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · right
    refine ⟨ck, hck_mem, ?_⟩
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hc' : (ck.table == tbl && !ck.cols.isEmpty &&
          (ck.nullsNotDistinct || ck.cols.all (isNotNullCol m tbl))) = true := by
        simp [hc.1.1, hc.1.2, hc.2]
      simpa [hc'] using h
    · cases h

/-- Every column of a key in `allNonNullCandidateKeys m extra tbl` is non-`NULL` on every row
of `db tbl`. -/
theorem allNonNullCandidateKeys_notNull {m : Mapping} {extra : List CandidateKey} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db)
    {tbl : String} {ks : List String} (hmem : ks ∈ allNonNullCandidateKeys m extra tbl) :
    ∀ r ∈ db tbl, ∀ c ∈ ks, (r c).isSome = true := by
  simp only [allNonNullCandidateKeys, List.mem_append, List.mem_filterMap] at hmem
  rcases hmem with (⟨nm, hnm, h⟩ | ⟨em, hem, h⟩) | ⟨ck, _, h⟩
  · split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [← hc.1]
      exact (hv.1 nm hnm).1
    · cases h
  · split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [← hc.1]
      exact (hv.2 em hem).1
    · cases h
  · split at h
    · rename_i hc; simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      intro r hr c hc_mem
      exact ck_notNullCol_isSome hnn (List.all_eq_true.mp hc.2 c hc_mem) hr
    · cases h

end CandidateKeyLemmas

/-! ## Formal Constraints-vs-Statistics Counterexample -/

/-- **Constraints vs. Statistics Counterexample (`stats_ndv_not_sound_counterexample`)**:
Exhibits a concrete 2-row table `"users"` whose planner statistics report `estimatedRows = 2`
and `distinctValues["email"] = 2` (equivalent to PostgreSQL `pg_stats.n_distinct = -1`, claiming
all rows have distinct `email` values), while the actual table contains two identical rows.

Even when `ValidDb m db` and `NotNullDb m db` hold, `SELECT DISTINCT email FROM users` (1 row)
is strictly different from `SELECT email FROM users` (2 rows). This formally documents why only
enforced schema constraints (`PRIMARY KEY`, `UNIQUE NOT NULL`, `UNIQUE NULLS NOT DISTINCT`)
belong in `ValidCandidateKeys`, whereas approximate statistics (`pg_stats.n_distinct`) may ONLY
drive cost or join-order heuristics. -/
theorem stats_ndv_not_sound_counterexample {α : Type} [Scalar α] [DecidableEq α] :
    ∃ (m : Mapping) (db : Tables α) (qDistinct qPlain : Query),
      (∃ t ∈ m.tables, t.name = "users" ∧
        t.stream.bind (·.estimatedRows) = some 2 ∧
        t.stream.bind (fun s => s.distinctValues.lookup "email") = some 2) ∧
      (db "users").length = 2 ∧
      ValidDb m db ∧
      NotNullDb m db ∧
      evalQuery db qDistinct ≠ evalQuery db qPlain := by
  let tbl : Table := {
    name := "users"
    columns := [{ name := "email", type := .text, nullable := false }]
    stream := some {
      estimatedRows := some 2
      distinctValues := [("email", 2)]
    }
  }
  let m : Mapping := {
    nodes := []
    edges := []
    computed := []
    tables := [tbl]
  }
  let r : Row α := fun c => if c == "email" then some (Scalar.ofNat 1) else none
  let db : Tables α := fun t => if t == "users" then [r, r] else []
  let qDistinct : Query :=
    .mk true [(.col 0 0 "email", "email")] [.item (.table "users")] [] none [] 0 none
  let qPlain : Query :=
    .mk false [(.col 0 0 "email", "email")] [.item (.table "users")] [] none [] 0 none
  refine ⟨m, db, qDistinct, qPlain, ?_, rfl, ?_, ?_, ?_⟩
  · exact ⟨tbl, List.mem_singleton.mpr rfl, rfl, rfl, rfl⟩
  · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  · intro tm htm row hrow col hcol _
    simp only [m, List.mem_singleton] at htm; subst htm
    simp only [tbl, List.mem_singleton] at hcol; subst hcol
    simp only [db, tbl, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
      or_self] at hrow
    rw [hrow]; simp [r]
  · intro heq
    have hlen := congrArg List.length heq
    simp [evalQuery, evalSelect, evalFroms, evalItem, holdsAll, evalItems, evalExpr, lookupCol,
      uniqueBy, orderRows_nil, window, db, r, qDistinct, qPlain] at hlen

/-! ## Shared Proof Helpers -/

section SharedHelpers
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ck_uniqueBy_id_of_nodup {β : Type} [DecidableEq β] :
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
    exact congrArg (x :: ·) (ck_uniqueBy_id_of_nodup hxs)

private theorem ck_map_nodup_of_key_inj {β γ : Type} (f : Row α → β) (g : Row α → γ)
    (h : ∀ r₁ r₂, f r₁ = f r₂ → g r₁ = g r₂) :
    ∀ {rows : List (Row α)}, (rows.map g).Nodup → (rows.map f).Nodup
  | [], _ => .nil
  | r :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd ⊢
    refine ⟨?_, ck_map_nodup_of_key_inj f g h hnd.2⟩
    intro hmem
    obtain ⟨r', hr', heq⟩ := List.mem_map.mp hmem
    exact hnd.1 (List.mem_map.mpr ⟨r', hr', h r' r heq⟩)

private theorem ck_filter_nodup_map {β γ : Type} (f : β → γ) (p : β → Bool) :
    ∀ {xs : List β}, (xs.map f).Nodup → ((xs.filter p).map f).Nodup
  | [], _ => .nil
  | x :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ck_filter_nodup_map f p hnd.2⟩
      intro hmem
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
      exact hnd.1 (List.mem_map.mpr ⟨y, (List.mem_filter.mp hy).1, heq⟩)
    · exact ck_filter_nodup_map f p hnd.2

private theorem ck_groupBy_of_nodup {β γ : Type} [DecidableEq β] (key : γ → β) :
    ∀ xs : List γ, (xs.map key).Nodup → groupBy key xs = xs.map fun x => [x]
  | [], _ => by simp [groupBy]
  | x :: rest, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hx, hrest⟩ := hnd
    have hnone : ∀ y ∈ rest, decide (key y = key x) = false := by
      intro y hy
      cases h : decide (key y = key x) with
      | false => rfl
      | true =>
        exfalso
        exact hx (List.mem_map.mpr ⟨y, hy, of_decide_eq_true h⟩)
    have hsame : rest.filter (fun y => decide (key y = key x)) = [] :=
      List.filter_eq_nil_iff.mpr fun y hy => by simp [hnone y hy]
    have hdiff : rest.filter (fun y => !decide (key y = key x)) = rest :=
      List.filter_eq_self.mpr fun y hy => by simp [hnone y hy]
    simp only [groupBy, hsame, hdiff, List.map_cons]
    exact congrArg ([x] :: ·) (ck_groupBy_of_nodup key rest hrest)

private theorem ck_lookupCol_last_zero (S : Stack α) (row : Row α) (c : String) :
    lookupCol (S ++ [[row]]) S.length 0 c = row c := by
  simp [lookupCol]

private theorem ck_evalItems_eq_implies_lookupCol {db : Tables α} {S₁ S₂ : Stack α}
    {g₁ g₂ : List (Level α)} {l p : Nat} {c : String} :
    ∀ {items : List (Expr × String)}, itemsProjectCol l p c items = true →
      evalItems db S₁ g₁ items = evalItems db S₂ g₂ items →
      lookupCol S₁ l p c = lookupCol S₂ l p c
  | [], h, _ => by simp [itemsProjectCol] at h
  | (e, n) :: rest, h, heq => by
    simp only [evalItems, List.cons.injEq, Prod.mk.injEq] at heq
    simp only [itemsProjectCol, List.any_cons, Bool.or_eq_true] at h
    rcases h with he | hrest
    · cases e with
      | col l' p' c' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
        simpa [evalExpr] using heq.1.2
      | _ => simp at he
    · exact ck_evalItems_eq_implies_lookupCol hrest heq.2

private theorem ck_evalKeys_eq_implies_lookupCol {db : Tables α} {S₁ S₂ : Stack α}
    {l p : Nat} {c : String} :
    ∀ {ks : List Expr}, keysContainCol l p c ks = true →
      evalKeys db S₁ ks = evalKeys db S₂ ks →
      lookupCol S₁ l p c = lookupCol S₂ l p c
  | [], h, _ => by simp [keysContainCol] at h
  | k :: rest, h, heq => by
    simp only [evalKeys, List.cons.injEq] at heq
    simp only [keysContainCol, List.any_cons, Bool.or_eq_true] at h
    rcases h with hk | hrest
    · cases k with
      | col l' p' c' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hk
        simpa [evalExpr] using heq.1
      | _ => simp at hk
    · exact ck_evalKeys_eq_implies_lookupCol hrest heq.2

end SharedHelpers

/-! ## Part 2: Multi-Candidate-Key `DISTINCT` Elimination -/

/-- Whether `items` on a single-table `SELECT` (without `GROUP BY`) projects all columns of at
least one valid candidate key of that table. -/
def ck_isDistinctRedundant (m : Mapping) (extra : List CandidateKey) (lvl : Nat)
    (items : List (Expr × String)) (froms : List From) (grp : Option (List Expr)) : Bool :=
  match grp with
  | none =>
    match froms with
    | [.item (.table tbl)] =>
      (allCandidateKeys m extra tbl).any fun ck =>
        ck.all fun k => itemsProjectCol lvl 0 k items
    | _ => false
  | some _ => false

private def ck_distinctElimSelect (m : Mapping) (extra : List CandidateKey) (lvl : Nat) :
    Select → Select
  | .mk true items froms filter grp ord off lim =>
    if ck_isDistinctRedundant m extra lvl items froms grp then
      .mk false items froms filter grp ord off lim
    else
      .mk true items froms filter grp ord off lim
  | q => q

/-- **`distinctElimCandidateKeys`**: drops `DISTINCT` on any single-table `SELECT` whose
projected columns contain all columns of ANY valid candidate key in `allCandidateKeys m extra`. -/
def distinctElimCandidateKeys (m : Mapping) (extra : List CandidateKey) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (ck_distinctElimSelect m extra) 0

private theorem ck_distinctElimSelect_outputNames (m : Mapping) (extra : List CandidateKey)
    (lvl : Nat) :
    ∀ q : Select, (ck_distinctElimSelect m extra lvl q).outputNames = q.outputNames
  | .mk true _ _ _ _ _ _ _ => by simp only [ck_distinctElimSelect]; split <;> rfl
  | .mk false .. => rfl
  | .unionAll .. => rfl

theorem distinctElimCandidateKeys_outputNames (m : Mapping) (extra : List CandidateKey)
    (q : Query) :
    (distinctElimCandidateKeys m extra q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (ck_distinctElimSelect_outputNames m extra) 0 q

section DistinctSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ck_distinctElimSelect_sound {m : Mapping} {extra : List CandidateKey}
    {db : Tables α} (hv : ValidDb m db) (hnn : NotNullDb m db)
    (hck : ValidCandidateKeys m extra db) (S : Stack α) (q : Select) :
    evalSelect db S (ck_distinctElimSelect m extra S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases d with
    | false => rfl
    | true =>
      simp only [ck_distinctElimSelect]
      split
      · rename_i hred
        cases grp with
        | some _ => simp [ck_isDistinctRedundant] at hred
        | none =>
          cases froms with
          | nil => simp [ck_isDistinctRedundant] at hred
          | cons f rest =>
            cases rest with
            | cons _ _ => simp [ck_isDistinctRedundant] at hred
            | nil =>
              cases f with
              | leftJoin _ _ => simp [ck_isDistinctRedundant] at hred
              | item it =>
                cases it with
                | table tbl =>
                  simp only [ck_isDistinctRedundant, List.any_eq_true] at hred
                  obtain ⟨ck, hck_mem, hall⟩ := hred
                  have hrows_nd : ((db tbl).map (fun r => ck.map r)).Nodup :=
                    allCandidateKeys_nodup hv hnn hck hck_mem
                  have hinj : ∀ r₁ r₂ : Row α,
                      evalItems db (S ++ [[r₁]]) [[r₁]] items =
                        evalItems db (S ++ [[r₂]]) [[r₂]] items →
                      ck.map r₁ = ck.map r₂ := by
                    intro r₁ r₂ heq
                    apply List.map_congr_left
                    intro c hc
                    have hproj := List.all_eq_true.mp hall c hc
                    have hl := ck_evalItems_eq_implies_lookupCol hproj heq
                    simpa [ck_lookupCol_last_zero] using hl
                  have hmap_nd : ((db tbl).map (fun r =>
                      evalItems db (S ++ [[r]]) [[r]] items)).Nodup :=
                    ck_map_nodup_of_key_inj _ _ hinj hrows_nd
                  have hout_nd : (((evalFroms db S [.item (.table tbl)] [[]]).filter
                      (fun lv => holdsAll db (S ++ [lv]) filter)).map
                      (fun lv => (lv, [lv])) |>.map
                      (fun p => evalItems db (S ++ [p.1]) p.2 items)).Nodup := by
                    have hfroms : evalFroms db S [.item (.table tbl)] [[]] =
                        (db tbl).map (fun r => [r]) := by simp [evalFroms, evalItem]
                    rw [hfroms, List.filter_map, List.map_map, List.map_map]
                    exact ck_filter_nodup_map (fun r => evalItems db (S ++ [[r]]) [[r]] items) _
                      hmap_nd
                  unfold evalSelect
                  apply congrArg (fun out => window off lim (orderRows ord out))
                  dsimp only
                  exact (ck_uniqueBy_id_of_nodup hout_nd).symm
                | _ => simp [ck_isDistinctRedundant] at hred
      · rfl

/-- **`distinctElimCandidateKeys_sound`**: dropping `DISTINCT` when any valid candidate key is
projected preserves `evalQuery db` row-for-row under `ValidDb`, `NotNullDb`, and
`ValidCandidateKeys`. -/
theorem distinctElimCandidateKeys_sound {m : Mapping} {extra : List CandidateKey} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (hck : ValidCandidateKeys m extra db) (q : Query) :
    evalQuery db (distinctElimCandidateKeys m extra q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => ck_distinctElimSelect_sound hv hnn hck S q) [] q

end DistinctSoundness

/-! ## Part 3: Multi-Candidate-Key `GROUP BY` Elimination & Minimization -/

private def ck_findGroupByKey (m : Mapping) (extra : List CandidateKey) (lvl : Nat)
    (froms : List From) (ks : List Expr) : Option (List String) :=
  match froms with
  | [.item (.table tbl)] =>
    (allCandidateKeys m extra tbl).find? fun ck =>
      ck.all fun k => keysContainCol lvl 0 k ks
  | _ => none

private def ck_groupByElimSelect (m : Mapping) (extra : List CandidateKey) (lvl : Nat) :
    Select → Select
  | .mk d items froms filter (some ks) ord off lim =>
    if ks.isEmpty then .mk d items froms filter (some ks) ord off lim
    else
      match ck_findGroupByKey m extra lvl froms ks with
      | some ck =>
        if items.all (fun (e, _) => e.hasNoAgg) then
          .mk d items froms filter none ord off lim
        else if ck.length < ks.length then
          .mk d items froms filter (some (ck.map (Expr.col lvl 0))) ord off lim
        else
          .mk d items froms filter (some ks) ord off lim
      | none => .mk d items froms filter (some ks) ord off lim
  | q => q

/-- **`groupByElimCandidateKeys`**: on any single-table `SELECT` whose `GROUP BY` contains all
columns of ANY valid candidate key `ck` in `allCandidateKeys m extra`:
- if `items` contains no aggregates, drops `GROUP BY` completely (`some ks → none`);
- otherwise, if `ck.length < ks.length`, minimizes `GROUP BY` to the candidate key `ck`. -/
def groupByElimCandidateKeys (m : Mapping) (extra : List CandidateKey) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (ck_groupByElimSelect m extra) 0

private theorem ck_groupByElimSelect_outputNames (m : Mapping) (extra : List CandidateKey)
    (lvl : Nat) :
    ∀ q : Select, (ck_groupByElimSelect m extra lvl q).outputNames = q.outputNames
  | .mk _ _ _ _ (some _) _ _ _ => by
    simp only [ck_groupByElimSelect]
    split
    · rfl
    · split
      · split
        · rfl
        · split <;> rfl
      · rfl
  | .mk _ _ _ _ none _ _ _ => rfl
  | .unionAll .. => rfl

theorem groupByElimCandidateKeys_outputNames (m : Mapping) (extra : List CandidateKey)
    (q : Query) :
    (groupByElimCandidateKeys m extra q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (ck_groupByElimSelect_outputNames m extra) 0 q

section GroupBySoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ck_evalKeys_map_col (db : Tables α) (S : Stack α) (r : Row α) :
    ∀ cs : List String, evalKeys db (S ++ [[r]]) (cs.map (Expr.col S.length 0)) = cs.map r
  | [] => rfl
  | c :: rest => by
    simp only [List.map_cons, evalKeys, evalExpr, ck_lookupCol_last_zero,
      ck_evalKeys_map_col db S r rest]

private theorem ck_groupByElimSelect_sound {m : Mapping} {extra : List CandidateKey}
    {db : Tables α} (hv : ValidDb m db) (hnn : NotNullDb m db)
    (hck : ValidCandidateKeys m extra db) (S : Stack α) (q : Select) :
    evalSelect db S (ck_groupByElimSelect m extra S.length q) = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => rfl
  | mk d items froms filter grp ord off lim =>
    cases grp with
    | none => rfl
    | some ks =>
      simp only [ck_groupByElimSelect]
      split
      · rfl
      · rename_i hksne
        cases hfind : ck_findGroupByKey m extra S.length froms ks with
        | none => rfl
        | some ck =>
          simp only [hfind]
          cases froms with
          | nil => simp [ck_findGroupByKey] at hfind
          | cons f rest =>
            cases rest with
            | cons _ _ => simp [ck_findGroupByKey] at hfind
            | nil =>
              cases f with
              | leftJoin _ _ => simp [ck_findGroupByKey] at hfind
              | item it =>
                cases it with
                | table tbl =>
                  simp only [ck_findGroupByKey] at hfind
                  have hck_mem : ck ∈ allCandidateKeys m extra tbl := List.mem_of_find?_eq_some hfind
                  have hall : ck.all (fun k => keysContainCol S.length 0 k ks) = true :=
                    (List.find?_eq_some_iff_append.mp hfind).1
                  have hck_ne : ck ≠ [] := allCandidateKeys_nonempty hck_mem
                  have hrows_nd : ((db tbl).map (fun r => ck.map r)).Nodup :=
                    allCandidateKeys_nodup hv hnn hck hck_mem
                  have hfroms : evalFroms db S [.item (.table tbl)] [[]] =
                      (db tbl).map (fun r => [r]) := by simp [evalFroms, evalItem]
                  have hkeys_inj : ∀ r₁ r₂ : Row α,
                      evalKeys db (S ++ [[r₁]]) ks = evalKeys db (S ++ [[r₂]]) ks →
                      ck.map r₁ = ck.map r₂ := by
                    intro r₁ r₂ heq
                    apply List.map_congr_left
                    intro c hc
                    have hkc := List.all_eq_true.mp hall c hc
                    have hl := ck_evalKeys_eq_implies_lookupCol hkc heq
                    simpa [ck_lookupCol_last_zero] using hl
                  have hkept_ks_nd : (((evalFroms db S [.item (.table tbl)] [[]]).filter
                      (fun lv => holdsAll db (S ++ [lv]) filter)).map
                      (fun lv => evalKeys db (S ++ [lv]) ks)).Nodup := by
                    rw [hfroms, List.filter_map, List.map_map]
                    exact ck_filter_nodup_map (fun r => evalKeys db (S ++ [[r]]) ks) _
                      (ck_map_nodup_of_key_inj _ _ hkeys_inj hrows_nd)
                  cases ks with
                  | nil => simp at hksne
                  | cons k krest =>
                    split
                    · -- Drop GROUP BY completely (no aggregates)
                      unfold evalSelect
                      apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
                      dsimp only
                      rw [ck_groupBy_of_nodup _ _ hkept_ks_nd]
                      simp [List.map_map, Function.comp_def]
                    · split
                      · -- Minimize GROUP BY to candidate key `ck`
                        have hkept_ck_nd : (((evalFroms db S [.item (.table tbl)] [[]]).filter
                            (fun lv => holdsAll db (S ++ [lv]) filter)).map
                            (fun lv => evalKeys db (S ++ [lv]) (ck.map (Expr.col S.length 0)))).Nodup := by
                          rw [hfroms, List.filter_map, List.map_map]
                          have hfun : (fun r => evalKeys db (S ++ [[r]]) (ck.map (Expr.col S.length 0))) =
                              (fun r => ck.map r) := funext fun r => ck_evalKeys_map_col db S r ck
                          simpa [Function.comp_def, hfun] using
                            ck_filter_nodup_map (fun r => ck.map r)
                              (fun r => holdsAll db (S ++ [[r]]) filter) hrows_nd
                        cases hck_eq : ck with
                        | nil => exact absurd hck_eq hck_ne
                        | cons c crest =>
                          rw [hck_eq] at hkept_ck_nd
                          simp only [List.map_cons] at hkept_ck_nd
                          unfold evalSelect
                          apply congrArg (fun out => window off lim (orderRows ord (if d then uniqueBy id out else out)))
                          dsimp only [List.map_cons]
                          rw [ck_groupBy_of_nodup _ _ hkept_ck_nd,
                            ck_groupBy_of_nodup _ _ hkept_ks_nd]
                      · rfl
                | _ => simp [ck_findGroupByKey] at hfind

/-- **`groupByElimCandidateKeys_sound`**: dropping or minimizing `GROUP BY` using any valid
candidate key preserves `evalQuery db` row-for-row under `ValidDb`, `NotNullDb`, and
`ValidCandidateKeys`. -/
theorem groupByElimCandidateKeys_sound {m : Mapping} {extra : List CandidateKey} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (hck : ValidCandidateKeys m extra db) (q : Query) :
    evalQuery db (groupByElimCandidateKeys m extra q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl)
    (fun S q => ck_groupByElimSelect_sound hv hnn hck S q) [] q

end GroupBySoundness

/-! ## Part 4: Multi-Candidate-Key Self-Join Elimination -/

private def ck_tablesInFroms : List From → List String
  | [] => []
  | .item (.table tbl) :: rest => tbl :: ck_tablesInFroms rest
  | _ :: rest => ck_tablesInFroms rest

/-- Build a per-`Select` synthetic `Mapping` exposing every non-null candidate key of every inner
base table in `froms` as a `NodeMapping`, allowing reuse of `selfJoinElimOnSelect` and its
verified soundness theorem `selfJoinElimLoop_sound`. -/
private def ck_syntheticMapping (m : Mapping) (extra : List CandidateKey)
    (froms : List From) : Mapping :=
  let nodes := (ck_tablesInFroms froms).flatMap fun tbl =>
    (allNonNullCandidateKeys m extra tbl).map fun ks =>
      { label := tbl, table := tbl, key := ks, properties := [] }
  { nodes := nodes, edges := [], computed := [], tables := [] }

private def ck_selfJoinElimSelect (m : Mapping) (extra : List CandidateKey) (lvl : Nat) :
    Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) =>
    selfJoinElimOnSelect (ck_syntheticMapping m extra froms) lvl q
  | q => q

/-- **`selfJoinElimCandidateKeys`**: eliminates inner self-joins `t a JOIN t b ON a.ck = b.ck`
on ANY non-null candidate key `ck ∈ allNonNullCandidateKeys m extra t`, remapping `b`'s columns
to `a`'s and shifting later FROM positions down by 1. -/
def selfJoinElimCandidateKeys (m : Mapping) (extra : List CandidateKey) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (ck_selfJoinElimSelect m extra) 0

private theorem ck_selfJoinElimSelect_outputNames (m : Mapping) (extra : List CandidateKey)
    (lvl : Nat) :
    ∀ q : Select, (ck_selfJoinElimSelect m extra lvl q).outputNames = q.outputNames
  | .mk d items froms filter gb ob off lim => by
    simp only [ck_selfJoinElimSelect, selfJoinElimOnSelect]
    have hloop : ∀ (n : Nat) (s : Select),
        (selfJoinElimLoop (ck_syntheticMapping m extra froms) lvl n s).outputNames = s.outputNames := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro s
        unfold selfJoinElimLoop
        cases hstep : selfJoinElimStep (ck_syntheticMapping m extra froms) lvl s with
        | none => rfl
        | some s' =>
          rw [ih s']
          cases s with
          | unionAll _ _ _ => simp [selfJoinElimStep] at hstep
          | mk _ _ _ _ _ _ _ _ =>
            simp only [selfJoinElimStep] at hstep
            split at hstep
            · cases hstep; simp [Select.outputNames, itemsMapCols_names]
            · cases hstep
    exact hloop froms.length (.mk d items froms filter gb ob off lim)
  | .unionAll .. => rfl

theorem selfJoinElimCandidateKeys_outputNames (m : Mapping) (extra : List CandidateKey)
    (q : Query) :
    (selfJoinElimCandidateKeys m extra q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (ck_selfJoinElimSelect_outputNames m extra) 0 q

section SelfJoinSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ck_syntheticMapping_validDb {m : Mapping} {extra : List CandidateKey}
    {db : Tables α} (hv : ValidDb m db) (hnn : NotNullDb m db)
    (hck : ValidCandidateKeys m extra db) (froms : List From) :
    ValidDb (ck_syntheticMapping m extra froms) db := by
  refine ⟨?_, fun _ h => by cases h⟩
  intro nm hnm
  simp only [ck_syntheticMapping, List.mem_flatMap, List.mem_map] at hnm
  obtain ⟨tbl, _, ks, hks, rfl⟩ := hnm
  refine ⟨allNonNullCandidateKeys_notNull hv hnn hks, ?_⟩
  exact List.pairwise_map.mp (allCandidateKeys_nodup hv hnn hck (allNonNullCandidateKeys_subset hks))

/-- **`selfJoinElimCandidateKeys_sound`**: eliminating self-joins on any non-null candidate key
preserves `evalQuery db` row-for-row under `ValidDb`, `NotNullDb`, and `ValidCandidateKeys`. -/
theorem selfJoinElimCandidateKeys_sound {m : Mapping} {extra : List CandidateKey} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (hck : ValidCandidateKeys m extra db) (q : Query) :
    evalQuery db (selfJoinElimCandidateKeys m extra q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => by
    cases q with
    | unionAll _ _ _ => rfl
    | mk _ _ froms _ _ _ _ _ =>
      exact selfJoinElimLoop_sound (ck_syntheticMapping_validDb hv hnn hck froms)
        froms.length S _) [] q

end SelfJoinSoundness

/-! ## Part 5: Multi-Candidate-Key Unused `LEFT JOIN` Elimination -/

private def ck_splitLast? : List From → Option (List From × From)
  | [] => none
  | [f] => some ([], f)
  | f :: rest => (ck_splitLast? rest).map fun (pre, last) => (f :: pre, last)

private def ck_isColAt (lvl rPos : Nat) (col : String) : Expr → Bool
  | .col l p c => l == lvl && p == rPos && c == col
  | _ => false

/-- Match an equality `r.col = rhs` or `rhs = r.col` where `r` is at `(lvl, rPos)` and `rhs` only
references outer/earlier positions (`< rPos` at level `lvl`). -/
private def ck_matchEqCol (lvl rPos : Nat) (col : String) : Expr → Option Expr
  | .cmp .eq a b =>
    if ck_isColAt lvl rPos col a && b.scoped lvl rPos lvl then some b
    else if ck_isColAt lvl rPos col b && a.scoped lvl rPos lvl then some a
    else none
  | _ => none

private def ck_findOnRhs (lvl rPos : Nat) (col : String) (conjuncts : List Expr) : Option Expr :=
  conjuncts.findSome? (ck_matchEqCol lvl rPos col)

private def ck_optScoped (lvl rPos : Nat) : Option (List Expr) → Bool
  | none => true
  | some ks => exprsScoped lvl rPos lvl ks

private def ck_leftJoinElimStep (m : Mapping) (extra : List CandidateKey) (lvl : Nat) :
    Select → Option Select
  | .mk d items froms filter grp ord off lim =>
    match ck_splitLast? froms with
    | some (pre, .leftJoin [.table tbl] on) =>
      let rPos := width pre
      let onFs := flattenAndExpr on
      let unused :=
        exprsScoped lvl rPos lvl filter &&
        exprsScoped lvl rPos lvl (items.map Prod.fst) &&
        ck_optScoped lvl rPos grp
      let hasUniqueOn :=
        (allCandidateKeys m extra tbl).any fun ck =>
          ck.all fun c => (ck_findOnRhs lvl rPos c onFs).isSome
      if unused && hasUniqueOn then
        some (.mk d items pre filter grp ord off lim)
      else none
    | _ => none
  | .unionAll .. => none

private def ck_leftJoinElimLoop (m : Mapping) (extra : List CandidateKey) (lvl : Nat) :
    Nat → Select → Select
  | 0, q => q
  | n + 1, q =>
    match ck_leftJoinElimStep m extra lvl q with
    | some q' => ck_leftJoinElimLoop m extra lvl n q'
    | none => q

private def ck_leftJoinElimSelect (m : Mapping) (extra : List CandidateKey) (lvl : Nat) :
    Select → Select
  | q@(.mk _ _ froms _ _ _ _ _) => ck_leftJoinElimLoop m extra lvl froms.length q
  | q => q

/-- **`leftJoinElimCandidateKeys`**: eliminates trailing unused `LEFT JOIN t r ON outer.x = r.ck`
clauses whenever `r.ck` is ANY valid candidate key of `t` (`allCandidateKeys m extra t`) and
`r`'s columns are unused in `SELECT`, `WHERE`, and `GROUP BY`. -/
def leftJoinElimCandidateKeys (m : Mapping) (extra : List CandidateKey) (q : Query) : Query :=
  q.transformBottomUp (fun _ it => it) (ck_leftJoinElimSelect m extra) 0

private theorem ck_leftJoinElimStep_outputNames (m : Mapping) (extra : List CandidateKey)
    (lvl : Nat) :
    ∀ {q q' : Select}, ck_leftJoinElimStep m extra lvl q = some q' → q'.outputNames = q.outputNames
  | .mk .., _, h => by
    simp only [ck_leftJoinElimStep] at h
    split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h
  | .unionAll .., _, h => by simp [ck_leftJoinElimStep] at h

private theorem ck_leftJoinElimLoop_outputNames (m : Mapping) (extra : List CandidateKey)
    (lvl : Nat) :
    ∀ (n : Nat) (q : Select), (ck_leftJoinElimLoop m extra lvl n q).outputNames = q.outputNames
  | 0, _ => rfl
  | n + 1, q => by
    unfold ck_leftJoinElimLoop
    cases h : ck_leftJoinElimStep m extra lvl q with
    | none => rfl
    | some q' =>
      rw [ck_leftJoinElimLoop_outputNames m extra lvl n q',
        ck_leftJoinElimStep_outputNames m extra lvl h]

theorem leftJoinElimCandidateKeys_outputNames (m : Mapping) (extra : List CandidateKey)
    (q : Query) :
    (leftJoinElimCandidateKeys m extra q).outputNames = q.outputNames :=
  Select.transformBottomUp_outputNames _ _ (fun lvl q => by
    cases q with
    | mk _ _ froms _ _ _ _ _ => exact ck_leftJoinElimLoop_outputNames m extra lvl froms.length _
    | unionAll _ _ _ => rfl) 0 q

section LeftJoinSoundness
variable {α : Type} [Scalar α] [DecidableEq α]

private theorem ck_splitLast?_eq :
    ∀ {fs pre : List From} {last : From}, ck_splitLast? fs = some (pre, last) → fs = pre ++ [last]
  | [], _, _, h => by simp [ck_splitLast?] at h
  | [f], _, _, h => by simp [ck_splitLast?] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | f :: g :: rest, pre, last, h => by
    simp only [ck_splitLast?] at h
    cases hrec : ck_splitLast? (g :: rest) with
    | none => rw [hrec] at h; cases h
    | some p =>
      rw [hrec] at h
      cases h
      exact congrArg (f :: ·) (ck_splitLast?_eq hrec)

private theorem ck_isTrue_andCell_elim {a b : Option α} (h : isTrue (andCell a b) = true) :
    isTrue a = true ∧ isTrue b = true := by
  simp only [isTrue, andCell, boolCell] at h ⊢
  cases ha : truthOf a with
  | none =>
    cases hb : truthOf b with
    | none => rw [ha, hb] at h; simp [and3, truthOf] at h
    | some vb => cases vb <;> rw [ha, hb] at h <;> simp [and3, truthOf, Scalar.truth_ofBool] at h
  | some va =>
    cases hb : truthOf b with
    | none => cases va <;> rw [ha, hb] at h <;> simp [and3, truthOf, Scalar.truth_ofBool] at h
    | some vb =>
      cases va <;> cases vb <;> rw [ha, hb] at h <;> simp [and3, truthOf, Scalar.truth_ofBool] at h ⊢

private theorem ck_findSome?_mem {β γ : Type} {f : β → Option γ} {y : γ} :
    ∀ {xs : List β}, xs.findSome? f = some y → ∃ x ∈ xs, f x = some y
  | [], h => by simp at h
  | x :: rest, h => by
    simp only [List.findSome?_cons] at h
    cases hx : f x with
    | some v =>
      rw [hx] at h; cases h
      exact ⟨x, List.mem_cons_self .., hx⟩
    | none =>
      rw [hx] at h
      obtain ⟨x', hx', hf⟩ := ck_findSome?_mem h
      exact ⟨x', List.mem_cons_of_mem _ hx', hf⟩

private theorem ck_isTrue_of_mem_flattenAndExpr (db : Tables α) (T : Stack α) :
    ∀ {on e : Expr}, isTrue (evalExpr db T [] on) = true → e ∈ flattenAndExpr on →
      isTrue (evalExpr db T [] e) = true
  | .and a b, e, h, hmem => by
    simp only [evalExpr] at h
    obtain ⟨ha, hb⟩ := ck_isTrue_andCell_elim h
    simp only [flattenAndExpr, List.mem_append] at hmem
    rcases hmem with hmem | hmem
    · exact ck_isTrue_of_mem_flattenAndExpr db T ha hmem
    · exact ck_isTrue_of_mem_flattenAndExpr db T hb hmem
  | .col .., _, h, hmem | .lit _, _, h, hmem | .cmp .., _, h, hmem
  | .arith .., _, h, hmem | .or .., _, h, hmem | .not _, _, h, hmem
  | .isNull _, _, h, hmem | .isNotNull _, _, h, hmem | .caseWhen .., _, h, hmem
  | .size _, _, h, hmem | .abs _, _, h, hmem | .strPred .., _, h, hmem
  | .fn .., _, h, hmem | .countStar, _, h, hmem | .agg .., _, h, hmem
  | .exists _, _, h, hmem | .sub _, _, h, hmem | .array _, _, h, hmem => by
    simp only [flattenAndExpr, List.mem_singleton] at hmem
    subst hmem
    exact h

private theorem ck_length_filter_le_of_imp {β : Type} (p q : β → Bool)
    (himp : ∀ x, p x = true → q x = true) :
    ∀ xs : List β, (xs.filter p).length ≤ (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: rest => by
    have ih := ck_length_filter_le_of_imp p q himp rest
    simp only [List.filter_cons]
    cases hp : p x with
    | true =>
      rw [himp x hp]
      simp only [↓reduceIte, List.length_cons]
      omega
    | false =>
      cases hq : q x with
      | true => simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem ck_lookupCol_append_last (S : Stack α) (lv : Level α) (r : Row α) (c : String) :
    lookupCol (S ++ [lv ++ [r]]) S.length lv.length c = r c := by
  simp [lookupCol]

private theorem ck_leftJoin_atMostOne {m : Mapping} {extra : List CandidateKey} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (hck : ValidCandidateKeys m extra db)
    (S : Stack α) (pre : List From) (tbl : String) (on : Expr)
    (huniq : (allCandidateKeys m extra tbl).any (fun ck =>
      ck.all fun c => (ck_findOnRhs S.length (width pre) c (flattenAndExpr on)).isSome) = true) :
    AtMostOneMatch db S [.table tbl] on pre := by
  obtain ⟨ck, hck_mem, hall⟩ := List.any_eq_true.mp huniq
  have hnodup : UniqueKeyOn (db tbl) ck := allCandidateKeys_nodup hv hnn hck hck_mem
  intro lv hlv
  have hlen : lv.length = width pre := by
    simpa using evalFroms_width_eq db S pre 0 [[]]
      (fun x hx => by simp at hx; subst hx; rfl) lv hlv
  have hcross : crossItems db S [.table tbl] [lv] = (db tbl).map fun r => lv ++ [r] := by
    simp [crossItems, evalItem]
  rw [hcross, List.filter_map, List.length_map]
  let targetKey : List (Option α) := ck.map fun c =>
    match ck_findOnRhs S.length (width pre) c (flattenAndExpr on) with
    | some rhs => evalExpr db (S ++ [lv]) [] rhs
    | none => none
  have himp : ∀ r : Row α,
      isTrue (evalExpr db (S ++ [lv ++ [r]]) [] on) = true →
      decide (rowKey ck r = targetKey) = true := by
    intro r hon
    rw [decide_eq_true_eq]
    change ck.map r = targetKey
    simp only [targetKey]
    apply List.map_congr_left
    intro c hc
    have hsome := List.all_eq_true.mp hall c hc
    cases hfind : ck_findOnRhs S.length (width pre) c (flattenAndExpr on) with
    | none => rw [hfind] at hsome; simp at hsome
    | some rhs =>
      obtain ⟨e, he_mem, hmatch⟩ := ck_findSome?_mem hfind
      have he_true := ck_isTrue_of_mem_flattenAndExpr db (S ++ [lv ++ [r]]) hon he_mem
      have hrhs_eq : ∀ e' : Expr, e'.scoped S.length (width pre) S.length = true →
          evalExpr db (S ++ [lv ++ [r]]) [] e' = evalExpr db (S ++ [lv]) [] e' := by
        intro e' hsc
        exact evalExpr_ext db S.length (width pre) [r] e' (S ++ [lv]) (S ++ [lv ++ [r]]) [] []
          (Ext.last S lv [r]) (Wide.last S lv (width pre) (Nat.le_of_eq hlen.symm))
          (by simp [GrpExt]) (by simp [GrpWide]) (by simp) (by simpa using hsc)
      cases e with
      | cmp op a b =>
        cases op with
        | eq =>
          simp only [ck_matchEqCol] at hmatch
          split at hmatch
          · rename_i hcond
            cases hmatch
            simp only [Bool.and_eq_true] at hcond
            obtain ⟨hcol, hsc⟩ := hcond
            cases a with
            | col l p col' =>
              simp only [ck_isColAt, Bool.and_eq_true, beq_iff_eq] at hcol
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcol
              simp only [evalExpr] at he_true
              rw [← hlen, ck_lookupCol_append_last, hrhs_eq rhs hsc] at he_true
              obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp he_true
              simp [hx1, hx2]
            | _ => simp [ck_isColAt] at hcol
          · split at hmatch
            · rename_i _ hcond
              cases hmatch
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨hcol, hsc⟩ := hcond
              cases b with
              | col l p col' =>
                simp only [ck_isColAt, Bool.and_eq_true, beq_iff_eq] at hcol
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcol
                simp only [evalExpr] at he_true
                rw [cmpCell_eq_comm, ← hlen, ck_lookupCol_append_last, hrhs_eq rhs hsc] at he_true
                obtain ⟨x, hx1, hx2⟩ := (isTrue_cmpCell_eq_iff _ _).mp he_true
                simp [hx1, hx2]
              | _ => simp [ck_isColAt] at hcol
            · cases hmatch
        | _ => simp [ck_matchEqCol] at hmatch
      | _ => simp [ck_matchEqCol] at hmatch
  exact Nat.le_trans
    (ck_length_filter_le_of_imp _ _ himp (db tbl))
    (filter_length_le_one_of_uniqueKey hnodup targetKey)

private theorem ck_leftJoinElimStep_sound {m : Mapping} {extra : List CandidateKey}
    {db : Tables α} (hv : ValidDb m db) (hnn : NotNullDb m db)
    (hck : ValidCandidateKeys m extra db) {S : Stack α} {q q' : Select}
    (hstep : ck_leftJoinElimStep m extra S.length q = some q') :
    evalSelect db S q' = evalSelect db S q := by
  cases q with
  | unionAll _ _ _ => simp [ck_leftJoinElimStep] at hstep
  | mk d items froms filter grp ord off lim =>
    simp only [ck_leftJoinElimStep] at hstep
    split at hstep
    · rename_i pre tbl on hsplit
      split at hstep
      · rename_i hcond
        cases hstep
        simp only [Bool.and_eq_true] at hcond
        obtain ⟨⟨⟨hfilt, hitems⟩, hgrp⟩, huniq⟩ := hcond
        have hfroms : froms = pre ++ [.leftJoin [.table tbl] on] := ck_splitLast?_eq hsplit
        subst hfroms
        have hcard := ck_leftJoin_atMostOne hv hnn hck S pre tbl on huniq
        cases grp with
        | none =>
          exact (evalSelect_drop_unused_leftJoin db S d items pre [.table tbl] on filter none
            ord off lim hcard hfilt hitems trivial).symm
        | some ks =>
          exact (evalSelect_drop_unused_leftJoin db S d items pre [.table tbl] on filter (some ks)
            ord off lim hcard hfilt hitems hgrp).symm
      · cases hstep
    · cases hstep

private theorem ck_leftJoinElimLoop_sound {m : Mapping} {extra : List CandidateKey}
    {db : Tables α} (hv : ValidDb m db) (hnn : NotNullDb m db)
    (hck : ValidCandidateKeys m extra db) :
    ∀ (n : Nat) (S : Stack α) (q : Select),
      evalSelect db S (ck_leftJoinElimLoop m extra S.length n q) = evalSelect db S q
  | 0, _, _ => rfl
  | n + 1, S, q => by
    unfold ck_leftJoinElimLoop
    cases h : ck_leftJoinElimStep m extra S.length q with
    | none => rfl
    | some q' =>
      rw [ck_leftJoinElimLoop_sound hv hnn hck n S q',
        ck_leftJoinElimStep_sound hv hnn hck h]

/-- **`leftJoinElimCandidateKeys_sound`**: eliminating unused `LEFT JOIN`s whose `ON` clause
equates any valid candidate key of the joined table preserves `evalQuery db` row-for-row under
`ValidDb`, `NotNullDb`, and `ValidCandidateKeys`. -/
theorem leftJoinElimCandidateKeys_sound {m : Mapping} {extra : List CandidateKey} {db : Tables α}
    (hv : ValidDb m db) (hnn : NotNullDb m db) (hck : ValidCandidateKeys m extra db) (q : Query) :
    evalQuery db (leftJoinElimCandidateKeys m extra q) = evalQuery db q :=
  evalSelect_transformBottomUp (fun _ _ _ => rfl) (fun S q => by
    cases q with
    | unionAll _ _ _ => rfl
    | mk _ _ froms _ _ _ _ _ =>
      exact ck_leftJoinElimLoop_sound hv hnn hck froms.length S _) [] q

end LeftJoinSoundness

end CypherLean.Sql
