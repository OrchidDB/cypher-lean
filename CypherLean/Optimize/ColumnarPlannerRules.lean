import CypherLean.Optimize.JoinOrder
import CypherLean.Optimize.OrderContract

/-!
# Certified Columnar, Planner, Search, and Embedded-IVM Rules

Seven formally verified SQL optimizer, access-path, columnar, and embedded-IVM rules with
zero `sorry` and zero custom axioms:

1. **`subq.cost-based-unnest`**: Dual-form cost-based correlated vs. unnested subquery selection
   (`chooseUnnestPlan`, `costBasedUnnest_sound`, `costBasedUnnest_query_sound`).
2. **`access.custom-index-method`**: Declarative SQL pattern-matched custom index method registry
   (`CustomIndexMethod`, `matchCustomIndex`, `evalWithCustomIndex`, `customIndexMethod_sound`).
3. **`expr.sarg-sealing`**: Sealing large `IN`-list SARGs into an opaque `SealedSarg` during
   multi-pass expression rewriting (`SealedSarg`, `OrChain`, `sealInList`, `unsealSarg`,
   `sargSealUnseal_sound`, `sargEval_sound`).
4. **`phys.lookup-join`**: Batch replicated dimension-table lookup join for both `INNER JOIN`
   and `LEFT JOIN` (`dimLookup`, `batchDimLookupJoin`, `batchDimLeftLookupJoin`,
   `batchDimLookupJoin_sound`, `batchDimLeftLookupJoin_sound`).
5. **`col.filter-decompose-expr`**: `COALESCE` & `CONCAT` filter decomposition
   (`coalesceOpt`, `filterDecomposeCoalesce_sound`, `filterDecomposeCoalesce_rows_sound`,
   `IsStrPrefix`, `IsStrSuffix`, `filterDecomposeConcat_sound`).
6. **`col.join-filter-correlate`**: Broadcast RHS-to-LHS join-key `IN`-list correlation pushdown
   (`joinFilterCorrelate_sound`).
7. **`stream.vdbe-compiled-ivm`**: Embedded single-transaction Z-set IVM lowering and auxiliary
   value-multiset B-tree retractable `MIN`/`MAX` maintenance (`ZSetEntry`, `zsetApplyDelta`,
   `zsetFilter`, `zsetMap`, `zsetSum`, `zsetMultiplicity`, `embeddedZSetIvm_sound`,
   `retractableMinMax_sound`).
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## 1. `subq.cost-based-unnest`: Dual-Form Cost-Based Subquery Unnesting -/

section CostBasedUnnest

/-- Select the lower-cost plan between a correlated subquery plan and an unnested plan. -/
def chooseUnnestPlan {Plan : Type} (cost : Plan → Nat) (correlated unnested : Plan) : Plan :=
  if cost unnested ≤ cost correlated then unnested else correlated

/-- **`costBasedUnnest_sound` (`subq.cost-based-unnest`)**:
Given a correlated plan and a semantically equivalent unnested plan, selecting the lower-cost
plan under any cost model preserves exact query semantics. -/
theorem costBasedUnnest_sound {Plan Res : Type}
    (eval : Plan → Res) (cost : Plan → Nat) (correlated unnested : Plan)
    (heq : eval unnested = eval correlated) :
    eval (chooseUnnestPlan cost correlated unnested) = eval correlated := by
  unfold chooseUnnestPlan
  split
  · exact heq
  · rfl

/-- Specialization of `costBasedUnnest_sound` to SQL `Query` evaluation under `evalQuery`. -/
theorem costBasedUnnest_query_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (cost : Query → Nat) (correlated unnested : Query)
    (heq : evalQuery db unnested = evalQuery db correlated) :
    evalQuery db (chooseUnnestPlan cost correlated unnested) = evalQuery db correlated :=
  costBasedUnnest_sound (evalQuery db) cost correlated unnested heq

end CostBasedUnnest

/-! ## 2. `access.custom-index-method`: Declarative Custom Index Method Registry -/

section CustomIndexMethod

/-- A registered custom index access method matched declaratively by pattern name. -/
structure CustomIndexMethod (Row : Type) where
  name : String
  matchesPattern : String → Bool
  idxScan : Row → Bool

/-- Find the first registered custom index method matching a SQL predicate pattern. -/
def matchCustomIndex {Row : Type} (registry : List (CustomIndexMethod Row))
    (pat : String) : Option (CustomIndexMethod Row) :=
  registry.find? fun m => m.matchesPattern pat

/-- Execute a scan using a matched custom index method if one is registered, otherwise fall back
to scanning the base table with `baseFilter`. -/
def evalWithCustomIndex {Row : Type} (registry : List (CustomIndexMethod Row))
    (pat : String) (baseFilter : Row → Bool) (rows : List Row) : List Row :=
  match matchCustomIndex registry pat with
  | some m => rows.filter m.idxScan
  | none => rows.filter baseFilter

private theorem filter_ext {Row : Type} (p q : Row → Bool)
    (h : ∀ r, p r = true ↔ q r = true) :
    ∀ (rows : List Row), rows.filter p = rows.filter q
  | [] => rfl
  | r :: rs => by
    have hbool : p r = q r := by
      cases hp : p r <;> cases hq : q r
      · rfl
      · exfalso; have := (h r).mpr hq; rw [hp] at this; cases this
      · exfalso; have := (h r).mp hp; rw [hq] at this; cases this
      · rfl
    simp [List.filter_cons, hbool, filter_ext p q h rs]

/-- **`customIndexMethod_sound` (`access.custom-index-method`)**:
Whenever every registered custom index method matching `pat` satisfies the soundness contract
`∀ r, m.idxScan r = true ↔ baseFilter r = true`, replacing the base table scan + filter with
the custom index scan preserves exact rows. -/
theorem customIndexMethod_sound {Row : Type}
    (registry : List (CustomIndexMethod Row)) (pat : String)
    (baseFilter : Row → Bool) (rows : List Row)
    (hcontract : ∀ m ∈ registry, m.matchesPattern pat = true →
      ∀ r, m.idxScan r = true ↔ baseFilter r = true) :
    evalWithCustomIndex registry pat baseFilter rows = rows.filter baseFilter := by
  unfold evalWithCustomIndex
  cases hm : matchCustomIndex registry pat with
  | none => rfl
  | some m =>
    unfold matchCustomIndex at hm
    have hmem : m ∈ registry := List.mem_of_find?_eq_some hm
    have hpat : m.matchesPattern pat = true :=
      List.find?_some (p := fun (m : CustomIndexMethod Row) => m.matchesPattern pat) hm
    exact filter_ext m.idxScan baseFilter (hcontract m hmem hpat) rows

end CustomIndexMethod

/-! ## 3. `expr.sarg-sealing`: Sealing Large `IN`-List SARGs -/

section SargSealing

/-- An opaque sealed SARG representing a large `IN`-list `col ∈ vals`. -/
structure SealedSarg (α : Type) where
  colId : Nat
  vals : List α
  deriving DecidableEq, Repr

/-- Unsealed `OR`-chain representation of an `IN`-list equality predicate. -/
inductive OrChain (α : Type) where
  | falseLit : OrChain α
  | eqVal : Nat → α → OrChain α
  | or : OrChain α → OrChain α → OrChain α
  deriving DecidableEq, Repr

/-- Seal a column `IN`-list into an opaque `SealedSarg`. -/
def sealInList {α : Type} (colId : Nat) (vals : List α) : SealedSarg α :=
  { colId := colId, vals := vals }

/-- Unseal a `SealedSarg` back into an explicit `OR`-chain of equality predicates. -/
def unsealSarg {α : Type} (s : SealedSarg α) : OrChain α :=
  s.vals.foldr (fun v acc => OrChain.or (OrChain.eqVal s.colId v) acc) OrChain.falseLit

/-- Evaluate an unsealed `OR`-chain against a column environment. -/
def evalOrChain {α : Type} [DecidableEq α] (env : Nat → α) : OrChain α → Bool
  | .falseLit => false
  | .eqVal c v => env c == v
  | .or l r => evalOrChain env l || evalOrChain env r

/-- Evaluate a `SealedSarg` directly against a column environment. -/
def evalSealedSarg {α : Type} [DecidableEq α] (env : Nat → α) (s : SealedSarg α) : Bool :=
  s.vals.any (fun v => env s.colId == v)

/-- **`sargSealUnseal_sound` (`expr.sarg-sealing`)**:
Sealing a large `IN`-list into a `SealedSarg` and unsealing it back into an `OR`-chain
preserves exact boolean semantics. -/
theorem sargSealUnseal_sound {α : Type} [DecidableEq α]
    (env : Nat → α) (colId : Nat) (vals : List α) :
    evalOrChain env (unsealSarg (sealInList colId vals)) =
      evalSealedSarg env (sealInList colId vals) := by
  induction vals with
  | nil => rfl
  | cons v vs ih =>
    simp only [sealInList, unsealSarg, evalSealedSarg, List.foldr_cons, List.any_cons,
      evalOrChain] at ih ⊢
    rw [ih]

/-- **`sargEval_sound` (`expr.sarg-sealing`)**:
Evaluating a sealed `IN`-list SARG directly holds if and only if the column value belongs
to the `IN`-list. -/
theorem sargEval_sound {α : Type} [DecidableEq α]
    (env : Nat → α) (colId : Nat) (vals : List α) :
    evalSealedSarg env (sealInList colId vals) = true ↔ env colId ∈ vals := by
  unfold evalSealedSarg sealInList
  simp [List.any_eq_true]

end SargSealing

/-! ## 4. `phys.lookup-join`: Batch Replicated Dimension-Table Lookup Join -/

section LookupJoin

/-- Direct key lookup into a replicated dimension table. -/
def dimLookup {D K : Type} [DecidableEq K] (dimKey : D → K) (dims : List D) (k : K) : Option D :=
  dims.find? fun d => dimKey d == k

/-- Batch inner lookup join: probe `dimLookup` once per fact row. -/
def batchDimLookupJoin {F D K : Type} [DecidableEq K]
    (factKey : F → K) (dimKey : D → K) (facts : List F) (dims : List D) : List (F × D) :=
  facts.flatMap fun f =>
    match dimLookup dimKey dims (factKey f) with
    | some d => [(f, d)]
    | none => []

/-- Batch left lookup join: probe `dimLookup` once per fact row, preserving unmatched facts as
`none`. -/
def batchDimLeftLookupJoin {F D K : Type} [DecidableEq K]
    (factKey : F → K) (dimKey : D → K) (facts : List F) (dims : List D) : List (F × Option D) :=
  facts.map fun f => (f, dimLookup dimKey dims (factKey f))

private theorem filter_eq_nil_of_not_mem_map {D K : Type} [DecidableEq K]
    (dimKey : D → K) (k : K) :
    ∀ (ds : List D), k ∉ ds.map dimKey → ds.filter (fun d => dimKey d == k) = []
  | [], _ => rfl
  | d :: ds, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : (dimKey d == k) = false := by
      cases h : (dimKey d == k)
      · rfl
      · exfalso; exact hnot.1 (beq_iff_eq.mp h).symm
    simp [List.filter_cons, hne, filter_eq_nil_of_not_mem_map dimKey k ds hnot.2]

private theorem filter_eq_find_toList_of_nodup {D K : Type} [DecidableEq K]
    (dimKey : D → K) (k : K) :
    ∀ (dims : List D), (dims.map dimKey).Nodup →
      dims.filter (fun d => dimKey d == k) =
        match dimLookup dimKey dims k with
        | some d => [d]
        | none => []
  | [], _ => rfl
  | d :: ds, hnodup => by
    simp only [List.map_cons, List.nodup_cons] at hnodup
    unfold dimLookup
    simp only [List.filter_cons, List.find?_cons]
    cases hdk : (dimKey d == k) with
    | true =>
      have hk : dimKey d = k := beq_iff_eq.mp hdk
      subst hk
      simp [filter_eq_nil_of_not_mem_map dimKey (dimKey d) ds hnodup.1]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact filter_eq_find_toList_of_nodup dimKey k ds hnodup.2

/-- **`batchDimLookupJoin_sound` (`phys.lookup-join`)**:
When the dimension table has unique join keys (`(dims.map dimKey).Nodup`), replacing a general
nested-loop equi-join with `batchDimLookupJoin` preserves exact join rows. -/
theorem batchDimLookupJoin_sound {F D K : Type} [DecidableEq K]
    (factKey : F → K) (dimKey : D → K) (facts : List F) (dims : List D)
    (huniq : (dims.map dimKey).Nodup) :
    batchDimLookupJoin factKey dimKey facts dims =
      (facts.flatMap fun f =>
        (dims.filter fun d => dimKey d == factKey f).map fun d => (f, d)) := by
  unfold batchDimLookupJoin
  induction facts with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.flatMap_cons]
    rw [ih, filter_eq_find_toList_of_nodup dimKey (factKey f) dims huniq]
    cases dimLookup dimKey dims (factKey f) <;> rfl

/-- **`batchDimLeftLookupJoin_sound` (`phys.lookup-join`)**:
When the dimension table has unique join keys, `batchDimLeftLookupJoin` preserves exact
`LEFT JOIN` semantics with `Option`. -/
theorem batchDimLeftLookupJoin_sound {F D K : Type} [DecidableEq K]
    (factKey : F → K) (dimKey : D → K) (facts : List F) (dims : List D)
    (huniq : (dims.map dimKey).Nodup) :
    batchDimLeftLookupJoin factKey dimKey facts dims =
      (facts.flatMap fun f =>
        match dims.filter (fun d => dimKey d == factKey f) with
        | [] => [(f, none)]
        | ms => ms.map fun d => (f, some d)) := by
  unfold batchDimLeftLookupJoin
  induction facts with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.flatMap_cons]
    rw [ih, filter_eq_find_toList_of_nodup dimKey (factKey f) dims huniq]
    cases dimLookup dimKey dims (factKey f) <;> rfl

end LookupJoin

/-! ## 5. `col.filter-decompose-expr`: `COALESCE` & `CONCAT` Filter Decomposition -/

section FilterDecomposeExpr

/-- Two-argument SQL `COALESCE(a, b)` over nullable (`Option`) values. -/
def coalesceOpt {α : Type} (a b : Option α) : Option α :=
  match a with
  | some x => some x
  | none => b

/-- **`filterDecomposeCoalesce_sound` (`col.filter-decompose-expr`)**:
`COALESCE(a, b) = v` holds if and only if `a = v` or (`a IS NULL` and `b = v`). -/
theorem filterDecomposeCoalesce_sound {α : Type} (a b : Option α) (v : α) :
    coalesceOpt a b = some v ↔ a = some v ∨ (a = none ∧ b = some v) := by
  cases a <;> simp [coalesceOpt]

/-- Row-level filter equivalence for `COALESCE(colA, colB) = v` decomposition. -/
theorem filterDecomposeCoalesce_rows_sound {Row α : Type} [DecidableEq α]
    (rows : List Row) (colA colB : Row → Option α) (v : α) :
    (rows.filter fun r => coalesceOpt (colA r) (colB r) == some v) =
      (rows.filter fun r => (colA r == some v) || (colA r == none && colB r == some v)) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons, ih]
    cases colA r <;> simp [coalesceOpt]

/-- String prefix predicate: `p` is a prefix of `s`. -/
def IsStrPrefix (p s : String) : Prop :=
  ∃ rest : String, p ++ rest = s

/-- String suffix predicate: `suf` is a suffix of `s`. -/
def IsStrSuffix (suf s : String) : Prop :=
  ∃ pre : String, pre ++ suf = s

/-- **`filterDecomposeConcat_sound` (`col.filter-decompose-expr`)**:
`CONCAT(a, b) = c` implies prefix/suffix and length bounds (`a` is a prefix of `c`, `b` is a
suffix of `c`, and both have length `≤ c.length`), enabling index and zone-map range pruning. -/
theorem filterDecomposeConcat_sound (a b c : String) (h : a ++ b = c) :
    IsStrPrefix a c ∧ IsStrSuffix b c ∧ a.length ≤ c.length ∧ b.length ≤ c.length := by
  have hlen : a.length + b.length = c.length := by
    rw [← h, String.length_append]
  refine ⟨⟨b, h⟩, ⟨a, h⟩, ?_, ?_⟩ <;> omega

end FilterDecomposeExpr

/-! ## 6. `col.join-filter-correlate`: Broadcast RHS-to-LHS Join-Key `IN`-List Pushdown -/

section JoinFilterCorrelate

private theorem filter_join_eq_nil_of_not_contains {R K : Type} [DecidableEq K]
    (keyR : R → K) (k : K) :
    ∀ (rhs : List R), (rhs.map keyR).contains k = false →
      rhs.filter (fun r => k == keyR r) = []
  | [], _ => rfl
  | r :: rs, hnc => by
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at hnc
    have hne : (k == keyR r) = false := hnc.1
    simp [List.filter_cons, hne, filter_join_eq_nil_of_not_contains keyR k rs hnc.2]

/-- **`joinFilterCorrelate_sound` (`col.join-filter-correlate`)**:
Pushing the broadcast join-key `IN`-list predicate `lhs.k ∈ { rhs.k | rhs ∈ R }` into the LHS
scan before evaluating `L ⋈ R` preserves exact join results. -/
theorem joinFilterCorrelate_sound {L R K : Type} [DecidableEq K]
    (keyL : L → K) (keyR : R → K) (lhs : List L) (rhs : List R) :
    ((lhs.filter fun l => (rhs.map keyR).contains (keyL l)).flatMap fun l =>
      (rhs.filter fun r => keyL l == keyR r).map fun r => (l, r)) =
    (lhs.flatMap fun l =>
      (rhs.filter fun r => keyL l == keyR r).map fun r => (l, r)) := by
  induction lhs with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases hc : (rhs.map keyR).contains (keyL l) with
    | true =>
      simp only [↓reduceIte, List.flatMap_cons, ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [filter_join_eq_nil_of_not_contains keyR (keyL l) rhs hc]
      simp only [List.map_nil, List.nil_append]
      exact ih

end JoinFilterCorrelate

/-! ## 7. `stream.vdbe-compiled-ivm`: Embedded Single-Transaction Z-Set IVM Lowering -/

section EmbeddedZSetIvm

/-- A weighted Z-set entry `(row, weight)` where positive weight denotes insertion and negative
weight denotes deletion/retraction. -/
structure ZSetEntry (Row : Type) where
  row : Row
  weight : Int
  deriving DecidableEq, Repr

/-- Apply a delta Z-set to a base Z-set in a single transaction. -/
def zsetApplyDelta {Row : Type} (base delta : List (ZSetEntry Row)) : List (ZSetEntry Row) :=
  base ++ delta

/-- Filter a Z-set by row predicate `p`. -/
def zsetFilter {Row : Type} (p : Row → Bool) (zs : List (ZSetEntry Row)) :
    List (ZSetEntry Row) :=
  zs.filter fun e => p e.row

/-- Project a Z-set through `proj`, preserving entry weights. -/
def zsetMap {Row Row' : Type} (proj : Row → Row') (zs : List (ZSetEntry Row)) :
    List (ZSetEntry Row') :=
  zs.map fun e => { row := proj e.row, weight := e.weight }

/-- Weighted sum over a Z-set: `∑ (r, w) ∈ zs, val r * w`. -/
def zsetSum {Row : Type} (val : Row → Int) (zs : List (ZSetEntry Row)) : Int :=
  zs.foldl (fun acc e => acc + val e.row * e.weight) 0

/-- Net multiplicity of a value `x` in a Z-set (sum of weights for entries matching `x`). -/
def zsetMultiplicity {β : Type} [DecidableEq β] (zs : List (ZSetEntry β)) (x : β) : Int :=
  (zs.filter fun e => e.row == x).foldl (fun acc e => acc + e.weight) 0

private theorem zsetSum_shift {Row : Type} (val : Row → Int) :
    ∀ (zs : List (ZSetEntry Row)) (init : Int),
      zs.foldl (fun acc e => acc + val e.row * e.weight) init =
        init + zs.foldl (fun acc e => acc + val e.row * e.weight) 0
  | [], init => by simp
  | e :: es, init => by
    simp only [List.foldl_cons, Int.zero_add]
    rw [zsetSum_shift val es (init + val e.row * e.weight),
      zsetSum_shift val es (val e.row * e.weight)]
    omega

private theorem zsetSum_append {Row : Type} (val : Row → Int)
    (xs ys : List (ZSetEntry Row)) :
    zsetSum val (xs ++ ys) = zsetSum val xs + zsetSum val ys := by
  unfold zsetSum
  rw [List.foldl_append, zsetSum_shift]

/-- **`embeddedZSetIvm_sound` (`stream.vdbe-compiled-ivm`)**:
Incremental filter + project + weighted sum maintenance over a Z-set delta equals full
recomputation on `zsetApplyDelta base delta`. -/
theorem embeddedZSetIvm_sound {Row Row' : Type}
    (p : Row → Bool) (proj : Row → Row') (val : Row' → Int)
    (base delta : List (ZSetEntry Row)) :
    zsetSum val (zsetMap proj (zsetFilter p (zsetApplyDelta base delta))) =
      zsetSum val (zsetMap proj (zsetFilter p base)) +
      zsetSum val (zsetMap proj (zsetFilter p delta)) := by
  unfold zsetApplyDelta zsetFilter zsetMap
  rw [List.filter_append, List.map_append, zsetSum_append]

private theorem getLast?_eq_some_getLast {β : Type} :
    ∀ (xs : List β) (hne : xs ≠ []), xs.getLast? = some (xs.getLast hne)
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | _ :: y :: ys, _ => getLast?_eq_some_getLast (y :: ys) (List.cons_ne_nil y ys)

private theorem pairwise_le_getLast {β : Type} (le : β → β → Bool)
    (hrefl : ∀ x, le x x = true) :
    ∀ (xs : List β) (hne : xs ≠ []),
      xs.Pairwise (fun a b => le a b = true) →
      ∀ z ∈ xs, le z (xs.getLast hne) = true
  | [], hne, _, _, _ => absurd rfl hne
  | [x], _, _, z, hz => by
    simp only [List.mem_singleton] at hz
    subst hz
    exact hrefl z
  | x :: y :: ys, _, hpw, z, hz => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact hpw.1 _ (List.getLast_mem (List.cons_ne_nil y ys))
    · exact pairwise_le_getLast le hrefl (y :: ys) (List.cons_ne_nil y ys) hpw.2 z hmem

/-- **`retractableMinMax_sound` (`stream.vdbe-compiled-ivm`)**:
If an auxiliary value-multiset B-tree `btree` is maintained sorted ascending under `le` and
contains exactly the live values with positive net multiplicity in `zsetApplyDelta base delta`,
then:
- `btree.head?` returns the exact minimum live value (or `none` iff no live values exist), and
- `btree.getLast?` returns the exact maximum live value (or `none` iff no live values exist). -/
theorem retractableMinMax_sound {β : Type} [DecidableEq β]
    (le : β → β → Bool)
    (hrefl : ∀ x, le x x = true)
    (base delta : List (ZSetEntry β))
    (btree : List β)
    (hsorted : btree.Pairwise (fun a b => le a b = true))
    (hlive : ∀ x, x ∈ btree ↔ zsetMultiplicity (zsetApplyDelta base delta) x > 0) :
    (match btree.head? with
      | none => ∀ x, ¬ (zsetMultiplicity (zsetApplyDelta base delta) x > 0)
      | some m => zsetMultiplicity (zsetApplyDelta base delta) m > 0 ∧
          ∀ x, zsetMultiplicity (zsetApplyDelta base delta) x > 0 → le m x = true) ∧
    (match btree.getLast? with
      | none => ∀ x, ¬ (zsetMultiplicity (zsetApplyDelta base delta) x > 0)
      | some M => zsetMultiplicity (zsetApplyDelta base delta) M > 0 ∧
          ∀ x, zsetMultiplicity (zsetApplyDelta base delta) x > 0 → le x M = true) := by
  cases hbt : btree with
  | nil =>
    simp only [List.head?_nil, List.getLast?_nil]
    have hnone : ∀ x, ¬ (zsetMultiplicity (zsetApplyDelta base delta) x > 0) := by
      intro x hx
      have := (hlive x).mpr hx
      rw [hbt] at this
      cases this
    exact ⟨hnone, hnone⟩
  | cons h t =>
    have hne : h :: t ≠ [] := List.cons_ne_nil h t
    have hpw : (h :: t).Pairwise (fun a b => le a b = true) := hbt ▸ hsorted
    rw [List.head?_cons, getLast?_eq_some_getLast (h :: t) hne]
    constructor
    · refine ⟨(hlive h).mp (hbt ▸ List.mem_cons_self ..), ?_⟩
      intro x hx
      have hmem : x ∈ h :: t := hbt ▸ (hlive x).mpr hx
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact hrefl x
      · exact (List.pairwise_cons.mp hpw).1 x ht
    · refine ⟨(hlive ((h :: t).getLast hne)).mp (hbt ▸ List.getLast_mem hne), ?_⟩
      intro x hx
      have hmem : x ∈ h :: t := hbt ▸ (hlive x).mpr hx
      exact pairwise_le_getLast le hrefl (h :: t) hne hpw x hmem

end EmbeddedZSetIvm

end CypherLean.Sql
