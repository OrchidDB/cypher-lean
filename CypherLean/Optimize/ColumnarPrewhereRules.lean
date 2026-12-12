import CypherLean.Sql

/-!
# Certified Columnar Storage, Prewhere, and Rollup Optimization Rules

Nine formally verified columnar storage and rewrite optimizations with zero `sorry`
and zero custom axioms:

1. **`col.prewhere-stage`**: ClickHouse-style multi-stage `PREWHERE` / `WHERE` predicate
   splitting and cost-ordered stage execution (`PrewhereStage`, `splitPrewhere`,
   `evalPrewhereStages`, `prewhereStage_sound`, `prewhereMultiStage_sound`,
   `splitPrewhere_sound`), plus concrete SQL-IR helper `clickhousePrewhereSplit` and
   `clickhousePrewhereSplit_sound` / `clickhousePrewhereSplit_filter_sound`.
2. **`col.subcolumn-prune`**: Typed JSON/Map/Variant subcolumn path pruning
   (`pruneSubcolumns`, `subcolumnPrune_sound`, `subcolumnPrune_rows_sound`).
3. **`col.json-regex-coalesce`**: Single-pass multi-path JSON / multi-capture regex
   extraction coalescing (`coalesceMultiExtract`, `coalescePairExtract`,
   `jsonRegexCoalesce_sound`, `jsonRegexCoalesce_pair_sound`).
4. **`col.global-dict`**: Global / `LowCardinality` dictionary-code rewrite across
   filter, equi-join, and `GROUP BY` (`DictCodec`, `dictEncodeFilter_sound`,
   `dictEncodeJoin_sound`, `dictEncodeGroupBy_sound`).
5. **`col.metadata-agg`**: Certified exact-metadata `COUNT(*)`, `MIN`, `MAX` folding
   from partition/segment headers (`SegmentMeta`, `metadataCount_sound`,
   `metadataMin_sound`, `metadataMax_sound`).
6. **`col.agg-table-elim`**: `AggregatingMergeTree` / Aggregate-Key pre-aggregation
   routing and redundant aggregation elimination (`AggMonoid`, `aggStateMerge_sound`,
   `aggTableElim_sound`).
7. **`col.colocated-shard`**: Shard/bucket colocation metadata (`ShardKeySpec`,
   `isColocated`) eliminating network shuffle on colocated equi-joins
   (`colocatedJoin_sound`) and local `GROUP BY` (`colocatedGroupBy_sound`).
8. **`col.sort-key-prefix`**: Physical table sort-key prefix declaration (`TableSortKey`)
   enabling binary-search range narrowing (`sortKeyPrefixRange_sound`) and
   order-preserving streaming aggregation (`sortKeyOrderedAgg_sound`).
9. **`col.rollup-rewrite`**: Storage-level `PROJECTION` / `-State`/`-Merge` rollup
   routing (`evalProjectionRollup`, `storageProjectionRollup_sound`).
-/

namespace CypherLean.Sql

open CypherLean

set_option linter.unusedSectionVars false

/-! ## 1. `col.prewhere-stage`: ClickHouse Multi-Stage `PREWHERE` Splitting -/

section PrewhereStage

/-- A single predicate stage with column I/O cost, selectivity rank (lower = more selective),
and `PREWHERE` eligibility flag. -/
structure PrewhereStage (β : Type) where
  pred : β → Bool
  colCost : Nat
  selectivityRank : Nat
  eligible : Bool := true

/-- Sequential staged filtering: evaluate each stage in order on surviving rows. -/
def evalPrewhereStages {β : Type} (stages : List (PrewhereStage β)) (rows : List β) : List β :=
  stages.foldl (fun acc s => acc.filter s.pred) rows

/-- Lexicographic cost comparator: cheaper column I/O first, then more selective. -/
def stageCostLe {β : Type} (a b : PrewhereStage β) : Bool :=
  a.colCost < b.colCost || (a.colCost == b.colCost && a.selectivityRank ≤ b.selectivityRank)

private def insertStage {β : Type} (s : PrewhereStage β) :
    List (PrewhereStage β) → List (PrewhereStage β)
  | [] => [s]
  | x :: xs => if stageCostLe s x then s :: x :: xs else x :: insertStage s xs

/-- Insertion-sort stages by `(colCost, selectivityRank)`. -/
def sortPrewhereStages {β : Type} : List (PrewhereStage β) → List (PrewhereStage β)
  | [] => []
  | s :: ss => insertStage s (sortPrewhereStages ss)

private theorem insertStage_perm {β : Type} (s : PrewhereStage β) :
    ∀ xs : List (PrewhereStage β), (insertStage s xs).Perm (s :: xs)
  | [] => List.Perm.refl _
  | x :: xs => by
    unfold insertStage
    cases stageCostLe s x with
    | true => exact List.Perm.refl _
    | false =>
      exact ((insertStage_perm s xs).cons x).trans (List.Perm.swap s x xs)

theorem sortPrewhereStages_perm {β : Type} :
    ∀ stages : List (PrewhereStage β), (sortPrewhereStages stages).Perm stages
  | [] => List.Perm.refl _
  | s :: ss =>
    (insertStage_perm s (sortPrewhereStages ss)).trans ((sortPrewhereStages_perm ss).cons s)

/-- Split a conjunction of predicate stages into `(prewhere, residualWhere)`, with
eligible `PREWHERE` stages ordered by column I/O cost and selectivity. -/
def splitPrewhere {β : Type} (stages : List (PrewhereStage β)) :
    List (PrewhereStage β) × List (PrewhereStage β) :=
  let pre := stages.filter fun s => s.eligible
  let res := stages.filter fun s => !s.eligible
  (sortPrewhereStages pre, res)

private theorem filter_filter_eq_and {β : Type} (p1 p2 : β → Bool) :
    ∀ rows : List β, (rows.filter p1).filter p2 = rows.filter (fun r => p1 r && p2 r)
  | [] => rfl
  | r :: rs => by
    simp only [List.filter_cons]
    cases hp1 : p1 r <;> cases hp2 : p2 r <;> simp [hp1, hp2, filter_filter_eq_and p1 p2 rs]

private theorem filter_comm {β : Type} (p1 p2 : β → Bool) (rows : List β) :
    (rows.filter p1).filter p2 = (rows.filter p2).filter p1 := by
  rw [filter_filter_eq_and, filter_filter_eq_and]
  congr 1; funext r; exact Bool.and_comm (p1 r) (p2 r)

/-- **`prewhereStage_sound` (`col.prewhere-stage`)**:
Splitting `p1 ∧ p2` into `PREWHERE p1` followed by `WHERE p2` equals `WHERE p1 ∧ p2`,
preserving the exact row list and order. -/
theorem prewhereStage_sound {β : Type} (rows : List β) (p1 p2 : β → Bool) :
    (rows.filter p1).filter p2 = rows.filter (fun r => p1 r && p2 r) :=
  filter_filter_eq_and p1 p2 rows

/-- **`prewhereMultiStage_sound` (`col.prewhere-stage`)**:
Any permutation of pure predicate stages (e.g. reordered by column I/O cost and selectivity)
produces the exact same filtered row list in the exact same order. -/
theorem prewhereMultiStage_sound {β : Type} (rows : List β)
    (s1 s2 : List (PrewhereStage β)) (hperm : s1.Perm s2) :
    evalPrewhereStages s1 rows = evalPrewhereStages s2 rows := by
  induction hperm generalizing rows with
  | nil => rfl
  | cons x _ ih =>
    simp only [evalPrewhereStages, List.foldl_cons]
    exact ih (rows.filter x.pred)
  | swap x y l =>
    simp only [evalPrewhereStages, List.foldl_cons]
    rw [filter_comm y.pred x.pred rows]
  | trans _ _ ih1 ih2 =>
    exact (ih1 rows).trans (ih2 rows)

private theorem filter_partition_perm {β : Type} (p : β → Bool) :
    ∀ xs : List β, ((xs.filter p) ++ (xs.filter fun x => !p x)).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => by
    simp only [List.filter_cons]
    cases p x with
    | true =>
      simp only [Bool.not_true, List.cons_append]
      exact (filter_partition_perm p xs).cons x
    | false =>
      simp only [Bool.not_false]
      exact (List.perm_middle).trans ((filter_partition_perm p xs).cons x)

/-- **`splitPrewhere_sound` (`col.prewhere-stage`)**:
Executing the cost-ordered `PREWHERE` stages from `splitPrewhere` followed by the residual
`WHERE` stages equals executing all original stages. -/
theorem splitPrewhere_sound {β : Type} (rows : List β) (stages : List (PrewhereStage β)) :
    evalPrewhereStages (splitPrewhere stages).2
      (evalPrewhereStages (splitPrewhere stages).1 rows) =
    evalPrewhereStages stages rows := by
  have happ :
      evalPrewhereStages (splitPrewhere stages).2
        (evalPrewhereStages (splitPrewhere stages).1 rows) =
      evalPrewhereStages ((splitPrewhere stages).1 ++ (splitPrewhere stages).2) rows := by
    simp [evalPrewhereStages, List.foldl_append]
  rw [happ]
  apply prewhereMultiStage_sound
  unfold splitPrewhere
  have h1 : (sortPrewhereStages (stages.filter fun s => s.eligible)).Perm
      (stages.filter fun s => s.eligible) := sortPrewhereStages_perm _
  exact (h1.append_right _).trans (filter_partition_perm (fun s => s.eligible) stages)

/-! ### Concrete SQL-IR ClickHouse `PREWHERE` Splitter -/

private def nonDeterministicFns : List String :=
  ["rand", "random", "now", "uuid", "generateuuidv4"]

mutual
/-- Returns `true` iff a SQL `Expr` is deterministic and contains no subqueries or
aggregates, making it eligible for ClickHouse `PREWHERE` pushdown on single-table scans. -/
def exprPrewhereEligible : Expr → Bool
  | .col _ _ _ | .lit _ => true
  | .cmp _ a b | .arith _ a b | .and a b | .or a b =>
    exprPrewhereEligible a && exprPrewhereEligible b
  | .not a | .isNull a | .isNotNull a | .size a | .abs a =>
    exprPrewhereEligible a
  | .caseWhen arms e =>
    armsPrewhereEligible arms && exprPrewhereEligible e
  | .fn name args =>
    !(nonDeterministicFns.contains name.toLower) && exprsPrewhereEligible args
  | .array xs => exprsPrewhereEligible xs
  -- Keep expensive wide-column string scans (`positionUTF8`/`LIKE`) and subqueries in `WHERE`.
  | .strPred _ _ _ | .countStar | .agg _ _ | .exists _ | .sub _ => false

def armsPrewhereEligible : List (Expr × Expr) → Bool
  | [] => true
  | (c, v) :: rest =>
    exprPrewhereEligible c && exprPrewhereEligible v && armsPrewhereEligible rest

def exprsPrewhereEligible : List Expr → Bool
  | [] => true
  | e :: rest => exprPrewhereEligible e && exprsPrewhereEligible rest
end

/-- Priority rank for ClickHouse `PREWHERE` ordering (lower executes first):
- `0`: equality (`=`) and null checks (`IS NULL` / `IS NOT NULL`)
- `1`: range / inequality comparisons (`<>`, `<`, `<=`, `>`, `>=`)
- `2`: string / `LIKE` predicates
- `3`: general eligible predicates -/
def exprPrewherePriority : Expr → Nat
  | .isNull _ | .isNotNull _ | .cmp .eq _ _ => 0
  | .cmp .ne _ _ | .cmp .lt _ _ | .cmp .le _ _ | .cmp .gt _ _ | .cmp .ge _ _ => 1
  | .strPred _ _ _ => 2
  | _ => 3

private def insertExprByPriority (e : Expr) : List Expr → List Expr
  | [] => [e]
  | x :: xs =>
    if exprPrewherePriority e ≤ exprPrewherePriority x then
      e :: x :: xs
    else
      x :: insertExprByPriority e xs

private def sortExprsByPriority : List Expr → List Expr
  | [] => []
  | e :: es => insertExprByPriority e (sortExprsByPriority es)

private theorem insertExprByPriority_perm (e : Expr) :
    ∀ xs : List Expr, (insertExprByPriority e xs).Perm (e :: xs)
  | [] => List.Perm.refl _
  | x :: xs => by
    unfold insertExprByPriority
    by_cases h : exprPrewherePriority e ≤ exprPrewherePriority x
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact ((insertExprByPriority_perm e xs).cons x).trans (List.Perm.swap e x xs)

private theorem sortExprsByPriority_perm :
    ∀ es : List Expr, (sortExprsByPriority es).Perm es
  | [] => List.Perm.refl _
  | e :: es =>
    (insertExprByPriority_perm e (sortExprsByPriority es)).trans
      ((sortExprsByPriority_perm es).cons e)

/-- Concrete SQL-IR splitter for ClickHouse single-table scans: partitions `preds` into
`(prewhere, residualWhere)` where deterministic subquery-free predicates go to `prewhere`
ordered with equality/`IS NULL` before range/`LIKE`/general predicates. -/
def clickhousePrewhereSplit (preds : List Expr) : List Expr × List Expr :=
  let eligible := preds.filter exprPrewhereEligible
  let residual := preds.filter fun e => !exprPrewhereEligible e
  (sortExprsByPriority eligible, residual)

theorem clickhousePrewhereSplit_perm (preds : List Expr) :
    ((clickhousePrewhereSplit preds).1 ++ (clickhousePrewhereSplit preds).2).Perm preds := by
  unfold clickhousePrewhereSplit
  exact ((sortExprsByPriority_perm _).append_right _).trans
    (filter_partition_perm exprPrewhereEligible preds)

private theorem holdsAll_append_eq {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ a b : List Expr, holdsAll db S (a ++ b) = (holdsAll db S a && holdsAll db S b)
  | [], b => by simp [holdsAll]
  | e :: es, b => by
    simp only [List.cons_append, holdsAll, holdsAll_append_eq db S es b, Bool.and_assoc]

private theorem holdsAll_perm {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) {a b : List Expr} (h : a.Perm b) :
    holdsAll db S a = holdsAll db S b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [holdsAll, ih]
  | swap x y l =>
    simp only [holdsAll, ← Bool.and_assoc]
    rw [Bool.and_comm (isTrue (evalExpr db S [] y)) (isTrue (evalExpr db S [] x))]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **`clickhousePrewhereSplit_sound` (`col.prewhere-stage`)**:
Conjoining the `PREWHERE` and residual `WHERE` lists returned by `clickhousePrewhereSplit`
has the exact same truth value under `holdsAll` as the original predicate list. -/
theorem clickhousePrewhereSplit_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (preds : List Expr) :
    (holdsAll db S (clickhousePrewhereSplit preds).1 &&
     holdsAll db S (clickhousePrewhereSplit preds).2) =
    holdsAll db S preds := by
  rw [← holdsAll_append_eq]
  exact holdsAll_perm db S (clickhousePrewhereSplit_perm preds)

/-- **`clickhousePrewhereSplit_filter_sound` (`col.prewhere-stage`)**:
Filtering scanned rows first by ClickHouse `PREWHERE` predicates and then by residual
`WHERE` predicates yields the exact same row list as filtering by the original `WHERE`. -/
theorem clickhousePrewhereSplit_filter_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (rows : List (Level α)) (preds : List Expr) :
    (rows.filter fun cur => holdsAll db (S ++ [cur]) (clickhousePrewhereSplit preds).1).filter
      (fun cur => holdsAll db (S ++ [cur]) (clickhousePrewhereSplit preds).2) =
    rows.filter (fun cur => holdsAll db (S ++ [cur]) preds) := by
  rw [prewhereStage_sound]
  congr 1; funext cur
  exact clickhousePrewhereSplit_sound db (S ++ [cur]) preds

end PrewhereStage

/-! ## 2. `col.subcolumn-prune`: Typed JSON/Map/Variant Subcolumn Path Pruning -/

section SubcolumnPrune

/-- A dot-separated subcolumn path into a JSON / Map / Variant document. -/
abbrev SubcolPath := List String

/-- A structured document represented as an association list of subcolumn paths to values. -/
abbrev Doc (ν : Type) := List (SubcolPath × ν)

/-- Look up the value at subcolumn path `p` in document `doc`. -/
def lookupPath {ν : Type} (doc : Doc ν) (p : SubcolPath) : Option ν :=
  (doc.find? fun kv => kv.1 == p).map Prod.snd

/-- Prune a structured document down to only the projected subcolumn paths `paths`. -/
def pruneSubcolumns {ν : Type} (paths : List SubcolPath) (doc : Doc ν) : Doc ν :=
  doc.filter fun kv => paths.contains kv.1

/-- Extract the projected subcolumn paths `paths` from a document. -/
def extractSubcolumns {ν : Type} (paths : List SubcolPath) (doc : Doc ν) :
    List (SubcolPath × Option ν) :=
  paths.map fun p => (p, lookupPath doc p)

private theorem lookupPath_prune_of_mem {ν : Type} (paths : List SubcolPath) (p : SubcolPath)
    (hp : paths.contains p = true) :
    ∀ doc : Doc ν, lookupPath (pruneSubcolumns paths doc) p = lookupPath doc p
  | [] => rfl
  | (k, v) :: rest => by
    unfold pruneSubcolumns
    rw [List.filter_cons]
    by_cases hkp : (k == p) = true
    · have hk_eq : k = p := beq_iff_eq.mp hkp
      subst hk_eq
      rw [hp]
      simp [lookupPath, hkp]
    · have hkp' : (k == p) = false := Bool.eq_false_iff.mpr hkp
      have ih := lookupPath_prune_of_mem paths p hp rest
      unfold pruneSubcolumns at ih
      cases paths.contains k with
      | true =>
        simp only [↓reduceIte, lookupPath, List.find?_cons, hkp'] at ih ⊢
        exact ih
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lookupPath, List.find?_cons, hkp'] at ih ⊢
        exact ih

/-- **`subcolumnPrune_sound` (`col.subcolumn-prune`)**:
Reading only the projected subcolumn paths `paths` from a structured document and then
extracting `paths` equals reading the full document and extracting `paths`. -/
theorem subcolumnPrune_sound {ν : Type} (paths : List SubcolPath) (doc : Doc ν) :
    extractSubcolumns paths (pruneSubcolumns paths doc) = extractSubcolumns paths doc := by
  unfold extractSubcolumns
  apply List.map_congr_left
  intro p hp
  have hcont : paths.contains p = true := List.contains_iff_mem.mpr hp
  rw [lookupPath_prune_of_mem paths p hcont doc]

/-- **`subcolumnPrune_rows_sound` (`col.subcolumn-prune`)**:
Row-wise lifting of `subcolumnPrune_sound` over a column of structured documents. -/
theorem subcolumnPrune_rows_sound {ν : Type} (paths : List SubcolPath) (docs : List (Doc ν)) :
    (docs.map (pruneSubcolumns paths)).map (extractSubcolumns paths) =
    docs.map (extractSubcolumns paths) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro d _
  exact subcolumnPrune_sound paths d

end SubcolumnPrune

/-! ## 3. `col.json-regex-coalesce`: Single-Pass Multi-Path JSON / Regex Coalescing -/

section JsonRegexCoalesce

/-- Single-pass multi-extraction: evaluate all extractors `(f₁ d, f₂ d, ...)` in one scan
pass over `docs`. -/
def coalesceMultiExtract {δ ν : Type} (extractors : List (δ → ν)) (docs : List δ) :
    List (List ν) :=
  docs.map fun d => extractors.map fun f => f d

/-- Single-pass pair extraction for two heterogeneous JSON/regex extractors. -/
def coalescePairExtract {δ ν1 ν2 : Type} (f1 : δ → ν1) (f2 : δ → ν2) (docs : List δ) :
    List (ν1 × ν2) :=
  docs.map fun d => (f1 d, f2 d)

/-- **`jsonRegexCoalesce_pair_sound` (`col.json-regex-coalesce`)**:
Coalescing two JSON/regex extractions `(f1 d, f2 d)` into a single scan pass produces the
exact same two result columns as independent per-expression extraction passes. -/
theorem jsonRegexCoalesce_pair_sound {δ ν1 ν2 : Type}
    (f1 : δ → ν1) (f2 : δ → ν2) (docs : List δ) :
    ((coalescePairExtract f1 f2 docs).map Prod.fst,
     (coalescePairExtract f1 f2 docs).map Prod.snd) =
    (docs.map f1, docs.map f2) := by
  unfold coalescePairExtract
  simp [List.map_map]

/-- **`jsonRegexCoalesce_sound` (`col.json-regex-coalesce`)**:
Projecting the `i`-th extracted field from a single-pass coalesced extraction
`coalesceMultiExtract extractors docs` equals running the `i`-th extractor independently
over `docs`. -/
theorem jsonRegexCoalesce_sound {δ ν : Type} (extractors : List (δ → ν)) (docs : List δ)
    (i : Nat) (f : δ → ν) (hi : extractors[i]? = some f) :
    (coalesceMultiExtract extractors docs).map (fun row => row[i]?) =
    (docs.map f).map some := by
  unfold coalesceMultiExtract
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro d _
  simp [List.getElem?_map, hi]

end JsonRegexCoalesce

/-! ## 4. `col.global-dict`: Global / `LowCardinality` Dictionary-Code Rewrites -/

section GlobalDict

/-- An injective global / `LowCardinality` dictionary codec mapping values `σ` to compact
integer/code representations `κ`. -/
structure DictCodec (σ κ : Type) where
  encode : σ → κ
  decode : κ → σ
  decode_encode : ∀ s, decode (encode s) = s

theorem DictCodec.encode_injective {σ κ : Type} (dict : DictCodec σ κ) {a b : σ}
    (h : dict.encode a = dict.encode b) : a = b := by
  have := congrArg dict.decode h
  simpa [dict.decode_encode] using this

private theorem dict_beq_iff {σ κ : Type} [DecidableEq σ] [DecidableEq κ]
    (dict : DictCodec σ κ) (a b : σ) :
    (dict.encode a == dict.encode b) = (a == b) := by
  by_cases hab : a = b
  · subst hab; simp
  · have hne : dict.encode a ≠ dict.encode b := fun h => hab (dict.encode_injective h)
    rw [beq_false_of_ne hne, beq_false_of_ne hab]

/-- **`dictEncodeFilter_sound` (`col.global-dict`)**:
Filtering dictionary-encoded codes by `encode target` and decoding matches equals
filtering the raw values by `target`. -/
theorem dictEncodeFilter_sound {σ κ : Type} [DecidableEq σ] [DecidableEq κ]
    (dict : DictCodec σ κ) (rows : List σ) (target : σ) :
    ((rows.map dict.encode).filter (fun c => c == dict.encode target)).map dict.decode =
    rows.filter (fun s => s == target) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.filter_cons, dict_beq_iff]
    cases r == target with
    | true => simp [dict.decode_encode, ih]
    | false => exact ih

/-- **`dictEncodeJoin_sound` (`col.global-dict`)**:
Evaluating an equi-join directly on dictionary-encoded keys produces the exact same joined
rows as comparing decoded/raw keys. -/
theorem dictEncodeJoin_sound {β1 β2 σ κ : Type} [DecidableEq σ] [DecidableEq κ]
    (dict : DictCodec σ κ) (k1 : β1 → σ) (k2 : β2 → σ) (L : List β1) (R : List β2) :
    (L.flatMap fun l =>
      (R.filter fun r => dict.encode (k1 l) == dict.encode (k2 r)).map fun r => (l, r)) =
    (L.flatMap fun l =>
      (R.filter fun r => k1 l == k2 r).map fun r => (l, r)) := by
  congr 1; funext l
  congr 1; congr 1; funext r
  exact dict_beq_iff dict (k1 l) (k2 r)

/-- **`dictEncodeGroupBy_sound` (`col.global-dict`)**:
Grouping rows by dictionary-encoded keys `dict.encode ∘ key` produces the exact same
groups (and group order) as grouping by the raw key `key`. -/
theorem dictEncodeGroupBy_sound {β σ κ : Type} [DecidableEq σ] [DecidableEq κ]
    (dict : DictCodec σ κ) (key : β → σ) (rows : List β) :
    groupBy (fun r => dict.encode (key r)) rows = groupBy key rows := by
  have aux : ∀ n (xs : List β), xs.length ≤ n →
      groupBy (fun r => dict.encode (key r)) xs = groupBy key xs := by
    intro n
    induction n with
    | zero =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy]
        have hpred : ∀ y : β,
            decide (dict.encode (key y) = dict.encode (key x)) = decide (key y = key x) := by
          intro y
          by_cases h : key y = key x
          · simp [h]
          · have hne : dict.encode (key y) ≠ dict.encode (key x) :=
              fun he => h (dict.encode_injective he)
            simp [h, hne]
        have hf1 : rest.filter (fun y => decide (dict.encode (key y) = dict.encode (key x))) =
            rest.filter (fun y => decide (key y = key x)) := by
          congr 1; funext y; exact hpred y
        have hf2 : rest.filter (fun y => !decide (dict.encode (key y) = dict.encode (key x))) =
            rest.filter (fun y => !decide (key y = key x)) := by
          congr 1; funext y; rw [hpred y]
        rw [hf1, hf2]
        congr 1
        apply ih
        have hle := List.length_filter_le (fun y => !decide (key y = key x)) rest
        simp only [List.length_cons] at hlen
        omega
  exact aux rows.length rows (Nat.le_refl _)

end GlobalDict

/-! ## 5. `col.metadata-agg`: Certified Exact-Metadata `COUNT(*)`, `MIN`, `MAX` Folding -/

section MetadataAgg

/-- Binary minimum under a total preorder `le`. -/
def min2 {β : Type} (le : β → β → Bool) (a b : β) : β :=
  if le a b then a else b

/-- Combine two optional minima. -/
def mergeMinOpt {β : Type} (le : β → β → Bool) : Option β → Option β → Option β
  | none, y => y
  | x, none => x
  | some a, some b => some (min2 le a b)

/-- Column minimum over a list of values. -/
def colMinOpt {β : Type} (le : β → β → Bool) (xs : List β) : Option β :=
  xs.foldl (fun acc x => mergeMinOpt le acc (some x)) none

/-- Column maximum over a list of values (dual of `colMinOpt`). -/
def colMaxOpt {β : Type} (le : β → β → Bool) (xs : List β) : Option β :=
  colMinOpt (fun a b => le b a) xs

/-- Partition / segment header metadata for a columnar data part. -/
structure SegmentMeta (β : Type) where
  rowCount : Nat
  minVal : Option β
  maxVal : Option β
  hasDeleteBitmap : Bool := false

/-- Exact `COUNT(*)` folded from segment headers. -/
def metaCount {β : Type} (segs : List (SegmentMeta β)) : Nat :=
  segs.foldl (fun acc m => acc + m.rowCount) 0

/-- Exact `MIN` folded from segment headers. -/
def metaMin {β : Type} (le : β → β → Bool) (segs : List (SegmentMeta β)) : Option β :=
  segs.foldl (fun acc m => mergeMinOpt le acc m.minVal) none

/-- Exact `MAX` folded from segment headers. -/
def metaMax {β : Type} (le : β → β → Bool) (segs : List (SegmentMeta β)) : Option β :=
  segs.foldl (fun acc m => mergeMinOpt (fun a b => le b a) acc m.maxVal) none

private theorem foldl_nat_add_shift {γ : Type} (f : γ → Nat) :
    ∀ (xs : List γ) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => by simp
  | x :: xs, init => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_nat_add_shift f xs (init + f x), foldl_nat_add_shift f xs (f x)]
    omega

/-- **`metadataCount_sound` (`col.metadata-agg`)**:
When no filter or delete bitmap invalidates any segment header and each header records its
exact row count, summing `SegmentMeta.rowCount` equals `COUNT(*)` over all rows. -/
theorem metadataCount_sound {β : Type} (segs : List (SegmentMeta β × List β))
    (hvalid : ∀ s ∈ segs, s.1.hasDeleteBitmap = false ∧ s.1.rowCount = s.2.length) :
    metaCount (segs.map Prod.fst) = (segs.flatMap Prod.snd).length := by
  induction segs with
  | nil => rfl
  | cons s rest ih =>
    have hs := hvalid s (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1.hasDeleteBitmap = false ∧ x.1.rowCount = x.2.length :=
      fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    simp only [metaCount, List.map_cons, List.foldl_cons, Nat.zero_add, List.flatMap_cons,
      List.length_append]
    rw [foldl_nat_add_shift (fun m : SegmentMeta β => m.rowCount) (rest.map Prod.fst) s.1.rowCount]
    rw [← metaCount, ih hrest, hs.2]

private theorem min2_assoc {β : Type} (le : β → β → Bool)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (hantisym : ∀ x y, le x y = true → le y x = true → x = y)
    (a b c : β) :
    min2 le (min2 le a b) c = min2 le a (min2 le b c) := by
  unfold min2
  cases hab : le a b <;> cases hbc : le b c <;> cases hac : le a c <;> simp [hab, hbc, hac]
  · have hba : le b a = true := (htotal a b).resolve_left (by simp [hab])
    have hcb : le c b = true := (htotal b c).resolve_left (by simp [hbc])
    have hca : le c a = true := htrans c b a hcb hba
    exact hantisym c a hca hac
  · exact absurd (htrans a b c hab hbc) (by simp [hac])

private theorem mergeMinOpt_none_left {β : Type} (le : β → β → Bool) (x : Option β) :
    mergeMinOpt le none x = x := by
  cases x <;> rfl

private theorem mergeMinOpt_assoc {β : Type} (le : β → β → Bool)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (hantisym : ∀ x y, le x y = true → le y x = true → x = y)
    (a b c : Option β) :
    mergeMinOpt le (mergeMinOpt le a b) c = mergeMinOpt le a (mergeMinOpt le b c) := by
  cases a <;> cases b <;> cases c <;> simp [mergeMinOpt]
  exact min2_assoc le htrans htotal hantisym _ _ _

private theorem foldl_mergeMinOpt_shift {β γ : Type} (le : β → β → Bool)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (hantisym : ∀ x y, le x y = true → le y x = true → x = y)
    (f : γ → Option β) :
    ∀ (xs : List γ) (init : Option β),
      xs.foldl (fun acc x => mergeMinOpt le acc (f x)) init =
      mergeMinOpt le init (xs.foldl (fun acc x => mergeMinOpt le acc (f x)) none)
  | [], init => by cases init <;> rfl
  | x :: xs, init => by
    simp only [List.foldl_cons, mergeMinOpt_none_left]
    rw [foldl_mergeMinOpt_shift le htrans htotal hantisym f xs (mergeMinOpt le init (f x)),
        foldl_mergeMinOpt_shift le htrans htotal hantisym f xs (f x),
        mergeMinOpt_assoc le htrans htotal hantisym]

private theorem colMinOpt_append {β : Type} (le : β → β → Bool)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (hantisym : ∀ x y, le x y = true → le y x = true → x = y)
    (xs ys : List β) :
    colMinOpt le (xs ++ ys) = mergeMinOpt le (colMinOpt le xs) (colMinOpt le ys) := by
  unfold colMinOpt
  rw [List.foldl_append]
  exact foldl_mergeMinOpt_shift le htrans htotal hantisym some ys _

/-- **`metadataMin_sound` (`col.metadata-agg`)**:
Under a linear order `le`, when no segment has an active delete bitmap and each header
stores `colMinOpt le rows`, folding `SegmentMeta.minVal` across segments equals `MIN`
over the full concatenated table. -/
theorem metadataMin_sound {β : Type} (le : β → β → Bool)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (hantisym : ∀ x y, le x y = true → le y x = true → x = y)
    (segs : List (SegmentMeta β × List β))
    (hvalid : ∀ s ∈ segs, s.1.hasDeleteBitmap = false ∧ s.1.minVal = colMinOpt le s.2) :
    metaMin le (segs.map Prod.fst) = colMinOpt le (segs.flatMap Prod.snd) := by
  induction segs with
  | nil => rfl
  | cons s rest ih =>
    have hs := hvalid s (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1.hasDeleteBitmap = false ∧ x.1.minVal = colMinOpt le x.2 :=
      fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    simp only [metaMin, List.map_cons, List.foldl_cons, mergeMinOpt_none_left, List.flatMap_cons]
    rw [foldl_mergeMinOpt_shift le htrans htotal hantisym (fun m : SegmentMeta β => m.minVal)
        (rest.map Prod.fst) s.1.minVal]
    rw [← metaMin, ih hrest, hs.2, colMinOpt_append le htrans htotal hantisym]

/-- **`metadataMax_sound` (`col.metadata-agg`)**:
Dual theorem for exact `MAX` folding from segment headers. -/
theorem metadataMax_sound {β : Type} (le : β → β → Bool)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (htotal : ∀ x y, le x y = true ∨ le y x = true)
    (hantisym : ∀ x y, le x y = true → le y x = true → x = y)
    (segs : List (SegmentMeta β × List β))
    (hvalid : ∀ s ∈ segs, s.1.hasDeleteBitmap = false ∧ s.1.maxVal = colMaxOpt le s.2) :
    metaMax le (segs.map Prod.fst) = colMaxOpt le (segs.flatMap Prod.snd) := by
  let rev := fun a b : β => le b a
  have htrans' : ∀ x y z, rev x y = true → rev y z = true → rev x z = true :=
    fun x y z h1 h2 => htrans z y x h2 h1
  have htotal' : ∀ x y, rev x y = true ∨ rev y x = true := fun x y => htotal y x
  have hantisym' : ∀ x y, rev x y = true → rev y x = true → x = y :=
    fun x y h1 h2 => hantisym x y h2 h1
  let segs' : List (SegmentMeta β × List β) :=
    segs.map fun s => ({ s.1 with minVal := s.1.maxVal }, s.2)
  have hvalid' : ∀ s ∈ segs', s.1.hasDeleteBitmap = false ∧ s.1.minVal = colMinOpt rev s.2 := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨orig, horig, rfl⟩
    exact hvalid orig horig
  have h := metadataMin_sound rev htrans' htotal' hantisym' segs' hvalid'
  have hflat : segs'.flatMap Prod.snd = segs.flatMap Prod.snd := by
    simp [segs', List.flatMap_map]
  have hmeta : metaMin rev (segs'.map Prod.fst) = metaMax le (segs.map Prod.fst) := by
    simp [metaMin, metaMax, segs', List.map_map, List.foldl_map, rev]
  rw [hmeta, hflat] at h
  exact h

end MetadataAgg

/-! ## 6. `col.agg-table-elim`: `AggregatingMergeTree` / Aggregate-Key Pre-Aggregation -/

section AggTableElim

/-- An associative monoid representing an aggregate state (e.g. `SUM`, `COUNT`, `MIN`, `MAX`). -/
structure AggMonoid (σ : Type) where
  empty : σ
  combine : σ → σ → σ
  empty_left : ∀ x, combine empty x = x
  empty_right : ∀ x, combine x empty = x
  assoc : ∀ a b c, combine (combine a b) c = combine a (combine b c)

/-- Fold an aggregate monoid over rows via per-row state lift `stateOf`. -/
def aggFold {β σ : Type} (M : AggMonoid σ) (stateOf : β → σ) (rows : List β) : σ :=
  rows.foldl (fun acc r => M.combine acc (stateOf r)) M.empty

/-- Merge a list of pre-aggregated `-State` values (`-Merge` combinator). -/
def aggStateMerge {σ : Type} (M : AggMonoid σ) (states : List σ) : σ :=
  states.foldl M.combine M.empty

private theorem aggFold_shift {β σ : Type} (M : AggMonoid σ) (stateOf : β → σ) :
    ∀ (xs : List β) (init : σ),
      xs.foldl (fun acc r => M.combine acc (stateOf r)) init =
      M.combine init (aggFold M stateOf xs)
  | [], init => by simp [aggFold, M.empty_right]
  | x :: xs, init => by
    simp only [aggFold, List.foldl_cons, M.empty_left]
    rw [aggFold_shift M stateOf xs (M.combine init (stateOf x)),
        aggFold_shift M stateOf xs (stateOf x),
        M.assoc]

private theorem aggFold_append {β σ : Type} (M : AggMonoid σ) (stateOf : β → σ)
    (xs ys : List β) :
    aggFold M stateOf (xs ++ ys) = M.combine (aggFold M stateOf xs) (aggFold M stateOf ys) := by
  unfold aggFold
  rw [List.foldl_append]
  exact aggFold_shift M stateOf ys _

private theorem aggStateMerge_shift {σ : Type} (M : AggMonoid σ) :
    ∀ (xs : List σ) (init : σ),
      xs.foldl M.combine init = M.combine init (aggStateMerge M xs)
  | [], init => by simp [aggStateMerge, M.empty_right]
  | x :: xs, init => by
    simp only [aggStateMerge, List.foldl_cons, M.empty_left]
    rw [aggStateMerge_shift M xs (M.combine init x),
        aggStateMerge_shift M xs x, M.assoc]

/-- **`aggStateMerge_sound` (`col.agg-table-elim`)**:
Merging partial `-State` aggregates across data parts (`AggregatingMergeTree` `-Merge`)
equals aggregating the raw rows across all parts directly. -/
theorem aggStateMerge_sound {β σ : Type} (M : AggMonoid σ) (stateOf : β → σ)
    (parts : List (List β)) :
    aggStateMerge M (parts.map (aggFold M stateOf)) = aggFold M stateOf (parts.flatMap id) := by
  induction parts with
  | nil => rfl
  | cons p ps ih =>
    simp only [aggStateMerge, List.map_cons, List.foldl_cons, M.empty_left,
      List.flatMap_cons, id_eq]
    rw [aggStateMerge_shift M (ps.map (aggFold M stateOf)) (aggFold M stateOf p),
        ih, aggFold_append]

/-- Aggregate rows matching a specific key `k`. -/
def keyAgg {β κ σ : Type} [DecidableEq κ] (M : AggMonoid σ)
    (key : β → κ) (stateOf : β → σ) (rows : List β) (k : κ) : σ :=
  aggFold M stateOf (rows.filter fun r => key r == k)

private theorem filter_not_mem_keys {κ σ : Type} [DecidableEq κ] (k : κ) :
    ∀ xs : List (κ × σ), k ∉ xs.map Prod.fst → (xs.filter fun p => p.1 == k) = []
  | [], _ => rfl
  | (k', v) :: rest, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    have hne : (k' == k) = false := beq_false_of_ne (Ne.symm hnot.1)
    simp only [List.filter_cons, hne]
    exact filter_not_mem_keys k rest hnot.2

/-- **`aggTableElim_sound` (`col.agg-table-elim`)**:
When a pre-aggregated Aggregate-Key / `AggregatingMergeTree` table `preAgg` has unique keys
(`(preAgg.map Prod.fst).Nodup`), re-aggregating by key `k` is redundant and equals direct
key lookup (defaulting to `M.empty` if absent). -/
theorem aggTableElim_sound {κ σ : Type} [DecidableEq κ] (M : AggMonoid σ)
    (preAgg : List (κ × σ)) (hnodup : (preAgg.map Prod.fst).Nodup) (k : κ) :
    keyAgg M Prod.fst Prod.snd preAgg k =
    ((preAgg.find? fun p => p.1 == k).map Prod.snd).getD M.empty := by
  induction preAgg with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', s⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnotmem, hnodup_rest⟩
    unfold keyAgg
    simp only [List.filter_cons, List.find?_cons]
    by_cases heq : (k' == k) = true
    · have hk : k' = k := beq_iff_eq.mp heq
      subst hk
      simp only [heq, Option.map_some, Option.getD_some]
      rw [filter_not_mem_keys k' rest hnotmem]
      simp [aggFold, M.empty_left]
    · have hne : (k' == k) = false := Bool.eq_false_iff.mpr heq
      simp only [hne]
      exact ih hnodup_rest

end AggTableElim

/-! ## 7. `col.colocated-shard`: Colocated Shards Eliminating Shuffle on Join & `GROUP BY` -/

section ColocatedShard

/-- Physical shard/bucket distribution specification for a table. -/
structure ShardKeySpec where
  shardFn : String
  numShards : Nat
  keyArity : Nat
  deriving DecidableEq, Repr

/-- Two tables are colocated when they share a non-empty shard count, hash function,
and shard-key arity. -/
def isColocated (left right : ShardKeySpec) : Bool :=
  left.numShards > 0 && left == right

/-- Sharded local equi-join: join only corresponding shard pairs `(L_i, R_i)` with zero
network shuffle. -/
def localEquiJoin {β1 β2 κ : Type} [DecidableEq κ] (k1 : β1 → κ) (k2 : β2 → κ)
    (sL : List (List β1)) (sR : List (List β2)) : List (β1 × β2) :=
  (sL.zip sR).flatMap fun (lShard, rShard) =>
    lShard.flatMap fun l => (rShard.filter fun r => k1 l == k2 r).map fun r => (l, r)

/-- Global equi-join over the concatenated sharded tables. -/
def globalEquiJoin {β1 β2 κ : Type} [DecidableEq κ] (k1 : β1 → κ) (k2 : β2 → κ)
    (sL : List (List β1)) (sR : List (List β2)) : List (β1 × β2) :=
  (sL.flatMap id).flatMap fun l =>
    ((sR.flatMap id).filter fun r => k1 l == k2 r).map fun r => (l, r)

private theorem filter_shard_disjoint {β κ : Type} [DecidableEq κ]
    (k : β → κ) (shardOf : κ → Nat) (target : κ) (rows : List β)
    (hdisj : ∀ r ∈ rows, shardOf (k r) ≠ shardOf target) :
    rows.filter (fun r => target == k r) = [] := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hr := hdisj r (List.mem_cons_self ..)
    have hne : (target == k r) = false := by
      apply beq_false_of_ne
      intro heq
      exact hr (by rw [← heq])
    simp only [List.filter_cons, hne]
    exact ih (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))

private theorem flatMap_filter_matching_shard {β κ : Type} [DecidableEq κ]
    (k : β → κ) (shardOf : κ → Nat) (target : κ) :
    ∀ (base : Nat) (shards : List (List β)) (idx : Nat) (rShard : List β),
      shards[idx]? = some rShard →
      shardOf target = base + idx →
      (∀ j s, shards[j]? = some s → ∀ r ∈ s, shardOf (k r) = base + j) →
      (shards.flatMap id).filter (fun r => target == k r) =
      rShard.filter (fun r => target == k r)
  | _, [], _, _, hget, _, _ => by simp at hget
  | base, s :: ss, 0, rShard, hget, hsh, hall => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [List.flatMap_cons, id_eq, List.filter_append]
    have hrest : (ss.flatMap id).filter (fun r => target == k r) = [] := by
      apply filter_shard_disjoint k shardOf target
      intro r hr
      rcases List.mem_flatMap.mp hr with ⟨s', hs', hrs'⟩
      rcases List.getElem_of_mem hs' with ⟨j, hj, rfl⟩
      have hget' : (s :: ss)[j + 1]? = some ss[j] := by simp [hj]
      have hsh' := hall (j + 1) ss[j] hget' r hrs'
      omega
    rw [hrest, List.append_nil]
  | base, s :: ss, idx + 1, rShard, hget, hsh, hall => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.flatMap_cons, id_eq, List.filter_append]
    have hhead : s.filter (fun r => target == k r) = [] := by
      apply filter_shard_disjoint k shardOf target
      intro r hr
      have hsh0 := hall 0 s (by simp) r hr
      omega
    rw [hhead, List.nil_append]
    apply flatMap_filter_matching_shard k shardOf target (base + 1) ss idx rShard hget
    · omega
    · intro j s' hs' r hr
      have := hall (j + 1) s' (by simpa using hs') r hr
      omega

/-- **`colocatedJoin_sound` (`col.colocated-shard`)**:
When two tables `sL` and `sR` are colocated under the same shard function `shardOf`
(every row in shard `i` maps to shard `i`), performing a shuffle-free local equi-join per
shard produces the exact same rows as a global equi-join. -/
theorem colocatedJoin_sound {β1 β2 κ : Type} [DecidableEq κ]
    (k1 : β1 → κ) (k2 : β2 → κ) (shardOf : κ → Nat)
    (sL : List (List β1)) (sR : List (List β2))
    (hlen : sL.length = sR.length)
    (hL : ∀ i s, sL[i]? = some s → ∀ l ∈ s, shardOf (k1 l) = i)
    (hR : ∀ i s, sR[i]? = some s → ∀ r ∈ s, shardOf (k2 r) = i) :
    localEquiJoin k1 k2 sL sR = globalEquiJoin k1 k2 sL sR := by
  unfold localEquiJoin globalEquiJoin
  have aux : ∀ (base : Nat) (xs : List (List β1)) (ys : List (List β2)),
      xs.length = ys.length →
      (∀ i s, xs[i]? = some s → ∀ l ∈ s, shardOf (k1 l) = base + i) →
      (∀ i s, ys[i]? = some s → ∀ r ∈ s, shardOf (k2 r) = base + i) →
      (∀ (i : Nat) (lShard : List β1) (rShard : List β2), xs[i]? = some lShard → ys[i]? = some rShard →
        lShard.flatMap (fun l => (rShard.filter fun r => k1 l == k2 r).map fun r => (l, r)) =
        lShard.flatMap (fun l => ((sR.flatMap id).filter fun r => k1 l == k2 r).map fun r => (l, r))) →
      ((xs.zip ys).flatMap fun (lShard, rShard) =>
        lShard.flatMap fun l => (rShard.filter fun r => k1 l == k2 r).map fun r => (l, r)) =
      ((xs.flatMap id).flatMap fun l =>
        ((sR.flatMap id).filter fun r => k1 l == k2 r).map fun r => (l, r)) := by
    intro base xs
    induction xs generalizing base with
    | nil =>
      intro ys hxy _ _ _
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hxy
    | cons x xs' ih =>
      intro ys hxy hx hy hmatch
      cases ys with
      | nil => simp at hxy
      | cons y ys' =>
        simp only [List.zip_cons_cons, List.flatMap_cons, id_eq, List.flatMap_append]
        have h0 := hmatch 0 x y (by simp) (by simp)
        rw [h0]
        congr 1
        apply ih (base + 1) ys' (by simpa using hxy)
        · intro i s hs l hl
          have := hx (i + 1) s (by simpa using hs) l hl
          omega
        · intro i s hs r hr
          have := hy (i + 1) s (by simpa using hs) r hr
          omega
        · intro i lS rS hlS hrS
          exact hmatch (i + 1) lS rS (by simpa using hlS) (by simpa using hrS)
  apply aux 0 sL sR hlen
  · intro i s hs l hl; simpa using hL i s hs l hl
  · intro i s hs r hr; simpa using hR i s hs r hr
  · intro i lShard rShard hlS hrS
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro l hl
    have hsh := hL i lShard hlS l hl
    have hf := flatMap_filter_matching_shard k2 shardOf (k1 l) 0 sR i rShard hrS
      (by simpa using hsh) (fun j s hs r hr => by simpa using hR j s hs r hr)
    rw [hf]

private theorem groupBy_append_disjoint {β κ : Type} [DecidableEq κ] (key : β → κ)
    (xs ys : List β) (hdisj : ∀ x ∈ xs, ∀ y ∈ ys, key x ≠ key y) :
    groupBy key (xs ++ ys) = groupBy key xs ++ groupBy key ys := by
  have aux : ∀ n (xs : List β), xs.length ≤ n →
      (∀ x ∈ xs, ∀ y ∈ ys, key x ≠ key y) →
      groupBy key (xs ++ ys) = groupBy key xs ++ groupBy key ys := by
    intro n
    induction n with
    | zero =>
      intro xs hlen _
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen hd
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [List.cons_append, groupBy, List.filter_append]
        have hy_false : ys.filter (fun y => decide (key y = key x)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy
          have hne : key x ≠ key y := hd x (List.mem_cons_self ..) y hy
          simp [Ne.symm hne]
        have hy_true : ys.filter (fun y => !decide (key y = key x)) = ys := by
          apply List.filter_eq_self.mpr
          intro y hy
          have hne : key x ≠ key y := hd x (List.mem_cons_self ..) y hy
          simp [Ne.symm hne]
        rw [hy_false, List.append_nil, hy_true]
        congr 1
        apply ih
        · have hle := List.length_filter_le (fun y => !decide (key y = key x)) rest
          simp only [List.length_cons] at hlen
          omega
        · intro a ha b hb
          have ha' := (List.mem_filter.mp ha).1
          exact hd a (List.mem_cons_of_mem _ ha') b hb
  exact aux xs.length xs (Nat.le_refl _) hdisj

/-- **`colocatedGroupBy_sound` (`col.colocated-shard`)**:
When a table is sharded by `shardOf ∘ key` (all rows with the same `GROUP BY` key live on
the same shard), running local per-shard `GROUP BY` and concatenating results equals global
`GROUP BY` over all rows with zero shuffle. -/
theorem colocatedGroupBy_sound {β κ : Type} [DecidableEq κ]
    (key : β → κ) (shardOf : κ → Nat) (shards : List (List β))
    (hsharded : ∀ i s, shards[i]? = some s → ∀ r ∈ s, shardOf (key r) = i) :
    shards.flatMap (groupBy key) = groupBy key (shards.flatMap id) := by
  have aux : ∀ (base : Nat) (ss : List (List β)),
      (∀ i s, ss[i]? = some s → ∀ r ∈ s, shardOf (key r) = base + i) →
      ss.flatMap (groupBy key) = groupBy key (ss.flatMap id) := by
    intro base ss
    induction ss generalizing base with
    | nil => intro _; simp [groupBy]
    | cons s rest ih =>
      intro hall
      simp only [List.flatMap_cons, id_eq]
      rw [groupBy_append_disjoint key s (rest.flatMap id)]
      · congr 1
        apply ih (base + 1)
        intro i s' hs' r hr
        have := hall (i + 1) s' (by simpa using hs') r hr
        omega
      · intro x hx y hy
        rcases List.mem_flatMap.mp hy with ⟨s', hs', hys'⟩
        rcases List.getElem_of_mem hs' with ⟨j, hj, rfl⟩
        have hxsh := hall 0 s (by simp) x hx
        have hysh := hall (j + 1) rest[j] (by simp [hj]) y hys'
        intro heq
        rw [heq] at hxsh
        omega
  exact aux 0 shards (fun i s hs r hr => by simpa using hsharded i s hs r hr)

end ColocatedShard

/-! ## 8. `col.sort-key-prefix`: Physical Sort-Key Prefix Range & Streaming Aggregation -/

section SortKeyPrefix

/-- Physical table sort-key declaration (e.g. ClickHouse `ORDER BY (...)` / `PRIMARY KEY`). -/
structure TableSortKey where
  tableName : String
  keyCols : List String
  deriving DecidableEq, Repr

/-- Check whether `cols` is a prefix of the table's physical sort key. -/
def isSortKeyPrefix (sk : TableSortKey) (cols : List String) : Bool :=
  cols.length ≤ sk.keyCols.length && sk.keyCols.take cols.length == cols

/-- A row list is physically sorted by `key` under `le`. -/
def IsSortedBy {β κ : Type} (key : β → κ) (le : κ → κ → Bool) (rows : List β) : Prop :=
  rows.Pairwise fun a b => le (key a) (key b) = true

/-- Binary-search / granule-index range narrowing on a physically sorted column:
skip rows `< lo` and stop as soon as rows exceed `hi`. -/
def narrowSortedRange {β κ : Type} (key : β → κ) (le : κ → κ → Bool) (lo hi : κ)
    (rows : List β) : List β :=
  (rows.dropWhile fun r => !le lo (key r)).takeWhile fun r => le (key r) hi

private theorem takeWhile_eq_filter_of_sorted {β κ : Type} (key : β → κ) (le : κ → κ → Bool)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (hi : κ) :
    ∀ rows : List β, IsSortedBy key le rows →
      rows.takeWhile (fun r => le (key r) hi) = rows.filter (fun r => le (key r) hi)
  | [], _ => rfl
  | r :: rs, hsort => by
    rcases List.pairwise_cons.mp hsort with ⟨hr_le, hrs_sort⟩
    simp only [List.takeWhile_cons, List.filter_cons]
    cases hhi : le (key r) hi with
    | true =>
      simp only [↓reduceIte]
      congr 1
      exact takeWhile_eq_filter_of_sorted key le htrans hi rs hrs_sort
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      intro hx_hi
      have hrx : le (key r) (key x) = true := hr_le x hx
      have := htrans (key r) (key x) hi hrx hx_hi
      rw [this] at hhi
      cases hhi

/-- **`sortKeyPrefixRange_sound` (`col.sort-key-prefix`)**:
On a table physically sorted by `key` under a transitive order `le`, narrowing to the
contiguous `[lo, hi]` range via `narrowSortedRange` returns the exact same rows as a full
table filter `lo ≤ key r ∧ key r ≤ hi`. -/
theorem sortKeyPrefixRange_sound {β κ : Type} (key : β → κ) (le : κ → κ → Bool)
    (htrans : ∀ x y z, le x y = true → le y z = true → le x z = true)
    (lo hi : κ) (rows : List β) (hsort : IsSortedBy key le rows) :
    narrowSortedRange key le lo hi rows =
    rows.filter (fun r => le lo (key r) && le (key r) hi) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rcases List.pairwise_cons.mp hsort with ⟨hr_le, hrs_sort⟩
    unfold narrowSortedRange
    simp only [List.dropWhile_cons, List.filter_cons]
    cases hlo : le lo (key r) with
    | false =>
      simp only [Bool.not_false, Bool.false_and]
      exact ih hrs_sort
    | true =>
      simp only [Bool.not_true, Bool.true_and]
      have hall_lo : ∀ x ∈ r :: rs, le lo (key x) = true := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlo
        · exact htrans lo (key r) (key x) hlo (hr_le x hx')
      have hfilter_eq :
          (r :: rs).filter (fun x => le lo (key x) && le (key x) hi) =
          (r :: rs).filter (fun x => le (key x) hi) := by
        apply List.filter_congr
        intro x hx
        rw [hall_lo x hx, Bool.true_and]
      have hgoal :
          (r :: rs).takeWhile (fun x => le (key x) hi) =
          (r :: rs).filter (fun x => le (key x) hi) :=
        takeWhile_eq_filter_of_sorted key le htrans hi (r :: rs)
          (List.pairwise_cons.mpr ⟨hr_le, hrs_sort⟩)
      rw [← hfilter_eq] at hgoal
      simpa [List.filter_cons, hlo] using hgoal

private theorem length_dropWhile_le {β : Type} (p : β → Bool) :
    ∀ xs : List β, (xs.dropWhile p).length ≤ xs.length
  | [] => Nat.le_refl _
  | x :: xs => by
    simp only [List.dropWhile_cons, List.length_cons]
    cases p x with
    | true => exact Nat.le_trans (length_dropWhile_le p xs) (Nat.le_succ _)
    | false => exact Nat.le_refl _

/-- Single-pass streaming run-length `GROUP BY` for physically sorted input (no hash table). -/
def sortKeyStreamGroupBy {β κ : Type} [DecidableEq κ] (key : β → κ) : List β → List (List β)
  | [] => []
  | x :: xs =>
    (x :: xs.takeWhile (fun y => decide (key y = key x))) ::
      sortKeyStreamGroupBy key (xs.dropWhile fun y => decide (key y = key x))
termination_by l => l.length
decreasing_by
  simp_wf
  exact Nat.lt_succ_of_le (length_dropWhile_le _ _)

private theorem sorted_eq_prefix_split {β κ : Type} [DecidableEq κ]
    (key : β → κ) (le : κ → κ → Bool)
    (hantisym : ∀ x y, le x y = true → le y x = true → x = y)
    (k0 : κ) :
    ∀ xs : List β, IsSortedBy key le xs → (∀ y ∈ xs, le k0 (key y) = true) →
      xs.takeWhile (fun y => decide (key y = k0)) = xs.filter (fun y => decide (key y = k0)) ∧
      xs.dropWhile (fun y => decide (key y = k0)) = xs.filter (fun y => !decide (key y = k0))
  | [], _, _ => ⟨rfl, rfl⟩
  | y :: ys, hsort, hge => by
    rcases List.pairwise_cons.mp hsort with ⟨hy_le, hys_sort⟩
    have hge_ys : ∀ z ∈ ys, le k0 (key z) = true := fun z hz => hge z (List.mem_cons_of_mem _ hz)
    simp only [List.takeWhile_cons, List.dropWhile_cons, List.filter_cons]
    by_cases hyk : key y = k0
    · simp only [hyk, decide_true, Bool.not_true, ↓reduceIte]
      have ⟨ht, hd⟩ := sorted_eq_prefix_split key le hantisym k0 ys hys_sort hge_ys
      exact ⟨congrArg (y :: ·) ht, hd⟩
    · simp only [hyk, decide_false, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      have hnone : ∀ z ∈ ys, key z ≠ k0 := by
        intro z hz hzk
        have h1 : le k0 (key y) = true := hge y (List.mem_cons_self ..)
        have h2 : le (key y) k0 = true := hzk ▸ hy_le z hz
        exact hyk (hantisym (key y) k0 h2 h1)
      constructor
      · symm
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        simp [hnone z hz]
      · congr 1
        symm
        apply List.filter_eq_self.mpr
        intro z hz
        simp [hnone z hz]

/-- **`sortKeyOrderedAgg_sound` (`col.sort-key-prefix`)**:
On rows physically sorted by `key` under an antisymmetric order `le`, single-pass streaming
run-length grouping (`sortKeyStreamGroupBy`) produces the exact same groups as hash `groupBy`. -/
theorem sortKeyOrderedAgg_sound {β κ : Type} [DecidableEq κ]
    (key : β → κ) (le : κ → κ → Bool)
    (hantisym : ∀ x y, le x y = true → le y x = true → x = y)
    (rows : List β) (hsort : IsSortedBy key le rows) :
    sortKeyStreamGroupBy key rows = groupBy key rows := by
  have aux : ∀ n (xs : List β), xs.length ≤ n → IsSortedBy key le xs →
      sortKeyStreamGroupBy key xs = groupBy key xs := by
    intro n
    induction n with
    | zero =>
      intro xs hlen _
      cases xs with
      | nil => simp [sortKeyStreamGroupBy, groupBy]
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro xs hlen hs
      cases xs with
      | nil => simp [sortKeyStreamGroupBy, groupBy]
      | cons x rest =>
        rcases List.pairwise_cons.mp hs with ⟨hx_le, hrest_sort⟩
        have ⟨ht, hd⟩ := sorted_eq_prefix_split key le hantisym (key x) rest hrest_sort hx_le
        unfold sortKeyStreamGroupBy groupBy
        rw [ht, hd]
        congr 1
        apply ih
        · have hle := List.length_filter_le (fun y => !decide (key y = key x)) rest
          simp only [List.length_cons] at hlen
          omega
        · exact hrest_sort.filter _
  exact aux rows.length rows (Nat.le_refl _) hsort

end SortKeyPrefix

/-! ## 9. `col.rollup-rewrite`: Storage-Level `PROJECTION` / `-State`/`-Merge` Rollup -/

section RollupRewrite

/-- Evaluate a coarser `GROUP BY` (key `k2`) by merging pre-aggregated `-State` rows from
a storage-level `PROJECTION` whose fine key maps to `k2` via `coarser`. -/
def evalProjectionRollup {κ1 κ2 σ : Type} [DecidableEq κ2] (M : AggMonoid σ)
    (coarser : κ1 → κ2) (proj : List (κ1 × σ)) (k2 : κ2) : σ :=
  aggStateMerge M ((proj.filter fun p => coarser p.1 == k2).map Prod.snd)

private theorem flatMap_filter_buckets {β κ1 κ2 : Type} [DecidableEq κ2]
    (fineKey : β → κ1) (coarser : κ1 → κ2) (k2 : κ2) :
    ∀ buckets : List (κ1 × List β),
      (∀ b ∈ buckets, ∀ r ∈ b.2, fineKey r = b.1) →
      (buckets.flatMap Prod.snd).filter (fun r => coarser (fineKey r) == k2) =
      (buckets.filter fun b => coarser b.1 == k2).flatMap Prod.snd
  | [], _ => rfl
  | b :: bs, hpart => by
    have hb := hpart b (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, ∀ r ∈ x.2, fineKey r = x.1 :=
      fun x hx => hpart x (List.mem_cons_of_mem _ hx)
    simp only [List.flatMap_cons, List.filter_append, List.filter_cons]
    cases hc : coarser b.1 == k2 with
    | true =>
      have hb_all : b.2.filter (fun r => coarser (fineKey r) == k2) = b.2 := by
        apply List.filter_eq_self.mpr
        intro r hr
        rw [hb r hr, hc]
      simp only [hb_all, List.flatMap_cons]
      congr 1
      exact flatMap_filter_buckets fineKey coarser k2 bs hbs
    | false =>
      have hb_none : b.2.filter (fun r => coarser (fineKey r) == k2) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hr
        rw [hb r hr, hc]
        simp
      simp only [hb_none, List.nil_append]
      exact flatMap_filter_buckets fineKey coarser k2 bs hbs

/-- **`storageProjectionRollup_sound` (`col.rollup-rewrite`)**:
Answering a coarser `GROUP BY` query (`coarser ∘ fineKey`) by merging pre-aggregated
monoid states from a storage-level `PROJECTION` equals aggregating the underlying raw rows
directly. -/
theorem storageProjectionRollup_sound {β κ1 κ2 σ : Type} [DecidableEq κ2]
    (M : AggMonoid σ) (fineKey : β → κ1) (coarser : κ1 → κ2) (stateOf : β → σ)
    (buckets : List (κ1 × List β))
    (hpart : ∀ b ∈ buckets, ∀ r ∈ b.2, fineKey r = b.1)
    (k2 : κ2) :
    evalProjectionRollup M coarser (buckets.map fun b => (b.1, aggFold M stateOf b.2)) k2 =
    aggFold M stateOf ((buckets.flatMap Prod.snd).filter fun r => coarser (fineKey r) == k2) := by
  unfold evalProjectionRollup
  rw [flatMap_filter_buckets fineKey coarser k2 buckets hpart]
  have hmap :
      (((buckets.map fun b => (b.1, aggFold M stateOf b.2)).filter
          fun p => coarser p.1 == k2).map Prod.snd) =
      ((buckets.filter fun b => coarser b.1 == k2).map Prod.snd).map (aggFold M stateOf) := by
    clear hpart
    induction buckets with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.filter_cons]
      cases coarser b.1 == k2 with
      | true => simp only [↓reduceIte, List.map_cons, ih]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ih]
  rw [hmap, aggStateMerge_sound]
  congr 1
  induction (buckets.filter fun b => coarser b.1 == k2) with
  | nil => rfl
  | cons b bs ih => simp [ih]

end RollupRewrite

end CypherLean.Sql
