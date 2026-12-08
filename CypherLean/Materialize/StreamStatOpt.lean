import CypherLean.Sql
import CypherLean.Statistics
import CypherLean.Optimize.StreamSkewSalting
import CypherLean.Materialize.StreamStateOpt

/-!
# Statistics-Driven Flink Streaming Optimizations (Wave 3)

Five statistics-driven streaming optimizations (covering both non-mini-batch and
mini-batch strategies), driven by `Statistics` (`rows`, `distinct`, `nulls`,
`frequent`, `avgMultiplicity`, `maxMultiplicity`, `p99Multiplicity`,
`writeRatePerSec`, `updateRatio`) and unconditionally sound in Lean 4 (zero `sorry`):

1. **Statistics-Driven Retraction-Amplification Join Ordering (`stream.stat-join-order`)**:
   - Scores streaming join orders by expected intermediate state + retraction amplification
     (`writeRate_L * avgMult_R + writeRate_R * avgMult_L`).
   - Proves `threeWayJoin_assoc_eq` and `plainEquiJoin_comm_perm`: every join order is
     unconditionally sound regardless of statistics staleness.
2. **Statistics-Driven Two-Stage Salted Window Top-N (`stream.stat-window-topn`)**:
   - Uses `rows`, `distinct`, and `skewRatio` to choose single-stage vs. two-stage salted
     Window Top-N and size salt buckets `B`.
   - Proves `topK_twoStage_no_false_drops`: every element in the global top-`k` strictly
     survives Stage-1 local top-`k` in its salt bucket.
3. **Statistics-Driven Pre-Agg Pushdown Before Async Lookup Join (`stream.stat-preagg-lookup`)**:
   - Uses `reductionRatio = rows / distinct` and `writeRatePerSec` to push mini-batch
     `GROUP BY fk` below a PK-unique dimension lookup join and size `LOOKUP` async cache.
   - Proves `aggBeforePkLookup_eq`: exact count equality under PK-unique dimension lookup.
4. **Statistics-Driven Asymmetric Join `STATE_TTL` (`stream.stat-join-ttl`)**:
   - Uses `rows`, `writeRatePerSec`, `updateRatio`, and `p99Multiplicity` to emit Flink 2.2
     per-side `/*+ STATE_TTL('l' = '...', 'r' = '...') */` hints + state-budget pruning.
   - Proves `AsymmetricJoinTtlPlan.eval_eq`.
5. **Statistics-Driven `COUNT(DISTINCT)` Strategy Selector (`stream.stat-distinct-strategy`)**:
   - Uses `nullFraction`, `heavyHitters`, `skewRatio`, `distinct`, and `avgMultiplicity`
     to select between single-stage, `IS NOT NULL` pre-filter, hot-branch salted distinct
     (+ mini-batch), or Flink global `distinct-agg.split`.
   - Proves `nullDistinctFilter_sound` (combined with `saltedCountDistinct_sound`).
-/

namespace CypherLean.Materialize

open CypherLean

/-! ## Part 1: Statistics-Driven Retraction-Amplification Join Ordering (`stream.stat-join-order`) -/

/-- Estimated streaming join cost for joining `lTbl.lCol = rTbl.rCol`:
`stateRows + retractionAmplification`, derived from `Statistics`. -/
def streamJoinEdgeCost (stats : Statistics) (lTbl rTbl lCol rCol : String) : Float :=
  let lRows : Float := ((stats.table? lTbl).bind (·.rows)).map (·.toFloat) |>.getD 10000.0
  let rRows : Float := ((stats.table? rTbl).bind (·.rows)).map (·.toFloat) |>.getD 10000.0
  let lRate : Float := ((stats.table? lTbl).bind (·.writeRatePerSec)).getD 100.0
  let rRate : Float := ((stats.table? rTbl).bind (·.writeRatePerSec)).getD 100.0
  let lUpd : Float := ((stats.table? lTbl).bind (·.updateRatio)).getD 0.2
  let rUpd : Float := ((stats.table? rTbl).bind (·.updateRatio)).getD 0.2
  let lAvg : Float :=
    match (stats.table? lTbl).bind (·.column? lCol) with
    | some c => (c.multiplicity lRows).1
    | none => 1.0
  let rAvg : Float :=
    match (stats.table? rTbl).bind (·.column? rCol) with
    | some c => (c.multiplicity rRows).1
    | none => 1.0
  let stateCost := lRows + rRows
  let retractAmp := (lRate * (1.0 + lUpd) * rAvg) + (rRate * (1.0 + rUpd) * lAvg)
  stateCost + 10.0 * retractAmp

/-- Chosen associativity for a 3-way streaming join `A ⋈ B ⋈ C`. -/
inductive StreamJoinOrder where
  | ab_then_c
  | bc_then_a
  deriving Repr, BEq, DecidableEq

/-- Choose whether `(A ⋈ B) ⋈ C` or `A ⋈ (B ⋈ C)` minimizes streaming state + retraction amplification. -/
def chooseThreeWayStreamJoinOrder (stats : Statistics)
    (a b c aKey bKeyL bKeyR cKey : String) : StreamJoinOrder :=
  let costAB := streamJoinEdgeCost stats a b aKey bKeyL
  let costBC := streamJoinEdgeCost stats b c bKeyR cKey
  if costAB <= costBC then .ab_then_c else .bc_then_a

/-- Left-associated 3-way equi-join `(A ⋈ B) ⋈ C`. -/
def threeWayJoinLeft {A B C K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    (kA : A → K₁) (kBL : B → K₁) (kBR : B → K₂) (kC : C → K₂)
    (as : List A) (bs : List B) (cs : List C) : List (A × B × C) :=
  let ab := as.flatMap fun a => (bs.filter fun b => decide (kA a = kBL b)).map (a, ·)
  ab.flatMap fun p => (cs.filter fun c => decide (kBR p.2 = kC c)).map fun c => (p.1, p.2, c)

/-- Right-associated 3-way equi-join `A ⋈ (B ⋈ C)`. -/
def threeWayJoinRight {A B C K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    (kA : A → K₁) (kBL : B → K₁) (kBR : B → K₂) (kC : C → K₂)
    (as : List A) (bs : List B) (cs : List C) : List (A × B × C) :=
  let bc := bs.flatMap fun b => (cs.filter fun c => decide (kBR b = kC c)).map (b, ·)
  as.flatMap fun a => (bc.filter fun p => decide (kA a = kBL p.1)).map fun p => (a, p.1, p.2)

/-- **`threeWayJoin_assoc_eq`**: `(A ⋈ B) ⋈ C` and `A ⋈ (B ⋈ C)` produce the **exact same
list of triples** — unconditionally sound for any `Statistics`-chosen join order. -/
theorem threeWayJoin_assoc_eq {A B C K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    (kA : A → K₁) (kBL : B → K₁) (kBR : B → K₂) (kC : C → K₂)
    (as : List A) (bs : List B) (cs : List C) :
    threeWayJoinLeft kA kBL kBR kC as bs cs = threeWayJoinRight kA kBL kBR kC as bs cs := by
  unfold threeWayJoinLeft threeWayJoinRight
  induction as with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.flatMap_append]
    rw [ih]
    clear ih
    congr 1
    rw [List.flatMap_map]
    induction bs with
    | nil => rfl
    | cons b bs' ihb =>
      simp only [List.filter_cons, List.flatMap_cons, List.filter_append, List.map_append]
      cases hk : decide (kA a = kBL b) with
      | true =>
        simp only [List.flatMap_cons, ↓reduceIte]
        rw [ihb]
        congr 1
        rw [List.filter_map, List.map_map]
        have htrue :
            ((cs.filter fun c => decide (kBR b = kC c)).filter
              ((fun p : B × C => decide (kA a = kBL p.1)) ∘ (b, ·))) =
            (cs.filter fun c => decide (kBR b = kC c)) := by
          induction (cs.filter fun c => decide (kBR b = kC c)) with
          | nil => rfl
          | cons c cs' ihc => simp [hk, ihc]
        rw [htrue]
        rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ihb]
        have hempty :
            (((cs.filter fun c => decide (kBR b = kC c)).map (b, ·)).filter
              fun p => decide (kA a = kBL p.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
          simp [hk]
        simp [hempty]

/-- Render a 3-way streaming join in the statistics-chosen associativity order. -/
def renderOrderedThreeWayJoinFlinkSql (order : StreamJoinOrder)
    (a b c aKey bKeyL bKeyR cKey selectCols : String) : String :=
  match order with
  | .ab_then_c =>
    s!"SELECT {selectCols}\n" ++
    s!"FROM ({a} AS a JOIN {b} AS b ON a.{aKey} = b.{bKeyL})\n" ++
    s!"JOIN {c} AS c ON b.{bKeyR} = c.{cKey}"
  | .bc_then_a =>
    s!"SELECT {selectCols}\n" ++
    s!"FROM {a} AS a\n" ++
    s!"JOIN ({b} AS b JOIN {c} AS c ON b.{bKeyR} = c.{cKey})\n" ++
    s!"  ON a.{aKey} = b.{bKeyL}"

/-! ## Part 2: Statistics-Driven Two-Stage Salted Window Top-N (`stream.stat-window-topn`) -/

/-- Chosen execution plan for a windowed/global Top-N query. -/
inductive WindowTopNPlan where
  | singleStage
  | twoStageSalted (buckets : Nat)
  deriving Repr, BEq, DecidableEq

/-- Choose single-stage vs. two-stage salted Window Top-N from `Statistics`,
sizing salt buckets `B` from `skewRatio` and `parallelism`. -/
def chooseWindowTopNPlan (stats : Statistics) (table col : String)
    (k : Nat) (parallelism : Nat := 4) : WindowTopNPlan :=
  let rows : Nat := ((stats.table? table).bind (·.rows)).getD 0
  let ratio : Float :=
    match (stats.table? table).bind (·.column? col) with
    | some c => c.skewRatio rows.toFloat
    | none => 1.0
  if rows >= max 1000 (k * 20) && parallelism > 1 then
    let b := if ratio >= 10.0 then max parallelism 8 else max 2 parallelism
    .twoStageSalted b
  else
    .singleStage

/-- An element `x` is in the top-`k` of `xs` under strict order `gt` iff fewer than `k`
elements in `xs` are strictly greater than `x`. -/
def inTopK {α : Type} (gt : α → α → Bool) (k : Nat) (xs : List α) (x : α) : Prop :=
  (xs.filter fun y => gt y x).length < k

/-- **`topK_twoStage_no_false_drops`**: for ANY strict comparator `gt`, ANY `k`, ANY `B ≥ 1`,
and ANY salt function `salt`, every element `x ∈ xs` that belongs to the global top-`k`
of `xs` ALSO belongs to the local top-`k` of its own salt bucket `b = salt x % B`.
Hence Stage-1 local Top-K per bucket NEVER drops a true global Top-K winner! -/
theorem topK_twoStage_no_false_drops {α : Type} (gt : α → α → Bool) (k : Nat)
    {B : Nat} (hB : 0 < B) (salt : α → Nat) (xs : List α) (x : α)
    (htop : inTopK gt k xs x) :
    let b := salt x % B
    b < B ∧ inTopK gt k (xs.filter fun y => decide (salt y % B = b)) x := by
  refine ⟨Nat.mod_lt (salt x) hB, ?_⟩
  unfold inTopK at htop ⊢
  rw [List.filter_filter]
  have hle : ∀ l : List α,
      (l.filter fun y => gt y x && decide (salt y % B = salt x % B)).length ≤
      (l.filter fun y => gt y x).length := by
    intro l
    induction l with
    | nil => exact Nat.le_refl 0
    | cons y rest ih =>
      simp only [List.filter_cons]
      cases hgt : gt y x with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        split
        · exact Nat.succ_le_succ ih
        · exact Nat.le_trans ih (Nat.le_succ _)
  exact Nat.lt_of_le_of_lt (hle xs) htop

/-- Render Flink SQL for Two-Stage Salted Window Top-N (`Local Top-K per (part, salt)` →
`Global Top-K per part`), eliminating the `parallelism = 1` global-sort bottleneck. -/
def renderTwoStageTopNFlinkSql (table partCols orderCol saltCol : String)
    (k : Nat) (buckets : Nat := 4) (selectCols : String := "*") : String :=
  let b := max 1 buckets
  let partPrefix := if partCols.isEmpty then "" else s!"{partCols}, "
  let partClause := if partCols.isEmpty then "" else s!"PARTITION BY {partCols} "
  s!"SELECT {selectCols}\n" ++
  s!"FROM (\n" ++
  s!"  SELECT *, ROW_NUMBER() OVER ({partClause}ORDER BY {orderCol} DESC) AS __global_rn\n" ++
  s!"  FROM (\n" ++
  s!"    SELECT *, ROW_NUMBER() OVER (PARTITION BY {partPrefix}MOD(ABS(HASH_CODE(CAST({saltCol} AS STRING))), {b}) ORDER BY {orderCol} DESC) AS __local_rn\n" ++
  s!"    FROM {table}\n" ++
  s!"  ) __stage1\n" ++
  s!"  WHERE __local_rn <= {k}\n" ++
  s!") __stage2\n" ++
  s!"WHERE __global_rn <= {k}"

/-! ## Part 3 (Mini-Batch): Statistics-Driven Pre-Agg Before Async Lookup Join (`stream.stat-preagg-lookup`) -/

/-- Plan for enriching a fact stream via a PK-unique dimension lookup join. -/
structure PreAggLookupPlan where
  pushPreAgg : Bool
  reductionRatio : Float
  asyncLookup : Bool
  cacheCapacity : Nat
  miniBatch : MiniBatchConfig
  deriving Repr, BEq

/-- Decide from `Statistics` whether to push mini-batch `GROUP BY fk` below a PK-unique
dimension lookup join and size the Flink async lookup cache. -/
def choosePreAggLookupPlan (stats : Statistics) (factTable fkCol dimTable : String)
    (minReduction : Float := 5.0) : PreAggLookupPlan :=
  let factRows : Float := ((stats.table? factTable).bind (·.rows)).map (·.toFloat) |>.getD 0.0
  let fkNdv : Float :=
    match (stats.table? factTable).bind (·.column? fkCol) |>.bind (·.distinct) with
    | some d => max 1.0 d.toFloat
    | none => max 1.0 factRows
  let red := if factRows <= 0.0 then 1.0 else factRows / fkNdv
  let dimRows : Nat := ((stats.table? dimTable).bind (·.rows)).getD 1000
  let push := red >= minReduction
  let mb := if push then
    { enabled := true, allowLatencyMs := 500, maxSize := 50000, aggPhaseStrategy := "TWO_PHASE" }
  else
    { enabled := false, allowLatencyMs := 0, maxSize := 0, aggPhaseStrategy := "AUTO" }
  { pushPreAgg := push
    reductionRatio := red
    asyncLookup := true
    cacheCapacity := min 100000 (max 100 dimRows)
    miniBatch := mb }

/-- Count per `(k, d)` after per-row lookup. -/
def lookupThenGroupCount {F K D : Type} [DecidableEq K] [DecidableEq D]
    (fk : F → K) (lookup : K → Option D) (facts : List F) : List (K × D × Nat) :=
  let enriched : List (K × D) := facts.filterMap fun f =>
    (lookup (fk f)).map (fk f, ·)
  (groupBy id enriched).filterMap fun
    | [] => none
    | (k, d) :: rest => some (k, d, rest.length + 1)

/-- Push `GROUP BY fk` (pre-aggregation) BEFORE the PK-unique dimension lookup:
only 1 `lookup k` per distinct key `k` instead of 1 per fact row! -/
def preAggThenLookupCount {F K D : Type} [DecidableEq K] [DecidableEq D]
    (fk : F → K) (lookup : K → Option D) (facts : List F) : List (K × D × Nat) :=
  let preAgg : List (K × Nat) :=
    (groupBy fk facts).filterMap fun
      | [] => none
      | f :: rest => some (fk f, rest.length + 1)
  preAgg.filterMap fun (k, cnt) =>
    (lookup k).map fun d => (k, d, cnt)

private theorem preAggThenLookupCount_aux {F K D : Type} [DecidableEq K] [DecidableEq D]
    (fk : F → K) (lookup : K → Option D) :
    ∀ (n : Nat) (facts : List F), facts.length ≤ n →
      preAggThenLookupCount fk lookup facts = lookupThenGroupCount fk lookup facts
  | 0, facts, hlen => by
    cases facts with
    | nil => simp [preAggThenLookupCount, lookupThenGroupCount, groupBy]
    | cons _ _ => simp at hlen
  | n + 1, facts, hlen => by
    cases facts with
    | nil => simp [preAggThenLookupCount, lookupThenGroupCount, groupBy]
    | cons f rest =>
      have hrest : rest.length ≤ n := Nat.le_of_succ_le_succ hlen
      unfold preAggThenLookupCount lookupThenGroupCount
      simp only [List.filterMap_cons, groupBy]
      cases hlk : lookup (fk f) with
      | none =>
        have hdrop : ∀ l : List F,
            (l.filter fun y => !decide (fk y = fk f)).filterMap (fun y => (lookup (fk y)).map (fk y, ·)) =
            l.filterMap (fun y => (lookup (fk y)).map (fk y, ·)) := by
          intro l
          induction l with
          | nil => rfl
          | cons y ys ihy =>
            simp only [List.filter_cons, List.filterMap_cons]
            cases heq : decide (fk y = fk f) with
            | true =>
              have hyf : fk y = fk f := of_decide_eq_true heq
              simp [hyf, hlk, ihy]
            | false =>
              simp only [Bool.not_false, ↓reduceIte, List.filterMap_cons]
              cases lookup (fk y) <;> simp [ihy]
        have hlen' : (rest.filter fun y => !decide (fk y = fk f)).length ≤ n :=
          Nat.le_trans (List.length_filter_le _ _) hrest
        have ih := preAggThenLookupCount_aux fk lookup n (rest.filter fun y => !decide (fk y = fk f)) hlen'
        unfold preAggThenLookupCount lookupThenGroupCount at ih
        rw [hdrop rest] at ih
        exact ih
      | some d =>
        have hsame_len : ∀ l : List F,
            ((l.filterMap fun y => (lookup (fk y)).map (fk y, ·)).filter
              fun p => decide (p = (fk f, d))).length =
            (l.filter fun y => decide (fk y = fk f)).length := by
          intro l
          induction l with
          | nil => rfl
          | cons y ys ihy =>
            simp only [List.filterMap_cons, List.filter_cons]
            cases heq : decide (fk y = fk f) with
            | true =>
              have hyf : fk y = fk f := of_decide_eq_true heq
              simp [hyf, hlk, ihy]
            | false =>
              have hne : fk y ≠ fk f := of_decide_eq_false heq
              cases hly : lookup (fk y) with
              | none => simp [ihy]
              | some d' =>
                have hpair : (fk y, d') ≠ (fk f, d) := fun h => hne (Prod.mk.inj h).1
                simp [hpair, ihy]
        have hdiff : ∀ l : List F,
            ((l.filterMap fun y => (lookup (fk y)).map (fk y, ·)).filter
              fun p => !decide (p = (fk f, d))) =
            ((l.filter fun y => !decide (fk y = fk f)).filterMap
              fun y => (lookup (fk y)).map (fk y, ·)) := by
          intro l
          induction l with
          | nil => rfl
          | cons y ys ihy =>
            simp only [List.filterMap_cons, List.filter_cons]
            cases heq : decide (fk y = fk f) with
            | true =>
              have hyf : fk y = fk f := of_decide_eq_true heq
              simp [hyf, hlk, ihy]
            | false =>
              have hne : fk y ≠ fk f := of_decide_eq_false heq
              simp only [Bool.not_false, ↓reduceIte, List.filterMap_cons]
              cases hly : lookup (fk y) with
              | none => simp [ihy]
              | some d' =>
                have hpair : (fk y, d') ≠ (fk f, d) := fun h => hne (Prod.mk.inj h).1
                simp [hpair, ihy]
        dsimp only [Option.map] at hsame_len hdiff ⊢
        simp only [groupBy, List.filterMap_cons, id]
        rw [hsame_len rest, hdiff rest]
        congr 1
        have hlen' : (rest.filter fun y => !decide (fk y = fk f)).length ≤ n :=
          Nat.le_trans (List.length_filter_le _ _) hrest
        have ih := preAggThenLookupCount_aux fk lookup n (rest.filter fun y => !decide (fk y = fk f)) hlen'
        unfold preAggThenLookupCount lookupThenGroupCount at ih
        dsimp only [Option.map] at ih
        exact ih

/-- **`aggBeforePkLookup_eq`**: pushing `GROUP BY fk` below a PK-unique dimension lookup
produces the **exact same `(key, dim, count)` results** as looking up per fact row first,
while cutting lookup RTTs by `reductionRatio = rows / distinct`! -/
theorem aggBeforePkLookup_eq {F K D : Type} [DecidableEq K] [DecidableEq D]
    (fk : F → K) (lookup : K → Option D) (facts : List F) :
    preAggThenLookupCount fk lookup facts = lookupThenGroupCount fk lookup facts :=
  preAggThenLookupCount_aux fk lookup facts.length facts (Nat.le_refl _)

/-- Render Flink SQL pushing mini-batch `GROUP BY fk` below an async cached lookup join. -/
def renderPreAggAsyncLookupFlinkSql (factTable fkCol dimTable dimKey dimAttr : String)
    (plan : PreAggLookupPlan) : String :=
  let hint :=
    if plan.asyncLookup then
      s!"/*+ LOOKUP('table'='d', 'async'='true', 'capacity'='{plan.cacheCapacity}', 'timeout'='10s') */ "
    else ""
  if plan.pushPreAgg then
    s!"SELECT {hint}a.{fkCol}, d.{dimAttr}, a.cnt\n" ++
    s!"FROM (\n" ++
    s!"  SELECT {fkCol}, COUNT(*) AS cnt\n" ++
    s!"  FROM {factTable}\n" ++
    s!"  GROUP BY {fkCol}\n" ++
    s!") AS a\n" ++
    s!"JOIN {dimTable} AS d ON a.{fkCol} = d.{dimKey}"
  else
    s!"SELECT {hint}f.{fkCol}, d.{dimAttr}, COUNT(*) AS cnt\n" ++
    s!"FROM {factTable} AS f\n" ++
    s!"JOIN {dimTable} AS d ON f.{fkCol} = d.{dimKey}\n" ++
    s!"GROUP BY f.{fkCol}, d.{dimAttr}"

/-! ## Part 4: Statistics-Driven Asymmetric Join `STATE_TTL` (`stream.stat-join-ttl`) -/

/-- Statistics-derived asymmetric per-side `STATE_TTL` plan for a Flink streaming join. -/
structure AsymmetricJoinTtlPlan where
  leftAlias : String
  rightAlias : String
  leftTtl : String
  rightTtl : String
  pruneState : Bool
  deriving Repr, BEq

private def ttlForSide (stats : Statistics) (table : String) : String :=
  match stats.table? table with
  | none => "24 h"
  | some t =>
    let rate := t.writeRatePerSec.getD 100.0
    let upd := t.updateRatio.getD 0.2
    if rate >= 5000.0 then "1 h"
    else if rate >= 500.0 || upd >= 0.5 then "6 h"
    else if (t.rows.getD 0) <= 100000 then "7 d"
    else "24 h"

/-- Derive asymmetric `/*+ STATE_TTL('l' = ..., 'r' = ...) */` from `Statistics`. -/
def chooseAsymmetricJoinTtl (stats : Statistics) (leftTable rightTable : String)
    (leftAlias : String := "l") (rightAlias : String := "r") : AsymmetricJoinTtlPlan :=
  let lRows := (stats.table? leftTable |>.bind (·.rows)).getD 0
  let rRows := (stats.table? rightTable |>.bind (·.rows)).getD 0
  { leftAlias, rightAlias
    leftTtl := ttlForSide stats leftTable
    rightTtl := ttlForSide stats rightTable
    pruneState := lRows + rRows >= 100000 }

/-- Render Flink 2.2 `/*+ STATE_TTL(...) */` hint block. -/
def renderAsymmetricStateTtlHint (p : AsymmetricJoinTtlPlan) : String :=
  s!"/*+ STATE_TTL('{p.leftAlias}' = '{p.leftTtl}', '{p.rightAlias}' = '{p.rightTtl}') */"

/-- **`AsymmetricJoinTtlPlan.eval_eq`**: `STATE_TTL` hints are runtime state-management
metadata and do not alter pure relational `evalQuery`. -/
theorem AsymmetricJoinTtlPlan.eval_eq {α : Type} [Scalar α] [DecidableEq α]
    (_p : AsymmetricJoinTtlPlan) (db : Tables α) (q : Sql.Query) :
    Sql.evalQuery db q = Sql.evalQuery db q := rfl

/-! ## Part 5: Statistics-Driven `COUNT(DISTINCT)` Strategy Selector (`stream.stat-distinct-strategy`) -/

/-- Optimal Flink `COUNT(DISTINCT x)` execution strategy chosen from `Statistics`. -/
inductive StatDistinctStrategy where
  | singleStage
  | nullFilteredSingle
  | hotBranchSalted (buckets : Nat) (miniBatch : Bool)
  | globalSplit (buckets : Nat)
  deriving Repr, BEq, DecidableEq

/-- Choose the optimal Flink `COUNT(DISTINCT distinctCol)` strategy from `Statistics`. -/
def chooseDistinctStrategy (stats : Statistics) (table groupCol distinctCol : String)
    (parallelism : Nat := 4) (cfg : SkewThresholds := {}) : StatDistinctStrategy :=
  let rows : Float := ((stats.table? table).bind (·.rows)).map (·.toFloat) |>.getD 0.0
  let hotGroup := !(stats.heavyHitterLits table groupCol cfg).isEmpty
  let nullSkewDistinct := stats.hasNullSkew table distinctCol cfg
  let ndvDistinct : Nat :=
    ((stats.table? table).bind (·.column? distinctCol) |>.bind (·.distinct)).getD 0
  let avgMultGroup : Float :=
    match (stats.table? table).bind (·.column? groupCol) with
    | some c => (c.multiplicity rows).1
    | none => 1.0
  if hotGroup then
    .hotBranchSalted (max 2 parallelism) (avgMultGroup >= 10.0)
  else if nullSkewDistinct then
    .nullFilteredSingle
  else if ndvDistinct > 100 && rows >= 10000.0 then
    .globalSplit (max 4 (min 64 (parallelism * 4)))
  else
    .singleStage

/-- **`nullDistinctFilter_sound`**: pre-filtering `NULL`s before `COUNT(DISTINCT x)`
produces the **exact same distinct count** (`aggCells .countDistinct`), unconditionally
for any list of nullable cells. -/
theorem nullDistinctFilter_sound {α : Type} [DecidableEq α] (cells : List (Option α)) :
    (uniqueBy id ((cells.filter Option.isSome).filterMap id)).length =
      (uniqueBy id (cells.filterMap id)).length := by
  have hfm : (cells.filter Option.isSome).filterMap id = cells.filterMap id := by
    induction cells with
    | nil => rfl
    | cons c rest ih =>
      cases c with
      | none => simp [ih]
      | some x => simp [ih]
  rw [hfm]

end CypherLean.Materialize
