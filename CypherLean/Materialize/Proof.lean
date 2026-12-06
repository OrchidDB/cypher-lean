import CypherLean.Materialize.RenderFlink

/-!
# Formal Correctness & Eventual-Equivalence Proofs for Partial Materialization

All theorems in this file are proved with zero `sorry`:

1. **Flink Static Invariants**:
   - `inferMeta_filter`: `FlinkPlan.filter` preserves `ROWTIME`, `ChangelogMode`, and `primaryKey`.
   - `inferMeta_temporalJoin_sound`: every accepted `temporalJoin` joins against a
     `versionedTable` on its complete `PRIMARY KEY` (never a stream-to-stream join)
     and preserves the probe's `ROWTIME` and `ChangelogMode`.
   - `inferMeta_tumbleAgg_sound`: `tumbleAgg` always yields `ChangelogMode.appendOnly`,
     a `windowTime` attribute, and a non-empty `PRIMARY KEY` (`window_start, window_end, ...`).
   - `inferMeta_upsertAgg_pk_nonempty`: `upsertAgg` always yields a non-empty upsert PK
     (synthesizing `__pk` for global aggregations) and drops `ROWTIME`.

2. **Watermark-Gated Tumbling Window Semantics (Over-Time Equivalence)**:
   - `windowClosed_none`: at quiescent watermark `none` (`∞`), every window is closed.
   - `windowClosed_monotone`: window closure is monotone in the watermark.
   - `tumble_not_emitted_before_windowEnd`: a window `[ws, we)` is NOT emitted at
     any finite watermark `w < we`.
   - `winStart_le_self_lt_winEnd`: for `sz > 0`, every timestamp `t` falls in
     `[winStart t sz, winEnd t sz)`.
   - `tumble_eq_quiescent_after_watermark`: once the watermark `w` reaches or exceeds
     every event's `winEnd`, `evalFlinkAt ... (some w)` of `tumbleAgg` equals the
     quiescent output `evalFlinkAt ... none`.

3. **Event-Time Temporal Join (`FOR SYSTEM_TIME AS OF`) Equivalence**:
   - `temporalLookup_eq_distinct`: when a `versionedTable` has at most one row per PK
     and its version timestamp is `≤ probeTs`, Flink's `temporalLookup` returns the
     exact same row(s) as batch SQL PK equi-join.

4. **Metadata Enrichment & Partial Materialization Equivalence**:
   - `rowOfPairs_lookup_of_nodup`: carrying extra metadata columns (PKs, event time,
     residual join keys) into the materialized table preserves exact lookup of every
     distinct carried column.
   - `partialMat_filter_join_eq`: materializing a filtered stream (with extra PK and
     event-time columns) into a Postgres sink table and joining it in PostgreSQL
     against a second table (static table or second stream, avoiding stream-to-stream
     joins) produces the exact same `OutRow`s as running the original unsplit query
     in batch SQL.

5. **Tumble-Window Pre-Aggregation + Rollup Soundness**:
   - `tumble_count_rollup_eq`: partitioning rows into tumbling windows and summing
     per-window `COUNT(*)` equals the batch `COUNT(*)`.
   - `tumble_count_nonnull_rollup_eq`: same for `COUNT(expr)`.
   - `tumble_int_sum_rollup_eq`: same for integer `SUM(expr)`.
-/

namespace CypherLean.Materialize

open CypherLean Sql

/-! ## 1. Flink Static Invariants -/

theorem inferMeta_filter (m : Mapping) (pred : Sql.Expr) (input : FlinkPlan) :
    (FlinkPlan.filter pred input).inferMeta m = input.inferMeta m := rfl

theorem inferMeta_temporalJoin_sound {m : Mapping} {isLeft : Bool} {probe : FlinkPlan}
    {buildTable probeTimeCol : String} {probeKeys : List Sql.Expr} {buildKeys : List String}
    {extraOn : List Sql.Expr} {probeOut buildOut : List (String × String)}
    {meta : StreamPlanMeta}
    (h : (FlinkPlan.temporalJoin isLeft probe buildTable probeTimeCol probeKeys buildKeys extraOn
      probeOut buildOut).inferMeta m = .ok meta) :
    ∃ pMeta bTbl,
      probe.inferMeta m = .ok pMeta ∧
      pMeta.eventTime.timeCol? = some probeTimeCol ∧
      findTable m buildTable = some bTbl ∧
      (bTbl.stream.getD {}).kind = .versionedTable ∧
      (bTbl.stream.getD {}).primaryKey = buildKeys ∧
      !(bTbl.stream.getD {}).primaryKey.isEmpty ∧
      (bTbl.stream.getD {}).watermark.isSome ∧
      meta.changelog = pMeta.changelog := by
  unfold FlinkPlan.inferMeta at h
  cases hp : probe.inferMeta m with
  | error e => simp [bind, Except.bind, hp] at h
  | ok pMeta =>
    simp [bind, Except.bind, hp] at h
    cases hrt : pMeta.eventTime.timeCol? with
    | none => simp [hrt, throw, throwThe, MonadExceptOf.throw] at h
    | some activeRt =>
      simp [hrt, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      split at h
      · rename_i hrtEq
        cases hbt : findTable m buildTable with
        | none => simp [hbt] at h
        | some bTbl =>
          simp [hbt] at h
          split at h
          · rename_i hkind
            split at h
            · cases h
            · rename_i hpkne
              split at h
              · cases h
              · rename_i hwm
                split at h
                · cases h
                · rename_i hkey
                  cases h
                  refine ⟨pMeta, bTbl, rfl, ?_, rfl, hkind, ?_, ?_, ?_, rfl⟩
                  · simpa [hrtEq] using hrt
                  · by_cases hbk : buildKeys = (bTbl.stream.getD {}).primaryKey
                    · exact hbk.symm
                    · exact False.elim (hkey (.inl hbk))
                  · cases hpkl : (bTbl.stream.getD {}).primaryKey with
                    | nil => exact False.elim (hpkne hpkl)
                    | cons _ _ => rfl
                  · cases hw : (bTbl.stream.getD {}).watermark with
                    | none => exact False.elim (hwm hw)
                    | some _ => rfl
          · cases h
      · cases h

theorem inferMeta_tumbleAgg_sound {m : Mapping} {input : FlinkPlan} {timeCol : String}
    {windowSizeMs : Nat} {groupKeys : List (Sql.Expr × String)}
    {aggs : List (PartialAgg × String)} {meta : StreamPlanMeta}
    (h : (FlinkPlan.tumbleAgg input timeCol windowSizeMs groupKeys aggs).inferMeta m = .ok meta) :
    windowSizeMs ≠ 0 ∧
    meta.changelog = .appendOnly ∧
    meta.eventTime = .windowTime "window_start" "window_end" "window_time" windowSizeMs ∧
    meta.primaryKey = ["window_start", "window_end"] ++ groupKeys.map (·.2) ∧
    !meta.primaryKey.isEmpty := by
  unfold FlinkPlan.inferMeta at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · rename_i hsz
    cases hi : input.inferMeta m with
    | error e => simp [hi] at h
    | ok iMeta =>
      simp [hi] at h
      split at h
      · cases hrt : iMeta.eventTime.timeCol? with
        | none => simp [hrt] at h
        | some activeRt =>
          simp [hrt] at h
          split at h
          · cases h
            exact ⟨by simpa using hsz, rfl, rfl, rfl, by simp⟩
          · cases h
      · cases h

theorem inferMeta_upsertAgg_pk_nonempty {m : Mapping} {input : FlinkPlan}
    {groupKeys : List (Sql.Expr × String)} {aggs : List (PartialAgg × String)}
    {meta : StreamPlanMeta}
    (h : (FlinkPlan.upsertAgg input groupKeys aggs).inferMeta m = .ok meta) :
    meta.eventTime = .absent ∧
    !meta.primaryKey.isEmpty ∧
    meta.changelog = .upsert meta.primaryKey := by
  unfold FlinkPlan.inferMeta at h
  cases hi : input.inferMeta m with
  | error e => simp [bind, Except.bind, hi] at h
  | ok iMeta =>
    simp [bind, Except.bind, pure, Except.pure, hi] at h
    cases h
    by_cases hgk : (groupKeys.map (·.2)).isEmpty
    · simp [hgk]
    · simp [hgk]

/-! ## 2. Watermark-Gated Tumbling Window Semantics -/

theorem windowClosed_none (we : Int) : windowClosed none we = true := rfl

theorem windowClosed_monotone {w1 w2 we : Int} (hle : w1 ≤ w2)
    (hc : windowClosed (some w1) we = true) :
    windowClosed (some w2) we = true := by
  simp only [windowClosed, decide_eq_true_eq] at hc ⊢
  omega

/-- A tumbling window `[ws, we)` is NOT emitted at any finite watermark `w < we`. -/
theorem tumble_not_emitted_before_windowEnd {w we : Int} (hlt : w < we) :
    windowClosed (some w) we = false := by
  simp only [windowClosed, decide_eq_false_iff_not]
  omega

/-- For any positive window size `sz > 0`, every event timestamp `t` lies in
`[winStart t sz, winEnd t sz)`. -/
theorem winStart_le_self_lt_winEnd (t : Int) {sz : Nat} (hsz : 0 < sz) :
    winStart t sz ≤ t ∧ t < winEnd t sz := by
  have hne : (sz == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  have hpos : (0 : Int) < Int.ofNat sz := Int.ofNat_pos.mpr hsz
  have hmod_nonneg : 0 ≤ t.emod (Int.ofNat sz) := Int.emod_nonneg t (by omega)
  have hmod_lt : t.emod (Int.ofNat sz) < Int.ofNat sz := Int.emod_lt_of_pos t hpos
  have hdiv : t.ediv (Int.ofNat sz) * Int.ofNat sz + t.emod (Int.ofNat sz) = t := by
    rw [Int.mul_comm]
    exact Int.ediv_add_emod t (Int.ofNat sz)
  simp only [winStart, winEnd, hne, ↓reduceIte]
  constructor <;> omega

/-- Helper: if two `filterMap` functions agree on every element of `xs`,
then their `filterMap` outputs are identical. -/
private theorem filterMap_congr_of_all {β γ : Type} {xs : List β} {f g : β → Option γ}
    (h : ∀ x ∈ xs, f x = g x) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filterMap_cons, h x (by simp)]
    cases g x <;> simp [ih (fun y hy => h y (by simp [hy]))]

/-- **Eventual Equivalence for Tumbling Windows**:
Once watermark `w` reaches or exceeds `winEnd t sz` for every event in `input`,
and `input` itself is watermark-invariant (e.g. scan/filter/project/temporalJoin),
`tumbleAgg` at finite watermark `some w` emits the EXACT same rows as at quiescent
watermark `none` (`∞`). -/
theorem tumble_eq_quiescent_after_watermark {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int)
    (input : FlinkPlan) (timeCol : String) (sz : Nat)
    (groupKeys : List (Sql.Expr × String)) (aggs : List (PartialAgg × String))
    (w : Int)
    (hInput : evalFlinkAt m db tsOf (some w) input = evalFlinkAt m db tsOf none input)
    (hClosed : ∀ r ∈ evalFlinkAt m db tsOf none input, ∀ t, tsOf (r timeCol) = some t →
      winEnd t sz ≤ w) :
    evalFlinkAt m db tsOf (some w) (.tumbleAgg input timeCol sz groupKeys aggs) =
    evalFlinkAt m db tsOf none (.tumbleAgg input timeCol sz groupKeys aggs) := by
  simp only [evalFlinkAt, hInput]
  apply filterMap_congr_of_all
  intro grp hgrp
  cases grp with
  | nil => rfl
  | cons head tail =>
    rcases head with ⟨ws, we, gVals, r0⟩
    have hmem : (ws, we, gVals, r0) ∈
        (evalFlinkAt m db tsOf none input).filterMap (fun r =>
          match tsOf (r timeCol) with
          | some t =>
            let ws := winStart t sz
            let we := ws + Int.ofNat sz
            let gVals := groupKeys.map fun (e, _) => Sql.evalExpr db [[r]] [] e
            some (ws, we, gVals, r)
          | none => none) :=
      groupBy_mem_subset _ _ _ hgrp _ (by simp)
    rw [List.mem_filterMap] at hmem
    obtain ⟨r, hrIn, hrEq⟩ := hmem
    cases hts : tsOf (r timeCol) with
    | none => simp [hts] at hrEq
    | some t =>
      simp only [hts, Option.some.injEq, Prod.mk.injEq] at hrEq
      have hwe : we = winEnd t sz := by
        unfold winEnd
        exact hrEq.2.1.symm
      have hle : we ≤ w := hwe ▸ hClosed r hrIn t hts
      simp [windowClosed, hle]

/-! ## 3. Event-Time Temporal Join (`FOR SYSTEM_TIME AS OF`) Equivalence -/

/-- When a versioned build table has at most one row matching `pkVals` (distinct PK)
and that row's version timestamp is `≤ probeTs`, Flink's `temporalLookup` returns
the exact same list of rows as batch SQL equi-join filtering on `buildKeys`. -/
theorem temporalLookup_eq_distinct {α : Type} [Scalar α] [DecidableEq α]
    (buildRows : List (Row α)) (buildKeys : List String) (pkVals : List (Option α))
    (buildTimeCol : String) (tsOf : Option α → Option Int) (pt : Int)
    (hDistinct : (buildRows.filter fun b => keyEq pkVals (buildKeys.map b)).length ≤ 1)
    (hVersionReady : ∀ b ∈ buildRows, keyEq pkVals (buildKeys.map b) = true →
      ∃ bt, tsOf (b buildTimeCol) = some bt ∧ bt ≤ pt) :
    temporalLookup buildRows buildKeys pkVals (some buildTimeCol) tsOf (some pt) =
    buildRows.filter (fun b => keyEq pkVals (buildKeys.map b)) := by
  unfold temporalLookup
  generalize hkm : (buildRows.filter fun b => keyEq pkVals (buildKeys.map b)) = km
  rw [hkm] at hDistinct
  cases km with
  | nil => rfl
  | cons b rest =>
    cases rest with
    | cons b2 rest2 => simp at hDistinct
    | nil =>
      have hbMem : b ∈ buildRows.filter (fun b => keyEq pkVals (buildKeys.map b)) := by
        rw [hkm]; simp
      rw [List.mem_filter] at hbMem
      obtain ⟨bt, hbt, hle⟩ := hVersionReady b hbMem.1 hbMem.2
      simp [hbt, hle]

/-! ## 4. Metadata Enrichment & Partial Materialization Equivalence -/

/-- Looking up a column `c` in `rowOfPairs` returns its paired value `v` when `c`
appears with `v` and all earlier pairs have distinct names — regardless of any
extra metadata columns (PKs, event time, join keys) also present in the row. -/
theorem rowOfPairs_lookup_of_nodup {α : Type} {pairs : List (String × Option α)}
    (hNodup : (pairs.map Prod.fst).Nodup) {c : String} {v : Option α}
    (hmem : (c, v) ∈ pairs) :
    rowOfPairs pairs c = v := by
  induction pairs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨k, val⟩
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      simp [rowOfPairs]
    · have hne : (k == c) = false := by
        simp only [beq_eq_false_iff_ne]
        intro hkc
        apply hNodup.1
        rw [hkc]
        exact List.mem_map.mpr ⟨(c, v), htl, rfl⟩
      simp only [rowOfPairs, List.find?_cons, hne]
      exact ih hNodup.2 htl

/-- Looking up `withMaterialized db name rows` on `name` returns `rows`,
and on any other table `t ≠ name` returns `db t`. -/
theorem withMaterialized_self {α : Type} (db : Tables α) (name : String) (rows : List (Row α)) :
    withMaterialized db name rows name = rows := by
  simp [withMaterialized]

theorem withMaterialized_other {α : Type} (db : Tables α) {name t : String} (rows : List (Row α))
    (hne : t ≠ name) :
    withMaterialized db name rows t = db t := by
  have : (t == name) = false := beq_eq_false_iff_ne.mpr hne
  simp [withMaterialized, this]

/-- **Partial Materialization Equivalence (Filter + Enriched Project + Residual Join)**:
Suppose we have a batch query over a driving stream `S` and a residual table `R`
(which may be a static Postgres table OR a second stream, avoiding stream-to-stream
joins in Flink):
- Flink executes `filter pred (scan S)` and projects a carried column list `carried`
  (which may contain extra metadata columns like PKs and `event_time`), writing into
  a fresh sink table `matTable ≠ R`.
- PostgreSQL joins `matTable` with `R` on `joinPred` and projects `outItems`.
If every column read from `S` in `joinPred` and `outItems` is present in `carried`
(with no duplicate names in `carried`), `pred` only depends on position 0, and
`joinPred`/`outItems` do not depend on `matTbl`, then the split plan evaluates to
the **exact same `OutRow`s** as the original unsplit batch query! -/
theorem partialMat_filter_join_eq {α : Type} [Scalar α] [DecidableEq α]
    (m : Mapping) (db : Tables α) (tsOf : Option α → Option Int) (watermark : Option Int)
    (streamTbl residualTbl matTbl : String)
    (hFreshR : residualTbl ≠ matTbl)
    (pred : Sql.Expr)
    (carried : List String)
    (hCarriedNodup : carried.Nodup)
    (joinPred : Sql.Expr)
    (outItems : List (Sql.Expr × String))
    (hPredPos : ∀ r s, Sql.evalExpr db [[r, s]] [] pred = Sql.evalExpr db [[r]] [] pred)
    (hJoinCongr : ∀ r s,
      (∀ c ∈ carried, (rowOfPairs (carried.map fun k => (k, r k))) c = r c) →
      Sql.evalExpr (withMaterialized db matTbl
        (evalFlinkAt m db tsOf watermark
          (.project (carried.map fun c => (.col 0 0 c, c)) (.filter pred (.scan streamTbl)))))
        [[rowOfPairs (carried.map fun k => (k, r k)), s]] [] joinPred =
      Sql.evalExpr db [[r, s]] [] joinPred)
    (hOutCongr : ∀ r s,
      (∀ c ∈ carried, (rowOfPairs (carried.map fun k => (k, r k))) c = r c) →
      Sql.evalItems (withMaterialized db matTbl
        (evalFlinkAt m db tsOf watermark
          (.project (carried.map fun c => (.col 0 0 c, c)) (.filter pred (.scan streamTbl)))))
        [[rowOfPairs (carried.map fun k => (k, r k)), s]]
        [[rowOfPairs (carried.map fun k => (k, r k)), s]] outItems =
      Sql.evalItems db [[r, s]] [[r, s]] outItems) :
    let fp := FlinkPlan.project (carried.map fun c => (.col 0 0 c, c))
                (.filter pred (.scan streamTbl))
    let pgSelect : Sql.Select :=
      .mk false outItems [.item (.table matTbl), .item (.table residualTbl)]
        [joinPred] none [] 0 none
    let batchSelect : Sql.Select :=
      .mk false outItems [.item (.table streamTbl), .item (.table residualTbl)]
        [pred, joinPred] none [] 0 none
    let sink : SinkSpec := {
      tableName := matTbl, columns := [], primaryKey := [], eventTimeCol := none,
      changelog := .appendOnly
    }
    evalSplitAt m db tsOf watermark { flink := some (fp, sink), postgres := pgSelect } =
    Sql.evalQuery db batchSelect := by
  dsimp only
  have hProjEq : ∀ r : Row α, ∀ c ∈ carried,
      rowOfPairs (carried.map fun k => (k, r k)) c = r c := by
    intro r c hc
    apply rowOfPairs_lookup_of_nodup
    · have hId : (carried.map fun k => (k, r k)).map Prod.fst = carried := by
        rw [List.map_map]
        exact List.map_id' carried
      rwa [hId]
    · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have hProjEval : ∀ r : Row α,
      rowOfPairs ((carried.map fun c => (Expr.col 0 0 c, c)).map
        fun (e, name) => (name, Sql.evalExpr db [[r]] [] e)) =
      rowOfPairs (carried.map fun k => (k, r k)) := by
    intro r
    rw [List.map_map]
    congr 1
  let db' := withMaterialized db matTbl
    (evalFlinkAt m db tsOf watermark
      (.project (carried.map fun c => (.col 0 0 c, c)) (.filter pred (.scan streamTbl))))
  have hSelf : db' matTbl =
      ((db streamTbl).filter (fun r => isTrue (Sql.evalExpr db [[r]] [] pred))).map
        (fun r => rowOfPairs (carried.map fun k => (k, r k))) := by
    simp only [db', withMaterialized_self, evalFlinkAt]
    exact List.map_congr_left fun r _ => hProjEval r
  have hOther : db' residualTbl = db residualTbl := withMaterialized_other db _ hFreshR
  simp only [evalSplitAt, Sql.evalQuery]
  change Sql.evalSelect db' []
      (.mk false outItems [.item (.table matTbl), .item (.table residualTbl)]
        [joinPred] none [] 0 none) =
    Sql.evalSelect db []
      (.mk false outItems [.item (.table streamTbl), .item (.table residualTbl)]
        [pred, joinPred] none [] 0 none)
  simp only [Sql.evalSelect, Sql.evalFroms, Sql.evalItem, hSelf, hOther,
    Sql.orderRows_nil, Sql.window, List.drop_zero, Sql.holdsAll, Bool.and_true,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  rw [List.flatMap_map, List.flatMap_map, List.flatMap_map]
  -- Both sides iterate over `r ∈ db streamTbl` (with `pred` filtering `r`), then `s ∈ db residualTbl`.
  have hLoop : ∀ (streamRows : List (Row α)),
      (((streamRows.filter (fun r => isTrue (Sql.evalExpr db [[r]] [] pred))).flatMap fun r =>
          (db residualTbl).map fun s => [rowOfPairs (carried.map fun k => (k, r k)), s]).filter
        fun lv => isTrue (Sql.evalExpr db' [lv] [] joinPred)).map
        (fun lv => Sql.evalItems db' [lv] [lv] outItems) =
      ((streamRows.flatMap fun r => (db residualTbl).map fun s => [r, s]).filter
        fun lv => isTrue (Sql.evalExpr db [lv] [] pred) && isTrue (Sql.evalExpr db [lv] [] joinPred)).map
        (fun lv => Sql.evalItems db [lv] [lv] outItems) := by
    intro streamRows
    induction streamRows with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.filter_cons, List.flatMap_cons, List.filter_append, List.map_append]
      by_cases hp : isTrue (Sql.evalExpr db [[r]] [] pred) = true
      · simp only [hp, ↓reduceIte, List.flatMap_cons, List.filter_append, List.map_append]
        congr 1
        · have hInner : ∀ (resRows : List (Row α)),
              ((resRows.map fun s => [rowOfPairs (carried.map fun k => (k, r k)), s]).filter
                fun lv => isTrue (Sql.evalExpr db' [lv] [] joinPred)).map
                (fun lv => Sql.evalItems db' [lv] [lv] outItems) =
              ((resRows.map fun s => [r, s]).filter
                fun lv => isTrue (Sql.evalExpr db [lv] [] pred) && isTrue (Sql.evalExpr db [lv] [] joinPred)).map
                (fun lv => Sql.evalItems db [lv] [lv] outItems) := by
            intro resRows
            induction resRows with
            | nil => rfl
            | cons s ss ihs =>
              have hJ : Sql.evalExpr db' [[rowOfPairs (carried.map fun k => (k, r k)), s]] [] joinPred =
                  Sql.evalExpr db [[r, s]] [] joinPred := hJoinCongr r s (hProjEq r)
              have hO : Sql.evalItems db' [[rowOfPairs (carried.map fun k => (k, r k)), s]]
                  [[rowOfPairs (carried.map fun k => (k, r k)), s]] outItems =
                  Sql.evalItems db [[r, s]] [[r, s]] outItems := hOutCongr r s (hProjEq r)
              simp only [List.map_cons, List.filter_cons, hPredPos r s, hp, Bool.true_and, hJ]
              by_cases hj : isTrue (Sql.evalExpr db [[r, s]] [] joinPred) = true
              · simp [hj, hO, ihs]
              · simp [hj, ihs]
          exact hInner (db residualTbl)
      · have hpf : isTrue (Sql.evalExpr db [[r]] [] pred) = false := by
          cases h : isTrue (Sql.evalExpr db [[r]] [] pred) <;> simp_all
        simp only [hp, ↓reduceIte]
        have hDrop : ((db residualTbl).map fun s => [r, s]).filter
            (fun lv => isTrue (Sql.evalExpr db [lv] [] pred) && isTrue (Sql.evalExpr db [lv] [] joinPred)) = [] := by
          induction (db residualTbl) with
          | nil => rfl
          | cons s ss ihs =>
            simp only [List.map_cons, List.filter_cons, hPredPos r s, hpf, Bool.false_and]
            exact ihs
        rw [hDrop, List.map_nil, List.nil_append]
        exact ih
  simpa [List.map_map] using hLoop (db streamTbl)

/-! ## 5. Tumble-Window Pre-Aggregation + Rollup Algebraic Soundness -/

/-- Partitioning a list by a boolean predicate yields a permutation of the original list. -/
private theorem filter_append_filter_not_perm {β : Type _} (p : β → Bool) :
    ∀ xs : List β, (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs
  | [] => .nil
  | x :: xs => by
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.perm_middle (l₁ := xs.filter p) (a := x) (l₂ := xs.filter (fun y => !p y))).trans
        (List.Perm.cons x (filter_append_filter_not_perm p xs))
    · simp only [List.filter_cons, hpx, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        List.cons_append]
      exact List.Perm.cons x (filter_append_filter_not_perm p xs)

/-- Flattening `groupBy key xs` is a permutation of `xs`. -/
theorem groupBy_flatten_perm [DecidableEq κ] (key : β → κ) (xs : List β) :
    (groupBy key xs).flatten.Perm xs := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n → (groupBy key xs).flatten.Perm xs := by
    intro n; induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        simp only [groupBy, List.flatten_cons, List.cons_append]
        have hlt : (rest.filter (fun y => !decide (key y = key x))).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
        have hih := ih _ hlt
        have hpart : (rest.filter (fun y => decide (key y = key x)) ++
            rest.filter (fun y => !decide (key y = key x))).Perm rest :=
          @filter_append_filter_not_perm β (fun y => decide (key y = key x)) rest
        exact List.Perm.cons x ((List.Perm.append_left _ hih).trans hpart)
  exact aux xs.length xs (Nat.le_refl _)

/-- Summing the lengths of a list of buckets equals the length of their concatenation. -/
theorem sum_map_length_eq_length_flatten {β : Type} (buckets : List (List β)) :
    (buckets.map List.length).sum = buckets.flatten.length := by
  induction buckets with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_append, ih]

/-- **Tumble-Window `COUNT(*)` Rollup Exactness**:
Partitioning a group's rows into tumbling windows (via `groupBy (fun r => winStart (ts r) sz)`)
and summing each window's `COUNT(*)` in PostgreSQL produces the EXACT same count
as running batch `COUNT(*)` directly on the group! -/
theorem tumble_count_rollup_eq {β : Type} (ts : β → Int) (sz : Nat) (rows : List β) :
    ((groupBy (fun r => winStart (ts r) sz) rows).map List.length).sum = rows.length := by
  rw [sum_map_length_eq_length_flatten]
  exact (groupBy_flatten_perm (fun r => winStart (ts r) sz) rows).length_eq

/-- **Tumble-Window `COUNT(expr)` Rollup Exactness**:
Partitioning a group's rows into tumbling windows and summing each window's
non-null count equals the batch non-null count of the whole group. -/
theorem tumble_count_nonnull_rollup_eq {β γ : Type} (ts : β → Int) (sz : Nat)
    (evalArg : β → Option γ) (rows : List β) :
    ((groupBy (fun r => winStart (ts r) sz) rows).map
      (fun w => (w.filterMap evalArg).length)).sum =
    (rows.filterMap evalArg).length := by
  have hlen : ∀ bs : List (List β),
      (bs.map (fun w => (w.filterMap evalArg).length)).sum =
      (bs.flatten.filterMap evalArg).length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      simp [List.sum_cons, List.flatten_cons, List.filterMap_append, List.length_append, ih]
  rw [hlen]
  exact ((groupBy_flatten_perm (fun r => winStart (ts r) sz) rows).filterMap evalArg).length_eq

private theorem int_list_sum_append (a b : List Int) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [List.sum_cons, ih]; omega

private theorem int_list_sum_perm {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Tumble-Window `SUM` Rollup Exactness (over `Int`)**:
Partitioning a group's integer values into tumbling windows and summing each
window's partial sum equals the batch `SUM` of the whole group. -/
theorem tumble_int_sum_rollup_eq {β : Type} (ts : β → Int) (sz : Nat)
    (val : β → Int) (rows : List β) :
    ((groupBy (fun r => winStart (ts r) sz) rows).map
      (fun w => (w.map val).sum)).sum =
    (rows.map val).sum := by
  have hsum : ∀ bs : List (List β),
      (bs.map (fun w => (w.map val).sum)).sum =
      (bs.flatten.map val).sum := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b rest ih =>
      simp [List.sum_cons, List.flatten_cons, List.map_append, int_list_sum_append, ih]
  rw [hsum]
  exact int_list_sum_perm ((groupBy_flatten_perm (fun r => winStart (ts r) sz) rows).map val)

/-! ## 6. Pulling Batch `= ANY($param)` Filters Out of Derived Subqueries (`subq.any-all`) -/

private theorem exprBeq_col_right {e : Sql.Expr} {l p : Nat} {c : String}
    (h : exprBeq e (.col l p c) = true) : e = .col l p c := by
  cases e <;> simp [exprBeq] at h
  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
  rfl

private theorem isTrue_andCell {α : Type} [Scalar α] [DecidableEq α] (a b : Option α) :
    isTrue (andCell a b) = (isTrue a && isTrue b) := by
  unfold isTrue andCell boolCell
  cases ha : truthOf a with
  | none =>
    cases hb : truthOf b with
    | none => simp [and3, truthOf]
    | some bv => cases bv <;> simp [and3, truthOf, Scalar.truth_ofBool]
  | some av =>
    cases av <;> cases hb : truthOf b with
    | none => simp [and3, truthOf, Scalar.truth_ofBool]
    | some bv => cases bv <;> simp [and3, truthOf, Scalar.truth_ofBool]

private theorem holdsAll_splitConjuncts {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) :
    ∀ e : Sql.Expr, holdsAll db S (splitConjuncts e) = isTrue (evalExpr db S [] e)
  | .and a b => by
    simp only [splitConjuncts, holdsAll_append, holdsAll_splitConjuncts db S a,
      holdsAll_splitConjuncts db S b, evalExpr, isTrue_andCell]
  | .col _ _ _ | .lit _ | .cmp _ _ _ | .arith _ _ _ | .or _ _ | .not _
  | .isNull _ | .isNotNull _ | .caseWhen _ _ | .size _ | .abs _ | .strPred _ _ _
  | .fn _ _ | .countStar | .agg _ _ | .exists _ | .sub _ | .array _ => by
    simp [splitConjuncts, holdsAll]

private theorem holdsAll_flatMap_splitConjuncts {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (fs : List Sql.Expr) :
    holdsAll db S (fs.flatMap splitConjuncts) = holdsAll db S fs := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.flatMap_cons, holdsAll_append, holdsAll_splitConjuncts, holdsAll, ih]

mutual
private theorem evalExpr_isConstExpr {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) :
    ∀ e : Sql.Expr, isConstExpr e = true →
      evalExpr db S₁ grp₁ e = evalExpr db S₂ grp₂ e
  | .lit _, _ => rfl
  | .cmp op a b, h => by
    simp only [isConstExpr, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ a h.1,
      evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ b h.2]
  | .arith op a b, h => by
    simp only [isConstExpr, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ a h.1,
      evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ b h.2]
  | .and a b, h => by
    simp only [isConstExpr, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ a h.1,
      evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ b h.2]
  | .or a b, h => by
    simp only [isConstExpr, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ a h.1,
      evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ b h.2]
  | .strPred op a b, h => by
    simp only [isConstExpr, Bool.and_eq_true] at h
    simp only [evalExpr, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ a h.1,
      evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ b h.2]
  | .not a, h => by
    simp only [isConstExpr] at h
    simp only [evalExpr, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ a h]
  | .isNull a, h => by
    simp only [isConstExpr] at h
    simp only [evalExpr, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ a h]
  | .isNotNull a, h => by
    simp only [isConstExpr] at h
    simp only [evalExpr, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ a h]
  | .size a, h => by
    simp only [isConstExpr] at h
    simp only [evalExpr, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ a h]
  | .abs a, h => by
    simp only [isConstExpr] at h
    simp only [evalExpr, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ a h]
  | .caseWhen arms d, h => by
    simp only [isConstExpr, Bool.and_eq_true] at h
    simp only [evalExpr, evalArms_isConstArms db S₁ S₂ grp₁ grp₂ arms h.1,
      evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ d h.2]
  | .fn name xs, h => by
    simp only [isConstExpr] at h
    simp only [evalExpr, evalValues_isConstExprs db S₁ S₂ grp₁ grp₂ xs h]
  | .array xs, h => by
    simp only [isConstExpr] at h
    simp only [evalExpr, evalValues_isConstExprs db S₁ S₂ grp₁ grp₂ xs h]
  | .col _ _ _, h => by simp [isConstExpr] at h
  | .countStar, h => by simp [isConstExpr] at h
  | .agg _ _, h => by simp [isConstExpr] at h
  | .exists _, h => by simp [isConstExpr] at h
  | .sub _, h => by simp [isConstExpr] at h

private theorem evalValues_isConstExprs {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) :
    ∀ xs : List Sql.Expr, isConstExprs xs = true →
      evalValues db S₁ grp₁ xs = evalValues db S₂ grp₂ xs
  | [], _ => rfl
  | e :: es, h => by
    simp only [isConstExprs, Bool.and_eq_true] at h
    simp only [evalValues, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ e h.1,
      evalValues_isConstExprs db S₁ S₂ grp₁ grp₂ es h.2]

private theorem evalArms_isConstArms {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S₁ S₂ : Stack α) (grp₁ grp₂ : List (Level α)) :
    ∀ arms : List (Sql.Expr × Sql.Expr), isConstArms arms = true →
      evalArms db S₁ grp₁ arms = evalArms db S₂ grp₂ arms
  | [], _ => rfl
  | (c, v) :: rest, h => by
    simp only [isConstArms, Bool.and_eq_true] at h
    simp only [evalArms, evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ c h.1.1,
      evalExpr_isConstExpr db S₁ S₂ grp₁ grp₂ v h.1.2,
      evalArms_isConstArms db S₁ S₂ grp₁ grp₂ rest h.2]
end

private theorem lookupCell_evalItems_of_find {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (grp : List (Level α))
    (items : List (Sql.Expr × String)) (oname : String) (ie : Sql.Expr) (oname' : String)
    (hfind : items.find? (fun p => p.2 == oname) = some (ie, oname')) :
    lookupCell (evalItems db S grp items) oname = evalExpr db S grp ie := by
  induction items with
  | nil => simp at hfind
  | cons hd tl ih =>
    rcases hd with ⟨e, n⟩
    simp only [List.find?_cons, evalItems, lookupCell] at hfind ⊢
    cases hne : (n == oname)
    · simp only [hne] at hfind ⊢
      exact ih hfind
    · simp only [hne, Option.some.injEq, Prod.mk.injEq] at hfind ⊢
      rcases hfind with ⟨rfl, _⟩
      rfl

private theorem uniqueBy_id_filter {β : Type} [DecidableEq β] (p : β → Bool) :
    ∀ xs : List β, uniqueBy id (xs.filter p) = (uniqueBy id xs).filter p
  | [] => rfl
  | x :: xs => by
    have ih := uniqueBy_id_filter p xs
    cases hpx : p x with
    | false =>
      simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, uniqueBy]
      split
      · exact ih
      · simp [List.filter_cons, hpx, ih]
    | true =>
      have hany : (xs.filter p).any (fun y => decide (y = x)) = xs.any (fun y => decide (y = x)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨y, ⟨hy, _⟩, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨hy, hpx⟩, rfl⟩
      simp only [List.filter_cons, hpx, ↓reduceIte, uniqueBy, id, hany]
      split
      · exact ih
      · simp [List.filter_cons, hpx, ih]

private theorem groupBy_filter_of_key_inv {β κ : Type} [DecidableEq κ]
    (key : β → κ) (p : β → Bool) (hinv : ∀ x y, key x = key y → p x = p y) (xs : List β) :
    groupBy key (xs.filter p) =
      (groupBy key xs).filter (fun g => match g with | [] => false | x :: _ => p x) := by
  have aux : ∀ (n : Nat) (xs : List β), xs.length ≤ n →
      groupBy key (xs.filter p) =
        (groupBy key xs).filter (fun g => match g with | [] => false | x :: _ => p x) := by
    intro n
    induction n with
    | zero =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons _ _ => simp at hl
    | succ m ih =>
      intro xs hl
      cases xs with
      | nil => simp [groupBy]
      | cons x rest =>
        have hlt : (rest.filter (fun y => !decide (key y = key x))).length ≤ m :=
          Nat.le_trans (List.length_filter_le _ _) (by simp at hl; omega)
        cases hpx : p x with
        | true =>
          simp only [List.filter_cons, hpx, ↓reduceIte, groupBy]
          have hsame : (rest.filter p).filter (fun y => decide (key y = key x)) =
              rest.filter (fun y => decide (key y = key x)) := by
            rw [List.filter_filter]
            apply List.filter_congr
            intro y _
            cases hky : decide (key y = key x)
            · simp
            · have heq : key y = key x := of_decide_eq_true hky
              simp [hinv y x heq, hpx]
          have hdiff : (rest.filter p).filter (fun y => !decide (key y = key x)) =
              (rest.filter (fun y => !decide (key y = key x))).filter p := by
            rw [List.filter_filter, List.filter_filter]
            apply List.filter_congr
            intro y _; exact Bool.and_comm _ _
          rw [hsame, hdiff, ih _ hlt]
        | false =>
          simp only [List.filter_cons, hpx, Bool.false_eq_true, ↓reduceIte, groupBy]
          rw [← ih _ hlt]
          congr 1
          rw [List.filter_filter]
          apply List.filter_congr
          intro y _
          cases hpy : p y
          · simp
          · have hne : key y ≠ key x := by
              intro heq
              have := hinv y x heq
              rw [hpy, hpx] at this
              cases this
            simp [hne]
  exact aux xs.length xs (Nat.le_refl _)

private theorem flatMap_filter_comm {β γ : Type} (xs : List β) (f : β → List γ)
    (p : β → Bool) (q : γ → Bool) (h : ∀ x ∈ xs, ∀ y ∈ f x, q y = p x) :
    (xs.filter p).flatMap f = (xs.flatMap f).filter q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have ih' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [List.filter_cons, List.flatMap_cons, List.filter_append]
    cases hpx : p x with
    | true =>
      have hfx : (f x).filter q = f x :=
        List.filter_eq_self.mpr fun y hy => by rw [h x (List.mem_cons_self ..) y hy, hpx]
      simp [hpx, hfx, ih']
    | false =>
      have hfx : (f x).filter q = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by rw [h x (List.mem_cons_self ..) y hy, hpx]; simp
      simp [hpx, hfx, ih']

private theorem evalFroms_filter_prefix {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α) (fs : List Sql.From) (acc : List (Level α))
    (p : Level α → Bool) (hpre : ∀ lv ∈ acc, ∀ ext, p (lv ++ ext) = p lv) :
    evalFroms db S fs (acc.filter p) = (evalFroms db S fs acc).filter p := by
  rw [evalFroms_flatMap, evalFroms_flatMap]
  apply flatMap_filter_comm
  intro lv hlv lv' hlv'
  obtain ⟨ext, rfl, _⟩ := evalFroms_prefix db S fs lv lv' hlv'
  exact hpre lv hlv ext

/-- A pulled predicate at outer FROM position `pos` has the shape
`__pg_quant(.col 0 pos oname, paramE, "= ANY")` with constant `paramE`. -/
private def IsPulledAt (pos : Nat) (e : Sql.Expr) : Prop :=
  ∃ oname paramE,
    e = .fn "__pg_quant" [.col 0 pos oname, paramE, .lit (.string "= ANY")] ∧
    isConstExpr paramE = true

/-- A pulled predicate is well-formed with respect to the inner derived subquery's
`iItems` and `iGrp`. -/
private def PulledOk (pos : Nat) (iItems : List (Sql.Expr × String))
    (iGrp : Option (List Sql.Expr)) (e : Sql.Expr) : Prop :=
  ∃ ip ic oname paramE,
    e = .fn "__pg_quant" [.col 0 pos oname, paramE, .lit (.string "= ANY")] ∧
    isConstExpr paramE = true ∧
    iItems.find? (fun p => p.2 == oname) = some (.col 0 ip ic, oname) ∧
    match iGrp with
    | none => True
    | some gks => (.col 0 ip ic) ∈ gks

private theorem pulledOk_isPulledAt {pos : Nat} {iItems : List (Sql.Expr × String)}
    {iGrp : Option (List Sql.Expr)} {e : Sql.Expr} (h : PulledOk pos iItems iGrp e) :
    IsPulledAt pos e := by
  rcases h with ⟨_, _, oname, paramE, rfl, hconst, _, _⟩
  exact ⟨oname, paramE, rfl, hconst⟩

private theorem holdsAll_isPulledAt_congr {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pos : Nat) (es : List Sql.Expr) (h : ∀ e ∈ es, IsPulledAt pos e)
    (lv₁ lv₂ : Level α) (heq : lv₁[pos]? = lv₂[pos]?) :
    holdsAll db [lv₁] es = holdsAll db [lv₂] es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases h e (List.mem_cons_self ..) with ⟨oname, paramE, rfl, hconst⟩
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [holdsAll, evalExpr, evalValues, lookupCol, List.getElem?_cons_zero, heq,
      evalExpr_isConstExpr db [lv₁] [lv₂] [] [] paramE hconst, ih']

/-- Evaluate a list of pulled predicates at position `pos` on a single derived `Row α`. -/
private def evalPulledOnRow {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pos : Nat) (row : Row α) (es : List Sql.Expr) : Bool :=
  holdsAll db [List.replicate pos nullRow ++ [row]] es

private theorem replicate_append_getElem?_self {β : Type} (pos : Nat) (d x : β) :
    (List.replicate pos d ++ [x])[pos]? = some x := by
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem holdsAll_eq_evalPulledOnRow {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pos : Nat) (es : List Sql.Expr) (h : ∀ e ∈ es, IsPulledAt pos e)
    (lv : Level α) (row : Row α) (hlv : lv[pos]? = some row) :
    holdsAll db [lv] es = evalPulledOnRow db pos row es :=
  holdsAll_isPulledAt_congr db pos es h lv (List.replicate pos nullRow ++ [row])
    (by rw [hlv, replicate_append_getElem?_self])

private theorem evalPulledOnRow_append {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pos : Nat) (row : Row α) (es₁ es₂ : List Sql.Expr) :
    evalPulledOnRow db pos row (es₁ ++ es₂) =
      (evalPulledOnRow db pos row es₁ && evalPulledOnRow db pos row es₂) :=
  holdsAll_append db _ es₁ es₂

private theorem evalPulledOnRow_evalItems_grp_indep {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pos : Nat) (iItems : List (Sql.Expr × String))
    (iGrp : Option (List Sql.Expr)) (es : List Sql.Expr)
    (hok : ∀ e ∈ es, PulledOk pos iItems iGrp e)
    (ilv : Level α) (grp₁ grp₂ : List (Level α)) :
    evalPulledOnRow db pos (lookupCell (evalItems db [ilv] grp₁ iItems)) es =
    evalPulledOnRow db pos (lookupCell (evalItems db [ilv] grp₂ iItems)) es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases hok e (List.mem_cons_self ..) with ⟨ip, ic, oname, paramE, rfl, hconst, hfind, _⟩
    have ih' := ih (fun x hx => hok x (List.mem_cons_of_mem _ hx))
    have h1 := lookupCell_evalItems_of_find db [ilv] grp₁ iItems oname (.col 0 ip ic) oname hfind
    have h2 := lookupCell_evalItems_of_find db [ilv] grp₂ iItems oname (.col 0 ip ic) oname hfind
    simp only [evalPulledOnRow, holdsAll, evalExpr, evalValues, lookupCol,
      List.getElem?_cons_zero, replicate_append_getElem?_self] at ih' ⊢
    rw [h1, h2, ih']
    simp only [evalExpr]
    rw [evalExpr_isConstExpr db
      [List.replicate pos nullRow ++ [lookupCell (evalItems db [ilv] grp₁ iItems)]]
      [List.replicate pos nullRow ++ [lookupCell (evalItems db [ilv] grp₂ iItems)]]
      [] [] paramE hconst]

private theorem evalPulledOnRow_key_inv {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pos : Nat) (iItems : List (Sql.Expr × String))
    (gks : List Sql.Expr) (es : List Sql.Expr)
    (hok : ∀ e ∈ es, PulledOk pos iItems (some gks) e)
    (ilv₁ ilv₂ : Level α) (hkey : evalKeys db [ilv₁] gks = evalKeys db [ilv₂] gks) :
    evalPulledOnRow db pos (lookupCell (evalItems db [ilv₁] [] iItems)) es =
    evalPulledOnRow db pos (lookupCell (evalItems db [ilv₂] [] iItems)) es := by
  have hmem_eq : ∀ gk ∈ gks, evalExpr db [ilv₁] [] gk = evalExpr db [ilv₂] [] gk := by
    intro gk hgk
    rw [evalKeys_map, evalKeys_map] at hkey
    have aux : ∀ (ks : List Sql.Expr),
        ks.map (evalExpr db [ilv₁] []) = ks.map (evalExpr db [ilv₂] []) →
        ∀ k ∈ ks, evalExpr db [ilv₁] [] k = evalExpr db [ilv₂] [] k := by
      intro ks hks
      induction ks with
      | nil => intro _ hk; cases hk
      | cons k rest ihk =>
        simp only [List.map_cons, List.cons.injEq] at hks
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hks.1
        · exact ihk hks.2 x hx
    exact aux gks hkey gk hgk
  induction es with
  | nil => rfl
  | cons e rest ih =>
    rcases hok e (List.mem_cons_self ..) with ⟨ip, ic, oname, paramE, rfl, hconst, hfind, hgk⟩
    have ih' := ih (fun x hx => hok x (List.mem_cons_of_mem _ hx))
    have h1 := lookupCell_evalItems_of_find db [ilv₁] [] iItems oname (.col 0 ip ic) oname hfind
    have h2 := lookupCell_evalItems_of_find db [ilv₂] [] iItems oname (.col 0 ip ic) oname hfind
    have hcol : evalExpr db [ilv₁] [] (.col 0 ip ic) = evalExpr db [ilv₂] [] (.col 0 ip ic) :=
      hmem_eq (.col 0 ip ic) hgk
    simp only [evalPulledOnRow, holdsAll, evalExpr, evalValues, lookupCol,
      List.getElem?_cons_zero, replicate_append_getElem?_self] at ih' ⊢
    rw [h1, h2, hcol, ih']
    rw [evalExpr_isConstExpr db
      [List.replicate pos nullRow ++ [lookupCell (evalItems db [ilv₁] [] iItems)]]
      [List.replicate pos nullRow ++ [lookupCell (evalItems db [ilv₂] [] iItems)]]
      [] [] paramE hconst]

/-- One step of the inner filter-partition fold inside `pullBatchAnyFromDerived`. -/
private def pullInnerStep (pos : Nat) (iItems : List (Sql.Expr × String))
    (iGrp : Option (List Sql.Expr)) (acc : List Sql.Expr × List Sql.Expr)
    (cond : Sql.Expr) : List Sql.Expr × List Sql.Expr :=
  let (pAcc, kAcc) := acc
  match cond with
  | .fn "__pg_quant" [.col 0 ip ic, paramE, .lit (.string "= ANY")] =>
    let outName? := (iItems.find? fun (ie, oname) =>
      exprBeq ie (.col 0 ip ic) &&
      match iItems.find? (fun p => p.2 == oname) with
      | some (ie', _) => exprBeq ie' (.col 0 ip ic)
      | none => false).map Prod.snd
    let grpOk := match iGrp with
      | none => true
      | some gks => gks.any fun gk => exprBeq gk (.col 0 ip ic)
    match outName? with
    | some oname =>
      if grpOk && isConstExpr paramE then
        (pAcc ++ [.fn "__pg_quant" [.col 0 pos oname, paramE, .lit (.string "= ANY")]], kAcc)
      else (pAcc, kAcc ++ [cond])
    | none => (pAcc, kAcc ++ [cond])
  | _ => (pAcc, kAcc ++ [cond])

private theorem pullInnerStep_foldl_spec {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pos : Nat) (iItems : List (Sql.Expr × String))
    (iGrp : Option (List Sql.Expr)) (conds : List Sql.Expr) :
    ∀ (pAcc kAcc : List Sql.Expr),
      (∀ e ∈ pAcc, PulledOk pos iItems iGrp e) →
      let (pOut, kOut) := conds.foldl (pullInnerStep pos iItems iGrp) (pAcc, kAcc)
      (∀ e ∈ pOut, PulledOk pos iItems iGrp e) ∧
      ∀ ilv : Level α,
        (holdsAll db [ilv] kAcc &&
         evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems)) pAcc &&
         holdsAll db [ilv] conds) =
        (holdsAll db [ilv] kOut &&
         evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems)) pOut) := by
  induction conds with
  | nil =>
    intro pAcc kAcc hpAcc
    refine ⟨hpAcc, fun ilv => ?_⟩
    simp [holdsAll]
  | cons cond rest ih =>
    intro pAcc kAcc hpAcc
    simp only [List.foldl_cons]
    have hstep :
        let (p1, k1) := pullInnerStep pos iItems iGrp (pAcc, kAcc) cond
        (∀ e ∈ p1, PulledOk pos iItems iGrp e) ∧
        ∀ ilv : Level α,
          (holdsAll db [ilv] kAcc &&
           evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems)) pAcc &&
           isTrue (evalExpr db [ilv] [] cond)) =
          (holdsAll db [ilv] k1 &&
           evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems)) p1) := by
      dsimp only [pullInnerStep]
      split
      · rename_i ip ic paramE
        split
        · rename_i oname honame
          cases hfindOpt : iItems.find? (fun (ie, oname) =>
            exprBeq ie (.col 0 ip ic) &&
            match iItems.find? (fun p => p.2 == oname) with
            | some (ie', _) => exprBeq ie' (.col 0 ip ic)
            | none => false) with
          | none => simp [hfindOpt] at honame
          | some pair =>
            rcases pair with ⟨ie, oname'⟩
            rw [hfindOpt] at honame
            cases honame
            have hpred := List.find?_some hfindOpt
            simp only [Bool.and_eq_true] at hpred
            cases hokCond : ((match (generalizing := false) iGrp with
              | none => true
              | some gks => gks.any fun gk => exprBeq gk (.col 0 ip ic)) && isConstExpr paramE) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hpAcc, fun ilv => ?_⟩
              simp only [holdsAll_append, holdsAll_single]
              cases holdsAll db [ilv] kAcc <;>
                cases evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems)) pAcc <;>
                cases isTrue (evalExpr db [ilv] [] _) <;> rfl
            | true =>
              simp only [↓reduceIte]
              simp only [Bool.and_eq_true] at hokCond
              rcases hokCond with ⟨hgrpOk, hconst⟩
              have hfindFirst : iItems.find? (fun p => p.2 == oname') = some (.col 0 ip ic, oname') := by
                cases hf : iItems.find? (fun p => p.2 == oname') with
                | none => simp [hf] at hpred
                | some p =>
                  rcases p with ⟨ie', nm'⟩
                  simp only [hf] at hpred
                  have hie' : ie' = .col 0 ip ic := exprBeq_col_right hpred.2
                  have hnm' : nm' = oname' := beq_iff_eq.mp (by simpa using List.find?_some hf)
                  subst hie'; subst hnm'; rfl
              have hgrpProp : match (generalizing := false) iGrp with
                  | none => True
                  | some gks => (.col 0 ip ic) ∈ gks := by
                cases iGrp with
                | none => trivial
                | some gks =>
                  simp only [List.any_eq_true] at hgrpOk
                  obtain ⟨gk, hgkMem, hgkEq⟩ := hgrpOk
                  have := exprBeq_col_right hgkEq
                  subst this
                  exact hgkMem
              have hnewOk : PulledOk pos iItems iGrp
                  (.fn "__pg_quant" [.col 0 pos oname', paramE, .lit (.string "= ANY")]) :=
                ⟨ip, ic, oname', paramE, rfl, hconst, hfindFirst, hgrpProp⟩
              refine ⟨?_, fun ilv => ?_⟩
              · intro e he
                rcases List.mem_append.mp he with h1 | h2
                · exact hpAcc e h1
                · simp only [List.mem_singleton] at h2; subst h2; exact hnewOk
              · rw [evalPulledOnRow_append]
                have hcell := lookupCell_evalItems_of_find db [ilv] [] iItems oname' (.col 0 ip ic) oname' hfindFirst
                have hevalEq :
                    evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems))
                      [.fn "__pg_quant" [.col 0 pos oname', paramE, .lit (.string "= ANY")]] =
                    isTrue (evalExpr db [ilv] [] (.fn "__pg_quant" [.col 0 ip ic, paramE, .lit (.string "= ANY")])) := by
                  simp only [evalPulledOnRow, holdsAll, Bool.and_true, evalExpr, evalValues,
                    lookupCol, List.getElem?_cons_zero, replicate_append_getElem?_self, hcell]
                  rw [evalExpr_isConstExpr db _ [ilv] [] [] paramE hconst]
                rw [hevalEq]
                cases holdsAll db [ilv] kAcc <;>
                  cases evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems)) pAcc <;>
                  cases isTrue (evalExpr db [ilv] [] _) <;> rfl
        · refine ⟨hpAcc, fun ilv => ?_⟩
          simp only [holdsAll_append, holdsAll_single]
          cases holdsAll db [ilv] kAcc <;>
            cases evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems)) pAcc <;>
            cases isTrue (evalExpr db [ilv] [] _) <;> rfl
      · refine ⟨hpAcc, fun ilv => ?_⟩
        simp only [holdsAll_append, holdsAll_single]
        cases holdsAll db [ilv] kAcc <;>
          cases evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems)) pAcc <;>
          cases isTrue (evalExpr db [ilv] [] cond) <;> rfl
    rcases h1 : pullInnerStep pos iItems iGrp (pAcc, kAcc) cond with ⟨p1, k1⟩
    rw [h1] at hstep
    obtain ⟨hp1, hstepEq⟩ := hstep
    have hrest := ih p1 k1 hp1
    rcases h2 : rest.foldl (pullInnerStep pos iItems iGrp) (p1, k1) with ⟨pOut, kOut⟩
    rw [h2] at hrest
    refine ⟨hrest.1, fun ilv => ?_⟩
    simp only [holdsAll]
    have hs := hstepEq ilv
    have hr := hrest.2 ilv
    rw [← hr, ← hs]
    cases holdsAll db [ilv] kAcc <;>
      cases evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems)) pAcc <;>
      cases isTrue (evalExpr db [ilv] [] cond) <;>
      cases holdsAll db [ilv] rest <;> rfl

/-- One step of the outer `From`-list fold inside `pullBatchAnyFromDerived`. -/
private def pullFromOne (pos : Nat) (f : Sql.From) : Sql.From × List Sql.Expr :=
  match f with
  | .item (.derived (.mk idist iItems iFroms iFilters iGrp [] 0 none)) =>
    let flatIF := iFilters.flatMap splitConjuncts
    let (pulledHere, keptHere) := flatIF.foldl (pullInnerStep pos iItems iGrp) ([], [])
    if pulledHere.isEmpty then (f, [])
    else
      let inner' := Sql.Select.mk idist iItems iFroms keptHere iGrp [] 0 none
      (.item (.derived inner'), pulledHere)
  | _ => (f, [])

private theorem pullFromOne_width (pos : Nat) (f : Sql.From) :
    (pullFromOne pos f).1.width = f.width := by
  unfold pullFromOne
  split
  · dsimp only
    split <;> rfl
  · rfl

private theorem pullFromOne_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (pos : Nat) (f : Sql.From) :
    (∀ e ∈ (pullFromOne pos f).2, IsPulledAt pos e) ∧
    ∀ acc : List (Level α), (∀ lv ∈ acc, lv.length = pos) →
      evalFroms db [] [f] acc =
        (evalFroms db [] [(pullFromOne pos f).1] acc).filter
          (fun lv => holdsAll db [lv] (pullFromOne pos f).2) := by
  unfold pullFromOne
  split
  · rename_i idist iItems iFroms iFilters iGrp
    have hfold := pullInnerStep_foldl_spec db pos iItems iGrp (iFilters.flatMap splitConjuncts) [] []
      (fun _ h => by cases h)
    rcases hres : (iFilters.flatMap splitConjuncts).foldl (pullInnerStep pos iItems iGrp) ([], []) with
      ⟨pulledHere, keptHere⟩
    rw [hres] at hfold
    obtain ⟨hpOk, hfiltEq⟩ := hfold
    have hfilt : ∀ ilv : Level α,
        holdsAll db [ilv] iFilters =
          (holdsAll db [ilv] keptHere &&
           evalPulledOnRow db pos (lookupCell (evalItems db [ilv] [] iItems)) pulledHere) := by
      intro ilv
      have h := hfiltEq ilv
      simp only [holdsAll, evalPulledOnRow, Bool.true_and, holdsAll_flatMap_splitConjuncts] at h
      exact h
    dsimp only
    rw [hres]
    dsimp only
    split
    · refine ⟨(fun _ h => by cases h), fun acc _ => ?_⟩
      simp only [holdsAll]
      exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
    · rename_i hne
      have hIsPulled : ∀ e ∈ pulledHere, IsPulledAt pos e := fun e he => pulledOk_isPulledAt (hpOk e he)
      refine ⟨hIsPulled, fun acc hacc => ?_⟩
      -- Show `evalSelect db [] inner = (evalSelect db [] inner').filter P_out`.
      let P_out : OutRow α → Bool := fun row => evalPulledOnRow db pos (lookupCell row) pulledHere
      let P_in : Level α → Bool := fun ilv => P_out (evalItems db [ilv] [] iItems)
      have hSelect :
          evalSelect db [] (.mk idist iItems iFroms iFilters iGrp [] 0 none) =
          (evalSelect db [] (.mk idist iItems iFroms keptHere iGrp [] 0 none)).filter P_out := by
        unfold evalSelect
        dsimp only
        simp only [orderRows_nil, window, List.drop_zero, List.nil_append]
        have hKept :
            (evalFroms db [] iFroms [[]]).filter (fun lv => holdsAll db [lv] iFilters) =
            ((evalFroms db [] iFroms [[]]).filter (fun lv => holdsAll db [lv] keptHere)).filter P_in := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro lv _
          exact (hfilt lv).trans (Bool.and_comm _ _)
        rw [hKept]
        generalize (evalFroms db [] iFroms [[]]).filter (fun lv => holdsAll db [lv] keptHere) = keptNew
        have hOut :
            ((match iGrp with
              | none => (keptNew.filter P_in).map fun lv => (lv, [lv])
              | some [] => [((keptNew.filter P_in).headD [], keptNew.filter P_in)]
              | some ks => (groupBy (fun lv => evalKeys db [lv] ks) (keptNew.filter P_in)).map
                  fun (g : List (Level α)) => (g.headD [], g)).map
                fun (p : Level α × List (Level α)) => evalItems db [p.1] p.2 iItems) =
            ((match iGrp with
              | none => keptNew.map fun lv => (lv, [lv])
              | some [] => [(keptNew.headD [], keptNew)]
              | some ks => (groupBy (fun lv => evalKeys db [lv] ks) keptNew).map
                  fun (g : List (Level α)) => (g.headD [], g)).map
                fun (p : Level α × List (Level α)) => evalItems db [p.1] p.2 iItems).filter P_out := by
          cases iGrp with
          | none =>
            rw [List.map_map, List.map_map, List.filter_map]
            congr 1
            apply List.filter_congr
            intro lv _
            exact (evalPulledOnRow_evalItems_grp_indep db pos iItems none pulledHere hpOk lv [lv] []).symm
          | some gks =>
            cases gks with
            | nil =>
              exfalso
              cases pulledHere with
              | nil => simp at hne
              | cons e _ =>
                rcases hpOk e (List.mem_cons_self ..) with ⟨_, _, _, _, _, _, _, hmem⟩
                cases hmem
            | cons k ks =>
              have hinv : ∀ x y : Level α,
                  evalKeys db [x] (k :: ks) = evalKeys db [y] (k :: ks) → P_in x = P_in y :=
                evalPulledOnRow_key_inv db pos iItems (k :: ks) pulledHere hpOk
              dsimp only
              rw [groupBy_filter_of_key_inv (fun lv => evalKeys db [lv] (k :: ks)) P_in hinv keptNew]
              rw [List.map_map, List.map_map, List.filter_map]
              congr 1
              apply List.filter_congr
              intro g hg
              have hgn : g ≠ [] := groupBy_nonempty _ _ g hg
              cases g with
              | nil => exact absurd rfl hgn
              | cons hd tl =>
                simp only [Function.comp_def, List.headD_cons]
                exact (evalPulledOnRow_evalItems_grp_indep db pos iItems (some (k :: ks))
                  pulledHere hpOk hd (hd :: tl) []).symm
        cases idist
        · simpa using hOut
        · simp only [↓reduceIte]
          exact (congrArg (uniqueBy id) hOut).trans (uniqueBy_id_filter P_out _)
      -- Lift `hSelect` through `evalFroms db [] [.item (.derived ...)] acc`.
      simp only [evalFroms, evalItem, hSelect, List.map_map]
      rw [List.filter_flatMap]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro lv hlv
      have hlen : lv.length = pos := hacc lv hlv
      rw [List.filter_map]
      congr 1
      apply List.filter_congr
      intro row _
      have hget : (lv ++ [lookupCell row])[pos]? = some (lookupCell row) := by
        rw [List.getElem?_append_right (by omega), hlen]
        simp
      exact (holdsAll_eq_evalPulledOnRow db pos pulledHere hIsPulled (lv ++ [lookupCell row])
        (lookupCell row) hget).symm
  · refine ⟨(fun _ h => by cases h), fun acc _ => ?_⟩
    simp only [holdsAll]
    exact (List.filter_eq_self.mpr fun _ _ => rfl).symm

private def pullFromStep (acc : List Sql.From × List Sql.Expr)
    (entry : Nat × Sql.From) : List Sql.From × List Sql.Expr :=
  let r := pullFromOne entry.1 entry.2
  (r.1 :: acc.1, acc.2 ++ r.2)

private theorem foldl_pullFromStep_eq (xs : List (Nat × Sql.From)) :
    ∀ (accF : List Sql.From) (accP : List Sql.Expr),
      xs.foldl pullFromStep (accF, accP) =
      let res := xs.foldl pullFromStep ([], [])
      (res.1 ++ accF, accP ++ res.2) := by
  induction xs with
  | nil => intro accF accP; simp
  | cons hd tl ih =>
    intro accF accP
    rcases hd with ⟨pos, f⟩
    simp only [List.foldl_cons, pullFromStep, List.nil_append]
    rw [ih ((pullFromOne pos f).1 :: accF) (accP ++ (pullFromOne pos f).2),
      ih [(pullFromOne pos f).1] (pullFromOne pos f).2]
    simp [List.append_assoc]

private theorem pullFroms_evalFroms_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (fs : List Sql.From) :
    ∀ (startPos : Nat) (acc : List (Level α)),
      (∀ lv ∈ acc, lv.length = startPos) →
      let (newFromsRev, pulled) := (indexFroms fs startPos).foldl pullFromStep ([], [])
      evalFroms db [] fs acc =
        (evalFroms db [] newFromsRev.reverse acc).filter (fun lv => holdsAll db [lv] pulled) := by
  induction fs with
  | nil =>
    intro startPos acc _
    simp only [indexFroms, List.foldl_nil, List.reverse_nil, evalFroms, holdsAll]
    exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  | cons f rest ih =>
    intro startPos acc hacc
    simp only [indexFroms, List.foldl_cons, pullFromStep, List.nil_append]
    rw [foldl_pullFromStep_eq (indexFroms rest (startPos + f.width))
      [(pullFromOne startPos f).1] (pullFromOne startPos f).2]
    dsimp only
    rcases h1 : pullFromOne startPos f with ⟨f', p₁⟩
    rcases h2 : (indexFroms rest (startPos + f.width)).foldl pullFromStep ([], []) with ⟨restRev, p₂⟩
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    have hfSound := pullFromOne_sound db startPos f
    rw [h1] at hfSound
    obtain ⟨hp₁, hfEq⟩ := hfSound
    have hfWidth : f'.width = f.width := by
      have := pullFromOne_width startPos f
      rw [h1] at this
      exact this
    have hstep : evalFroms db [] (f :: rest) acc = evalFroms db [] rest (evalFroms db [] [f] acc) := by
      simpa using evalFroms_append db [] [f] rest acc
    have hstep' : evalFroms db [] (f' :: restRev.reverse) acc =
        evalFroms db [] restRev.reverse (evalFroms db [] [f'] acc) := by
      simpa using evalFroms_append db [] [f'] restRev.reverse acc
    rw [hstep, hfEq acc hacc]
    have hacc' : ∀ lv ∈ evalFroms db [] [f'] acc, lv.length = startPos + f.width := by
      intro lv hlv
      have := evalFroms_width_eq db [] [f'] startPos acc hacc lv hlv
      simp [width, hfWidth] at this
      exact this
    rw [evalFroms_filter_prefix db [] rest (evalFroms db [] [f'] acc)
      (fun lv => holdsAll db [lv] p₁) (by
        intro lv hlv ext
        have hlen := hacc' lv hlv
        cases f with
        | item _ =>
          have hlt : startPos < lv.length := by simp [From.width] at hlen; omega
          exact holdsAll_isPulledAt_congr db startPos p₁ hp₁ (lv ++ ext) lv
            (List.getElem?_append_left hlt)
        | leftJoin _ _ =>
          unfold pullFromOne at h1
          simp only [Prod.mk.injEq] at h1
          rw [← h1.2]
          simp [holdsAll])]
    have ihRest := ih (startPos + f.width) (evalFroms db [] [f'] acc) hacc'
    rw [h2] at ihRest
    rw [ihRest, hstep', List.filter_filter]
    apply List.filter_congr
    intro lv _
    rw [holdsAll_append, Bool.and_comm]

private theorem pullBatchAnyFromDerived_foldl_eq (xs : List (Nat × Sql.From)) :
    ∀ (acc : List Sql.From × List Sql.Expr),
      xs.foldl (fun (accF, accP) (pos, f) =>
        match f with
        | .item (.derived (.mk idist iItems iFroms iFilters iGrp [] 0 none)) =>
          let flatIF := iFilters.flatMap splitConjuncts
          let (pulledHere, keptHere) := flatIF.foldl (pullInnerStep pos iItems iGrp) ([], [])
          if pulledHere.isEmpty then (f :: accF, accP)
          else
            let inner' := Sql.Select.mk idist iItems iFroms keptHere iGrp [] 0 none
            (.item (.derived inner') :: accF, accP ++ pulledHere)
        | _ => (f :: accF, accP)) acc =
      xs.foldl pullFromStep acc := by
  induction xs with
  | nil => intro acc; rfl
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨pos, f⟩
    rcases acc with ⟨accF, accP⟩
    simp only [List.foldl_cons]
    have hstepEq :
        (match f with
          | .item (.derived (.mk idist iItems iFroms iFilters iGrp [] 0 none)) =>
            let flatIF := iFilters.flatMap splitConjuncts
            let (pulledHere, keptHere) := flatIF.foldl (pullInnerStep pos iItems iGrp) ([], [])
            if pulledHere.isEmpty then (f :: accF, accP)
            else
              let inner' := Sql.Select.mk idist iItems iFroms keptHere iGrp [] 0 none
              (.item (.derived inner') :: accF, accP ++ pulledHere)
          | _ => (f :: accF, accP)) =
        pullFromStep (accF, accP) (pos, f) := by
      unfold pullFromStep pullFromOne
      cases f with
      | leftJoin _ _ => simp
      | item it =>
        cases it with
        | derived sub =>
          cases sub with
          | unionAll _ _ _ => simp
          | mk idist iItems iFroms iFilters iGrp iOrd iOff iLim =>
            cases iOrd with
            | cons _ _ => simp
            | nil =>
              cases iOff with
              | succ _ => simp
              | zero =>
                cases iLim with
                | some _ => simp
                | none =>
                  dsimp only
                  split <;> simp
        | _ => simp
    rw [hstepEq]
    exact ih _

private theorem pullBatchAnyFromDerived_mk_eq
    (distinct : Bool) (items : List (Sql.Expr × String)) (froms : List Sql.From)
    (filter : List Sql.Expr) (grp : Option (List Sql.Expr))
    (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder)) (off : Nat) (lim : Option Nat) :
    pullBatchAnyFromDerived (.mk distinct items froms filter grp ord off lim) =
    let (newFromsRev, pulledRev) := (indexFroms froms 0).foldl pullFromStep ([], [])
    if pulledRev.isEmpty then .mk distinct items froms filter grp ord off lim
    else .mk distinct items newFromsRev.reverse (filter ++ pulledRev) grp ord off lim := by
  unfold pullBatchAnyFromDerived
  dsimp only
  have hfoldEq := pullBatchAnyFromDerived_foldl_eq (indexFroms froms 0) ([], [])
  have hpair :
      (indexFroms froms 0).foldl (fun (accF, accP) (pos, f) =>
        match f with
        | .item (.derived (.mk idist iItems iFroms iFilters iGrp [] 0 none)) =>
          let flatIF := iFilters.flatMap splitConjuncts
          let (pulledHere, keptHere) := flatIF.foldl (pullInnerStep pos iItems iGrp) ([], [])
          if pulledHere.isEmpty then (f :: accF, accP)
          else
            let inner' := Sql.Select.mk idist iItems iFroms keptHere iGrp [] 0 none
            (.item (.derived inner') :: accF, accP ++ pulledHere)
        | _ => (f :: accF, accP)) ([], []) =
      (indexFroms froms 0).foldl pullFromStep ([], []) := hfoldEq
  change (let (newFromsRev, pulledRev) :=
        (indexFroms froms 0).foldl (fun (accF, accP) (pos, f) =>
          match f with
          | .item (.derived (.mk idist iItems iFroms iFilters iGrp [] 0 none)) =>
            let flatIF := iFilters.flatMap splitConjuncts
            let (pulledHere, keptHere) := flatIF.foldl (pullInnerStep pos iItems iGrp) ([], [])
            if pulledHere.isEmpty then (f :: accF, accP)
            else
              let inner' := Sql.Select.mk idist iItems iFroms keptHere iGrp [] 0 none
              (.item (.derived inner') :: accF, accP ++ pulledHere)
          | _ => (f :: accF, accP)) ([], [])
      if pulledRev.isEmpty then Sql.Select.mk distinct items froms filter grp ord off lim
      else Sql.Select.mk distinct items newFromsRev.reverse (filter ++ pulledRev) grp ord off lim) = _
  rw [hpair]

private theorem evalSelect_mk_congr_kept {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (S : Stack α)
    (d : Bool) (items : List (Sql.Expr × String))
    (froms₁ froms₂ : List Sql.From) (f₁ f₂ : List Sql.Expr)
    (grp : Option (List Sql.Expr)) (ord : List (Nat × GraphIR.SortDir × GraphIR.NullsOrder))
    (off : Nat) (lim : Option Nat)
    (hkept : (evalFroms db S froms₁ [[]]).filter (fun lv => holdsAll db (S ++ [lv]) f₁) =
             (evalFroms db S froms₂ [[]]).filter (fun lv => holdsAll db (S ++ [lv]) f₂)) :
    evalSelect db S (.mk d items froms₁ f₁ grp ord off lim) =
    evalSelect db S (.mk d items froms₂ f₂ grp ord off lim) := by
  unfold evalSelect
  dsimp only
  rw [hkept]

/-- Soundness of `pullBatchAnyFromDerived` (`subq.any-all`): pulling `col = ANY($param)`
predicates out of plain, `DISTINCT`, or key-grouped derived subqueries into the enclosing
`WHERE` preserves exact batch SQL semantics on every database. -/
theorem pullBatchAnyFromDerived_sound {α : Type} [Scalar α] [DecidableEq α]
    (db : Tables α) (q : Sql.Select) :
    evalQuery db (pullBatchAnyFromDerived q) = evalQuery db q := by
  cases q with
  | unionAll names a b => rfl
  | mk distinct items froms filter grp ord off lim =>
    rw [pullBatchAnyFromDerived_mk_eq]
    have hfroms := pullFroms_evalFroms_sound db froms 0 [[]] (by simp)
    rcases hfold : (indexFroms froms 0).foldl pullFromStep ([], []) with ⟨newFromsRev, pulledRev⟩
    rw [hfold] at hfroms
    dsimp only
    split
    · rfl
    · apply evalSelect_mk_congr_kept
      rw [hfroms, List.filter_filter]
      apply List.filter_congr
      intro lv _
      simp only [List.nil_append, holdsAll_append, Bool.and_comm]

/-- `pullBatchAnyFromDerived` preserves the query's output column names. -/
theorem pullBatchAnyFromDerived_outputNames (q : Sql.Select) :
    (pullBatchAnyFromDerived q).outputNames = q.outputNames := by
  cases q with
  | unionAll names a b => rfl
  | mk distinct items froms filter grp ord off lim =>
    unfold pullBatchAnyFromDerived
    dsimp only
    split <;> rfl

end CypherLean.Materialize
