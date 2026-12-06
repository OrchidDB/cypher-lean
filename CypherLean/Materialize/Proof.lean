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

end CypherLean.Materialize
