---
id: stream.filtered-agg-pushdown
title: "Filtered & Distinct Aggregate Pushdown into Streaming UpsertAgg"
category: 17-stream
kind: logical-rewrite
---

## Summary
Pushes SQL `FILTER (WHERE P)` conditional aggregates (`COUNT(*) FILTER (WHERE ...)`, `COUNT(x) FILTER (WHERE ...)`, `SUM(x) FILTER (WHERE ...)`, `COUNT(DISTINCT x) FILTER (WHERE ...)`) and `COUNT(DISTINCT x)` into Flink `upsertAgg` via `PartialAgg.filtered`, automatically emitting `SET 'table.optimizer.distinct-agg.split.enabled' = 'true';` whenever a `COUNT(DISTINCT)` is present to avoid hot-key skew.

## Transformation
```sql
-- Before (unmaterialized or full-table copy)
SELECT channel,
       COUNT(*) AS total_bids,
       COUNT(*) FILTER (WHERE price < 10000) AS small_bids,
       COUNT(DISTINCT bidder) AS uniq_bidders
FROM bid GROUP BY channel;

-- After (single Flink upsertAgg sink + distinct-agg skew splitting)
SET 'table.optimizer.distinct-agg.split.enabled' = 'true';
SELECT channel AS __g_0,
       COUNT(*) AS __cnt_1,
       COUNT(*) FILTER (WHERE price < 10000) AS __cntf_2,
       COUNT(DISTINCT bidder) AS __cntd_3
FROM bid GROUP BY channel;
```

## Formal Proof
- `CypherLean/Materialize/FlinkPlanOpt.lean`: `countFilter_eq_sum_indicator` (zero `sorry`).

## Implementation
- `CypherLean/Materialize/FlinkIR.lean`: `PartialAgg.filtered`, `PartialAgg.isCountDistinct`.
- `CypherLean/Materialize/Split.lean`: `decomposeAggItem` (`__pg_count_star_filter`, `__pg_distinct_count`, `__pg_filter_count`, `__pg_filter_sum`, `__pg_distinct___pg_filter_count`, `COALESCE(SUM(x), 0)`).
- `CypherLean/Materialize/RenderFlink.lean` & `FlinkWorkload.lean`.
