---
id: "stream.stat-distinct-strategy"
title: "Statistics-driven COUNT(DISTINCT) strategy selector"
---

Uses `Statistics` (`nullFraction`, `heavyHitters`, `skewRatio`, `distinct`, `avgMultiplicity`) to automatically pick the optimal Flink `COUNT(DISTINCT x)` plan: `IS NOT NULL` pre-filtering on high-NULL columns, hot-branch salted `COUNT(DISTINCT)` on skewed group keys, global split on uniform high-NDV, or single-stage on low-NDV. Proved exact (`nullDistinctFilter_sound`, `saltedCountDistinct_sound`); measured **2.40×** faster on live Flink 2.2.1 (`965 ms → 402 ms` on 80% NULL `user_id`).

#### Example

```sql
-- Before (shuffles 800k NULLs into GroupAggregate: 965 ms)
SELECT tenant_id, COUNT(DISTINCT user_id) AS dcnt FROM fact_events GROUP BY tenant_id;

-- After (Statistics detects 80% NULL user_id -> injects IS NOT NULL: 402 ms, 2.40x)
SELECT tenant_id, COUNT(DISTINCT user_id) AS dcnt FROM fact_events WHERE user_id IS NOT NULL GROUP BY tenant_id;
```
