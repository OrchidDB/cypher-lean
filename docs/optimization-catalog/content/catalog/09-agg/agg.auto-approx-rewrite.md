---
id: "agg.auto-approx-rewrite"
title: "Threshold-based automatic approximate aggregation rewrite"
---

Exact distinct counts (`COUNT(DISTINCT x)`) and exact percentiles require state proportional to the number of distinct values or rows per group, which can exhaust worker memory and stall analytical queries on high-cardinality columns. Yet blindly replacing them with probabilistic sketches (such as HyperLogLog or t-digest) introduces unnecessary estimation error on small groups where exact computation is cheap.

A threshold-based approximate aggregation rewrite replaces exact `COUNT(DISTINCT)` or `PERCENTILE` calls with hybrid adaptive aggregators. Each group starts in exact mode—storing raw values in a small set or list—and only converts its state into a fixed-size sketch if the group's cardinality exceeds a configured threshold. Small groups remain 100% exact, while huge groups automatically bound memory and merge cost.

#### Example

```sql
-- before: exact distinct count risks OOM on high-cardinality groups
SELECT campaign_id, COUNT(DISTINCT user_id)
FROM ad_impressions
GROUP BY campaign_id;

-- after: hybrid aggregator stays exact up to 100k uniques, sketches above
SELECT campaign_id,
       SMART_DISTINCT_COUNT(user_id, threshold => 100000)
FROM ad_impressions
GROUP BY campaign_id;
```

#### When it is valid

- The user or workload explicitly opts into approximate semantics (e.g. via a query hint, session setting, or SLA policy); an optimizer must never silently degrade an exact SQL query without opt-in.
- The hybrid state supports associative merging across distributed partial-to-final stages: merging two exact states that together exceed the threshold promotes the merged state to a sketch, and merging an exact state into a sketch inserts the exact elements into the sketch.
- Downstream predicates (`HAVING`, `ORDER BY`, `JOIN`) can tolerate bounded relative error on groups that crossed the threshold.
