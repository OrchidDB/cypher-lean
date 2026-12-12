---
id: "col.agg-breadth-first-pruning"
title: "Breadth-First Top-K Bucket Pruning Before Child Aggregations"
---

Nested or hierarchical aggregations (such as grouping by `country`, taking the top $K$ countries by `COUNT(*)`, and then computing expensive sub-aggregations like `PERCENTILE`, `COUNT(DISTINCT)`, or child `GROUP BY city` inside each country) can be evaluated either depth-first or breadth-first. Depth-first evaluation computes every child sub-aggregation for all parent buckets during the first pass, even when 99% of parent buckets will be discarded by the parent's top-$K$ cutoff.

Breadth-first top-$K$ bucket pruning evaluates only the parent grouping (and its ranking metric) first, prunes the parent buckets down to the surviving top $K$, and then replays or filters the matching row IDs to compute the expensive nested child aggregations solely for those $K$ surviving buckets.

#### Example

```sql
-- top 10 countries by event count, plus expensive per-country city breakdown
-- (expressed as a hierarchical/nested aggregation)
SELECT country, city, COUNT(*) AS city_cnt, APPROX_PERCENTILE(latency, 0.99)
FROM events
WHERE country IN (
  SELECT country FROM events GROUP BY country ORDER BY COUNT(*) DESC LIMIT 10
)
GROUP BY country, city;
```

```text
-- before (depth-first): build city hash maps & p99 sketches for all 200 countries
Scan(events) -> GroupBy(country) -> [SubAgg(city, p99) for all 200] -> TopK(10 countries)

-- after (breadth-first): prune to top 10 countries first, then compute sub-aggs only for them
Pass 1: Scan(country) -> GroupBy(country: COUNT(*)) -> TopK(10 countries)
Pass 2: Replay(rows in top 10 countries) -> SubAgg(city, p99)
```

#### When it is valid

- The parent bucket's top-$K$ ordering criterion depends only on the parent bucket key or simple parent-level metrics (such as `COUNT(*)`), *not* on a metric produced by the deferred child sub-aggregations.
- No parent-level `HAVING` or post-filter depends on the deferred child sub-aggregations (otherwise pruning before evaluating children could drop a bucket that should have survived, or keep one that should have been filtered out).
- In distributed multi-shard execution, exact global top-$K$ pruning either runs after merging shard-level parent counts or over-collects candidate buckets per shard (with tie-safe margins) before pruning.
