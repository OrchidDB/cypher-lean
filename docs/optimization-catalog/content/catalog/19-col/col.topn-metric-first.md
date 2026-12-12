---
id: "col.topn-metric-first"
title: "Two-pass metric-first Top-N aggregation"
---

When a Top-N aggregation groups by a high-cardinality dimension and computes many wide metrics (sums, histograms, sketches, distinct counts) while ordering by a single ranking metric, maintaining all metric states for every distinct group wastes memory and CPU on groups that will never make the top $K$.

Two-pass metric-first Top-N aggregation splits execution into two passes over the segment or partition. The first pass aggregates only the grouping key and the ranking metric (or uses a lightweight Top-N accumulator) to identify the winning $K$ group keys. The second pass filters rows to those $K$ keys—often via a dictionary-code bitmap or bitset—and computes the remaining metrics only for the surviving groups.

#### Example

```sql
-- events(user_id STRING, revenue DOUBLE, latency DOUBLE, clicks BIGINT)
SELECT user_id, SUM(revenue) AS rev, AVG(latency), SUM(clicks), COUNT(DISTINCT session_id)
FROM events
GROUP BY user_id
ORDER BY rev DESC
LIMIT 10;
```

```text
-- before: allocate all 4 aggregators for every distinct user_id (e.g. 1M groups)
Scan(user_id, revenue, latency, clicks, session_id)
  -> HashAgg(user_id: SUM(revenue), AVG(latency), SUM(clicks), COUNT(DISTINCT session_id))
  -> TopN(10, rev DESC)

-- after: pass 1 finds Top-10 user_ids; pass 2 computes heavy metrics only for those 10
Pass 1: Scan(user_id, revenue) -> Agg(SUM(revenue)) -> TopN(10, rev DESC) => top_keys
Pass 2: Scan(user_id IN top_keys, latency, clicks, session_id)
          -> HashAgg(user_id: AVG(latency), SUM(clicks), COUNT(DISTINCT session_id))
```

#### When it is valid

- The ranking expression depends only on the grouping key and a small subset of metrics (the ranking metric(s)), with no `HAVING` predicate referencing non-ranking metrics that could disqualify a top-$K$ candidate before the second pass.
- In distributed execution, exactness requires either running the two-pass split after global top-$K$ selection (or within a single-segment exact query) or over-fetching candidates with tie-breaking, because a group ranked outside local top-$K$ on one shard can still enter the global top-$K$ when combined across shards.
- Ties at the $K$-th boundary must be handled deterministically (e.g., by including tied keys or applying a deterministic tie-breaker on the grouping key).
