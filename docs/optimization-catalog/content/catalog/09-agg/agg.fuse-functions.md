---
id: "agg.fuse-functions"
title: "Aggregate function family fusion"
---

Queries often compute multiple closely related aggregates over the exact same argument—such as `SUM(x)`, `COUNT(x)`, and `AVG(x)`, or `QUANTILE(0.5)(x)`, `QUANTILE(0.95)(x)`, and `QUANTILE(0.99)(x)`. Evaluated independently, each aggregate call maintains its own hash-table state, updates it on every input row, and merges it across threads or partitions, multiplying both CPU work and aggregation memory.

Aggregate function family fusion merges compatible calls over the same expression (and same `FILTER` / `DISTINCT` modifier) into a single combined aggregate function—for example, fusing `SUM(x)` + `COUNT(x)` + `AVG(x)` into one `sumCount(x)` state, or fusing multiple `quantile(p)(x)` calls into one `quantiles(p1, p2, ...)(x)` sketch—and then extracts each original result via cheap post-aggregation arithmetic or tuple indexing.

#### Example

```sql
-- before: 3 separate aggregate states updated per row
SELECT
  region,
  SUM(amount) AS total,
  COUNT(amount) AS cnt,
  AVG(amount) AS avg_amt
FROM orders
GROUP BY region;

-- after: 1 fused state per group, projected post-aggregation
SELECT
  region,
  sc.1 AS total,
  sc.2 AS cnt,
  sc.1 / sc.2 AS avg_amt
FROM (
  SELECT region, sumCount(amount) AS sc
  FROM orders
  GROUP BY region
) t;
```

#### When it is valid

- The fused aggregate calls must share the exact same input argument expression, the same `FILTER (WHERE ...)` predicate (if any), and the same `DISTINCT` modifier.
- The combined state must preserve exact edge-case semantics: empty-group results (`SUM`/`AVG` returning `NULL` vs `COUNT` returning `0`), `NULL`-skipping behavior, and numeric precision/overflow rules (e.g., `AVG` dividing by `0` must yield `NULL`, not an error).
- For `COUNT(*)` vs `COUNT(x)`, fusion with `SUM(x)`/`AVG(x)` is only valid when `x` is provably non-null; otherwise `COUNT(*)` counts `NULL` rows while `COUNT(x)` skips them.
- Works best when the aggregate state is heavy (sketches, quantiles, histograms, `stddev`/`var`) or when `GROUP BY` cardinality is high so halving per-group state size prevents spilling to disk.
