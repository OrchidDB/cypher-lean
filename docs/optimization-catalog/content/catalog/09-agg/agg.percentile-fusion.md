---
id: "agg.percentile-fusion"
title: "Approximate percentile sketch fusion"
---

Monitoring, latency, and SLA queries commonly request several quantiles of the same metric in one query: `percentile_approx(latency, 0.50)`, `percentile_approx(latency, 0.95)`, and `percentile_approx(latency, 0.99)`. Because each approximate percentile call builds and merges a quantile sketch (such as a t-digest or Greenwald–Khanna summary) over every input row, computing them separately repeats the entire sketch construction and distributed merge `k` times.

Approximate percentile sketch fusion recognizes multiple `percentile_approx` calls over the same input expression, accuracy parameter, and `FILTER` clause, and fuses them into a single array-valued call—`percentile_approx(latency, ARRAY(0.50, 0.95, 0.99))`—followed by array indexing to recover each requested scalar quantile. Sketch update cost, shuffle payload, and aggregation memory all drop by a factor of `k`.

#### Example

```sql
-- before: builds and shuffles 3 independent quantile sketches per endpoint
SELECT
  endpoint,
  percentile_approx(latency_ms, 0.50, 10000) AS p50,
  percentile_approx(latency_ms, 0.95, 10000) AS p95,
  percentile_approx(latency_ms, 0.99, 10000) AS p99
FROM requests
GROUP BY endpoint;

-- after: builds 1 shared sketch and extracts all 3 quantiles
SELECT
  endpoint,
  qs[0] AS p50,
  qs[1] AS p95,
  qs[2] AS p99
FROM (
  SELECT
    endpoint,
    percentile_approx(latency_ms, ARRAY(0.50, 0.95, 0.99), 10000) AS qs
  FROM requests
  GROUP BY endpoint
) t;
```

#### When it is valid

- All fused calls must share the exact same input expression, accuracy/compression parameter, `FILTER (WHERE ...)` predicate, and `DISTINCT` modifier.
- The requested percentile arguments must be constant (or group-invariant) expressions in `[0.0, 1.0]`.
- Empty-group and all-`NULL` behavior must be preserved (returning `NULL` for each extracted element when the array sketch result is `NULL`).
- If accuracy parameters differ across calls, either keep them separate or only fuse if the engine's sketch allows upgrading all calls to the highest requested accuracy without violating determinism expectations.
