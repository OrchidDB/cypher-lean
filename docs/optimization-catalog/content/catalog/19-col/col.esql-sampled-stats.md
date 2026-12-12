---
id: "col.esql-sampled-stats"
title: "Approximate Sampled Aggregation with Small-Shard Exact Fallback"
---

For exploratory analytics over very large sharded datasets, reading every row to compute summary statistics (`COUNT`, `SUM`, `AVG`) can be prohibitively expensive when approximate answers are acceptable. Conversely, sampling small shards saves almost no I/O while introducing unnecessary variance and sampling overhead.

When a query explicitly opts into approximate or sampled execution, the engine inspects each shard's (or segment's) document count against a size threshold. Large shards execute a stride- or hash-based sampled scan and scale count/sum estimators by the inverse sampling rate, while small shards automatically fall back to exact execution without sampling overhead.

#### Example

```sql
-- approximate aggregation over a large sharded events table
SELECT region, COUNT(*) AS approx_cnt, AVG(latency) AS approx_avg
FROM events TABLESAMPLE BERNOULLI(10)
GROUP BY region;
```

```text
-- per-shard adaptive execution plan
Shard 1 (rows = 50,000,000 >= threshold):
  SampledScan(rate=0.10) -> Agg(COUNT(*) * 10, AVG(latency))
Shard 2 (rows = 40,000 < threshold):
  ExactScan(rate=1.00)   -> Agg(COUNT(*), AVG(latency))
Coordinator: Merge(Shard 1, Shard 2)
```

#### When it is valid

- **Opt-in approximate semantics**: this rewrite is *not* semantics-preserving for exact SQL queries; it is valid only when the query explicitly requests or permits approximate/sampled execution.
- Only statistically scalable aggregates (`COUNT`, `SUM`, `AVG`, quantiles/percentiles) are eligible; extreme-value or exact-existence aggregates (`MIN`, `MAX`, `COUNT(DISTINCT)` without a sketch, or `HAVING` filters sensitive to small counts) cannot be reliably scaled by a simple inverse sampling factor.
- The sampling mechanism must be unbiased with respect to the grouping and metric columns (e.g., uniform row-ID stride on unsorted data or randomized sampling, avoiding periodic strides that alias with sorted or cyclic data).
- Partial aggregate states from sampled shards (scaled by $1/p$) and exact shards (weight $1$) must combine cleanly in the coordinator merge step (e.g., scaling both `sum` and `count` before computing global `AVG`).
