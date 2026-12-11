---
id: "cost.dop-feedback"
title: "Degree of Parallelism (DOP) Feedback"
---

Continuously monitors repeating parallel queries and automatically lowers a query's degree of parallelism (DOP) when high worker counts incur excessive CPU or synchronization wait overhead without improving elapsed time, persisting validated DOP settings across plan evictions and restarts. Static cost thresholds often over-parallelize medium-sized queries, wasting CPU cores and starving concurrent workloads under load.

The feedback loop steps DOP down conservatively, validates that elapsed time does not regress beyond a tolerance threshold, and reverts immediately if performance degrades—stabilizing on the lowest DOP that preserves query latency.

#### Example

```sql
-- repeating analytical query compiled with max DOP = 16
SELECT region, SUM(amount)
FROM orders
WHERE order_date >= @start_date
GROUP BY region;

-- before (static DOP = 16):
--   elapsed = 420 ms, total CPU = 3,800 ms (high exchange/sync wait overhead)
-- after (DOP feedback converges and persists DOP = 4):
--   elapsed = 410 ms, total CPU = 1,450 ms (same latency, ~62% less CPU)
```

#### When it is valid

- Requires sufficient execution history to separate true parallelism inefficiency from transient noise (such as cold caches or competing workload bursts).
- Feedback must be validated on subsequent runs and automatically reverted if elapsed time regresses or data volume grows significantly.
- Explicit query-level DOP hints or workload-governance caps must still be respected as upper bounds.
