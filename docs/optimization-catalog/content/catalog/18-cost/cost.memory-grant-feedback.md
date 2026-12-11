---
id: "cost.memory-grant-feedback"
title: "Memory Grant Feedback (Percentile & Persisted)"
---

Dynamically adjusts the workspace memory granted to memory-consuming operators (such as sorts, hash joins, and hash aggregates) across repeated executions of a query based on observed peak memory usage and disk spills. Under-allocated grants force expensive spills to temporary disk storage, whereas grossly over-allocated grants hoard memory, throttle concurrency, and cause memory-grant waits for other queries.

Modern implementations smooth adjustments using a percentile over recent executions—preventing oscillation when parameter values vary—and persist the stabilized feedback in a durable plan store so tuned grants survive plan-cache evictions and server restarts.

#### Example

```sql
SELECT cust_id, SUM(amount)
FROM orders
WHERE status = @status
GROUP BY cust_id
ORDER BY SUM(amount) DESC;

-- run 1 (over-estimated cardinality): grant = 2,048 MB, actual peak = 32 MB -> wastes 2 GB
-- run 2 (feedback lowers grant):      grant =    64 MB, actual peak = 32 MB -> no spill, higher concurrency
-- (if a run spills to disk, feedback raises the grant for subsequent executions;
--  percentile smoothing stabilizes fluctuating grants across varying parameter values)
```

#### When it is valid

- Applies to cached plans with spillable memory-consuming operators (sorts, hash joins, hash aggregates) where actual memory demand diverges significantly from the initial compile-time grant.
- Adjustments must be bounded by server and resource-pool memory limits and damped (via percentile smoothing or oscillation detection) when consecutive executions have wildly different input sizes.
- Persisted feedback must be invalidated or re-evaluated when the query plan changes or underlying table statistics shift substantially.
