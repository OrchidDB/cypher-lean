---
id: "subq.coroutine"
title: "Coroutine subquery & compound-branch streaming"
---

When a `FROM`-clause subquery or compound `SELECT` branch (`UNION ALL`, `UNION`, `INTERSECT`, `EXCEPT`) cannot be flattened into the outer query, naive execution materializes its entire result into a temporary table before the parent operator begins reading. Executing the subquery or branch as a stackless coroutine lets the parent pull rows one at a time via yield/resume, eliminating temp-table allocation, write/read I/O, and memory pressure while enabling early termination under `LIMIT`. The trade-off is that a coroutine can only be streamed forward once per invocation, so it cannot replace materialization when the outer query must re-scan or index the subquery result.

#### Example

```sql
-- before: subquery materialized into an ephemeral temp table, then scanned
SELECT s.cust_id, s.total
FROM (
  SELECT cust_id, SUM(amount) AS total
  FROM orders
  GROUP BY cust_id
) s
LIMIT 10;

-- after: subquery runs as a coroutine yielding rows directly to the outer LIMIT
-- CoRoutine(s) -> Aggregate(orders) --yield--> Outer Project -> Limit 10
```

#### When it is valid

- The outer query consumes the subquery or compound branch in a single sequential pass (no nested-loop re-scans, random seeks, or auto-index lookups against it).
- The subquery is not referenced more than once (or each reference can run its own independent coroutine without violating volatility).
- For `UNION` / `INTERSECT` / `EXCEPT` with merge-based execution, both branches already produce rows in the required sort order so they can be co-streamed without buffering.
