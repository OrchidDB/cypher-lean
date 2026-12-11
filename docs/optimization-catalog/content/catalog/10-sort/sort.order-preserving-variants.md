---
id: "sort.order-preserving-variants"
title: "Order-preserving operator variant substitution"
---

Parallel execution plans often insert repartition or partition-coalesce operators that round-robin or hash-route batches without preserving input sort order, forcing a full blocking `Sort` downstream even when each input partition was already sorted. Replacing those order-breaking operators with order-preserving variants (such as `SortPreservingMerge` for coalescing sorted partitions or `SortPreservingRepartition` for re-distributing sorted streams) maintains the existing ordering end-to-end and eliminates the downstream `Sort`. In streaming or unbounded-input plans, this substitution is not merely an optimization—it can be required to make the plan executable without blocking forever on a full sort.

#### Example

```sql
-- Query over pre-sorted partitions of events(ts)
SELECT ts, user_id, payload
FROM events
ORDER BY ts
LIMIT 100;

-- before: CoalescePartitions destroys per-partition order, forcing a full Sort
-- Limit(100) -> Sort(ts) -> CoalescePartitions -> Scan events [sorted by ts]

-- after: SortPreservingMerge k-way merges sorted streams directly into Limit
-- Limit(100) -> SortPreservingMerge(ts) -> Scan events [sorted by ts]
```

#### When it is valid

- Every input partition is already guaranteed to be sorted on the required key prefix (with matching direction and null ordering).
- The cost of maintaining order during merge/repartition (e.g., a k-way priority queue) is lower than discarding order and re-sorting downstream, or the input is unbounded so a blocking sort is infeasible.
- Downstream operators do not rely on a specific non-ordered interleaving of batches.
