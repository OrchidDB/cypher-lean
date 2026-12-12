---
id: "col.streaming-preagg"
title: "Adaptive streaming pre-aggregation passthrough"
---

Distributed aggregations typically use a two-phase plan: a local pre-aggregation reduces duplicate keys on each worker before a hash exchange shuffles partial states to the global aggregation. When the grouping key has high cardinality (NDV close to the input row count), local pre-aggregation barely reduces network volume while spending substantial CPU and memory hashing, probing, resizing, and spilling a large hash table.

Adaptive streaming pre-aggregation monitors the local hash table's reduction ratio (distinct output groups divided by input rows processed) at runtime. Once enough rows have been observed and the reduction ratio falls below a threshold, the operator dynamically switches from hash aggregation to streaming passthrough: it flushes its existing partial states and forwards subsequent input batches directly to the shuffle as single-row partial states without inserting them into the hash table.

#### Example

```sql
-- High-cardinality GROUP BY (user_id is nearly unique in the filtered slice)
SELECT user_id, SUM(bytes)
FROM web_logs
WHERE log_date = '2025-05-01'
GROUP BY user_id;
```

```text
-- before: local hash table grows to millions of entries with ~1.0x reduction
GlobalAgg(user_id, SUM) -> Exchange(Hash: user_id) -> LocalAgg(always hash)

-- after: local operator detects low reduction and switches to passthrough
GlobalAgg(user_id, SUM) -> Exchange(Hash: user_id)
  -> AdaptiveLocalAgg:
       if (rows_in > warmup && groups / rows_in > 0.8):
         flush hash table; stream remaining batches directly as partial states
```

#### When it is valid

- A global aggregation phase exists downstream that accepts both pre-aggregated partial states and single-row (passthrough) partial states in the same serialized format.
- Every aggregate function in the operator has an associative, commutative merge operation (e.g., `SUM`, `COUNT`, `MIN`, `MAX`, `AVG` via `(sum, count)`).
- Transitioning to passthrough must neither drop nor duplicate rows: every row processed before the switch is emitted exactly once when the hash table flushes, and every row arriving after the switch is forwarded once.
- Cannot bypass local aggregation if an operator between local and global phases relies on locally distinct keys (such as a local `LIMIT` or `HAVING` evaluated before the exchange).
