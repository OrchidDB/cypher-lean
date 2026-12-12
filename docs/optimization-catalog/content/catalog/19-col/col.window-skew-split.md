---
id: "col.window-skew-split"
title: "Window skew split & merge-sort execution"
---

Evaluating a window function `OVER (PARTITION BY k ORDER BY t)` in a distributed engine normally hash-partitions rows by `k` so each partition is sorted and processed on a single worker. When one or a few partition keys are heavily skewed (such as `NULL` or a default tenant ID holding millions of rows), a single worker receives most of the data, causing severe straggler latency, memory pressure, and disk spills.

Window skew mitigation isolates hot partitions from normal ones. One strategy rewrites the plan into a `UNION ALL` of two branches: normal keys follow the standard hash-partitioned window path, while known skewed keys are split into a dedicated branch that avoids starving normal partitions and can apply specialized parallel sorting. Alternatively, annotating composite sort keys enables workers to sort chunks of a skewed partition in parallel and feed a merge-sort execution stage without overloading a single hash-partition sort buffer.

#### Example

```sql
-- Skewed key: tenant_id = 0 accounts for 80% of rows
-- before
SELECT tenant_id, ts, ROW_NUMBER() OVER (PARTITION BY tenant_id ORDER BY ts)
FROM events;

-- after (skew split via UNION ALL)
SELECT tenant_id, ts, ROW_NUMBER() OVER (PARTITION BY tenant_id ORDER BY ts)
FROM events
WHERE tenant_id <> 0 OR tenant_id IS NULL
UNION ALL
SELECT tenant_id, ts, ROW_NUMBER() OVER (PARTITION BY tenant_id ORDER BY ts)
FROM events
WHERE tenant_id = 0;  -- executed via parallel sort + merge-sort window
```

#### When it is valid

- Splitting a window operator across `UNION ALL` branches by `PARTITION BY` key is always semantically valid because window functions evaluate each partition independently with no cross-partition interaction.
- The branch predicates must partition the input disjointly and exhaustively; in particular, `NULL` keys must be placed in exactly one branch (since both `k = v` and `k <> v` evaluate to `UNKNOWN` for `NULL`).
- Parallelizing work *within* a single skewed partition requires either a parallel sort followed by a single ordered merge-sort window pass, or a range-partitioned evaluation restricted to associative prefix/suffix window frames.
