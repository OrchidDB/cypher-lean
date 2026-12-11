---
id: "access.auto-transient-index"
title: "Automatic transient covering partial B-tree index"
---

When a nested-loop join (or correlated lookup) probes an inner base table on a join key that has no suitable persistent index, naive execution rescans the entire inner table for every outer row—an `O(N × M)` catastrophe. To avoid this without requiring a separate hash-join operator or DDL, the planner can emit a *transient automatic index*: on the first iteration of the inner loop (guarded by a run-once check), the engine scans the inner table once, filters it by any inner-only `WHERE` predicates (making it a *partial* index), and populates an in-memory/temporary B-tree keyed on the join column(s) plus all other columns needed by the query (making it *covering*).

Subsequent outer rows probe the transient B-tree in `O(log M)` time—often preceded by a small Bloom filter to reject non-matching keys in `O(1)`—and read all required columns directly from the index without touching the base table again. Once the query finishes, the transient index is discarded.

#### Example

```sql
-- schema: orders(id PK, customer_id, status, total) -- NO index on customer_id
--         vip_customers(id PK, name)
SELECT v.name, o.total
FROM vip_customers v
JOIN orders o ON o.customer_id = v.id
WHERE o.status = 'paid';
```

```text
-- before                                       -- after
NestedLoopJoin(o.customer_id = v.id)            NestedLoopJoin(o.customer_id = v.id)
  Scan(vip_customers v)                           Scan(vip_customers v)
  Filter(status = 'paid')                         BloomProbe + Seek(auto_idx, v.id)
    FullScan(orders o)   -- repeated per v row      [Once]: BuildTransientBTree(
                                                      orders WHERE status = 'paid',
                                                      key: (customer_id), cover: (total))
```

#### When it is valid

- Always semantically valid when the transient index captures the exact snapshot of the inner table and applies only deterministic, inner-only predicates during construction.
- The join predicate must contain at least one equality (or range) constraint usable as a B-tree key, with matching type and collation semantics.
- Cost-based trade-off: building the index costs `O(M log M)` plus memory/temp space, so it only beats a repeated scan when the outer side produces enough rows to amortize construction—and if the outer side is empty, the run-once guard ensures the index is never built at all.
- For DML statements that modify the inner table during execution, the transient index must be isolated from concurrent mutations or disabled.
