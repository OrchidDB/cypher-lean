---
id: "phys.memoize-antijoin"
title: "Memoize caching for anti-joins with unique inner sides"
---

In a nested-loop anti-join (`NOT EXISTS` / `ANTI JOIN`), repeated outer join keys normally re-execute the inner index scan on every duplicate outer row. Wrapping the inner side in a **Memoize** (parameterized LRU hash cache) stores the inner lookup result keyed by the outer join parameters so repeated outer keys are answered from memory without hitting the inner table or index. When the inner side is proven unique on the join key (or the anti-join stops after checking existence of at most one matching inner row), each cache entry needs to store at most one row (or a boolean hit/miss marker), keeping cache memory tiny and hit rates high; the trade-off is cache lookup overhead when outer keys are mostly distinct.

#### Example

```sql
-- Many orders share the same cust_id; blocked_customers(cust_id) has a UNIQUE index
SELECT o.order_id, o.cust_id
FROM orders o
WHERE NOT EXISTS (
  SELECT 1 FROM blocked_customers b WHERE b.cust_id = o.cust_id
);

-- before: nested-loop anti-join probes idx_blocked_cust for every row of orders
-- NestedLoopAntiJoin -> [Scan orders, IndexScan blocked_customers(cust_id = o.cust_id)]

-- after: Memoize caches hit/miss per o.cust_id (at most 1 entry per key)
-- NestedLoopAntiJoin -> [Scan orders, Memoize(key: o.cust_id, single_row) -> IndexScan blocked_customers]
```

#### When it is valid

- The inner subplan is parameterized only by equality keys from the outer side and contains no volatile functions.
- Because an anti-join only cares whether **at least one** inner row matches, the cache may operate in single-row / existence-only mode (and unconditionally when the inner side is unique on the join keys), bounding per-key memory.
- Cost-effective when outer join keys have significant repetition (low `NDV` relative to outer row count) and the cache fits within the work-memory budget.
