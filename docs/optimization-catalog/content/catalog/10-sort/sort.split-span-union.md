---
id: "sort.split-span-union"
title: "Multi-span index split to UNION ALL for suffix ordering"
---

When an index is defined on `(a, b)` and a query filters `a IN (1, 2, 3)` while requesting `ORDER BY b LIMIT k` (or `GROUP BY b`), a single multi-span index scan yields rows ordered by `(a, b)` rather than `b`, forcing a full sort over all matching spans. Splitting the multi-span scan into a `UNION ALL` of per-value single-span scans (`a = 1`, `a = 2`, `a = 3`) makes each branch naturally ordered by the suffix column `b`. Each branch can then push down its own `LIMIT k` (or streaming `GROUP BY b`) and feed a small k-way merge or top-k, avoiding reading and sorting rows beyond the first `k` per span.

#### Example

```sql
-- Index on orders(region, created_at DESC)
-- before: single multi-span scan produces (region, created_at) order -> full Sort
SELECT id, region, created_at
FROM orders
WHERE region IN ('US', 'EU', 'APAC')
ORDER BY created_at DESC
LIMIT 10;

-- after: per-span index scans each exploit suffix order with local LIMIT 10
SELECT id, region, created_at FROM (
  (SELECT id, region, created_at FROM orders WHERE region = 'US'   ORDER BY created_at DESC LIMIT 10)
  UNION ALL
  (SELECT id, region, created_at FROM orders WHERE region = 'EU'   ORDER BY created_at DESC LIMIT 10)
  UNION ALL
  (SELECT id, region, created_at FROM orders WHERE region = 'APAC' ORDER BY created_at DESC LIMIT 10)
) t
ORDER BY created_at DESC
LIMIT 10;
```

#### When it is valid

- The index prefix columns are constrained to a finite, disjoint set of constant equality spans (e.g., `IN (...)` or `OR` of point predicates with duplicate values deduplicated).
- The number of spans is small enough that the overhead of `N` separate index lookups and merging `N` streams is cheaper than scanning and sorting all matching rows.
- For `LIMIT` pushdown, `OFFSET` (if present) must be accounted for by pushing `LIMIT + OFFSET` into each branch and applying the final `LIMIT/OFFSET` above the `UNION ALL`.
