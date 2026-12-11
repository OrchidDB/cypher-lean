---
id: "agg.grouping-sets-cascade"
title: "Grouping-sets exported-state cascade"
---

Rewrites `ROLLUP`, `CUBE`, and `GROUPING SETS` into a logical cascade of aggregates that roll up exported partial aggregate states from finer grouping sets into coarser ones, rather than re-scanning and re-aggregating the base input once per grouping set. Because each finer grouping set already compresses the raw rows into one state per group, combining those states along a containment hierarchy eliminates redundant base-table passes and dramatically reduces hash-table work.

For non-combinable aggregates (such as `COUNT(DISTINCT ...)` or `MEDIAN`) where partial states cannot be merged, the optimizer falls back to a shared materialized input so the base query is still evaluated only once.

#### Example

```sql
-- before: base table orders scanned and aggregated 4 separate times
SELECT region, category, SUM(amount)
FROM orders
GROUP BY ROLLUP(region, category);

-- after: single scan computes finest grouping set with exported state, then cascades
--   UNION ALL
--     ├── FINALIZE(agg_ab)                                       -- (region, category)
--     ├── FINALIZE(COMBINE(agg_ab) GROUP BY region)              -- (region)
--     └── FINALIZE(COMBINE(agg_a)  GROUP BY ())                  -- ()
--   where agg_ab = EXPORT_STATE(SUM(amount)) FROM orders GROUP BY region, category
```

#### When it is valid

- Every aggregate function in the cascade must be decomposable with associative `combine` and `finalize` operations (e.g., `SUM`, `COUNT`, `MIN`, `MAX`, `AVG` via sum+count state).
- A coarser grouping set can only consume a finer grouping set whose key columns are a superset of its own, and `GROUPING(...)` bitmasks must be preserved for each branch.
- Non-combinable aggregates (e.g., `DISTINCT` aggregates or order-sensitive aggregates) must be excluded from state cascading and evaluated over a shared materialized input instead.
