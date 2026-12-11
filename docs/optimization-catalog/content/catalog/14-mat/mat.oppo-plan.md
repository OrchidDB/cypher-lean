---
id: "mat.oppo-plan"
title: "Optional Parameter Plan Optimization (OPPO)"
---

Detects catch-all ("kitchen-sink") optional parameter predicates—such as `@p IS NULL OR col = @p`, `ISNULL(@p, col) = col`, or `COALESCE(@p, col) = col`—and compiles a dispatcher plan that routes execution to specialized plan variants depending on whether each optional parameter is `NULL` or non-`NULL` at runtime. Under single-plan caching, an optional predicate forces a full scan even when the caller supplies a selective value, or forces a poor index plan when the caller passes `NULL`, unless the query pays per-execution recompilation overhead.

By specializing per `NULL`/non-`NULL` parameter signature, the engine gets index seeks when filters are provided and scans when filters are omitted, while keeping plan-cache reuse intact. The trade-off is additional plan-cache memory when queries combine many optional parameters, so engines typically cap the number of tracked predicates or variants.

#### Example

```sql
SELECT order_id, amount
FROM orders
WHERE (@cust_id IS NULL OR cust_id = @cust_id);

-- before (single cached plan):
--   Table/Clustered Index Scan orders  (even when @cust_id = 42 is highly selective)
-- after (dispatcher plan with runtime NULL check):
--   @cust_id IS NOT NULL -> Variant 1: Index Seek (idx_orders_cust_id)
--   @cust_id IS NULL     -> Variant 2: Table/Clustered Index Scan orders
```

#### When it is valid

- The predicate must match a recognized optional-parameter pattern where `NULL` acts as a wildcard disabling the filter and non-`NULL` yields a sargable equality or range predicate.
- Three-valued logic and `NULL` column values must be preserved: `ISNULL(@p, col) = col` evaluates to `UNKNOWN` when `col IS NULL`, whereas `@p IS NULL OR col = @p` evaluates to `TRUE`.
- Parameter values are inspected at execution entry before dispatching to the matching compiled variant.
