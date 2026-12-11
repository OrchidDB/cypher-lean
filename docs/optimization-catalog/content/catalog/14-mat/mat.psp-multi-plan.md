---
id: "mat.psp-multi-plan"
title: "Parameter Sensitive Plan (PSP) Multi-Plan Caching"
---

Automatically detects parameterized equality predicates on columns with heavily skewed data distributions and compiles a dispatcher plan that caches a small set of cardinality-bucketed plan variants (for example, low-, medium-, and high-selectivity buckets) for the same query text. Classic parameter sniffing caches a single plan based on the first execution's parameter value, causing severe regressions when a later execution passes a parameter with orders of magnitude more or fewer matching rows.

At runtime, the dispatcher looks up the incoming parameter's estimated selectivity in the column histogram and routes execution to the matching bucket's compiled plan, avoiding both parameter-sniffing cliffs and per-execution recompilation overhead. The trade-off is modestly higher plan-cache footprint and histogram lookup cost at execution entry.

#### Example

```sql
SELECT order_id, order_date, amount
FROM orders
WHERE cust_id = @cid;

-- before (single sniffed plan):
--   first run @cid = 7 (5 rows) -> caches Index Seek + Key Lookup
--   later run @cid = 1 (2M rows) -> reuses Key Lookup -> millions of random I/Os
-- after (multi-plan dispatcher):
--   low bucket  (< 100 rows)  -> Variant 1: Index Seek + Key Lookup
--   mid bucket  (100..100k)   -> Variant 2: Index Scan / Hash Join
--   high bucket (> 100k rows) -> Variant 3: Full Table/Clustered Scan
```

#### When it is valid

- Applies to parameterized equality predicates on columns whose histograms exhibit significant skew (a wide ratio between minimum and maximum bucket cardinalities).
- Histogram lookups at dispatch time must be cheap and read-only, and cached variants must be invalidated or re-bucketed when underlying statistics are updated.
- Queries with many skewed parameters must bound the number of tracked predicates to prevent combinatorial plan-cache explosion.
