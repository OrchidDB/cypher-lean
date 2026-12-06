---
id: "mat.plan-cache"
title: "Prepared plan caching (generic vs custom)"
---

Parsing, rewriting and cost-based optimization can cost more than executing a short OLTP query. A plan cache stores the optimized plan for a parameterized statement and reuses it on later executions. The design choice is between a *custom* plan (re-optimized with the actual parameter values, so selectivity is exact but optimization is paid each time) and a *generic* plan (optimized once without values, using average selectivity). Common policies: peek at the first parameter values (parameter sniffing), plan custom a few times and switch to generic if it is not worse on average, or keep several plans keyed by parameter-selectivity buckets (adaptive / parameter-sensitive plans).

#### Example

```sql
PREPARE q(int) AS SELECT * FROM orders WHERE customer_id = $1;
-- customer 42 has 3 orders; customer 1 (a marketplace account) has 40% of all orders
EXECUTE q(42);  -- custom plan: IndexScan(ix_customer, customer_id = 42)
EXECUTE q(1);   -- custom plan: SeqScan(orders) + Filter
-- generic plan: built once for "customer_id = $1" with average selectivity
--   -> IndexScan for both; correct results, poor performance for $1 = 1
```

#### When it is valid

- Correctness only requires that the plan does not depend on parameter values for semantics: no plan-time constant folding of parameters, no static partition pruning by parameter value (keep it as run-time pruning), no predicate eliminated because a parameter made it trivially true.
- The plan must be invalidated on DDL, index creation/drop, privilege changes, or settings that affect semantics (search path, time zone, collation). Statistics changes need re-planning only for performance.
- Plans that depend on session state (temporary tables, role) must be cached per session or keyed on that state.

#### Pitfalls

- Parameter sniffing locks in a plan for a skewed first value; this is the classic "fast in test, slow in production" bug.
- Generic plans hide value-specific options like partition pruning or index choice on `LIKE $1` (prefix unknown at plan time).
- Large `IN` lists with different lengths produce different statement texts and pollute the cache unless normalized to an array parameter.
