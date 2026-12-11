---
id: "agg.semi-cte-reuse"
title: "Aggregate payload reuse across SEMI joins & materialized CTEs"
---

Detects when an outer query computes a grouped aggregate over the same input and grouping keys that a filtering `SEMI` join or materialized CTE has already aggregated, and reuses the precomputed aggregate payload directly instead of scanning and grouping the input a second time. This eliminates an entire redundant aggregation pipeline and often turns a self-join plus re-aggregation into a direct scan of the already-grouped result.

The optimization is especially effective in analytical queries that first filter groups via an `IN` / `EXISTS` subquery or CTE (for example, selecting customers whose total spend exceeds a threshold) and then return those same per-group aggregates in the outer query.

#### Example

```sql
-- before: orders is scanned and aggregated twice by cust_id
WITH high_spenders AS MATERIALIZED (
  SELECT cust_id, SUM(amount) AS total_spend
  FROM orders
  GROUP BY cust_id
  HAVING SUM(amount) > 1000
)
SELECT o.cust_id, SUM(o.amount)
FROM orders o
WHERE o.cust_id IN (SELECT cust_id FROM high_spenders)
GROUP BY o.cust_id;

-- after: outer query reuses precomputed total_spend from high_spenders directly
SELECT cust_id, total_spend FROM high_spenders;
```

#### When it is valid

- The outer query's grouping keys and aggregate expressions must match (or be derivable from) the precomputed aggregate payloads in the `SEMI` join or materialized CTE.
- Both sides must read the same underlying relation with equivalent filters (or the outer side's extra filters must depend only on the grouping keys so group membership and per-group sums are unaffected).
- Duplicate semantics and `NULL` group-key handling must agree between the semi-join predicate and the outer `GROUP BY`.
