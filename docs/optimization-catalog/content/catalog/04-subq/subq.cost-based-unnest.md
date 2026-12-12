---
id: "subq.cost-based-unnest"
title: "Cost-based dual-form correlated subquery unnesting"
---

Always decorrelating a correlated subquery into a join can backfire when the outer relation is tiny or heavily filtered and the inner relation has a selective index: scanning and grouping the full inner table costs more than a few indexed probes. Cost-based dual-form unnesting plans **both** the written correlated form and the unnested join/semi-join/anti-join form, compares their estimated costs (including `LIMIT` and outer selectivity), and emits whichever plan is cheaper.

#### Example

```sql
-- Query: correlated scalar aggregate
SELECT c.id, (SELECT COUNT(*) FROM orders o WHERE o.cust_id = c.id)
FROM customers c
WHERE c.tier = 'vip';

-- Plan A (kept if 'vip' returns 5 rows and orders(cust_id) is indexed):
--   Correlated index seek per VIP customer
-- Plan B (kept if 'vip' returns 50,000 rows):
--   LEFT JOIN (SELECT cust_id, COUNT(*) FROM orders GROUP BY cust_id)
```

#### When it is valid

- Both forms must have identical SQL semantics, including empty-group behavior (the COUNT bug) and `NULL` handling for `NOT IN` / `ANY` / scalar subqueries.
- Scalar subqueries that can return more than one row must preserve the runtime cardinality-violation error (e.g., via join-first or cardinality check).
- The subquery must be deterministic and free of side effects.
