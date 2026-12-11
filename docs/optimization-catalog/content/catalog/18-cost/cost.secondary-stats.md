---
id: "cost.secondary-stats"
title: "Secondary-engine NDV and operator cardinality hooks"
---

Allows a secondary analytical storage engine (such as an in-memory columnar accelerator attached to a primary OLTP engine) to inject its own column number-of-distinct-values (NDV) estimates and per-operator output row-count overrides directly into the primary optimizer's selectivity and costing passes. Primary-engine statistics are often coarse, stale, or unavailable for tables whose analytical representation lives in the secondary engine.

By exposing pluggable NDV and cardinality hooks during join-graph construction and access-path costing, the primary optimizer can plan better join orders, group-by estimates, and offload decisions using the secondary engine's richer metadata—without duplicating the full optimizer inside the secondary engine.

#### Example

```sql
-- query offloaded to secondary analytical engine
SELECT c.segment, COUNT(*)
FROM orders o
JOIN customers c ON c.id = o.cust_id
WHERE o.region = 'EMEA' AND o.channel = 'web'
GROUP BY c.segment;

-- before (primary engine stats only): NDV(segment) guessed, join est = 500,000 rows
-- after (secondary-engine hooks):
--   NumDistinctValues(c.segment) -> 12 (from columnar dictionary)
--   OperatorCardinalityHook(orders filter) -> 42,000 rows -> cheaper join order
```

#### When it is valid

- Hooks are invoked only when a secondary engine is active for the referenced tables and advertises fresh statistics for the queried columns or subplans.
- Returned NDV and row-count overrides must remain consistent with table-level bounds (e.g., `1 <= NDV <= table_rows`, non-negative cardinalities) so downstream selectivity formulas do not degenerate.
- If the secondary engine rejects the plan or statistics are unavailable, the optimizer must cleanly fall back to primary-engine statistics.
