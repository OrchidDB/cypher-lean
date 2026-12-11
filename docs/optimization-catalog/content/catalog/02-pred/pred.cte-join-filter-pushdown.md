---
id: "pred.cte-join-filter-pushdown"
title: "Cross-CTE join-domain & runtime filter pushdown"
---

Collects join-derived domain filters (such as semi-join key ranges or dictionary filters) and runtime hash-join probe filters from all consumers of a materialized CTE and pushes their union into the CTE producer. Without this rewrite, a shared materialized CTE must scan and buffer its entire unfiltered result even when every consumer immediately joins it against a highly selective dimension table.

Pushing dynamic join filters across the CTE boundary shrinks both the producer's scan I/O and the materialized buffer's memory footprint. The main trade-off is that every consumer must participate—if even one consumer reads the CTE without a matching selective join, no filter can be pushed without dropping rows that consumer needs.

#### Example

```sql
-- before: materialized CTE scans all orders, then consumers join selectively
WITH recent_orders AS MATERIALIZED (
  SELECT order_id, cust_id, amount FROM orders WHERE order_date >= '2025-01-01'
)
SELECT r.cust_id, SUM(r.amount)
FROM recent_orders r
JOIN vip_customers v ON v.cust_id = r.cust_id
GROUP BY r.cust_id;

-- after: hash-join build on vip_customers pushes runtime filter (cust_id IN bloom/min-max)
-- directly into the recent_orders producer scan before materialization
```

#### When it is valid

- Every consumer of the materialized CTE must constrain the pushed column(s), or the pushed predicate must be the disjunction of all consumers' join filters.
- The CTE must be non-recursive and free of order- or cardinality-sensitive operations (such as `LIMIT`, window functions, or `LEFT JOIN` null-producing sides) that would change meaning if rows are filtered early.
- Runtime filter wiring must respect pipeline dependency order so the hash-join build side completes before the CTE producer scan starts.
