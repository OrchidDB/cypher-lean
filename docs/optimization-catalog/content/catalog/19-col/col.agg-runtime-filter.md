---
id: "col.agg-runtime-filter"
title: "Aggregation runtime IN/Top-N filter pushdown"
---

When an aggregation query includes a `LIMIT`—either `GROUP BY k ORDER BY k LIMIT K` or `GROUP BY k LIMIT K`—scanning and shuffling every row from upstream tables or joins wastes work on groups that can never appear in the final output. Aggregation runtime filter pushdown dynamically constructs an `IN` set or a Top-N bound filter inside the aggregation operator as its hash table populates, and pushes that filter down to upstream scans and joins.

For `ORDER BY group_key LIMIT K`, once `K` distinct group keys have been observed, the aggregation maintains a Top-K cutoff bound and pushes `group_key <= cutoff` (for `ASC`) down to scans, enabling zone-map skipping and early row rejection. For an unordered `GROUP BY k LIMIT K`, once `K` groups are admitted into the hash table, the aggregation can push `k IN (admitted_keys)` so upstream scans still deliver rows needed to finish computing aggregates for those `K` groups while pruning all rows belonging to any other key.

#### Example

```sql
SELECT customer_id, SUM(amount)
FROM orders
GROUP BY customer_id
ORDER BY customer_id ASC
LIMIT 100;
```

```text
-- before: scan and aggregate all customers, then sort and take 100
TopN(customer_id ASC, 100)
  -> HashAggregate(GROUP BY customer_id, SUM(amount))
    -> Scan(orders)

-- after: aggregation publishes dynamic Top-N bound to scan
TopN(customer_id ASC, 100)
  -> HashAggregate(GROUP BY customer_id, SUM(amount))  -- updates bound after 100 keys
    -> Scan(orders, RuntimeFilter: customer_id <= current_100th_key)
```

#### When it is valid

- **Top-N bound pushdown** is valid only when `ORDER BY` orders by the grouping key(s), not by an aggregate expression (`ORDER BY SUM(amount) DESC LIMIT 100` cannot prune unseen keys because a late-arriving key could accumulate a larger sum).
- **`IN`-set pushdown** for unordered `GROUP BY k LIMIT K` is valid only when there is no `HAVING` clause that could later eliminate one of the `K` admitted groups (leaving fewer than `K` output rows), and the engine does not require a specific tie-breaking order.
- The runtime filter must respect `NULL` ordering (`NULLS FIRST` / `NULLS LAST`) and group-key equality semantics (e.g., collation).
- If `K` exceeds a configured `IN`-list size limit, the runtime filter is disabled or downgraded to a min/max range filter to avoid high probe overhead.
