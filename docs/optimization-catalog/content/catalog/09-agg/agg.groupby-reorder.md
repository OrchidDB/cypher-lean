---
id: "agg.groupby-reorder"
title: "Reorder `GROUP BY` keys to match `ORDER BY` or input sort order"
---

A `GROUP BY a, b` clause defines groups by the unordered set of grouping keys `{a, b}`: grouping by `(b, a)` produces the exact same groups and aggregate values. When a query specifies `GROUP BY a, b ORDER BY b, a`, or when the input is already sorted on `(b, a)` (from an index scan or merge join), executing a sort-based `GroupAggregate` in the written `(a, b)` order introduces one or two unnecessary sorts.

Reordering the `GROUP BY` keys to align with an existing input ordering (or a required downstream `ORDER BY` prefix) eliminates redundant sorts and allows streaming `GroupAggregate` to run directly on the ordered input—or with a much cheaper incremental sort if only a prefix matches.

#### Example

```sql
-- schema: orders(id PK, customer_id, status, amount), index ix_status_cust(status, customer_id)
SELECT customer_id, status, SUM(amount)
FROM orders
GROUP BY customer_id, status
ORDER BY status, customer_id;
```

```text
-- before                                       -- after
Sort(status, customer_id)                       GroupAggregate(status, customer_id)
  GroupAggregate(customer_id, status)             IndexScan(orders@ix_status_cust)
    Sort(customer_id, status)
      IndexScan(orders@ix_status_cust)
```

#### When it is valid

- Always semantically valid for plain `GROUP BY k1, k2, ...` (no `GROUPING SETS`, `ROLLUP`, or `CUBE`), because grouping depends only on tuple equality.
- For `ROLLUP(a, b)`, the prefix hierarchy matters (`(a, b)`, `(a)`, `()`) and keys **cannot** be freely reordered; for `GROUPING SETS`, each individual grouping set can be reordered internally, and `CUBE(a, b)` is symmetric across all keys.
- All equality and collation semantics of each key must be preserved (matching the `ORDER BY` sort direction and `NULLS FIRST`/`LAST` if aiming to satisfy `ORDER BY` directly).
- Even for hash-based aggregation (where key order does not affect correctness), putting the highest-cardinality or fixed-width keys first in the hash key can slightly improve hash-table comparison speed, though the major win is eliminating sorts for streaming aggregation.
