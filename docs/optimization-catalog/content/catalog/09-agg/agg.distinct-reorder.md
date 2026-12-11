---
id: "agg.distinct-reorder"
title: "Reorder `SELECT DISTINCT` keys to avoid extra sorting"
---

`SELECT DISTINCT a, b, c` deduplicates rows on the set of expressions `{a, b, c}` regardless of the order in which those keys are compared during sort-based deduplication. If the input stream is already ordered (e.g., from an index scan, merge join, or upstream sort) on a permutation such as `(b, a, c)`—or if a downstream `ORDER BY b, a` requires a specific order—sorting on `(a, b, c)` first forces an unnecessary full sort (or two sorts in a row).

Reordering the internal deduplication keys of a sort-based `DISTINCT` to match an existing input ordering (or a required downstream `ORDER BY` prefix) eliminates the sort entirely, or collapses a full sort into a cheaper incremental sort when only a leading prefix matches.

#### Example

```sql
-- schema: orders(id PK, customer_id, status), index ix_status_cust(status, customer_id)
-- before (deduplicating in SELECT-list order forces a sort)
SELECT DISTINCT customer_id, status
FROM orders
ORDER BY status, customer_id;
```

```text
-- before                                       -- after
Sort(status, customer_id)                       Unique(status, customer_id)
  Unique(customer_id, status)                     IndexOnlyScan(orders@ix_status_cust)
    Sort(customer_id, status)
      IndexOnlyScan(orders@ix_status_cust)
```

#### When it is valid

- Always semantically valid for standard `SELECT DISTINCT` (with no `ON (...)` clause), because set deduplication depends only on equality of the full tuple, not the key comparison order.
- The projected output column order (`SELECT customer_id, status`) must remain unchanged; only the physical sort/unique key order changes.
- For `SELECT DISTINCT ON (k1, k2) ... ORDER BY k1, k2, extra`, only the `DISTINCT ON` prefix keys `(k1, k2)` may be reordered *among themselves*—and only if `ORDER BY` does not fix their relative order—because `DISTINCT ON` selects the first row per group according to `ORDER BY`.
- Only beneficial for sort-based (streaming) `DISTINCT`; hash-based `DISTINCT` is already order-independent, though reordering keys can still help if a downstream `ORDER BY` makes a sort-based `DISTINCT` cheaper overall.
