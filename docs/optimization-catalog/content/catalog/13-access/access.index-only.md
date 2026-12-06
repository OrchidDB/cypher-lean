---
id: "access.index-only"
title: "Covering / index-only scan"
---

When every column a query needs from a table — in the SELECT list, predicates, joins, grouping and ordering — is present in an index, the executor can answer from the index alone and never visit the base table (heap or clustered index). This removes one random I/O per qualifying row, which is usually the dominant cost of an index access. Indexes can be made covering with extra key columns or with non-key "included" payload columns.

#### Example

```sql
-- schema: orders(id PK, customer_id, status, total, ...wide columns...)
-- before: index ix_cust(customer_id); every match fetches the heap row for total
SELECT customer_id, SUM(total) FROM orders WHERE customer_id BETWEEN 100 AND 200
GROUP BY customer_id;
-- after: index ix_cust_cov(customer_id) INCLUDE (total)
--   IndexOnlyScan(ix_cust_cov, 100..200) -> StreamAggregate(customer_id)
```

The index also delivers rows ordered by `customer_id`, so the aggregate can stream without a hash table.

#### When it is valid

- All referenced columns of that table reference are stored in the index (key or included columns). Expression indexes cover only the expression, not the underlying columns.
- Visibility: in MVCC systems whose indexes do not carry visibility information, the engine must still confirm row visibility. Index-only access is valid when a per-page "all visible" map says no check is needed; otherwise it falls back to a heap visit for that page. The plan is correct either way, but the benefit depends on how recently the table was vacuumed/compacted.
- Lossy indexes (some GiST/hash/bloom variants) cannot return column values and are never covering.

#### Pitfalls

- Over-wide covering indexes slow writes and bloat; they are a physical-design choice, not free.
- An optimizer may need to know the index is covering *before* choosing join order, because a cheap index-only path changes which side should drive the join.

#### For a graph→SQL compiler

Edge tables are typically accessed as `(src) -> dst` or `(dst) -> src`; composite indexes `(src, dst)` and `(dst, src)` (plus the relationship type, if edges share a table) make every expansion index-only, the relational analogue of an adjacency list.
