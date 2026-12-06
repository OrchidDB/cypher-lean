---
id: "access.index-scan"
title: "Index scan vs. seek vs. full scan"
---

The optimizer chooses, per table reference, between a sequential scan and an index access: a point seek (equality on a unique key), a range scan (bounds on a key prefix), or an ordered index scan used to satisfy `ORDER BY`/merge-join order. The decision is cost-based: an index pays a random I/O (or a heap lookup) per qualifying row, while a sequential scan pays a cheap sequential read for every row. Below some selectivity — often a few percent, lower on spinning disks, higher when the heap is clustered on the index key — the index wins.

The predicate must be *sargable*: expressible as bounds on a prefix of the index key. `col = ?`, `col BETWEEN ? AND ?`, `col IN (...)` (as a list of seeks), and `LIKE 'abc%'` qualify; `f(col) = ?` does not unless there is an expression index on `f(col)`.

#### Example

```sql
-- schema: orders(id PK, customer_id, created_at, total), index ix_cust_date(customer_id, created_at)
SELECT id, total FROM orders
WHERE customer_id = 42 AND created_at >= DATE '2026-01-01';
-- before: SeqScan(orders) + Filter(customer_id = 42 AND created_at >= ...)
-- after:  IndexRangeScan(ix_cust_date, [(42,'2026-01-01'), (42,+inf)]) -> heap fetch
```

#### When it is valid

- Always semantically valid; the result is the same rows. Only order differs, and SQL guarantees no order without `ORDER BY`.
- Bounds may use only the leading key columns with equality, plus at most one range column; later columns become residual filters (see `access.icp`).
- Type and collation must match the index: comparing a `varchar` index with a `numeric` literal, or using a different collation, may force a cast on the column and lose sargability.
- For `LIKE` prefix bounds the index collation must order strings bytewise (or the planner must derive collation-aware bounds).

#### Pitfalls

- Correlation matters: an index range over 5% of rows scattered across every heap page is slower than a scan. Good cost models use the physical-order correlation statistic.
- Parameterized queries: the best choice for `customer_id = $1` depends on the value's frequency (see `mat.plan-cache`).
- Implicit casts (`WHERE phone = 5551234` on a text column) silently disable the index.

#### For a graph→SQL compiler

Node anchors (`MATCH (p:Person {id: $id})`) lower to equality seeks on the node table key, and each expansion lowers to an index seek on the edge table's source (or target) column; make sure both edge columns are indexed or the expansion degenerates into scans.
