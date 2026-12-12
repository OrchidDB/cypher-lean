---
id: "col.topn-runtime-filter"
title: "Dynamic Top-N runtime filter pushdown"
---

For a Top-$K$ query (`ORDER BY col ASC LIMIT K`), once the Top-N operator has accumulated its first $K$ rows, the current $K$-th value $v_K$ acts as an upper bound: any subsequent row with `col > v_K` (or `>= v_K` when ties do not need to be preserved) can never enter the final result. Without feedback to the scan, the storage layer still reads and decompresses every remaining row group and page only for the Top-N heap to immediately discard them.

Dynamic Top-N runtime filter pushdown shares an atomic threshold reference between the Top-N operator and the underlying columnar scan. As the Top-N heap tightens $v_K$, the scan converts `col <= v_K` (for `ASC`, or `col >= v_K` for `DESC`) into a dynamic range predicate and tests it against segment/row-group min-max zone maps and page indexes—pruning entire blocks that cannot beat the running threshold.

#### Example

```sql
SELECT order_id, total_amount
FROM orders
ORDER BY total_amount DESC
LIMIT 50;
```

```text
-- runtime feedback loop while scanning row groups:
TopN(total_amount DESC, limit=50)
  │  publishes tightening threshold: min_in_heap = 14,820.00
  ▼  (atomic runtime filter)
ColumnScan(orders)
  -- skips any row group whose zone-map max(total_amount) < 14,820.00
```

#### When it is valid

- The `ORDER BY` primary key is a base column (or monotonic expression over a base column) that maps directly to storage zone maps / min-max statistics.
- Any `OFFSET` is included in the heap capacity (`K = LIMIT + OFFSET`).
- `NULLS FIRST` vs `NULLS LAST` ordering is respected: if `NULL`s sort before non-nulls, a non-null threshold must not prune row groups that contain `NULL`s; if `NULL`s sort last, once $K$ non-null rows are in the heap, all-`NULL` row groups can be skipped.
- There is no filter or join between the scan and the Top-N operator that could drop rows after the Top-N threshold was tightened (or the threshold is updated only by rows that have already passed all intervening filters).
