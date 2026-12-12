---
id: "col.delete-vector-push"
title: "Delete-vector pushdown into columnar scans"
---

Immutable columnar segments and lakehouse tables represent row-level deletes out-of-band using positional delete bitmaps, live-doc bitsets, or deletion vectors rather than rewriting data files. Instead of decoding all columns of a segment and filtering deleted rows after materialization, the scan pushes the delete bitmap down to the lowest layer: inverted-index iterators, bitmap intersections, and columnar page decoders.

Pushing tombstones into the scan eliminates wasted decompression, decoding, predicate evaluation, and downstream scoring or aggregation on dead rows. When an entire page, granule, or posting-list block has zero live bits in the delete vector, the engine skips reading or decoding that block altogether.

#### Example

```sql
-- orders segment has 1M rows, 40% marked deleted in a positional delete vector
SELECT customer_id, SUM(amount)
FROM orders
WHERE status = 'open'
GROUP BY customer_id;
```

```text
-- before
Aggregate(customer_id, SUM(amount))
  └─ Filter(row_id NOT IN delete_bitmap)
       └─ Scan(orders: decode status, customer_id, amount; filter status='open')

-- after
Aggregate(customer_id, SUM(amount))
  └─ Scan(orders: live_mask = ~delete_bitmap;
          skip all-dead pages; evaluate status='open' on live_mask;
          decode customer_id, amount only for surviving rows)
```

#### When it is valid

- The delete vector must correspond to the exact transaction snapshot or segment generation visible to the query (MVCC visibility must match).
- Positional row IDs in the delete bitmap must align with the physical row numbering of the target segment or data file; equality deletes require key matching and cannot be applied purely by bit-position unless materialized into positional bitmaps first.
- Metadata-only shortcuts (such as block `COUNT(*)` or `MIN`/`MAX` from file headers) must be disabled or adjusted for any block with active deletes.

#### Pitfalls

- Applying an inverted-index posting list without intersecting the live-docs bitset can surface deleted documents in counts, top-K heaps, or aggregations.
- Under heavy delete churn, sparse live rows scattered across many pages still incur I/O unless compaction periodically rewrites segments.
