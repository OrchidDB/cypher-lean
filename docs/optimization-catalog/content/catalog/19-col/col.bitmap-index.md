---
id: "col.bitmap-index"
title: "Compressed bitmap index evaluation"
---

A bitmap index maps each distinct value of a column (typically low- to medium-cardinality) to a compressed bitmap—such as a Roaring bitmap—whose set bits identify the matching row IDs within a segment. To evaluate an equality, `IN`, or boolean combination (`AND`, `OR`, `AND NOT`) across one or more indexed columns, the engine retrieves the relevant bitmaps and combines them using bitwise operations on compressed containers (arrays, bitsets, and run containers) without scanning the base column data at all.

This replaces full column scans and per-row comparisons with fast bitwise intersections and unions. Even better, `COUNT(*)` over bitmap-indexed filters can be answered directly by popping the cardinality of the resulting bitmap without touching any base column pages.

#### Example

```sql
-- events(country STRING [bitmap], device STRING [bitmap], status INT [bitmap], revenue DOUBLE)
SELECT sum(revenue)
FROM events
WHERE country IN ('US', 'CA') AND device = 'mobile' AND status <> 500;
```

```text
-- before: scan country, device, status columns for all rows in segment
Scan(country, device, status) -> Filter(...) -> Read(revenue) -> Sum

-- after: evaluate filter purely via compressed bitmap algebra
B_country = BitmapUnion(bm[country='US'], bm[country='CA'])
B_valid   = BitmapAndNot(BitmapAnd(B_country, bm[device='mobile']), bm[status=500])
  -> LazyFetch(revenue, row_ids=B_valid) -> Sum
```

#### When it is valid

- The segment's bitmap index is synchronized with the segment's immutable row IDs (and intersected with a live-docs / delete bitmap if rows can be deleted).
- `NULL` semantics are respected: for `NOT` or `<>` predicates (`status <> 500`), rows where `status IS NULL` must also be excluded by intersecting with the non-null bitmap (or subtracting both `bm[status=500]` and `bm[status IS NULL]`).
- Comparison semantics (collation, type coercion) match the indexed dictionary values.
- For range predicates on a bitmap index, the engine either unions the bitmaps of all dictionary entries in the range or uses range-encoded / bit-sliced bitmaps.

#### Pitfalls

- High-cardinality columns produce millions of sparse bitmaps, inflating index size and making range queries (`OR` of thousands of bitmaps) slower than a columnar scan.
- Under heavy concurrent updates, mutable bitmap indexes suffer lock contention; they work best on immutable segments or append-only partitions.
