---
id: "col.metadata-agg"
title: "Segment metadata-only aggregate evaluation"
---

Columnar file formats and storage segments store per-segment and per-block summaries—row count, null count, `min`, `max`, and sometimes distinct-value counts or dictionary sizes—in lightweight footers or catalog manifests. When a query computes `COUNT(*)`, `COUNT(col)`, `MIN(col)`, or `MAX(col)` over whole segments (or over partition-aligned subsets where every row in a block satisfies the filter), the engine reads only the metadata headers and folds those summary values directly, without reading or decompressing any column data pages.

This reduces an O(rows) scan to O(segments) or O(blocks) metadata lookups, turning multi-billion-row summary queries into instant responses. Even when a filter partially matches boundary blocks, the engine can answer interior fully-matching blocks from metadata and scan only the partial boundary blocks.

#### Example

```sql
-- events partitioned by day; row-group footers store row_count, null_count, min(ts), max(ts)
SELECT COUNT(*), COUNT(user_id), MIN(ts), MAX(ts)
FROM events
WHERE event_date = DATE '2026-11-01';
```

```text
-- before
Aggregate(COUNT(*), COUNT(user_id), MIN(ts), MAX(ts))
  └─ ColumnarScan(events, read ts and user_id pages for 2026-11-01)

-- after
MetadataAggregate
  ├─ COUNT(*)       = SUM(rg.row_count)
  ├─ COUNT(user_id) = SUM(rg.row_count - rg.user_id.null_count)
  ├─ MIN(ts)        = MIN(rg.ts.min)
  └─ MAX(ts)        = MAX(rg.ts.max)
```

#### When it is valid

- Every row in each metadata-answered block must be provably visible and satisfy the query's `WHERE` clause (no active row-level delete vectors, uncommitted rows, or unpruned residual predicates).
- Metadata statistics must be exact rather than sampled or truncated; for example, truncated string `min`/`max` bounds are valid for pruning but invalid for returning an exact `MIN(str)` or `MAX(str)`.
- For `COUNT(col)`, null counts must be exact; for `MIN`/`MAX`, floating-point `NaN` and `-0.0` handling and collation must match SQL semantics.
- If zero rows match, `COUNT` returns `0` while `MIN`/`MAX` must return `NULL`.

#### Pitfalls

- Lakehouse or mutable tables with positional or equality delete files cannot use file-level `row_count` or `min`/`max` directly for files touched by deletes, because the deleted row might have held the extreme value.
- Stale or estimated catalog statistics (maintained for cost estimation rather than exact storage headers) must never be used to answer exact aggregate queries.
