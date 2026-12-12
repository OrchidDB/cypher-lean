---
id: "col.date-trunc-query-tags"
title: "DATE_TRUNC / ROUND_TO Rewrite to Per-Bucket Range Queries"
---

Time-histogram queries such as `SELECT DATE_TRUNC('1 hour', ts), COUNT(*) FROM logs WHERE ... GROUP BY 1` normally scan the `ts` columnar doc-values for every matching row, compute the bucket timestamp per row, and increment a hash table. When `ts` is indexed in a BKD / range tree, scanning millions of doc-values just to count rows per fixed time bucket is unnecessary work.

Using the shard's or segment's `min(ts)` and `max(ts)` statistics, the optimizer determines the finite set of non-empty time buckets spanning `[min(ts), max(ts)]` (bounded by any query time filter). It then rewrites the grouped `COUNT(*)` into a set of per-bucket range queries (`ts >= b_i AND ts < b_{i+1}`), evaluated directly via BKD tree range counts and bitmap intersections without touching doc-values at all.

#### Example

```sql
-- before: scan ts doc-values for every row, truncate, and hash-aggregate
SELECT DATE_TRUNC('1 hour', ts) AS bucket, COUNT(*)
FROM logs
WHERE level = 'ERROR'
  AND ts >= TIMESTAMP '2026-10-01 00:00:00'
  AND ts <  TIMESTAMP '2026-10-01 04:00:00'
GROUP BY 1;
```

```text
-- after: rewrite to 4 BKD range counts intersected with level='ERROR' bitmap
Bucket 00:00 -> Count(BKD[00:00, 01:00) AND bm[level='ERROR'])
Bucket 01:00 -> Count(BKD[01:00, 02:00) AND bm[level='ERROR'])
Bucket 02:00 -> Count(BKD[02:00, 03:00) AND bm[level='ERROR'])
Bucket 03:00 -> Count(BKD[03:00, 04:00) AND bm[level='ERROR'])
```

#### When it is valid

- The grouping expression is a monotonic bucketing function (`DATE_TRUNC`, `ROUND_TO`, fixed-width histogram) over a single range-indexed (e.g., BKD-indexed) numeric or timestamp column, and the only aggregates are count-based (`COUNT(*)` or `COUNT(non_null_col)`) that can be answered from index match counts.
- The number of buckets covering the intersected `[min, max]` range is small (below a planner threshold); otherwise, issuing thousands of range probes is slower than a single columnar scan.
- Each document/row has at most one value for the bucketed column (or deduplication is applied), and time-zone / daylight-saving / calendar boundaries of `DATE_TRUNC` are mapped accurately to exact half-open intervals `[start, end)`.
- Empty buckets (count = 0) are omitted to match SQL `GROUP BY` semantics, and `NULL` values are handled separately if the query does not filter them out.
