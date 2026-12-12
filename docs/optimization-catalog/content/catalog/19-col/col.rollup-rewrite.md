---
id: "col.rollup-rewrite"
title: "Transparent rollup and pre-aggregated projection routing"
---

Analytical and time-series columnar stores frequently maintain ingestion-time rollups or table-attached pre-aggregated projections that group raw events by coarse dimensions (such as hourly timestamps, region, and status) and store partial aggregate states (`SUM`, `COUNT`, `MIN`, `MAX`, HyperLogLog sketches). When an aggregate query arrives against the base table, the optimizer checks whether a rollup or projection covers all referenced dimensions, filters, and aggregate functions, and transparently rewrites the scan to read the much smaller pre-aggregated representation.

This collapses millions of raw rows into thousands of rollup rows before any query-time I/O occurs, eliminating both column decoding and the bulk of grouping work. Because the rewrite happens inside the optimizer, applications query a single logical table while automatically benefiting from multi-granularity summaries.

#### Example

```sql
-- base table: metrics (ts, host, region, bytes_sent)
-- rollup projection: metrics_hourly (hour=date_trunc('hour', ts), region, sum_bytes=SUM(bytes_sent))

-- before (logical query)
SELECT date_trunc('day', ts) AS day, region, SUM(bytes_sent)
FROM metrics
WHERE ts >= TIMESTAMP '2026-11-01 00:00:00'
GROUP BY 1, 2;

-- after (routed to hourly rollup)
SELECT date_trunc('day', hour) AS day, region, SUM(sum_bytes)
FROM metrics_hourly
WHERE hour >= TIMESTAMP '2026-11-01 00:00:00'
GROUP BY 1, 2;
```

#### When it is valid

- Every grouping key and filter column in the query must be derivable from the rollup's grouping columns (for example, `day` from `hour`, and filter boundaries aligned to the rollup's time bucket).
- Every aggregate function must be decomposable (`SUM` from `SUM`, `COUNT` from `SUM(count)`, `AVG` from `SUM`/`COUNT`, `MIN`/`MAX`, or mergeable sketches) and must match the rollup's null and distinct semantics.
- The rollup must be transactionally consistent with the base table, or the engine must union the rollup for finalized segments with a raw-table scan for unmerged/in-flight rows.

#### Pitfalls

- A filter not aligned to the rollup's bucket boundary (such as `ts >= '2026-11-01 00:15:00'` against an hourly rollup) cannot be answered from the rollup alone without falling back to the base table for the boundary bucket.
- `COUNT(DISTINCT x)` cannot be re-aggregated from a per-bucket exact count; it requires either `x` to remain in the rollup's grouping keys or a mergeable sketch state.
