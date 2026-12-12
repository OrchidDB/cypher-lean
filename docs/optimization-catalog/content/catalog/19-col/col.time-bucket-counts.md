---
id: "col.time-bucket-counts"
title: "Multi-resolution per-block UTC time-bucket counts"
---

Time-series and observability dashboards heavily rely on bucketed event counts (`GROUP BY time_bucket('1h', ts)` or `hour(ts)`). Even when a columnar table has per-block min/max timestamp metadata, answering a bucketed count normally requires reading and decompressing the timestamp column for every block that overlaps the query window.

Multi-resolution time-bucket summaries store pre-aggregated row counts per fixed UTC granularity—typically 1-minute, 1-hour, and 1-day histograms—directly in each compressed block or segment footer. For any block that is fully contained within the query's time range and has no residual row-level predicates, the engine adds the footer's matching resolution counts directly into the aggregation state without reading the timestamp column at all. Blocks that partially straddle a time boundary can still use a finer-grained footer bucket (e.g. summing 1-minute counts inside a partially covered hour) and fall back to scanning row timestamps only for the narrow boundary buckets.

#### Example

```sql
SELECT date_trunc('hour', event_ts) AS hr, COUNT(*)
FROM events
WHERE event_ts >= TIMESTAMP '2026-01-01 00:00:00Z'
  AND event_ts <  TIMESTAMP '2026-01-02 00:00:00Z'
GROUP BY 1;
```

```text
-- before: decompress event_ts for all blocks in range, truncate each row, hash-aggregate

-- after:
--   fully-covered blocks   -> sum 1h UTC bucket counts directly from block footer
--   partial-boundary block -> sum 1m footer buckets inside range; scan rows only at cut edge
```

#### When it is valid

- The query computes `COUNT(*)` (or `COUNT(col)` where `col` is `NOT NULL` across the block) grouped strictly by a UTC-aligned time bucket whose granularity is a multiple of one of the stored footer resolutions.
- No selective non-time predicate remains to filter rows within the block (any filter must be guaranteed true for all rows in the block via metadata or pruning).
- All rows in the block are live (no unmerged deletes or invisible MVCC versions that would cause footer counts to overcount).
- Any timezone conversion is a fixed UTC offset aligned with the stored bucket granularity; DST-observing local timezones with non-hour or shifting offsets cannot blindly aggregate coarse UTC buckets across transitions.
