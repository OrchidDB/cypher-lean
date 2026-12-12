---
id: stream.interval-join-time-bound
title: "Bounded Event-Time Interval Join from SQL INTERVAL Predicates"
category: 17-stream
kind: physical-rewrite
---

## Summary
Recognizes event-time range predicates of the form `r.ts >= l.ts + INTERVAL 'k' UNIT AND r.ts <= l.ts + INTERVAL 'm' UNIT` (and symmetric comparisons) across two `appendStream` inputs and compiles the join into a bounded **Flink Event-Time Interval Join** (`FlinkPlan.intervalJoin`) instead of an unbounded regular stream join or falling back to batch Postgres.

## Transformation
```sql
-- Before (unbounded regular join or unmaterialized)
SELECT p.id, p.name, a.id, a.date_time
FROM person p JOIN auction a ON p.id = a.seller
WHERE a.date_time >= p.date_time
  AND a.date_time <= p.date_time + INTERVAL '10' SECOND;

-- After (bounded O(W) append-only Flink Interval Join)
SELECT l.id, l.name, r.id, r.date_time
FROM person AS l
JOIN auction AS r
  ON l.id = r.seller
 AND r.date_time BETWEEN l.date_time + INTERVAL '0' SECOND
                     AND l.date_time + INTERVAL '10' SECOND;
```

## Soundness & State Impact
- Preserves `appendOnly` changelog mode and `ROWTIME` attribute.
- Bounds RocksDB state to `O(W)` (watermark-driven automatic state expiration on both sides), preventing unbounded state growth on append-only event streams (e.g., Nexmark Q8).

## Implementation
- `CypherLean/Sql/PgParser.lean`: SQL-standard `INTERVAL 'n' UNIT` parsing.
- `CypherLean/Materialize/Split.lean`: `parseIntervalMs`, `asIntervalOffsetMs`, `matchIntervalBound`.
- `FlinkWorkload.lean`: `renderPgBackfillSelect` `.intervalJoin` case.
