---
id: "stream.interval-join-convert"
title: "Regular stream join to watermark-bounded interval join"
---

Rewrites an unbounded regular stream join with a time-range predicate into a watermark-bounded `IntervalJoin` (`l.ts BETWEEN r.ts - INTERVAL ... AND r.ts + INTERVAL ...`), bounding RocksDB state deterministically with zero silent TTL data loss (works without mini-batching). Proved exact (`intervalJoin_eq_regularJoin`); measured **1.58×** faster on live Flink 2.2.1 (`1047 ms → 663 ms`).

#### Example

```sql
SELECT l.id, r.id AS imp_id
FROM clicks AS l
JOIN impressions AS r
  ON l.user_id = r.user_id
 AND l.ts BETWEEN r.ts - INTERVAL '5' MINUTE AND r.ts + INTERVAL '5' MINUTE;
```
