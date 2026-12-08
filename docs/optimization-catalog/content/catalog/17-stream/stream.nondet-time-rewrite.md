---
id: "stream.nondet-time-rewrite"
title: "Non-deterministic NOW() / CURRENT_DATE time-bucket rewrite"
---

Rewrites rolling `WHERE ts >= NOW() - INTERVAL Δ` OLTP predicates into deterministic per-bucket Flink rollups (`GROUP BY DATE_TRUNC(...)`) paired with a thin Postgres serving filter `WHERE __time_bucket >= NOW() - INTERVAL Δ`. Proved exact (`rollingTimeBucket_sound`).

#### Example

```sql
-- Flink sink (deterministic):
SELECT tenant_id, DATE_TRUNC('HOUR', ts) AS __time_bucket, COUNT(*) AS cnt FROM events GROUP BY tenant_id, DATE_TRUNC('HOUR', ts);
-- Postgres serving query:
SELECT tenant_id, SUM(cnt) FROM sink_hourly WHERE __time_bucket >= NOW() - INTERVAL '7 days' GROUP BY tenant_id;
```
