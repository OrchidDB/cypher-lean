---
id: "stream.skew-salted-minibatch"
title: "Mini-batch + salted GROUP BY co-optimization"
---

Co-optimizes hot-branch key salting with Flink mini-batch coalescing (`table.exec.mini-batch.enabled = true`, `TWO_PHASE`, tuned latency/size) so Stage-1 retractions coalesce before Stage 2. Proved exact via Z-set mini-batch coalescing (`zBatchCoalesce_preserves_state`, `zBatchCoalesce_retractions_cancel`); cut Stage-2 traffic by 281,250× and sped up live Flink 2.2.1 streaming `GROUP BY` by **1.54×** (`1598 ms → 1036 ms`).

#### Example

```sql
SET 'table.exec.mini-batch.enabled' = 'true';
SET 'table.exec.mini-batch.allow-latency' = '500 ms';
SET 'table.exec.mini-batch.size' = '100000';
SET 'table.optimizer.agg-phase-strategy' = 'TWO_PHASE';

SELECT event_type, SUM(__partial_cnt) AS cnt
FROM (
  SELECT event_type, MOD(ABS(HASH_CODE(CAST(id AS STRING))), 4) AS __salt, COUNT(*) AS __partial_cnt
  FROM events WHERE event_type = 'page_view' OR event_type = 'click'
  GROUP BY event_type, MOD(ABS(HASH_CODE(CAST(id AS STRING))), 4)
) __hot_salted
GROUP BY event_type
UNION ALL
SELECT event_type, COUNT(*) AS cnt FROM events
WHERE (event_type IS NULL) OR (NOT (event_type = 'page_view' OR event_type = 'click'))
GROUP BY event_type;
```
