---
id: "stream.skew-salted-agg"
title: "Hot-branch key salting for skewed streaming GROUP BY"
---

On the heavy-hitter branch of a skew-split `GROUP BY`, append a deterministic salt bucket `MOD(ABS(HASH_CODE(id)), B)` and run a two-stage aggregation (`GROUP BY k, salt` → `GROUP BY k`), spreading hot keys across all subtasks while leaving the 3VL-safe cold branch single-stage. Recommended with Flink mini-batch enabled (`table.exec.mini-batch.enabled = true`) so Stage-1 retractions coalesce before Stage 2.

#### Example

```sql
SELECT event_type, SUM(__partial_cnt) AS cnt
FROM (
  SELECT event_type, MOD(ABS(HASH_CODE(CAST(id AS STRING))), 4) AS __salt, COUNT(*) AS __partial_cnt
  FROM events
  WHERE event_type = 'page_view' OR event_type = 'click'
  GROUP BY event_type, MOD(ABS(HASH_CODE(CAST(id AS STRING))), 4)
) __hot_salted
GROUP BY event_type
UNION ALL
SELECT event_type, COUNT(*) AS cnt
FROM events
WHERE (event_type IS NULL) OR (NOT (event_type = 'page_view' OR event_type = 'click'))
GROUP BY event_type;
```
