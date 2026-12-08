---
id: "stream.skew-salted-distinct"
title: "Hot-branch salted COUNT(DISTINCT) on skewed group keys"
---

For `COUNT(DISTINCT x)` over skewed group keys, partition only the heavy-hitter keys by `MOD(ABS(HASH_CODE(x)), B)` (a deterministic function of the distinct argument `x`, so identical values always land in the same bucket), compute partial `COUNT(DISTINCT x)` per `(k, bucket)`, and sum partials per `k` — `UNION ALL` the 3VL-safe single-stage cold branch.

#### Example

```sql
SELECT event_type, SUM(__partial_dcnt) AS dcnt
FROM (
  SELECT event_type, MOD(ABS(HASH_CODE(CAST(user_id AS STRING))), 4) AS __salt,
         COUNT(DISTINCT user_id) AS __partial_dcnt
  FROM events
  WHERE event_type = 'page_view' OR event_type = 'click'
  GROUP BY event_type, MOD(ABS(HASH_CODE(CAST(user_id AS STRING))), 4)
) __hot_distinct
GROUP BY event_type
UNION ALL
SELECT event_type, COUNT(DISTINCT user_id) AS dcnt
FROM events
WHERE (event_type IS NULL) OR (NOT (event_type = 'page_view' OR event_type = 'click'))
GROUP BY event_type;
```
