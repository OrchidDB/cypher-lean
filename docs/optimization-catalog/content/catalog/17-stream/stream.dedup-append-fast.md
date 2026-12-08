---
id: "stream.dedup-append-fast"
title: "Append-only keep-first deduplication (retraction-free)"
---

Rewrites append-only first-occurrence deduplication into Flink's retraction-free `Deduplicate` operator (`ROW_NUMBER() OVER (PARTITION BY k ORDER BY ts ASC) = 1`, 1-row state per key, zero `-U` retractions, works without mini-batching). Proved prefix-stable and minimum-timestamp exact (`dedupKeepFirst_prefix_stable`, `dedupKeepFirst_min_ts`); measured **2.35×** faster on live Flink 2.2.1 (`1417 ms → 603 ms`).

#### Example

```sql
SELECT user_id, event_type
FROM (
  SELECT *, ROW_NUMBER() OVER (PARTITION BY user_id ORDER BY proc_time ASC) AS __rn
  FROM events
)
WHERE __rn = 1;
```
