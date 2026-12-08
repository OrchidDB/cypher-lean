---
id: "stream.union-distinct-dedup"
title: "Streaming UNION DISTINCT to keep-first Deduplicate"
---

Rewrites `A UNION B` (distinct) on key-determined append-only streams into `UNION ALL` + retraction-free keep-first `Deduplicate(key)`. Proved exact (`unionDistinct_eq_dedupKeepFirst_perm`); measured **1.50×** faster on live Apache Flink 2.2.1 (`763 ms → 508 ms`).

#### Example

```sql
SELECT id, payload FROM (
  SELECT *, ROW_NUMBER() OVER (PARTITION BY id ORDER BY proc_time ASC) AS __rn
  FROM (SELECT * FROM stream_a UNION ALL SELECT * FROM stream_b)
) WHERE __rn = 1;
```
