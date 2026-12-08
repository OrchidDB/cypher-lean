---
id: "stream.stat-window-topn"
title: "Statistics-driven two-stage salted Window Top-N"
---

Uses `Statistics` (`rows`, `distinct`, `skewRatio`) to decide when `ROW_NUMBER() OVER (PARTITION BY ... ORDER BY score DESC) <= K` should remain single-stage vs. split into **Local Top-K per `(part, salt)` → Global Top-K per `part`**, sizing salt buckets `B` from `skewRatio` and `parallelism`. Proved exact (`topK_twoStage_no_false_drops`: no global Top-K winner can ever be dropped in Stage 1).

#### Example

```sql
SELECT id, score
FROM (
  SELECT *, ROW_NUMBER() OVER (PARTITION BY bucket ORDER BY score DESC) AS __global_rn
  FROM (
    SELECT *, ROW_NUMBER() OVER (PARTITION BY bucket, MOD(ABS(HASH_CODE(CAST(id AS STRING))), 4) ORDER BY score DESC) AS __local_rn
    FROM scores
  ) __stage1 WHERE __local_rn <= 10
) __stage2 WHERE __global_rn <= 10;
```
