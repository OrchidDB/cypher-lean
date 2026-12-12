---
id: stream.distinct-on-dedup
title: "DISTINCT ON to Flink Stream Deduplication (1 Row per Key)"
category: 17-stream
kind: physical-rewrite
---

## Summary
Recognizes PostgreSQL `SELECT DISTINCT ON (k1, ...) ... ORDER BY k1, ..., ts [DESC|ASC]` (both in derived-subquery form and after window-predicate inlining) and compiles it directly into Flink's **Stream Deduplication** operator (`FlinkPlan.dedup`: `ROW_NUMBER() OVER (PARTITION BY k1, ... ORDER BY ts DESC|ASC) = 1`), maintaining exactly 1 row per partition key in RocksDB state and serving `SELECT ... FROM sink` with zero window evaluation in PostgreSQL.

## Transformation
```sql
-- Before (batch Postgres window sort over full history)
SELECT DISTINCT ON (creator_id) creator_id, id, content, creation_date
FROM post
ORDER BY creator_id, creation_date DESC;

-- After (Flink Stream Deduplication, O(K) state, PK = creator_id)
SELECT creator_id, id, content, creation_date
FROM (
  SELECT *, ROW_NUMBER() OVER (PARTITION BY creator_id ORDER BY creation_date DESC) AS __rn
  FROM post
) WHERE __rn = 1;
```

## Implementation
- `CypherLean/Materialize/Split.lean`: `trySplitDistinctOn`.
