---
id: "col.recent-rows-block"
title: "Materialized recent-rows secondary block on keyed parts"
---

Storage parts sorted by a primary key such as `(stream_id, ts)` or `(tenant, service, ts)` excel at filtered queries on leading key columns, because each stream's rows are contiguous. However, an unfiltered newest-first head-$N$ query (`ORDER BY ts DESC LIMIT 100`) becomes a worst-case scan: the newest timestamps are scattered at the tail of every distinct key run across all blocks in the part.

A materialized recent-rows secondary block solves this at part write/compaction time by copying the part's $R$ newest rows (sorted by `ts DESC`) into a compact, self-contained secondary block alongside the primary key-sorted blocks. When an unfiltered newest-first query requests `LIMIT N` with $N \le R$ (and within the part's timestamp range), the engine reads only that single secondary block instead of opening and merging tails from hundreds of key-sorted blocks.

#### Example

```sql
-- logs stored in parts sorted by (stream_id, ts); each part also has a recent-rows block (top 1000 by ts DESC)
SELECT ts, stream_id, message
FROM logs
ORDER BY ts DESC
LIMIT 100;
```

```text
-- before: newest rows are scattered at the end of every stream_id run across 200 blocks
Scan(all 200 key-sorted blocks) -> KWayMerge(ts DESC) -> Limit(100)

-- after: read the single pre-materialized recent-rows block (R = 1000 >= 100)
ReadSecondaryBlock(recent_rows, limit=100)
```

#### When it is valid

- The part is immutable and the secondary block contains the exact global top-$R$ newest rows of that part (with deterministic tie-breaking if needed), including all columns required by the query (or row pointers to fetch them).
- The query has no selective non-time filter that could eliminate rows from the top $R$ and leave fewer than $N$ surviving rows—unless the engine falls back to scanning the primary blocks whenever the secondary block yields fewer than $N$ matching rows.
- Any `ts <= upper_bound` filter still leaves at least $N$ rows in the secondary block (i.e., `upper_bound` is not older than the oldest timestamp in the secondary block); otherwise, the engine falls back to the primary blocks.
- Across multiple parts, the coordinator merges the top-$N$ streams from each part's recent-rows block (or falls back per part when a part's secondary block is exhausted).
