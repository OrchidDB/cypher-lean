---
id: "phys.partition-independent-exec"
title: "Partition-independent execution (GROUP BY / DISTINCT / WINDOW)"
---

When a table is physically partitioned on key `P` (e.g., `PARTITION BY toYYYYMM(ts)`) and a query's `GROUP BY`, `DISTINCT`, `WINDOW PARTITION BY`, or `LIMIT BY` keys functionally determine `P`, rows belonging to different partitions can never fall into the same group or window frame. **Partition-independent execution** routes each table partition through its own independent aggregation, deduplication, or window pipeline stream without merging hash tables or sort buffers across partitions. This eliminates cross-partition synchronization, keeps per-partition hash/sort state small (fitting in CPU cache and avoiding spills), and allows partitions to emit results as soon as they finish; the trade-off is reduced intra-partition parallelism if a single partition is heavily skewed.

#### Example

```sql
-- Table events is physically partitioned by event_date
SELECT event_date, user_id, COUNT(*)
FROM events
GROUP BY event_date, user_id;

-- before: parallel streams build local hash tables and perform a global cross-partition merge
-- MergeAgg(event_date, user_id) -> LocalAgg(event_date, user_id) -> Scan events

-- after: each event_date partition runs an independent aggregation stream with no global merge
-- Union -> [Agg(partition 2026-01-01), Agg(partition 2026-01-02), ...]
```

#### When it is valid

- The table's physical partitioning expression `P` is functionally determined by the query's `GROUP BY`, `DISTINCT`, `WINDOW PARTITION BY`, or `LIMIT BY` keys (for example, `P` itself is in the key list, or a column `c` in the key list determines `P = f(c)` via a deterministic function).
- Each physical partition contains disjoint values of `P` (no value of `P` spans multiple partitions).
- When `GROUP BY` uses `WITH ROLLUP` / `WITH CUBE` / `WITH TOTALS`, cross-partition totals still require a final merge step.
