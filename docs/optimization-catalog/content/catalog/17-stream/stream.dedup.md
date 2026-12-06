---
id: "stream.dedup"
title: "ROW_NUMBER deduplication operator"
---

The idiom "keep one row per key" is written as `ROW_NUMBER() OVER (PARTITION BY k ORDER BY time_attr) = 1` in an outer filter. Executed literally, it is a Top-N with N = 1 that keeps sorted state per partition. The planner recognizes the pattern and plans a dedicated **deduplicate** operator that keeps, per key, either just a "seen" marker (keep-first) or the latest row (keep-last), and never materializes the row number.

With **keep-first on processing time** (`ORDER BY proc_time ASC`), the first row per key is emitted and all later ones are dropped: output is **insert-only** and state is a tiny per-key flag. **Keep-last** (`DESC`) must emit the newest row each time, so output is an **update** stream (upsert on the key, or retract with -U if consumers need it) and state holds the last row. With an **event-time** ordering, a row can arrive out of order and displace the kept one, so the operator compares timestamps and may emit updates in either direction.

#### Example
```sql
-- before: generic Rank(rowNum<=1) over all rows of each partition
-- after:  Deduplicate(keep=first, proctime) -> insert-only, state = flag per order_id
SELECT order_id, amount, status FROM (
  SELECT *, ROW_NUMBER() OVER (PARTITION BY order_id ORDER BY proc_time ASC) AS rn
  FROM order_events)
WHERE rn = 1;
```

#### When it is valid
- The ORDER BY must be a single time attribute (processing or event time); any other ordering is a general Top-N.
- The filter must be exactly `rn = 1` (or `rn <= 1` / `rn < 2`), and the row number must not be projected.
- Input must be insert-only for keep-first to be insert-only; dedup over an update stream needs retraction-aware handling.

#### Pitfalls
Keyed dedup state grows with the number of distinct keys forever unless state TTL is set; with TTL, a key that reappears after expiry is emitted again. Processing-time dedup is non-deterministic on replay. Mini-batch dedup can collapse multiple keep-last updates within a batch into one.
