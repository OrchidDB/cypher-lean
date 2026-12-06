---
id: "stream.window-agg"
title: "Window TVF aggregation and slicing"
---

Grouping by a window produced by a windowing table-valued function (`TUMBLE`, `HOP`, `CUMULATE`, `SESSION`) on an event-time attribute lets the planner use a dedicated window aggregate instead of a regular group aggregate. The window operator knows when a window is complete: once the watermark passes `window_end`, it emits the final row for that window and **drops its state**. The result is insert-only and state is bounded by the number of open windows, instead of growing forever with an update stream as a plain `GROUP BY key, FLOOR(ts TO MINUTE)` would.

**Slicing** removes redundant work for overlapping windows. A hopping window of size 10 min and slide 5 min assigns each row to two windows; naive execution updates two accumulators per row. A sliced operator cuts time into non-overlapping slices (here 5 min, generally the gcd of size and slide), aggregates each row into exactly one slice, and on window fire merges the slices covering that window. `CUMULATE` windows (growing windows with a fixed step inside a max size) share slices the same way. Slicing also composes with local-global: slice accumulators are computed locally and merged globally.

#### Example
```sql
CREATE TABLE bids (item STRING, price DECIMAL(10,2), ts TIMESTAMP(3),
  WATERMARK FOR ts AS ts - INTERVAL '5' SECOND) WITH (...);
-- before: regular group agg, retract output, state never expires
SELECT item, FLOOR(ts TO MINUTE) AS m, SUM(price) FROM bids GROUP BY item, FLOOR(ts TO MINUTE);
-- after: window aggregate, insert-only, state freed at watermark
SELECT item, window_start, window_end, SUM(price)
FROM TABLE(HOP(TABLE bids, DESCRIPTOR(ts), INTERVAL '5' MINUTE, INTERVAL '10' MINUTE))
GROUP BY item, window_start, window_end;
```

#### When it is valid
- The GROUP BY must include `window_start` and `window_end` (or both via the TVF) and the TVF must be over a time attribute; on a processing-time attribute windows fire on the wall clock and results are non-deterministic.
- Rows later than the watermark for an already-fired window are dropped, so results equal the regular aggregation only for data that is not late. This is the explicit trade.
- Slicing needs merge-able accumulators; session windows are data-driven and unaligned, so they merge windows rather than slice.
- Input must be insert-only for the window operator to emit insert-only output.

#### Pitfalls
The FLOOR-based query is not rewritten automatically in general, because its semantics differ for late data. Idle sources hold the watermark back and delay every window (see `stream.watermark-pushdown`).
