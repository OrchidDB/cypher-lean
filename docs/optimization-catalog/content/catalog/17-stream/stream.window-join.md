---
id: "stream.window-join"
title: "Window join and interval join"
---

A regular streaming join keeps both inputs in state forever, since any future row may match any past row, and with outer joins it emits retractions. When the join condition bounds the time distance between the two sides, a time-bounded join can be used instead. An **interval join** has an equi-condition plus a predicate like `s.ts BETWEEN o.ts AND o.ts + INTERVAL '4' HOUR` on two event-time attributes; each side's rows are kept only until the other side's watermark makes a match impossible. A **window join** joins two window TVF outputs on the same window (`window_start` and `window_end` equal); all rows of a window are joined when the watermark passes `window_end`, then that window's state is discarded.

Both produce **insert-only** output for inner joins (outer interval/window joins can also emit the unmatched rows insert-only, once the time bound has passed), and their state is bounded by the interval or window size times the input rate.

#### Example
```sql
-- before: regular join, unbounded state on both sides
SELECT o.id, s.ship_ts FROM orders o JOIN shipments s ON o.id = s.order_id
WHERE s.ship_ts >= o.order_ts;
-- after: interval join (bounded state, insert-only)
SELECT o.id, s.ship_ts FROM orders o JOIN shipments s ON o.id = s.order_id
WHERE s.ship_ts BETWEEN o.order_ts AND o.order_ts + INTERVAL '4' HOUR;
```

#### When it is valid
- Both sides must have event-time attributes with watermarks (processing-time interval joins exist but are non-deterministic). Both time attributes must appear in the bounding predicate with a finite lower and upper bound.
- Inputs must be insert-only; time-bounded joins do not consume retractions.
- The rewrite from a regular join is only legal when the bound is already in the query; tightening a one-sided bound (as in the "before" query) changes the result and must be the user's decision.
- Rows arriving after the watermark beyond the bound are dropped rather than joined.

#### Pitfalls
After an interval join the time attributes remain event-time attributes, so downstream windows still work; after a regular join they degrade to plain timestamps. A window join must use identical window definitions on both sides.
