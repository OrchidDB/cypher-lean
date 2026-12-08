---
id: "stream.window-tvf-pane-share"
title: "Window TVF pane sharing for overlapping hopping windows"
---

Rewrites overlapping hopping/sliding windows into Flink Window TVF (`TABLE(HOP(...))`) pane-shared aggregation, updating 1 disjoint pane per row instead of `W / S` overlapping window states. Proved exact (`hopWindow_eq_paneSum`); measured **3.75×** faster on live Apache Flink 2.2.1 (`2850 ms → 759 ms` on 300k monotonic events with 60× overlap).

#### Example

```sql
SELECT tenant_id, window_start, window_end, COUNT(*) AS cnt
FROM TABLE(HOP(TABLE events_ts, DESCRIPTOR(ts), INTERVAL '10' SECOND, INTERVAL '60' SECOND))
GROUP BY tenant_id, window_start, window_end;
```
