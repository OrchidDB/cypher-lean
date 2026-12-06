---
id: "stream.state-ttl"
title: "State retention and TTL"
---

Regular joins, non-windowed aggregates, dedup and Top-N keep keyed state for every key they have ever seen. On an unbounded key space this grows until checkpoints and restores become slow or the job fails. State time-to-live expires per-key state that has not been accessed (or updated) for a configured duration. It is a deliberate **semantic relaxation**: a late-arriving row for an expired key is treated as if the key had never been seen, so an aggregate restarts from zero, a join misses a match, and a dedup re-emits a "first" row.

The optimizer-relevant choices are where TTL applies and how much state each operator needs at all. A job-wide `table.exec.state.ttl` is blunt: the dimension side of a join may need 30 days while the fact side needs 1 hour. Per-operator TTL (via hints or an edited compiled plan) lets each stateful operator use its own horizon. Before reaching for TTL, plan choices often bound state exactly: window aggregates and window/interval joins free state at the watermark, temporal joins keep only live versions, keep-first dedup stores a flag rather than a row, and append-fast Top-N stores N rows.

#### Example
```sql
SET 'table.exec.state.ttl' = '1 h';               -- default for all stateful operators
-- before: both join sides and the aggregate expire after 1 h
-- after: per-input retention on the regular join and the aggregate
SELECT /*+ STATE_TTL('o' = '1h', 'c' = '30d') */ o.id, c.name
FROM orders o JOIN customers c ON o.cust_id = c.id;
SELECT /*+ STATE_TTL('clicks' = '1d') */ user_id, COUNT(*) FROM clicks GROUP BY user_id;
```

**State:** bounded by key arrival rate times TTL. **Changelog:** unchanged kind, but results are no longer equal to the unbounded query. **Latency:** unaffected; expiry is lazy or done in background compaction.

#### When it is valid
- Only when the application accepts that events for a key separated by more than the TTL are not related (sessions, short-lived order lifecycles). Otherwise it is incorrect, not an optimization.
- Window operators should not rely on TTL; their state is managed by watermarks.

#### Pitfalls
Expiring an aggregate that later receives a retraction for an expired key produces negative or wrong counts downstream. TTL is measured in processing time by default, so a backlog replay can expire state that event time would have kept.
