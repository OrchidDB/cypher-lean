---
id: "col.shard-segment-prune"
title: "Coordinator shard and segment metadata pruning"
---

Distributed columnar and search engines partition data across shards, time-ordered chunks, and immutable segments, with a coordinator or broker maintaining lightweight catalog metadata for each unit: time intervals, partition keys, routing hash ranges, and per-column min/max summaries. Before dispatching a query to worker nodes, the coordinator evaluates query predicates against this catalog metadata and prunes every shard, time chunk, and segment that cannot contain matching rows—never opening their files, acquiring their locks, or sending RPCs to the nodes that host them.

Work disappears at the coarsest and most expensive boundary: network fan-out, scatter-gather serialization, worker thread scheduling, and segment-header reads are all eliminated before distributed execution begins. On time-series and multi-tenant workloads, a query over a multi-petabyte cluster often fans out to a handful of shards and segments.

#### Example

```sql
-- logs partitioned by day, hash-routed by tenant_id into 64 shards
SELECT level, count(*)
FROM logs
WHERE tenant_id = 'acme'
  AND ts >= TIMESTAMP '2026-11-05' AND ts < TIMESTAMP '2026-11-06'
GROUP BY level;
```

```text
-- before: scatter query to all 64 shards x 90 daily time chunks (5,760 shard-chunks)
Coordinator -> Scatter(all 64 shards, all 90 days) -> GatherAgg

-- after: hash-route tenant_id -> 1 shard; time-interval prune -> 1 day (1 shard-chunk)
Coordinator:
  route(tenant_id='acme')      -> shard 19 only (63 shards pruned)
  interval_prune(ts)           -> chunk 2026-11-05 only (89 days pruned)
  segment_minmax_prune(level)  -> 3 of 8 segments survive
-> Dispatch(shard 19, 3 segments) -> GatherAgg
```

#### When it is valid

- Routing and partition pruning require the predicate to constrain the exact partition/routing expression (or a monotonic function of it) with the same hash function, type coercion, and time-zone normalization used during ingestion.
- Segment metadata (time bounds, column min/max) must be committed atomically with the segment and remain a valid superset of all rows in that segment; in-flight or mutable segments without finalized bounds must be included conservatively.
- For outer joins or `COUNT(*)` with no `GROUP BY`, pruning all shards/segments must still produce the correct empty-input semantics (e.g., `COUNT(*)` returns `0`, not zero rows; the preserved side of a `LEFT JOIN` still emits rows with `NULL`s).
- Dynamic pruning (e.g., pruning segments using runtime filter bounds from a broadcast join build side) must wait until the build-side bounds are complete before skipping shards.

#### Pitfalls

- Wrapping the partition or time column in a non-monotonic expression (`date_part('hour', ts) = 3` or `lower(tenant_id) = 'acme'`) prevents coordinator pruning unless the engine can invert or map the expression.
- Stale or eventually-consistent broker metadata caches can miss newly ingested segments if not synchronized with segment-commit versions.
