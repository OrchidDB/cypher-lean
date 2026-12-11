---
id: "phys.shuffle-coalesce"
title: "AQE post-shuffle partition coalescing"
---

Static distributed plans typically use a fixed shuffle partition count (such as 200 or 2048), which after selective filters or aggregations produces hundreds of tiny, nearly empty partitions. Scheduling a task per tiny partition wastes cluster overhead, causes small-file/small-I/O fragmentation, and slows down downstream operators. Adaptive Query Execution (AQE) inspects materialized map-output partition sizes at runtime and coalesces contiguous small shuffle partitions into combined read ranges targeting an advisory partition size (while respecting a minimum partition count), keeping coalesce boundaries aligned across co-partitioned join inputs so join keys still line up.

#### Example

```sql
-- Selective filter leaves only 12 MB across 200 static shuffle partitions (~60 KB each)
SELECT cust_id, SUM(amount)
FROM orders
WHERE created_at >= DATE '2026-01-01'
GROUP BY cust_id;

-- before: 200 reduce tasks read 200 tiny shuffle partitions
-- HashAgg -> ShuffleExchange(200 partitions) -> PartialAgg -> Filter -> Scan orders

-- after: AQE coalesces contiguous partitions into 1-2 combined partitions (~64 MB target)
-- HashAgg -> CustomShuffleReader(coalesced: 2 partitions) -> ShuffleExchange -> PartialAgg
```

#### When it is valid

- Map-output shuffle files have been materialized so exact per-partition byte sizes are available before scheduling the reduce stage.
- When coalescing inputs to a co-partitioned operator (such as a sort-merge join or `UNION` of shuffles), all inputs in the same coalesce group must be coalesced with identical partition boundaries so matching hash buckets stay aligned.
- Respects any user-specified explicit repartitioning or minimum-parallelism constraints where shrinking partition count would underutilize available cores.
