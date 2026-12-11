---
id: "phys.shuffle-local-read"
title: "AQE local shuffle reader conversion"
---

When Adaptive Query Execution (AQE) dynamically downgrades a distributed sort-merge join into a broadcast hash join at runtime (because one side turned out to be smaller than the broadcast threshold after filtering), the remaining probe side still sits behind a materialized hash-shuffle exchange. Reading that probe side through a normal reduce-side shuffle would still pull partitions across the network even though broadcast hash joins do not require hash-partitioned probe inputs. **Local shuffle reader conversion** rewrites the probe-side shuffle reader to read each mapper's shuffle output locally on the executor where it was written, eliminating network shuffle traffic while preserving the already-materialized map stage.

#### Example

```sql
-- Filtered dimension table turns out to be 2 MB at runtime -> AQE switches SMJ to BroadcastHashJoin
SELECT o.order_id, s.region
FROM orders o JOIN stores s ON o.store_id = s.id
WHERE s.country = 'NO';

-- before: probe side still performs remote shuffle reads despite broadcast join
-- BroadcastHashJoin(o.store_id = s.id)
--   ├── Probe: ShuffleExchange(store_id) -> Scan orders          -- remote network fetch
--   └── Build: BroadcastExchange -> ShuffleExchange -> Scan stores

-- after: probe side reads each mapper's shuffle files locally with zero network transfer
-- BroadcastHashJoin(o.store_id = s.id)
--   ├── Probe: CustomShuffleReader(local) -> ShuffleExchange -> Scan orders
--   └── Build: BroadcastExchange -> Scan stores
```

#### When it is valid

- The downstream operator (typically a dynamically converted broadcast hash join) does not require its probe input to be hash-partitioned or globally sorted on the join key.
- The map-side shuffle stage has already completed and materialized its map outputs on local executor storage.
- Not applied if an upstream or sibling operator sharing the same shuffle output still requires hash-partitioned reads (unless the local reader only wraps the broadcast-join consumer).
