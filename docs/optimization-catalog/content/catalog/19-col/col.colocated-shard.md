---
id: "col.colocated-shard"
title: "Colocated shard join and local aggregation"
---

Distributed columnar stores partition tables into shards or buckets hashed by a distribution key. When two tables share the same bucket count, hash function, and shard-to-node placement (a colocation group), rows with equal join keys are guaranteed to reside on the exact same node. Similarly, when a `GROUP BY` key contains the table's distribution key, every row belonging to a given group already lives on a single shard.

Recognizing shard colocation lets the optimizer eliminate network exchange (shuffle) operators entirely. Joins execute as purely local hash or merge joins inside each node, and `GROUP BY` / `COUNT(DISTINCT)` executes as a single-phase local aggregation without a partial/final shuffle or cross-node deduplication. This removes serialization, network bandwidth, and coordination latency—often the dominant cost in distributed analytical queries.

#### Example

```sql
-- orders and lineitem are both hash-bucketed into 32 colocated shards on (order_id)
SELECT o.customer_id, SUM(l.extended_price)
FROM orders o
JOIN lineitem l ON o.order_id = l.order_id
GROUP BY o.customer_id;
```

```text
-- before (unaligned shards)
HashAggregate(customer_id)
  └─ HashJoin(o.order_id = l.order_id)
       ├─ Exchange(hash: order_id) ── Scan(orders)
       └─ Exchange(hash: order_id) ── Scan(lineitem)

-- after (colocated shards on order_id)
HashAggregate(customer_id)           -- final merge across nodes
  └─ LocalAggregate(customer_id)
       └─ LocalHashJoin(o.order_id = l.order_id)
            ├─ LocalScan(orders_shard_i)
            └─ LocalScan(lineitem_shard_i)
```

#### When it is valid

- Both tables in a colocated join must use the exact same partitioning scheme: identical hash function, identical bucket count, compatible join-key data types (same hash representation after casting), and verified co-assignment of matching bucket IDs to the same physical worker nodes.
- For single-phase local aggregation, the table's distribution key must be a subset of the `GROUP BY` key (and for `COUNT(DISTINCT k)`, `k` must be a superset of the distribution key).
- Shard placement must be stable for the duration of the query; active shard rebalancing or unaligned replica selection must fall back to a shuffle plan.

#### Pitfalls

- Implicit type casts on a join key (e.g., `INT` joined to `BIGINT` or different collations) can produce different hash values on each side, silently breaking colocation unless the optimizer verifies hash-type equivalence.
- Skewed distribution keys can cause one colocated shard to become a hotspot, making a broadcast or salted join faster despite the extra network transfer.
