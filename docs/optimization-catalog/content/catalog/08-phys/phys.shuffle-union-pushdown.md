---
id: "phys.shuffle-union-pushdown"
title: "Shuffle exchange pushdown through Union"
---

When a `UNION ALL` combines multiple branches and an upstream operator (such as `GROUP BY` or a hash join) requires hash partitioning on key `k`, placing a single shuffle exchange **above** the `UNION ALL` re-shuffles every branch—even branches that are already partitioned on `k` (for example, from a prior aggregation, join, or bucketed table scan). Pushing the shuffle exchange down into the children of the `UNION ALL` allows the optimizer to eliminate the exchange on any branch that already satisfies the target partitioning and shuffle only the unpartitioned branches. This avoids redundant network I/O and serialization, at the cost of running separate exchanges on the remaining unpartitioned branches.

#### Example

```sql
-- online_orders is already hash-partitioned on cust_id; store_orders is not
SELECT cust_id, SUM(amount)
FROM (
  SELECT cust_id, amount FROM online_orders
  UNION ALL
  SELECT cust_id, amount FROM store_orders
) all_orders
GROUP BY cust_id;

-- before: single shuffle above Union re-shuffles both tables
-- HashAgg(cust_id) -> Shuffle(cust_id) -> UnionAll -> [Scan online_orders, Scan store_orders]

-- after: shuffle pushed below UnionAll; eliminated on online_orders (already partitioned)
-- HashAgg(cust_id) -> UnionAll -> [Scan online_orders, Shuffle(cust_id) -> Scan store_orders]
```

#### When it is valid

- The `UNION ALL` preserves row partitioning when every child branch uses the exact same hash function, seed, partition count, and aligned column types for the partition key `k`.
- At least one child branch already satisfies (or can cheaply satisfy) the required partitioning; otherwise pushing the exchange down yields no savings.
- If a branch casts or transforms the unioned column type, its existing partitioning only matches if the hash of the pre-cast value is guaranteed identical to the hash of the post-cast union type.
