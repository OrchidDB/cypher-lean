---
id: "phys.partitionwise"
title: "Partition-wise join and aggregation"
---

When two tables are partitioned the same way on their join key, a join of the whole tables
decomposes into a union of joins between matching partition pairs. Each sub-join is smaller (hash
tables fit in memory), the pairs run independently in parallel, and no repartitioning is needed.
Likewise, an aggregate whose GROUP BY contains the partition key can be computed per partition
with no final merge; if it does not, each partition can still compute a partial aggregate that is
combined afterwards.

#### Example

```sql
-- orders and payments both PARTITION BY HASH (order_id) INTO 4
SELECT o.order_id, SUM(p.amount)
FROM orders o JOIN payments p ON p.order_id = o.order_id
GROUP BY o.order_id;
```

```text
-- before                       -- after
HashAgg                          Append
  HashJoin                         HashAgg <- HashJoin(orders_p0, payments_p0)
    Append(orders_p0..p3)          HashAgg <- HashJoin(orders_p1, payments_p1)
    Append(payments_p0..p3)        ...  (one join+agg per partition pair)
```

#### When it is valid

- The join must include equality on *all* partition-key columns of both sides, with matching
  types and collation (and, for hash partitioning, the same hash function and modulus).
- Partition bounds must correspond one-to-one, or the planner must compute a bound matching that
  pairs each partition with every partition it can overlap.
- Outer joins: a partition present on only one side still has to produce null-extended rows for
  the preserved side; it cannot simply be skipped.
- Full partition-wise aggregation requires the grouping keys to include the partition key; NULL
  keys must land in exactly one partition (e.g. a default/NULL partition).

#### Pitfalls

Many partitions multiply planning time and memory (one hash table per pair). Skewed partitions
eliminate the parallelism benefit.
