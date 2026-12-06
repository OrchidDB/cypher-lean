---
id: "phys.distribution"
title: "Exchange placement and shuffle avoidance"
---

In a distributed or parallel plan, joins and aggregates require their inputs to be distributed
in a particular way: hash-partitioned on the join or grouping keys, broadcast to all workers, or
gathered to one. Treating distribution as a physical property (like sort order) lets the
optimizer insert an exchange only where the delivered property does not satisfy the required
one. A join on `cust_id` followed by a GROUP BY on `cust_id` needs one shuffle, not two; tables
already co-partitioned on the join key need none (a co-located join). For each join the
planner also chooses between shuffling both sides and **broadcasting** the small side.

#### Example

```sql
SELECT o.cust_id, COUNT(*)
FROM orders o JOIN payments p ON p.order_id = o.id
GROUP BY o.cust_id;
```

```text
-- payments and orders both distributed by hash(order_id / id); orders is large
HashAgg (cust_id)
  Exchange hash(o.cust_id)        -- only shuffle left
    HashJoin (p.order_id = o.id)   -- co-located, no exchange
      Scan orders   [hash(id)]
      Scan payments [hash(order_id)]
```

#### When it is valid

- Hash partitioning on key set K satisfies a requirement on any superset of K (all rows with the
  same (a, b) share the same a), not on a subset.
- "Same partitioning" means the same hash function, number of partitions, and key types; `int`
  and `bigint` keys may hash differently.
- Equalities from inner joins let partitioning on `o.id` also count as partitioning on
  `p.order_id`; this does not hold for the null-supplying side of an outer join.
- Broadcast: replicate only a side whose rows are not preserved by the join. For `A LEFT JOIN B`,
  broadcasting B is valid; broadcasting A would emit its unmatched rows once per worker.
- Replicated or random distributions do not satisfy any hash requirement.

#### Pitfalls

Broadcast cost grows with the number of workers; a skewed key makes a hash shuffle overload a
single worker.
