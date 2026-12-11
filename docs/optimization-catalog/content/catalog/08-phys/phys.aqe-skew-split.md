---
id: "phys.aqe-skew-split"
title: "AQE runtime skewed partition splitting"
---

In distributed sort-merge joins or shuffle rebalances, a few hot join keys can produce shuffle partitions orders of magnitude larger than the median, causing straggler tasks and out-of-memory spills. Adaptive Query Execution (AQE) inspects materialized map-output statistics at runtime, detects oversized partitions exceeding both a relative median factor and an absolute byte threshold, and splits each skewed partition into smaller sub-partitions. For a join, the matching partition on the opposite side is replicated once per sub-partition so each split task can join independently in parallel; the trade-off is extra network reads for the replicated opposite-side partition.

#### Example

```sql
-- Hot customer key (e.g., guest/default cust_id) skews one shuffle partition
SELECT o.order_id, c.tier
FROM orders o JOIN customers c ON o.cust_id = c.id;

-- before: Partition 7 of orders is 2 GB (straggler) joined with Partition 7 of customers (20 MB)
-- SortMergeJoin(cust_id) [task 7 handles 2 GB alone]

-- after: AQE splits Partition 7 of orders into 4 x 500 MB sub-partitions and replicates customers P7
-- SortMergeJoin(cust_id) [tasks 7a, 7b, 7c, 7d each join 500 MB with replicated 20 MB]
```

#### When it is valid

- Only join sides whose row multiplicity is preserved by splitting may be split: either side of an inner join, the left side of a left outer/semi/anti join, or the right side of a right outer join (splitting the null-supplying side of an outer join would emit spurious unmatched rows).
- Replicating the opposite side is skipped if that side is also too large to replicate economically or if the join requires a single partition per key (e.g., `FULL OUTER JOIN` cannot split either side safely without deduplicating unmatched rows).
- Map-output shuffle files must already be materialized so exact partition byte sizes are known before launching the reduce stage.
