---
id: "col.mitosis-mergetable"
title: "Mitosis & Mergetable horizontal partitioning"
---

Single-threaded columnar operators leave multi-core CPUs underutilized when scanning, filtering, joining, or aggregating large tables. Rather than baking ad-hoc thread pools into every individual operator, a query optimizer can express intra-query data parallelism directly in the intermediate representation (IR) using two complementary rewrites: *Mitosis* and *Mergetable*.

Mitosis horizontally slices each large base column into $k$ disjoint row-range partitions (typically matching the available CPU cores or cache-sized chunks) at plan compilation time. Mergetable then pushes relational operators—selections, projections, joins, partial group-bys, and local Top-N—down through the partition union so each slice executes independently in parallel. Results are merged only where global semantics demand it: a cheap union (`mat.pack`) for filters and projections, a second-phase rollup for aggregations, or a $k$-way merge for `ORDER BY` and `LIMIT`.

#### Example

```sql
SELECT region, SUM(amount)
FROM orders
WHERE status = 'PAID'
GROUP BY region;
```

```text
-- before:
--   GroupBy(region, SUM(amount)) <- Select(status='PAID') <- Scan(orders)

-- after (Mitosis slices orders into p0..p3; Mergetable pushes ops per slice):
--   FinalGroupBy(region, SUM(s))
--     <- Pack(
--          LocalGroupBy(region, SUM(amount)) <- Select(status='PAID') <- Slice(orders, p0),
--          ...
--          LocalGroupBy(region, SUM(amount)) <- Select(status='PAID') <- Slice(orders, p3)
--        )
```

#### When it is valid

- Partition slices must cover the base table's row range disjointly and completely, aligned identically across all columns of the same table so row-ID correspondence is preserved within every slice.
- Operators pushed into each slice must be partition-independent: selections, projections, and map expressions push freely; aggregations require a decomposable local/global combine step; joins can partition the probe side while broadcasting (or co-partitioning) the build side.
- Operators that depend on global row order (such as `LIMIT` without `ORDER BY`, or window functions without a matching `PARTITION BY`) cannot be pushed past the merge barrier without preserving order or adding a global merge phase.

#### Pitfalls

- Choosing too many slices inflates IR plan size, scheduling overhead, and per-slice hash-table memory; choosing too few leaves cores idle or spills working sets out of L2/L3 cache.
