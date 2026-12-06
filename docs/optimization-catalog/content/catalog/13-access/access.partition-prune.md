---
id: "access.partition-prune"
title: "Static & dynamic partition pruning"
---

On a partitioned table, the optimizer compares predicates on the partition key with each partition's bounds (range, list or hash) and removes partitions that cannot contain matching rows. *Static* pruning happens at plan time from literals. *Dynamic* (run-time) pruning happens at execution: from parameter values or `now()` at executor start, from the current outer row in a nested-loop/Apply, or — in analytical engines — from the set of join keys produced by the build side of a hash join with a selective dimension filter (dynamic partition pruning, a cousin of runtime join filters).

Pruned partitions are never opened: no I/O, no file listing, no metadata reads. On large lakehouse tables partition pruning is often the single biggest cost factor.

#### Example

```sql
-- sales partitioned by sale_date (monthly); dim_date(date_key, fiscal_q)
-- static: only partition 2026-03 is scanned
SELECT SUM(amount) FROM sales WHERE sale_date >= '2026-03-01' AND sale_date < '2026-04-01';
-- dynamic: the date keys are known only after filtering dim_date
SELECT SUM(s.amount) FROM sales s JOIN dim_date d ON s.sale_date = d.date_key
WHERE d.fiscal_q = '2026-Q1';
-- after: build side of the join yields {date_key}; sales scans only matching partitions
```

#### When it is valid

- The predicate must imply the partition key lies outside a partition's bounds. Functions on the key (`EXTRACT(month FROM sale_date) = 3`) prune only if the planner can map them to bounds, i.e. they are monotonic or the partitioning uses the same expression.
- For dynamic join pruning the join must be an inner join or a semi-join, or the pruned table must be the null-supplying side of an outer join; pruning the preserved side of a LEFT JOIN would drop rows that must appear with NULLs.
- Stable but not immutable expressions (`now()`, session time zone) may only prune at execution start, not at plan time if the plan is cached.
- Default/overflow partitions and NULL partition keys must be accounted for.

#### Pitfalls

- Type mismatches (comparing a `date` key with a `timestamptz` literal) can block pruning or prune incorrectly across time-zone boundaries.
- Cached generic plans must keep run-time pruning; planning with literals inlined and then reusing the plan is wrong.
