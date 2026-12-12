---
id: "col.partitioned-valueset-semijoin"
title: "Adaptive sharded ValueSet semi-join for IN subqueries"
---

Single-column `IN` subqueries (`WHERE user_id IN (SELECT user_id FROM active_users)`) are typically executed as hash semi-joins by materializing the subquery's distinct keys into a compact columnar value set and probing it from the outer scan. When the subquery produces tens of millions of distinct keys, however, a single monolithic hash table can exceed the operator's memory budget—especially when the outer side is actually smaller than the subquery.

An adaptive partitioned ValueSet semi-join streams the subquery into a compact, type-specialized columnar value set while tracking distinct key count. If the subquery fits in memory, probing proceeds immediately in a single pass. If both sides exceed a high-cardinality threshold, the engine either swaps build and probe roles (building on the smaller outer key set when possible) or switches to disjoint hash-sharded execution (for example, partitioning keys into 64 hash shards and executing in bounded multi-shard rounds of 4 to 64 shards at a time), capping peak memory without degrading to an unindexed spill-heavy join.

#### Example

```sql
SELECT o.order_id, o.amount
FROM orders o
WHERE o.customer_id IN (
  SELECT c.customer_id
  FROM high_value_customers c
);
```

```text
-- before: materialize full hash table of 60M distinct customer_ids -> OOM or heavy disk spill

-- after (adaptive sharded ValueSet):
--   if |RHS| <= budget -> single-pass compact ValueSet probe
--   if |LHS| and |RHS| > threshold:
--     partition key space into 64 hash shards; run disjoint shard rounds fitting in RAM
```

#### When it is valid

- The subquery projects a single join key column (or a composite key hashed uniformly) with standard equality semi-join semantics (`IN` / `EXISTS`).
- `NULL` values on either side must never match in an `IN` predicate; `NOT IN` requires extra care because a single `NULL` in the subquery makes `NOT IN` evaluate to unknown/false for every outer row.
- Build/probe role swapping must preserve outer-side row multiplicity (duplicates in `orders` are emitted once per matching outer row, whereas duplicates in the subquery never multiply output rows).
- Partitioned multi-round execution requires the inputs to be either re-scannable or partitioned to temporary shard buffers without changing query snapshot isolation.
