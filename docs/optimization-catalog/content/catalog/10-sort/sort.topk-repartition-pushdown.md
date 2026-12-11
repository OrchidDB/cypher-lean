---
id: "sort.topk-repartition-pushdown"
title: "Top-K pushdown below hash repartition"
---

When a plan performs a hash repartition on key `p` followed by a per-partition Top-K (`ORDER BY p, s LIMIT k`, or `ROW_NUMBER() OVER (PARTITION BY p ORDER BY s) <= k`), every row is shuffled across the network before the excess rows per partition are discarded. Because hash repartitioning on `p` sends all rows with the same `p` to the same destination partition, inserting a partial Top-K (`LIMIT k` per `p` on each mapper) **below** the hash repartition discards rows that can never survive the final Top-K. This shrinks network shuffle volume and downstream sort/heap memory without changing the final result, at the cost of a lightweight pre-shuffle bounded heap per worker.

#### Example

```sql
-- Top 5 largest orders per customer
SELECT cust_id, order_id, amount
FROM (
  SELECT cust_id, order_id, amount,
         ROW_NUMBER() OVER (PARTITION BY cust_id ORDER BY amount DESC) AS rn
  FROM orders
) t
WHERE rn <= 5;

-- before: HashRepartition(cust_id) shuffles all rows -> TopK(cust_id, amount DESC, 5)
-- after:  TopK(cust_id, amount DESC, 5) -> HashRepartition(cust_id) -> LocalTopK(cust_id, amount DESC, 5)
```

#### When it is valid

- The hash repartition keys form a prefix of (or are identical to) the Top-K partition/sort keys, so rows competing for the same Top-K bucket never split across different destination partitions.
- Tie-breaking semantics are preserved: for `ROW_NUMBER()` with `<= k` any `k` rows per key suffice locally; for `RANK()` / `DENSE_RANK()` or `WITH TIES`, the local Top-K must retain all ties at rank `k`.
- The local Top-K is most beneficial when the cardinality of `p` per worker is small relative to input row count; if nearly every row has a distinct `p`, local pruning filters few rows and can be skipped or bounded adaptively.
