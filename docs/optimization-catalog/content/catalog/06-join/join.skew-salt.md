---
id: "join.skew-salt"
title: "Skew join salting rewrite"
---

In a distributed hash join, a handful of hot join keys (for example, a default account ID or a viral item) route millions of rows to a single worker, creating a straggler that dominates query latency and can exhaust that worker's memory.

The skew-salting rewrite splits each hot key into $S$ sub-keys by appending a random integer salt in $[0, S)$ on the skewed (typically larger) input, while replicating every matching row of the opposite input $S$ times—once for each salt value. Because the join predicate now matches on `(join_key, salt)`, the hot key's rows spread evenly across $S$ partitions, eliminating the single-worker bottleneck at the cost of $S\times$ replication of the smaller side's hot rows.

#### Example

```sql
-- before: hot key customer_id = 0 overloads one hash-join partition
SELECT o.order_id, c.tier
FROM orders o
JOIN customers c ON o.customer_id = c.id;

-- after: salt hot keys on orders into S=8 buckets, replicate matching customers
SELECT o.order_id, c.tier
FROM (
  SELECT *, CASE WHEN customer_id = 0 THEN floor(rand() * 8) ELSE 0 END AS salt
  FROM orders
) o
JOIN (
  SELECT c.*, s.salt
  FROM customers c
  JOIN (VALUES (0),(1),(2),(3),(4),(5),(6),(7)) AS s(salt)
    ON c.id = 0 OR s.salt = 0
) c ON o.customer_id = c.id AND o.salt = c.salt;
```

#### When it is valid

- The join is an equi-join (inner join, or left outer join when the left side is salted and the right side is replicated).
- For an outer join, you must **not** replicate the preserved (outer) side—doing so duplicates unmatched rows and breaks multiplicity.
- The non-salted side is small enough (at least for the skewed keys) that $S\times$ replication is cheaper than the straggler; skew keys may be identified from statistics, histograms, or runtime adaptive skew detection.
- Any downstream operator relying on partition-by-`join_key` (such as an aggregation on the join key) must account for the fact that hot keys are now split across $S$ partitions and require a partial-to-final shuffle.
