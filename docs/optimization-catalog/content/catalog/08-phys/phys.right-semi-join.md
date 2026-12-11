---
id: "phys.right-semi-join"
title: "Right Semi Join (hash outer side, probe with inner side)"
---

A standard left hash semi-join (`L ⋉ R`) always builds the hash table on the inner (right) side `R` and probes with the outer (left) side `L`, which is disastrous when `L` is small (e.g., a few filtered customers) and `R` is huge (e.g., billions of orders). A **Right Semi Join** swaps the physical build and probe roles while preserving left-semi semantics: it builds the hash table on the small outer side `L` and probes with the large inner side `R`, emitting each matching `L` row at most once by marking or deleting matched entries in the hash table. This keeps the hash table small enough to fit in memory and avoids spilling or broadcasting the massive inner table; the trade-off is that matching entries must track a "matched" flag (atomic or partitioned in parallel probes) so duplicate `R` rows never emit the same `L` row twice.

#### Example

```sql
-- Few VIP customers (10K rows) checked against huge orders table (1B rows)
SELECT c.id, c.name
FROM customers c
WHERE c.tier = 'vip'
  AND EXISTS (SELECT 1 FROM orders o WHERE o.cust_id = c.id);

-- before: HashLeftSemiJoin builds a huge hash table on orders, probes with VIP customers
-- HashLeftSemiJoin(c.id = o.cust_id) [Build: Scan orders, Probe: Scan customers(tier='vip')]

-- after: HashRightSemiJoin builds a tiny hash table on VIP customers, probes with orders
-- HashRightSemiJoin(c.id = o.cust_id) [Build: Scan customers(tier='vip'), Probe: Scan orders]
```

#### When it is valid

- The join is an equality semi-join (optionally with residual join filters evaluated against the build-side row before marking it matched).
- Each build-side row in `L` is emitted at most once: on the first match from `R`, the entry is marked matched (or removed) so subsequent probes with the same key skip it.
- In parallel execution, marking/emitting matched build-side entries must be thread-safe (e.g., via atomic compare-and-swap on the match bit) or emit matched build rows in a final scan of the hash table after probing completes.
