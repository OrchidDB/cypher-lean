---
id: stream.const-anti-join-count
title: "Constant-Predicate Correlated Anti-Join / Semi-Join Pushdown"
category: 17-stream
kind: logical-rewrite
---

## Summary
When a correlated `EXISTS` or `NOT EXISTS` subquery over a child stream filters on a constant predicate (e.g. `payment.status = 'VERIFIED'`), pushes the constant filter **into the child stream before grouping by the join key** (`COUNT(*)` per FK) and joins via a streaming semi-join / anti-join (`WHERE __anti_0 IS NULL`), eliminating all non-matching child rows from RocksDB state and avoiding wide `ARRAY_AGG` columns.

## Transformation
```sql
-- Before (unfiltered ARRAY_AGG over all payment statuses)
SELECT o.orderkey, o.custkey, o.totalprice
FROM orders o
WHERE o.totalprice > 1000
  AND NOT EXISTS (SELECT 1 FROM payment p WHERE p.orderkey = o.orderkey AND p.status = 'VERIFIED');

-- After (constant filter pushed before child rollup + Flink anti-join)
SELECT l.orderkey, l.custkey, l.totalprice
FROM (SELECT orderkey, custkey, totalprice FROM orders WHERE totalprice > 1000) AS l
LEFT JOIN (
  SELECT orderkey, COUNT(*) AS __ex_cnt
  FROM payment
  WHERE status = 'VERIFIED' AND orderkey IS NOT NULL
  GROUP BY orderkey
) AS r ON l.orderkey = r.orderkey
WHERE r.orderkey IS NULL;
```

## Formal Proof
- `CypherLean/Materialize/FlinkPlanOpt.lean`: `const_antiJoin_eq_filtered_count` (zero `sorry`).

## Implementation
- `CypherLean/Materialize/Split.lean`: Stage 3b (`extractCorrelatedExists`).
