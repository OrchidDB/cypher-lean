---
id: "mat.subplan-reuse"
title: "Common sub-plan reuse (CSE)"
---

When the same sub-expression appears more than once in a plan — a CTE referenced twice, the same aggregate subquery in two branches of a UNION, a self-join of the same filtered input, or overlapping queries in a batch (multi-query optimization) — the optimizer computes it once and feeds every consumer from a shared spool, buffer or broadcast. The plan becomes a DAG instead of a tree. Work that disappears: repeated scans, joins and aggregations; in distributed engines, repeated shuffles.

Detection works on normalized plan fingerprints, so `a JOIN b` and `b JOIN a` with equal predicates match. Subsumption-based sharing goes further: two consumers with predicates `x > 10` and `x > 20` can share one scan with `x > 10` and apply the stricter filter on top.

#### Example

```sql
-- before: the per-customer aggregate is computed twice
SELECT 'big' AS k, COUNT(*) FROM (SELECT customer_id, SUM(total) t FROM orders GROUP BY 1) a WHERE t > 1000
UNION ALL
SELECT 'small', COUNT(*) FROM (SELECT customer_id, SUM(total) t FROM orders GROUP BY 1) b WHERE t <= 1000;
```

```text
-- after
UnionAll
  Agg(count) <- Filter(t > 1000)  <- SharedSpool#1
  Agg(count) <- Filter(t <= 1000) <- SharedSpool#1
SharedSpool#1 = HashAgg(customer_id, sum(total)) <- Scan(orders)
```

#### When it is valid

- The shared expression must be deterministic and see the same snapshot in every use; `random()`, `now()` under statement vs transaction semantics, and volatile UDFs block sharing (or require it, if the language says a CTE is evaluated once).
- Each consumer must be satisfied by the shared output's properties; if one needs a sort or a partitioning, it is added per consumer.

#### Pitfalls

- Materializing the shared result blocks optimizations that need to see through it: predicate pushdown from one consumer into the shared expression, or using an index on the base table. Inlining a CTE and sharing it are competing choices; decide by cost.
- Spooling can be more expensive than recomputation for cheap expressions, and it adds memory/spill pressure and a pipeline breaker.
- DAG-shaped plans complicate cost models (shared cost counted once) and streaming executors (one producer with consumers at different speeds may deadlock without buffering).
