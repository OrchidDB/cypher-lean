---
id: "cost.feedback"
title: "Cardinality feedback and runtime statistics"
---

Statistics-based estimates degrade with every join and correlated predicate; the actual row counts, however, become known as soon as a plan runs. Cardinality feedback closes this loop. In its **across-executions** form (pioneered by DB2's LEO learning optimizer, Stillger et al., VLDB 2001), the executor records actual cardinalities per plan operator, compares them with estimates, and stores corrections keyed by the predicate or sub-expression; the next compilation of a matching expression uses the observed value instead of the model's guess. In its **within-execution** form, the plan is re-optimized mid-query: progressive optimization (POP, Markl et al., SIGMOD 2004) places checkpoints that trigger re-planning when the observed count leaves a validity range, and stage-based engines re-plan the remaining stages after each shuffle using exact sizes of materialized intermediate results (switching join strategies, coalescing or splitting partitions, handling skew).

The same mechanism feeds other decisions: memory grants sized from previous runs, degree of parallelism, and adaptive join choice.

#### Example
```sql
EXPLAIN ANALYZE
SELECT * FROM orders o JOIN lineitem l ON l.order_id = o.id
WHERE o.status = 'open' AND o.region = 'EU';
```
```text
run 1: Nested Loop (est rows=40  actual=180000)        <- correlated predicates underestimated
         Index Scan orders (est=40  actual=9000)
       feedback stored: sel(status='open' AND region='EU' on orders) = 9000 rows
run 2: Hash Join (est rows=178000)                    <- plan chosen with corrected estimate
         Seq Scan orders (est=9000)
```

#### When it is valid
- Stored feedback is valid only while data distribution is similar; it must be invalidated or aged when statistics are refreshed or data changes significantly.
- Mid-query re-optimization must not duplicate or lose rows already produced: switching plans is safe at materialization points (shuffle boundaries, temp tables) or when partial results are discarded.
- Feedback for parameterized queries is per parameter region; one value's cardinality is not another's.

#### Pitfalls
Feedback loops can oscillate between two plans when each plan's observation biases the next estimate. Applying a correction for a sub-expression to a superficially similar one with different correlation can make estimates worse.
