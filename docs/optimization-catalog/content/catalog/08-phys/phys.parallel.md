---
id: "phys.parallel"
title: "Intra-query parallel plans"
---

Intra-query parallelism splits one query across cores or nodes. In the **exchange** model
(Graefe, SIGMOD 1990) the plan stays a tree of ordinary single-threaded operators, and exchange
operators (gather, repartition, broadcast) move rows between parallel instances. In the
**morsel-driven** model (Leis et al., SIGMOD 2014) worker threads pull small chunks ("morsels") of
input from a shared dispatcher and run a whole pipeline on each, giving dynamic load balancing
and NUMA awareness. Either way, pipelines become parallel scans, partitioned or shared hash
tables, and partial aggregates that are merged at a gather point.

#### Example

```sql
SELECT region, SUM(amount) FROM sales GROUP BY region;
```

```text
-- before                      -- after
HashAgg (region)               FinalAgg (region)
  SeqScan sales                  Gather (4 workers)
                                   PartialAgg (region)
                                     ParallelSeqScan sales   -- block ranges / morsels
```

#### When it is valid

- Every operator in the parallel portion must be parallel-safe: no writes, no access to
  session-private state (temporary tables, cursors), no functions with side effects or that
  depend on a single execution context (sequence generation, `random()` with a fixed seed).
- Aggregates need a partial/combine form (see two-phase aggregation); ordered-set aggregates and
  DISTINCT aggregates need special handling.
- A plain gather interleaves worker output and destroys order; preserving order requires an
  order-merging gather over sorted worker streams.
- Each worker must see the same snapshot.
- Correlated subplans executed in workers must be safe to execute repeatedly in parallel.

#### Pitfalls

Startup and coordination costs make parallelism a loss for small inputs. Skew limits speedup to
that of the largest partition. `LIMIT` without `ORDER BY` returns different rows from run to run —
legal, but often surprising.
