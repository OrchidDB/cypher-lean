---
id: "phys.adaptive"
title: "Adaptive runtime re-optimization"
---

Static plans are built from estimates; adaptive execution revises them once real data is seen.
Forms include: an **adaptive join** that buffers the build side and chooses hash join or
nested-loop once its row count crosses a threshold; **re-optimization at materialization points**
(after a shuffle or a hash build, the remaining plan is re-planned with observed cardinalities,
e.g. turning a shuffle join into a broadcast join or coalescing small partitions); **skew
handling** that splits an oversized partition into several tasks; and progressive optimization
that checks cardinalities against validity ranges and re-plans when they are violated (Markl et
al., SIGMOD 2004).

#### Example

```sql
SELECT c.name, SUM(o.total)
FROM orders o JOIN customers c ON c.id = o.cust_id
WHERE c.signup_date > DATE '2026-11-30'
GROUP BY c.name;
```

```text
-- planned (estimate: 200k customers)       -- re-planned after stage 1 (actual: 1.2k)
SortMergeJoin                                BroadcastHashJoin
  Exchange hash(o.cust_id) <- Scan orders      Scan orders           -- no shuffle
  Exchange hash(c.id) <- Scan customers        Broadcast <- [stage 1 result]
```

#### When it is valid

- Switches may happen only where no output has yet been produced for the affected operator, or
  where the new strategy can resume without duplicating or losing rows.
- Re-executing a stage must reproduce the same data: non-deterministic expressions and sources
  must be materialized first.
- Skew splitting of a join: the split side's oversized partition is divided and the other side's
  matching partition is replicated to each piece. The replicated side must not be the preserved
  side of an outer join (its unmatched rows would be emitted once per piece); for a LEFT join,
  only the left side may be split.
- Re-planned subtrees must deliver the same properties (order, distribution) that the rest of the
  plan assumes, or those parts must be re-planned too.

#### Pitfalls

Thresholds tuned too low cause plan flapping; observation points add materialization that a
pipelined plan would not have.
