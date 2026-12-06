---
id: "rec.unroll"
title: "Unrolling or eliminating recursion"
---

When the recursion depth is bounded by a small constant, replace the fixpoint with a fixed union of join chains: `*1..3` becomes the union of 1-hop, 2-hop and 3-hop joins; `*2` becomes a single two-join chain. The unrolled form is an ordinary query, so it gets everything recursion usually blocks: join reordering, filter pushdown from either end, index nested-loop joins, parallelism, and no working-table iterations. Degenerate cases remove recursion entirely: if the base case is provably empty (contradictory predicate, a label or type with no instances) the whole CTE is empty; if the recursive step is provably empty, the CTE equals its base case; a "recursive" CTE that never references itself is just a CTE.

#### Example

```cypher
MATCH (a:Person {id: 1})-[:KNOWS*1..2]->(b) RETURN b.name
```

```sql
-- after: no recursion; trail semantics made explicit
SELECT p.name FROM knows k1 JOIN person p ON p.id = k1.dst WHERE k1.src = 1
UNION ALL
SELECT p.name FROM knows k1 JOIN knows k2 ON k2.src = k1.dst
                          JOIN person p ON p.id = k2.dst
WHERE k1.src = 1 AND k2.id <> k1.id;
```

#### When it is valid

- The upper bound is a constant known at plan time (or a parameter, if the plan is specialized for it). Unbounded recursion cannot be unrolled, though the first iterations can be peeled to expose them to optimization.
- Semantics are reproduced exactly: bag recursion (`UNION ALL`) unrolls to `UNION ALL` of the levels; set recursion (`UNION`) to `UNION` across all levels, which equals the fixpoint because a deterministic monotone step on an already-seen row yields only already-seen rows.
- Cypher relationship uniqueness becomes pairwise inequality between all relationship variables in a chain (k·(k−1)/2 predicates for k hops). The inequality is needed even for a directed pattern: a self-loop can be traversed twice.
- The lower bound selects which levels to emit; `*0..k` adds a zero-length branch where `b = a`.

#### Pitfalls

- The number of joins grows quadratically (with uniqueness predicates) and the union has k branches; beyond a small k the recursive form is cheaper to plan and run.
- Unrolling a `UNION` recursion into `UNION ALL` branches is wrong on cyclic data; keep the outer dedup.
