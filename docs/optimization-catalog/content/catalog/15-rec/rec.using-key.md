---
id: "rec.using-key"
title: "Keyed / aggregated recursion"
---

Many recursive queries enumerate paths only to aggregate them per endpoint: shortest distance, cheapest route, earliest arrival, widest bottleneck. Enumerating paths first costs exponential time on dense graphs and does not terminate on cycles without a history check. Keyed recursion keeps *one row per key* in the recursive state and combines new derivations with the existing row using the aggregate (`min`, `max`); a derivation is propagated to the next iteration only if it improves its key's value. The state is bounded by the number of keys, and the evaluation becomes a Bellman–Ford-style relaxation (or Dijkstra, with a priority-ordered frontier). Some SQL dialects expose this directly, e.g. a `USING KEY (...)` clause on a recursive CTE that replaces, rather than appends, rows with an existing key; Datalog systems express it as aggregation in recursion over a lattice.

#### Example

```sql
-- before: enumerate weighted paths from city 1, then aggregate (needs a cycle check)
WITH RECURSIVE p(node, cost, visited) AS (
  SELECT 1, 0, ARRAY[1]
  UNION ALL
  SELECT r.dst, p.cost + r.km, p.visited || r.dst FROM p JOIN road r ON r.src = p.node
  WHERE r.dst <> ALL(p.visited)
) SELECT node, MIN(cost) FROM p GROUP BY node;
```

```text
-- after: keyed recursion; state = { node -> min cost }
KeyedRecursiveUnion(key: node, combine: min(cost), emit next delta only on improvement)
  base:  {(1, 0)}
  step:  Δ ⋈ road ON road.src = Δ.node -> (road.dst, Δ.cost + road.km)
```

#### When it is valid

- The consumer observes only the aggregate per key; no other per-path values survive.
- The combine function is idempotent, commutative and associative, and the step is monotone with respect to it (`min` with `cost + km`, `km ≥ 0`). `sum`/`count` of paths are not idempotent and cannot be keyed this way.
- Termination of `min`-relaxation needs no negative cycles; with non-negative weights it converges within |V| iterations.
- Dropping the history check is sound for `min` with non-negative weights: some optimal walk is a simple path. For `max` (longest path) it is not: on cycles the optimum over walks is unbounded while the simple-path optimum is NP-hard to compute.

#### Pitfalls

- If the query also returns the path, keep a predecessor per key (a functional dependency on the winning derivation), and define tie-breaking to stay deterministic.
- Bag-semantics consumers (`count(*)` of paths) are a different query; do not key them.
