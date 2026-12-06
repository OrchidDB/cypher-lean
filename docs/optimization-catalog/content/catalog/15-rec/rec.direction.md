---
id: "rec.direction"
title: "Forward, backward or bidirectional recursion"
---

A path pattern can be evaluated from either end. If the selective binding is on the *target* (`(a)-[:KNOWS*]->(b {id: 1})`), seeding the recursion from the source side means exploring from every candidate `a` and filtering at the end; seeding from `b` and following edges backwards touches only the nodes that can reach `b`. When both ends are bound (reachability tests, shortest paths), a bidirectional search expands from both sides and stops when the frontiers meet: with branching factor d and distance k, roughly 2·d^(k/2) instead of d^k nodes. The optimizer picks the direction (or a split point) from anchor selectivity and in-/out-degree statistics.

Reversing direction is also what turns a non-invariant binding into an invariant one, so predicate pushdown into the base case becomes valid (see `rec.pred-pushdown`).

#### Example

```cypher
MATCH (a:Person)-[:KNOWS*1..]->(b:Person {id: 1}) RETURN DISTINCT a.id
```

```sql
-- before: forward from all persons, filter on the end node
WITH RECURSIVE f(src, node) AS (
  SELECT src, dst FROM knows UNION SELECT f.src, k.dst FROM f JOIN knows k ON k.src = f.node
) SELECT DISTINCT src FROM f WHERE node = 1;
-- after: backward from the bound end, using an index on knows(dst)
WITH RECURSIVE b(node) AS (
  SELECT src FROM knows WHERE dst = 1 UNION SELECT k.src FROM b JOIN knows k ON k.dst = b.node
) SELECT node FROM b;
```

#### When it is valid

- A path read backwards uses the same relationships, so trail semantics, length bounds and per-relationship predicates are preserved unchanged.
- If the path itself is returned, its node/relationship order must be reversed on output.
- Order-dependent path predicates must be rewritten for the new direction: "timestamps strictly increase along the path" becomes "strictly decrease" when traversing backwards; accumulated values with non-commutative operations may not be reversible at all.
- Bidirectional enumeration of *all* paths (not just reachability or shortest) must combine half-paths with a join on the meeting node and re-check relationship uniqueness across the two halves.

#### Pitfalls

- Backward expansion needs an index (or adjacency) on the target column; without it the direction flip trades a filter for a scan per step.
- Degree skew is directional: following `FOLLOWS` backwards from a celebrity is far more expensive than forwards.
