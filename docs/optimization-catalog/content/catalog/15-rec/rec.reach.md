---
id: "rec.reach"
title: "Reachability instead of path enumeration"
---

A Cypher variable-length pattern, lowered literally, enumerates *trails*: each distinct trail from the anchor produces a row, and the number of trails in a dense or cyclic graph is exponential in the length bound. When the query only observes *which nodes* are reached, the planner can instead compute a reachability closure over node ids with set semantics: each node is visited and expanded once, so the cost is linear in the edges of the reachable subgraph.

#### Example

```cypher
MATCH (a:Person {id: 1})-[:KNOWS*1..]->(b) RETURN DISTINCT b.id
```

```sql
-- before: trail enumeration, one row per path, edge-id history for relationship uniqueness
WITH RECURSIVE p(node, edges) AS (
  SELECT k.dst, ARRAY[k.id] FROM knows k WHERE k.src = 1
  UNION ALL
  SELECT k.dst, p.edges || k.id FROM p JOIN knows k ON k.src = p.node
  WHERE k.id <> ALL(p.edges)
) SELECT DISTINCT node FROM p;
-- after: node-set closure, set semantics, no history
WITH RECURSIVE r(node) AS (
  SELECT dst FROM knows WHERE src = 1
  UNION
  SELECT k.dst FROM r JOIN knows k ON k.src = r.node
) SELECT node FROM r;
```

#### When it is valid

- The consumer is insensitive to path multiplicity and path content: `DISTINCT b`, `EXISTS`/pattern predicates, `count(DISTINCT b)`, `min`/`max`/`collect(DISTINCT ...)` of `b`. Plain `RETURN b`, `count(*)`, or anything using `p`, `relationships(p)` or `length(p)` needs the paths.
- For a directed edge relation, non-anchor endpoints reachable by a walk are reachable by a shortest path, and a positive return to the anchor can use a shortest directed cycle. This gives the same endpoint set for minimum lengths 0 and 1. With a minimum length ≥ 2 the rewrite can lose the required length distinction: with edges `a→b` and `b→a`, `(a)-[*3..]->(b)` matches the walk a→b→a→b, but no trail of length ≥ 3 exists. Such patterns keep the trail check (or a hybrid).
- An upper bound `*1..k` stays correct if the closure tracks BFS depth and stops at k: the shortest walk within k hops is simple.
- Per-relationship predicates (type, property filters on every hop) are fine: they define a subgraph and the argument above applies to it.

#### Pitfalls

- An undirected walk can go out and back on one relationship. For a positive lower bound this can spuriously include the anchor even at minimum length 1. Use a separate correctness check for that case.
- Grouping keys from the anchor (`RETURN a, collect(DISTINCT b)`) need per-anchor closures: carry the anchor id as an invariant column.
