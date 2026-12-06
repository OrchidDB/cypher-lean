---
id: "graph.varlength-prune"
title: "pruning var-length expand (distinct endpoints, BFS instead of DFS)"
---

Avoid constructing or expanding redundant paths when only distinct endpoints are observable.

#### Example

```cypher
MATCH (a)-[:KNOWS*1..4]->(b) RETURN DISTINCT b → endpoint-pruning expansion
```

#### When it is valid

Check lower and upper bounds, cycle and uniqueness semantics, and whether per-path bindings, counts or ordering can be observed.
