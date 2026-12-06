---
id: "graph.shortest-path"
title: "shortest-path planning (bidirectional BFS, filter-aware)"
---

Use a shortest-path operator, often with bidirectional search when both endpoints are bound, to avoid enumerating longer paths.

#### Example

```cypher
MATCH p=shortestPath((a)-[:KNOWS*]->(b)) RETURN p → shortest-path search from bound endpoints
```

#### When it is valid

Preserve path constraints, all-shortest versus one-shortest semantics, and the treatment of equal endpoints.
