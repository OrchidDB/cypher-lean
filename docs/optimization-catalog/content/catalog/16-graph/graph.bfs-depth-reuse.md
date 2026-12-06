---
id: "graph.bfs-depth-reuse"
title: "BFS depth reuse"
---

Reuse the depth emitted by a BFS var-length expand to replace min(length(path)) aggregations and remove sorts / aggregations made redundant by BFS order.

#### Example

```cypher
MATCH (a {id:1})-[*1..3]->(b) RETURN b, min(length(p)) AS d ORDER BY d
-- BFSPruningVarExpand(..., depth) ; Aggregation and Sort removed
```
