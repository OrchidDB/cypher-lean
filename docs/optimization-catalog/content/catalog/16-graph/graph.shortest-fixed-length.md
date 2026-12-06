---
id: "graph.shortest-fixed-length"
title: "Fixed-length shortest-path elimination"
---

Drop shortest-path selectors/algorithms when the pattern is of fixed length.

#### Example

```cypher
MATCH ALL SHORTEST (a)-[r:R]->(b) RETURN *
=> MATCH (a)-[r:R]->(b) RETURN *
```
