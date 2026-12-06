---
id: "graph.expand-order"
title: "order of expansions / traversal direction choice"
---

Choose the order of legal pattern expansions to reduce the number of partial bindings.

#### Example

```cypher
MATCH (a)-[:KNOWS]->(b)-[:WORKS_AT]->(c {id:7}) RETURN a → bind c, expand incoming WORKS_AT first
```

#### When it is valid

Check dependencies and optional-pattern boundaries. Retain relationship uniqueness and original bindings.
