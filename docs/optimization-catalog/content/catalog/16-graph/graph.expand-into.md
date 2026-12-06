---
id: "graph.expand-into"
title: "Expand(Into) / closing a cycle with a check instead of a join"
---

Probe relationships between two already bound nodes instead of expanding one full adjacency list and filtering the other endpoint.

#### Example

```cypher
MATCH (a:Person {id:1}), (b:Person {id:2}) MATCH (a)-[r:KNOWS]->(b) RETURN r → Expand(Into)
```

#### When it is valid

Respect edge direction, types, and parallel relationships. If r is returned, emit all matching bindings.
