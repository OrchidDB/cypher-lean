---
id: "graph.anchor"
title: "choose starting point of a pattern (label scan vs index seek vs id seek)"
---

Start a pattern from the most selective available node access to reduce traversal fan-out.

#### Example

```cypher
MATCH (a:Person)-[:KNOWS]->(b:Person {id:7}) RETURN a → seek b and expand incoming KNOWS
```

#### When it is valid

Reorient the physical traversal while retaining Cypher direction, endpoint filters and path bindings.
