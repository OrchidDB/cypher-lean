---
id: "graph.ordered"
title: "order-preserving planning (ordered aggregation / provided order)"
---

Preserve order from graph access or traversal when it can serve a later sort, limit or aggregation.

#### Example

```cypher
MATCH (n:Person) WHERE n.age>=18 RETURN n.age ORDER BY n.age → consider an ordered range index seek
```

#### When it is valid

Only use order the operator guarantees with matching direction and null handling. Some expansions and joins destroy it.
