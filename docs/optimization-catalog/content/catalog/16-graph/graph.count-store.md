---
id: "graph.count-store"
title: "counts from statistics store (node/rel counts by label/type)"
---

Answer a supported graph count from maintained metadata without scanning nodes or edges.

#### Example

```cypher
MATCH (n:Person) RETURN count(n) → label count lookup
```

#### When it is valid

Metadata must describe the exact label/type pattern and transactional snapshot. Extra predicates or unsupported label combinations require traversal.
