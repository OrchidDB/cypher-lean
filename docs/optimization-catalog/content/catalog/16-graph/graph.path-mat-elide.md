---
id: "graph.path-mat-elide"
title: "Skip var-length path materialization"
---

Do not build the Path value of a variable-length traversal when the path/relationship-list alias is unread.

#### Example

```cypher
MATCH (a)-[:R*2..3]->(b) RETURN b.id
-- CondVarLenTraverse emit_path = false
```
