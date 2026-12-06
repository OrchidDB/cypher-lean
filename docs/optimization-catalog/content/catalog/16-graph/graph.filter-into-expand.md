---
id: "graph.filter-into-expand"
title: "push predicates into expansions / traversals"
---

Test node or edge constraints during traversal, pruning invalid paths earlier.

#### Example

```cypher
MATCH (a)-[rs:KNOWS*1..4]->(b) WHERE all(r IN rs WHERE r.active) RETURN b → filter each expanded edge
```

#### When it is valid

The predicate must be safe at the point where the relevant variable is bound. A property of the finished path may require a final check.
