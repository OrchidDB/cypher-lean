---
id: "graph.qpp-boundary-predicates"
title: "QPP boundary predicate copying"
---

Copy predicates on QPP inner boundary nodes to the juxtaposed outer nodes (and move boundary-only predicates out of selective path patterns) so they can be solved before the traversal.

#### Example

```cypher
MATCH (a) ((n)-[r]->(m) WHERE n.p = 0)+ (b) RETURN *
=> MATCH (a) ((n)-[r]->(m) WHERE n.p = 0)+ (b) WHERE a.p = 0
```
