---
id: "graph.edge-bind-elide"
title: "Skip binding unread edges"
---

Skip resolving a representative edge id (tensor lookup through m/dp/dm layers) when nothing reads the edge.

#### Example

```cypher
MATCH (a)-[:R]->(b) RETURN count(b)
-- Conditional Traverse with bind_relationship = false
```
