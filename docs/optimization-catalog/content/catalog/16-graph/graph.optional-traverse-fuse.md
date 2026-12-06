---
id: "graph.optional-traverse-fuse"
title: "Optional Conditional Traverse"
---

Fuse an Optional wrapper around a single-hop traverse fed by Argument into a null-padding traverse.

#### Example

```cypher
MATCH (a:A) OPTIONAL MATCH (a)-[e]->(b) RETURN a, b
-- before: Apply / Optional / Conditional Traverse / Argument
-- after:  Optional Conditional Traverse | (a)-[e]->(b) / Node By Label Scan
```
