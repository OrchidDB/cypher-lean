---
id: "graph.merge-specialize"
title: "MERGE specialization"
---

Rewrite generic Merge plans into specialised operators for relationship MERGE between bound nodes and MERGE on a uniquely-indexed node.

#### Example

```cypher
MATCH (a {id:1}), (b {id:2}) MERGE (a)-[r:R]->(b)
-- MergeInto(a)-[r:R]->(b) instead of Merge(ExpandInto(...))
```
