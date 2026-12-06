---
id: "graph.cartesian-index-seek"
title: "Feed Cartesian branch into an index/id seek"
---

Turn CP + cross-branch equality on an indexed property (or id()) into a per-row index/id seek of the other branch, cost-gated against a hash join.

#### Example

```cypher
UNWIND $rows AS e MATCH (p:L {k: e.x}) RETURN p
-- Node By Index Scan | (p:L) k = e.x
--   Unwind
```
