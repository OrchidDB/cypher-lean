---
id: "graph.into-vs-all-heuristic"
title: "Expand(Into) vs Expand(All) cardinality heuristic"
---

Annotate VarExpand/Repeat/StatefulShortestPath Into plans to avoid them when the source has more than one row (prevents CartesianProduct+Into explosions under overestimation).

#### Example

```cypher
MATCH (a:A)-[r:R*]->(b:B)
-- avoided: VarExpand(Into) <- CartesianProduct(scan a, scan b)
-- chosen:  Filter(b:B) <- VarExpand(All) <- NodeByLabelScan(a:A)
```
