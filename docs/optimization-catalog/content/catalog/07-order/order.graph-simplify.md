---
id: "order.graph-simplify"
title: "Query graph simplification"
---

Greedily add ordering constraints (hyperedge widening) to cut the DP search space for large joins (Neumann 2009).

#### Example

```text
Join graph A—B—C with a large search space → impose a cost-guided ordering constraint before enumeration
```
