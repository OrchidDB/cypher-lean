---
id: "graph.matrix-traverse"
title: "algebraic / sparse-matrix traversal reordering (GraphBLAS)"
---

Expand a batch of active nodes through sparse adjacency operations to process edges together.

#### Example

```text
Active frontier F and adjacency A_KNOWS → propagate frontier via sparse F × A_KNOWS
```

#### When it is valid

Choose the semiring and edge representation to preserve required multiplicity and path properties. Boolean reachability alone loses path identity.
