---
id: "graph.delta-mxm"
title: "Delta-aware matrix multiply over MVCC layers"
---

Compute F·(m + dp − dm) without materializing the merged matrix.

#### Example

```text
Expand a frontier in a transaction with changed edges → incorporate base and delta adjacency layers into the sparse multiplication
```
