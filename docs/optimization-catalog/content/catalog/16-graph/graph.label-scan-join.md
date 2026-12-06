---
id: "graph.label-scan-join"
title: "Label check via hash join with label scan"
---

Solve a residual HasLabels predicate by NodeHashJoin with a NodeByLabelScan instead of filtering row by row.

#### Example

```text
NodeHashJoin(b)
  Expand(a)-->(b) <- ...
  NodeByLabelScan(b:Rare)
```
