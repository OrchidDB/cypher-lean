---
id: "graph.qpp-to-varexpand"
title: "Quantified path pattern to VarExpand"
---

Rewrite Repeat(Trail/Walk/Acyclic) plans for single-relationship QPPs whose inner variables are not needed into the cheaper VarExpand (enabling pruning var-expand).

#### Example

```text
.repeat((a) ((n)-[r]->(m))+ (b))
.|.filter(isRepeatTrailUnique(r))
.|.expandAll((n)-[r]->(m))
.|.argument(n)
=> .expandAll((a)-[r*]->(b))
```
