---
id: "access.row-group-reorder"
title: "Row-group reordering/pruning for LIMIT and ORDER BY"
---

Scan row groups in min/max order of the sort column and prune those that cannot contribute to a LIMIT.

#### Example

```text
ORDER BY score DESC LIMIT 10 → scan groups with highest maximum score first, skipping groups below the cutoff
```
