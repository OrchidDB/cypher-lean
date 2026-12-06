---
id: "pred.pushdown-cte"
title: "predicate push into (non-recursive) CTE / view"
---

Restrict a CTE producer or its inlined copies using filters from consumers.

#### Example

```text
Shared CTE used with id=7 and id=9 → producer WHERE id IN (7,9), with each consumer retaining its filter
```

#### When it is valid

Every consumer must still see all rows it needs. A consumer without a restriction can prevent pruning.
