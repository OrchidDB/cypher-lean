---
id: "order.bushy"
title: "bushy tree exploration"
---

Search join trees that combine independently joined groups, which can shrink both sides before the final join.

#### Example

```text
((A ⋈ B) ⋈ C) ⋈ D → (A ⋈ B) ⋈ (C ⋈ D)
```

#### When it is valid

The grouping must be legal for the join types and dependency constraints. Costing should include both sides' intermediates.
