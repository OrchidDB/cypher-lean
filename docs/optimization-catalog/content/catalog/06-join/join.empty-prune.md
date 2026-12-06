---
id: "join.empty-prune"
title: "empty-relation propagation (joins/unions with provably empty inputs)"
---

Propagate a known-empty input through join types to remove work.

#### Example

```text
InnerJoin(orders, Empty) → Empty; LeftJoin(orders, Empty) → Project(orders, NULLs)
```

#### When it is valid

Check which inputs are preserved. For an outer join, retain the nullable output columns and their types.
