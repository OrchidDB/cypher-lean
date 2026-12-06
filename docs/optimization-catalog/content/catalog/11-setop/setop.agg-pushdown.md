---
id: "setop.agg-pushdown"
title: "push aggregate/limit/projection into union branches"
---

Aggregate union branches early and combine the resulting states.

#### Example

```text
SUM(amount) over A UNION ALL B → SUM(A.amount), SUM(B.amount) → combine
```

#### When it is valid

Require mergeable state and preserve empty-input and duplicate semantics. Cross-branch DISTINCT needs deduplication.
