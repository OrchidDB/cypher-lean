---
id: "merge.cte-reuse"
title: "share one materialized CTE among multiple references"
---

Evaluate a common CTE once and give multiple consumers access to its rows.

#### Example

```text
CTE(x) used by two joins → Materialize(x) with two readers
```

#### When it is valid

The consumers must be entitled to see the same evaluation. Account for buffering and lost consumer-specific pushdown.
