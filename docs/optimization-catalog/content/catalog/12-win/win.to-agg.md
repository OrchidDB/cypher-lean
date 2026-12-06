---
id: "win.to-agg"
title: "window → aggregate+join rewrites or vice versa"
---

Replace a partition-wide window with aggregation and, when needed, join back to preserve rows.

#### Example

```text
MAX(amount) OVER (PARTITION BY region) → MAX(amount) GROUP BY region then join to each original row
```

#### When it is valid

Require identical group membership, null-safe key equality and a whole-partition frame. Row-dependent frames need other treatment.
