---
id: "proj.late-mat"
title: "late materialization (fetch wide columns after filter/limit/join)"
---

Carry keys or row references through selective operators and fetch wide values only for survivors.

#### Example

```text
Scan(id, score, payload) → TopN(10) becomes Scan(id, score) → TopN(10) → Fetch(payload by row id)
```

#### When it is valid

References must identify the original rows in the same snapshot. Preserve rank, duplicate counts and ties.
