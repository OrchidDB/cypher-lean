---
id: "agg.two-phase"
title: "local/global (partial/final) aggregation"
---

Combine partial aggregate states before the global aggregation to reduce intermediate transfer.

#### Example

```text
SUM(amount) by region → worker-local sums → shuffle by region → merge sums
```

#### When it is valid

Aggregates need a correct combine operation and state type. AVG requires sum and count, with final division after merging.
