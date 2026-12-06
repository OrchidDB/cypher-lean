---
id: "mat.sink-coalesce"
title: "Multi-query sink coalescing"
---

Merge sinks of different queries over the same upstream plan by column union and disjunctive filter merging.

#### Example

```text
-- Q1: SELECT * FROM orders WHERE amount > 35;  Q2: ... WHERE amount >= 60
-- one Flink sink: filter(amount > 35)
-- residual Q1: SELECT ... FROM mat_0
-- residual Q2: SELECT ... FROM mat_0 WHERE amount >= 60
```
