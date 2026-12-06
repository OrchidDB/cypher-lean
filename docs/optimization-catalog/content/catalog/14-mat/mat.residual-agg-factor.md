---
id: "mat.residual-agg-factor"
title: "Residual aggregate factoring into sinks"
---

Factor aggregate parts of the residual query (LEFT JOIN aggregates, scalar aggregate subqueries, grouped derived tables, LATERAL top-1) into their own continuously maintained sinks.

#### Example

```text
Shared stable SUM(amount) by customer → maintain it once and roll it up in each residual query
```
