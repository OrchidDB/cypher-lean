---
id: "agg.eager"
title: "aggregate pushdown below join (eager / partial pre-aggregation)"
---

Partially aggregate before a join to reduce input volume and join work.

#### Example

```text
SUM(o.amount) by c.region → SUM(amount) by o.customer_id → join customers → SUM(partial) by c.region
```

#### When it is valid

The partial states must combine correctly and account for join multiplicity, missing matches and aggregate empty-input semantics.
