---
id: "agg.pullup"
title: "aggregate pull-up above join"
---

Move aggregation above a join or other operator when doing so makes the input to aggregation smaller.

#### Example

```text
Aggregate SUM(amount) by customer_id then join selected customers → join orders to selected customers before aggregating
```

#### When it is valid

For this example the other input is unique on customer_id and the join is inner. Preserve grouping identity, missing matches and multiplicity in other cases.
