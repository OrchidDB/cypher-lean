---
id: "agg.groupby-reduce"
title: "remove redundant GROUP BY keys via functional dependencies / keys"
---

Drop grouping columns functionally determined by a smaller key.

#### Example

```text
GROUP BY customer.id, customer.region → group by customer.id when it determines region
```

#### When it is valid

The dependency must hold in the aggregate input after joins and null extension. Any required output value must still be available.
