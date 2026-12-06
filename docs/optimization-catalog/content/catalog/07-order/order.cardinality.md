---
id: "order.cardinality"
title: "cardinality estimation drives ordering (histograms, NDV, FK-aware estimates)"
---

Estimate input and intermediate row counts to rank join orders and access paths.

#### Example

```text
If filtered B ⋈ C is estimated at 20 rows, compare it as the first join against A ⋈ B at 20,000 rows
```

#### When it is valid

Estimation error affects performance. Enforce join legality independently and account for skew, correlation and stale statistics.
