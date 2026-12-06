---
id: "cost.metadata"
title: "derived plan properties (uniqueness, FDs, row-count, predicates, collation) used by rules"
---

Compute facts such as keys, row estimates, filters and ordering for consumers in the optimizer.

#### Example

```text
Unique customer.id plus an FK proves at most one match on the customer side → expose join uniqueness to later rules
```

#### When it is valid

Separate guaranteed properties used for correctness from statistical estimates used for costing. Recompute facts after rewrites that invalidate them.
