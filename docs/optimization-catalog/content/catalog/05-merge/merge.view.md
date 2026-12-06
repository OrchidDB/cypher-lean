---
id: "merge.view"
title: "view / derived-table merging (subquery flattening)"
---

Expand a view or derived table into its consumer so the optimizer sees its base inputs.

#### Example

```text
SELECT id FROM (SELECT id, region FROM orders) v WHERE region='east' → filter orders directly
```

#### When it is valid

Grouping, limits, volatility, and security barriers can prevent flattening or constrain which predicates may move.
