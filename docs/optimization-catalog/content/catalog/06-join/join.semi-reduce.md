---
id: "join.semi-reduce"
title: "semi-join reduction / join → semi-join when only existence is needed"
---

Use a semi-join or an equivalent key filter before a larger join to drop rows that cannot participate.

#### Example

```text
Join(orders, selected_customers) → SemiFilter(orders, selected_customer_ids) → original Join
```

#### When it is valid

A prefilter must never exclude a true match. Be careful about removing preserved rows from outer joins.
