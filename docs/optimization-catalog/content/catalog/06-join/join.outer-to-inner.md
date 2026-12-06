---
id: "join.outer-to-inner"
title: "outer join simplification via null-rejecting predicates"
---

Use a null-rejecting WHERE condition to show that unmatched outer rows cannot survive.

#### Example

```text
a LEFT JOIN b ON a.k=b.k WHERE b.price>0 → a INNER JOIN b ON a.k=b.k WHERE b.price>0
```

#### When it is valid

Evaluate the condition with the nullable side set to NULL. A condition such as b.price IS NULL preserves unmatched rows.
