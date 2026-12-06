---
id: "setop.merge"
title: "merge adjacent set operations; pull common filters/projections out of branches"
---

Combine adjacent set operations into one compatible operator.

#### Example

```text
(A INTERSECT B) INTERSECT C → one three-input INTERSECT
```

#### When it is valid

Check ALL versus DISTINCT, coercion and branch-local limits. EXCEPT cannot be treated as commutative.
