---
id: "expr.arith-simplify"
title: "arithmetic identities, comparison rearrangement (`x+1>5 ⇒ x>4`), date-arith simplification"
---

Normalize arithmetic to put the filtered column on its own, exposing an indexable comparison.

#### Example

```text
WHERE x + 1 > 5 → WHERE x > 4
```

#### When it is valid

Check the type, overflow, rounding and division rules before moving constants.
