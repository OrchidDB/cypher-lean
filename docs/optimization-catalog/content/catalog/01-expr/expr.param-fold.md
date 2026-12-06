---
id: "expr.param-fold"
title: "plan-time folding of parameters / stable functions (`now()`), prepared-statement custom vs generic plans"
---

Specialize a plan using a value known at planning time so constant folding and access-path selection can use it.

#### Example

```text
WHERE ($1 IS NULL OR region = $1), bind 'west' → WHERE region = 'west'
```

#### When it is valid

A specialized plan can only be reused for bindings for which the simplification holds.
