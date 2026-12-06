---
id: "expr.cse"
title: "common sub-expression elimination within an operator"
---

Evaluate a repeated expression once per row and reuse its result.

#### Example

```text
Project(a*b AS x, a*b + tax) → Compute(v=a*b) → Project(v AS x, v+tax)
```

#### When it is valid

Preserve evaluation scope and error behavior. Volatile expressions can return a different value on each call.
