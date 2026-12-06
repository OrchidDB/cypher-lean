---
id: "expr.case-simplify"
title: "CASE / COALESCE / NULLIF simplification and lifting"
---

Remove branches proved unreachable or replace a conditional with a simpler equivalent expression.

#### Example

```text
CASE WHEN TRUE THEN price ELSE 0 END → price
```

#### When it is valid

Preserve the resolved output type and NULL behavior. Do not introduce eager evaluation of a branch.
