---
id: "expr.monotonic"
title: "monotonic-function / order-preserving expression reasoning"
---

Use a known order-preserving mapping to transfer ordering or derive a useful range.

#### Example

```text
ORDER BY CAST(smallint_key AS BIGINT) → read index on smallint_key in order
```

#### When it is valid

Check monotonicity over the input domain, NULL ordering, direction, and whether ties matter.
