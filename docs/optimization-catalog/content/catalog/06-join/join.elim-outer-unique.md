---
id: "join.elim-outer-unique"
title: "LEFT JOIN elimination when inner side is unique on join key & unused"
---

Remove a LEFT JOIN whose right side can match at most once and whose columns are unused.

#### Example

```text
SELECT o.id FROM orders o LEFT JOIN customers c ON c.id=o.customer_id → SELECT id FROM orders
```

#### When it is valid

Right-side uniqueness bounds multiplicity. A match need not exist, and left key nullability is harmless.
