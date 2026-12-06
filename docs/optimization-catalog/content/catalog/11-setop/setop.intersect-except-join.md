---
id: "setop.intersect-except-join"
title: "INTERSECT/EXCEPT → semi/anti-join or aggregate rewrite"
---

Express distinct set membership through semi and anti joins so the planner can use join algorithms.

#### Example

```text
A INTERSECT B → DISTINCT A rows with a null-safe match in B; A EXCEPT B → DISTINCT A rows without one
```

#### When it is valid

Use set-operation NULL equality across all columns. ALL variants need occurrence counts, not just membership.
