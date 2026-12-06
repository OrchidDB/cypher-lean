---
id: "merge.setop-flatten"
title: "flatten nested UNION / set-op trees"
---

Fold compatible set-operation trees into fewer plan levels.

#### Example

```text
(A UNION ALL B) UNION ALL C → Append(A,B,C)
```

#### When it is valid

Respect coercions, local LIMIT or ORDER BY, and bag versus set semantics. EXCEPT is order-sensitive.
