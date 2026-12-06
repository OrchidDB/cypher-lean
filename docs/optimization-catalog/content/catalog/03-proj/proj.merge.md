---
id: "proj.merge"
title: "merge adjacent projections, remove identity projections"
---

Fuse adjacent projections by substituting the lower aliases into the upper expressions.

#### Example

```text
Project(x+1) over Project(x=price*qty) → Project(price*qty+1)
```

#### When it is valid

Preserve bindings, types and evaluation count for nondeterministic or expensive expressions.
