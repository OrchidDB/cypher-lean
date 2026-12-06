---
id: "subq.mark-join"
title: "Mark-join sub-query unnesting"
---

IN/EXISTS/SOME converted into LEFT MARK joins carrying a 3-valued marker, later simplified to semi/anti joins.

#### Example

```text
x IN (SELECT y FROM rhs) → MarkJoin with TRUE, FALSE, or UNKNOWN marker
```
