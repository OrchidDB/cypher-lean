---
id: "join.self-join-to-aggregate"
title: "Self-join with inequality -> GROUP BY HAVING min<>max"
---

Replace a key self-join with one inequality, read under a duplicate-insensitive parent, by a single-scan aggregate.

#### Example

```text
Self-join on a.k=b.k AND a.x<>b.x, projecting DISTINCT a.k → GROUP BY k HAVING MIN(x)<>MAX(x)
```
