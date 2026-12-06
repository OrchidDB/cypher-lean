---
id: "proj.expr-pushdown"
title: "push computed expressions to source / compute once below join"
---

Move computation to the input where its arguments are available, reducing repeated evaluation or network transfer.

#### Example

```text
Project(normalize(a.code)) over Join(a,b) → compute normalize(code) on a before the join
```

#### When it is valid

Ensure evaluation on rows that later disappear has no observable side effect. Handle NULL extension if crossing an outer join.
