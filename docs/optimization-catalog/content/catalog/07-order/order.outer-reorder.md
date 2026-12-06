---
id: "order.outer-reorder"
title: "reordering across outer/semi/anti joins (associativity rules)"
---

Change outer-join order using specific identities that preserve null extension.

#### Example

```text
(A LEFT JOIN B ON p(A,B)) LEFT JOIN C ON q(A,C) → (A LEFT JOIN C ON q(A,C)) LEFT JOIN B ON p(A,B)
```

#### When it is valid

This example needs independent predicates on A with each nullable side. Check null-generating relations, dependencies and the identity in use.
