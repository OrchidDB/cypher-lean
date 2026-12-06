---
id: "order.hints"
title: "user hints / fixed join order controls"
---

Use explicit planner directives to constrain or prefer a join order or access path.

#### Example

```text
Prefer (customers ⋈ orders) before joining items, using the engine's join-order hint
```

#### When it is valid

Hint semantics and strength are engine-specific. Unavailable or illegal alternatives may cause the hint to be ignored.
