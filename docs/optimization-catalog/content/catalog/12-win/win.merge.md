---
id: "win.merge"
title: "merge windows with compatible partition/order specs; share sorts"
---

Evaluate compatible window functions together to share partitioning and ordering.

#### Example

```text
SUM(amount) OVER w and MAX(amount) OVER w → one Window node for w
```

#### When it is valid

The definitions must be execution-compatible, and one function cannot consume the other's result at the same stage.
