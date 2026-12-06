---
id: "pred.security-barrier"
title: "Security-barrier-aware pushdown"
---

Limit predicate pushdown/reordering across security boundaries to leakproof expressions.

#### Example

```text
SecurityBarrier(Filter(secret_policy, rows)) with outer unknown_function(x) → keep the outer filter above the barrier
```
