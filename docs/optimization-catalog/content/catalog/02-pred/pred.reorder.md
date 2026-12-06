---
id: "pred.reorder"
title: "reorder conjuncts by selectivity/cost (incl. adaptive filter reordering at runtime)"
---

Evaluate cheap or selective conjuncts earlier to reduce expensive per-row work.

#### Example

```text
Filter(starts_with(code,'A') AND expensive_match(payload)) → test prefix first
```

#### When it is valid

Maintain the engine's evaluation guarantees for errors, side effects and volatile expressions.
