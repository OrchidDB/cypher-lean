---
id: "cost.framework"
title: "optimizer framework (Volcano/Cascades memo, rule-based heuristic phases, fixpoint passes)"
---

Use rule phases and/or a search over equivalent plans to propose and rank alternatives.

#### Example

```text
Normalize filters → enumerate join and access alternatives → choose the cheapest legal plan for required ordering
```

#### When it is valid

Maintain equivalence and physical traits. A heuristic search or inaccurate estimate may miss the observed fastest plan.
