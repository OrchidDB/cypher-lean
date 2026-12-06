---
id: "cost.support-functions"
title: "Planner support functions"
---

Extensible per-function hooks for simplification, selectivity, cost, row count, index-condition derivation and window properties.

#### Example

```text
Planner calls a function's support hook to request a simplification, selectivity estimate, or index condition
```
