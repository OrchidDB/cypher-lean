---
id: "order.genetic"
title: "randomized / genetic search (GEQO) for large join counts"
---

Sample candidate join orders with a population-based search when exhaustive enumeration is expensive.

#### Example

```text
Join permutation population → score → combine or mutate → keep lower-cost legal candidates
```

#### When it is valid

The search depends on the cost model and may miss the global optimum. Ensure candidates obey join constraints.
