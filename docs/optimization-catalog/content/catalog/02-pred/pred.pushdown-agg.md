---
id: "pred.pushdown-agg"
title: "filter on grouping keys pushed below aggregation (HAVING → WHERE)"
---

Move a filter on grouping keys ahead of aggregation to reduce the input.

#### Example

```text
GROUP BY region HAVING region='east' → WHERE region='east' GROUP BY region
```

#### When it is valid

The predicate must depend only on available group keys and be stable within each group. Check grouping sets that synthesize NULLs.
