---
id: "agg.filter-extract"
title: "aggregate FILTER clause rewrites / conditional aggregation"
---

Expose aggregate restrictions for earlier filtering or convert conditional aggregate arguments into explicit filters.

#### Example

```text
SUM(CASE WHEN paid THEN amount END) → SUM(amount) FILTER (WHERE paid)
```

#### When it is valid

The skipped branch must contribute no value. A filter cannot move to the input if another aggregate or group existence depends on those rows.
