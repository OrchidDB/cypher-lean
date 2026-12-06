---
id: "agg.distinct-shared-state"
title: "Shared distinct state across distinct aggregates"
---

Multiple DISTINCT aggregates over the same argument share one distinct MapView state.

#### Example

```sql
SELECT k, COUNT(DISTINCT u), COUNT(DISTINCT u) FILTER (WHERE flag), SUM(DISTINCT u) FROM T GROUP BY k
-- one MapView<u, counts> shared by all three
```
