---
id: "graph.collect-distinct"
title: "Collect-distinct specialisation"
---

Use dedicated collect-distinct aggregators (incl. for node/relationship ids) and upgrade collect to collect(DISTINCT) when downstream use is order/duplicate-insensitive.

#### Example

```sql
WITH collect(n.x) AS xs MATCH (m) WHERE m.x IN xs
-- Aggregation(CollectDistinct(n.x))
```
