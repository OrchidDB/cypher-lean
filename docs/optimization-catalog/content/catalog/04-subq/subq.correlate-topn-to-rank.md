---
id: "subq.correlate-topn-to-rank"
title: "Correlated ORDER BY/LIMIT subquery to Rank"
---

Rewrite correlated top-N subqueries into a partitioned Rank before decorrelation.

#### Example

```sql
SELECT state, name FROM (SELECT DISTINCT state FROM cities) s,
  LATERAL (SELECT name, pop FROM cities WHERE state = s.state ORDER BY pop DESC LIMIT 3)
-- Rank(ROW_NUMBER, rankRange=[1,3], partitionBy=[state], orderBy=[pop DESC])
```
