---
id: "agg.reduce-functions"
title: "Reduce composite aggregate functions"
---

AVG/STDDEV/VAR/COVAR/REGR rewritten into SUM/COUNT/SUM-of-squares arithmetic with shared primitive aggregates.

#### Example

```sql
-- before
SELECT AVG(sal) FROM emp
-- after
Project(CAST(/($0, $1))) <- Aggregate(SUM(sal), COUNT(sal))
```
