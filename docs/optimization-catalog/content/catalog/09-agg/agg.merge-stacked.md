---
id: "agg.merge-stacked"
title: "Merge stacked aggregates"
---

Aggregate over Aggregate collapsed into one when the outer keys are a subset and functions roll up (SUM of SUM, MIN of MIN).

#### Example

```sql
-- before
SELECT deptno, SUM(s) FROM (SELECT deptno, job, SUM(sal) s FROM emp GROUP BY deptno, job) GROUP BY deptno
-- after
Aggregate(group {deptno}, SUM(sal))
```
