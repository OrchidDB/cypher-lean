---
id: "join.single-row-values"
title: "Join with single-row constant relation"
---

Join against a one-row VALUES replaced by projection/filter of constants over the other input.

#### Example

```sql
-- before
SELECT * FROM emp JOIN (VALUES (10)) AS v(d) ON emp.deptno = v.d
-- after
Project(emp.*, 10) <- Filter(deptno = 10) <- emp
```
