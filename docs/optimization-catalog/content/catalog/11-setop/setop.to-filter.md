---
id: "setop.to-filter"
title: "Set operation of same-source filters to a single filter"
---

UNION/INTERSECT/EXCEPT of Filters over the same input replaced by one Filter with OR/AND/AND NOT.

#### Example

```sql
-- before
SELECT mgr, comm FROM emp WHERE mgr = 12 UNION SELECT mgr, comm FROM emp WHERE comm = 5
-- after
SELECT DISTINCT mgr, comm FROM emp WHERE mgr = 12 OR comm = 5
```
