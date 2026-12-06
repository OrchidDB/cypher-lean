---
id: "subq.table-to-derived"
title: "Table subquery to derived-table join"
---

Rewrite non-flattenable IN/EXISTS into an outer join with a deduplicated derived table.

#### Example

```sql
-- before
SELECT a FROM t1 WHERE a IN (SELECT b FROM t2) OR c>0
-- after
SELECT a FROM t1 LEFT JOIN (SELECT DISTINCT b FROM t2) d ON t1.a=d.b
WHERE d.b IS NOT NULL OR c>0
```
