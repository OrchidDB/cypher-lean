---
id: "access.derived-keys"
title: "Auto-indexes on materialized derived tables"
---

Generate candidate indexes on materialized derived tables / CTEs for the equi-join columns and keep the used ones.

#### Example

```sql
SELECT * FROM t1 JOIN (SELECT k, SUM(v) s FROM t2 GROUP BY k) d ON d.k=t1.k;
-> Index lookup on d using <auto_key0> (k=t1.k)
```
