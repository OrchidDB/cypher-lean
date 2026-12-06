---
id: "agg.scalar-aggregate-merge"
title: "Sibling scalar-aggregate merging"
---

Merge sibling uncorrelated scalar aggregate subqueries over the same tables into one scan with per-aggregate FILTERs.

#### Example

```sql
-- TPC-DS q9
SELECT CASE WHEN (SELECT count(*) FROM ss WHERE q BETWEEN 1 AND 20) > 1 ... (x15)
-- after: one scan of ss with 15 FILTERed aggregates
```
