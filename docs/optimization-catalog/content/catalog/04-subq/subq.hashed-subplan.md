---
id: "subq.hashed-subplan"
title: "Hashed subplan"
---

Uncorrelated IN/NOT IN subquery materialized once into a hash table with NULL-aware probing, instead of per-row rescans.

#### Example

```sql
SELECT * FROM a WHERE x NOT IN (SELECT y FROM b);
 Filter: (NOT (hashed SubPlan 1))
```
