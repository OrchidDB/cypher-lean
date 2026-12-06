---
id: "access.index-extensions"
title: "Index extensions"
---

Treat a secondary index's implicit primary-key suffix as usable key parts for lookup, range, order and covering.

#### Example

```sql
-- PK(i1,i2), KEY k_d(d)
SELECT COUNT(*) FROM t WHERE i1=3 AND d='2000-01-01';
-- ref on k_d using (d, i1) -- 2 key parts
```
