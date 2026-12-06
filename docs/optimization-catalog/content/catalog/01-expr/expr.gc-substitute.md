---
id: "expr.gc-substitute"
title: "Generated-column substitution"
---

Replace expressions matching an indexed generated column or functional index with that column so the index is usable.

#### Example

```sql
-- ALTER TABLE t ADD INDEX ((a+1))
SELECT * FROM t WHERE a+1 = 5;
-- => uses functional index on hidden gc column
```
