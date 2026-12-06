---
id: "merge.sql-function-inline"
title: "SQL function inlining"
---

Inline user-defined SQL scalar and table functions into the calling query so normal optimizations apply.

#### Example

```sql
CREATE FUNCTION f(int) RETURNS SETOF t LANGUAGE sql STABLE AS 'SELECT * FROM t WHERE k = $1';
SELECT * FROM f(3);  -- Index Scan on t (k = 3)
```
