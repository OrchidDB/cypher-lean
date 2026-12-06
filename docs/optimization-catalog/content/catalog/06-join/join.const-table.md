---
id: "join.const-table"
title: "Const-table extraction"
---

Read single-row tables (unique key = constant, or 0/1-row tables) at plan time and substitute their columns as constants.

#### Example

```sql
SELECT * FROM t1 JOIN t2 ON t2.x=t1.y WHERE t1.pk=7;
-- t1: const (read once); t2.x=<t1.y value> becomes a constant ref
```
