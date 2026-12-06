---
id: "setop.union-streaming"
title: "Streaming UNION ALL"
---

Execute UNION ALL as an append of streams without materializing into a temporary table.

#### Example

```sql
SELECT * FROM t1 UNION DISTINCT SELECT * FROM t2 UNION ALL SELECT * FROM t3;
-> Append
   -> Stream results -> Union materialize with deduplication (t1,t2)
   -> Stream results -> Table scan on t3
```
