---
id: "subq.sj-loosescan"
title: "LooseScan semijoin"
---

Drive a semijoin from distinct key values of an index on the subquery table (or dedup the inner side), then inner-join.

#### Example

```sql
SELECT * FROM t1 WHERE a IN (SELECT k FROM t2);  -- idx on t2.k
-- t2: Using index; LooseScan
```
