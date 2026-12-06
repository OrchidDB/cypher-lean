---
id: "subq.sj-table-pullout"
title: "Semijoin table pullout"
---

Pull uniquely-matched (eq_ref) tables out of a semijoin nest into an ordinary inner join.

#### Example

```sql
-- t2.pk is PRIMARY KEY
SELECT * FROM t1 WHERE a IN (SELECT pk FROM t2);
-- => SELECT t1.* FROM t1 JOIN t2 ON t2.pk=t1.a
```
