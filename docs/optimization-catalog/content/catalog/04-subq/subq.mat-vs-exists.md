---
id: "subq.mat-vs-exists"
title: "Subquery materialization vs IN-to-EXISTS"
---

Cost-based choice between materializing an IN subquery once and running it per outer row as a correlated EXISTS.

#### Example

```sql
SELECT a, a IN (SELECT b FROM t2) FROM t1;
-- chooses <materialize> + hash lookup if t1 is large
```
