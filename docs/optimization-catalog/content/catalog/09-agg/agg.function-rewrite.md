---
id: "agg.function-rewrite"
title: "Aggregate function algebraic rewrite"
---

Rewrite aggregate functions into cheaper/shareable forms (AVG -> SUM/COUNT, SUM(x+C) -> SUM(x)+C*COUNT(x), LIST(x ORDER BY x) -> LIST_SORT(LIST(x))).

#### Example

```sql
-- before
SELECT avg(x), sum(x+1) FROM t
-- after
SELECT sum(x)/count(x), sum(x) + 1*count(x) FROM t
```
