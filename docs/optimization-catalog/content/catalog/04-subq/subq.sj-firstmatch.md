---
id: "subq.sj-firstmatch"
title: "FirstMatch semijoin"
---

Run a semijoin as a nested-loop join that skips to the next outer row after the first inner match.

#### Example

```sql
SELECT * FROM t1 WHERE a IN (SELECT b FROM t2);
-- EXPLAIN: t2 ... FirstMatch(t1)
```
