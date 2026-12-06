---
id: "subq.sj-dupsweedout"
title: "Duplicate Weedout"
---

Execute a semijoin as an inner join and remove duplicates afterwards by outer row IDs in a temporary table.

#### Example

```text
-- EXPLAIN: Start temporary ... End temporary
-> Remove duplicate t1 rows using temporary table (weedout)
   -> Nested loop inner join ...
```
