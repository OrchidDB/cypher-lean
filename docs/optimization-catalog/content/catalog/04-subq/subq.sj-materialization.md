---
id: "subq.sj-materialization"
title: "Semijoin materialization"
---

Materialize the subquery into a deduplicated, indexed temp table, then scan it or look it up from the outer query.

#### Example

```text
-> Nested loop inner join
   -> Table scan on t1
   -> Single-row index lookup on <subquery2> using <auto_distinct_key> (b=t1.a)
       -> Materialize with deduplication
           -> Table scan on t2
```
