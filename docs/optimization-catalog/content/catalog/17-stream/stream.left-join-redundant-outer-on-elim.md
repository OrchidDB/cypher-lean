---
id: "stream.left-join-redundant-outer-on-elim"
title: "Redundant outer-WHERE predicate elimination from LEFT JOIN ON"
---

Strips conjuncts from a `LEFT JOIN ... ON` clause that are already enforced by the outer `WHERE` filter and depend only on already-absorbed left-side tables (such as bind-parameter predicates `t0_0.nr = $1` copied into `ON` by batch `LeftJoinPushdown`). Proved exact (`evalLeftJoin_redundant_outer_where_eq`); unblocks Flink `LEFT JOIN` absorption in multi-branch optional queries like BSBM Q7.

#### Example

```sql
-- Before (redundant `p.nr = $1` inside ON blocks Flink absorption of review/person)
SELECT ... FROM product p
LEFT JOIN review r ON r.product = p.nr AND p.nr = $1
WHERE p.nr = $1;

-- After (clean static ON absorbed into Flink; `p.nr = $1` stays in residual WHERE)
SELECT ... FROM product p
LEFT JOIN review r ON r.product = p.nr;
```
