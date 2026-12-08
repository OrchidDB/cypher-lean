---
id: "stream.or-join-to-union"
title: "Streaming OR-predicate join to parallel UNION ALL equi-joins"
---

Splits an `O(N^2)` non-equi `a.k1 = b.k1 OR a.k2 = b.k2` streaming join (which forces `parallelism=1` nested-loop in Flink) into two disjoint parallel hash-partitioned equi-joins. Proved unconditionally bag-equivalent (`orJoin_split_perm`); measured **12.02×** faster on live Apache Flink 2.2.1 (`2910 ms → 242 ms`).

#### Example

```sql
SELECT l.id, r.id FROM left_or AS l JOIN right_or AS r ON l.k1 = r.k1
UNION ALL
SELECT l.id, r.id FROM left_or AS l JOIN right_or AS r ON l.k2 = r.k2
WHERE l.k1 <> r.k1 OR l.k1 IS NULL OR r.k1 IS NULL;
```
