---
id: "expr.in-list"
title: "IN-list rewrites"
---

`x IN (v1, …, vn)` is shorthand for `x = v1 OR … OR x = vn`, and the best physical form depends on
`n`. A short list can expand to ORs or to several index seeks (one probe per value, merged). A
single-element list becomes `x = v1`. Long lists are better treated as a set: deduplicate the
constants and evaluate `x = ANY(array)` with a hash table or a sorted array and binary search,
which costs O(1) or O(log n) per row instead of O(n). A very long list, or one used as a join
filter, can become a VALUES relation joined to the table. The optimizer can then choose hash or
index nested-loop joins, and partition pruning sees the individual keys.

#### Example
```sql
-- before
SELECT id FROM orders WHERE customer_id IN (7, 3, 7, 12, 98);
-- after (a): hashed / sorted array probe
SELECT id FROM orders WHERE customer_id = ANY (ARRAY[3, 7, 12, 98]);
-- after (b): join against a deduplicated constant relation
SELECT o.id FROM orders o
JOIN (VALUES (3), (7), (12), (98)) AS k(v) ON o.customer_id = k.v;
```

#### When it is valid
- **Bag semantics.** `IN` never duplicates outer rows. An inner join to the list is correct only if
  the list values are distinct under the comparison's equality. Otherwise use a semi-join.
- All elements are coerced to one common comparison type first, and the hash function must agree
  with that type's equality. Under collations, `'a'` and `'A'` may be equal. Numerically `1` and
  `1.0` are equal. Choosing the type wrongly (for example comparing as text instead of numeric)
  silently changes results.
- NULL handling. `x IN (1, NULL)` is TRUE when `x = 1` and UNKNOWN otherwise, never FALSE. A hash
  probe must return UNKNOWN for a miss when the list contains NULL, and also when `x` is NULL. In
  filter context both just reject the row.
- **`NOT IN`** is the dangerous case. A single NULL in the list makes `x NOT IN (...)` never TRUE,
  so a filter returns no rows. A list-to-anti-join rewrite must be null-aware. See
  `subq.notexists-antijoin`.

#### Pitfalls
- Expanding a large IN into ORs makes planning and estimation slow. Cap the expansion.
- For non-constant list elements (columns, parameters), deduplication and sorting move to run time,
  and the elements must be deterministic.
- Estimators should use per-value statistics (most-common values) rather than `n × 1/NDV`.
