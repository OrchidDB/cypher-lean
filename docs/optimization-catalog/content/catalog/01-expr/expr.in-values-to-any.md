---
id: "expr.in-values-to-any"
title: "`IN (VALUES ...)` to `= ANY(ARRAY[...])`"
---

Queries written with `col IN (VALUES (v1), (v2), ...)` are often parsed as a semi-join against an inline `VALUES` scan rather than a scalar array predicate. As a semi-join, the planner may fail to derive single-column selectivity from MCV/histogram statistics or may miss multi-seek B-tree index scans on `col`. Rewriting a single-column constant `IN (VALUES ...)` into `col = ANY(ARRAY[v1, v2, ...])` (or an equivalent scalar `IN` list) collapses the subquery into a single filter expression on the base scan.

Once expressed as a scalar array comparison, the optimizer can estimate selectivity accurately against column statistics, push the predicate directly into index seeks or storage-layer pruning, and avoid building a hash table or nested-loop semi-join over a small constant set.

#### Example

```sql
-- before
SELECT id, total
FROM orders
WHERE status IN (VALUES ('paid'), ('shipped'), ('delivered'));

-- after
SELECT id, total
FROM orders
WHERE status = ANY(ARRAY['paid', 'shipped', 'delivered']);
```

#### When it is valid

- The `VALUES` clause must be a single-column list of constant (or parameter/side-effect-free scalar) expressions with no `ORDER BY`, `LIMIT`, or volatile functions.
- The element types must coerce cleanly to a common array element type matching the comparison operator's semantics with `col`.
- `NULL` elements inside `VALUES` must preserve SQL three-valued logic (`col = ANY(ARRAY[1, NULL])` evaluates to `TRUE` for `1` and `UNKNOWN` otherwise, matching `IN`), and an empty list must evaluate to `FALSE`.
- For very large `VALUES` lists (thousands of rows), keeping a hash semi-join may be faster than repeated index probes or linear array scanning, so planners typically apply a size threshold or cost check.
