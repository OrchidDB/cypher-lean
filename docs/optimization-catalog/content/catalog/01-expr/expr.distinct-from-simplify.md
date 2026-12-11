---
id: "expr.distinct-from-simplify"
title: "`IS [NOT] DISTINCT FROM` simplification"
---

`IS [NOT] DISTINCT FROM` provides null-safe equality (`NULL` equals `NULL` and differs from any non-null value), which typically prevents standard index seeks, hash-join equi-join keys, and selectivity estimators that expect `=` or `<>`. When one operand is a literal `NULL`, `x IS DISTINCT FROM NULL` simplifies to `x IS NOT NULL` and `x IS NOT DISTINCT FROM NULL` simplifies to `x IS NULL`. When both operands are provably non-null, `x IS NOT DISTINCT FROM y` simplifies to `x = y` and `x IS DISTINCT FROM y` simplifies to `x <> y`.

Lowering null-safe comparisons to ordinary `=`, `<>`, or `IS [NOT] NULL` unlocks B-tree index range scans, hash and merge equi-joins, equivalence-class propagation, and standard histogram selectivity estimation.

#### Example

```sql
-- orders.customer_id and customers.id are NOT NULL; orders.promo_code is nullable
-- before
SELECT o.id
FROM orders o
JOIN customers c ON o.customer_id IS NOT DISTINCT FROM c.id
WHERE o.promo_code IS DISTINCT FROM NULL;

-- after
SELECT o.id
FROM orders o
JOIN customers c ON o.customer_id = c.id
WHERE o.promo_code IS NOT NULL;
```

#### When it is valid

- Rewriting `x IS [NOT] DISTINCT FROM NULL` to `x IS [NOT] NULL` is always valid for scalar expressions.
- Rewriting `x IS [NOT] DISTINCT FROM y` to `x = y` / `x <> y` requires **both** `x` and `y` to be provably non-null at that point in the plan (accounting for outer joins, nullable expressions, and empty-input aggregates).
- If only one side is non-null (say `y` is a non-null constant `'US'`), `x IS NOT DISTINCT FROM 'US'` still equals `x = 'US'` in a `WHERE` filter (where `UNKNOWN` and `FALSE` both reject rows), but `x IS DISTINCT FROM 'US'` does **not** equal `x <> 'US'` because `NULL` rows must be kept (`x <> 'US' OR x IS NULL`).
- For composite/row types, both sides must be non-null **and** have no nullable fields; otherwise `ROW(1, NULL) = ROW(1, NULL)` yields `UNKNOWN` whereas `IS NOT DISTINCT FROM` yields `TRUE`.
