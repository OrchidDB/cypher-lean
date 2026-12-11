---
id: "expr.coalesce-nonnull"
title: "`COALESCE()` / `ROW(...) IS [NOT] NULL` short-circuiting via non-nullable inputs"
---

When an argument of `COALESCE(a, b, c)` is provably non-null at that point in the plan, every argument after it is unreachable and can be dropped; if the first argument is non-null, the entire `COALESCE` collapses to `a`. Similarly, SQL's `ROW(a, b, ...) IS NULL` is true only when every field is null, and `ROW(a, b, ...) IS NOT NULL` is true only when every field is non-null—so a single provably non-null field immediately folds `ROW(...) IS NULL` to `FALSE`, and non-null fields can be pruned from `ROW(...) IS NOT NULL`.

Eliminating unreachable fallback expressions removes per-row branching and avoids evaluating expensive subexpressions or reading columns only referenced in dead branches. Collapsing `COALESCE(col, 0)` to `col` also exposes the raw column to index range bounds, partition pruning, and join-key matching.

#### Example

```sql
-- orders.total and orders.currency are NOT NULL; orders.discount is nullable
-- before
SELECT COALESCE(discount, total, 0) AS eff_amt
FROM orders
WHERE ROW(discount, currency) IS NOT NULL
  AND COALESCE(total, 0) > 100;

-- after
SELECT COALESCE(discount, total) AS eff_amt
FROM orders
WHERE discount IS NOT NULL
  AND total > 100;
```

#### When it is valid

- Non-nullability must hold at **that plan node**, not merely on the base table schema; columns from the null-producing side of an outer join become nullable above the join.
- `COALESCE` short-circuiting must preserve the output data type (inserting a cast if the pruned trailing arguments originally widened the common result type).
- Because `COALESCE` short-circuits left-to-right, dropping unreachable trailing arguments cannot change error behavior (e.g., division by zero in a dead fallback), though any preceding nullable arguments must remain intact.
- For `ROW(...) IS [NOT] NULL`, follow SQL's composite-null semantics: `ROW(NULL, 1) IS NULL` is `FALSE` and `ROW(NULL, 1) IS NOT NULL` is `FALSE`, so only `IS NULL` can fold to `FALSE` on a single non-null field, while `IS NOT NULL` simplifies by dropping non-null fields and keeping the nullable ones.
