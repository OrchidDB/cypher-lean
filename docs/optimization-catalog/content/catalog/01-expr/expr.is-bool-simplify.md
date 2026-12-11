---
id: "expr.is-bool-simplify"
title: "`IS [NOT] TRUE/FALSE/UNKNOWN` simplification"
---

SQL's boolean test predicates—`p IS TRUE`, `p IS FALSE`, `p IS NOT TRUE`, `p IS NOT FALSE`, and `p IS [NOT] UNKNOWN`—convert three-valued logic (`TRUE`, `FALSE`, `UNKNOWN`) into a two-valued boolean result. Wrapping a comparison such as `(status = 'open') IS TRUE` or `(amount > 100) IS NOT FALSE` hides the underlying comparison from index matching, equivalence-class inference, and conjunct splitting.

When `p` is provably non-null (or when the expression is in a `WHERE`/`HAVING` filter where `UNKNOWN` is already treated like `FALSE`), these wrappers can be stripped: `p IS TRUE` becomes `p`, `p IS FALSE` becomes `NOT p`, `p IS UNKNOWN` folds to `FALSE`, and `p IS NOT UNKNOWN` folds to `TRUE`. Removing the wrapper restores sargability and lets downstream boolean simplification rules fire.

#### Example

```sql
-- orders.is_priority is NOT NULL; orders.total is NOT NULL
-- before
SELECT id
FROM orders
WHERE (total > 100) IS TRUE
  AND is_priority IS NOT FALSE;

-- after
SELECT id
FROM orders
WHERE total > 100
  AND is_priority;
```

#### When it is valid

- In **filter context** (`WHERE`, `HAVING`, `JOIN ON` where `UNKNOWN` rejects rows), `p IS TRUE` is equivalent to `p` even if `p` can be `NULL`—and `p IS FALSE` is equivalent to `NOT p` even if `p` can be `NULL`.
- In **value/projection context** (or under `NOT`, `OR`, `CASE`), stripping `IS TRUE` or `IS FALSE` requires `p` to be provably non-null; otherwise `NULL IS TRUE` returns `FALSE` whereas bare `NULL` returns `NULL`.
- Simplifying `p IS NOT FALSE` to `p` or `p IS NOT TRUE` to `NOT p` **always** requires `p` to be provably non-null, even in filter context, because `NULL IS NOT FALSE` is `TRUE` (keeps the row) while bare `NULL` rejects the row.
- `p IS UNKNOWN` folds to `FALSE` (and `p IS NOT UNKNOWN` to `TRUE`) only when `p` is provably non-null.
