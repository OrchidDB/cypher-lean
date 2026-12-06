---
id: "expr.null-simplify"
title: "NULL propagation and IS NULL folding"
---

This rewrite uses nullability to settle expressions at plan time. If a column is known to be
non-null, `c IS NULL` folds to `FALSE`, `c IS NOT NULL` folds to `TRUE`, and `COALESCE(c, d)` becomes
`c`. Literal NULLs propagate through strict (null-in, null-out) operators: `x + NULL → NULL`, and
`x = NULL` is UNKNOWN, so as a filter it rejects every row. Removing these tests saves per-row work.
It also turns `COALESCE(col, 0) > 100`, which is not sargable, into the sargable `col > 100`.

Nullability is a property of each plan node's output, not of the catalog column. It comes from NOT
NULL constraints, from primary keys, from filters below (`WHERE x > 0` implies `x IS NOT NULL`
above it) and from inner-join equalities. Outer joins remove it again.

#### Example
```sql
-- orders.customer_id and orders.amount are declared NOT NULL
-- before
SELECT o.id FROM orders o
WHERE o.customer_id IS NOT NULL AND COALESCE(o.amount, 0) > 100;
-- after
SELECT o.id FROM orders o WHERE o.amount > 100;
```

#### When it is valid
- The NOT NULL fact must hold at **this point in the plan**. A column on the null-supplying side
  of a LEFT/RIGHT/FULL join is nullable above the join even if the base column is NOT NULL. In
  `customers c LEFT JOIN orders o ON ...`, the test `o.amount IS NULL` must not fold to FALSE.
- The constraint must be enforced. Informational or unvalidated constraints are not enough.
- NULL propagation applies only to strict functions and operators. `COALESCE`, `IS [NOT] DISTINCT
  FROM`, `CONCAT` in some dialects, `CASE`, and `OR`/`AND` with a dominating operand (`NULL OR TRUE
  = TRUE`) are not strict.
- Folding `x = NULL` to "reject" is valid in filter context only. In a projection the result is
  NULL, not FALSE.

#### Pitfalls
- In dialects where the empty string is NULL, string functions need their own nullability rules.
- Aggregates over empty input (`SUM`, `MAX`) return NULL even when the argument is NOT NULL.
  Scalar subqueries do the same when they return no row.

#### For a graph→SQL compiler
`OPTIONAL MATCH` becomes a LEFT JOIN. Every variable bound inside it is nullable afterwards, even
when its properties are NOT NULL columns, so the compiler must track nullability per pattern
variable.
