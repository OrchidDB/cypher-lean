---
id: "subq.notin-antijoin"
title: "NOT IN subquery → anti-join"
---

A `x NOT IN (SELECT y FROM ...)` filter normally cannot be rewritten to a plain anti-join because of SQL three-valued logic: if the subquery returns any `NULL`, `NOT IN` evaluates to `UNKNOWN` for every outer row and discards them all. When both `x` and `y` are proven non-nullable (via `NOT NULL` constraints, `IS NOT NULL` filters, or strict expressions), or when the engine provides a **null-aware anti-join (NAAJ)** operator that short-circuits to empty if the build side contains a `NULL` and rejects `NULL` probe keys, `NOT IN` can be rewritten into a hash or merge anti-join. This eliminates per-row nested-loop subquery execution and unlocks hash/sort join strategies and join reordering.

#### Example

```sql
-- before
SELECT c.id, c.name
FROM customers c
WHERE c.id NOT IN (SELECT o.cust_id FROM orders o);

-- after (valid when c.id and o.cust_id are NOT NULL, or via null-aware anti-join)
SELECT c.id, c.name
FROM customers c
ANTI JOIN orders o ON c.id = o.cust_id;
```

#### When it is valid

- **Plain anti-join**: both the outer key expression and the subquery output column are provably non-nullable, and the predicate is a top-level conjunct in `WHERE` (where `UNKNOWN` and `FALSE` both filter out the row).
- **Null-aware anti-join (NAAJ)**: valid even with nullable columns, provided the operator returns zero rows whenever the inner side yields any `NULL` (for uncorrelated `NOT IN`, or per correlation group) and filters out outer rows with `NULL` keys unless the inner side is empty.

#### Pitfalls

Rewriting nullable `NOT IN` to a standard anti-join is a classic SQL optimizer bug: if `orders.cust_id` contains even a single `NULL`, a standard anti-join still emits unmatched customers whereas SQL `NOT IN` must return zero rows.
