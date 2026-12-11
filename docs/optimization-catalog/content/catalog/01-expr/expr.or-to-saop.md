---
id: "expr.or-to-saop"
title: "`OR`-of-equalities to `= ANY(ARRAY[...])` / `IN (...)`"
---

Disjunctions of equality predicates against the same expression—such as `status = 'a' OR status = 'b' OR status = 'c'`—are common in generated SQL and ORM queries. Left as an `OR` tree, they often defeat single-index range scans (forcing a sequential scan or expensive bitmap-OR index combination) and incur linear branching overhead per row.

This rewrite collapses matching equality disjuncts on the same left-hand expression into a single scalar array/set membership predicate: `status = ANY(ARRAY['a', 'b', 'c'])` (or `status IN ('a', 'b', 'c')`). The unified form lets an index scan perform ordered multi-point seeks in a single pass, enables hash-set lookup for large constant lists, and improves selectivity estimation by avoiding double-counting across overlapping `OR` branches.

#### Example

```sql
-- schema: orders(id PK, customer_id, total), index ix_cust(customer_id)
-- before
SELECT id, total
FROM orders
WHERE customer_id = 101 OR customer_id = 205 OR customer_id = 309;

-- after
SELECT id, total
FROM orders
WHERE customer_id = ANY(ARRAY[101, 205, 309]);
```

#### When it is valid

- Every merged disjunct must use the same equality operator (same type semantics and collation) against the exact same deterministic, side-effect-free expression `e`.
- Volatile expressions (e.g., `random() = 0.1 OR random() = 0.2`) must not be merged because the rewrite evaluates `e` once instead of once per disjunct.
- Right-hand operands must coerce to a common element type without changing comparison behavior (e.g., preserving numeric precision or string collation).
- Partial merging is valid when an `OR` list mixes equalities on `e` with other predicates: `e = 1 OR e = 2 OR other` rewrites to `e = ANY(ARRAY[1, 2]) OR other`.
- In filter context, constant `NULL` operands (`e = 1 OR e = NULL`) behave identically to `e = ANY(ARRAY[1, NULL])`; in projection context, confirm that three-valued `UNKNOWN` propagation matches.
