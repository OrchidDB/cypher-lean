---
id: "subq.corr-in-lateral"
title: "Correlated IN / ANY pull-up to LATERAL semi-join"
---

A correlated `IN` or `= ANY` subquery whose inner query references outer columns cannot always be turned directly into an uncorrelated semi-join (for example, when the subquery contains `LIMIT`, `OFFSET`, or complex correlation). Pulling the subquery up into a `LATERAL` semi-join converts the scalar filter into an explicit join node where the inner branch receives the outer row as a parameter and stops as soon as one matching row is found. This exposes the subquery to join planning—allowing index nested-loop lookups, memoization, and outer-side predicate pushdown—while preserving exact `IN`/`ANY` semantics and avoiding duplicate outer rows.

#### Example

```sql
-- before
SELECT c.id, c.name
FROM customers c
WHERE c.last_item_id IN (
  SELECT o.item_id FROM orders o
  WHERE o.cust_id = c.id
  ORDER BY o.created_at DESC LIMIT 5
);

-- after
SELECT c.id, c.name
FROM customers c
SEMI JOIN LATERAL (
  SELECT o.item_id FROM orders o
  WHERE o.cust_id = c.id
  ORDER BY o.created_at DESC LIMIT 5
) top_o ON c.last_item_id = top_o.item_id;
```

#### When it is valid

- The `IN` / `= ANY` predicate is a top-level conjunct in `WHERE` (or an inner-join `ON` clause) where `UNKNOWN` and `FALSE` both discard the outer row.
- The `LATERAL` inner query does not contain volatile functions whose per-row evaluation count would change under short-circuiting.
- Comparison types and collations between the left-hand expression and the subquery's output column are preserved in the semi-join condition.
