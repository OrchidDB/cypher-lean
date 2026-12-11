---
id: "subq.limit1-to-minmax"
title: "Correlated LIMIT 1 scalar subquery to MIN/MAX rewrite"
---

Rewrites an ungrouped correlated scalar subquery containing `ORDER BY expr [ASC|DESC] LIMIT 1` (or an unordered `LIMIT 1`) by replacing the selected expression with `MIN(expr)` or `MAX(expr)` and stripping the `ORDER BY` and `LIMIT 1`. Once the `LIMIT 1` is removed, the subquery becomes a standard grouped aggregate that can be decorrelated into a `LEFT JOIN` against a grouped derived table, eliminating per-outer-row nested execution.

Turning a correlated `LIMIT 1` lookup into a set-oriented grouped join unlocks hash and merge joins as well as parallel execution. The trade-off is that `MIN`/`MAX` ignores `NULL`s, so the rewrite must be guarded when `NULL` values can sort first under the query's collation and null-ordering rules.

#### Example

```sql
-- before: correlated scalar subquery with ORDER BY ... LIMIT 1
SELECT c.id,
       (SELECT o.amount FROM orders o
        WHERE o.cust_id = c.id
        ORDER BY o.amount DESC LIMIT 1) AS max_amt
FROM customers c;

-- after: rewritten to MAX() and decorrelated into a grouped LEFT JOIN
SELECT c.id, d.max_amt
FROM customers c
LEFT JOIN (
  SELECT cust_id, MAX(amount) AS max_amt FROM orders GROUP BY cust_id
) d ON d.cust_id = c.id;
```

#### When it is valid

- The subquery must be ungrouped, have `LIMIT 1` with `OFFSET 0`, and project the same expression that appears in `ORDER BY expr ASC` (`MIN`) or `ORDER BY expr DESC` (`MAX`) (or have no `ORDER BY`, in which case any deterministic choice such as `ANY_VALUE`/`MIN` applies).
- `NULL` sorting semantics must match `MIN`/`MAX`: if `expr` is nullable and `ORDER BY` places `NULL`s first (e.g., `ASC NULLS FIRST`), `LIMIT 1` would return `NULL` whereas `MIN(expr)` skips `NULL`s and returns the smallest non-`NULL` value.
- The correlation predicate must be an equality (or decorrelatable key) without volatile functions or side effects.
