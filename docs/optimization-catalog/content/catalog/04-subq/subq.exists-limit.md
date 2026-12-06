---
id: "subq.exists-limit"
title: "Simplify EXISTS bodies; stop at first match"
---

EXISTS only asks whether the subquery returns at least one row. Inside it, the SELECT list,
ORDER BY, DISTINCT, and `LIMIT n` for n ≥ 1 cannot change the answer, so the optimizer strips
them. That leaves a bare filter/join that can be turned into a semi-join, and drops sorts and
dedups that would otherwise run per probe. Execution then stops at the first qualifying inner row
for each outer row, which a semi-join (or a nested loop with early exit) does naturally.

#### Example
```sql
-- before
SELECT c.id FROM customers c
WHERE EXISTS (SELECT DISTINCT o.ts FROM orders o
              WHERE o.cust_id = c.id ORDER BY o.ts DESC LIMIT 5);
-- after
SELECT c.id FROM customers c
WHERE EXISTS (SELECT 1 FROM orders o WHERE o.cust_id = c.id);   -- → semi-join
```

#### When it is valid
- `LIMIT n` is removable only for a constant n ≥ 1. `LIMIT 0` makes EXISTS FALSE, and a
  parameterized limit needs a runtime check.
- OFFSET is **not** removable. `OFFSET k` asks whether more than k rows exist.
- GROUP BY without HAVING can be dropped: some group exists iff some input row exists. HAVING
  cannot be dropped.
- Window functions in the SELECT list can be dropped. A filter on a window result (in a derived
  table or QUALIFY) cannot.
- SELECT-list expressions are irrelevant by the standard. Dropping one can also remove a
  runtime error it would have raised, which is the intended semantics.

#### Pitfalls
- An aggregate *without* GROUP BY always returns exactly one row, so
  `EXISTS (SELECT COUNT(*) FROM orders WHERE …)` is always TRUE. Stripping the aggregate as
  "irrelevant select list" turns it into a real existence test, which is a bug. Recognize it
  instead and fold the predicate to TRUE.
- Set operations inside EXISTS (UNION ALL, UNION) can drop their dedup, but INTERSECT/EXCEPT must
  keep their semantics.

#### For a graph→SQL compiler
Compilers often emit `LIMIT 1` inside generated existence subqueries for pattern predicates as a
safety bound. This rewrite ensures that the bound doesn't prevent semi-join conversion.
