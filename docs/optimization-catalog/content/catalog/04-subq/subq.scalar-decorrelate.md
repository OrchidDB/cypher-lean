---
id: "subq.scalar-decorrelate"
title: "Correlated scalar/aggregate subquery → outer join + group"
---

A correlated scalar subquery that aggregates over rows matching the outer row (e.g. a per-customer
count or average) is replaced by a derived table that computes the aggregate for *all*
correlation values in one GROUP BY, then joins it back on the correlation key. One grouped pass
replaces one aggregation per outer row.

The rewrite was first proposed by Kim (TODS 1982). Its naive form, an inner join with the
grouped table, has the famous **COUNT bug** (identified by Ganski & Wong, SIGMOD 1987). An outer
row with no inner matches should see `COUNT(*) = 0`, but the inner join drops that row
entirely. The fix is a LEFT JOIN plus restoring the empty-input value of each aggregate.

#### Example
```sql
-- before
SELECT c.id FROM customers c
WHERE (SELECT COUNT(*) FROM orders o WHERE o.cust_id = c.id) < 3;
-- after
SELECT c.id FROM customers c
LEFT JOIN (SELECT cust_id, COUNT(*) AS n FROM orders GROUP BY cust_id) g
       ON g.cust_id = c.id
WHERE COALESCE(g.n, 0) < 3;
```

#### When it is valid
- The correlation predicates are equalities between inner columns and outer expressions, so they
  can become GROUP BY keys and join keys. Non-equality correlation (`o.ts < c.signup`) needs the
  general dependent-join technique (join the distinct outer values in *before* grouping).
- Use a LEFT JOIN (or prove every outer row has a group). Then fix up the empty-group value of
  each aggregate. SUM/MIN/MAX/AVG over an empty input are NULL, which the outer join already
  produces. COUNT(*) and COUNT(col) must become `COALESCE(n, 0)`, or COUNT over a non-null
  inner column.
- A non-aggregated scalar subquery must produce at most one row per outer row. Unless a unique
  key proves this, the plan must keep a runtime "more than one row" check (an enforce-single-row
  or `max1row` operator) to preserve the error.
- Inner join instead of LEFT is valid only if the predicate on the result rejects the empty-group
  value (e.g. `> (SELECT AVG…)`, where NULL makes the predicate UNKNOWN).

#### Pitfalls
- The COUNT bug also hides in expressions over aggregates: `(SELECT COUNT(*) + 1 …)` or
  `CASE WHEN COUNT(*) = 0 …` must be evaluated on the empty-group value, not on NULL.
- The correlation key must not be NULL-matched by mistake. `o.cust_id = c.id` never matches a
  NULL `c.id`, and the LEFT JOIN preserves that row with a count of 0, which is correct.

#### For a graph→SQL compiler
`COUNT { (c)-[:PLACED]->() }`, `size([(c)-->() | 1])`, and per-row aggregation in
`CALL { WITH c … }` all compile to correlated scalar subqueries. Emitting them as LEFT JOINs to a
grouped edge table with COALESCE on counts is the standard lowering.
