---
id: "subq.count-gt-zero-to-exists"
title: "COUNT(*) > 0 Subquery to EXISTS Semi-Join"
---

Rewrites a correlated scalar or `LATERAL` subquery that computes `COUNT(*)` and is tested exclusively against zero (`count > 0`, `count >= 1`, or negated `count = 0`) into an `EXISTS` (or `NOT EXISTS`) predicate, dropping the `COUNT(*)` aggregation and any `LATERAL` join wrapper. Once expressed as `EXISTS`, downstream subquery optimization can plan it as a short-circuiting semi-join (or anti-join) that stops on the first matching inner row.

Leaving a `COUNT(*) > 0` subquery to generic scalar-subquery decorrelation produces a `LEFT OUTER JOIN` against a grouped `GROUP BY` derived table. That forces a full scan and aggregation over all matching inner rows—even when the outer query is highly selective or each outer row has thousands of inner matches—whereas `EXISTS` only needs a single witness row per outer tuple.

#### Example
```sql
-- before: correlated LATERAL COUNT(*) tested only via > 0
SELECT c.id, c.name
FROM customers c
CROSS JOIN LATERAL (
  SELECT COUNT(*) AS cnt FROM orders o WHERE o.cust_id = c.id AND o.amount > 1000
) g
WHERE c.tier = 'gold' OR g.cnt > 0;

-- after: rewritten to EXISTS, eliminating the LATERAL join and COUNT(*) aggregation
SELECT c.id, c.name
FROM customers c
WHERE c.tier = 'gold'
   OR EXISTS (SELECT 1 FROM orders o WHERE o.cust_id = c.id AND o.amount > 1000);
```

#### When it is valid
- The subquery computes an ungrouped `COUNT(*)` (with no `GROUP BY`, `HAVING`, `LIMIT`, or `OFFSET` that alters whether the result is zero vs. positive), so `COUNT(*) > 0` is strictly equivalent to the inner relation being non-empty.
- The `COUNT(*)` alias is never projected in the outer `SELECT` list, `GROUP BY`, `ORDER BY`, or any expression other than `alias > 0` (or equivalent `>= 1` / `<> 0` existence tests); otherwise the exact count value is still needed.
- The inner subquery has no volatile side effects that depend on evaluating every matching row.

#### Pitfalls
- `COUNT(col) > 0` is **not** equivalent to `EXISTS (SELECT 1 FROM ...)` unless `col IS NOT NULL` is added to the inner `WHERE` clause, because `COUNT(col)` skips rows where `col` is `NULL`.
- If the subquery has a `GROUP BY` clause, `COUNT(*)` can return zero rows (evaluating to `NULL` as a scalar subquery) rather than `0`; the rewrite only applies to ungrouped scalar `COUNT(*)`.
- Inside a disjunction (`OR`), `EXISTS` cannot be turned into a plain `SEMI JOIN` without a mark join or union split, though even an unflattened `EXISTS` short-circuits on the first match via an index probe instead of scanning and grouping the entire inner table.

#### For a graph→SQL compiler
When Cypher `EXISTS { pattern }` appears inside a disjunction (`OR`) or complex boolean expression, lowering often emits a correlated `LATERAL (SELECT COUNT(*) ...)` checked via `> 0`. Rewriting that `LATERAL COUNT(*) > 0` back to `EXISTS` avoids decorrelating it into a full grouped `LEFT JOIN` over edge tables when the outer side is selective.
