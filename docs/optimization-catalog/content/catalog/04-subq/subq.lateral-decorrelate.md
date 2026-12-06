---
id: "subq.lateral-decorrelate"
title: "LATERAL / APPLY decorrelation"
---

A dependent join (LATERAL, CROSS/OUTER APPLY, or any correlated subquery normalized into one)
evaluates its right side once per left row. Decorrelation rewrites it into a regular join whose
right side runs once over the whole input. The general method (Galindo-Legaria & Joshi, SIGMOD
2001, for Apply; Neumann & Kemper, BTW 2015, for arbitrary queries) works like this:

1. Compute D, the *distinct* values of the outer columns the right side references.
2. Push the dependent join with D down through the right side's operators until nothing
   depends on it. Selections and joins pass through. GROUP BY gains D's columns as extra keys.
   LIMIT/TOP-N becomes a ROW_NUMBER window partitioned by D. Set operations distribute over
   both branches.
3. Join the result back to the outer side on D's columns.

When the correlation is a simple equality, D can often be eliminated and the inner key used
directly.

#### Example
```sql
-- before: latest order per customer
SELECT c.id, x.id AS last_order FROM customers c
LEFT JOIN LATERAL (SELECT o.id FROM orders o WHERE o.cust_id = c.id
                   ORDER BY o.ts DESC LIMIT 1) x ON true;
-- after
SELECT c.id, x.id AS last_order FROM customers c
LEFT JOIN (SELECT id, cust_id,
                  ROW_NUMBER() OVER (PARTITION BY cust_id ORDER BY ts DESC) AS rn
           FROM orders) x ON x.cust_id = c.id AND x.rn = 1;
```

#### When it is valid
- Every operator on the right side has a push-through rule. Aggregates without GROUP BY return
  one row even on empty input, so after decorrelation they need the outer-join and
  empty-group fix-up (the COUNT bug). LIMIT/OFFSET need windowing.
- LEFT/OUTER APPLY becomes a LEFT JOIN, and CROSS APPLY/inner LATERAL becomes an inner join.
- The join back on D must use the comparison the correlation used. If the right side can match
  NULL outer values (e.g. `IS NOT DISTINCT FROM`, `COALESCE` in the correlation), the join back
  must be null-safe (`IS NOT DISTINCT FROM`).
- The right side is deterministic. Volatile or side-effecting expressions run once per distinct
  correlation value (or once overall) instead of once per outer row.

#### Pitfalls
- Ties in an ORDER BY … LIMIT make both forms nondeterministic. Tests comparing them need a
  total order.
- If D is nearly as large as the outer input and the inner has a good index on the correlation
  column, an index nested-loop (the original apply) can be cheaper. Decorrelation should be
  cost-based, or at least reversible.

#### For a graph→SQL compiler
OPTIONAL MATCH is naturally `LEFT JOIN LATERAL` (the optional pattern is correlated on the bound
variables), and `CALL { WITH x … }` is a LATERAL subquery. Decorrelating these into plain LEFT
JOINs against grouped or windowed derived tables lets the SQL engine use hash joins instead of
per-row probes.
