---
id: "subq.exists-semijoin"
title: "EXISTS / IN → semi-join"
---

A correlated `EXISTS (SELECT … WHERE inner.k = outer.k)` or `outer.k IN (SELECT inner.k …)`
in the WHERE clause is replaced by a semi-join: emit each outer row at most once if at least one
inner row matches. The subquery stops being a per-row nested evaluation and becomes an ordinary
join input, so the planner can pick hash/merge semi-join, reorder it with other joins, or flip it
into an inner join against the *distinct* inner keys (useful when the inner side is small and
should drive an index lookup into the outer table).

#### Example
```sql
-- before
SELECT c.id, c.name FROM customers c
WHERE EXISTS (SELECT 1 FROM orders o WHERE o.cust_id = c.id AND o.amount > 1000);
-- after  (⋉ = semi-join)
SELECT c.id, c.name FROM customers c
  SEMI JOIN orders o ON o.cust_id = c.id AND o.amount > 1000;
-- or, as a reorderable inner join
SELECT c.id, c.name FROM customers c
  JOIN (SELECT DISTINCT cust_id FROM orders WHERE amount > 1000) o ON o.cust_id = c.id;
```

#### When it is valid
- The EXISTS/IN predicate is a top-level conjunct of WHERE (or ON of an inner join), i.e. in a
  context where UNKNOWN and FALSE are treated the same. `x IN (subq)` is UNKNOWN rather than FALSE
  when x is NULL or the subquery yields NULLs; a semi-join treats both as "no match", which is
  only equivalent where UNKNOWN filters the row out.
- The correlation and the IN comparison must become the semi-join condition with the same
  comparison semantics (type coercion, collation).
- The inner-join form requires duplicate removal on the inner join keys (or a proven unique key);
  otherwise outer rows are multiplied (bag semantics).

#### Pitfalls
- EXISTS/IN under OR, under NOT, inside CASE, or in the SELECT list cannot become a plain
  semi-join. Those need a *mark join* (emit the outer row with a TRUE/FALSE/NULL marker) or
  a different rewrite; `NOT IN` in particular is the null-aware anti-join case.
- Correlation predicates buried under aggregation or LIMIT inside the subquery must be
  decorrelated first (see scalar/lateral decorrelation).

#### For a graph→SQL compiler
Cypher pattern predicates (`WHERE (a)-[:KNOWS]->(:Person {city:'Oslo'})`) and `EXISTS { MATCH … }`
compile to correlated EXISTS subqueries over edge and node tables; turning them into semi-joins is
what keeps such filters from running as per-row nested loops.
