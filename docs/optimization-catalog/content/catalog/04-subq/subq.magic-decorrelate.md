---
id: "subq.magic-decorrelate"
title: "Magic-set decorrelation"
---

Plain decorrelation of an aggregate subquery computes the aggregate for *every* group of the
inner table, then joins. If the outer query is selective, most of those groups are thrown away.
Magic decorrelation (Seshadri, Pirahesh & Leung, ICDE 1996) first computes the *magic set*, the
distinct correlation values the outer query actually produces after its own filters. It
semi-joins that set into the subquery before grouping, so the inner side only aggregates the
groups that will be used. The same "distinct outer bindings" set D is the core of general
dependent-join unnesting. Magic decorrelation keeps D explicitly when it is selective instead of
optimizing it away.

#### Example
```sql
-- before
SELECT e.name FROM emp e
WHERE e.city = 'Oslo'
  AND e.salary > (SELECT AVG(x.salary) FROM emp x WHERE x.dept = e.dept);
-- after
WITH m AS (SELECT DISTINCT dept FROM emp WHERE city = 'Oslo'),          -- magic set
     a AS (SELECT x.dept, AVG(x.salary) AS av
           FROM emp x JOIN m ON x.dept = m.dept GROUP BY x.dept)
SELECT e.name FROM emp e JOIN a ON a.dept = e.dept
WHERE e.city = 'Oslo' AND e.salary > a.av;
```

#### When it is valid
- The magic set must contain every correlation value any surviving outer row can present. It is
  derived from the outer block *with exactly the predicates that are applied before the
  subquery predicate*, never from predicates that depend on the subquery's result.
- Restricting the inner side by a semi-join on the correlation key must not change any group's
  contents. This holds when the correlation is an equality on the grouping key. With
  non-equality correlation, the magic set is joined with the inner side on the correlation
  predicate and grouped by the magic columns.
- Empty-group semantics still apply. Use an outer join plus a COUNT fix-up when the aggregate's
  empty value matters (the COUNT bug). In the example, an inner join is fine because a NULL AVG
  makes the comparison UNKNOWN.

#### Pitfalls
- The outer block is evaluated (at least partially) twice: once to build the magic set and once
  for the final join. Materializing it once and reusing it avoids that. Either way, the rewrite
  only pays off when the magic set is much smaller than the inner table's group count, which is
  a cost decision.
- Correlation through nullable columns: a NULL correlation value never matches `=`. Keep it out
  of the magic set, or use null-safe comparison consistently.

#### For a graph→SQL compiler
Multi-hop patterns with per-node aggregates (`MATCH (p:Person {city:'Oslo'}) … COUNT { (p)-[:KNOWS]->() }`)
benefit directly. The bound start nodes form the magic set, so the edge-table aggregation only
touches their adjacency.
