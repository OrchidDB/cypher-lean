---
id: "_subq"
title: "Subqueries & decorrelation"
---

A subquery in WHERE, SELECT, or a LATERAL item is, read literally, a nested loop: evaluate the
inner query once per outer row. The rewrites in this category turn that per-row evaluation into
set-oriented operators the join planner can reorder and execute with hash or merge algorithms:
EXISTS/IN become semi-joins, NOT EXISTS/NOT IN become (null-aware) anti-joins, correlated scalar and
aggregate subqueries become outer joins against grouped derived tables, and arbitrary dependent
joins (APPLY/LATERAL) are flattened by pushing the correlation down until it disappears
(Neumann & Kemper, BTW 2015). Magic-set decorrelation and per-value caching are the middle ground
when full flattening is impossible or too expensive.

Almost every bug in this area is a semantic one: the COUNT bug (empty groups that should produce
0), three-valued logic in NOT IN and ALL, scalar subqueries that must raise an error on more than
one row, and volatile functions whose evaluation count changes. Each entry spells out the exact
conditions. For a graph→SQL compiler this category matters a lot: pattern predicates,
`EXISTS { }`, `COUNT { }`, `CALL { }` subqueries, and OPTIONAL MATCH all naturally compile to
correlated subqueries or LATERAL joins.
