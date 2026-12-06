---
id: "subq.uncorrelated-once"
title: "Evaluate uncorrelated subqueries once"
---

A subquery that references no columns of the enclosing query has the same result for every
outer row. The planner evaluates it once, as an *init-plan* that runs before (or lazily at first
use by) the main plan, and binds the result as a runtime parameter. A scalar subquery becomes one
value. `IN (subq)` becomes a hash set built once. `EXISTS (subq)` becomes a single boolean that,
when false, can short-circuit the whole branch. Because the value is a parameter, executors can
also use it for index range scans, partition pruning, or zone-map pruning at run time. If the
subquery is a constant expression (`(SELECT 1)`, `(SELECT 'x' FROM (VALUES(1)) v)`), it can be
folded at plan time.

#### Example
```sql
-- before
SELECT id FROM orders
WHERE amount > (SELECT AVG(amount) FROM orders WHERE ts >= DATE '2026-01-01');
```
```text
-- after
InitPlan $0: Aggregate AVG(amount) ← Scan orders [ts >= 2026-01-01]
Filter amount > $0 ← Scan orders
```

#### When it is valid
- The subquery has no outer references at any nesting depth. Watch for references hidden in
  nested subqueries or in LATERAL items.
- A scalar subquery must still raise an error if it returns more than one row, and must yield NULL
  if it returns none.
- The result must be independent of the outer row. For deterministic subqueries this is
  automatic. A subquery containing volatile functions (`random()`, sequence `nextval`) runs once
  instead of once per row, which is observable. Engines typically accept this for uncorrelated
  subqueries, but it is a semantic choice, not a free equivalence.

#### Pitfalls
- Eager evaluation can raise errors that the original plan would never hit. If the outer input is
  empty, or a cheaper conjunct (`flag AND x > (SELECT …)`) short-circuits, the per-row form never
  runs the subquery, so a "more than one row" or divide-by-zero error in it never fires. Lazy
  first-use evaluation avoids this.
- Plan caching: a cached plan must re-run the init-plan on each execution, never reuse its value.

#### For a graph→SQL compiler
Global aggregates computed in a preceding `WITH` (e.g. `MATCH (p:Person) WITH avg(p.age) AS a
MATCH (q:Person) WHERE q.age > a`) compile to a single-row derived table cross-joined in. The
planner can treat it like an uncorrelated scalar subquery and evaluate it once.
