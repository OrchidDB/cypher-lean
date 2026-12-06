---
id: "rec.pred-pushdown"
title: "Predicate pushdown into recursion"
---

A filter applied to the output of a recursive CTE can be pushed into the base case — and, where it still holds for every derived row, into the recursive step — so the recursion never generates rows the filter would discard. Three kinds of predicate are pushable:

- *Invariant* predicates: they test a column the step copies unchanged (e.g. the start node `src` of every path). Pushing into the base case is enough; the step preserves them.
- *Anti-monotone* predicates: once false for a row, false for every row derived from it (`depth <= 3` with depth incremented each step, `cost <= 100` with non-negative weights). They may be pushed into the step as pruning.
- *Per-edge* predicates: conditions every edge of the path must satisfy (`all(r IN relationships(p) WHERE r.since >= 2020)`), pushed into the edge scan of the step.

#### Example

```sql
-- view: all-pairs closure; query wants paths from person 1 of length <= 3
WITH RECURSIVE tc(src, dst, depth) AS (
  SELECT src, dst, 1 FROM knows
  UNION ALL
  SELECT tc.src, k.dst, tc.depth + 1 FROM tc JOIN knows k ON k.src = tc.dst
) SELECT dst FROM tc WHERE src = 1 AND depth <= 3;
-- after: src = 1 into the base case (src is invariant); depth bound into the step
WITH RECURSIVE tc(src, dst, depth) AS (
  SELECT src, dst, 1 FROM knows WHERE src = 1
  UNION ALL
  SELECT tc.src, k.dst, tc.depth + 1 FROM tc JOIN knows k ON k.src = tc.dst WHERE tc.depth < 3
) SELECT dst FROM tc;
```

The original never terminates on a cyclic `knows` graph; the rewritten one does.

#### When it is valid

- Invariance must be checked syntactically on the step: the column is projected from the recursive reference without change. `dst = 1` is *not* invariant here (the step replaces `dst`), so it may filter the output but cannot be pushed into the base case; see `rec.direction` and `rec.magic-sets`.
- Anti-monotone pruning requires that the predicate's argument can only move in one direction: `depth + 1`, or sums of non-negative weights. With possibly negative weights `cost <= 100` is not anti-monotone.
- Under bag semantics the multiplicity of each surviving row is unchanged because every derivation of it passes the predicate at every step; under set semantics the same holds trivially.

#### Pitfalls

- Pushing a non-invariant filter into the base case silently drops paths that would have reached a qualifying row later.
- When the pushed bound is the only thing that makes a `UNION ALL` recursion terminate, the planner should still push it even when it looks unselective.

#### For a graph→SQL compiler

`MATCH (a:Person {id: 1})-[:KNOWS*1..3]->(b)` should be lowered with the anchor predicate in the base case and the upper bound in the step from the start, rather than as a generic closure filtered afterwards.
