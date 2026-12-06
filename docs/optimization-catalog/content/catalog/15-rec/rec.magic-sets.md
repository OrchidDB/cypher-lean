---
id: "rec.magic-sets"
title: "Magic sets: seeding recursion from bindings"
---

When a query binds an argument of a recursive relation that the recursion does *not* carry unchanged, plain predicate pushdown cannot help. Magic sets (Bancilhon, Maier, Sagiv & Ullman, 1986) rewrite the program so it computes only the facts *relevant* to the binding: a separate "magic" relation collects every value the bound argument can take while answering the query, starting from the constant, and the original rules are guarded by membership in it. The effect is top-down, goal-directed evaluation executed bottom-up, so semi-naive evaluation still applies. Without it, the engine computes the full closure (all pairs) and filters at the end.

#### Example

```sql
-- step prepends an edge: tc(x, y) :- knows(x, z), tc(z, y)  -> src changes every step
WITH RECURSIVE tc(src, dst) AS (
  SELECT src, dst FROM knows
  UNION
  SELECT k.src, tc.dst FROM knows k JOIN tc ON tc.src = k.dst
) SELECT dst FROM tc WHERE src = 1;
-- after: magic(x) = values of src needed to answer src = 1
WITH RECURSIVE magic(x) AS (
  SELECT 1 UNION SELECT k.dst FROM magic m JOIN knows k ON k.src = m.x
), tc(src, dst) AS (
  SELECT src, dst FROM knows WHERE src IN (SELECT x FROM magic)
  UNION
  SELECT k.src, tc.dst FROM knows k JOIN tc ON tc.src = k.dst
  WHERE k.src IN (SELECT x FROM magic)
) SELECT dst FROM tc WHERE src = 1;
```

`tc` is now restricted to rows whose `src` is reachable from 1 instead of all pairs. (For this simple linear case, reversing the step to append edges and pushing `src = 1`, per `rec.pred-pushdown`, is even cheaper; magic sets is the general mechanism that also covers non-linear and mutually recursive rules.)

#### When it is valid

- Defined and proved for Datalog under set semantics; the rewritten program yields the same answers for the bound query. In SQL that means `UNION` recursion.
- Under bag semantics (`UNION ALL`) the multiplicity of an answer is preserved only if every derivation of it uses only facts the magic guard admits; that holds when the guard is derived from the same join path, as above, but must be argued per rewrite.
- Negation and aggregation in the recursion: the rewrite can break stratification. It is safe when negated or aggregated relations are fully computed in a lower stratum.
- The binding must be a constant or a set of values known before the recursion runs (parameters, or values from a non-recursive outer relation).

#### Pitfalls

- Magic sets pays off only if the magic relation is much smaller than the domain; for a binding that reaches most of the graph it adds a second recursion for nothing.
- The choice of which arguments are "bound" (the adornment, or sideways information passing order) changes the program and its cost.
