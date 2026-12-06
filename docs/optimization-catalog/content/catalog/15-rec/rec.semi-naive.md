---
id: "rec.semi-naive"
title: "Semi-naive (delta) evaluation"
---

Naive fixpoint evaluation recomputes the recursive step over the *entire* result so far on every iteration: `T(i+1) = base ∪ step(T(i))`. Every tuple found in iteration 1 is re-derived in iteration 2, 3, and so on, making the total work roughly quadratic in the number of iterations. Semi-naive evaluation applies the step only to the *delta*, the tuples that were new in the previous iteration, and adds the genuinely new results: `Δ(i+1) = step(Δ(i)) − T(i)`, `T(i+1) = T(i) ∪ Δ(i+1)`. Each derivation is then performed once. Bancilhon and Ramakrishnan (1986) analyzed this as the baseline strategy for Datalog.

SQL's `WITH RECURSIVE` is specified in exactly this shape: the recursive term reads only the *working table* (last iteration's output), not the accumulated result. An engine that evaluates a recursive CTE, a Datalog program or an iterative graph algorithm by re-joining everything is leaving this on the table.

#### Example

```sql
-- transitive closure of KNOWS from person 1
WITH RECURSIVE reach(id) AS (
  SELECT 1
  UNION
  SELECT k.dst FROM reach r JOIN knows k ON k.src = r.id   -- r = delta only
)
SELECT id FROM reach;
```

```text
naive:       iter i joins ALL of reach(0..i) with knows      -> Σ |reach(i)| · fanout
semi-naive:  iter i joins only Δ(i) (new ids) with knows      -> each id expanded once
```

#### When it is valid

- The step is *linear*: the recursive relation appears once in it. For non-linear rules (`tc(x,z) :- tc(x,y), tc(y,z)`) the delta rule must be expanded to `Δtc ⋈ tc ∪ tc ⋈ Δtc` (and the overlap handled) to stay complete.
- The step is monotone: no negation, `NOT EXISTS`, aggregation or `LIMIT` over the recursive relation inside the step. Non-monotone steps need stratification or different evaluation.
- Under set semantics (`UNION`), "new" means not already in the accumulated result. Under bag semantics (`UNION ALL`), every row produced by the step is new; the delta is simply the last iteration's output, and multiplicities match the derivation count.

#### Pitfalls

- Subtracting `T(i)` requires a hash/set of all prior results; for very large closures this set dominates memory. Engines that dedup only within an iteration do not get set semantics.
- Reordering or pushing operators into the step must preserve the delta-only read; a rewrite that references the CTE twice turns a linear recursion into a non-linear one.
