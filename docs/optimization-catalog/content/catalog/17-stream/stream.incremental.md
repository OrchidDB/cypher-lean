---
id: "stream.incremental"
title: "Incremental view maintenance (delta rules)"
---

Incremental view maintenance (IVM) computes the change to a query's result from the change to its inputs, instead of recomputing. Modelling relations as bags with signed multiplicities (a changelog of +1/-1 rows, sometimes called Z-sets), each operator has a delta rule: selection and projection are linear, `Δσ(R) = σ(ΔR)`; union adds deltas; join is bilinear, `Δ(R ⋈ S) = ΔR ⋈ S + R ⋈ ΔS + ΔR ⋈ ΔS`, which requires state for R and S; SUM and COUNT are invertible and update an accumulator, while MIN/MAX are not invertible under deletion and need the full multiset per group. A continuous SQL query is exactly this: every streaming operator is the delta rule of its relational counterpart, and its state is whatever the rule needs to remember.

Optimizing IVM means choosing plans whose deltas are cheap: applying changes one at a time against current state folds the ΔR ⋈ ΔS term into the other two, insert-only inputs avoid retraction handling, invertible aggregates avoid storing values, and rules such as `stream.window-agg` or `stream.temporal-join` exist precisely because their deltas allow dropping state.

#### Example
```sql
-- continuous query (a materialized view kept up to date)
SELECT c.region, SUM(o.amount) FROM orders o JOIN customers c ON o.cust_id = c.id
GROUP BY c.region;
```
```text
Δorders  (+I o)      -> probe customers state -> +(region, amount) -> SUM acc += amount -> -U/+U
Δcustomers (+U c)    -> probe orders state    -> -(old region, amt) +(new region, amt) per order
state: orders by cust_id, customers by id, one SUM accumulator per region
```

#### When it is valid
- Delta rules are exact for bag semantics with retractions only if every operator handles negative multiplicities; non-invertible aggregates need full state.
- Non-deterministic functions break incrementality: the retraction must carry the same value as the original insertion.
- Outer joins and DISTINCT require extra counts (null-padding and duplicate counters) to emit correct deltas.

#### For a graph→SQL compiler
Variable-length paths compile to recursive queries, whose incremental maintenance under deletion needs counting or delete-and-rederive (DRed) style algorithms rather than the simple per-operator rules.
