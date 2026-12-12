---
id: stream.same-param-eq-transitivity
title: "3VL-Exact Same-Parameter Equality Transitivity"
category: 17-stream
kind: logical-rewrite
---

## Summary
When two distinct columns are equated to the exact same bind parameter (`a = $k AND b = $k`), replaces the second binding with the implied join equality `a = b`. This is 3VL-exact (both equalities holding implies neither side is `NULL` and `a = b`), turning non-equi cross-joins and multi-key `TopN` partitions (e.g. BSBM Q5 `po.nr = $1 AND pfp2.product = $1`) into single-key equi-joins.

## Transformation
```sql
-- Before (30T-row cross-join, 2-column TopN partition (__dp_0, __dp_1))
WHERE po.nr = $1 AND pfp2.product = $1

-- After (equi-join po.nr = pfp2.product, 1-column TopN partition (__dp_0))
WHERE po.nr = $1 AND po.nr = pfp2.product
```

## Formal Proof
- `CypherLean/Materialize/FlinkPlanOpt.lean`: `same_param_eq_transitivity` (zero `sorry`).

## Implementation
- `CypherLean/Materialize/Split.lean`: `inferSameParamEqualities`.
