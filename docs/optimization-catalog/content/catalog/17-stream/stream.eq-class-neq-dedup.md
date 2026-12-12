---
id: stream.eq-class-neq-dedup
title: "Equivalence-Class Join Inequality Deduplication"
category: 17-stream
kind: logical-rewrite
---

## Summary
Eliminates redundant cross-side `<>` predicates in `streamJoin` `ON` clauses using column equivalence classes established by upstream inner joins (e.g. in multi-hop Cypher self-joins where `l.nr = l.__t1_product` is already guaranteed, `(r.product <> l.__t1_product) AND (l.nr <> r.product)` simplifies to `r.product <> l.__t1_product`).

## Transformation
```sql
-- Before (redundant cross-side inequality under l.nr = l.__t1_product)
JOIN productfeatureproduct AS r
  ON (l.__t1_productfeature = r.productfeature)
 AND (r.product <> l.__t1_product)
 AND (l.nr <> r.product)

-- After (deduplicated via inner-join equivalence class)
JOIN productfeatureproduct AS r
  ON (l.__t1_productfeature = r.productfeature)
 AND (r.product <> l.__t1_product)
```

## Formal Proof
- `CypherLean/Materialize/FlinkPlanOpt.lean`: `eq_class_neq_dedup` (zero `sorry`).

## Implementation
- `CypherLean/Materialize/FlinkPlanOpt.lean`: `guaranteedOutEqs`, `dedupJoinIneqs` (wired into `optimizeFlinkPlan`).
