---
id: "stream.stat-hybrid-rollup"
title: "Hybrid skew-safe JSONB rollup vs. flat sink split"
---

For ORM/GraphQL batch queries (`WHERE parent_id = ANY($ids)`), routes cold parents into a parent-keyed JSONB rollup sink (`1 PK lookup per parent`) and whale parents into a flat `(parent_id, child_id)` sink to prevent multi-MB JSONB cells. Proved bag-equivalent upon unrolling (`hybridRollup_unroll_perm`).

#### Example

```sql
-- Cold parents: JSONB array rollup per parent_id (1 PK lookup)
-- Whale parents (heavy hitters): flat (parent_id, child_id) sink UNION ALL unrolled cold branch
```
