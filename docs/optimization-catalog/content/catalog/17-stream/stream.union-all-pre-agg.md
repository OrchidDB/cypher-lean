---
id: stream.union-all-pre-agg
title: "UNION ALL Branch Pre-Aggregation Pushdown"
category: 17-stream
kind: logical-rewrite
---

## Summary
For multi-stream funnel aggregations of the form `SELECT k, COUNT(*) FROM (A UNION ALL B) GROUP BY k`, pushes `GROUP BY k` (`COUNT(*)`) independently into each `UNION ALL` branch so Flink maintains one compact `O(G)` `upsertAgg` sink per stream with zero cross-stream shuffle, and rewrites the residual query to sum the pre-aggregated branch counts.

## Transformation
```sql
-- Before (raw UNION ALL + GROUP BY in Postgres)
SELECT user_id, COUNT(*) AS events
FROM (
  SELECT custkey AS user_id FROM orders
  UNION ALL
  SELECT custkey AS user_id FROM payment
) u GROUP BY user_id;

-- After (per-branch Flink upsertAgg sinks + lightweight residual SUM)
-- Flink Sink 0: SELECT custkey AS __g_0, COUNT(*) AS __cnt_1 FROM orders GROUP BY custkey
-- Flink Sink 1: SELECT custkey AS __g_0, COUNT(*) AS __cnt_1 FROM payment GROUP BY custkey
-- Residual PG:  SELECT user_id, SUM(__b_cnt) FROM (mat_0 UNION ALL mat_1) GROUP BY user_id
```

## Formal Proof
- `CypherLean/Materialize/FlinkPlanOpt.lean`: `unionAll_count_eq_sum_branch_counts` (zero `sorry`).

## Implementation
- `CypherLean/Materialize/FlinkDag.lean`: `registerQuery` and `compileMultiQuery`.
