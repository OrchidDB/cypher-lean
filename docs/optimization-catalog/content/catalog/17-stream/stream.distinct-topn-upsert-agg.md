---
id: "stream.distinct-topn-upsert-agg"
title: "Retraction-safe DISTINCT to upsertAgg and composed TopN(upsertAgg)"
---

Lowers `SELECT DISTINCT` (including nullable projected columns via SQL `GROUP BY` semantics) into Flink `FlinkPlan.upsertAgg` (`evalFlinkAt_upsertAgg_distinct_len`) instead of dropping `DISTINCT` or requiring non-null keys, and composes `DISTINCT` + `ORDER BY ... LIMIT K` directly into `FlinkPlan.topN (FlinkPlan.upsertAgg ...)` (`evalFlinkAt_topN_global_le`).

#### Example

```sql
-- Cypher: MATCH ... RETURN DISTINCT p1.nr AS src_nr, p2.nr AS sim_nr, p2.label AS sim_label ORDER BY sim_label LIMIT 5
SELECT src_nr, sim_nr, sim_label FROM (
  SELECT *, ROW_NUMBER() OVER (ORDER BY sim_label ASC) AS __rn FROM (
    SELECT nr AS src_nr, __t3_nr AS sim_nr, __t3_label AS sim_label
    FROM (...) AS u_in
    GROUP BY nr, __t3_nr, __t3_label
  ) AS t_in
) AS t_rn WHERE __rn <= 5;
```
