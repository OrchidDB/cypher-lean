---
id: "stream.project-join-fusion"
title: "Streaming filter fusion and pass-through project-join fusion"
---

Fuses stacked `FlinkPlan.filter` nodes (`evalFlinkAt_filter_fusion`), eliminates trivial `WHERE TRUE` filters (`evalFlinkAt_filter_true`), and folds pass-through `FlinkPlan.project` wrappers directly into `streamJoin`'s `leftOut`/`rightOut` lists while preserving user `RETURN` aliases and dropping PG-sink surrogate PKs in direct Cypher-to-Flink queries (`fuseProjectIntoJoin`).

#### Example

```sql
-- Before (redundant nested filter + outer projection wrapper)
SELECT nr AS offer_nr, __t1_label AS vendor_label FROM (
  SELECT l.nr, r.nr AS __t1_nr, r.label AS __t1_label
  FROM (SELECT * FROM (SELECT * FROM offer) AS f_in WHERE deliverydays <= 3) AS l
  JOIN (SELECT * FROM vendor) AS r ON l.vendor = r.nr
) AS p_in;

-- After (fused directly into join projection with clean aliases)
SELECT l.nr AS offer_nr, r.label AS vendor_label
FROM (SELECT nr, vendor FROM offer WHERE deliverydays <= 3) AS l
JOIN (SELECT nr, label FROM vendor) AS r ON l.vendor = r.nr;
```
