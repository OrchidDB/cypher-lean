---
id: "stream.derived-distinct-flatten"
title: "Derived SELECT DISTINCT subquery flattening for streaming absorption"
---

Flattens derived `FROM (SELECT [DISTINCT] ... FROM t1, t2 ...)` subqueries inside an outer `SELECT DISTINCT` query into the outer `FROM` and `WHERE` clauses (`flattenDerivedDistinctSelect`), proved membership-exact under outer deduplication (`distinct_flatMap_distinct_mem`). Enables Flink to absorb multi-table self-joins like BSBM Q5 (`product ⋈ product ⋈ pfp1 ⋈ pfp2`) together with partitioned `TopN(upsertAgg)`.

#### Example

```sql
-- Before (nested derived SELECT DISTINCT blocks Flink absorption)
SELECT DISTINCT p.nr, p.label
FROM product p, product po,
  (SELECT DISTINCT pfp1.product FROM pfp pfp1, pfp pfp2 WHERE pfp2.productfeature = pfp1.productfeature AND pfp2.product = $1) sub
WHERE p.nr = sub.product AND po.nr = $1;

-- After (flat 4-table join absorbed into Flink upsertAgg + partitioned Top-5)
SELECT DISTINCT p.nr, p.label
FROM product p, product po, pfp pfp1, pfp pfp2
WHERE p.nr = pfp1.product AND pfp2.productfeature = pfp1.productfeature AND pfp2.product = $1 AND po.nr = $1;
```
