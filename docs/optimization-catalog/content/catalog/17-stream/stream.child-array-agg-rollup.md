---
id: "stream.child-array-agg-rollup"
title: "Correlated EXISTS / NOT EXISTS to Flink ARRAY_AGG child-set rollup"
---

Absorbs parameterized correlated `EXISTS` / `NOT EXISTS` subqueries over keyed 1:N child tables (e.g. `EXISTS (SELECT 1 FROM productfeatureproduct WHERE product = p.nr AND productfeature = $3)`, including inside `OR` branches) into a single keyed Flink `upsertAgg` (`GROUP BY fk` with `ARRAY_AGG(val)`) `LEFT JOIN`ed onto the parent stream, rewriting residual predicates to PostgreSQL array membership (`$3 = ANY(arr)` / `NOT ($4 = ANY(COALESCE(arr, ARRAY[])))`). Proved exact (`arrayAgg_mem_iff_exists`, `arrayAgg_not_mem_iff_not_exists`); eliminates residual subqueries and joins across BSBM Q1, Q3, and Q4 while sharing one `ARRAY_AGG` operator per child relation in `FlinkDag`.

#### Example

```sql
-- Flink materialized view (shared across Q1, Q3, Q4)
SELECT p.nr, p.label, p.propertynum1, f.__arr_pfp_feature
FROM product AS p
LEFT JOIN (
  SELECT product, ARRAY_AGG(productfeature) AS __arr_pfp_feature
  FROM productfeatureproduct WHERE product IS NOT NULL GROUP BY product
) AS f ON p.nr = f.product;

-- Residual PostgreSQL query (zero subqueries, zero joins)
SELECT DISTINCT nr, label FROM bsbm_mat_0
WHERE propertynum1 > $2 AND ($3 = ANY(__arr_pfp_feature)) AND ($4 = ANY(__arr_pfp_feature));
```
