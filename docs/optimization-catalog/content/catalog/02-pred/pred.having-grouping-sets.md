---
id: "pred.having-grouping-sets"
title: "Push HAVING clauses below GROUPING SETS"
---

When an aggregation uses `GROUPING SETS`, `ROLLUP`, or `CUBE`, a `HAVING` predicate that references only grouping columns present in **every** grouping set (never rolled up to `NULL`) can be pushed below the aggregation into `WHERE`. Filtering before aggregation reduces the number of input rows hashed and aggregated across all grouping sets, and can unlock index scans or partition pruning on the base table. Predicates on columns that are absent from at least one grouping set must remain in `HAVING` because those columns become `NULL` in rolled-up rows and would otherwise be filtered out prematurely.

#### Example

```sql
-- before
SELECT region, dept, SUM(amount)
FROM sales
GROUP BY GROUPING SETS ((region, dept), (region))
HAVING region = 'EU' AND dept IS NOT NULL;

-- after (region is in every grouping set; dept is rolled up in (region))
SELECT region, dept, SUM(amount)
FROM sales
WHERE region = 'EU'
GROUP BY GROUPING SETS ((region, dept), (region))
HAVING dept IS NOT NULL;
```

#### When it is valid

- The pushed conjunct contains no aggregate functions, `GROUPING(...)` calls, or volatile expressions.
- Every referenced column belongs to the intersection of all grouping sets (so it is never synthesized as `NULL` by a rollup).
- The `GROUPING SETS` list is non-empty and does not include the empty grouping set `()`, which would produce a grand-total row even when `WHERE` filters all input rows.
