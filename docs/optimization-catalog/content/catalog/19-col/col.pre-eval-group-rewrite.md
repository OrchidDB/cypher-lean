---
id: "col.pre-eval-group-rewrite"
title: "Group-before-eval two-phase aggregation"
---

Queries often bucket, classify, or normalize a stored column before aggregating—for example, mapping HTTP status codes to classes via `CASE`, normalizing strings with `LOWER`, or extracting a prefix—and then computing `COUNT` or `SUM` grouped by the derived expression. Evaluating the expression on every input row before grouping wastes CPU when the underlying stored column has far fewer distinct values than rows, and prevents the scan from aggregating directly on encoded column values.

Group-before-eval rewrites the aggregation into two phases. Phase 1 groups and aggregates directly by the raw stored column inside the columnar scan (often leveraging dictionary codes or compact integer hash tables). Phase 2 evaluates the derived grouping expression only once per distinct raw value and rolls up the partial aggregate states into the final groups. When a column of 100 million rows has only 50 distinct status codes, the `CASE` expression runs 50 times instead of 100 million times.

#### Example

```sql
-- before: evaluate CASE on every row, then aggregate
SELECT
  CASE WHEN status < 400 THEN 'ok' ELSE 'err' END AS cls,
  COUNT(*) AS cnt
FROM requests
GROUP BY 1;

-- after: aggregate by raw stored column first, then eval once per distinct key & roll up
SELECT
  CASE WHEN status < 400 THEN 'ok' ELSE 'err' END AS cls,
  SUM(partial_cnt) AS cnt
FROM (
  SELECT status, COUNT(*) AS partial_cnt
  FROM requests
  GROUP BY status
) t
GROUP BY 1;
```

#### When it is valid

- The grouping expression is deterministic and depends on a single stored column (or a small set of low-cardinality columns whose combined NDV is well below the row count).
- Every aggregate function in the query is decomposable into a partial/combine (rollup) form—such as `COUNT`, `SUM`, `MIN`, `MAX`, or `AVG` (via `SUM`/`COUNT`). Holistic or distinct aggregates (`COUNT(DISTINCT x)`, `MEDIAN`) cannot be rolled up unless their phase-1 state preserves the exact distinct set or sketch.
- Expression evaluation must not depend on row-level side effects or fail on values that would have been filtered out before grouping; any `WHERE` predicates must still execute before Phase 1.

#### Pitfalls

- If the raw column is high-cardinality (e.g. a unique timestamp or UUID) while the derived expression is low-cardinality (e.g. `date_trunc('day', ts)`), grouping by the raw column first blows up Phase-1 hash-table memory and hurts performance. The optimizer must gate this rewrite on estimated raw NDV (or dictionary cardinality) being small relative to the row count.
