---
id: "agg.case-preaggregate"
title: "Pre-aggregation of pivoted CASE aggregations"
---

Pivot-style analytical queries frequently compute dozens of conditional aggregates over the same discriminator column—such as `SUM(CASE WHEN region = 'US' THEN amount END)`, `SUM(CASE WHEN region = 'EU' THEN amount END)`, and so on. Executed directly, a single aggregation stage must evaluate every `CASE` expression and maintain a separate aggregate state for every pivoted column on every input row.

This rewrite splits the query into two aggregation stages: a lower pre-aggregation groups by the original `GROUP BY` keys *plus* the discriminator column (`region`) and computes a single unpivoted aggregate (`SUM(amount)`), and an upper aggregation rolls up by the original `GROUP BY` keys while applying the `CASE` filters to the much smaller pre-aggregated stream. When the discriminator has low cardinality relative to the input, per-row expression work drops dramatically and the inner aggregation becomes far more cache-friendly.

#### Example

```sql
-- before
SELECT
  date_trunc('day', created_at) AS day,
  SUM(CASE WHEN region = 'US' THEN amount END) AS us_amt,
  SUM(CASE WHEN region = 'EU' THEN amount END) AS eu_amt,
  SUM(CASE WHEN region = 'AP' THEN amount END) AS ap_amt
FROM orders
GROUP BY 1;

-- after
SELECT
  day,
  SUM(CASE WHEN region = 'US' THEN partial_amt END) AS us_amt,
  SUM(CASE WHEN region = 'EU' THEN partial_amt END) AS eu_amt,
  SUM(CASE WHEN region = 'AP' THEN partial_amt END) AS ap_amt
FROM (
  SELECT date_trunc('day', created_at) AS day, region, SUM(amount) AS partial_amt
  FROM orders
  GROUP BY 1, 2
) t
GROUP BY day;
```

#### When it is valid

- Every rewritten aggregate must be decomposable into a two-stage partial/final rollup (e.g., `SUM`→`SUM`, `COUNT`→`SUM`, `MIN`→`MIN`, `MAX`→`MAX`; `AVG` requires splitting into `SUM`/`COUNT`). Holistic or `DISTINCT` aggregates (like `COUNT(DISTINCT x)` or `MEDIAN`) cannot be rolled up this way unless the discriminator partitions the distinct domain.
- All `CASE` (or `FILTER (WHERE ...)`) predicates must depend solely on the shared discriminator expression(s), and any `ELSE` branch must be `NULL` (or `0` for `SUM` when handled carefully with empty-group `NULL` semantics).
- Trade-off: the rewrite pays off only when the number of pivoted `CASE` expressions is large and the added grouping key (`region`) has low cardinality; if the discriminator is high-cardinality (nearly unique per row), the extra grouping inflates hash-table memory and hurts performance.
