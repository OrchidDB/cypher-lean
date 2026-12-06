---
id: "mat.mv-rewrite"
title: "Materialized view query rewriting"
---

The optimizer answers a query, or a sub-plan of it, from a materialized view or summary table instead of the base tables, even when the query never mentions the view. It must prove the view *contains* the needed rows (the view's predicates are implied by, or weaker than, the query's), *covers* the needed columns, and has a grouping at least as fine as the query's so the result can be re-aggregated. Compensation operators fix the difference: residual filters, extra joins to dimension tables, and a roll-up aggregation. For aggregate views, the set of possible groupings forms a lattice (Harinarayan, Rajaraman & Ullman, 1996), and any coarser node can be computed from a finer one.

The payoff is that a scan of a small pre-joined, pre-aggregated table replaces joins and aggregation over a large fact table.

#### Example

```sql
CREATE MATERIALIZED VIEW mv_daily AS
SELECT customer_id, CAST(created_at AS DATE) AS day, SUM(total) AS s, COUNT(*) AS c
FROM orders GROUP BY customer_id, CAST(created_at AS DATE);
-- before
SELECT customer_id, SUM(total), COUNT(*) FROM orders
WHERE created_at >= DATE '2026-11-01' GROUP BY customer_id;
-- after: roll up from day to customer; filter on a grouping column of the view
SELECT customer_id, SUM(s), SUM(c) FROM mv_daily
WHERE day >= DATE '2026-11-01' GROUP BY customer_id;
```

#### When it is valid

- Every query predicate is implied by the view predicate plus compensating filters, and compensating filters reference only columns the view exposes. Here `created_at >= DATE '2026-11-01'` maps to `day >= ...` only because the bound is at a day boundary.
- Roll-up needs re-aggregatable functions: `SUM`, `COUNT` (as `SUM` of counts), `MIN`, `MAX`; `AVG` must be rebuilt from `SUM`/`COUNT`; `COUNT(DISTINCT)` and median need the distinct column in the view grouping.
- Extra joins in the view must be lossless for the query: cardinality-preserving joins over NOT NULL foreign keys to unique keys; otherwise the view gained or lost rows.
- Staleness: the view must be fresh enough for the query (immediately maintained, or the user allows stale reads).

#### Pitfalls

- `COUNT(*)` vs `COUNT(col)` and NULL groups are easy to get wrong when rolling up.
- Matching only syntactically identical subtrees misses most opportunities; normalize predicates (ranges, equivalence classes) before matching.
