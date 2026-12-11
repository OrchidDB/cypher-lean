---
id: "access.projection-rewrite"
title: "Co-located projection routing (normal & aggregate)"
---

Columnar tables with a single physical sort order (primary key) answer range queries on that key efficiently, but queries filtering on a different column—or computing recurring `GROUP BY` aggregations—must fall back to full scans. *Projections* are co-located, part-level physical representations stored alongside each data part: either a **normal projection** (a copy of selected columns sorted by an alternative key) or an **aggregate projection** (pre-aggregated partial states grouped by a key).

Projection routing transparently rewrites a table scan or `Aggregate(TableScan)` to read the best-matching projection instead of the base table. Using primary-key granule pruning to estimate how many granules each candidate (base table vs. projections) would read, the planner chooses the lowest-cost source—and because projections live per data part, any older part that lacks a newly added projection seamlessly falls back to reading its base data and merging results.

#### Example

```sql
-- base table: events(ts, user_id, country, revenue) ORDER BY (ts, user_id)
-- aggregate projection proj_by_country:
--   SELECT country, sum(revenue), count() GROUP BY country

-- before: scans all base parts sorted by (ts, user_id)
SELECT country, sum(revenue), count()
FROM events
GROUP BY country;

-- after: routes each part to proj_by_country (falling back to base data on parts without it)
-- Plan: MergeAggregatedStates(
--         ReadProjection(events.proj_by_country)   -- parts with projection
--         Aggregate(TableScan(events))             -- legacy parts without projection
--       )
```

#### When it is valid

- Every column referenced by the query's `SELECT`, `WHERE`, and `GROUP BY` must be covered by the projection (or derivable from its pre-aggregated states).
- For **aggregate projections**, the query's `GROUP BY` keys must be a subset of (or rolled up from) the projection's grouping keys, all aggregate functions must be mergeable/decomposable (e.g., `sum`, `count`, `min`, `max`, `uniqState`), and any `WHERE` filter must reference only the projection's `GROUP BY` keys.
- Any row-level mutations, uncommitted deletes, or `FINAL`/deduplication semantics on the base table must be respected—if a part has pending deletes not yet reflected in the projection, routing must fall back to the base part.
- Cost-based trade-off: a normal projection is only chosen when its primary-key index prunes significantly more granules (or matches a required sort order) than the base table.
