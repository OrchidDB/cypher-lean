---
id: "col.cluster-group-prune"
title: "Intra-segment cluster-group pruning & constant folding"
---

When a columnar segment is sorted or clustered by a tuple of leading key columns `(k1, k2, ...)`, contiguous runs of rows share identical values for those clustering columns. Treating each constant-key run as a **cluster group** with a known `(k1, k2, ...)` tuple and row-ID range `[start, end)` lets the engine reason about filters at group granularity rather than row granularity.

Before scanning a cluster group, the engine evaluates the query filter against the group's constant clustering tuple. If the tuple contradicts the filter, the entire row range is skipped without reading any non-clustering columns. For each surviving group, any predicate or expression referencing the clustering columns is constant-folded using that group's values, simplifying residual filters and avoiding per-row reads of the clustering columns.

#### Example

```sql
-- metrics(tenant STRING, env STRING, ts TIMESTAMP, cpu DOUBLE)
-- segment clustered by (tenant, env)
SELECT AVG(cpu) FROM metrics
WHERE tenant = 'acme' AND (env = 'prod' OR cpu > 0.9);
```

```text
-- before: scan tenant, env, cpu across all rows in segment
Scan(tenant, env, cpu) -> Filter(tenant='acme' AND (env='prod' OR cpu>0.9)) -> Avg(cpu)

-- after: evaluate per cluster group (tenant, env) -> [row_start, row_end)
Group ('beta', 'prod')  [0..4000):    tenant='acme' is FALSE  -> prune entire group
Group ('acme', 'prod')  [4000..9000): filter folds to TRUE    -> scan cpu[4000..9000) directly
Group ('acme', 'stage') [9000..12000): filter folds to cpu>0.9 -> scan cpu[9000..12000) with cpu>0.9
```

#### When it is valid

- Every row within a cluster group's `[start, end)` range is guaranteed to have the exact constant values recorded for the clustering columns (including exact `NULL` representation).
- Filter evaluation and partial constant folding preserve three-valued SQL logic (`TRUE`, `FALSE`, `UNKNOWN`): a group is pruned only when the folded predicate simplifies to `FALSE` or `UNKNOWN` (for a `WHERE` clause), and a residual filter is dropped only when it simplifies to `TRUE`.
- Clustering-column metadata (run boundaries and constant tuples) is immutable and consistent with the segment's row IDs.
