---
id: "access.skip-scan"
title: "Skip scan / loose index scan"
---

A B-tree on `(a, b)` normally cannot serve a predicate on `b` alone, and serves `SELECT DISTINCT a` only by reading every entry. A skip scan treats the index as a set of groups, one per distinct leading-key value: it seeks to the first entry of a group, does the useful work (a range seek on `b`, or emitting the group key / its MIN/MAX), then seeks directly past the group to the next distinct `a`. The cost becomes proportional to the number of distinct leading values rather than the number of index entries.

The same mechanism is called a *loose index scan* when it is used for `DISTINCT`, `GROUP BY a` with `MIN`/`MAX`, or a per-group top-1.

#### Example

```sql
-- schema: events(tenant_id, ts, ...), index ix(tenant_id, ts); 50 tenants, 1e9 rows
-- before: full index scan, 1e9 entries
SELECT tenant_id, MAX(ts) FROM events GROUP BY tenant_id;
-- after: loose scan, ~50 descents: for each distinct tenant_id, seek to its last ts

SELECT * FROM events WHERE ts >= now() - INTERVAL '1 hour';  -- no predicate on tenant_id
-- after: skip scan, 50 range seeks on (tenant_id = t, ts >= ...)
```

#### When it is valid

- The index is ordered on the leading column(s) to be skipped, and the predicate/aggregate is expressible within each group on the next key column.
- For MIN/MAX shortcuts, the aggregate argument must be the next index column and any other predicates must be on index columns (otherwise the first entry of a group may not qualify, and the scan must continue within the group).
- `DISTINCT`/`GROUP BY` must be on a prefix of the index key.

#### Pitfalls

- Only cheaper when the number of distinct leading values is small relative to rows; with a high-cardinality leading column it is a full scan with extra seeks. Costing needs a good NDV estimate of the prefix.
- NULLs form their own group in the leading column and must be visited (or skipped) according to the query's semantics.
- Without engine support, the effect can be emulated with a recursive CTE that repeatedly seeks `MIN(a) WHERE a > previous`.
