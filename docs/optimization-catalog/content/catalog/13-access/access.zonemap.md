---
id: "access.zonemap"
title: "Zone maps & min/max statistics pruning"
---

Columnar and append-oriented storage keeps lightweight metadata per block, row group, stripe, micro-partition or file: min and max for each column, null count, sometimes bloom filters or distinct-value sets. Before reading a block, the scan evaluates the predicate against this metadata; if `[min, max]` cannot satisfy it, the whole block is skipped. Unlike indexes, zone maps cost almost nothing to maintain and work for any column, but their effectiveness depends entirely on data clustering: they prune well on columns correlated with load order or sort order (timestamps, ids) and poorly on randomly distributed ones.

#### Example

```sql
-- events stored as Parquet row groups, written in ts order
SELECT count(*) FROM events WHERE ts >= TIMESTAMP '2026-11-01' AND user_id = 7;
```

```text
row group  ts.min       ts.max       user_id.min  user_id.max
rg1        2026-09-01   2026-09-30   1            9e6          -> skip (ts)
rg2        2026-10-30   2026-11-02   1            9e6          -> read
rg3        2026-11-02   2026-11-05   12           9e6          -> skip (user_id 7 < min)
```

#### When it is valid

- Metadata must be exact bounds (or conservative supersets) of the stored values; truncated string min/max must be rounded so that the interval still contains every value.
- Comparison semantics must match the query: collation, type coercion, signed vs unsigned ordering, and floating-point NaN/-0.0 handling. A NaN may be excluded from min/max and must not let a block be skipped for `x <> 1`-style predicates.
- NULLs: `IS NULL` prunes using the null count; `col > 5` may skip a block with all-NULL values.
- Can be applied to derived predicates too, including runtime join filters (min/max of the build-side keys).

#### Pitfalls

- Stale metadata after in-place updates or deletes is only safe if it remains a superset.
- Functions on the column defeat pruning unless they are monotonic and the engine maps the bounds through them.
- Sorting or clustering data on frequently filtered columns (Z-order, Hilbert) is the physical-design counterpart that makes zone maps effective.
