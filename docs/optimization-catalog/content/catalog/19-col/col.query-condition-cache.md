---
id: "col.query-condition-cache"
title: "Per-granule query condition cache"
---

Analytical workloads often issue repeated queries sharing selective `WHERE` predicates—for example, dashboard panels filtering the same `tenant_id = 42 AND status = 'paid'` slice while varying the requested columns or aggregations. Without a secondary index on those columns, every query must re-read and re-decompress the filtered columns across immutable data parts just to rediscover that 95% of row groups (granules) contain zero matching rows.

A per-granule query condition cache memoizes a compact 1-bit-per-granule bitmap keyed by `(table_part_id, normalized_predicate_hash)`. The first query that evaluates the predicate records a `0` bit for every granule that produced zero matching rows and `1` for granules with at least one match. Subsequent queries carrying the same predicate consult the cache before reading disk and skip all `0`-bit granules outright—yielding index-like data skipping for arbitrary expressions with negligible memory overhead.

#### Example

```sql
-- query 1 populates cache for (part_7, "tenant_id = 42 AND status = 'paid'")
SELECT SUM(amount) FROM orders WHERE tenant_id = 42 AND status = 'paid';

-- query 2 reuses the 1-bit-per-granule bitmap to skip non-matching granules
SELECT COUNT(*), AVG(amount) FROM orders WHERE tenant_id = 42 AND status = 'paid';
```

```text
-- cache entry for part_7 (8 granules): bitmap = [0, 0, 1, 0, 0, 0, 1, 0]
-- query 2 skips 6 of 8 granules before reading any column data
```

#### When it is valid

- The underlying data part (segment/row-group file) is immutable, or cache entries are keyed by a unique immutable part/version identifier so mutations or compactions never serve stale bitmaps.
- The cached predicate is deterministic and context-free (no `NOW()`, `RAND()`, volatile functions, or session-dependent collations/timezones unless included in the cache key).
- The predicate is evaluated on the exact granule boundaries before any row-reordering or post-filter mutation, and a `1` bit means "may contain matches" (the engine still evaluates the predicate on `1`-bit granules for row-level accuracy).
