---
id: "access.prewhere-pushdown"
title: "PREWHERE column-first staged filtering"
---

In a wide columnar table, a query might project 20 heavy payload columns while filtering on 1 or 2 compact, selective columns (`WHERE status = 'error' AND latency_ms > 5000`). Reading and decompressing all 22 columns for every block (granule) before applying the filter wastes the vast majority of disk I/O and decompression CPU on rows that will be discarded.

`PREWHERE` staged filtering automatically moves selective `WHERE` conjuncts into a column-first pre-filter stage ordered by column compressed size and selectivity. For each granule, the storage reader loads and decompresses only the first pre-filter column, evaluates its predicate, and proceeds to the next pre-filter column only if at least one row survives; the remaining payload columns are read and decompressed **only** for granules with surviving rows (and skipped entirely for zero-match granules).

#### Example

```sql
-- schema: logs(ts, service, status, latency_ms, request_body, response_body, headers)
-- before (all 6 referenced columns read per granule before filtering)
SELECT ts, service, request_body, response_body
FROM logs
WHERE status = 500 AND latency_ms > 5000;

-- after (staged column-first filtering)
SELECT ts, service, request_body, response_body
FROM logs
PREWHERE status = 500 AND latency_ms > 5000;
```

```text
-- granule execution:
-- 1. Read & decompress `status` -> evaluate `status = 500`
-- 2. If any row matches, read `latency_ms` -> evaluate `latency_ms > 5000`
-- 3. Only if >= 1 row survives: read `ts`, `service`, `request_body`, `response_body`
```

#### When it is valid

- The pushed conjuncts must be deterministic, side-effect free, and reference only columns from the single base table (no window functions, subqueries, or join columns).
- Conjuncts must be safe to evaluate before remaining `WHERE` predicates (e.g., do not push `y / x > 1` ahead of `x <> 0` if division by zero raises an error).
- Only effective on columnar storage with granule/row-group-level random access (skipping unread column chunks).
- Trade-off: if a predicate is *unselective* (almost every granule has at least one matching row), staged filtering cannot skip payload reads and adds a small per-stage mask-filtering overhead; good heuristics pick compact, selective columns and avoid pushing expressions that touch most projected columns.
