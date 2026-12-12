---
id: "col.part-filter-miss-cache"
title: "Per-part learned filter miss, latest-time & sparse row-ID cache"
---

Log and observability workloads frequently re-run the same selective filters (for dashboards, alerting rules, and tailing queries) over immutable storage parts. Even with per-block bloom filters and min/max timestamps, repeatedly probing token filters, decompressing blocks that turn out to be false positives, or scanning blocks whose latest matching row is older than a time window wastes CPU and I/O on every refresh.

A per-part learned filter cache tracks a bounded set of canonicalized filter conditions (e.g., up to 128 frequent filters per immutable part) and records three compact summaries as queries evaluate them: (1) a **block miss bitset** marking blocks proven to contain zero matches, (2) a **tightened per-block latest-match timestamp** replacing the block's coarse `max(ts)` for newest-first pruning, and (3) **sparse matching row-ID lists** for blocks with very few matches. Subsequent queries with the same canonical filter reuse these cached artifacts to skip blocks immediately, prune by tighter timestamps, or fetch only the exact matching row IDs.

#### Example

```sql
-- repeated dashboard/alert query over immutable log parts
SELECT ts, service, message FROM logs
WHERE service = 'payments' AND level = 'FATAL'
ORDER BY ts DESC
LIMIT 50;
```

```text
-- first execution on Part P: scans candidate blocks, learns cache entry for canonical filter
Part P cache[filter_id]:
  miss_blocks      = bitset{0..99 except 42, 87}
  latest_match_ts  = {block 42: 10:15:02, block 87: 11:40:19}
  sparse_row_ids   = {block 42: [118, 904], block 87: [55]}

-- subsequent execution on Part P: skips 98 blocks, checks block 87 first, reads 1 row directly
Part P -> LookupCache(filter_id) -> Fetch(block 87, rows=[55])
```

#### When it is valid

- The storage part is **immutable** (no in-place inserts, updates, or deletes); when parts are merged or deleted, the old part's cache is discarded atomically with the part.
- Filter canonicalization is exact: two queries share a cache entry only if their normalized predicate trees, column bindings, types, and comparison/collation semantics are identical.
- Cached summaries are only committed for a block after that block has been completely evaluated for the canonical filter (partial or early-terminated scans must not mark unvisited rows as misses or record incomplete sparse row-ID lists).
- Memory is bounded by capping both the number of cached canonical filters per part and the maximum density of sparse row-ID lists (falling back to miss-bitset + latest-time only for dense blocks).
