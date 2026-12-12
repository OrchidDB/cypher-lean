---
id: "col.tablet-query-cache"
title: "Per-tablet versioned query cache with delta merge"
---

Caching full-query results in an analytical database suffers from coarse invalidation: appending a small batch of rows to a single shard invalidates the entire cached result. A per-tablet versioned query cache instead caches partial aggregation states at the storage-tablet (shard) granularity, keyed by `(plan_digest, tablet_id, version)`.

When a subsequent query hits the same tablet after new data has arrived (advancing the tablet from cached version $v_1$ to $v_2$), the engine does not rescan the whole tablet. Instead, it reads only the newly ingested delta rowsets in $(v_1, v_2]$, computes a partial aggregate over those delta rows, merges the delta state into the cached partial state, and stores the updated state under version $v_2$. Historical tablets that have not changed are served directly from cache with zero scan I/O.

#### Example

```sql
SELECT region, SUM(revenue), COUNT(*)
FROM sales
WHERE sale_date >= '2025-01-01'
GROUP BY region;
```

```text
-- Tablet T1 at version v10 (cached at v8, append-only deltas v9..v10):
-- before: scan all rowsets v1..v10 -> PartialAgg(T1)

-- after:
cached_state = CacheLookup(plan_digest, T1, v8)
delta_state  = PartialAgg(ScanRowsets(T1, v9..v10))
final_state  = MergeAgg(cached_state, delta_state)  -- cached at v10
```

#### When it is valid

- The cached subplan is deterministic (free of volatile functions such as `NOW()`, `CURRENT_TIMESTAMP`, or `RANDOM()`).
- Every aggregate function in the cached fragment has an associative, commutative merge operation over partial states (e.g., `SUM`, `COUNT`, `MIN`, `MAX`, `AVG` stored as `(sum, count)`, or mergeable sketches).
- The version transition $(v_1, v_2]$ consists strictly of append-only rowsets; if updates, deletes, or destructive compactions modified rows in $\le v_1$, the cached entry must be invalidated and recomputed.
- The cached partial state does not exceed per-tablet memory limits (high-cardinality `GROUP BY` keys may bypass the cache to avoid memory pressure).
