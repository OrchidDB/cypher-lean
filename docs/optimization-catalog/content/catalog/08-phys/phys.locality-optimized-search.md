---
id: "phys.locality-optimized-search"
title: "Locality-optimized search (geo-partitioned local-first)"
---

In geo-distributed databases with row-level regional partitioning (such as `REGIONAL BY ROW` tables whose primary/secondary indexes are prefixed by a region column), a point lookup, `LIMIT`, or semi/anti-join that does not specify the region column would normally fan out RPCs to every region in parallel. **Locality-optimized search** splits the scan or lookup into a local-region branch and a remote-region branch behind a short-circuiting union or join: it queries the gateway's local region first and only issues remote-region RPCs if the local branch does not satisfy the query (for instance, a unique key was not found locally or `LIMIT k` still needs more rows). This eliminates cross-region WAN latency on local hits, at the cost of sequential fallback latency when the matching row actually lives in a remote region.

#### Example

```sql
-- Table users(region, id, email) partitioned by region; gateway node is in 'us-east'
SELECT id, email FROM users WHERE id = 42 LIMIT 1;

-- before: queries all regions ('us-east', 'eu-west', 'ap-south') in parallel
-- Limit(1) -> Scan users [region IN ('us-east', 'eu-west', 'ap-south'), id = 42]

-- after: probe local region first; short-circuit remote regions if a row is found
-- Limit(1) -> ShortCircuitUnion
--   ├── Local:  Scan users [region = 'us-east', id = 42]
--   └── Remote: Scan users [region IN ('eu-west', 'ap-south'), id = 42]
```

#### When it is valid

- The table or index is partitioned by a region/locality prefix column, and the query does not already constrain that column to a single region.
- The operator can short-circuit once enough rows or a match is found: point lookups on unique keys, `LIMIT k` without a global ordering that remote rows could beat, `EXISTS`/semi-joins, or anti-joins (where a local match immediately proves non-membership).
- Not applicable when the query needs all matching rows across every region (e.g., an unconstrained `COUNT(*)` or `ORDER BY` on a non-region column without per-region pruning).
