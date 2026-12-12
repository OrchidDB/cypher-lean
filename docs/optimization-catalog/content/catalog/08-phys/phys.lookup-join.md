---
id: "phys.lookup-join"
title: "Replicated dimension table lookup join"
---

Joining a large, horizontally partitioned fact table with a small dimension table normally requires either shuffling both tables by the join key or broadcasting the dimension table at query time and building a fresh hash table on every worker.

When the dimension table is already replicated in full on every storage or compute node—indexed by its primary key—the planner can replace the distributed join with a local lookup join. Each worker scans its local fact partitions and probes the resident in-memory dimension table directly by primary key, eliminating network shuffle, broadcast overhead, and per-query hash-table construction.

#### Example

```sql
-- query: enrich distributed fact rows with a replicated dimension table
SELECT e.event_id, e.amount, d.country_name
FROM events e
JOIN dim_countries d ON e.country_id = d.country_id;
```

```text
-- before: distributed broadcast or shuffle hash join
HashJoin(e.country_id = d.country_id)
├── Scan(events)              -- local fact partitions
└── Broadcast(Scan(dim_countries))

-- after: zero-shuffle local primary-key lookup per node
LookupJoin(e.country_id -> dim_countries[PK])
└── Scan(events)              -- probes local replicated dim_countries in memory
```

#### When it is valid

- The dimension table is fully replicated on every node that scans the fact table, and its primary-key index covers the exact equi-join key columns.
- The join is an inner join or a left outer join with the fact table on the outer (probe) side; unmatched keys drop the row (inner) or emit `NULL` dimension columns (left outer).
- Read consistency between the fact scan and the replicated dimension snapshot meets the query's isolation guarantees (e.g., eventual consistency or snapshot-aligned replication).
- If the join predicate includes non-PK columns or additional non-equi conditions, those must be evaluated as residual filters after the primary-key lookup.
