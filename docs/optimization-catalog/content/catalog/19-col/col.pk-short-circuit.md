---
id: "col.pk-short-circuit"
title: "Short-circuit point query on primary key"
---

Distributed analytical query engines incur several milliseconds of fixed overhead per query: SQL parsing, cost-based planning, fragment scheduling, coordinator-to-worker RPC dispatch, and vectorized pipeline setup. For high-concurrency primary-key point lookups (`WHERE pk = ?`), that orchestration overhead dominates actual data access and caps throughput.

Primary-key short-circuiting detects single-table point lookups over the full primary key (especially on tables that maintain an auxiliary row-oriented store alongside columnar storage) and bypasses the distributed execution pipeline entirely. The coordinator hashes the literal key to locate the exact owning tablet/partition and issues a single lightweight RPC directly to that storage node, which probes the primary-key index and returns the matching row(s) with sub-millisecond latency.

#### Example

```sql
-- point lookup on full primary key
SELECT name, email, status
FROM users
WHERE user_id = 984210;
```

```text
-- before: full distributed pipeline (planner -> fragments -> exchange -> scan)
Coordinator -> PlanFragments -> Exchange -> ColumnScan(users, user_id=984210)

-- after: direct coordinator-to-storage RPC on target partition's PK index
Coordinator --(direct PK RPC, tablet=hash(984210))--> StorageNode[PK/RowStore]
```

#### When it is valid

- The query references a single table with no joins, aggregations, window functions, or `ORDER BY` / `DISTINCT` beyond trivial projection.
- The `WHERE` clause constrains **every** column of the table's primary key to constant equality predicates (or a small `IN` list of constant primary-key tuples), so the owning partition(s) can be determined directly from the key values.
- The storage node's direct-lookup path enforces the same transactional snapshot/MVCC visibility and delete-bitmap semantics as the standard scan path.
- Any residual predicates on non-key columns are either pushed into the storage-node lookup or evaluated on the returned row before replying.
