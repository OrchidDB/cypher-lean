---
id: "access.topn-pushdown"
title: "Connector-level Top-N pushdown"
---

Queries that fetch the top `N` rows from a remote or external table (`SELECT ... FROM remote_tbl WHERE ... ORDER BY created_at DESC LIMIT 20`) normally require the federated engine to scan all qualifying rows from the connector, stream them across the network, and run a local `TopN` heap operator to keep just 20 rows. Connector-level Top-N pushdown pushes the `ORDER BY ... LIMIT N` directly into the connector's table scan so the remote source sorts (or uses a local index) and returns at most `N` rows.

In distributed setups, Top-N pushdown can be applied either as a **SINGLE** pushdown (when the connector handles the entire table in one scan, removing the local `TopN` completely) or as a **PARTIAL** pushdown (each remote shard/split returns its local top `N`, leaving a tiny final `TopN` merge in the coordinator). Both forms cut network transfer and local memory from `O(table_size)` to `O(N)`.

#### Example

```sql
-- remote table in connector `pg_prod` with index on (created_at DESC)
SELECT id, customer_id, total
FROM pg_prod.public.orders
WHERE status = 'paid'
ORDER BY created_at DESC
LIMIT 20;
```

```text
-- before                                       -- after
TopN(created_at DESC, limit: 20)                TableScan(pg_prod.public.orders,
  TableScan(pg_prod.public.orders,                filter: status = 'paid',
            filter: status = 'paid')              order_by: created_at DESC,
                                                  limit: 20)
```

#### When it is valid

- Every `ORDER BY` expression must be pushable to the connector with **identical sort semantics**: exact data type ordering, string collation, and `NULLS FIRST` / `NULLS LAST` handling.
- Any `WHERE` filter between the `TopN` and the `TableScan` must already be pushed into the connector; pushing `TopN` below an unpushed local filter would discard rows that should have survived after filtering.
- If the connector executes in parallel across multiple splits/shards without a global order, only a **partial** `TopN` can be pushed (retaining a final `TopN` merge above the scan); a **single** `TopN` removal is valid only when the connector guarantees a single globally ordered stream.
- `LIMIT` with `OFFSET` requires care: pushing `LIMIT N + OFFSET M` (or full `OFFSET`/`LIMIT` on a single-stream connector) must preserve exact offset semantics.
