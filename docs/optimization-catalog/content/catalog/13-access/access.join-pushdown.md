---
id: "access.join-pushdown"
title: "Connector-level join pushdown"
---

When a query joins two tables residing in the same external data source (such as a remote relational database accessed via a federated connector), executing the join locally forces the engine to pull both entire filtered tables across the network, deserialize them, and build a local hash or merge join. Connector-level join pushdown pushes the binary join directly into the remote connector, replacing the `Join(TableScan(A), TableScan(B))` subtree with a single remote scan executing the join natively at the source.

Pushing the join remotely eliminates huge network transfers—especially when the join is selective—and lets the remote database exploit its own local indexes, primary-key co-location, and statistics.

#### Example

```sql
-- both tables live in the same remote catalog `pg_prod`
SELECT c.name, o.total
FROM pg_prod.public.customers c
JOIN pg_prod.public.orders o ON c.id = o.customer_id
WHERE o.status = 'paid';
```

```text
-- before                                       -- after
HashJoin(c.id = o.customer_id)                  TableScan(pg_prod:
  TableScan(pg_prod.public.customers)             SELECT c.name, o.total
  TableScan(pg_prod.public.orders,                FROM customers c JOIN orders o
            filter: status = 'paid')                ON c.id = o.customer_id
                                                  WHERE o.status = 'paid')
```

#### When it is valid

- Both inputs must belong to the same connector instance/catalog and be representable as a single remote query (same transactional snapshot/isolation visibility).
- The join type (`INNER`, `LEFT`, `RIGHT`, `FULL`, `SEMI`), join condition operators, data types, collations, and `NULL` semantics must match identically between the local engine and the remote source.
- Cost-based trade-off: if the join is a many-to-many *expanding* join (producing far more rows than the sum of its inputs), pushing it remotely can actually **increase** network traffic and overload a small OLTP remote server; cost-based optimizers check estimated output size and remote compute capacity before pushing.
- If a remote table has pending local-only filters, projections, or unsupported expressions inside the join condition, only the supported portion can be pushed (or pushdown must be skipped).
