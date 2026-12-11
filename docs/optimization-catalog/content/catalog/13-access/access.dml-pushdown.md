---
id: "access.dml-pushdown"
title: "Connector-level DELETE / UPDATE pushdown"
---

In federated or decoupled-storage engines, row-level `DELETE`, `UPDATE`, and `MERGE` statements are often planned generically as a full scan, filter, and row-by-row writer (`TableScan → Filter → TableDelete/TableUpdate`) that streams matching row IDs through the query engine and writes deletion vectors or rewritten files. When the target storage connector can execute the mutation natively—such as dropping entire data files/partitions via metadata when a `DELETE` predicate aligns with partition boundaries, or delegating a filtered `DELETE`/`UPDATE` to a remote relational database—pushing the DML directly into the connector avoids scanning and transferring rows altogether.

Metadata-only deletes turn multi-terabyte table purges into millisecond catalog operations, and remote bulk `DELETE`/`UPDATE` pushdown eliminates network round-trips and row-level write amplification.

#### Example

```sql
-- partitioned table orders(id, order_date, region, status) partitioned by order_date
DELETE FROM orders
WHERE order_date < DATE '2025-01-01';
```

```text
-- before                                       -- after
TableFinish                                     TableExecute / MetadataDelete(
  TableDelete(orders)                             table: orders,
    Filter(order_date < '2025-01-01')             predicate: order_date < '2025-01-01'
      TableScan(orders)                         ) -- drops whole partitions/files via metadata
```

#### When it is valid

- The connector must advertise support for executing the specific DML operation (`DELETE` or `UPDATE`) with the given predicate and assignment expressions, preserving exact SQL type, null, and error semantics.
- For metadata-only file/partition deletes, the filter predicate must match **entire** files or partitions (e.g., exact partition-column bounds or min/max zone-map ranges completely enclosed by the predicate); partially matching files must fall back to row-level deletion or copy-on-write rewrite.
- Triggers, cascading foreign-key actions, `RETURNING` clauses, or non-deterministic/subquery predicates that the connector cannot evaluate block pushdown (or require partial pushdown).
- Transaction isolation and atomicity guarantees of the surrounding statement must still be upheld by the connector.
