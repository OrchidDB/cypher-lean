---
id: "access.table-scan-redirection"
title: "Cross-catalog table scan redirection"
---

In multi-catalog federated environments, the same logical dataset often exists in two places: a hot, mutable operational store (or streaming topic) and a cold, columnar analytical copy (or a pre-indexed replica) in another catalog. Cross-catalog table scan redirection lets a connector inspect a `TableScan` and its pushed-down predicates/projections during optimization and redirect the scan to an equivalent table in another catalog, automatically translating column handles, data types, and domain constraints.

This allows queries written against a single canonical table name to transparently read from a faster columnar replica, a partition-specific archive catalog, or a specialized serving store without modifying application SQL.

#### Example

```sql
-- User queries `oltp_catalog.sales.orders`, which redirects historical ranges
-- to `lakehouse_catalog.archive.orders_parquet`
SELECT region, SUM(total)
FROM oltp_catalog.sales.orders
WHERE order_date BETWEEN DATE '2024-01-01' AND DATE '2024-12-31'
GROUP BY region;
```

```text
-- before                                       -- after
TableScan(oltp_catalog.sales.orders,            TableScan(lakehouse_catalog.archive.orders_parquet,
  filter: order_date IN [2024-01-01..2024-12-31])  filter: order_date IN [2024-01-01..2024-12-31],
                                                   translated column handles & types)
```

#### When it is valid

- The redirecting connector must guarantee **data equivalence** between the source table and the target table for the redirected predicate domain (e.g., all rows for `order_date < '2025-01-01'` are replicated and immutable in the target catalog).
- Every required column must map cleanly to a target column with compatible types (or explicit, semantics-preserving casts inserted above the redirected scan).
- Access control and row/column security policies of the originally referenced table must still be enforced, not silently bypassed by the target catalog's permissions.
- Redirection must be loop-free (guarded against cyclic redirects across catalogs) and preserve any required table-level constraints or partitioning properties used by downstream optimizer rules.
