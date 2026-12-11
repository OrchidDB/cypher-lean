---
id: "mat.parameterized-lookup-plan"
title: "Generic prepared-plan parameterization to lookup/placeholder scan"
---

When preparing a parameterized statement (`PREPARE q AS SELECT ... WHERE id = $1`), a generic cached plan must work for *any* future binding of `$1`. Naive generic planning often loses index access when the parameter is wrapped in an expression, appears in an `IN ($1, $2)` / `= ANY($1)` list, or is compared against a composite key, forcing a fallback to a full table scan.

This optimization rewrites filters containing query parameters or stable (once-per-execution) expressions into a `LookupJoin` driven by an inline single-row `Values` node (or a dedicated `PlaceholderScan`) that binds the parameter values at execution time and probes the base table's index. The cached plan remains completely generic across executions while preserving O(log N) index seeks instead of sequential scans.

#### Example

```sql
-- schema: orders(id PK, customer_id, status), index ix_cust(customer_id)
-- prepared statement:
SELECT id, status FROM orders WHERE customer_id = $1;
```

```text
-- before (generic plan unable to build static index spans)
Filter(customer_id = $1)
  TableScan(orders)

-- after (generic plan preserving index seek via LookupJoin / PlaceholderScan)
LookupJoin(on: v.p1 = orders.customer_id, index: ix_cust)
  Values([($1 AS p1)])
  IndexScan(orders@ix_cust)
```

#### When it is valid

- The parameterized expression must be *stable* (evaluated once per query execution, not per row) and side-effect free, so lifting it into a `Values` or placeholder input produces identical results.
- The target index must accept the parameter's data type and collation without a lossy cast on the indexed column.
- Null parameters must preserve SQL three-valued logic: a `NULL` binding in `col = $1` must yield zero matches rather than matching `NULL` index entries (unless the predicate is `IS NOT DISTINCT FROM`).
- Trade-off: a generic lookup plan is optimal for selective keys, but if a particular execution binds a skewed, high-frequency value (e.g., `status = 'active'` matching 80% of rows), a generic index lookup can be much slower than a custom plan's sequential scan—making adaptive plan-cache heuristics important.
