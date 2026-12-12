---
id: "col.order-index"
title: "Adaptive Order Index (secondary sorted OID permutation)"
---

Columnar tables typically store all columns aligned by physical row ID (OID), so sorting a single column in place would break alignment with every other column in the table. Yet range filters (`BETWEEN`, `<`, `>=`) and `ORDER BY` queries repeatedly pay the cost of scanning or re-sorting the same unsorted base column.

An Order Index stores a secondary array of OIDs permuted into the sorted order of a base column's values, leaving the base column untouched. It can be built explicitly or captured adaptively as a low-cost side effect whenever a query already sorts that column (for instance, during an `ORDER BY` or merge join). Subsequent range selections binary-search the order index to locate the contiguous slice of matching OIDs in $O(\log N)$ probes, and subsequent `ORDER BY` queries on the same column read the OID permutation directly without re-sorting.

#### Example

```sql
-- Query 1 triggers a sort and caches order_idx(orders.amount)
SELECT order_id, amount FROM orders ORDER BY amount;

-- Query 2 reuses order_idx(orders.amount) via binary search
SELECT order_id, amount FROM orders WHERE amount BETWEEN 500 AND 600;
```

```text
-- before: Query 2 performs a full linear scan of orders.amount

-- after (order index):
--   lo = lower_bound(order_idx, 500); hi = upper_bound(order_idx, 600)
--   emit candidate OID slice order_idx[lo .. hi] -> positional fetch of order_id, amount
```

#### When it is valid

- The order index must match the query's comparison semantics: exact collation, type ordering, and `NULLS FIRST` / `NULLS LAST` placement.
- Mutations (inserts, updates, deletes) to the base column must either invalidate the order index, merge a small unsorted delta into the query result, or maintain the index per immutable segment.
- Descending sorts (`ORDER BY col DESC`) can reuse an ascending order index by scanning it in reverse, provided `NULL` positioning still matches the query's `NULLS FIRST`/`NULLS LAST` requirement.

#### Pitfalls

- Fetching payload columns through a sorted OID permutation turns sequential scans into random positional lookups; for low-selectivity range predicates, a sequential scan over the base column is faster than following the order index.
