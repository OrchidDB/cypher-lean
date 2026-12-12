---
id: "col.sort-key-prefix"
title: "Sort-key prefix narrowing and ordered scan"
---

Columnar tables often store segments physically sorted by a composite clustering or sorting key `(k1, k2, ...)` paired with a sparse primary index that records key values at granule or block boundaries. When a query filters on a prefix of the sort key, the scanner binary-searches the sparse index to narrow the scan to the contiguous range of granules that can contain matching rows, skipping the rest of the segment without reading column data.

Beyond range pruning, physical sort order also eliminates downstream work. When `GROUP BY` or `ORDER BY` aligns with a prefix of the segment's sort key (or with the remaining suffix after equality predicates fix the leading columns), the engine can execute streaming ordered aggregation or merge-read segments in order without building a hash table or performing a full sort.

#### Example

```sql
-- events physically sorted by (tenant_id, event_date, user_id)
SELECT user_id, COUNT(*)
FROM events
WHERE tenant_id = 42 AND event_date >= DATE '2026-10-01'
GROUP BY user_id;
```

```text
-- before
HashAggregate(user_id, COUNT(*))
  └─ FullScan(events, filter: tenant_id=42 AND event_date>='2026-10-01')

-- after
StreamingAggregate(user_id, COUNT(*))   -- if event_date is also fixed or merged
  └─ SparseIndexRangeScan(events, granules in [ (42, '2026-10-01', -inf), (42, +inf, +inf) ])
```

#### When it is valid

- Predicates must constrain a contiguous prefix of the sort key using equality on leading columns and equality, `IN`, or range bounds on the next column. A filter only on a non-leading column cannot narrow the key range unless the engine performs a skip/generic exclusion search over the sparse index.
- Comparison semantics, collation, null ordering (`NULLS FIRST` / `NULLS LAST`), and ascending/descending direction of the query must match the physical sort key.
- Order-preserving aggregation or sort elimination across multiple segments requires either a merge-stream across segments (when key ranges overlap) or disjoint segment key ranges processed in sorted order.

#### Pitfalls

- Wrapping a sort-key column in a non-monotonic expression (e.g., `EXTRACT(DAY FROM ts)`) defeats prefix range narrowing; monotonic functions (e.g., `DATE_TRUNC('day', ts)`) can still be mapped onto granule bounds.
- A high-cardinality leading key (such as `user_id` before `event_date`) prevents range pruning for time-window queries that do not filter by `user_id`.
