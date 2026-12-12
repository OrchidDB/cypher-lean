---
id: "col.agg-table-elim"
title: "Aggregate-key table pre-aggregation & agg elimination"
---

Columnar engines with Aggregate-Key (rollup/summing) table models pre-aggregate value columns (`SUM`, `MIN`, `MAX`, `REPLACE`, or sketch types) by primary key during ingestion and background compaction. When a SQL query aggregates over such a table, executing a full SQL `GROUP BY` over unmerged storage rows repeats work that the storage engine is already designed to perform.

Two complementary rewrites exploit this storage layout. First, **pre-aggregation turn-on** enables storage-level merging during the scan when the query's aggregations and filters are compatible with the table's merge semantics, reducing the number of rows emitted from storage. Second, **redundant aggregation elimination** removes the SQL `GROUP BY` and aggregate operators entirely when the query's grouping keys match the table's key columns, every SQL aggregate matches the column's storage merge function, and the storage scan already produces one merged row per key.

#### Example

```sql
-- Table: daily_sales(day KEY, region KEY, revenue SUM, max_order MAX)

-- before: storage emits raw unmerged rows, SQL runs full HashAggregate
SELECT day, region, SUM(revenue), MAX(max_order)
FROM daily_sales
WHERE day >= '2025-01-01'
GROUP BY day, region;
```

```text
-- before:
HashAggregate(GROUP BY day, region; SUM(revenue), MAX(max_order))
  -> Scan(daily_sales, pre_agg=OFF, filter: day >= '2025-01-01')

-- after (storage merge-on-read produces unique keys):
Scan(daily_sales, pre_agg=ON, filter: day >= '2025-01-01')
```

#### When it is valid

- Every SQL aggregate function matches the storage column's declared merge function (`SUM` on `SUM`, `MIN` on `MIN`, `MAX` on `MAX`, etc.), and no value column is read outside a compatible aggregate.
- All `WHERE` predicates reference only key columns; filtering on a value column before storage-level merging would change which rows are combined and produce wrong results.
- Removing the SQL `GROUP BY` completely requires that the storage scan guarantees unique keys in its output (via merge-on-read across all rowsets or full compaction); if duplicate keys can still emerge across tablets or rowsets, storage pre-aggregation can be turned on, but a final SQL merge aggregate must remain.
- `COUNT(*)` is not satisfied by a `SUM` value column unless the table explicitly stores a pre-aggregated count column.
