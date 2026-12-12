---
id: "col.inverted-index-distinct"
title: "Index-only DISTINCT evaluation"
---

Evaluating `SELECT DISTINCT` by scanning a forward column store and inserting every row into a hash table does work proportional to total row count even when the number of distinct values is small. Index-only `DISTINCT` answers the query directly from a column's dictionary, inverted or sorted index posting lists, or structured JSON index without reading forward column pages.

For an unfiltered query, the dictionary already contains the exact set of distinct values. When a `WHERE` filter is present, the engine evaluates the filter to a `docId` bitmap and tests each dictionary entry's posting list (or sorted `docId` range) for a non-empty intersection, emitting the value as soon as a single matching row is found. When paired with `ORDER BY col LIMIT K` over a sorted dictionary, traversal stops immediately after finding `K` distinct hits.

#### Example

```sql
SELECT DISTINCT status
FROM orders
WHERE region = 'eu'
ORDER BY status ASC
LIMIT 5;
```

```text
-- before: forward scan + hash distinct + sort
Limit(5) -> Sort(status) -> HashDistinct(status)
  -> Filter(region = 'eu') -> ColumnScan(orders.status)

-- after: sorted dictionary + inverted index intersection with early stop
DictScan(orders.status.dict, ASC, stop_after=5)
  emit dict_val if non_empty(InvertedIndex(status, dict_val) ∩ Bitmap(region = 'eu'))
```

#### When it is valid

- Every expression in the `DISTINCT` target list is directly represented in the dictionary or index (no unindexed computations or multi-column combinations unless covered by a composite index).
- Deleted, uncommitted, or filtered-out rows are excluded via the live-row or filter bitmap before concluding that a dictionary entry is present—an unfiltered dictionary scan is only valid when the dictionary contains no orphaned entries from deleted rows.
- `NULL` values are handled according to SQL `DISTINCT` semantics (emitting at most one `NULL` if at least one qualifying row is null).
- Early termination with `ORDER BY ... LIMIT K` requires the dictionary or index key order to match the query's collation and `ASC`/`DESC` direction.
