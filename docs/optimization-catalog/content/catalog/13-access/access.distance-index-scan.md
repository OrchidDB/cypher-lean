---
id: "access.distance-index-scan"
title: "Spatial distance-ordered (KNN) index scan"
---

Satisfies `ORDER BY ST_Distance(geom, const_point) [LIMIT k]` directly by traversing a spatial index (such as an R-tree or GiST index) in ascending distance order using a best-first priority queue, rather than scanning the entire table and sorting all rows by computed distance. Combined with a `LIMIT k`, execution stops as soon as the `k` nearest neighbors are emitted, turning an $O(N \log N)$ full-table sort into an $O(k \log N)$ index traversal.

Registering the spatial distance expression as an interesting ordering lets the cost-based optimizer compare the distance-ordered index scan against other access paths (such as a selective B-tree predicate filter followed by a small sort) and choose the cheaper plan.

#### Example

```sql
-- before: full scan + distance computation + explicit top-K sort
--   LIMIT 10 -> SORT(ST_Distance(loc, POINT(0,0))) -> TABLE_SCAN(places)
SELECT id, name
FROM places
ORDER BY ST_Distance(loc, ST_PointFromText('POINT(0 0)'))
LIMIT 10;

-- after: spatial index traversed directly in ascending distance order
--   LIMIT 10 -> INDEX_DISTANCE_SCAN(places USING idx_places_loc, ref=POINT(0,0))
```

#### When it is valid

- A spatial index must exist on the geometry column, and the storage engine must support best-first distance-ordered traversal for the column's spatial reference system (SRID) and metric.
- The reference geometry argument must be a query-time constant (not correlated per row), and the sort direction must be ascending (`ASC`).
- Any `WHERE` predicates must still be applied; if a highly selective filter sits above the distance scan, the scan may have to traverse many neighbors before finding `k` matching rows.
