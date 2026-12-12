---
id: "col.deferred-search-verify"
title: "Two-phase deferred search verification"
---

Expensive search predicates—such as phrase queries, complex wildcards or regular expressions, and exact geospatial distance or polygon containment checks—are costly to evaluate on every row. Two-phase deferred search verification splits each such predicate into a fast, conservative candidate filter backed by an index (such as an n-gram inverted index, unordered term intersection, or spatial S2/geohash cell covering) and a deferred exact verification pass against the forward column.

During execution, all cheap filters and first-phase candidate filters run first and intersect their `docId` bitmaps. The expensive verification operator then decodes forward column values and runs the exact phrase, regex, or geodesic check only on the small set of surviving candidates, eliminating unnecessary column I/O and CPU work on rows already rejected by other predicates.

#### Example

```sql
SELECT store_id, name
FROM stores
WHERE country = 'US'
  AND st_distance(location, point(-122.4, 37.8)) < 5000;
```

```text
-- before: evaluate exact geodesic distance on all US rows
Filter(st_distance(location, ...) < 5000)
  -> IndexFilter(country = 'US')

-- after: two-phase index candidate filter + deferred exact verification
Verify(st_distance(location, ...) < 5000)         -- forward column on candidates only
  -> AND
       IndexFilter(country = 'US')
       SpatialCellIndexFilter(s2_cover(circle))   -- fast conservative superset
```

#### When it is valid

- The first-phase index filter is a sound superset of the exact predicate (zero false negatives: every row matching the exact predicate must pass the index filter).
- The deferred verification pass evaluates the exact original semantics (e.g., token positions for phrase queries, full regex matching, or exact spherical distance).
- Under negation (`NOT`) or disjunction (`OR`), verification must run before any boolean inversion; negating a conservative superset filter directly would silently drop valid rows.
- Row `docId`s remain valid between the index-filter phase and the deferred column-lookup phase within the segment snapshot.
