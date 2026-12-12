---
id: "col.h3-geospatial-index"
title: "H3 hexagonal geospatial index filtering"
---

Geospatial predicates such as `ST_Distance(point, target) <= r` or `ST_Within(point, polygon)` are expensive to evaluate per row because spherical distance and point-in-polygon tests involve heavy trigonometric or edge-crossing math. Scanning an entire columnar table to run exact geometry checks on millions of out-of-range rows is prohibitively slow.

An H3 geospatial index discretizes Earth's surface into a hierarchical grid of hexagonal cells (at a configured resolution) and stores an inverted bitmap index mapping each H3 cell ID to the row IDs whose geometries fall in that cell. At query time, the engine decomposes the query's distance circle or polygon into two disjoint sets of H3 cells: *interior (guaranteed-match) cells* lying completely inside the query region, and *boundary cells* that straddle the region's edge. Rows in interior cells are accepted directly via bitmap union with zero geometry computation; only rows in the thin ring of boundary cells undergo exact `ST_Distance` or `ST_Within` refinement.

#### Example

```sql
SELECT driver_id
FROM driver_locations
WHERE ST_Distance(location, ST_Point(-122.4194, 37.7749)) <= 2000;
```

```text
-- before: compute exact spherical ST_Distance() on every row in driver_locations

-- after (H3 index filter):
--   (interior_cells, boundary_cells) = h3_cover_circle(center, radius=2000m, res)
--   guaranteed = bitmap_union(h3_idx[c] for c in interior_cells)    -- accept immediately
--   candidates = bitmap_union(h3_idx[c] for c in boundary_cells)    -- exact ST_Distance only here
--   result     = guaranteed ∪ filter_exact(candidates)
```

#### When it is valid

- The boundary-cell covering must be conservative (over-approximating the query region, accounting for H3's geodesic cell-edge curvature and distance metric) so that no true matching point is ever missed (zero false negatives).
- Interior cells may skip exact geometric verification only when the entire cell footprint—including all vertices and geodesic edges—is strictly contained within the query region.
- Both indexed coordinates and query geometries must use the same coordinate reference system (typically WGS-84 / SRID 4326) and consistent distance metric (great-circle/geodesic vs. planar).

#### Pitfalls

- Indexing at too coarse a resolution puts most rows into boundary cells, forcing excessive exact refinement; indexing at too fine a resolution explodes the number of covering cells for large query radii unless multiple resolutions or hierarchical parent cells are supported.
