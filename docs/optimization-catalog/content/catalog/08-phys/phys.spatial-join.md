---
id: "phys.spatial-join"
title: "KDB-tree partitioned spatial join"
---

Joins with geometric predicates such as `ST_Contains(region.geom, pt.geom)`, `ST_Intersects(a.geom, b.geom)`, or `ST_Distance(a.geom, b.geom) <= r` have no equality key, so standard planners fall back to an $O(|A| \times |B|)$ nested-loop cross join with a post-join filter. Extracting the spatial predicate into a dedicated **SpatialJoin** operator builds an in-memory **R-tree** (or flat bounding-box index) on the build side's envelopes so each probe geometry tests only overlapping candidates. In distributed execution, a **KDB-tree** spatial partitioner samples build-side bounding boxes to divide 2D space into balanced spatial tiles, routing both sides by tile overlap (replicating geometries that straddle tile boundaries and deduplicating matches) so each worker performs a local R-tree join in parallel.

#### Example

```sql
-- Point-in-polygon join between GPS pings and delivery zones
SELECT p.ping_id, z.zone_name
FROM gps_pings p
JOIN delivery_zones z
  ON ST_Contains(z.boundary, p.location);

-- before: cross join evaluates ST_Contains on every (ping, zone) pair
-- Filter(ST_Contains(z.boundary, p.location)) -> CrossJoin -> [Scan gps_pings, Scan delivery_zones]

-- after: KDB-tree spatial repartitioning + per-partition R-tree SpatialJoin
-- SpatialJoin(ST_Contains, R-tree on z.boundary)
--   ├── Probe: SpatialRepartition(KDB-tree) -> Scan gps_pings
--   └── Build: SpatialRepartition(KDB-tree) -> Scan delivery_zones
```

#### When it is valid

- The join predicate is an inner or left outer join containing a supported bounding-box-filterable spatial predicate (`ST_Contains`, `ST_Within`, `ST_Intersects`, `ST_Crosses`, `ST_Touches`, or bounded `ST_Distance <= r` with a non-negative radius `r` used to expand envelopes).
- When geometries span multiple KDB-tree tiles, the operator must deduplicate matches (for example, using reference-point deduplication on the intersection of the two envelopes) so straddling pairs are emitted only once.
- For `LEFT OUTER JOIN`, unmatched probe rows spanning multiple tiles must be reconciled so at most one null-extended row is emitted.
