---
id: "col.tsdb-post-agg-dim-extract"
title: "Post-Aggregation Time-Series Dimension Extraction"
---

In time-series storage, rows belonging to the same time series share an identical set of dimension (label/tag) values—such as `host`, `region`, `service`, and `env`—and are assigned a compact per-segment or global `series_id`. When a query groups by several dimension columns, reading, decoding, and hashing all of those string columns for every single sample row dominates CPU and memory bandwidth.

Post-aggregation time-series dimension extraction replaces the multi-column grouping key with the compact `series_id` during the scan and records one representative row ID (e.g., the first matching `doc_id`) per `series_id`. Only after per-series aggregation finishes does the engine fetch the actual dimension column values once per surviving series using those representative row IDs, and then merges any series that share the same subset of projected dimensions.

#### Example

```sql
-- metrics(series_id BIGINT, host STRING, region STRING, ts TIMESTAMP, cpu DOUBLE)
-- host and region are constant within each series_id
SELECT host, region, AVG(cpu)
FROM metrics
WHERE ts >= TIMESTAMP '2026-10-01'
GROUP BY host, region;
```

```text
-- before: decode and hash (host, region) for every sample row
Scan(host, region, cpu) -> HashAgg(key=(host, region): AVG(cpu))

-- after: group by compact series_id + first doc_id; decode (host, region) once per series
Scan(series_id, doc_id, cpu)
  -> SeriesAgg(key=series_id: AVG(cpu), first_doc=MIN(doc_id))
  -> FetchDims(host, region at first_doc)
  -> FinalMergeAgg(key=(host, region): AVG(cpu))
```

#### When it is valid

- Every deferred dimension column is functionally determined by `series_id` (strictly constant for all rows sharing a `series_id` within the segment).
- All aggregate functions are decomposable (e.g., `SUM`, `COUNT`, `MIN`, `MAX`, `AVG` via `(sum, count)`) if multiple distinct `series_id`s can map to the same projected subset of dimensions and require a final merge step. If the `GROUP BY` includes all identifying dimensions of the series (a 1:1 mapping), even the final merge step can be skipped.
- Non-constant fields (such as timestamp buckets or metric values) remain evaluated per row as usual.
