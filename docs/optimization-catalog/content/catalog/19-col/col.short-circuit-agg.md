---
id: "col.short-circuit-agg"
title: "Index point-count shortcutting for aggregations"
---

Many analytical and search aggregations—such as date histograms, range buckets, `terms` / `GROUP BY` frequency counts, and match-all counts—only count matching documents per bucket without computing row-level expressions or metric sums. Instead of iterating over every matching document ID and probing columnar doc values to increment bucket counters, the engine reads counts directly from index metadata structures: term document frequencies (`docFreq`) in an inverted index, or interior node point counts (`docCount`) in a BKD / kd-tree range index.

When an entire BKD leaf or interior subtree falls completely inside a histogram bucket (e.g., a 1-hour time interval), the engine adds the subtree's pre-stored point count in O(1) and skips descending into its children. Similarly, for an unfiltered `GROUP BY` on an indexed keyword column, reading the term dictionary's `docFreq` per term answers the entire aggregation without touching posting lists or doc values.

#### Example

```sql
-- hourly count histogram over a 24-hour window on an indexed timestamp column
SELECT date_trunc('hour', ts) AS bucket, COUNT(*)
FROM events
WHERE ts >= TIMESTAMP '2026-11-01 00:00:00' AND ts < TIMESTAMP '2026-11-02 00:00:00'
GROUP BY 1;
```

```text
-- before: iterate all 50M matching doc IDs, read ts doc-values, increment hour bucket

-- after (BKD point-count shortcut):
-- traverse BKD tree for ts:
--   subtree [03:00..03:59] entirely inside hour-3 bucket -> bucket[3] += subtree.docCount (skip subtree)
--   boundary leaves straddling hour edges -> scan only boundary points
```

#### When it is valid

- The segment must have no active deleted documents (or deletions must be accounted for separately), because index term `docFreq` and BKD subtree point counts include deleted docs until compaction.
- The query must have no additional selective filters beyond the index being traversed (i.e., match-all or pure range filter on that single field), and no sub-aggregations that require reading other columns per document.
- Each document must contribute at most one value to the indexed field (single-valued field) when counting documents rather than value occurrences; multi-valued fields can inflate point counts relative to `COUNT(*)`.

#### Pitfalls

- Multi-valued fields in a BKD tree store one point per value, so summing subtree point counts overcounts documents that contain multiple values in the same bucket unless the index tracks distinct document counts per node.
- Even a single deleted document in a segment invalidates raw `docFreq` shortcuts unless the engine checks whether deleted doc IDs intersect the posting list or falls back to doc-by-doc counting for that segment.
