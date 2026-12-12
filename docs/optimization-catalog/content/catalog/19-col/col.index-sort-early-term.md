---
id: "col.index-sort-early-term"
title: "Index-sorted segment early termination"
---

When storage segments are physically written in a known index sort order (for example, `ts DESC` or `(priority ASC, created_at DESC)`), scanning a segment in document-ID order visits rows already sorted by that key. For an `ORDER BY ... LIMIT k` query whose ordering matches a prefix of the segment's physical sort order, each segment only needs to emit its first `k` matching rows—once `k` live rows pass the filter, the scan of that segment terminates immediately.

Across multiple segments, the engine merges at most `k` candidates from each segment (or visits segments in order of their extreme `min`/`max` sort values and stops as soon as no remaining segment can beat the `k`-th item in the global heap). This avoids touching the tail of large segments and eliminates full sorting and scoring over millions of older or lower-priority rows.

#### Example

```sql
-- segments physically sorted by (ts DESC)
SELECT event_id, ts, message
FROM logs
WHERE level = 'ERROR'
ORDER BY ts DESC
LIMIT 20;
```

```text
-- before: scan all matching ERROR rows in every segment, maintain top-20 heap

-- after:
-- segment 1 (ts in [11:00..12:00]): scan in doc-ID order, stop after 20th ERROR row
-- segment 2 (ts in [10:00..11:00]): if 20th row from segment 1 has ts > 11:00, skip segment 2
```

#### When it is valid

- The segment's physical sort order must match the query's `ORDER BY` prefix, including sort direction (`ASC`/`DESC`), collation, and `NULLS FIRST`/`NULLS LAST` placement.
- Filters must be evaluated during the ordered scan so that early termination counts only rows that satisfy the `WHERE` clause and are not marked deleted.
- As with dynamic threshold pruning, exact total hit counts or global aggregations cannot be computed from an early-terminated scan alone; if requested, the scan must continue (or answer counts separately).

#### Pitfalls

- If the filter is very selective and matches only near the end of a segment, early termination still scans until `k` matches are found; combining it with zone maps or inverted indexes avoids scanning non-matching blocks.
- Multi-valued fields (arrays) require clear min/max sort-mode alignment between index-time sorting and query-time `ORDER BY` semantics.
