---
id: "phys.lazy-final"
title: "Lazy FINAL deduplication for replacing merge tables"
---

In LSM-style versioned/replacing merge tables, `SELECT ... FINAL` merges overlapping sorted data parts on the fly to keep only the latest version of each primary key. Reading all requested payload columns during that merge wastes I/O and memory on superseded rows that will immediately be discarded. **Lazy `FINAL`** first reads only the primary-key and version columns (plus any `WHERE` filter columns), performs the merge-deduplication to identify surviving row positions, and then lazily fetches the wide payload columns only for the winning rows; the trade-off is random/sparse reads on payload columns, so it helps most when duplication or filtering is high and payload columns are wide.

#### Example

```sql
-- Table events(id, version, payload_json, metrics_blob) with multiple unmerged versions per id
SELECT id, payload_json, metrics_blob
FROM events FINAL
WHERE id BETWEEN 1000 AND 2000;

-- before: reads id, version, payload_json, metrics_blob for ALL versions, then deduplicates
-- Filter -> MergingFinal(all columns) -> Scan events

-- after: deduplicates using only (id, version), then fetches payload columns for surviving rows
-- LazyMaterialize(payload_json, metrics_blob) -> MergingFinal(id, version, row_loc) -> Scan events(id, version)
```

#### When it is valid

- The table uses primary-key/version deduplication semantics (`FINAL` on a replacing or collapsing merge engine) where surviving rows can be determined solely from key, version, and sign columns.
- Payload columns are stored in a columnar layout that supports random or granule-level positional lookups by row ID/mark.
- Most beneficial when rows have many unmerged versions or wide payload columns; if nearly every row survives, eager sequential reads may be faster than positional fetches.
