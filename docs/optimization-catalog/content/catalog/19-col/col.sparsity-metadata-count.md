---
id: "col.sparsity-metadata-count"
title: "Sparsity-metadata trivial COUNT for default and NULL predicates"
---

Sparse columns—such as optional error codes, nullable foreign keys, or default-zero flags—often have 99% of their values equal to `NULL` or a column default. Columnar storage engines already record exact per-column non-default (or null) row counts in each immutable part's metadata header to optimize sparse storage layouts.

When a query asks for `COUNT(*)` (or `COUNT(col)`) filtered solely by `col IS NULL`, `col IS NOT NULL`, `col = <default>`, or `col != <default>`, the planner can answer the query directly by summing the exact per-part metadata counts—avoiding reading any column data, bitmaps, or row groups from disk.

#### Example

```sql
-- answered in O(#parts) from part headers without reading error_code data
SELECT COUNT(*)
FROM events
WHERE error_code IS NOT NULL;
```

```text
-- before: reads null-bitmap / column pages for every part
Agg(COUNT(*))
└── Filter(error_code IS NOT NULL)
    └── Scan(events, cols=[error_code])

-- after: sums (part.total_rows - part.null_count[error_code]) across parts
MetadataCount(events, sum(total_rows - null_count['error_code']))
```

#### When it is valid

- Every active data part stores **exact** (not sampled or estimated) total row counts and null/default counts for the referenced column.
- There are no other `WHERE` predicates, no `GROUP BY` (unless grouping by a part-constant partition key), and no unapplied row-level deletions (tombstones/delete bitmaps) or active MVCC visibility filters that would make part-level totals inaccurate.
- For `col = <default>` / `col != <default>` on a nullable column, the metadata distinguishes `NULL` from the non-null default value so three-valued SQL logic is preserved.
