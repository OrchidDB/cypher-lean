---
id: "col.direct-text-index-read"
title: "Direct virtual-column read from inverted text index"
---

When a query filters on a full-text predicate over a large string column (such as log messages or document bodies) without projecting the raw text itself, traditional index-assisted scans use the inverted index to prune row groups or granules, then still read and decompress the raw string column to re-evaluate the predicate row-by-row.

Direct inverted-index reading evaluates the full-text predicate solely from the index's token posting lists (intersecting or unioning row-ID bitmaps for the query tokens) and materializes the result as a virtual boolean column attached to the scan. Because the predicate is resolved directly from the index, the raw string column is never read or decompressed at all.

#### Example

```sql
-- raw body column is filtered but never projected
SELECT event_time, service
FROM logs
WHERE has_all_tokens(body, ['timeout', 'checkout']);
```

```text
-- before: inverted index prunes granules, then reads & scans raw body column
Filter(has_all_tokens(body, ['timeout','checkout']))
└── ColumnScan(logs, cols=[event_time, service, body], skip_idx=text_idx)

-- after: posting lists produce virtual boolean column; body is never read
Filter(_text_match_0 = true)
└── ColumnScan(logs, cols=[event_time, service],
               virtual_cols=[_text_match_0 := TextIndexEval(text_idx, ['timeout','checkout'])])
```

#### When it is valid

- The inverted index is exact (not a lossy bloom or n-gram filter) and uses the exact same tokenizer, case-folding, and normalization rules as the query predicate.
- For phrase or proximity queries, the index stores token positions (or direct read is restricted to bag-of-tokens predicates like `has_token` / `has_all_tokens` / `has_any_token`).
- The raw text column is not needed by any other predicate, projection, or aggregation above the scan; if it is needed for surviving rows, late materialization can still defer reading it until after the virtual boolean filter runs.
