---
id: "col.late-decode"
title: "Lazy column decoding and late materialization"
---

In a columnar scan, most columns referenced in `SELECT`, `GROUP BY`, or join payloads are not needed to evaluate the `WHERE` clause. Lazy decoding (columnar late materialization) reads and decodes only the filter columns first, builds a row-id list or selection vector of surviving rows, and only then fetches, decompresses, and decodes the remaining payload columns—skipping entire pages or blocks that contain zero surviving rows and selectively decoding only the matching offsets within surviving pages.

When a filter is selective, most I/O, general-purpose decompression (LZ4, Zstd), and variable-length string decoding for wide payload columns disappears completely. Even when a page contains a few matching rows, random-access or skip-aware decoding avoids materializing the non-matching rows in memory.

#### Example

```sql
-- logs(ts TIMESTAMP, level STRING, service STRING, message STRING, stacktrace STRING)
SELECT ts, message, stacktrace FROM logs WHERE level = 'FATAL' AND service = 'billing';
```

```text
-- before: read and decode all 5 columns for every row in the row group, then filter
ReadAndDecode(ts, level, service, message, stacktrace) -> Filter(level='FATAL' AND service='billing')

-- after: decode filter columns first, then fetch/decode payload columns only for matching rows
FilterScan(level='FATAL' AND service='billing') -> matching_row_ids (e.g. 12 of 65,536)
  -> LazyFetchDecode(ts, message, stacktrace, row_ids=matching_row_ids)
```

#### When it is valid

- Every column in a row group, stripe, or segment is aligned by logical row position (row ID) so a selection vector produced from one column uniquely addresses the corresponding rows in all other columns.
- Filter evaluation has no side effects and does not depend on any deferred payload column.
- Nullability and encoding metadata for deferred columns support skipping to arbitrary row offsets (or decoding only pages intersecting the surviving row-id set).
- If a deferred expression can raise a runtime error (e.g., division by zero or invalid cast) on filtered-out rows, lazy decoding is not just faster—it is required to preserve SQL's filter-before-project semantics.

#### Pitfalls

- When a filter is unselective (e.g., keeps >50% of rows), gathering scattered row IDs from compressed pages can cost more CPU than sequential bulk decoding, so engines switch between selective gather and full-page decode based on the surviving fraction.
- Crossing a row-reordering operator (like a sort or hash join) before materialization requires carrying row IDs and can turn sequential column reads into random I/O.
