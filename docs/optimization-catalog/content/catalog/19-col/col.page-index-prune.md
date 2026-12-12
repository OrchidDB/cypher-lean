---
id: "col.page-index-prune"
title: "Column page and granule index pruning"
---

Coarse file-level or row-group-level zone maps often fail to skip a multi-megabyte row group if even a single row inside it falls within the query's range. Finer-grained page indexes, offset indexes, and sparse mark/granule indexes store per-page or per-granule metadata—minimum and maximum values, null counts, and byte offsets—for every few thousand rows inside a row group or column file. Before issuing reads for column pages, the scan evaluates the predicate against the page index to compute the exact row-id ranges of surviving pages, then issues byte-range reads only for those pages across both filter and payload columns.

This eliminates both unnecessary I/O and decompression inside partially matching row groups. On sorted or clustered data, a point or narrow range query reads a single 8–64 KB page per column instead of an entire 128 MB row group.

#### Example

```sql
-- events(ts TIMESTAMP, user_id BIGINT, payload STRING) -- 100k-row group split into 10 pages
SELECT user_id, payload FROM events
WHERE ts >= TIMESTAMP '2026-11-05 14:00:00' AND ts < TIMESTAMP '2026-11-05 14:05:00';
```

```text
page  rows          ts.min               ts.max               action
p0    0..9,999      2026-11-05 12:00:00  2026-11-05 12:35:00  -> skip (ts.max < low)
...
p4    40,000..49,999 2026-11-05 13:58:00 2026-11-05 14:12:00  -> read byte range for ts, user_id, payload
p5    50,000..59,999 2026-11-05 14:12:01 2026-11-05 14:40:00  -> skip (ts.min >= high)
```

#### When it is valid

- Every page's min/max bounds are exact or conservative supersets of all non-null values in that page, under the exact type, signedness, and collation order of the query predicate.
- `NULL`-only pages (detected via `null_count == page_row_count`) can be skipped for any null-rejecting predicate (`=`, `<`, `>`, `BETWEEN`), while pages with `null_count == 0` can be skipped for `IS NULL`.
- Because different columns in a columnar file have different page boundaries (a wide string column splits into more pages than a 4-byte integer column), the scan must map surviving row-id ranges from the pruned filter column through each payload column's offset index to locate the intersecting payload pages.
- Floating-point `NaN` and `-0.0`/`+0.0` rules must be respected so pages with `NaN` are not falsely pruned on predicates that can match `NaN`.

#### Pitfalls

- If a column is completely unsorted within a row group, nearly every page overlaps the query range, so fetching and decoding the page index adds metadata I/O without skipping payload pages.
- Very small surviving gaps between pages can fragment storage reads into many tiny I/O requests unless adjacent byte ranges are coalesced.
