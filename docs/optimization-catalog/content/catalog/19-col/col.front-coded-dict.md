---
id: "col.front-coded-dict"
title: "Front-coded string dictionary compression"
---

Dictionary-encoded string columns replace repeated strings with compact integer IDs, but when a column has high cardinality—such as URLs, file paths, or UUID-prefixed keys—the sorted dictionary itself can consume hundreds of megabytes of memory and disk. Compressing the entire dictionary as one opaque block (e.g. with ZSTD or LZ4) saves space but destroys $O(\log N)$ binary search for point lookups and range predicates.

Front-coded dictionary compression groups sorted dictionary entries into small fixed-size buckets (typically 8–16 strings per bucket). The first string in each bucket is stored uncompressed as the bucket leader; each subsequent entry stores only its shared-prefix length with the previous string plus the differing suffix. Point and range lookups binary-search the uncompressed bucket leaders in $O(\log(N/B))$ time and then linearly decode at most $B-1$ entries inside the single matching bucket, achieving high compression while preserving fast random access and ordered range scans.

#### Example

```text
-- before: flat sorted dictionary (stores full repeated prefixes)
[0] "/api/v1/orders/create"
[1] "/api/v1/orders/delete"
[2] "/api/v1/orders/list"
[3] "/api/v1/orders/update"

-- after: front-coded bucket (bucket size B=4, leader + (prefix_len, suffix))
leader[0] = "/api/v1/orders/create"
  +1: (15, "delete")
  +2: (15, "list")
  +3: (15, "update")
```

#### When it is valid

- The dictionary is **sorted** in the column's comparison order (lexicographic byte order or the column's collation), so binary search over bucket leaders is exact for both equality (`=`, `IN`) and range (`<`, `BETWEEN`, `LIKE 'prefix%'`) predicates.
- The dictionary is immutable once built (standard for closed columnar segments/row groups); mutable segments either use an uncompressed staging dictionary or rebuild the front-coded dictionary on flush/compaction.
- Random access by dictionary ID `id` computes `bucket = id / B` and decodes `id % B` delta entries sequentially from `leader[bucket]`, keeping lookup latency bounded by $O(B)$.
