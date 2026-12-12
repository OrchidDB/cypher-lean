---
id: "col.count-inclusion-exclusion"
title: "Inclusion-exclusion & metadata posting count rewrite"
---

Computing `COUNT(*)` over dense disjunctions or conjunctions of indexed predicates typically materializes and unions or intersects large `docId` posting lists. When the engine maintains exact per-term document frequencies in the inverted-index term dictionary, it can rewrite counting queries using set-cardinality identities to avoid touching dense posting lists altogether.

For a disjunction of two predicates, applying the inclusion-exclusion identity $|A \cup B| = |A| + |B| - |A \cap B|$ replaces a dense union with two $O(1)$ metadata lookups (`|A|`, `|B|`) minus a smaller intersection `|A ∩ B|` (which can also use skip-lists). Similarly, for an `IN` list or `OR` of distinct values on a single-valued column, the sets are mutually exclusive, so `COUNT(*)` reduces directly to summing the term-dictionary document frequencies without reading any posting lists.

#### Example

```sql
-- Mutually exclusive single-valued terms:
SELECT COUNT(*) FROM orders WHERE status IN ('shipped', 'delivered');
-- -> doc_freq('shipped') + doc_freq('delivered')  (0 posting-list reads)

-- Dense disjunction on two columns:
SELECT COUNT(*) FROM events WHERE is_mobile = true OR is_logged_in = true;
```

```text
-- before: union two large bitmaps then popcount
PopCount(Union(PostingList(is_mobile=true), PostingList(is_logged_in=true)))

-- after: metadata counts minus smaller intersection
doc_freq(is_mobile=true) + doc_freq(is_logged_in=true)
  - PopCount(Intersect(PostingList(is_mobile=true), PostingList(is_logged_in=true)))
```

#### When it is valid

- Term-dictionary document frequencies are exact for the current query snapshot, with no uncompacted deletions or uncommitted rows (or with deleted-row counts subtracted accurately).
- Summing document frequencies for `IN` / `OR` on the same column requires mutual exclusivity per row: the column must be single-valued with exact (untokenized) indexing—not a multi-valued array or tokenized full-text column where a single row can contain multiple terms.
- No additional unindexed `WHERE` predicate restricts the counted rows; if a residual filter exists, posting lists must still be intersected with the filter's `docId` bitmap.
- For `COUNT(col)` rather than `COUNT(*)`, `NULL` values in `col` must be excluded (which holds automatically when the counted predicate already requires `col` to be non-null).
