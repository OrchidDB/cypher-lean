---
id: "col.term-dict-facet-pushdown"
title: "Term-dictionary facet & GROUP BY pushdown"
---

Faceted search and analytical summaries (`GROUP BY`, `COUNT`, `MIN`/`MAX`, array `UNNEST`, and Top-K value counts) over indexed columns typically scan matching rows, decode forward column payloads, and build hash aggregation tables. Term-dictionary pushdown answers these queries directly from an inverted index's term dictionary and posting lists without touching forward column storage.

For unfiltered segments, each term's stored document frequency gives its `COUNT` directly in $O(\text{terms})$ time, and the first and last entries of a sorted term dictionary give `MIN` and `MAX` in $O(1)$. Under a `WHERE` filter, intersecting the filter's `docId` bitmap with each term's posting list computes exact per-term counts, and a bounded min-heap extracts Top-K facets without materializing a full hash table over raw rows.

#### Example

```sql
SELECT category, COUNT(*) AS cnt
FROM products
WHERE in_stock = true
GROUP BY category
ORDER BY cnt DESC
LIMIT 10;
```

```text
-- before: row scan + decode + hash aggregate
TopN(cnt DESC, 10) -> HashAggregate(GROUP BY category, COUNT(*))
  -> Filter(in_stock = true) -> ColumnScan(products.category)

-- after: inverted-index term-dictionary facet pushdown
TopKHeap(10)
  for term in TermDict(products.category):
    cnt = popcount(PostingList(term) ∩ Bitmap(in_stock = true))
```

#### When it is valid

- The grouped or aggregated column is indexed with an exact (keyword/untokenized) term dictionary matching SQL equality and collation, or the query explicitly aggregates over indexed tokens or unnested array elements.
- Multiplicity semantics match the index: document frequency equals `COUNT(*)` only for single-valued columns (for arrays, `UNNEST` counts require per-document term frequencies or deduplicated semantics as specified by the query).
- Deleted rows and `NULL` values are accounted for accurately (e.g., via a live-row bitmap and a separate null-count or null bitmap, since inverted indexes typically omit `NULL`s).
- Only aggregates derivable from term keys and posting-list cardinalities (`COUNT`, `MIN`, `MAX`, `DISTINCT`, Top-K facets) are pushed down; aggregates over other columns require scanning those columns.
