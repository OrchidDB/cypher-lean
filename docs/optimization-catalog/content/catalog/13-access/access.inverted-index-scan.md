---
id: "access.inverted-index-scan"
title: "Inverted index scan & inverted join"
---

Queries over semi-structured and rich data types—JSONB containment (`@>`), array overlap/containment, full-text/trigram substring matching (`LIKE '%foo%'`), and spatial predicates (`ST_Intersects`)—cannot use standard single-key B-tree seeks. An inverted index maps individual decomposed elements (JSON paths/values, array elements, 3-character trigrams, or spatial cell IDs) to lists of matching primary keys.

This optimization translates those predicates into constrained inverted index scans: intersecting posting lists for conjunctive elements, using histogram-guided minimal-span selection to pick the most selective path/trigram first, and planning *inverted lookup joins* where outer rows supply dynamic JSONB/array/spatial values to probe the inner table's inverted index. Instead of scanning and parsing every document or geometry in the base table, the engine reads only the tiny set of candidate primary keys.

#### Example

```sql
-- schema: docs(id PK, meta JSONB, title TEXT), inverted index ix_meta(meta)
SELECT id, title
FROM docs
WHERE meta @> '{"category": "books", "in_stock": true}';
```

```text
-- before                                       -- after
Filter(meta @> '{"category":"books",...}')      IndexJoin(docs@PK)
  TableScan(docs)                                 InvertedIndexScan(ix_meta,
                                                    spans: [/category/"books"] ∩ [/in_stock/true])
```

#### When it is valid

- The inverted index must cover the exact column, operator family (e.g., JSONB containment, array overlap, trigram, or geospatial), and collation/encoding used by the predicate.
- Because inverted indexes can be *lossy* (e.g., trigram decomposition matches supersets of `LIKE '%abc%'`, spatial cells over-approximate polygons, or JSONB path indexing may not distinguish sibling array elements), a residual recheck filter on the base row is required whenever the index spans are not exact.
- For `NULL` or empty-container predicates (such as `arr && '{}'` or `meta @> '{}'`), span generation must handle empty/universal sets carefully so it does not scan the entire index unnecessarily or drop valid rows.
- Cost-based trade-off: when a predicate decomposes into many low-selectivity posting lists (e.g., common trigrams or `"in_stock": true`), intersecting huge posting lists can be slower than a sequential scan; histogram-guided span selection mitigates this by picking only the most selective spans and rechecking the rest on the base row.
