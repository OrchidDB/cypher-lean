---
id: "col.virtual-column-pushdown"
title: "Virtual column and index-score projection pushdown"
---

Hybrid search queries combine full-text relevance (`MATCH(...)`, `BM25(col, query)`) or vector similarity (`L2_DISTANCE(vec, :q)`) with filters, sorting, and projection. If the planner treats these expressions as ordinary post-scan projections, the scan must read the raw document text or full-precision vector columns from disk just to recompute scores that the inverted or vector index already produced during candidate retrieval.

Virtual column pushdown rewrites index-computable predicates and scoring expressions into synthetic virtual columns produced directly by the table scan operator. The scan populates each virtual column straight from the inverted index (match flags, BM25 scores) or vector index (approximate/exact distances) and drops the underlying raw text or vector column from the scan's column list whenever no other operator requires it.

#### Example

```sql
SELECT doc_id, title, bm25(body, 'distributed consensus') AS score
FROM articles
WHERE match_phrase(body, 'distributed consensus')
ORDER BY score DESC
LIMIT 20;
```

```text
-- before: scan reads raw body column to recompute match and BM25 score
TopN(score DESC, limit=20)
└── Project(doc_id, title, bm25(body, 'distributed consensus') AS score)
    └── Filter(match_phrase(body, 'distributed consensus'))
        └── TableScan(articles, cols=[doc_id, title, body])

-- after: scan emits virtual _match and _score from inverted index; body dropped
TopN(_score DESC, limit=20)
└── TableScan(articles, cols=[doc_id, title],
              virtual=[_match := idx_match('distributed consensus'),
                       _score := idx_bm25('distributed consensus')],
              filter=[_match = true])
```

#### When it is valid

- An index exists on the target column that supports the exact predicate or scoring function (including matching tokenizer, similarity metric, and query parameters).
- The score or match value computed by the index is semantically equivalent to evaluating the expression over the stored column (or approximate index scoring is explicitly permitted by the query/function contract).
- The raw base column is only pruned from the scan's read list if no remaining predicate, projection, or downstream operator references it.
