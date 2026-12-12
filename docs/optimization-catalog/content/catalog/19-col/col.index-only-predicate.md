---
id: "col.index-only-predicate"
title: "Index-only predicate injection for scoring"
---

Queries that filter or rank rows by full-text relevance or vector similarity—such as `bm25(body, 'search') > 2.5` or `cosine_distance(embedding, q) < 0.2`—often reference the same scoring function in both the `WHERE` filter and the `ORDER BY` or `SELECT` list. When the storage engine's inverted or vector index already computes scores while filtering candidates, re-evaluating the scoring expression in the relational filter or projection layer duplicates expensive tokenization or vector math and may force reading raw text or embedding columns from forward storage.

Index-only predicate injection pushes the scoring predicate into the index scan as an index-only predicate and binds the index-computed score to a virtual column. The relational layer removes the redundant filter evaluation and reads the virtual score column directly, eliminating both duplicate CPU computation and unnecessary forward-column I/O.

#### Example

```sql
SELECT doc_id, bm25(body, 'columnar index') AS score
FROM articles
WHERE bm25(body, 'columnar index') > 2.0
ORDER BY score DESC
LIMIT 20;
```

```text
-- before: index finds candidates, then relational layer re-reads body and recomputes bm25
TopN(score DESC, 20)
  -> Project(doc_id, bm25(body, 'columnar index') AS score)
    -> Filter(bm25(body, 'columnar index') > 2.0)
      -> IndexScan(articles.body) + ColumnScan(articles.body)

-- after: index computes score once and exposes virtual __score column
TopN(__score DESC, 20)
  -> Project(doc_id, __score AS score)
    -> IndexScan(articles.body, index_only_pred: bm25 > 2.0, emit: __score)
```

#### When it is valid

- The index computes the exact same scoring function, metric, and parameters as the SQL expression (for example, exact vector distance or exact BM25 with matching analyzer and corpus statistics).
- For approximate or quantized indexes (such as PQ/SQ vector indexes), injecting an index-only predicate is only valid if the query accepts approximate scores; if exact scores or exact threshold filtering are required, a verification/re-ranking pass over exact vectors must remain.
- The underlying column (`body` or `embedding`) is not needed by any other expression in the query; otherwise, the forward column must still be read, though duplicate score computation is still avoided.
