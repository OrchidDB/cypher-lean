---
id: "access.custom-index-method"
title: "Pattern-matched custom index methods in join search"
---

Instead of hard-coding optimizer rules for each specialized index type (full-text search, sparse/dense vector ANN, geospatial, JSON), the planner exposes a declarative **index-method registry** that matches arbitrary `SELECT` filter/sort/limit patterns against attached custom indexes and returns costed access-path candidates directly into the main DP/greedy join-order search. This lets specialized search indexes compete on equal footing with B-tree scans and joins.

#### Example

```sql
-- Query matching a registered FTS or vector custom index method
SELECT id, title
FROM docs
WHERE fts_match(body, 'incremental view')
ORDER BY fts_score(body, 'incremental view') DESC
LIMIT 10;

-- Plan:
--   CustomIndexScan(docs_fts_idx, pattern=fts_match+topK(10))
--   instead of TableScan(docs) + Filter + Sort + Limit
```

#### When it is valid

- The registered index method must guarantee semantic equivalence (or explicitly opted-in approximate semantics for ANN) for the matched predicate, ordering, and `LIMIT` pattern.
- The custom index must be up to date with the current transaction snapshot (including transactional/MVCC visibility).
- Cost estimates returned by the index method must be calibrated to the same cost units as table and B-tree scans.
