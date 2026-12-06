---
id: "access.search-index"
title: "Vector / fulltext SEARCH leaf planning"
---

Prioritised planning of ANN vector and fulltext index searches for SEARCH sub-clauses, with implied IS NOT NULL predicates solved by the index.

#### Example

```cypher
MATCH (m:Movie) SEARCH m IN (VECTOR INDEX moviePlots FOR $emb LIMIT 10)
-- NodeVectorIndexSearch(m, moviePlots, $emb, 10)
```
