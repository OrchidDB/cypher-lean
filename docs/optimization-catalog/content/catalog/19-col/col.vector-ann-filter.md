---
id: "col.vector-ann-filter"
title: "Selectivity-based filtering for hybrid ANN vector search"
---

Hybrid queries combine approximate nearest-neighbor (ANN) vector similarity search (e.g., HNSW graphs or IVF-PQ lists) with structured columnar or inverted-index filters (`WHERE category = 'shoes' AND price < 100 ORDER BY l2_distance(embedding, :q) LIMIT 10`). Evaluating the filter in the wrong order is catastrophically slow or inaccurate: post-filtering an unconstrained ANN search can return fewer than `k` results when the filter is selective, whereas pre-filtering and brute-force scoring all passing rows is slow when the filter matches millions of rows.

A cost- and selectivity-based hybrid planner chooses dynamically among three strategies per segment or query:
1. **Pre-filter + exact scan** when filter selectivity is very high (few passing rows), skipping the ANN index altogether.
2. **In-graph / single-stage filtered ANN traversal** when selectivity is moderate, passing the filter's matching-doc bitmap into HNSW or IVF traversal so graph hops still explore neighbors while only accepting live, filter-passing candidates into the top-`k` queue.
3. **Post-filter (with iterative over-fetch)** when selectivity is low (most rows pass), running fast unconstrained ANN search and verifying the predicate on the returned candidates.

#### Example

```sql
SELECT product_id, title
FROM products
WHERE tenant_id = 7 AND in_stock = true
ORDER BY cosine_distance(embedding, :query_vec)
LIMIT 10;
```

```text
-- selectivity s = |matching_docs| / |segment_docs|
-- s < 0.01  -> PreFilterBitmap(tenant_id=7 AND in_stock) -> ExactVectorTopK(10)
-- 0.01..0.5 -> FilteredHNSWSearch(bitmap=PreFilterBitmap, k=10)
-- s > 0.5   -> HNSWSearch(k=10 * oversample) -> PostFilter(tenant_id=7 AND in_stock) -> Limit(10)
```

#### When it is valid

- The filter predicate must be evaluable into a fast per-segment membership test (e.g., roaring bitmap or live-doc bitset) before or during ANN traversal.
- Post-filtering must guarantee `k` results (when at least `k` matching rows exist) by iteratively expanding the ANN search or falling back to filtered traversal if the initial batch yields fewer than `k` survivors.
- Deleted documents must be excluded from both the ANN candidate queue and any exact fallback scan.

#### Pitfalls

- Naive HNSW filtering that refuses to traverse through non-matching nodes can disconnect the graph and collapse recall; in-graph traversal must still follow edges through filtered-out nodes while only adding matching nodes to the result heap.
- Poor selectivity estimates on correlated predicates can pick post-filtering when almost no rows match, causing repeated over-fetch retries.
