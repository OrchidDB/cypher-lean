---
id: "col.ann-result-cache"
title: "Filtered ANN vector search result cache"
---

Approximate nearest-neighbor (ANN) graph or IVF traversal over vector indexes is CPU-intensive, especially when combined with structured pre-filters (`WHERE category = 'shoes' AND in_stock = true`). In recommendation, RAG, and semantic-search workloads, identical or repeated query vectors with the same pre-filter mask frequently hit the same immutable storage segments across concurrent or recurring requests.

An ANN result cache memoizes per-segment Top-$K$ or radius-search results (the matching `(row_id, distance)` list) keyed by the segment ID, query vector, search parameters (`K`, radius, `efSearch`/`nprobe`), and a fast cryptographic/64-bit hash (e.g. XXH3) of the pre-filter row-ID bitmap. On a cache hit, the segment skips ANN graph traversal entirely and returns the cached row IDs and distances immediately.

#### Example

```sql
-- repeated filtered semantic search over immutable segments
SELECT item_id, title
FROM products
WHERE category = 'shoes' AND price < 150
ORDER BY cosine_distance(embedding, :q_vec) ASC
LIMIT 20;
```

```text
-- segment-level cache lookup before ANN index traversal:
key = (segment_id=42, metric=cosine, K=20, ef=64,
       hash(q_vec), xxh3(prefilter_bitmap))
-- hit  -> return cached [(row_id, dist), ...] directly, skip ANN traversal
-- miss -> run ANN search with prefilter_bitmap, store result in LRU cache
```

#### When it is valid

- Each cached segment is immutable (or its cache key includes a segment version/generation ID) so inserts, updates, or compactions never return stale row IDs.
- The cache key incorporates every parameter that affects the ANN result: query vector bytes, distance metric, `K` or distance threshold, ANN tuning parameters (e.g. `efSearch`), and the exact pre-filter bitmap (using a collision-resistant hash or verifying bitmap equality on lookup).
- For non-deterministic ANN indexes, caching assumes the caller accepts reusing a valid prior approximate result for identical inputs.
- Memory is bounded by an eviction policy (e.g. LRU) and entries are invalidated when a segment is dropped or compacted.
