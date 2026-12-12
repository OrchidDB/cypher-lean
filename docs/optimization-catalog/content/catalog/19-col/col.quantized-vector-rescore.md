---
id: "col.quantized-vector-rescore"
title: "Two-stage quantized vector shortlist and lazy rescoring"
---

Exact or approximate Top-$K$ similarity search over high-dimensional floating-point embeddings (`float32` vectors of 768–1536 dimensions) is heavily I/O- and memory-bandwidth-bound: scanning millions of full-precision vectors reads gigabytes of data just to discard all but a handful of candidates.

Two-stage quantized rescoring stores a compact quantized representation alongside the full-precision vectors (for example, 1-bit binary quantization, 8-bit scalar quantization, or product quantization—8× to 32× smaller). Stage 1 scans only the quantized codes (or an index built over them) to retrieve an oversampled candidate shortlist of size $\alpha K$ (e.g. $4K$–$10K$). Stage 2 lazily fetches the full-precision vectors for only those $\alpha K$ row IDs and computes exact distances to produce the final Top-$K$ ranking.

#### Example

```sql
SELECT doc_id, title
FROM documents
ORDER BY cosine_distance(embedding, :query_vec) ASC
LIMIT 10;
```

```text
-- before: scans all 10M full float32 embeddings (60 GB)
TopN(cosine_distance(embedding, :q), limit=10)
└── Scan(documents, cols=[doc_id, title, embedding_f32])

-- after: scan 8-bit quantized codes for top 100, lazy-fetch f32 for 100 rows
TopN(cosine_distance(embedding_f32, :q), limit=10)
└── LazyFetch(documents, cols=[title, embedding_f32])
    └── QuantizedTopN(approx_dist(embedding_q8, :q), limit=100)
        └── Scan(documents, cols=[doc_id, embedding_q8])
```

#### When it is valid

- Because quantization introduces bounded distance approximation error, two-stage rescoring is an **approximate** nearest-neighbor (ANN) execution strategy unless the distance bound is provably tight (e.g. an admissible lower bound with exact branch-and-bound pruning).
- It must only be enabled when approximate vector search is requested or configured, with the oversampling factor $\alpha$ chosen to meet the target recall.
- Any `WHERE` filters must be applied before or integrated with Stage 1 (pre-filtering), otherwise Stage 1's $\alpha K$ shortlist may shrink below $K$ after filtering.
