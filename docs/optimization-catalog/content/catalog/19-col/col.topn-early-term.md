---
id: "col.topn-early-term"
title: "Top-K dynamic threshold and Block-Max pruning"
---

When evaluating a Top-K query (`ORDER BY score DESC LIMIT k` or `ORDER BY metric ASC LIMIT k`), the engine maintains a bounded priority queue of the best `k` rows seen so far. Once the heap fills with `k` rows, the worst element in the heap establishes a competitive threshold `θ` that improves monotonically as better candidates arrive.

Dynamic threshold pruning feeds `θ` back down into the scan or search layer. In columnar scans, any row group or page whose `[min, max]` range on the sort column cannot beat `θ` is skipped before decompression. In inverted-index search (WAND and Block-Max WAND / BMW), each posting list stores per-block upper bounds on term score; if the sum of upper bounds for a document block cannot exceed `θ`, the engine advances past the entire block without scoring or decoding postings inside it.

#### Example

```sql
-- ranked full-text or metric top-K query
SELECT doc_id, bm25_score(body, 'columnar storage') AS score
FROM articles
WHERE body MATCH 'columnar storage'
ORDER BY score DESC
LIMIT 10;
```

```text
-- before: decode & score every document matching 'columnar' OR 'storage', keep top 10

-- after (Block-Max WAND):
-- heap fills with 10 docs -> threshold θ = 4.82
-- block [doc 4000..4127]: max_score('columnar')=2.1 + max_score('storage')=2.4 = 4.5 < 4.82
--   -> skip entire block without decoding doc IDs or term frequencies
```

#### When it is valid

- Upper-bound metadata (column page `min`/`max` or per-block term score upper bounds) must be conservative—never underestimating the true maximum achievable score or sort key in a block.
- For score-based pruning (WAND / BMW), the combined scoring function must be monotonically non-decreasing in each term's individual score contribution.
- Exact total hit counts (`COUNT(*)`) must not be required alongside the Top-K results; if the caller demands an exact total hit count, pruned blocks still need to be counted or total hits reported as a lower bound.

#### Pitfalls

- Ties at the `k`-th boundary can produce non-deterministic tie-breaking unless secondary sort keys (such as document ID) are incorporated into the threshold comparison.
- When `OFFSET` is present, the heap must retain `OFFSET + LIMIT` items before raising the threshold `θ`.
