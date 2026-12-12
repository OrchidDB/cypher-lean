---
id: "col.bkd-range-skip"
title: "BKD and range-index block pruning"
---

Inverted indexes excel at exact terms but struggle with numeric, date, timestamp, and geospatial ranges because a range can span millions of distinct values. A Block KD-tree (BKD tree) or range-encoded index partitions points into a compact tree of multi-dimensional bounding boxes whose leaves hold fixed-size sorted blocks of `(value, row_id)` pairs. During a range or spatial query, the engine traverses the tree and classifies each node's bounding box against the query region: *disjoint* subtrees are pruned immediately, *fully contained* subtrees emit all their row IDs without comparing any values, and only *partially overlapping* leaf blocks perform per-point comparisons.

This eliminates both full-column scans and massive term-dictionary unions. For multi-dimensional queries (latitude/longitude bounding boxes, IP ranges, or `(price, timestamp)` boxes), a single BKD tree prunes across all indexed dimensions simultaneously.

#### Example

```sql
-- orders(id BIGINT, created_at TIMESTAMP, total DOUBLE) -- 2D BKD index on (created_at, total)
SELECT id FROM orders
WHERE created_at BETWEEN TIMESTAMP '2026-10-01' AND TIMESTAMP '2026-10-07'
  AND total BETWEEN 100.0 AND 500.0;
```

```text
-- before: scan created_at and total across all rows, or union thousands of distinct terms
Scan(orders.created_at, orders.total) -> Filter(created_at IN [...] AND total IN [100, 500])

-- after: traverse BKD tree, classify bounding boxes
BKDTraverse(box=[2026-10-01..2026-10-07, 100..500]):
  node A: disjoint            -> prune entire subtree (0 leaf reads)
  node B: fully inside query  -> bulk-collect all leaf row_ids (no value comparisons)
  node C: crosses boundary    -> scan leaf block & compare values
```

#### When it is valid

- The indexed values use a total order consistent with the query's comparison semantics (fixed-width sortable byte encoding for signed integers, IEEE-754 floats, decimals, dates, or geohash/lat-lon coordinates).
- Exclusive (`<`, `>`) vs inclusive (`<=`, `>=`) bounds must be mapped accurately onto the encoded value space (e.g., using next/previous representable value or boundary checks on crossing leaves).
- `NULL` values are not stored in the point tree; range predicates naturally reject `NULL`, while `IS NULL` must consult a separate null/existence bitmap.
- For `COUNT(*)` over a single-valued BKD column with no other filters, fully contained subtrees can add their leaf point count directly without even reading the leaf row IDs.

#### Pitfalls

- If a document has multiple values for the same field (arrays), a BKD leaf can emit the same `row_id` multiple times, so results must be deduplicated into a bitmap before counting or fetching.
- High-dimensional BKD trees (>4–8 dimensions) suffer from the curse of dimensionality, where most bounding boxes overlap the query and pruning degrades.
