---
id: "phys.bka-mrr"
title: "Batched key access and block nested-loop"
---

A row-at-a-time index nested-loop join issues one random index lookup per outer row. **Batched
key access** buffers a block of outer rows, collects their join keys, sorts them, and hands the
batch to the storage layer as a **multi-range read**, which fetches index entries and base rows in
key or physical order. Random I/O becomes near-sequential, repeated keys are looked up once,
and remote or distributed storage receives one batched request instead of thousands.

The same idea without an index is the **block nested-loop** join: fill a join buffer with outer
rows, then scan the inner input once per buffer instead of once per outer row.

#### Example

```sql
SELECT o.id, c.name
FROM orders o JOIN customers c ON c.id = o.cust_id
WHERE o.created_at >= DATE '2026-01-01';
```

```text
-- before
NestedLoop
  -> Scan orders (created_at >= ...)
  -> IndexLookup customers_pk (c.id = o.cust_id)    -- 1 random read / row
-- after
BatchedKeyAccessJoin (buffer = 4096 outer rows)
  -> Scan orders (created_at >= ...)
  -> MultiRangeRead customers_pk (sorted, deduplicated keys)
```

#### When it is valid

- Result rows are identical; only their order changes. Output no longer follows the outer
  input's order, so a plan that relied on that order (sort elimination, streaming aggregation)
  must not use batching or must re-sort.
- Outer joins need a per-buffered-row "matched" flag so unmatched outer rows are emitted after the
  batch completes; semi and anti joins likewise need per-row state.
- Multi-range read returning rows in physical order must still associate each row with every
  outer row that requested its key.

#### Pitfalls

Buffering adds latency to the first row, which hurts plans with a small LIMIT. The buffer size
trades memory for fewer lookups and inner scans.
