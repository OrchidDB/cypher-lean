---
id: "stream.minibatch"
title: "Mini-batch aggregation and joins"
---

A record-at-a-time keyed aggregate reads the accumulator from state, updates it, writes it back, and emits a changelog pair for **every** input record. Mini-batching buffers incoming records in memory for a short interval (or up to a size limit), groups the buffer by key, and then performs one state read, one combined accumulator update, one state write and at most one output change per key per batch. For hot keys, which are common in real workloads, this collapses many state accesses (expensive with an on-disk RocksDB backend) and many -U/+U messages into one.

#### Example
```sql
SET 'table.exec.mini-batch.enabled' = 'true';
SET 'table.exec.mini-batch.allow-latency' = '2 s';  -- flush at least every 2 s
SET 'table.exec.mini-batch.size' = '5000';          -- or after 5000 buffered records
-- before: per record: get(state) -> acc.add -> put(state) -> emit -U/+U
-- after:  per batch per key: get -> acc.add x n -> put -> emit one -U/+U
SELECT page, COUNT(*) AS views FROM page_views GROUP BY page;
```

**State:** keyed state size is unchanged; a bounded in-memory buffer is added. **Changelog:** same kind as before (retract or upsert) but with far fewer intermediate updates, which also reduces load on every downstream operator and sink. **Latency:** adds up to `allow-latency` before results appear; batches are triggered by watermark-like markers injected at the sources so all operators flush consistently.

The same idea applies to regular joins (buffering both sides and folding +I/-U/+U for the same key before probing) and to deduplication; it is also the prerequisite for `stream.local-global`.

#### When it is valid
- The final result per key after each batch is identical; only intermediate updates are skipped. Consumers must not rely on seeing every intermediate value.
- Folding within a batch requires the aggregate to be order-insensitive for the records of one key within one batch, or the buffer to preserve per-key arrival order (it does).

#### Pitfalls
Batches are flushed on checkpoints as well, so very long checkpoint intervals do not bound latency; `allow-latency` does. Memory for the buffer is on-heap; very large `size` values can cause GC pressure.
