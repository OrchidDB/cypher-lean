---
id: "col.io-coalesce"
title: "Columnar I/O range coalescing and async prefetching"
---

Columnar formats store each column's pages contiguously within a row group or stripe, so reading a subset of projected columns after pruning produces many small, non-contiguous byte-range requests across the file. Against high-latency object storage (S3, GCS, Azure Blob) or network file systems, issuing one synchronous read per column page wastes most of the query time waiting on round-trip latency and per-request overhead.

I/O range coalescing inspects the planned byte ranges across all surviving row groups and projected columns, sorts them by file offset, and merges adjacent or nearby ranges separated by a small gap (below a configurable hole threshold, e.g., 64 KB–1 MB) into a single larger read, discarding the small unwanted gap bytes in memory. Paired with asynchronous prefetching—issuing reads for upcoming row groups or stripes on background I/O threads while the CPU decodes and filters the current batch—this hides network latency and keeps both bandwidth and vectorized execution pipelines saturated.

#### Example

```sql
-- Parquet file on object storage: query projects cols 1, 2, 4 from surviving row groups 3 and 4
SELECT user_id, country, amount
FROM transactions
WHERE event_date = DATE '2026-11-01';
```

```text
-- before (6 separate synchronous range GETs)
GET bytes [100KB..220KB] (rg3.user_id)   -> wait RTT
GET bytes [240KB..310KB] (rg3.country)   -> wait RTT
GET bytes [800KB..950KB] (rg3.amount)    -> wait RTT
... repeat for rg4 after rg3 finishes decoding

-- after (coalesced + async prefetched)
AsyncGET bytes [100KB..310KB] (rg3.user_id + 20KB gap + rg3.country)
AsyncGET bytes [800KB..950KB] (rg3.amount)
AsyncPrefetch(rg4 ranges)  -- overlaps with CPU decoding/filtering of rg3
```

#### When it is valid

- Coalescing is a pure physical I/O scheduling optimization and is always semantically valid as long as discarded gap bytes are never interpreted as column data and offset/length bounds remain within the file.
- Coalescing is beneficial only when the cost of transferring and discarding the gap bytes is smaller than the latency and per-request cost of an extra I/O round trip; very large gaps (e.g., skipping a wide unprojected string column) must remain split.
- Prefetching must respect memory budgets and backpressure so unread prefetched stripes do not exhaust memory or waste bandwidth when a query terminates early (e.g., `LIMIT`).

#### Pitfalls

- Aggressive prefetching on queries with small `LIMIT` or late-materialization filters can fetch and discard dozens of row groups before the operator stops; adaptive prefetch windows ramp up only after the first batches are consumed.
- Coalescing across column chunks that are evaluated conditionally (such as late-decoded payload columns when a selective filter eliminates 99% of row groups) can increase total bytes read if the engine coalesces filter and payload columns together before knowing which row groups survive.
