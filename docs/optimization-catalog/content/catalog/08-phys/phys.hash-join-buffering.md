---
id: "phys.hash-join-buffering"
title: "Hash join probe-side buffering"
---

A standard pull-based hash join completely consumes and hashes its build side before polling a single batch from its probe side, leaving the probe-side scan, network exchange, or upstream subplan idle during the build phase. Inserting a bounded asynchronous buffer on the probe input allows the probe pipeline to be eagerly polled concurrently with hash-table construction so its first batches are already fetched, decoded, and queued in memory the moment the build side finishes. This overlaps I/O and CPU latency across both join inputs, at the cost of extra memory for the bounded buffer and potential wasted work if the build side turns out to be empty.

#### Example

```sql
-- Both build and probe sides read from remote storage or upstream shuffles
SELECT o.order_id, c.name
FROM orders o JOIN customers c ON o.cust_id = c.id
WHERE c.tier = 'gold';

-- before: probe side (orders) sits idle until customers hash table finishes building
-- HashJoin(o.cust_id = c.id)
--   ├── Build: Scan customers (tier = 'gold')
--   └── Probe: Scan orders

-- after: bounded buffer eagerly prefetches probe batches in parallel with build
-- HashJoin(o.cust_id = c.id)
--   ├── Build: Scan customers (tier = 'gold')
--   └── Probe: BoundedBuffer(capacity=N) -> Scan orders
```

#### When it is valid

- The probe subplan has no side effects and does not depend on runtime state produced by the build side (such as a runtime Bloom filter that must be ready before scanning the probe side, unless the buffer waits for filter readiness).
- Memory for the bounded buffer fits within the query's memory budget so prefetching does not trigger hash-table spills.
- Most effective when both inputs have non-trivial latency (e.g., object-store scans or network exchanges) and the build side is unlikely to be empty.
