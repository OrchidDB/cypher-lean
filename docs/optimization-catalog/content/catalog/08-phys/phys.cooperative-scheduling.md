---
id: "phys.cooperative-scheduling"
title: "Cooperative async scheduling injection"
---

In vectorized engines running on a cooperative async runtime (such as a work-stealing thread pool), CPU-bound leaf scans, in-memory tables, or eager exchange producers can poll synchronously in a tight loop without ever hitting an `.await` point. Left unguarded, such tasks starve sibling queries, delay query cancellation, and skew tail latency. A physical optimization pass inserts lightweight cooperative-yield wrapper operators above non-cooperative leaf nodes and eager-exchange boundaries so long-running streams periodically yield control back to the scheduler after a batch budget; the trade-off is a tiny per-batch poll check in exchange for fair scheduling and prompt cancellation.

#### Example

```sql
-- Large in-memory or cached scan with heavy CPU filter
SELECT COUNT(*) FROM cached_events WHERE regex_match(payload, 'error:[0-9]+');

-- before: leaf scan + filter polls continuously without yielding to the async executor
-- Aggregate -> Filter -> MemoryScan(cached_events)

-- after: cooperative wrapper periodically yields between batches
-- Aggregate -> Filter -> CooperativeExec -> MemoryScan(cached_events)
```

#### When it is valid

- Always semantically valid: yielding between batches does not alter row content, ordering, or partitioning.
- Wrappers are only needed above operators that do not already yield cooperatively (e.g., synchronous memory scans, generators, or tight exchange loops), avoiding redundant yield checks in deeply nested pipelines.
- Should be avoided around operators whose internal lock or resource guard must not be held across an async yield point.
