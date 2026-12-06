---
id: "stream.async-lookup"
title: "Async and cached lookup joins"
---

A lookup join (`JOIN dim FOR SYSTEM_TIME AS OF o.proc_time`) issues a point query to an external system for every probe row. Executed synchronously, throughput is capped at one round-trip per row per task. Two optimizations attack this. **Async lookup** keeps many requests in flight per task (bounded by a capacity) and emits results as they complete; throughput scales with concurrency rather than latency. **Lookup caching** keeps recently fetched rows in a per-task cache (partial cache with size and expiry, or a full cache that periodically reloads the whole dimension), so hot keys never reach the external system.

#### Example
```sql
CREATE TABLE customers (id BIGINT, tier STRING, PRIMARY KEY (id) NOT ENFORCED)
WITH ('connector' = 'jdbc', ...,
  'lookup.cache' = 'PARTIAL',
  'lookup.partial-cache.max-rows' = '100000',
  'lookup.partial-cache.expire-after-write' = '10 min');
-- before: synchronous, uncached lookup per order
-- after: async, unordered output allowed, cached
SELECT /*+ LOOKUP('table'='c', 'async'='true', 'output-mode'='allow_unordered',
                  'capacity'='200', 'timeout'='30s') */ o.id, c.tier
FROM orders o JOIN customers FOR SYSTEM_TIME AS OF o.proc_time AS c ON o.cust_id = c.id;
```

**State:** no keyed state; the cache is local memory and not checkpointed (in-flight async requests are). **Changelog:** unchanged from the probe side. **Latency:** async lowers end-to-end latency under load; unordered output avoids head-of-line blocking.

#### When it is valid
- Unordered output is safe only for an insert-only probe stream; with updates, a -U and its +U must not be reordered, so ordered mode is required.
- Caching trades freshness for throughput: results may be up to the expiry interval stale. This is acceptable only when the query already tolerates processing-time semantics.
- The connector must implement an async lookup function; otherwise the planner falls back to synchronous calls.

#### Pitfalls
Caching misses (rows not found) can be cached too; if not, a flood of non-existent keys bypasses the cache. A full cache must fit in each task's memory, and each task holds its own copy unless lookups are keyed-partitioned.
