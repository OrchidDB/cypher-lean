---
id: "stream.stat-join-ttl"
title: "Statistics-driven asymmetric join STATE_TTL"
---

Uses `Statistics` (`rows`, `writeRatePerSec`, `updateRatio`) to assign per-side TTLs (tight TTL like `'1 h'` on high-churn fact streams, long TTL like `'7 d'` on slow-changing dimensions) via Flink 2.2's `/*+ STATE_TTL('l' = ..., 'r' = ...) */` hint, bounding RocksDB state in long-running streaming joins without sacrificing dimension coverage.

#### Example

```sql
SELECT /*+ STATE_TTL('l' = '1 h', 'r' = '7 d') */ l.id, r.name
FROM orders AS l
JOIN tenants AS r ON l.tenant_id = r.id;
```
