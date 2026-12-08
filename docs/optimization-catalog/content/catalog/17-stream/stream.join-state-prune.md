---
id: "stream.join-state-prune"
title: "Streaming join state-width pruning & early filter pushdown"
---

Projects each input stream down to only join-key and output columns (and pushes single-side filters) *before* a streaming join so RocksDB never stores unused wide payload columns in join state (works without mini-batching). Proved exact (`joinStatePrune_sound`); measured **1.41×** faster on live Flink 2.2.1 (`676 ms → 481 ms`).

#### Example

```sql
-- Before (buffers wide payload columns in RocksDB join state)
SELECT l.id, r.name FROM orders_wide l JOIN tenants_wide r ON l.tenant_id = r.id WHERE l.status = 'paid';

-- After (prunes wide columns & filters before streaming Join)
SELECT l.id, r.name
FROM (SELECT id, tenant_id FROM orders_wide WHERE status = 'paid') AS l
JOIN (SELECT id, name FROM tenants_wide) AS r ON l.tenant_id = r.id;
```
