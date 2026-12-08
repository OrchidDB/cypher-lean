---
id: "stream.noop-update-filter"
title: "CDC no-op update cancellation"
---

Drops CDC `UPDATE (before, after)` changelog pairs whenever the downstream projected columns are unchanged (`proj before = proj after`), stopping retraction cascades before streaming joins and aggregations without requiring mini-batching. Proved exact via DBSP Z-set cancellation (`filterNoopUpdates_sound`).

#### Example

```sql
-- CDC stream updates `orders.updated_at` / `orders.metadata` (unreferenced by query):
-- (-U, (id=42, tenant_id=7, amount=100)) + (+U, (id=42, tenant_id=7, amount=100)) = 0
-- Cancelled before downstream Join / GroupAggregate!
```
