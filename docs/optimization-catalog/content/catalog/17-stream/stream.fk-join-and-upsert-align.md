---
id: "stream.fk-join-and-upsert-align"
title: "FK join elimination & upsert-key SinkUpsertMaterializer removal"
---

Uses schema PK/FK constraints to drop redundant dimension joins before instantiating stateful Flink `Join` operators (`fkJoinElimStream_sound`; **2.63×** faster on live Flink 2.2.1: `724 ms → 275 ms`) and aligns upstream changelog keys with sink PKs to drop `SinkUpsertMaterializer` (`upsertKeyAligned_eq`).

#### Example

```sql
-- Before (stateful Flink Join: 724 ms):
SELECT o.id, t.id FROM orders o JOIN tenants t ON o.tenant_id = t.id;
-- After (FK referential integrity + PK uniqueness: 275 ms, 2.63x):
SELECT id, tenant_id FROM orders;
```
