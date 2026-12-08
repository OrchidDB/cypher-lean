---
id: "stream.subq-stream-lower"
title: "Correlated EXISTS / scalar subquery stream lowering"
---

Lowers correlated `WHERE EXISTS (SELECT 1 FROM child WHERE child.pid = p.id)` into either a retraction-free keep-first `Deduplicate(pid)` semi-join (`exists_eq_dedup_semijoin`; **2.68×** faster on live Flink 2.2.1: `949 ms → 354 ms`) or a keyed `COUNT(*) > 0` stream join (`exists_eq_countPos_join`).

#### Example

```sql
-- Retraction-free keep-first Deduplicate semi-join (354 ms vs 949 ms, 2.68x):
SELECT p.id, p.name FROM tenants AS p JOIN (
  SELECT tenant_id FROM (SELECT tenant_id, ROW_NUMBER() OVER (PARTITION BY tenant_id ORDER BY proc_time ASC) AS __rn FROM orders) WHERE __rn = 1
) AS c ON p.id = c.tenant_id;
```
