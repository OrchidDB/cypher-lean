---
id: "stream.anti-join-zero-count"
title: "Streaming NOT EXISTS anti-join via keyed zero-count"
---

Lowers correlated `NOT EXISTS` on updating CDC streams into a keyed `COUNT(*)` aggregate + `LEFT JOIN ... WHERE COALESCE(__cnt, 0) = 0`, coalescing child insert/delete churn into `0 <-> >0` transitions. Proved exact (`notExists_eq_zeroCount_leftJoin`).

#### Example

```sql
SELECT p.id, p.name FROM tenants AS p
LEFT JOIN (SELECT tenant_id, COUNT(*) AS __cnt FROM orders GROUP BY tenant_id) AS c ON p.id = c.tenant_id
WHERE COALESCE(c.__cnt, 0) = 0;
```
