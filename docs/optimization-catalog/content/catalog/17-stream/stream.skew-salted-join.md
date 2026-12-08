---
id: "stream.skew-salted-join"
title: "Salted + replicated streaming join for skewed keys"
---

For stream-to-stream equi-joins (where Flink streaming does not support `BROADCAST`), split heavy-hitter keys into a salted hot branch — tagging the skewed stream with `MOD(ABS(HASH_CODE(id)), B)` and replicating the small side `B` times via `CROSS JOIN (VALUES (0), ..., (B-1))` — `UNION ALL` a balanced cold branch. Eliminates streaming join stragglers and RocksDB state hotspots with unconditional bag equivalence.

#### Example

```sql
SELECT l.id, r.name
FROM (
  SELECT l.*, MOD(ABS(HASH_CODE(CAST(l.id AS STRING))), 4) AS __salt
  FROM orders AS l WHERE l.tenant_id = 1 OR l.tenant_id = 2
) AS l
JOIN (
  SELECT r.*, __s.__salt
  FROM tenants AS r CROSS JOIN (VALUES (0), (1), (2), (3)) AS __s(__salt)
  WHERE r.id = 1 OR r.id = 2
) AS r ON l.tenant_id = r.id AND l.__salt = r.__salt
UNION ALL
SELECT l.id, r.name
FROM orders AS l JOIN tenants AS r ON l.tenant_id = r.id
WHERE NOT (l.tenant_id = 1 OR l.tenant_id = 2) AND NOT (r.id = 1 OR r.id = 2);
```
