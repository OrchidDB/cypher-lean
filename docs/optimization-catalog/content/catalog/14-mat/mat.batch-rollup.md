---
id: "mat.batch-rollup"
title: "Batch-key JSONB rollup materialization"
---

Pre-aggregate child rows per batch key into JSON arrays so DataLoader-style `= ANY($ids)` queries become key lookups.

#### Example

```sql
SELECT o.* FROM orders o WHERE o.customer_id = ANY($1)
-- Flink
INSERT INTO mat_0 SELECT customer_id, JSON_ARRAYAGG(JSON_OBJECT('id' VALUE id, 'amount' VALUE amount)) ...
  FROM orders GROUP BY customer_id;
-- residual
SELECT (v->>'id')::bigint, (v->>'amount')::numeric FROM mat_0 m,
  jsonb_array_elements(m.__json_items::jsonb) v WHERE m.customer_id = ANY($1)
```
