---
id: "stream.skew-join-split"
title: "Data-skew hot/cold join splitting & NULL-skew pre-filtering"
---

Use gathered MCV and null-fraction skew statistics to (1) inject `IS NOT NULL` pre-filters on NULL-skewed inner equi-joins so NULL keys are dropped before shuffling/hashing, and (2) split heavy-hitter equi-joins into a hot-key branch (broadcastable) `UNION ALL` a balanced cold-key branch. Unconditionally sound regardless of statistics staleness.

#### Example

```sql
-- Before (orders.tenant_id has 60% tenant_id = 1, 10% tenant_id = 2)
SELECT o.id, t.name FROM orders o JOIN tenants t ON o.tenant_id = t.id;

-- After (hot branch broadcastable; cold branch balanced across hash partitions)
SELECT o.id, t.name FROM orders o JOIN tenants t ON o.tenant_id = t.id
WHERE (o.tenant_id = 1 OR o.tenant_id = 2) AND (t.id = 1 OR t.id = 2)
UNION ALL
SELECT o.id, t.name FROM orders o JOIN tenants t ON o.tenant_id = t.id
WHERE NOT (o.tenant_id = 1 OR o.tenant_id = 2) AND NOT (t.id = 1 OR t.id = 2);
```
