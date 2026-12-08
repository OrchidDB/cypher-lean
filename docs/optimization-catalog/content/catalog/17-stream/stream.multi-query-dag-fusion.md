---
id: "stream.multi-query-dag-fusion"
title: "Multi-query shared CDC source & subplan DAG fusion"
---

Fuses multiple workload queries sharing the same CDC table and common filter/projection into one Flink `STATEMENT SET` with a single replication slot and shared intermediate view. Proved exact (`fuseSharedSources_sound`); measured **2.22×** faster on live Flink 2.2.1 (`1102 ms → 497 ms` across 3 sinks).

#### Example

```sql
CREATE TEMPORARY VIEW paid_orders AS SELECT tenant_id, amount FROM orders WHERE status = 'paid';
EXECUTE STATEMENT SET BEGIN
  INSERT INTO s1 SELECT tenant_id, COUNT(*) FROM paid_orders GROUP BY tenant_id;
  INSERT INTO s2 SELECT tenant_id, SUM(amount) FROM paid_orders GROUP BY tenant_id;
END;
```
