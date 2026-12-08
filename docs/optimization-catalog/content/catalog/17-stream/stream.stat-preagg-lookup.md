---
id: "stream.stat-preagg-lookup"
title: "Statistics-driven pre-agg pushdown before async lookup join"
---

Uses `Statistics` (`reductionRatio = rows / distinct`, `writeRatePerSec`): when `reductionRatio >= 5×`, pushes mini-batch `GROUP BY fk` *below* a PK-unique dimension lookup join and sizes Flink `/*+ LOOKUP('table'='d', 'async'='true', 'capacity'=...) */` from dimension cardinality. Proved exact (`aggBeforePkLookup_eq`); measured **2.34×** faster on live Apache Flink 2.2.1 (`1406 ms → 602 ms`).

#### Example

```sql
SELECT /*+ LOOKUP('table'='d', 'async'='true', 'capacity'='2000', 'timeout'='10s') */ a.tenant_id, d.name, a.cnt
FROM (SELECT tenant_id, COUNT(*) AS cnt FROM fact_events GROUP BY tenant_id) AS a
JOIN tenants AS d ON a.tenant_id = d.id;
```
