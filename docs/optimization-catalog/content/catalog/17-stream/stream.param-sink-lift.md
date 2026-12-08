---
id: "stream.param-sink-lift"
title: "Parameterized sink lifting"
---

Lifts bind parameters (`WHERE tenant_id = $1`) into extra Flink `GROUP BY` / sink PK columns so a single maintained Flink sink serves every parameter value via a PK lookup. Proved exact (`paramSinkLift_sound`); measured **2.66×** faster on live Flink 2.2.1 (`1031 ms → 387 ms` for 4 jobs → 1 sink).

#### Example

```sql
-- One maintained Flink sink serves all 10,000 tenant_id parameter values:
SELECT tenant_id, COUNT(*) AS cnt FROM orders GROUP BY tenant_id;
```
