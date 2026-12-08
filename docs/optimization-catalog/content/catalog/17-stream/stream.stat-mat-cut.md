---
id: "stream.stat-mat-cut"
title: "Statistics-driven materialization cut placement"
---

Compares Flink streaming write amplification (`writeRate * (1 + updateRatio) * avgFanout`) against Postgres residual read cost (`readQps * rows`) to place the materialization boundary (`fullMaterialize`, `preAggAndResidual`, or `keepInPg`). Proved sound via `splitCut_sound`.

#### Example

```sql
-- Choose Flink sink vs. PG residual boundary from writeRatePerSec, updateRatio, avgMultiplicity, readQps
-- High write amplification + low read QPS -> keepInPg; high fanout + high read QPS -> preAggAndResidual
```
