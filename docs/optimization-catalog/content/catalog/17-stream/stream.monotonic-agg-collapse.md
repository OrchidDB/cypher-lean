---
id: "stream.monotonic-agg-collapse"
title: "Monotonic MIN/MAX O(N) to O(1) state collapse"
---

Proves that on insert-only (append-only) streams, `MIN`/`MAX` can be maintained in `O(1)` scalar state (`appendOnlyMin_O1_sound`, `appendOnlyMax_O1_sound`) instead of Flink's `O(N)` historical `MapState` heap required for retracting streams.

#### Example

```sql
-- Append-only source: MIN/MAX needs only 1 scalar value per key in RocksDB state
SELECT tenant_id, MAX(amount) AS max_amt FROM immutable_orders GROUP BY tenant_id;
```
