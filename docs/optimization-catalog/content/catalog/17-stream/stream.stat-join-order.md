---
id: "stream.stat-join-order"
title: "Statistics-driven retraction-amplification streaming join ordering"
---

Uses `Statistics` (`rows`, `writeRatePerSec`, `updateRatio`, `avgMultiplicity`) to score multi-way streaming join orders by expected RocksDB state plus retraction amplification (`writeRate_L * (1 + updateRatio_L) * avgMult_R + ...`), reordering chained joins so selective / low-churn joins execute first. Proved unconditionally exact (`threeWayJoin_assoc_eq`); measured **1.72×** faster on live Apache Flink 2.2.1 (`901 ms → 524 ms`).

#### Example

```sql
-- Before: high-churn orders x items first, then categories (901 ms)
SELECT a.id, c.name FROM (orders a JOIN items b ON a.item_id = b.id) JOIN categories c ON b.cat_id = c.id;

-- After: selective slow-changing items x categories first (524 ms, 1.72x)
SELECT a.id, c.name FROM orders a JOIN (items b JOIN categories c ON b.cat_id = c.id) ON a.item_id = b.id;
```
