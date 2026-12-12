---
id: "stream.dag-subjoin-cse"
title: "Cross-sink shared streaming sub-join unification (FlinkDag CSE)"
---

Unifies `FlinkDag` `.streamJoin` nodes across multiple sinks that share identical `(isLeft, left, right, onPreds)` even when downstream sinks project different columns, widening the shared internal join node to the compatible union of `leftOut` and `rightOut` (`FlinkDag.intern` + `mergeJoinOut?`, sound via `rowOfPairs_lookup_of_nodup`) so one `CREATE TEMPORARY VIEW` and one RocksDB join state serve all sinks.

#### Example

```sql
-- Sink 1 needs (offer.nr, offer.price, vendor.country); Sink 2 needs (offer.nr, vendor.label, vendor.homepage)
CREATE TEMPORARY VIEW __v_offer_vendor AS
SELECT l.nr, l.price, r.country, r.label, r.homepage
FROM offer AS l JOIN vendor AS r ON l.vendor = r.nr;
```
