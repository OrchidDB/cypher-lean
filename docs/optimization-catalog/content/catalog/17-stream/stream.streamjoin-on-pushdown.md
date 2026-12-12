---
id: "stream.streamjoin-on-pushdown"
title: "Streaming JOIN ON & post-join single-side predicate pushdown"
---

Pushes single-side `ON` predicates out of a streaming `streamJoin` directly onto the left/right input streams *before* RocksDB join state insertion: right-only `ON` predicates are pushed for **both** `INNER` and `LEFT` joins (`evalFlinkAt_pushRightOnPred`), left-only `ON` predicates for `INNER` joins (`evalFlinkAt_pushLeftOnPred`), and post-join left-only filters below both `INNER` and `LEFT` joins (`evalFlinkAt_filter_streamJoin_left`).

#### Example

```sql
-- Before (buffers all vendors in join state before checking country = 'US')
SELECT l.nr, l.price, r.label
FROM offer l JOIN vendor r ON r.country = 'US' AND l.vendor = r.nr;

-- After (filters vendor before streaming Join)
SELECT l.nr, l.price, r.label
FROM offer AS l
JOIN (SELECT nr, label FROM vendor WHERE country = 'US') AS r ON l.vendor = r.nr;
```
