---
id: "agg.streaming"
title: "sorted/streaming (ordered) aggregation exploiting input order"
---

Exploit grouping-key order to finish one group before starting the next, avoiding a hash table over all groups.

#### Example

```text
Index scan ordered by region → StreamGroupAgg(region, COUNT(*))
```

#### When it is valid

All equal group keys must be contiguous under the same grouping semantics. Explicit sorting may outweigh savings.
