---
id: "agg.distinct-split"
title: "split DISTINCT aggregates (expand distinct agg, partial-final split for skew)"
---

Distribute distinct counting by disjoint value partitions, then sum partial counts.

#### Example

```text
COUNT(DISTINCT user_id) by day → bucket by hash(user_id) → dedup/count per day and bucket → sum by day
```

#### When it is valid

Every occurrence of a value in a group must reach the same bucket. Ignore NULL for COUNT(DISTINCT).
