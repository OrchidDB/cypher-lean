---
id: "phys.stats-range-partitioning"
title: "Statistics-driven range-partitioned execution"
---

Split sort/aggregate pipelines into disjoint key ranges using row-group min/max so partitions run independently and are unioned.

#### Example

```text
Use known key range bounds to partition operator work into disjoint key ranges
```
