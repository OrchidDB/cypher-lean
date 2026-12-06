---
id: "phys.perfect-hash-agg"
title: "Perfect hash aggregation"
---

Use a direct-indexed (perfect hash) table for GROUP BY on small integer domains derived from statistics.

#### Example

```text
Group on integer status 0..7 → direct-address state slots instead of probing a general hash table
```
