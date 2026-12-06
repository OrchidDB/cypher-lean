---
id: "phys.hash-skew"
title: "Hash join skew buckets"
---

Keep inner tuples for the outer side's most common values in memory to avoid batching hot keys.

#### Example

```text
Frequent probe keys → use dedicated skew buckets for matching build tuples
```
