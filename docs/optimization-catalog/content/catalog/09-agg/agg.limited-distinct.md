---
id: "agg.limited-distinct"
title: "LIMIT-aware DISTINCT with early termination"
---

DISTINCT/group-only aggregate under a LIMIT stops consuming input once enough groups are found.

#### Example

```text
SELECT DISTINCT k FROM events LIMIT 10 → keep seen keys and stop after producing ten distinct values
```
