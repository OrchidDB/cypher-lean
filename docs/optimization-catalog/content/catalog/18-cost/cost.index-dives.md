---
id: "cost.index-dives"
title: "Index dives"
---

Estimate range cardinalities by probing the index (records_in_range), falling back to statistics past a configurable number of ranges.

#### Example

```text
Estimate rows for indexed key ranges by consulting index boundaries before choosing an access path
```
