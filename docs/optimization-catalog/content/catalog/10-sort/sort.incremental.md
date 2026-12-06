---
id: "sort.incremental"
title: "incremental / partial sort on presorted prefix"
---

Sort only within runs that already agree on the leading keys.

#### Example

```text
Input ordered by region; ORDER BY region, ts → sort ts within each region
```

#### When it is valid

The prefix must be guaranteed and comparison semantics must match. Large runs can limit the benefit.
