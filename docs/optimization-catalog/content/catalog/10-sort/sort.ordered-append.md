---
id: "sort.ordered-append"
title: "Ordered append"
---

Concatenate (or merge) already-sorted partition/child scans to provide global order without a sort.

#### Example

```text
Scan nonoverlapping time partitions in ascending range order → append ordered scans without a final sort
```
