---
id: "phys.compressed-materialization"
title: "Compressed materialization"
---

Compress columns (integer narrowing, short strings into integers) using statistics before they enter materializing operators, decompress after.

#### Example

```text
Materialize integer values in [1000,1010] → store compact offsets, restore original type on read
```
