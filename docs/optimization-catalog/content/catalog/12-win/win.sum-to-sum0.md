---
id: "win.sum-to-sum0"
title: "Windowed SUM to SUM0 + COUNT"
---

SUM OVER rewritten to CASE COUNT OVER > 0 THEN SUM0 OVER, enabling cheaper incremental window evaluation.

#### Example

```text
SUM(x) OVER w → use SUM0(x) OVER w with COUNT(x) OVER w to return NULL when the count is zero
```
