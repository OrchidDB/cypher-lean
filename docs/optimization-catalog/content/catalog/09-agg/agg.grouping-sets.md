---
id: "agg.grouping-sets"
title: "grouping sets / rollup / cube expansion & optimization"
---

Share work across rollup or cube levels by reusing aggregate state or scanning once.

#### Example

```text
ROLLUP(region, city) → aggregate by (region,city), merge states into (region) and ()
```

#### When it is valid

Require mergeable states for rollup reuse. Track grouping-set identity separately from actual NULL keys.
