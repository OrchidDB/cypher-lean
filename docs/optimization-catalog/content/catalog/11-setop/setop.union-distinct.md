---
id: "setop.union-distinct"
title: "UNION → UNION ALL when branches are disjoint / unique"
---

Use UNION ALL when branch and cross-branch uniqueness already prove the result is distinct.

#### Example

```text
Unique ids from partitions id<100 and id>=100 → UNION ALL
```

#### When it is valid

For this example keys are non-null and branches have disjoint ranges. Disjointness alone does not remove within-branch duplicates.
