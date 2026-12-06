---
id: "subq.unnest-uncollect"
title: "UNNEST/Uncollect decorrelation"
---

Correlated lateral UNNEST of outer-row collections replaced by a generalized Uncollect with passthrough columns.

#### Example

```text
LATERAL UNNEST(parent.tags) → unnest by parent identity and join back
```
