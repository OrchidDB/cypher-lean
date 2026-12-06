---
id: "pred.pullup"
title: "filter pull-up (to enable other rewrites, e.g. through correlation)"
---

Expose a restriction above an operator so inference can reuse it or move it into another input.

#### Example

```text
a JOIN (SELECT * FROM b WHERE b.k=7) ON a.k=b.k → infer a.k=7
```

#### When it is valid

A pulled-up predicate must hold for every surviving row at its new location. Null extension can invalidate this.
