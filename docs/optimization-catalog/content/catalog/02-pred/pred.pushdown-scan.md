---
id: "pred.pushdown-scan"
title: "filter pushed into table scan / storage / connector (source abilities)"
---

Hand eligible filters to the access method or connector so fewer rows are scanned or transferred.

#### Example

```text
Scan(orders) → Filter(id=7) becomes IndexSeek(orders.id=7)
```

#### When it is valid

Keep a residual check if the pushed filter is approximate or the source uses different comparison semantics.
