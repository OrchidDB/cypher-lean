---
id: "subq.delim-elim"
title: "Duplicate-eliminated join elimination (Deliminator)"
---

Remove the DELIM join / DelimGet produced by decorrelation when the subquery side can join the outer keys directly.

#### Example

```text
-- before
a DELIM_JOIN (b JOIN DELIM_GET(a.k) ON b.k = dg.k)
-- after
a LEFT JOIN (b) ON a.k = b.k
```
