---
id: "mat.scan-reuse-union"
title: "Scan reuse with projection union"
---

Reuse a source scanned several times with different pushed-down projections by reading the union of columns once.

#### Example

```text
-- before
TableSourceScan(MyTable, project=[a, b])
TableSourceScan(MyTable, project=[a, c])
-- after
TableSourceScan(MyTable, project=[a, b, c]) (reused)
  Calc(a, b) / Calc(a, c)
```
