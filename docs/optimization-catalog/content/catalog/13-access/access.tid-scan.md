---
id: "access.tid-scan"
title: "Physical row-id scan"
---

Direct heap access by tuple identifier (point and range) when the query filters on the physical row id.

#### Example

```text
WHERE ctid = '(0,3)'::tid → fetch tuple by its physical address in the current table
```
