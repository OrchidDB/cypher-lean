---
id: "sort.key-reduce"
title: "remove redundant sort keys (constants, FD-implied keys)"
---

Remove sort keys that provide no additional ordering.

#### Example

```text
WHERE region='east' ORDER BY region, ts, ts → ORDER BY ts
```

#### When it is valid

A removed key must be constant, repeated with compatible semantics, or determined by the retained prefix.
