---
id: "phys.multiple-input"
title: "Multiple-input operator creation"
---

Merge a region of forward-connected batch operators with several inputs into one operator to avoid shuffles/serialization and enable fusion codegen.

#### Example

```text
Join followed by Calc in a fusible batch region → execute inside one multi-input operator
```
