---
id: "phys.materialize-inner"
title: "Materialize rescanned inner"
---

Buffer an unparameterized inner input so repeated rescans read from memory instead of recomputing.

#### Example

```text
Repeated inner rescan without fresh bindings → materialize its rows and rewind the buffer
```
