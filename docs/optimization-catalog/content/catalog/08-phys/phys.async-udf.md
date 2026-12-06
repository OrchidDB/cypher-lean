---
id: "phys.async-udf"
title: "Async scalar/table function isolation"
---

Split Calcs/Correlates so async scalar and table UDF calls run in dedicated async operators.

#### Example

```text
Project lookup_async(id), price*qty → isolate lookup_async in an async operator and compute arithmetic in a regular Calc
```
