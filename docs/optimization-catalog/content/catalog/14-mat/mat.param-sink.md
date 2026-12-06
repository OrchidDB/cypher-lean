---
id: "mat.param-sink"
title: "Parameterized aggregate sinks"
---

Turn bind-parameter filters into extra sink keys so one maintained sink serves every parameter value.

#### Example

```text
WHERE region=$1 GROUP BY product → materialize by region and product, filter region=$1 at read time
```
