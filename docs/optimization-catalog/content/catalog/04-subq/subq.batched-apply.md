---
id: "subq.batched-apply"
title: "Batched argument for correlated sub-plans"
---

Run a correlated sub-plan once per input batch with all rows as the argument batch, tracking origin_row.

#### Example

```text
For 64 incoming bindings, pass one batch of 64 argument rows into the dependent plan
```
