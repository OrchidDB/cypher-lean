---
id: "pred.pushdown-project"
title: "filter push through projection / derived table"
---

Rewrite a filter through projection aliases so it can run closer to the scan.

#### Example

```text
Filter(total>100) over Project(total=price*qty) → Project over Filter(price*qty>100)
```

#### When it is valid

Pushing through a projection must preserve volatile evaluation, exceptions, and alias bindings.
