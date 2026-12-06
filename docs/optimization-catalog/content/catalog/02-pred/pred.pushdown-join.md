---
id: "pred.pushdown-join"
title: "filter push into join inputs / join condition (incl. outer-join–aware rules)"
---

Evaluate a one-sided filter on the corresponding join input, reducing rows before matching.

#### Example

```text
Filter(o.status='paid') over inner Join(orders o, customers c) → Join(Filter(orders), customers)
```

#### When it is valid

For outer joins, distinguish ON from WHERE and preserved from nullable sides.
