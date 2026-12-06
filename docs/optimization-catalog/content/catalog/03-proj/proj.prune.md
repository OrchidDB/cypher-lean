---
id: "proj.prune"
title: "column pruning / projection pushdown"
---

Remove columns with no downstream consumer to reduce decoding, storage, and transfer.

#### Example

```text
Scan(id, region, payload) → Filter(region='east') → Return(id) becomes Scan(id, region)
```

#### When it is valid

Keep columns used by filters, joins, ordering, grouping and observable expressions.
