---
id: "agg.groupby-elim"
title: "remove GROUP BY / DISTINCT entirely when input is already unique"
---

Replace aggregation with a projection when each group contains exactly one row.

#### Example

```text
SELECT id, MAX(price) FROM items GROUP BY id → SELECT id, price FROM items
```

#### When it is valid

Prove uniqueness on the input at that stage. Use the correct single-row result and type for each aggregate.
