---
id: "order.dp"
title: "dynamic programming enumeration (DPsize / DPccp / DPhyp, hypergraph)"
---

Enumerate subplans by subset and reuse their best alternatives for larger joins.

#### Example

```text
Cost A⋈B, B⋈C and legal singleton splits → reuse winners when planning A⋈B⋈C
```

#### When it is valid

Keep alternatives that supply useful traits, such as ordering. Search space grows with the join count.
