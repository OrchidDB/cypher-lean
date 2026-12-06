---
id: "win.topn"
title: "ROW_NUMBER/RANK filter → Top-N / ranking operator (dedup)"
---

Specialize a rank filter so the executor can bound the work per partition.

#### Example

```text
ROW_NUMBER() OVER (PARTITION BY team ORDER BY score DESC) with rn<=3 → per-team Top 3
```

#### When it is valid

Preserve tie behavior and any stable order requirements. RANK and DENSE_RANK may require keeping more than N rows.
