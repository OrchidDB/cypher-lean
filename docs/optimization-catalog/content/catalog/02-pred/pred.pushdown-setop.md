---
id: "pred.pushdown-setop"
title: "filter push into UNION / INTERSECT / EXCEPT branches"
---

Filter branches before combining their results.

#### Example

```text
σ(region='east')(A UNION ALL B) → σ(region='east')(A) UNION ALL σ(region='east')(B)
```

#### When it is valid

Translate column positions and casts for each branch. Preserve multiplicity and deterministic evaluation.
