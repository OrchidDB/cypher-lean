---
id: "pred.join-derive"
title: "derive join conditions / infer filters across joins (incl. IS NOT NULL inference on join keys)"
---

Infer a restriction on one join input from the other input and the join equality.

#### Example

```text
a.id=b.id AND a.id=42 → retain original predicates and add b.id=42 to b's scan
```

#### When it is valid

Use equality compatible with the operators and types. An outer join's preserved side must retain unmatched rows.
