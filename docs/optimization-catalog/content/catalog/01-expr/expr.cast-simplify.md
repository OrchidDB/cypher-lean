---
id: "expr.cast-simplify"
title: "cast removal / unwrap-cast-in-comparison"
---

Move a cast from a column onto a comparison literal when the comparison remains equivalent, making a scan or seek easier.

#### Example

```text
CAST(smallint_col AS BIGINT) = BIGINT '10' → smallint_col = SMALLINT '10'
```

#### When it is valid

The conversion must preserve the relevant equality or order, and the literal must be safely representable or handled separately.
