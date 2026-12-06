---
id: "expr.range-merge"
title: "merge range predicates (`x>1 AND x>3`), OR-of-equalities to IN, SARG building"
---

Combine overlapping bounds or discard weaker ones so scans and cardinality estimates use a tighter predicate.

#### Example

```text
x > 1 AND x > 3 → x > 3
```

#### When it is valid

The comparisons must share the same expression, comparison semantics and collation. Keep UNKNOWN behavior when the result is observable.
