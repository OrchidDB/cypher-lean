---
id: "join.cross-to-inner"
title: "cartesian product → inner join by finding join predicates"
---

Turn a Cartesian product with a two-sided filter into a join with an explicit condition, enabling specialized algorithms.

#### Example

```text
SELECT * FROM a CROSS JOIN b WHERE a.k=b.k → SELECT * FROM a JOIN b ON a.k=b.k
```

#### When it is valid

The predicate must govern the same pair of input rows. Outer joins require separate reasoning.
