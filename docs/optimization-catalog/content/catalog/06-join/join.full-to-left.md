---
id: "join.full-to-left"
title: "FULL OUTER → LEFT/RIGHT/INNER"
---

Reduce a full join when an outer predicate filters all rows unmatched on one side.

#### Example

```text
a FULL JOIN b ON a.id=b.id WHERE a.id>0 → a LEFT JOIN b ON a.id=b.id WHERE a.id>0
```

#### When it is valid

The WHERE predicate must reject the synthetic NULLs on the corresponding side. Retain its regular filtering behavior.
