---
id: "expr.spatial-index"
title: "Spatial predicate to space-filling-curve ranges"
---

Spatial distance/containment predicates rewritten to Hilbert-curve range filters plus the exact predicate.

#### Example

```text
-- before
WHERE ST_DWithin(ST_Point(10, 20), ST_Point(r.longitude, r.latitude), 5)
-- after
WHERE (r.h BETWEEN 100 AND 150 OR r.h BETWEEN 170 AND 185) AND ST_DWithin(...)
```
