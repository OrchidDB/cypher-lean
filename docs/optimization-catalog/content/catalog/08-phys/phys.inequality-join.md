---
id: "phys.inequality-join"
title: "Range/inequality join operators (IEJoin, piecewise merge join)"
---

Dedicated sort-based operators for joins with only inequality predicates.

#### Example

```sql
SELECT * FROM a JOIN b ON a.s <= b.t AND a.e >= b.u  -- IE_JOIN
```
