---
id: "stream.changelog-normalize-pushdown"
title: "Push Calc past / into ChangelogNormalize"
---

Push PK filters and projections below a ChangelogNormalize and other filters into it to shrink its keyed state.

#### Example

```sql
-- upsert source T(PK f1)
SELECT * FROM T WHERE f1 < 0
-- after
ChangelogNormalize(key=[f1])
  Exchange(hash[f1])
    Calc(where=[<(f1, 0)])
      TableSourceScan(T)
```
