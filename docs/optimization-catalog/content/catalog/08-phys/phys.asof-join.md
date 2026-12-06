---
id: "phys.asof-join"
title: "ASOF join operator"
---

An ASOF join finds at most one matching right-side row per left-side row, such as the most recent quote available at the time of a trade. Equality keys define independent histories. A native operator can implement nearest-match processing without materializing every earlier quote as a candidate join row.

#### Example

```sql
SELECT t.id, q.price
FROM trades t
ASOF LEFT JOIN quotes q
  ON t.sym = q.sym AND t.ts >= q.ts;
```

#### When it is valid

The ordering inequality determines eligibility and the choice of nearest match. In a left ASOF join, trades with no eligible quote retain NULL right-side columns. Use a tie policy or ensure the ordering key is unique within a history if deterministic choice among tied quotes matters.
