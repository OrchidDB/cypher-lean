---
id: "merge.cte-inline"
title: "CTE inlining vs materialization decision"
---

Substitute a CTE body at its use site so filters and joins can optimize together.

#### Example

```text
WITH x AS (SELECT * FROM orders) SELECT id FROM x WHERE id=7 → SELECT id FROM orders WHERE id=7
```

#### When it is valid

Respect recursive and materialization barriers, volatile expressions, and the cost of repeating a multiply referenced producer.
