---
id: "proj.unused-cte"
title: "drop unused CTEs / subquery outputs"
---

Skip CTEs that have no consumers.

#### Example

```text
WITH unused AS (SELECT * FROM audit), used AS (SELECT id FROM orders) SELECT * FROM used → remove unused
```

#### When it is valid

Data-modifying CTEs can have required effects even without consumers.
