---
id: "win.prune"
title: "remove unused window computations"
---

Drop window functions or groups whose values are unused.

#### Example

```text
SELECT id FROM (SELECT id, ROW_NUMBER() OVER (ORDER BY ts) AS rn FROM events) q → SELECT id FROM events
```

#### When it is valid

A rank referenced by a filter or ORDER BY still matters. Preserve any separate ordering requirement.
