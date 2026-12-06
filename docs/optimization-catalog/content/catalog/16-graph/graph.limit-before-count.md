---
id: "graph.limit-before-count"
title: "Limit before count comparison"
---

When a count is only compared against a constant, stop producing rows once the threshold is passed.

#### Example

```text
COUNT { (n)-->(n) } > $param
=> COUNT { MATCH (n)-->(n) LIMIT CASE WHEN $param >= 0 THEN $param + 1 ELSE 0 END } > $param
```
