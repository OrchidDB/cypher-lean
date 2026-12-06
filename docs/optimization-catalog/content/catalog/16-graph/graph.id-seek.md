---
id: "graph.id-seek"
title: "Node By Id Seek / Node By Label and ID Scan"
---

Replace a scan + id() comparison filter with a direct id lookup / id-range scan.

#### Example

```cypher
MATCH (n:Person) WHERE id(n) >= 10 AND id(n) < 20 RETURN n
-- after: Node By Label and ID Scan | (n:Person) id in [10, 20)
```
