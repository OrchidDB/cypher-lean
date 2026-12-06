---
id: "graph.degree-lookup"
title: "Degree lookup instead of expansion"
---

Replace COUNT{}/size()/EXISTS over a single-hop pattern (and comparisons against it) with node-degree reads (GetDegree/HasDegree*) from the store.

#### Example

```cypher
MATCH (n) WHERE COUNT { (n)-[:FOLLOWS]->() } > 10 RETURN n
=> WHERE HasDegreeGreaterThan(n, :FOLLOWS, OUTGOING, 10)
```
