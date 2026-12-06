---
id: "graph.triadic"
title: "triadic selection / closure-aware expansion"
---

Reuse adjacency membership to evaluate triangle or open-triangle filters without repeated pattern expansion.

#### Example

```text
(a)-[:KNOWS]->(b)-[:KNOWS]->(c) with EXISTS {(a)-[:KNOWS]->(c)} → test c against neighbor set of a
```

#### When it is valid

The reused adjacency must match relationship type, direction and predicates. Preserve candidate rows from the two-hop path.
