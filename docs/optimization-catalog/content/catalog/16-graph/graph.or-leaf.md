---
id: "graph.or-leaf"
title: "OR of label/predicates → union of seeks"
---

Plan each disjunct with its own selective graph leaf and combine matching identities.

#### Example

```cypher
MATCH (n) WHERE n:Person OR n:Company RETURN n → union label scans with node-id deduplication
```

#### When it is valid

Nodes may match both branches. Retain the query's original multiplicity after combining leaves.
