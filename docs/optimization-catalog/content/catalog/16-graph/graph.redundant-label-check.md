---
id: "graph.redundant-label-check"
title: "Skip re-verifying already-enforced labels"
---

Track which labels have been enforced for each bound variable and only add hasLabels checks for new ones.

#### Example

```cypher
MATCH (a:A) MATCH (a:A)-[:R]->(b) RETURN b
-- no second label check on a
```
