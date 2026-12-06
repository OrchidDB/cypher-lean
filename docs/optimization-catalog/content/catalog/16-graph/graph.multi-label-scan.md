---
id: "graph.multi-label-scan"
title: "Multi-label / multi-type token-index scans"
---

Intersection, union and subtraction label scans and union relationship-type scans executed directly on the token lookup index.

#### Example

```cypher
MATCH (n:Person&!Robot) RETURN n
-- SubtractionNodeByLabelsScan(n, [Person], [Robot])
```
