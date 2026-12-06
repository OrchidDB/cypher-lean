---
id: "graph.selective-path-nfa"
title: "Selective path patterns via NFA"
---

Compile GQL SHORTEST/ANY selective path patterns (incl. QPPs) into an NFA executed by a StatefulShortestPath operator, with predicates inlined as transitions and large quantifiers turned into length pre-filters.

#### Example

```cypher
MATCH SHORTEST 2 (a:A)((x)-[:R]->(y) WHERE y.ok)+(b:B) RETURN *
-- StatefulShortestPath(All, NFA{...}) <- NodeByLabelScan(a:A)
```
