---
id: "graph.edge-multiplicity-collapse"
title: "Collapse parallel edges to endpoint pairs"
---

A native graph traversal can represent several parallel edges by a single endpoint pair if later operators only observe reachability or a distinct set of endpoints. This reduces row fan-out when many edges connect the same nodes.

#### Example

```cypher
MATCH (a)-[:KNOWS]->(b)
RETURN DISTINCT a, b
// Endpoint deduplication can be pushed into the expansion.
```

#### When it is valid

The edge itself must be unobserved and collapsing the parallel edges must preserve results downstream. An unused relationship variable alone does not establish this under bag semantics. For example, `RETURN a, b` and `RETURN count(*)` can observe parallel-edge multiplicity even when neither reads a relationship variable. FalkorDB's line in the matrix records the behavior implemented by its planner pass.
