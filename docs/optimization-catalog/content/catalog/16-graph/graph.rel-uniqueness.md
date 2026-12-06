---
id: "graph.rel-uniqueness"
title: "relationship-isomorphism (trail) check elimination / reduction"
---

Use disjoint relationship types or other evidence to avoid checks that cannot reject any binding.

#### Example

```cypher
MATCH ()-[r:KNOWS]->()-[s:WORKS_AT]->() RETURN r,s → omit r≠s if types are disjoint
```

#### When it is valid

Checks between overlapping types or repeated expansions still matter. Apply the query language's relationship-uniqueness scope.
