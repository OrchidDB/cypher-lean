---
id: "graph.cartesian-to-join"
title: "cartesian products → value hash join / nested index join"
---

Join independently solved pattern components on a cross-component equality instead of enumerating pairs first.

#### Example

```cypher
MATCH (a:Person), (b:Company) WHERE a.companyId=b.id RETURN a,b → value hash join
```

#### When it is valid

Preserve graph bindings and predicate NULL semantics. Independent patterns without a connecting predicate still need the product.
