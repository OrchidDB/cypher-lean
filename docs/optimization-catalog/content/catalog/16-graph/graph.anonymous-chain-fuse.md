---
id: "graph.anonymous-chain-fuse"
title: "Fuse anonymous traversal chains into one matrix product"
---

Consecutive anonymous-edge hops through anonymous, unreferenced, unlabeled intermediate nodes are executed as a single F·A1·…·An product.

#### Example

```cypher
MATCH (a)-->()-->(c) RETURN c
-- before: CT ()->(c) / CT (a)->()
-- after:  CT (a)->()->(c)  [chain]
```
