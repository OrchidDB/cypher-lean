---
id: "stream.equi-join-first-order"
title: "Equi-join-first streaming join ordering to avoid non-equi state blowup"
---

Greedily orders inner streaming joins in `Split.lean` (`equiOrder`) to always absorb tables connected by an equi-join predicate (`=`, breaking ties by `StreamMeta.estimatedRows`) before non-equi joins (`<>`, `<`, `>`). Proved exact (`inner_join_reorder_mem`); eliminates Cartesian `product × product` blowups in BSBM Q5 (`product ⋈ pfp1 ⋈ pfp2 ⋈ product`).

#### Example

```sql
-- Before (joins product x product on nr <> nr before joining pfp!)
SELECT ... FROM product p JOIN product po ON p.nr <> po.nr JOIN pfp pfp1 ON p.nr = pfp1.product ...

-- After (equi-join-first: product -> pfp1 -> pfp2 -> product)
SELECT ... FROM product p JOIN pfp pfp1 ON p.nr = pfp1.product JOIN pfp pfp2 ON pfp1.productfeature = pfp2.productfeature JOIN product po ON pfp2.product = po.nr ...
```
