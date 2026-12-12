---
id: "stream.self-join-edge-pred-simplify"
title: "Cypher self-join edge-uniqueness disjunction simplification"
---

Under an already-enforced equi-join `l.k = r.k`, simplifies Cypher relationship-uniqueness disjunctions `(r.a <> l.b) OR (r.k <> l.k)` directly to `r.a <> l.b` (`disj_neq_under_eq_sound`), eliminating dead disjuncts and filtering self-pairs earlier in multi-hop feature self-joins (e.g., BSBM Q5 similar products).

#### Example

```sql
-- Before (Cypher edge-uniqueness disjunction over join key productfeature)
SELECT ... FROM pfp l JOIN pfp r
  ON l.productfeature = r.productfeature
 AND ((r.product <> l.product) OR (r.productfeature <> l.productfeature));

-- After (redundant disjunct eliminated under l.productfeature = r.productfeature)
SELECT ... FROM pfp l JOIN pfp r
  ON l.productfeature = r.productfeature
 AND (r.product <> l.product);
```
