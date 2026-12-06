---
id: "join.elim-self"
title: "self-join elimination on unique key"
---

Remove an alias of a relation when a key equality proves it represents the same row.

#### Example

```text
SELECT a.id,b.region FROM customers a JOIN customers b ON a.id=b.id → SELECT id,region FROM customers
```

#### When it is valid

Use a trusted unique non-null key or preserve null rejection. Retain filters from both aliases and match the same relation and snapshot.
